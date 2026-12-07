/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Euler primitives with removable resonances

The equation `z * g'(z) + c * g(z) = f(z)`, with real `c` and analytic `f`, has an analytic
solution with a prescribed value at zero whenever the constant term is compatible and
all positive-degree resonant Taylor coefficients vanish. This includes `c = 0`, with
an arbitrary integration constant. Finite Taylor subtraction leaves an integrable
weighted-ray primitive for the remainder. For a complex nonresonant coefficient, dividing
the Taylor coefficients by the shifted coefficient solves the equation on a smaller disc.
-/

public noncomputable section

open Set Filter MeasureTheory FormalMultilinearSeries Complex
open scoped Topology BigOperators ENNReal NNReal

set_option maxHeartbeats 1000000 in
/-- A real-coefficient Euler equation has an analytic primitive with a prescribed value
when its constant term is compatible and each positive-degree resonant Taylor coefficient
vanishes. For coefficient zero, the prescribed value is arbitrary. -/
theorem AnalyticAt.exists_euler_primitive {f : ℂ → ℂ} {α : ℝ} (hf : AnalyticAt ℂ f 0) (value : ℂ)
    (hvalue : (α : ℂ) * value = f 0)
    (hresidue : ∀ n : ℕ, 0 < n → (α : ℂ) + n = 0 → iteratedDeriv n f 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = value ∧
      (fun z => z * deriv g z + (α : ℂ) * g z) =ᶠ[𝓝 0] f := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (-α)
  let N := k + 1
  let β : ℝ := α + N - 1
  have hβ : -1 < β := by dsimp only [β, N]; push_cast; linarith
  obtain ⟨H, hH₀, hTaylor₀⟩ := hf.exists_eq_sum_add_pow_mul N
  let r := fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)
  have hTaylor (z : ℂ) : f z =
      (∑ n ∈ Finset.range N, r n * z ^ n) + z ^ N * H z := by
    rw [hTaylor₀ z]
    simp only [smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [r]
    ring
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hH₀.eventually_analyticAt
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 ρ) := fun z hz => hball hz
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 ρ) :=
    (convex_ball (0 : ℂ) ρ).starConvex (Metric.mem_ball_self hρ)
  let I := weightedRayPrimitive β H
  have hI : AnalyticOnNhd ℂ I (Metric.ball 0 ρ) :=
    analyticOnNhd_weightedRayPrimitive hβ Metric.isOpen_ball hstar hH
  let a := fun n => if n = 0 then value else r n / ((α : ℂ) + n)
  have ha (n : ℕ) : ((α : ℂ) + n) * a n = r n := by
    by_cases hn : n = 0
    · subst n
      simpa only [a, ↓reduceIte, add_zero, Nat.cast_zero, r,
        iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hvalue
    · dsimp only [a]
      rw [ite_eq_right hn]
      by_cases hd : (α : ℂ) + n = 0
      · rw [hd]
        simp only [r, hresidue n (Nat.pos_of_ne_zero hn) hd, zero_div, zero_mul]
      · exact mul_div_cancel₀ (r n) hd
  let P := fun z => ∑ n ∈ Finset.range N, a n * z ^ n
  let g := fun z => P z + z ^ N * I z
  have hPa (z : ℂ) : AnalyticAt ℂ P z :=
    Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.fun_mul (analyticAt_id.pow n)
  have hg : AnalyticAt ℂ g 0 := (hPa 0).fun_add
    ((analyticAt_id.pow N).fun_mul (hI 0 (Metric.mem_ball_self hρ)))
  have hg₀ : g 0 = value := by
    dsimp only [g, P, N]
    rw [Finset.sum_range_succ']
    simp only [zero_pow (by omega : (k + 1) ≠ 0), zero_mul, add_zero]
    simp [a]
  refine ⟨g, hg, hg₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hρ] with z hz
  have hIE : z * deriv I z + ((β + 1 : ℝ) : ℂ) * I z = H z :=
    weightedRayPrimitive_complex_differential_equation hβ Metric.isOpen_ball hstar hH hz
  have hPD : HasDerivAt P
      (∑ n ∈ Finset.range N, a n * ((n : ℂ) * z ^ (n - 1))) z := by
    apply HasDerivAt.fun_sum
    intro n _
    simpa only [id_eq, Pi.pow_apply, mul_one] using
      ((hasDerivAt_id z).pow n).const_mul (a n)
  have hPE : z * deriv P z + (α : ℂ) * P z =
      ∑ n ∈ Finset.range N, r n * z ^ n := by
    rw [hPD.deriv]
    dsimp only [P]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← ha n]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
  have hTD := ((hasDerivAt_id z).pow N).fun_mul (hI z hz).differentiableAt.hasDerivAt
  simp only [id_eq, Pi.pow_apply, mul_one] at hTD
  have hTE : z * deriv (fun t => t ^ N * I t) z + (α : ℂ) * (z ^ N * I z) =
      z ^ N * H z := by
    rw [hTD.deriv, ← hIE]
    dsimp only [β, N]
    push_cast
    simp only [pow_succ]
    ring
  have hd := (hPa z).differentiableAt.hasDerivAt.fun_add hTD
  rw [hd.deriv]
  calc
    _ = (z * deriv P z + (α : ℂ) * P z) +
        (z * deriv (fun t => t ^ N * I t) z + (α : ℂ) * (z ^ N * I z)) := by
      dsimp only [g]
      rw [hTD.deriv]
      ring
    _ = _ := by rw [hPE, hTE, ← hTaylor]

/-- A nonresonant complex Euler equation has a local analytic solution. -/
theorem AnalyticAt.exists_complex_euler_primitive_of_nonresonant {f : ℂ → ℂ} {α : ℂ}
    (hf : AnalyticAt ℂ f 0) (hα : ∀ n : ℕ, α + n ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = f 0 / α ∧
      (fun z => z * deriv g z + α * g z) =ᶠ[𝓝 0] f := by
  obtain ⟨p, ρ, hp⟩ := hf
  obtain ⟨R, hR, hRρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let c (n : ℕ) := p.coeff n / (α + n)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖α‖ + 1)
  have hc : ∀ r : ℝ, 0 ≤ r → r < (R : ℝ) → Summable (fun n => ‖c n‖ * r ^ n) := by
    intro r hr hrR
    let r' : ℝ≥0 := ⟨r, hr⟩
    have hr' : (r' : ℝ≥0∞) < ρ :=
      (ENNReal.coe_lt_coe.mpr (show r' < R from hrR)).trans hRρ
    have hs : Summable (fun n => ‖p.coeff n‖ * r ^ n) := by
      simpa only [p.norm_apply_eq_norm_coef, show (r' : ℝ) = r from rfl] using
        p.summable_norm_mul_pow (hr'.trans_le hp.r_le)
    apply (summable_nat_add_iff N).mp
    refine ((summable_nat_add_iff N).mpr hs).of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) fun n => ?_
    have hden : 1 ≤ ‖α + ((n + N : ℕ) : ℂ)‖ := by
      have hb := norm_add_le (α + ((n + N : ℕ) : ℂ)) (-α)
      rw [show α + ((n + N : ℕ) : ℂ) + -α = ((n + N : ℕ) : ℂ) by ring,
        norm_natCast, norm_neg, Nat.cast_add] at hb
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    dsimp only [c]
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hden
  let g (z : ℂ) := ∑' n : ℕ, c n * z ^ n
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hg := hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm hRp hc
  change HasFPowerSeriesOnBall g _ _ _ at hg
  have hzero : (0 : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (R : ℝ)) :=
    Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hRp)
  have hP (z : ℂ) (hz : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (R : ℝ))) :
      HasSum (fun n => p.coeff n * z ^ n) (f z) := by
    have hz' : z ∈ Metric.eball (0 : ℂ) ρ := by
      exact Metric.eball_subset_eball (by simpa only [ENNReal.ofReal_coe_nnreal] using hRρ.le) hz
    simpa only [p.apply_eq_pow_smul_coeff, smul_eq_mul, zero_add, mul_comm] using hp.hasSum hz'
  refine ⟨g, hg.hasFPowerSeriesAt.analyticAt, ?_, ?_⟩
  · have eqzero (b : ℕ → ℂ) : HasSum (fun n => b n * (0 : ℂ) ^ n) (b 0) := by
      refine (hasSum_ite_eq 0 (b 0)).congr_fun fun n => ?_
      by_cases hn : n = 0 <;> simp [hn]
    have hfg := (hP 0 hzero).unique (eqzero p.coeff)
    rw [(hg.hasSum_mul_pow hzero).unique (eqzero c), hfg]
    simp [c]
  · filter_upwards [Metric.eball_mem_nhds (0 : ℂ) (ENNReal.ofReal_pos.mpr hRp)] with z hz
    have h := (hg.hasSum_z_mul_deriv hz).add ((hg.hasSum_mul_pow hz).mul_left α)
    apply HasSum.unique _ (hP z hz)
    refine h.congr_fun fun n => ?_
    dsimp only [Pi.add_apply, c]
    symm
    calc
      _ = ((α + n) * (p.coeff n / (α + n))) * z ^ n := by ring
      _ = _ := by rw [mul_div_cancel₀ _ (hα n)]

private theorem exists_euler_primitive_with_log_coefficient {k : ℂ → ℂ} {τ : ℂ}
    (hk : AnalyticAt ℂ k 0) :
    ∃ (H : ℂ → ℂ) (c : ℂ) (N : ℕ), AnalyticAt ℂ H 0 ∧ H 0 = k 0 / (-τ) ∧
      (τ = 0 → c = k 0) ∧ (c ≠ 0 → τ = N) ∧
      (fun z => z * deriv H z - τ * H z) =ᶠ[𝓝 0] fun z => k z - c * z ^ N := by
  by_cases h : ∃ N : ℕ, τ = N
  · obtain ⟨N, rfl⟩ := h
    let c := iteratedDeriv N k 0 / (N.factorial : ℂ)
    let L (z : ℂ) := k z - c * z ^ N
    have hL : AnalyticAt ℂ L 0 := hk.sub (analyticAt_const.mul (analyticAt_id.pow N))
    have hcoef : (- (N : ℝ) : ℂ) * (k 0 / (- (N : ℂ))) = L 0 := by
      cases N with
      | zero => simp [L, c]
      | succ N =>
        push_cast
        rw [mul_div_cancel₀ _ (by exact_mod_cast (by omega : N + 1 ≠ 0))]
        simp [L]
    have hzero (n : ℕ) (_hn : 0 < n) (hN : ((-(N : ℝ)) : ℂ) + n = 0) :
        iteratedDeriv n L 0 = 0 := by
      have hN' : (n : ℂ) = (N : ℂ) := by push_cast at hN; linear_combination hN
      have hNN : n = N := by exact_mod_cast hN'
      subst n
      change iteratedDeriv N (k - (fun z : ℂ => c * z ^ N)) 0 = 0
      rw [iteratedDeriv_sub hk.contDiffAt
        (show AnalyticAt ℂ (fun z : ℂ => c * z ^ N) 0 from
          analyticAt_const.mul (analyticAt_id.pow N)).contDiffAt,
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
      unfold c
      rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero N), sub_self]
    obtain ⟨H, hH, hH0, he⟩ := hL.exists_euler_primitive (α := -(N : ℝ)) (k 0 / (- (N : ℂ)))
      (by simpa only [Complex.ofReal_neg] using hcoef)
      (fun n hn he => hzero n hn (by simpa only [Complex.ofReal_neg] using he))
    refine ⟨H, c, N, hH, hH0, ?_, fun _ => rfl, ?_⟩
    · intro hN
      have hN' : N = 0 := by exact_mod_cast hN
      subst N
      simp [c]
    · simpa only [Complex.ofReal_neg, Complex.ofReal_natCast, neg_mul, sub_eq_add_neg, L] using he
  · obtain ⟨H, hH, hH0, he⟩ := hk.exists_complex_euler_primitive_of_nonresonant
      (α := -τ) (fun n hn => h ⟨n, by linear_combination -hn⟩)
    refine ⟨H, 0, 0, hH, hH0, fun hτ => (h ⟨0, by simpa using hτ⟩).elim, by simp, ?_⟩
    simpa only [neg_mul, ← sub_eq_add_neg, zero_mul, sub_zero] using he

/-- A primitive of an analytic numerator times a principal power has an analytic
power factor and one possible logarithm at resonance. -/
theorem AnalyticAt.exists_cpow_log_primitive {k : ℂ → ℂ} {τ : ℂ}
    (hk : AnalyticAt ℂ k 0) :
    ∃ (H : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ H 0 ∧ H 0 = k 0 / (-τ) ∧
      (τ = 0 → c = k 0) ∧ (c ≠ 0 → ∃ N : ℕ, τ = N) ∧
      ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), HasDerivAt
        (fun w : ℂ => w ^ (-τ) * H w + c * log w) (k z * z ^ (-τ - 1)) z := by
  obtain ⟨H, c, N, hH, hH0, hτ0, hc, hE⟩ := exists_euler_primitive_with_log_coefficient (τ := τ) hk
  refine ⟨H, c, hH, hH0, hτ0, fun h => ⟨N, hc h⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hH.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hE.filter_mono nhdsWithin_le_nhds] with z hz hHz hEz
  have hn := slitPlane_ne_zero hz
  have hD := ((Complex.hasStrictDerivAt_cpow_const (c := -τ) hz).hasDerivAt.mul
    hHz.differentiableAt.hasDerivAt).add ((hasDerivAt_log hz).const_mul c)
  apply hD.congr_deriv
  have hp : z ^ (-τ) = z ^ (-τ - 1) * z := by
    calc
      _ = z ^ ((-τ - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [cpow_add _ _ hn, cpow_one]
  rw [hp]
  calc
    _ = (z * deriv H z - τ * H z) * z ^ (-τ - 1) + c * z⁻¹ := by ring
    _ = _ := by
      rw [hEz]
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hzN : z ^ N * z ^ (-τ - 1) = z⁻¹ := by
          rw [← cpow_natCast, ← cpow_add _ _ hn, hc hc0,
            show (N : ℂ) + (-(N : ℂ) - 1) = -1 by ring, cpow_neg, cpow_one]
        rw [sub_mul, mul_assoc c, hzN, sub_add_cancel]
