/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Abelian limits for Gamma-weighted exponential series

Tricomi's incomplete Gamma series gives the total mass of the nonnegative weights
`x^a exp(-x) x^n / Γ(a+n+1)`. The mass tends to one as `x → ∞`, and the mass at each fixed
index tends to zero. Consequently these weights preserve the limit of a convergent sequence.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Filter.Tendsto

/-- A nonnegative summation kernel of asymptotic mass one preserves the limit of a sequence
when every fixed weight tends to zero. -/
private theorem tsum_smul_of_nonneg_weights {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {l : Filter X} {f : ℕ → E} {c : E}
    (hf : Tendsto f atTop (𝓝 c)) {weight : X → ℕ → ℝ}
    (hweight : ∀ᶠ x in l, Summable (weight x) ∧ ∀ n, 0 ≤ weight x n)
    (htotal : Tendsto (fun x => ∑' n, weight x n) l (𝓝 1))
    (hfixed : ∀ n, Tendsto (fun x => weight x n) l (𝓝 0)) :
    Tendsto (fun x => ∑' n, weight x n • f n) l (𝓝 c) := by
  have hb : ∃ C : ℝ, ∀ n, ‖f n - c‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hf.sub tendsto_const_nhds).norm.bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩
  let diff := fun n => f n - c
  have hd : Tendsto diff atTop (𝓝 0) := by
    simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := c))
  have hzero : Tendsto (fun x => ∑' n, weight x n • diff n) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hε₁ : ‖(0 : E)‖ < ε / 4 := by simpa using (show 0 < ε / 4 by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.norm.eventually_lt_const hε₁)
    have hh : Tendsto (fun x => ∑ n ∈ Finset.range N, weight x n • diff n) l (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range N) fun n _ =>
        (hfixed n).smul (tendsto_const_nhds (x := diff n))
    have hε₂ : ‖(0 : E)‖ < ε / 2 := by simpa using (show 0 < ε / 2 by positivity)
    have hhead := hh.norm.eventually_lt_const hε₂
    have hmass := htotal.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
    filter_upwards [hweight, hhead, hmass] with x hx h1 h2
    obtain ⟨C, hC⟩ := hb
    have hsum : Summable (fun n => ‖weight x n • diff n‖) :=
      (hx.1.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [norm_smul, Real.norm_of_nonneg (hx.2 n), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC n) (hx.2 n)
    have hsum' := hsum.of_norm
    have ht := (summable_nat_add_iff N).mpr hsum
    have htail :
        ‖∑' n : ℕ, weight x (n + N) • diff (n + N)‖ ≤ (ε / 4) * ∑' n, weight x (n + N) := by
      refine (norm_tsum_le_tsum_norm ht).trans ?_
      rw [← tsum_mul_left]
      exact ht.tsum_le_tsum (fun n => by
        rw [norm_smul, Real.norm_of_nonneg (hx.2 _), mul_comm (ε / 4)]
        exact mul_le_mul_of_nonneg_left ((hN (n + N) (by omega)).le) (hx.2 _))
          (((summable_nat_add_iff N).mpr hx.1).mul_left (ε / 4))
    have hmass' : (∑' n, weight x (n + N)) ≤ 2 := by
      rw [← sub_eq_of_eq_add' (hx.1.sum_add_tsum_nat_add N).symm]
      exact (sub_le_self _ (Finset.sum_nonneg fun n _ => hx.2 n)).trans h2.le
    rw [dist_zero_right, ← hsum'.sum_add_tsum_nat_add N]
    exact (norm_add_le _ _).trans_lt (by nlinarith)
  have hc : Tendsto (fun x => (∑' n, weight x n) • c) l (𝓝 c) := by
    simpa only [one_smul] using htotal.smul (tendsto_const_nhds (x := c))
  have h := hzero.add hc
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hweight] with x hx
  obtain ⟨C, hC⟩ := hb
  have hsum : Summable (fun n => weight x n • diff n) :=
    (hx.1.mul_left C).of_norm_bounded fun n => by
      rw [norm_smul, Real.norm_of_nonneg (hx.2 n), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC n) (hx.2 n)
  rw [← hx.1.tsum_smul_const c, ← hsum.tsum_add (hx.1.smul_const c)]
  exact tsum_congr fun n => by
    dsimp only [diff]
    rw [← smul_add, sub_add_cancel]

end Filter.Tendsto

namespace Real

/-- The nonnegative weights in the Gamma-denominator exponential series for positive `x` and
positive Gamma parameter. Their sum is the normalized lower incomplete Gamma function. -/
private def gammaExponentialWeight (a x : ℝ) (n : ℕ) : ℝ :=
  x ^ a * Real.exp (-x) * x ^ n / Real.Gamma (a + n + 1)

private theorem hasSum_gammaExponentialWeight (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (gammaExponentialWeight a x)
      (Complex.regularizedGamma (a : ℂ) (x : ℂ)).re := by
  have h := (Complex.hasSum_tricomiIncompleteGamma (a : ℂ) (x : ℂ)).mul_left
    ((x : ℂ) ^ (a : ℂ))
  have H := Complex.reCLM.hasSum h
  rw [← Complex.regularizedGamma_def] at H
  refine H.congr_fun fun n => ?_
  have hterm : ((x : ℂ) ^ (a : ℂ)) * (Complex.exp (-(x : ℂ)) * (x : ℂ) ^ n /
      Complex.Gamma ((a : ℂ) + n + 1)) = (gammaExponentialWeight a x n : ℂ) := by
    simp only [gammaExponentialWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_cpow hx.le]
    have he : (a : ℂ) + n + 1 = ((a + n + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.Gamma_ofReal]
    ring
  simp only [Complex.reCLM_apply, Complex.ofReal_re, hterm]

private theorem regularizedGamma_ofReal {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Complex.regularizedGamma (a : ℂ) (x : ℂ) = (TauCeti.regularizedGamma a x : ℂ) := by
  let g (t : ℝ) := t ^ (a - 1) * Real.exp (-t)
  have he : TauCeti.lowerIncompleteGamma a x =
      x ^ a * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(x * t)) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le]
    change (∫ t in (0 : ℝ)..x, g t) = _
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g x
    simp only [mul_zero, mul_one, smul_eq_mul] at hs
    rw [← hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ht.1
    have hxp : x ^ a = x ^ (a - 1) * x := by
      convert Real.rpow_add_one hx.ne' (a - 1) using 2
      ring
    simp only [g, Real.mul_rpow hx.le ht0, hxp]
    ring
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hG : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha'
  have hg : Complex.regularizedGamma (a : ℂ) (x : ℂ) =
      Complex.lowerIncompleteGamma (a : ℂ) (x : ℂ) / Complex.Gamma (a : ℂ) := by
    rw [Complex.lowerIncompleteGamma_def]
    field_simp
  rw [hg, Complex.lowerIncompleteGamma_eq_integral ha', TauCeti.regularizedGamma_eq_div, he]
  push_cast
  rw [← Complex.ofReal_cpow hx.le, Complex.Gamma_ofReal, ← intervalIntegral.integral_ofReal]
  congr 2
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ht.1
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [Complex.ofReal_cpow ht0]
  push_cast
  rfl

end Real

/-- If `f n → c`, its Gamma-weighted exponential series with parameter `a > 0`,
normalized by `x^a exp(-x)`, tends to `c` as `x → ∞`. -/
theorem Filter.Tendsto.gammaWeightedSeries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → E} {c : E} (hf : Tendsto f atTop (𝓝 c))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => ∑' n : ℕ, (x ^ a * Real.exp (-x) * x ^ n /
      Real.Gamma (a + n + 1)) • f n) atTop (𝓝 c) := by
  refine hf.tsum_smul_of_nonneg_weights (weight := Real.gammaExponentialWeight a) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine ⟨(Real.hasSum_gammaExponentialWeight a hx).summable, fun n => ?_⟩
    unfold Real.gammaExponentialWeight
    exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  · apply (TauCeti.tendsto_regularizedGamma_atTop ha).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [(Real.hasSum_gammaExponentialWeight a hx).tsum_eq, Real.regularizedGamma_ofReal ha hx,
      Complex.ofReal_re]
  · intro n
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + n) 1 zero_lt_one).div_const
      (Real.Gamma (a + n + 1))
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.gammaExponentialWeight, Real.rpow_add hx, Real.rpow_natCast, neg_one_mul]
    ring

