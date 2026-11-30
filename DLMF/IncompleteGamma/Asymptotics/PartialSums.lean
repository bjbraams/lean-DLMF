/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Asymptotics.LargeArgument
public import DLMF.Elementary.LogExpIntegrals
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Calculus.InverseSeries
import DLMFMathlib.Analysis.Asymptotics.LaplaceSaddle
import ToMathlib.Analysis.Integral.Laplace
import DLMF.IncompleteGamma.SpecialValues
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
import DLMFMathlib.Analysis.Asymptotics.Watson
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import DLMF.IncompleteGamma.Asymptotics.PartialSumIntegrals

/-!
# Exponential partial sums (DLMF 8.11.13–8.11.19)

## Main definitions

* `expPartialSumRemainderCoeff`: the coefficients `d_k(x)`, DLMF 8.11.19.

## Main results

* `expPartialSumRemainderS_one_asymptotic`, `expPartialSumRemainderS_neg_one_asymptotic`:
  DLMF 8.11.16–8.11.17.
* `expPartialSumRemainderS_uniform_asymptotic`: the uniform expansion, DLMF 8.11.18.

The Poisson limit 8.11.13, the identity 8.11.14 and the remainder `S_n` of 8.11.15 live in
`DLMF.IncompleteGamma.Asymptotics.PartialSumIntegrals`. See `DLMF.IncompleteGamma.Asymptotics`
for the overview.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Confluent.IncompleteGammaAsymptotics

namespace DLMF.Confluent

open DLMF.Statistical

namespace IncompleteGammaAsymptotics

/-- The polynomial identity behind the inverse-series verification. -/
theorem residual_identity (v : ℝ) :
    2*(v * inversePolyDivX v -
        (-∑ i ∈ Finset.range 9, (-(v * inversePolyDivX v))^(i+1)/((i:ℝ)+1))) - v^2 =
      v^10 * residualPoly v := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, inversePolyDivX, residualPoly]
  norm_num
  ring

/-- `P₁` is continuous. -/
theorem continuous_inversePolyDivX : Continuous inversePolyDivX := by
    unfold inversePolyDivX; fun_prop

/-- The residual polynomial is continuous. -/
theorem continuous_residualPoly : Continuous residualPoly := by unfold residualPoly; fun_prop

/-- `2φ(P(v)) - v² = O(v^{10})`. -/
theorem isBigO_residual :
    (fun v => 2 * phi (v * inversePolyDivX v) - v^2) =O[𝓝 0] fun v => v^10 := by
  set Pn : ℝ → ℝ := fun v => v * inversePolyDivX v with hPn
  have hPc : Continuous Pn := continuous_id.mul continuous_inversePolyDivX
  have hP0 : Tendsto Pn (𝓝 0) (𝓝 0) := by simpa [hPn] using hPc.tendsto 0
  have hP1 : Tendsto inversePolyDivX (𝓝 0) (𝓝 1) := by
    simpa [inversePolyDivX] using continuous_inversePolyDivX.tendsto 0
  set E : ℝ → ℝ := fun v => ∑ i ∈ Finset.range 9, (-(Pn v))^(i+1)/((i:ℝ)+1) +
    Real.log (1 + Pn v) with hE
  have hEO : E =O[𝓝 0] fun v => v^10 := by
    refine IsBigO.of_bound (2*2^10) ?_
    filter_upwards [hP0.eventually (Metric.closedBall_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)),
      hP1.eventually (Metric.closedBall_mem_nhds (1:ℝ) one_pos)] with v hv h1
    have hv' : |Pn v| ≤ 1/2 := by simpa [Real.dist_eq] using Metric.mem_closedBall.1 hv
    have h1' : |inversePolyDivX v| ≤ 2 := by
      have := Metric.mem_closedBall.1 h1
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (inversePolyDivX v) 1
      norm_num at this ⊢; linarith
    have hb := Real.abs_log_sub_add_sum_range_le (x := -(Pn v)) (by rw [abs_neg]; linarith) 9
    rw [abs_neg, sub_neg_eq_add] at hb
    have h2 : |Pn v| ^ (9+1) / (1 - |Pn v|) ≤ 2 * |Pn v|^10 := by
      rw [div_le_iff₀ (by linarith), show 9+1 = 10 by rfl]
      have : 0 ≤ |Pn v|^10 := by positivity
      nlinarith
    have h3 : |Pn v| ≤ 2 * |v| := by
      simp only [hPn, abs_mul]; nlinarith [abs_nonneg v]
    have h4 : |Pn v|^10 ≤ (2*|v|)^10 := pow_le_pow_left₀ (abs_nonneg _) h3 10
    rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
    calc |E v| ≤ 2 * |Pn v|^10 := hb.trans h2
      _ ≤ 2 * (2*|v|)^10 := by gcongr
      _ = 2*2^10 * |v|^10 := by ring
  have hRO : (fun v => v^10 * residualPoly v) =O[𝓝 0] fun v => v^10 := by
    have := (isBigO_refl (fun v : ℝ => v^10) (𝓝 0)).mul
      ((continuous_residualPoly.tendsto 0).isBigO_one ℝ)
    simpa using this
  refine (hRO.sub (hEO.const_mul_left 2)).congr' (Eventually.of_forall fun v => ?_)
    EventuallyEq.rfl
  have := residual_identity v
  simp only [hE, hPn, phi] at this ⊢
  rw [← this]
  ring

/-- `V(P(v)) - v = O(v⁹)` as `v → 0`, `v ≠ 0`. -/
theorem isBigO_sqrtPhi_P :
    (fun v => sqrtPhi (v * inversePolyDivX v) - v) =O[𝓝[≠] 0] fun v => v^9 := by
  set Pn : ℝ → ℝ := fun v => v * inversePolyDivX v with hPn
  set A : ℝ → ℝ := fun v => inversePolyDivX v * Real.sqrt (2 * phiQuotient (Pn v)) with hA
  have hPc : Continuous Pn := continuous_id.mul continuous_inversePolyDivX
  have hP0 : Tendsto Pn (𝓝 0) (𝓝 0) := by simpa [hPn] using hPc.tendsto 0
  have hQP : Tendsto (fun v => phiQuotient (Pn v)) (𝓝 0) (𝓝 (1/2)) := by
    rw [← phiQuotient_zero]; exact analyticAt_phiQuotient.continuousAt.tendsto.comp hP0
  have hAt : Tendsto A (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto inversePolyDivX (𝓝 0) (𝓝 1) := by
      simpa [inversePolyDivX] using continuous_inversePolyDivX.tendsto 0
    have := h1.mul ((hQP.const_mul 2).sqrt)
    rw [show (1:ℝ) * Real.sqrt (2*(1/2)) = 1 by norm_num] at this
    exact this
  have hsq : (fun v => A v ^ 2 - 1 ^ 2) =O[𝓝[≠] 0] fun v => v^8 := by
    have h := (isBigO_residual.mono nhdsWithin_le_nhds).mul
      (isBigO_refl (fun v : ℝ => (v^2)⁻¹) (𝓝[≠] 0))
    refine h.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, Eventually.filter_mono nhdsWithin_le_nhds
        (hQP.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))] with v hv hq
      have hv : v ≠ 0 := hv
      simp only [hA]
      rw [mul_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 2 * phiQuotient (Pn v))]
      simp only [phi_eq, hPn]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv : v ≠ 0 := hv
      field_simp
  have h1 := Asymptotics.IsBigO.sub_of_pow_sub two_ne_zero one_ne_zero
    (hAt.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hsq
  refine ((isBigO_refl (fun v : ℝ => v) _).mul h1).congr' (Eventually.of_forall fun v => ?_)
    (Eventually.of_forall fun v => by ring)
  simp only [hA, hPn, sqrtPhi]
  ring

/-- The Taylor coefficients of a local inverse of `u ↦ u √(2Q(u))` up to degree `8`. -/
theorem coeff_of_inverse {U : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (hl : ∀ᶠ x in 𝓝 0, U (sqrtPhi x) = x) :
    ∀ k < 9, p.coeff k = inverseCoeff k := by
  have hs : HasStrictDerivAt U (deriv U 0) (sqrtPhi 0) := by
    rw [sqrtPhi_zero]; exact hp.analyticAt.hasStrictDerivAt
  have hPt : Tendsto (fun v => v * inversePolyDivX v) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous fun v : ℝ => v * inversePolyDivX v :=
        continuous_id.mul continuous_inversePolyDivX
    have := h.tendsto 0
    simp only [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun v : ℝ => v) (𝓝[≠] 0) (𝓝 (sqrtPhi 0)) := by
    rw [sqrtPhi_zero]; exact tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : (fun v => v * inversePolyDivX v - U v) =O[𝓝[≠] 0] fun v => v^9 :=
    (Asymptotics.isBigO_sub_comp_of_leftInverse hs hl sqrtPhi_props.1.continuousAt hPt hid).trans
      isBigO_sqrtPhi_P
  have hc := (hp.isBigO_sub_partialSum_pow 9).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hc
  have hc' : (fun y => U y - ∑ k ∈ Finset.range 9, y^k * p.coeff k) =O[𝓝[≠] 0]
      fun y => y^9 :=
    hc.trans (IsBigO.of_bound 1 (Eventually.of_forall fun y => by simp))
  have H := hc'.neg_left.sub ha
  have H' : (fun v : ℝ => ∑ k ∈ Finset.range 9, (fun k => p.coeff k - inverseCoeff k) k * v^k)
      =O[𝓝[≠] 0] fun v => v^9 := by
    refine H.congr' (Eventually.of_forall fun v => ?_) EventuallyEq.rfl
    simp only [sub_mul, Finset.sum_sub_distrib, sum_inverseCoeff, mul_comm (p.coeff _)]
    ring
  intro k hk
  exact sub_eq_zero.1 (LaplaceSaddle.coeff_eq_zero_of_isBigO 9 H' k hk)

/-- **The saddle substitution for `φ(u) = u - log(1+u)`.** There is an analytic `U` with
`φ(U(v)) = v²/2` near `0`, `sign U(v) = sign v`, and Taylor coefficients `inverseCoeff`. -/
theorem saddle_substitution : ∃ (U : ℝ → ℝ) (p : FormalMultilinearSeries ℝ ℝ ℝ) (v₀ : ℝ), 0 < v₀ ∧
    HasFPowerSeriesAt U p 0 ∧ (∀ k < 9, p.coeff k = inverseCoeff k) ∧
    (∀ v ∈ Icc (-v₀) v₀, HasDerivAt U (deriv U v) v ∧ ContinuousAt (deriv U) v ∧
      -1/2 < U v ∧ phi (U v) = v^2/2) ∧ U (-v₀) < 0 ∧ 0 < U v₀ := by
  obtain ⟨hVa, hVd, hVphi⟩ := sqrtPhi_props
  obtain ⟨U, hUa, -, hU0, hl, hr⟩ := DoubleZeroSqrt.exists_analytic_inverse hVa hVd one_ne_zero
  rw [sqrtPhi_zero] at hUa hU0 hr
  obtain ⟨p, hp⟩ := hUa
  have hUt : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa [hU0] using hp.analyticAt.continuousAt.tendsto
  have hev : ∀ᶠ v in 𝓝 (0:ℝ), AnalyticAt ℝ U v ∧ -1/2 < U v ∧ phi (U v) = v^2/2 ∧
      sqrtPhi (U v) = v := by
    filter_upwards [hp.analyticAt.eventually_analyticAt,
      hUt.eventually (lt_mem_nhds (by norm_num : (-1/2:ℝ) < 0)), hUt.eventually hVphi, hr]
      with v h1 h2 h3 h4
    exact ⟨h1, h2, by rw [h3, h4], h4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ v ∈ Icc (-(ε/2)) (ε/2), dist v 0 < ε := fun v hv => by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hv.1, hv.2]
  refine ⟨U, p, ε/2, by positivity, hp, coeff_of_inverse hp hl, fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hball (hmem v hv)
    exact ⟨h1.differentiableAt.hasDerivAt, h1.deriv.continuousAt, h2, h3⟩
  · obtain ⟨-, -, -, h4⟩ := hball (hmem (-(ε/2)) ⟨le_rfl, by linarith⟩)
    by_contra hc
    replace hc := not_lt.1 hc
    have : 0 ≤ sqrtPhi (U (-(ε/2))) := by
      unfold sqrtPhi; rw [sub_zero]; exact mul_nonneg hc (Real.sqrt_nonneg _)
    linarith
  · obtain ⟨-, -, -, h4⟩ := hball (hmem (ε/2) ⟨by linarith, le_rfl⟩)
    by_contra hc
    replace hc := not_lt.1 hc
    have : sqrtPhi (U (ε/2)) ≤ 0 := by
      unfold sqrtPhi; rw [sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg _)
    linarith

/-- `s^n e^{n(1-s)} = e^{-n φ(s-1)}` at `s = 1 + u > 0`. -/
theorem laplaceIntegrand_one_add (m : ℕ) {u : ℝ} (hu : -1 < u) :
    laplaceIntegrand m 1 (1+u) = Real.exp (-((m:ℝ)+1) * phi u) := by
  have h : 0 < 1+u := by linarith
  unfold laplaceIntegrand phi
  rw [← Real.exp_log (pow_pos h (m+1)), ← Real.exp_add, Real.log_pow]
  congr 1; push_cast; ring

/-- `∫₀^∞ s^n e^{n(1-s)} ds = eⁿ n!/n^{n+1}`. -/
theorem integral_laplaceIntegrand_Ioi (m : ℕ) :
    IntegrableOn (laplaceIntegrand m 1) (Ioi 0) ∧ ∫ s in Ioi (0:ℝ), laplaceIntegrand m 1 s =
      Real.exp ((m:ℝ)+1) * ((m+1).factorial * (((m:ℝ)+1)^(m+2))⁻¹) := by
  have hs : (0:ℝ) < (m:ℝ)+2 := by positivity
  have hz : (0:ℝ) < (m:ℝ)+1 := by positivity
  have heq : EqOn (laplaceIntegrand m 1) (fun s => Real.exp ((m:ℝ)+1) *
      (Real.exp (-((m:ℝ)+1) * s) * s ^ ((m:ℝ)+2-1))) (Ioi 0) := by
    intro s _
    dsimp only
    rw [show (m:ℝ)+2-1 = ((m+1:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
    unfold laplaceIntegrand
    rw [show ((m:ℝ)+1)*1*(1-s) = ((m:ℝ)+1) + (-((m:ℝ)+1) * s) by ring, Real.exp_add]
    ring
  have hI : IntegrableOn (fun s => Real.exp ((m:ℝ)+1) *
      (Real.exp (-((m:ℝ)+1) * s) * s ^ ((m:ℝ)+2-1))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_mul_rpow_sub_one hs hz).const_mul _
  refine ⟨hI.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_exp_neg_mul_mul_rpow_sub_one hs hz,
    show (m:ℝ)+2 = ((m+1:ℕ):ℝ)+1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg hz.le, show ((m+1:ℕ):ℝ)+1 = ((m+2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]

/-- `φ` decreases on `(-1, 0]`: `φ(t-1) ≤ φ(s-1)` for `0 < s ≤ t ≤ 1`. -/
theorem phi_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    phi (t-1) ≤ phi (s-1) := by
  have ht0 : 0 < t := hs.trans_le hst
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hs)
  rw [Real.log_div ht0.ne' hs.ne', inv_div] at h
  unfold phi
  simp only [add_sub_cancel]
  have h2 : 0 ≤ (t - s) * (1/t - 1) := mul_nonneg (by linarith) (by
    rw [sub_nonneg, le_div_iff₀ ht0]; linarith)
  have h3 : s/t = 1 - (t-s)/t := by field_simp; ring
  have h4 : (t-s)/t = (t-s)*(1/t) := by ring
  nlinarith

/-- Left tail: `∫₀ᵗ F ≤ t e^{-n φ(t-1)}` for `0 < t ≤ 1`. -/
theorem left_tail (m : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ ∫ s in (0:ℝ)..t, laplaceIntegrand m 1 s ∧
      ∫ s in (0:ℝ)..t, laplaceIntegrand m 1 s ≤ t * Real.exp (-((m:ℝ)+1) * phi (t-1)) := by
  have hc : Continuous (laplaceIntegrand m 1) := by unfold laplaceIntegrand; fun_prop
  refine ⟨intervalIntegral.integral_nonneg ht0.le fun s hs => laplaceIntegrand_nonneg m 1 hs.1, ?_⟩
  have := intervalIntegral.integral_mono_on ht0.le (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    (g := fun _ => Real.exp (-((m:ℝ)+1) * phi (t-1))) fun s hs => by
      rcases hs.1.eq_or_lt with h | h
      · subst h; simp [laplaceIntegrand]; positivity
      · have := laplaceIntegrand_one_add m (u := s-1) (by linarith)
        rw [add_sub_cancel] at this
        rw [this, Real.exp_le_exp]
        have := phi_anti h hs.2 ht1
        nlinarith [show (0:ℝ) ≤ (m:ℝ)+1 by positivity]
  simpa using this

/-- Right tail: `∫_{1+a}^∞ F ≤ e^{-n φ(a)} (1+a)/(n a)` for `a > 0`. -/
theorem right_tail (m : ℕ) {a : ℝ} (ha : 0 < a) :
    0 ≤ ∫ s in Ioi (1+a), laplaceIntegrand m 1 s ∧ ∫ s in Ioi (1+a), laplaceIntegrand m 1 s ≤
      Real.exp (-((m:ℝ)+1) * phi a) * ((1+a)/(((m:ℝ)+1)*a)) := by
  set n : ℝ := (m:ℝ)+1 with hn
  have hn0 : 0 < n := by positivity
  set t := 1+a with ht
  have ht0 : 0 < t := by linarith
  set θ := a/t with hθ
  have hθ0 : 0 < θ := div_pos ha ht0
  have hFi : IntegrableOn (laplaceIntegrand m 1) (Ioi t) :=
    (integral_laplaceIntegrand_Ioi m).1.mono_set (Ioi_subset_Ioi ht0.le)
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun s hs =>
    laplaceIntegrand_nonneg m 1 (ht0.trans hs).le, ?_⟩
  set C := Real.exp (-n * phi a + n*θ*t) with hC
  have hgi : IntegrableOn (fun s => C * Real.exp ((-(n*θ)) * s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (by nlinarith) t).const_mul C
  have hle := setIntegral_mono_on hFi hgi measurableSet_Ioi fun s (hs : t < s) => by
    have hs0 : 0 < s := ht0.trans hs
    have h1 := laplaceIntegrand_one_add m (u := s-1) (by linarith)
    rw [add_sub_cancel] at h1
    rw [h1, hC, ← Real.exp_add, Real.exp_le_exp]
    have h2 := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
    rw [Real.log_div hs0.ne' ht0.ne'] at h2
    have h3 : phi (s-1) - phi a ≥ θ * (s - t) := by
      unfold phi
      rw [show 1 + (s-1) = s by ring, ← ht]
      have : s/t - 1 = (s - t) - θ*(s-t) := by rw [hθ, ht]; field_simp; ring
      linarith
    nlinarith
  rw [integral_const_mul, integral_exp_mul_Ioi (by nlinarith) t, hC] at hle
  refine hle.trans (le_of_eq ?_)
  rw [neg_div_neg_eq, mul_div_assoc', ← Real.exp_add, show -n * phi a + n*θ*t + -(n*θ)*t =
    -n * phi a by ring, hθ]
  field_simp

/-- The exact decomposition behind 8.11.16: the Gaussian integral after the saddle substitution
plus exponentially small boundary terms. -/
theorem one_decomp {U : ℝ → ℝ} {v₀ : ℝ} (hv₀ : 0 < v₀) (hU0 : U 0 = 0)
    (hd : ∀ v ∈ Icc (-v₀) v₀, HasDerivAt U (deriv U v) v ∧ ContinuousAt (deriv U) v ∧
      -1/2 < U v ∧ phi (U v) = v^2/2) (ha : 0 < U v₀) (m : ℕ) :
    ((m:ℝ)+1)*1 * (∫ s in (0:ℝ)..1, laplaceIntegrand m 1 s) -
        (m+1).factorial * Real.exp ((m:ℝ)+1) / (2*((m:ℝ)+1)^(m+1)) =
      ((m:ℝ)+1)^2/2 * (∫ v in (0:ℝ)..v₀, Real.exp (-((m:ℝ)+1) * v^2/2) * (v * (-U (-v) - U v))) +
      ((m:ℝ)+1)/2 * ((∫ s in (0:ℝ)..(1 + U (-v₀)), laplaceIntegrand m 1 s) -
        (∫ s in Ioi (1 + U v₀), laplaceIntegrand m 1 s) +
        Real.exp (-((m:ℝ)+1) * v₀^2/2) * (-U (-v₀) - U v₀)) := by
  set n : ℝ := (m:ℝ)+1 with hn
  set F := laplaceIntegrand m 1 with hF
  have hFc : Continuous F := by rw [hF]; unfold laplaceIntegrand; fun_prop
  set g : ℝ → ℝ := fun v => Real.exp (-n * v^2/2) with hg
  have hgd : ∀ v, HasDerivAt g (-n * v * g v) v := fun v => by
    have := (((hasDerivAt_pow 2 v).const_mul (-n)).div_const 2).exp
    convert this using 1
    simp only [hg]; push_cast; ring
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hUc : ContinuousOn U (Icc (-v₀) v₀) := fun v hv =>
    (hd v hv).1.continuousAt.continuousWithinAt
  have hU'c : ContinuousOn (deriv U) (Icc (-v₀) v₀) := fun v hv =>
    (hd v hv).2.1.continuousWithinAt
  have hIcc1 : uIcc (-v₀) 0 ⊆ Icc (-v₀) v₀ := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hv₀.le
  have hIcc2 : uIcc 0 v₀ ⊆ Icc (-v₀) v₀ := by
    rw [uIcc_of_le hv₀.le]; exact Icc_subset_Icc (by linarith) le_rfl
  have hFU : ∀ v ∈ Icc (-v₀) v₀, F (1 + U v) = g v := fun v hv => by
    rw [hF, laplaceIntegrand_one_add m (by linarith [(hd v hv).2.2.1]), (hd v hv).2.2.2, hg]
    congr 1; ring
  -- substitution
  have hsub : ∀ {a b : ℝ}, uIcc a b ⊆ Icc (-v₀) v₀ →
      ∫ v in a..b, g v * deriv U v = ∫ s in (1 + U a)..(1 + U b), F s := by
    intro a b hab
    rw [← intervalIntegral.integral_comp_mul_deriv (f := fun v => 1 + U v) (f' := deriv U)
      (fun x hx => ((hd x (hab hx)).1.const_add 1)) (hU'c.mono hab) hFc]
    refine intervalIntegral.integral_congr fun v hv => ?_
    simp only [Function.comp_apply, hFU v (hab hv)]
  -- integration by parts
  have hibp : ∀ {a b : ℝ}, uIcc a b ⊆ Icc (-v₀) v₀ →
      ∫ v in a..b, g v * deriv U v = g b * U b - g a * U a - ∫ v in a..b, (-n * v * g v) * U v := by
    intro a b hab
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hgd x)
      (fun x hx => (hd x (hab hx)).1)
      ((by fun_prop : Continuous fun v => -n * v * g v).intervalIntegrable _ _)
      ((hU'c.mono hab).intervalIntegrable)
  have h1 := hsub hIcc1
  have h2 := hsub hIcc2
  rw [hibp hIcc1] at h1
  rw [hibp hIcc2] at h2
  rw [hU0, add_zero] at h1 h2
  -- reflection
  have hrefl : ∫ v in (-v₀)..0, (-n * v * g v) * U v = ∫ v in (0:ℝ)..v₀,
      (n * v * g v) * U (-v) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := v₀)
      (fun v => (-n * v * g v) * U v)
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [hg]; ring_nf
  rw [hrefl] at h1
  -- the Gaussian integral
  have hUc2 : ContinuousOn U (uIcc 0 v₀) := hUc.mono hIcc2
  have hUn : ContinuousOn (fun v => U (-v)) (uIcc 0 v₀) := hUc.comp continuousOn_neg
    (fun v hv => by
      rw [uIcc_of_le hv₀.le] at hv
      exact ⟨by linarith [hv.2], by linarith [hv.1]⟩)
  have hi1 : IntervalIntegrable (fun v => (n * v * g v) * U (-v)) volume 0 v₀ :=
    ((by fun_prop : Continuous fun v => n * v * g v).continuousOn.mul hUn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun v => (-n * v * g v) * U v) volume 0 v₀ :=
    ((by fun_prop : Continuous fun v => -n * v * g v).continuousOn.mul hUc2).intervalIntegrable
  have hI : n * ∫ v in (0:ℝ)..v₀, Real.exp (-n * v^2/2) * (v * (-U (-v) - U v)) =
      -(∫ v in (0:ℝ)..v₀, (n * v * g v) * U (-v)) + ∫ v in (0:ℝ)..v₀, (-n * v * g v) * U v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add (f := fun v => -((n * v * g v) * U (-v))) hi1.neg hi2]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [hg]; ring
  -- splitting the integrals
  obtain ⟨hFi, hFI⟩ := integral_laplaceIntegrand_Ioi m
  have hb1 : 0 < 1 + U (-v₀) := by linarith [(hd (-v₀) ⟨le_rfl, by linarith⟩).2.2.1]
  have ha1 : (1:ℝ) ≤ 1 + U v₀ := by linarith
  have hs1 : ∫ s in (0:ℝ)..1, F s = (∫ s in (0:ℝ)..(1 + U (-v₀)), F s) +
      ∫ s in (1 + U (-v₀))..1, F s :=
    (intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _)).symm
  have hs2 : ∫ s in Ioi (0:ℝ), F s = (∫ s in (0:ℝ)..1, F s) + ((∫ s in (1:ℝ)..(1 + U v₀), F s) +
      ∫ s in Ioi (1 + U v₀), F s) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hFi.mono_set Ioc_subset_Ioi_self) (hFi.mono_set (Ioi_subset_Ioi
      zero_le_one)), ← Ioc_union_Ioi_eq_Ioi ha1, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hFi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
      (hFi.mono_set (Ioi_subset_Ioi (by linarith))), intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le ha1]
  have hfac : ((m+1).factorial : ℝ) * Real.exp n / (2 * n^(m+1)) =
      n/2 * ∫ s in Ioi (0:ℝ), F s := by
    rw [hF, hFI]
    have : (0:ℝ) < n := by positivity
    field_simp
    ring
  rw [hfac, hs2, hs1]
  have hg0 : g 0 = 1 := by simp [hg]
  have hgv : g v₀ = Real.exp (-n * v₀^2/2) := rfl
  have hgv' : g (-v₀) = Real.exp (-n * v₀^2/2) := by simp [hg]
  rw [hgv', hg0] at h1
  rw [hgv, hg0] at h2
  linear_combination (n/2) * (h2 - h1 - hI)

/-- `x^{-(j+1)} = (x^{j+1})⁻¹` for `x > 0`. -/
theorem rpow_neg_succ {x : ℝ} (hx : 0 < x) (j : ℕ) : x ^ (-((j:ℝ)+1)) = (x^(j+1))⁻¹ := by
  rw [Real.rpow_neg hx.le, show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]

/-- `n e^{-n κ} = O(n^{-N})`. -/
theorem exp_small {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((m:ℝ)+1) * Real.exp (-((m:ℝ)+1) * κ) ≤
      κ⁻¹^(N+1) * (((m:ℝ)+1)^N)⁻¹ := by
  have h1 : Tendsto (fun m : ℕ => ((m:ℝ)+1) * κ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hκ
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N+1)).comp h1
  filter_upwards [h2.eventually (ge_mem_nhds (zero_lt_one))] with m hm
  simp only [Function.comp_apply] at hm
  have hn : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [← mul_le_mul_iff_of_pos_left (pow_pos hκ (N+1)),
    ← mul_le_mul_iff_of_pos_left (pow_pos hn N)]
  calc ((m:ℝ)+1)^N * (κ^(N+1) * (((m:ℝ)+1) * Real.exp (-((m:ℝ)+1) * κ)))
      = (((m:ℝ)+1) * κ)^(N+1) * Real.exp (-(((m:ℝ)+1) * κ)) := by
        rw [mul_pow, show -(((m:ℝ)+1) * κ) = -((m:ℝ)+1) * κ by ring]; ring
    _ ≤ 1 := hm
    _ = ((m:ℝ)+1)^N * (κ^(N+1) * (κ⁻¹^(N+1) * (((m:ℝ)+1)^N)⁻¹)) := by
      rw [inv_pow]; field_simp

end IncompleteGammaAsymptotics

/-- Estimate under the stated parameter and domain assumptions: `∃ c : ℕ → ℂ, (∀ n < 4, c
n=([-2/3,4/135,-8/2835,-16/8505] : List ℂ)[n]!) ∧ HasAsymptoticExpansion atTop (fun j (n : ℕ)
=> (n+1 : ℂ)^(-(j : ℤ))) c (fun n => expPartialSumRemainderS (n+1) 1-(n+1).factorial*exp (n+1
: ℂ)/(2*(n+1 : ℂ)^(n+1)))`. -/
@[dlmf 8.11.E16]
theorem expPartialSumRemainderS_one_asymptotic  :
    ∃ c : ℕ → ℂ, (∀ n < 4, c n=([-2/3, 4/135, -8/2835, -16/8505] : List ℂ)[n]!) ∧
        HasAsymptoticExpansion atTop (fun j (n : ℕ) => (n+1 : ℂ)^(-(j : ℤ))) c
        (fun n => expPartialSumRemainderS (n+1) 1-(n+1).factorial*exp
        (n+1 : ℂ)/(2*(n+1 : ℂ)^(n+1))) := by
  obtain ⟨U, p, v₀, hv₀, hp, hc, hd, hb, ha⟩ := saddle_substitution
  have hc0 : p.coeff 0 = 0 := (hc 0 (by norm_num)).trans (by simp [inverseCoeff])
  have hU0 : U 0 = 0 := by rw [← hp.coeff_zero 1]; exact hc0
  have hUc : ContinuousOn U (Icc (-v₀) v₀) := fun v hv =>
    (hd v hv).1.continuousAt.continuousWithinAt
  set γ : ℕ → ℝ := fun j => Real.Gamma ((j:ℝ)+1) * (2^j * (-2 * p.coeff (2*j))) with hγ
  have hγ0 : γ 0 = 0 := by simp [hγ, hc0]
  have hγs : ∀ k, γ (k+1) / 2 = -((k+1).factorial : ℝ) * 2^(k+1) * p.coeff (2*k+2) := by
    intro k
    simp only [hγ]
    rw [show ((k+1:ℕ):ℝ)+1 = ((k+1:ℕ):ℝ)+1 from rfl, Real.Gamma_nat_eq_factorial,
      show 2*(k+1) = 2*k+2 by ring]
    ring
  have H := LaplaceSaddle.hasAsymptoticExpansion_gauss_analytic hp hv₀ hUc
  refine ⟨fun k => ((γ (k+1) / 2 : ℝ) : ℂ), ?_, ?_⟩
  · intro k hk
    interval_cases k <;>
      norm_num [hγs, hc 2 (by norm_num), hc 4 (by norm_num), hc 6 (by norm_num),
        hc 8 (by norm_num), inverseCoeff, Nat.factorial]
  intro N
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨C, hC⟩ := ((H (N+1)).comp_tendsto hnat).bound
  set κ : ℝ := v₀^2/2 with hκ
  have hκ0 : 0 < κ := by positivity
  set a := U v₀
  set b := U (-v₀)
  set K : ℝ := (1 + b) + (1 + a)/a + |-b - a| with hK
  have hφb : phi b = κ := by
    rw [(hd (-v₀) ⟨le_rfl, by linarith⟩).2.2.2]; ring
  have hφa : phi a = κ := (hd v₀ ⟨by linarith, le_rfl⟩).2.2.2
  have hb1 : 0 < 1 + b := by linarith [(hd (-v₀) ⟨le_rfl, by linarith⟩).2.2.1]
  refine IsBigO.of_bound (C/2 + K/2 * κ⁻¹^(N+1)) ?_
  filter_upwards [hC, exp_small hκ0 N] with m hCm hEm
  simp only [Function.comp_apply] at hCm
  set n : ℝ := (m:ℝ)+1 with hn
  have hn0 : 0 < n := by positivity
  have hn1 : 1 ≤ n := by simp [hn]
  have hdec := one_decomp hv₀ hU0 hd ha m
  obtain ⟨hL0, hL1⟩ := left_tail m hb1 (by linarith)
  obtain ⟨hR0, hR1⟩ := right_tail m ha
  rw [add_sub_cancel_left, hφb] at hL1
  rw [hφa] at hR1
  set I := ∫ v in (0:ℝ)..v₀, Real.exp (-n * v^2/2) * (v * (-U (-v) - U v))
  set TL := ∫ s in (0:ℝ)..(1 + b), laplaceIntegrand m 1 s
  set TR := ∫ s in Ioi (1 + a), laplaceIntegrand m 1 s
  set E := Real.exp (-n * κ) with hE
  have hE' : Real.exp (-n * v₀^2/2) = E := by rw [hE, hκ]; congr 1; ring
  rw [hE'] at hdec
  -- the real form of the function
  have hfun : expPartialSumRemainderS (m+1) 1 - ((m+1).factorial : ℂ) * Complex.exp ((m:ℂ)+1) /
      (2*((m:ℂ)+1)^(m+1)) = ((n^2/2 * I + n/2 * (TL - TR + E * (-b - a)) : ℝ) : ℂ) := by
    rw [← hdec, expPartialSumRemainderS_eq]
    push_cast
    rfl
  have hsumC : ∑ j ∈ Finset.range N, ((m:ℂ)+1)^(-(j:ℤ)) • (((γ (j+1) / 2 : ℝ)) : ℂ) =
      ((∑ j ∈ Finset.range N, (n^j)⁻¹ * (γ (j+1) / 2) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_neg, zpow_natCast, smul_eq_mul, hn]
    push_cast
    ring
  have hsumR : ∑ j ∈ Finset.range N, (n^j)⁻¹ * (γ (j+1) / 2) =
      n^2/2 * ∑ j ∈ Finset.range (N+1), n ^ (-((j:ℝ)+1)) • γ j := by
    rw [Finset.sum_range_succ', hγ0, smul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, rpow_neg_succ hn0 (j+1)]
    field_simp
    ring
  have hnorm : ‖((m:ℂ)+1)^(-(N:ℤ))‖ = (n^N)⁻¹ := by
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow,
      show ‖(m:ℂ)+1‖ = (m:ℝ)+1 by exact_mod_cast Complex.norm_natCast (m+1)]
  rw [rpow_neg_succ hn0 (N+1), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (pow_pos hn0 _))] at hCm
  rw [hfun, hsumC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsumR, hnorm]
  set T := TL - TR + E * (-b - a) with hT
  set Ss := ∑ j ∈ Finset.range (N+1), n ^ (-((j:ℝ)+1)) • γ j
  have hEp : 0 < E := Real.exp_pos _
  have hK0 : 0 ≤ K := by
    rw [hK]; have := div_pos (by linarith : 0 < 1 + a) ha; positivity
  have hTb : |T| ≤ K * E := by
    have h1 : (1+a)/(n*a) ≤ (1+a)/a :=
      div_le_div_of_nonneg_left (by linarith) ha (by nlinarith)
    have h2 := hR1.trans (mul_le_mul_of_nonneg_left h1 hEp.le)
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self (-b - a)) hEp.le
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (-b - a)) hEp.le
    have h5 : K*E = (1+b)*E + E*((1+a)/a) + E*|-b-a| := by rw [hK]; ring
    have h6 : 0 ≤ (1+b)*E := by positivity
    have h7 : 0 ≤ E*((1+a)/a) := mul_nonneg hEp.le (div_pos (by linarith) ha).le
    rw [abs_le]; constructor <;> linarith
  calc |n^2/2 * I + n/2 * T - n^2/2 * Ss| = |n^2/2 * (I - Ss) + n/2 * T| := by ring_nf
    _ ≤ n^2/2 * |I - Ss| + n/2 * |T| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < n^2/2),
        abs_of_pos (by positivity : (0:ℝ) < n/2)]
    _ ≤ n^2/2 * (C * (n^(N+1+1))⁻¹) + K/2 * (n * E) := by
      have := mul_le_mul_of_nonneg_left hTb (by positivity : (0:ℝ) ≤ n/2)
      exact add_le_add (mul_le_mul_of_nonneg_left hCm (by positivity))
        (this.trans (le_of_eq (by ring)))
    _ ≤ n^2/2 * (C * (n^(N+1+1))⁻¹) + K/2 * (κ⁻¹^(N+1) * (n^N)⁻¹) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hEm (by positivity))
    _ = (C/2 + K/2 * κ⁻¹^(N+1)) * (n^N)⁻¹ := by
      field_simp
      ring

/-- Estimate under the stated parameter and domain assumptions: `∃ c : ℕ → ℂ, (∀ n < 5, c
n=([-1/2,1/8,1/32,-1/128,-13/512] : List ℂ)[n]!) ∧ HasAsymptoticExpansion atTop (fun j (n : ℕ)
=> (n+1 : ℂ)^(-(j : ℤ))) c (fun n => expPartialSumRemainderS (n+1) (-1))`. -/
@[dlmf 8.11.E17]
theorem expPartialSumRemainderS_neg_one_asymptotic  :
    ∃ c : ℕ → ℂ, (∀ n < 5, c n=([-1/2, 1/8, 1/32, -1/128, -13/512] : List ℂ)[n]!) ∧
        HasAsymptoticExpansion atTop (fun j (n : ℕ) => (n+1 : ℂ)^(-(j : ℤ))) c
        (fun n => expPartialSumRemainderS (n+1) (-1)) := by
  refine ⟨fun k => (remainderCoeff k (-1) : ℂ), ?_, ?_⟩
  · intro n hn
    interval_cases n <;>
      norm_num [remainderCoeff, ibpRational, ibpPoly, Polynomial.derivative_mul]
  · intro N
    obtain ⟨C, hC⟩ := expPartialSumRemainderS_sub_sum_le N (δ := 1) one_pos
    refine IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    have hm : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hsum : ∑ j ∈ Finset.range N, ((n:ℂ)+1)^(-(j:ℤ)) • (remainderCoeff j (-1) : ℂ) =
        ∑ k ∈ Finset.range N, (remainderCoeff k (-1) : ℂ)/((n:ℂ)+1)^k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
    rw [hsum]
    dsimp only
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow,
      show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by exact_mod_cast Complex.norm_natCast (n+1), ← one_div]
    exact hC n (-1) (by norm_num)

/-- The coefficients d_k(x). -/
@[expose,
  dlmf 8.11.E19]
def expPartialSumRemainderCoeff (k : ℕ) (x : ℝ) : ℂ :=
  if k=0 then x/(1-x) else (-1 : ℂ)^k*(incGammaLambdaPolynomial k).eval (x : ℂ)/(1-x : ℂ)^(2*k+1)

namespace IncompleteGammaAsymptotics

/-- `b_k = X p_k` for `k ≥ 1`. -/
theorem lambdaPoly_eq {k : ℕ} (hk : 1 ≤ k) :
    incGammaLambdaPolynomial k = Polynomial.X * (ibpPoly k).map (algebraMap ℝ ℂ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [incGammaLambdaPolynomial, ibpPoly]
  | succ k hk ih =>
    rw [incGammaLambdaPolynomial, ih, ibpPoly]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_C, Polynomial.derivative_map]
    simp
    ring

/-- `b_k(x) = x p_k(x)` for `k ≥ 1`, evaluated at a real point. -/
theorem lambdaPoly_eval {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (incGammaLambdaPolynomial k).eval (x : ℂ) = x * (((ibpPoly k).eval x : ℝ) : ℂ) := by
  rw [lambdaPoly_eq hk, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_map,
    show (x:ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval₂_at_apply]
  rfl

/-- The coefficients `d_k(x)` of 8.11.19 in terms of `h_k`. -/
theorem coeff_eq (k : ℕ) {x : ℝ} (hx : x ≠ 1) :
    expPartialSumRemainderCoeff k x = (remainderCoeff k x : ℂ) := by
  unfold remainderCoeff
  have hx1 : (1:ℂ) - x ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hx.symm
  unfold expPartialSumRemainderCoeff
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ibpRational_zero]
  · simp only [hk.ne', ↓reduceIte]
    rw [lambdaPoly_eval hk, ibpRational]
    push_cast
    rw [pow_succ]
    field_simp

end IncompleteGammaAsymptotics

/-- Estimate under the stated parameter and domain assumptions: `IsBigO (comap (fun p : ℕ × ℝ =>
p.1) atTop ⊓ 𝓟 {p : ℕ × ℝ | p.2 ≤ 1-δ}) (fun p => expPartialSumRemainderS (p.1+1) p.2-∑ k ∈
Finset.range N, expPartialSumRemainderCoeff k p.2/(p.1+1 : ℂ)^k) (fun p => (p.1+1 : ℝ)^(-(N :
ℤ)))`. -/
@[dlmf 8.11.E18]
theorem expPartialSumRemainderS_uniform_asymptotic {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    IsBigO (comap (fun p : ℕ × ℝ => p.1) atTop ⊓ 𝓟 {p : ℕ × ℝ | p.2 ≤ 1-δ})
        (fun p => expPartialSumRemainderS (p.1+1) p.2-∑ k ∈ Finset.range N,
        expPartialSumRemainderCoeff k p.2/(p.1+1 : ℂ)^k) (fun p => (p.1+1 : ℝ)^(-(N : ℤ))) := by
  obtain ⟨C, hC⟩ := expPartialSumRemainderS_sub_sum_le N hδ
  refine IsBigO.of_bound C ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
  have hp' : p.2 ≠ 1 := fun h => by have : p.2 ≤ 1-δ := hp; linarith
  rw [Finset.sum_congr rfl fun k _ => by rw [coeff_eq k hp']]
  have hm : (0:ℝ) < (p.1:ℝ)+1 := by positivity
  rw [Real.norm_eq_abs, zpow_neg, zpow_natCast, abs_inv, abs_of_pos (by positivity), ← one_div]
  exact hC p.1 p.2 hp

end DLMF.Confluent
end
