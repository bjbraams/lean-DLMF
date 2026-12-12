/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.AsymptoticTools
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import Mathlib.Analysis.Calculus.ParametricIntegral
import DLMFMathlib.Analysis.Calculus.ParametricIntervalIntegralContinuous
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifted-contour bounds for the positive-order Anger remainder (DLMF 11.11.8)

For `z = λν`, shifting the Laplace contour to `Im t = -arg ν` gives an absolutely
convergent representation across closed subsectors of the principal cut plane. The short
vertical leg and the horizontal tail both have uniform decay when `λ ≥ 1`.
In the right half-plane the real ray gives the corresponding bound for `λ > 0`.

## Main result

* `ScaledAnger.exists_order_pos_derivative_bound`: the scaled Anger differential equation
  and bounds for all complex scale derivatives, deduced from integrable majorants and
  Cauchy's estimates on a disc about the positive real scale.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics Metric
open scoped Real Topology Interval ContDiff

namespace DLMF.Struve.ScaledAnger

/-- Phase in the Anger integral. -/
private def exponent (ν z t : ℂ) : ℂ := ν * t + z * sinh t

/-- Exponential density of the contour integral. -/
private def density (ν z t : ℂ) : ℂ := exp (-exponent ν z t)

/-- Point on the translated horizontal ray. -/
private def horizontalPoint (θ x : ℝ) : ℂ := (x : ℂ) + (θ : ℂ) * I

/-- Moment density on the translated ray. -/
private def horizontalMomentIntegrand (ν : ℂ) (θ : ℝ) (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (-sinh (horizontalPoint θ x)) ^ n * density ν z (horizontalPoint θ x)

/-- Moment along the horizontal ray. -/
private def horizontalMoment (ν : ℂ) (θ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), horizontalMomentIntegrand ν θ n z x

/-- Moment density along the vertical connector. -/
private def verticalMomentIntegrand (ν : ℂ) (n : ℕ) (z : ℂ) (y : ℝ) : ℂ :=
  (-sinh ((y : ℂ) * I)) ^ n * density ν z ((y : ℂ) * I)

/-- Integral over the connector and translated ray. -/
private def contourIntegral (ν : ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  (horizontalMoment ν θ 0 z + I * ∫ y in (0 : ℝ)..θ, verticalMomentIntegrand ν 0 z y) / π

/-- Hyperbolic sine on the translated ray. -/
private theorem sinh_horizontalPoint (θ x : ℝ) :
    sinh (horizontalPoint θ x) = exp ((θ : ℂ) * I) * Real.sinh x +
      I * Real.sin θ * Real.exp (-x) := by
  rw [horizontalPoint, sinh_add, sinh_mul_I, cosh_mul_I, exp_mul_I, ofReal_sinh,
    ofReal_sin, ofReal_exp, ofReal_neg, ← cosh_sub_sinh]
  ring

/-- Norm estimate for the translated hyperbolic sine. -/
private theorem norm_sinh_horizontalPoint_le {θ x : ℝ} (hx : 0 ≤ x) :
    ‖sinh (horizontalPoint θ x)‖ ≤ 1 + Real.sinh x := by
  rw [sinh_horizontalPoint]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, norm_I,
    Real.norm_eq_abs, Real.abs_exp]
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hs : |Real.sin θ| * Real.exp (-x) ≤ 1 := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (Real.exp_pos _).le).trans
        (by simpa only [one_mul] using he)
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 hx)]
  linarith

/-- The real phase on the translated ray admits a hyperbolic lower bound. -/
private theorem re_exponent_horizontalPoint_lower {ν z : ℂ} {θ x : ℝ} {a B : ℝ}
    (hx : 0 ≤ x) (ha : a ≤ (z * exp ((θ : ℂ) * I)).re) (hB : ‖z‖ ≤ B) :
    a * Real.sinh x - ‖ν‖ * x - (‖ν‖ * |θ| + B) ≤
      (exponent ν z (horizontalPoint θ x)).re := by
  have hn := neg_le_of_abs_le (abs_re_le_norm ν)
  have hv : -(‖ν‖ * |θ|) ≤ (ν * ((θ : ℂ) * I)).re := by
    have h := neg_le_of_abs_le (abs_re_le_norm (ν * ((θ : ℂ) * I)))
    simpa [norm_mul, norm_real, norm_I, Real.norm_eq_abs] using h
  have hnz : -B ≤ (z * (I * (Real.sin θ : ℂ) * (Real.exp (-x) : ℂ))).re := by
    have h := neg_le_of_abs_le (abs_re_le_norm
      (z * (I * (Real.sin θ : ℂ) * (Real.exp (-x) : ℂ))))
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hs : |Real.sin θ| * Real.exp (-x) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (Real.exp_pos _).le).trans
        (by simpa only [one_mul] using he)
    simp only [norm_mul, norm_real, norm_I, Real.norm_eq_abs, Real.abs_exp, one_mul] at h
    have h2 := mul_le_mul_of_nonneg_left hs (norm_nonneg z)
    linarith
  have h1 := mul_le_mul_of_nonneg_right hn hx
  have h2 := mul_le_mul_of_nonneg_right ha (Real.sinh_nonneg_iff.2 hx)
  have hm (w : ℂ) (u : ℝ) : (w * (u : ℂ)).re = w.re * u := by simp [mul_re]
  rw [exponent, sinh_horizontalPoint, mul_add, add_re, add_re,
    show ν * horizontalPoint θ x = ν * x + ν * ((θ : ℂ) * I) by
      simp only [horizontalPoint, mul_add], add_re, hm, ← mul_assoc z, hm]
  linarith

/-- Hyperbolic sine eventually dominates the square. -/
private theorem eventually_quadratic_le_sinh : ∀ᶠ x : ℝ in atTop, x ^ 2 ≤ Real.sinh x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop (3 : ℝ))] with x hx h
  change 3 ≤ Real.exp x / x ^ 2 at h
  have hp : 0 < x ^ 2 := pow_pos (by linarith) 2
  have h₁ := (le_div_iff₀ hp).mp h
  have h₂ : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h₃ : 1 ≤ x ^ 2 := one_le_pow₀ hx
  rw [Real.sinh_eq]
  linarith

/-- Positive multiples of hyperbolic sine eventually dominate linear functions. -/
private theorem eventually_linear_le_sinh (A b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, A * x ≤ b * Real.sinh x := by
  filter_upwards [eventually_quadratic_le_sinh, eventually_ge_atTop (max 0 (A / b))]
    with x h₁ h₂
  have hx : 0 ≤ x := (le_max_left _ _).trans h₂
  have hAx : A ≤ b * x := by
    have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h₂)
    linarith
  calc
    A * x ≤ (b * x) * x := mul_le_mul_of_nonneg_right hAx hx
    _ = b * x ^ 2 := by ring
    _ ≤ b * Real.sinh x := mul_le_mul_of_nonneg_left h₁ hb.le

/-- An exponential tail bound gives integrability on the positive half-line. -/
private theorem integrableOn_of_eventually_exp_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hC : Continuous f) {K : ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ‖f x‖ ≤ K * Real.exp (-x)) : IntegrableOn f (Ioi 0) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  let r := max R 1
  have hr : 0 ≤ r := le_trans zero_le_one (le_max_right _ _)
  rw [← Ioc_union_Ioi_eq_Ioi hr, integrableOn_union]
  refine ⟨(hC.intervalIntegrable 0 r).1, ?_⟩
  have hI := (exp_neg_integrableOn_Ioi r zero_lt_one).const_mul K
  refine hI.mono' hC.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa using hR x (le_trans (le_max_left _ _) hx.le)

/-- Differentiation raises the horizontal moment index. -/
private theorem hasDerivAt_horizontalMomentIntegrand (ν : ℂ) (θ : ℝ) (n : ℕ)
    (z : ℂ) (x : ℝ) : HasDerivAt (fun z => horizontalMomentIntegrand ν θ n z x)
      (horizontalMomentIntegrand ν θ (n + 1) z x) z := by
  let t := horizontalPoint θ x
  have h : HasDerivAt (fun z => exponent ν z t) (sinh t) z := by
    simpa only [exponent, id_eq, one_mul] using
      ((hasDerivAt_id z).mul_const (sinh t)).const_add (ν * t)
  have hd : HasDerivAt (fun z => -exponent ν z t) (-sinh t) z := h.neg
  change HasDerivAt (fun z => (-sinh t) ^ n * density ν z t)
    ((-sinh t) ^ (n + 1) * density ν z t) z
  have he : (-sinh t) ^ n * (exp (-exponent ν z t) * -sinh t) =
      (-sinh t) ^ (n + 1) * density ν z t := by
    rw [pow_succ, density]
    ring
  rw [← he]
  exact hd.cexp.const_mul _

/-- Uniform integrable bound for the horizontal moments. -/
private theorem horizontalMajorant (ν : ℂ) (θ : ℝ) (n : ℕ) {a B : ℝ} (ha : 0 < a) :
    ∃ majorant : ℝ → ℝ, IntegrableOn majorant (Ioi 0) ∧
      ∀ z : ℂ, a ≤ (z * exp ((θ : ℂ) * I)).re → ‖z‖ ≤ B → ∀ x ≥ 0,
        ‖horizontalMomentIntegrand ν θ n z x‖ ≤ majorant x := by
  let K := (2 : ℝ) ^ n * Real.exp (‖ν‖ * |θ| + B)
  let majorant (x : ℝ) := K * Real.exp ((‖ν‖ + n) * x - a * Real.sinh x)
  have hC : Continuous majorant := by dsimp [majorant]; fun_prop
  refine ⟨majorant, integrableOn_of_eventually_exp_bound (K := K) hC ?_, ?_⟩
  · filter_upwards [eventually_linear_le_sinh (‖ν‖ + n + 1) a ha] with x hx
    rw [Real.norm_of_nonneg (by dsimp [majorant, K]; positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [K]; positivity)
    linarith
  · intro z hz hB x hx
    have hs : ‖sinh (horizontalPoint θ x)‖ ≤ 2 * Real.exp x := by
      refine norm_sinh_horizontalPoint_le hx |>.trans ?_
      have he := Real.one_le_exp hx
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-x)]
    rw [horizontalMomentIntegrand, norm_mul, norm_pow, norm_neg, density, norm_exp, neg_re]
    calc
      _ ≤ (2 * Real.exp x) ^ n * Real.exp (-(exponent ν z (horizontalPoint θ x)).re) := by
        gcongr
      _ ≤ (2 * Real.exp x) ^ n * Real.exp
          (‖ν‖ * x + (‖ν‖ * |θ| + B) - a * Real.sinh x) := by
        gcongr
        linarith [re_exponent_horizontalPoint_lower (ν := ν) hx hz hB]
      _ = majorant x := by
        dsimp only [majorant, K]
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- Continuity of the horizontal moment density. -/
private theorem continuous_horizontalMomentIntegrand (ν : ℂ) (θ : ℝ) (n : ℕ) (z : ℂ) :
    Continuous (horizontalMomentIntegrand ν θ n z) := by
  unfold horizontalMomentIntegrand density exponent horizontalPoint
  fun_prop

/-- Absolute convergence of horizontal moments. -/
private theorem integrableOn_horizontalMomentIntegrand (ν : ℂ) (θ : ℝ) (n : ℕ) {z : ℂ}
    (hz : 0 < (z * exp ((θ : ℂ) * I)).re) :
    IntegrableOn (horizontalMomentIntegrand ν θ n z) (Ioi 0) := by
  obtain ⟨majorant, hI, hb⟩ := horizontalMajorant ν θ n (B := ‖z‖) hz
  refine hI.mono' (continuous_horizontalMomentIntegrand ν θ n z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hb z le_rfl le_rfl x hx.le

/-- Differentiation under the horizontal integral. -/
private theorem hasDerivAt_horizontalMoment (ν : ℂ) (θ : ℝ) (n : ℕ) {z : ℂ}
    (hz : 0 < (z * exp ((θ : ℂ) * I)).re) : HasDerivAt (horizontalMoment ν θ n)
      (horizontalMoment ν θ (n + 1) z) z := by
  let a := (z * exp ((θ : ℂ) * I)).re / 2
  have ha : 0 < a := half_pos hz
  let B := ‖z‖ + 1
  obtain ⟨majorant, hI, hb⟩ := horizontalMajorant ν θ (n + 1) (B := B) ha
  let U : Set ℂ := {w | a < (w * exp ((θ : ℂ) * I)).re ∧ ‖w‖ < B}
  have hU : U ∈ 𝓝 z := by
    have hopen : IsOpen U := (isOpen_lt continuous_const
      (by fun_prop : Continuous fun w : ℂ => (w * exp ((θ : ℂ) * I)).re)).inter
        (isOpen_lt continuous_norm continuous_const)
    exact hopen.mem_nhds ⟨half_lt_self hz, lt_add_one _⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := majorant)
    (F := horizontalMomentIntegrand ν θ n) (F' := horizontalMomentIntegrand ν θ (n + 1)) hU
    (.of_forall fun w => (continuous_horizontalMomentIntegrand ν θ n w).aestronglyMeasurable)
    (integrableOn_horizontalMomentIntegrand ν θ n hz)
    (continuous_horizontalMomentIntegrand ν θ (n + 1) z).aestronglyMeasurable ?_ hI
      (.of_forall fun x w _ => hasDerivAt_horizontalMomentIntegrand ν θ n w x)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
  exact hb w hw.1.le hw.2.le x hx.le

/-- Differentiability of the contour integral in its rotated half-plane. -/
private theorem differentiableOn_contourIntegral (ν : ℂ) (θ : ℝ) :
    DifferentiableOn ℂ (contourIntegral ν θ) {z | 0 < (z * exp ((θ : ℂ) * I)).re} := by
  intro z hz
  have hv : DifferentiableAt ℂ (fun w : ℂ =>
      ∫ y in (0 : ℝ)..θ, verticalMomentIntegrand ν 0 w y) z := by
    apply HasDerivAt.differentiableAt (f' := ∫ y in (0 : ℝ)..θ, verticalMomentIntegrand ν 1 z y)
    apply intervalIntegral.hasDerivAt_integral_of_continuous_uncurry
    · unfold Function.uncurry verticalMomentIntegrand density exponent; fun_prop
    · unfold Function.uncurry verticalMomentIntegrand density exponent; fun_prop
    · intro w y
      simpa only [horizontalMomentIntegrand, horizontalPoint, ofReal_zero, zero_add,
        verticalMomentIntegrand] using hasDerivAt_horizontalMomentIntegrand ν y 0 w 0
  exact (((hasDerivAt_horizontalMoment ν θ 0 hz).differentiableAt.add
    (hv.const_mul I)).div_const _).differentiableWithinAt

/-- Contour identity around a finite horizontal rectangle. -/
private theorem horizontal_rectangle (ν z : ℂ) (θ R : ℝ) :
    (∫ x in (0 : ℝ)..R, density ν z x) =
      (∫ x in (0 : ℝ)..R, density ν z (horizontalPoint θ x)) +
        I * (∫ y in (0 : ℝ)..θ, density ν z ((y : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..θ, density ν z (horizontalPoint y R)) := by
  have hd : Differentiable ℂ (density ν z) := by unfold density exponent; fun_prop
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (density ν z) 0
    (horizontalPoint θ R) hd.differentiableOn
  simp only [horizontalPoint, ofReal_re, ofReal_im, add_re, mul_re, I_re, I_im, mul_zero,
    zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add, zero_re, zero_im,
    ofReal_zero, smul_eq_mul] at h ⊢
  linear_combination h

/-- The integral on the distant vertical edge tends to zero. -/
private theorem tendsto_integral_horizontalFarEdge (ν z : ℂ) (θ : ℝ) {a : ℝ}
    (ha : 0 < a) (h : ∀ y ∈ uIcc 0 θ, a ≤ (z * exp ((y : ℂ) * I)).re) :
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..θ, density ν z (horizontalPoint y R)) atTop (𝓝 0) := by
  let K := Real.exp (‖ν‖ * |θ| + ‖z‖) * |θ|
  refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ => K * Real.exp (-R)) atTop (𝓝 0) by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K))
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_linear_le_sinh (‖ν‖ + 1) a ha]
    with R hR hL
  calc
    _ ≤ Real.exp (‖ν‖ * |θ| + ‖z‖) * Real.exp (-R) * |θ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      have hb := re_exponent_horizontalPoint_lower (ν := ν) hR (h y (uIoc_subset_uIcc hy))
        (le_rfl (a := ‖z‖))
      have hyθ := abs_le_abs_of_mem_uIcc_zero (uIoc_subset_uIcc hy)
      have hN := mul_le_mul_of_nonneg_left hyθ (norm_nonneg ν)
      rw [density, norm_exp, neg_re, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    _ = K * Real.exp (-R) := by simp only [K, sub_zero]; ring

/-- Shifted contour representation from the right half-plane. -/
private theorem angerA_eq_contourIntegral_of_right (ν z : ℂ) (θ : ℝ) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ uIcc 0 θ, a ≤ (z * exp ((y : ℂ) * I)).re) :
    angerA ν z = contourIntegral ν θ z := by
  have hz : 0 < z.re := by
    have := ha.trans_le (h 0 left_mem_uIcc)
    simpa using this
  have hzθ : 0 < (z * exp ((θ : ℂ) * I)).re := ha.trans_le (h θ right_mem_uIcc)
  have h₀ : IntegrableOn (fun x : ℝ => density ν z x) (Ioi 0) := by
    simpa only [horizontalMomentIntegrand, horizontalPoint, ofReal_zero, zero_mul, add_zero,
      pow_zero, one_mul] using (show IntegrableOn
        (fun x => horizontalMomentIntegrand ν 0 0 z x) (Ioi 0) from
        integrableOn_horizontalMomentIntegrand ν 0 0 (z := z) (by simpa using hz))
  have hθ : IntegrableOn (fun x => density ν z (horizontalPoint θ x)) (Ioi 0) := by
    simpa only [horizontalMomentIntegrand, pow_zero, one_mul] using
      (show IntegrableOn (fun x => horizontalMomentIntegrand ν θ 0 z x) (Ioi 0) from
        integrableOn_horizontalMomentIntegrand ν θ 0 hzθ)
  have hH₀ := intervalIntegral_tendsto_integral_Ioi 0 h₀ tendsto_id
  have hHθ := intervalIntegral_tendsto_integral_Ioi 0 hθ tendsto_id
  have hV := tendsto_integral_horizontalFarEdge ν z θ ha h
  have hsum := (hHθ.add (tendsto_const_nhds (x := I *
    ∫ y in (0 : ℝ)..θ, density ν z ((y : ℂ) * I)))).sub (hV.const_mul I)
  have hEq := tendsto_nhds_unique hH₀ (hsum.congr fun R => (horizontal_rectangle ν z θ R).symm)
  rw [mul_zero, sub_zero] at hEq
  rw [contourIntegral]
  simp only [horizontalMoment, horizontalMomentIntegrand, verticalMomentIntegrand,
    pow_zero, one_mul]
  rw [← hEq]
  refine tendsto_nhds_unique (angerA_integral ν hz).tendsto ((hH₀.div_const _).congr fun R => ?_)
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [density, exponent, neg_add, sub_eq_add_neg, ofReal_sinh, neg_mul]

/-- Rotated half-plane of decay for the horizontal ray. -/
private def halfPlane (θ : ℝ) : Set ℂ := {z | 0 < (z * exp ((θ : ℂ) * I)).re}

/-- The rotated half-plane is open. -/
private theorem isOpen_halfPlane (θ : ℝ) : IsOpen (halfPlane θ) :=
  isOpen_lt continuous_const (by fun_prop)

/-- The rotated half-plane is convex. -/
private theorem convex_halfPlane (θ : ℝ) : Convex ℝ (halfPlane θ) := by
  refine convex_halfSpace_gt ?_ _
  exact ⟨fun z w => by simp [add_mul], fun a z => by
    rw [smul_mul_assoc, Complex.smul_re]⟩

/-- The Anger function is analytic on the admissible rotated half-plane. -/
private theorem analyticOnNhd_angerA_halfPlane (ν : ℂ) {θ : ℝ} (hθ : |θ| < π / 2) :
    AnalyticOnNhd ℂ (angerA ν) (halfPlane θ) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_halfPlane θ)
  exact ((AngerAsymptotics.differentiableOn_rotatedIntegral ν hθ).const_mul
    (exp ((θ : ℂ) * I))).const_mul (1 / (π : ℂ)) |>.congr
      (fun z hz => AngerAsymptotics.angerA_eq_rotated ν hθ hz)

/-- Real part identity for a change of rotation. -/
private theorem re_mul_unit_change {v z : ℂ} (θ : ℝ) :
    (v * exp ((θ : ℂ) * I)).re - ‖z - v‖ ≤ (z * exp ((θ : ℂ) * I)).re := by
  have h := abs_re_le_norm ((z - v) * exp ((θ : ℂ) * I))
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, sub_mul, sub_re] at h
  linarith [neg_le_of_abs_le h]

/-- Comparison of the real parts at the rotation anchor. -/
private theorem rotation_anchor_re_le {θ y : ℝ} (hθ : |θ| < π) (hy : y ∈ uIcc 0 θ) :
    Real.cos (|θ| / 2) ≤ (exp (((-(θ / 2)) : ℝ) * I) * exp ((y : ℂ) * I)).re := by
  rw [← exp_add, show ((-(θ / 2) : ℝ) : ℂ) * I + (y : ℂ) * I = ((y - θ / 2 : ℝ) : ℂ) * I by
    push_cast; ring, exp_ofReal_mul_I_re, ← Real.cos_abs (y - θ / 2)]
  have hy' : |y - θ / 2| ≤ |θ| / 2 := by
    apply abs_le.mpr
    rcases mem_uIcc.mp hy with ⟨h0, hyθ⟩ | ⟨hθy, hy0⟩
    · rw [abs_of_nonneg (h0.trans hyθ)]; constructor <;> linarith
    · rw [abs_of_nonpos (hθy.trans hy0)]; constructor <;> linarith
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hy'

/-- Continuation of the contour representation throughout the rotated domain. -/
private theorem angerA_eq_contourIntegral (ν : ℂ) {θ : ℝ} (hθ : |θ| < π) {z : ℂ}
    (hz : z ∈ halfPlane θ) (hz' : z ∈ halfPlane (θ / 2)) :
    angerA ν z = contourIntegral ν θ z := by
  let U := halfPlane θ ∩ halfPlane (θ / 2)
  have hθ₂ : |θ / 2| < π / 2 := by rw [abs_div, abs_two]; linarith
  have hU : IsOpen U := (isOpen_halfPlane _).inter (isOpen_halfPlane _)
  have hUc : Convex ℝ U := (convex_halfPlane _).inter (convex_halfPlane _)
  have h₁ : AnalyticOnNhd ℂ (angerA ν) U :=
    (analyticOnNhd_angerA_halfPlane ν hθ₂).mono inter_subset_right
  have h₂ : AnalyticOnNhd ℂ (contourIntegral ν θ) U :=
    ((differentiableOn_contourIntegral ν θ).mono inter_subset_left).analyticOnNhd hU
  let z₀ : ℂ := exp (((-(θ / 2) : ℝ)) * I)
  let a := Real.cos (|θ| / 2) / 2
  have ha : 0 < a := half_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg θ, Real.pi_pos],
    by linarith⟩)
  have hz₀ : z₀ ∈ U := by
    constructor
    · change 0 < (z₀ * exp ((θ : ℂ) * I)).re
      have hb := rotation_anchor_re_le hθ (right_mem_uIcc (a := 0))
      change 0 < Real.cos (|θ| / 2) / 2 at ha
      linarith
    · change 0 < (z₀ * exp (((θ / 2 : ℝ) : ℂ) * I)).re
      dsimp only [z₀]
      rw [← exp_add]
      simp
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hUc.isPreconnected hz₀ ?_ ⟨hz, hz'⟩
  filter_upwards [Metric.ball_mem_nhds z₀ ha] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  refine angerA_eq_contourIntegral_of_right ν w θ ha fun y hy => ?_
  have h := rotation_anchor_re_le hθ hy
  change Real.cos (|θ| / 2) ≤ (z₀ * exp ((y : ℂ) * I)).re at h
  have he : 2 * a = Real.cos (|θ| / 2) := by dsimp [a]; ring
  linarith [re_mul_unit_change (v := z₀) (z := w) y]

/-- Real part of the rotated order via its argument. -/
private theorem re_order_mul_unit (ν : ℂ) (θ : ℝ) :
    (ν * exp ((θ : ℂ) * I)).re = ‖ν‖ * Real.cos (arg ν + θ) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I ν]
  rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- Perturbation estimate for the real phase. -/
private theorem re_perturbed_exponent_lower (ν : ℂ) (l : ℝ) (w t : ℂ) {r : ℝ}
    (hw : ‖w - (l : ℂ)‖ ≤ r) :
    (exponent ν ((l : ℂ) * ν) t).re - ‖ν‖ * r * ‖sinh t‖ ≤ (exponent ν (w * ν) t).re := by
  have h := abs_re_le_norm ((w - (l : ℂ)) * ν * sinh t)
  rw [norm_mul, norm_mul] at h
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (norm_nonneg ν)) (norm_nonneg (sinh t))
  have he : exponent ν (w * ν) t =
      exponent ν ((l : ℂ) * ν) t + (w - (l : ℂ)) * ν * sinh t := by
    unfold exponent; ring
  rw [he, add_re]
  linarith [neg_le_of_abs_le h]

/-- Lower bound for the phase on the positive real axis. -/
private theorem re_exponent_real_lower {ν : ℂ} {l c x : ℝ} (hl : 0 < l)
    (hc : 0 ≤ c) (hν : ‖ν‖ * c ≤ ν.re) (hx : 0 ≤ x) :
    ‖ν‖ * (l * c) * Real.sinh x ≤ (exponent ν ((l : ℂ) * ν) (x : ℂ)).re := by
  rw [exponent, ← Complex.ofReal_sinh, add_re, mul_comm ν (x : ℂ), re_ofReal_mul,
    mul_comm _ (Real.sinh x : ℂ), re_ofReal_mul, re_ofReal_mul]
  have h0 : 0 ≤ x * ν.re := mul_nonneg hx ((mul_nonneg (norm_nonneg _) hc).trans hν)
  have h1 := mul_le_mul_of_nonneg_left hν (mul_nonneg hl.le (Real.sinh_nonneg_iff.mpr hx))
  nlinarith

/-- Evaluation of the decaying exponential integral. -/
private theorem integral_positive_decay (b : ℝ) (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(b * x))) = b⁻¹ := by
  rw [show (fun x : ℝ => Real.exp (-(b * x))) = fun x => Real.exp ((-b) * x) by
    funext x; ring_nf, integral_exp_mul_Ioi (by linarith : -b < 0)]
  simp

/-- Decay estimate for the real-ray integral. -/
private theorem norm_integral_density_real_le {ν : ℂ} {l c : ℝ} {w : ℂ}
    (hl : 0 < l) (hc : 0 < c) (hν0 : 0 < ‖ν‖) (hν : ‖ν‖ * c ≤ ν.re)
    (hw : ‖w - (l : ℂ)‖ ≤ l * c / 2) :
    ‖∫ x in Ioi (0 : ℝ), density ν (w * ν) (x : ℂ)‖ ≤ (‖ν‖ * (l * c / 2))⁻¹ := by
  let b := ‖ν‖ * (l * c / 2)
  have hb : 0 < b := mul_pos hν0 (half_pos (mul_pos hl hc))
  rw [← integral_positive_decay b hb]
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-(b * x))) (Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hb
  refine norm_integral_le_of_norm_le hI ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hr := re_exponent_real_lower hl hc.le hν hx.le
  have hp := re_perturbed_exponent_lower ν l w (x : ℂ) hw
  rw [← Complex.ofReal_sinh, norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hx.le)] at hp
  rw [density, norm_exp, neg_re]
  refine Real.exp_le_exp.mpr ?_
  have hS : x ≤ Real.sinh x := by
    rw [← not_lt, Real.sinh_lt_self_iff]
    exact not_lt.mpr hx.le
  have h := mul_le_mul_of_nonneg_left hS hb.le
  dsimp [b] at h ⊢
  linarith

/-- Uniform positive lower bound for sine away from sector endpoints. -/
private theorem sin_min_on_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ c > (0 : ℝ), ∀ φ : ℝ, π / 4 ≤ |φ| → |φ| ≤ π - δ → c ≤ |Real.sin φ| := by
  let a := min (π / 4) (π - δ)
  have ha : 0 < a := lt_min (by positivity) (sub_pos.mpr hδπ)
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := a) (b := π - δ)).exists_isMinOn
    ⟨π - δ, min_le_right _ _, le_rfl⟩ Real.continuous_sin.continuousOn
  have hxπ : x < π := by linarith [hx.2]
  refine ⟨Real.sin x, Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1) hxπ, ?_⟩
  intro φ hφ hφδ
  have h := hmin (show |φ| ∈ Icc a (π - δ) from ⟨(min_le_left _ _).trans hφ, hφδ⟩)
  have he : |Real.sin φ| = Real.sin |φ| := by
    rcases le_total 0 φ with hφ₀ | hφ₀
    · rw [abs_of_nonneg hφ₀, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ₀
        ((le_abs_self φ).trans (by linarith)))]
    · rw [abs_of_nonpos hφ₀, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -φ)
        ((neg_le_abs φ).trans (by linarith))
      simpa only [Real.sin_neg, neg_nonneg] using this
  rw [he]
  exact h

/-- Horizontal phase estimate at the central parameter. -/
private theorem re_exponent_horizontal_center (ν : ℂ) (l φ x : ℝ) (hφ : φ = arg ν) :
    (exponent ν ((l : ℂ) * ν) (horizontalPoint (-φ) x)).re =
      ‖ν‖ * (x * Real.cos φ + φ * Real.sin φ +
        l * (Real.sinh x + Real.sin φ ^ 2 * Real.exp (-x))) := by
  have hre : ν.re = ‖ν‖ * Real.cos φ := by
    rw [hφ]
    simpa only [ofReal_zero, zero_mul, exp_zero, mul_one, add_zero] using re_order_mul_unit ν 0
  have him : ν.im = ‖ν‖ * Real.sin φ := by
    rw [hφ, ← exp_ofReal_mul_I_im, ← im_ofReal_mul, norm_mul_exp_arg_mul_I]
  have hC : (ν * exp (((-φ : ℝ) : ℂ) * I)).re = ‖ν‖ := by
    rw [re_order_mul_unit, hφ, add_neg_cancel, Real.cos_zero, mul_one]
  rw [exponent, sinh_horizontalPoint]
  simp only [horizontalPoint, mul_add, add_re]
  rw [show ν * (x : ℂ) = x * ν by ring, re_ofReal_mul, hre,
    show ((l : ℂ) * ν) * (exp (((-φ : ℝ) : ℂ) * I) * Real.sinh x) =
      (Real.sinh x : ℂ) * ((l : ℂ) * (ν * exp (((-φ : ℝ) : ℂ) * I))) by ring,
    re_ofReal_mul, re_ofReal_mul, hC,
    show ν * (((-φ : ℝ) : ℂ) * I) = ((-φ : ℝ) : ℂ) * (ν * I) by ring,
    re_ofReal_mul, mul_I_re, him,
    show ((l : ℂ) * ν) * (I * (Real.sin (-φ) : ℂ) * Real.exp (-x)) =
      ((l * Real.sin (-φ) * Real.exp (-x) : ℝ) : ℂ) * (ν * I) by push_cast; ring,
    re_ofReal_mul, mul_I_re, him, Real.sin_neg]
  ring

/-- Horizontal phase estimate in the left sector. -/
private theorem re_exponent_horizontal_left {ν : ℂ} {l φ x κ c : ℝ} (hl : 1 ≤ l)
    (hφ : φ = arg ν) (hκ₁ : κ ≤ 1) (hk : κ - 1 ≤ Real.cos φ) (hc : c ≤ φ * Real.sin φ)
    (hx : 0 ≤ x) : ‖ν‖ * (κ * Real.sinh x + c) ≤
      (exponent ν ((l : ℂ) * ν) (horizontalPoint (-φ) x)).re := by
  rw [re_exponent_horizontal_center _ _ _ _ hφ]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs : x ≤ Real.sinh x := by rw [← not_lt, Real.sinh_lt_self_iff]; exact not_lt.mpr hx
  have hp := mul_le_mul_of_nonpos_left hs (sub_nonpos.mpr hκ₁)
  have hh := mul_le_mul_of_nonneg_left hk hx
  have h := mul_le_mul_of_nonneg_right hl (Real.sinh_nonneg_iff.mpr hx)
  have h₀ : 0 ≤ l * Real.sin φ ^ 2 * Real.exp (-x) := by positivity
  nlinarith

/-- Vertical phase estimate in the left sector. -/
private theorem re_exponent_vertical_left {ν : ℂ} {l φ y c : ℝ} (hl : 0 ≤ l)
    (hφ : φ = arg ν) (hφπ : |φ| < π) (hc : c ≤ |Real.sin φ|) (hy : y ∈ uIcc 0 (-φ)) :
    ‖ν‖ * c * |y| ≤ (exponent ν ((l : ℂ) * ν) ((y : ℂ) * I)).re := by
  have him : ν.im = ‖ν‖ * Real.sin φ := by
    rw [hφ, ← exp_ofReal_mul_I_im, ← im_ofReal_mul, norm_mul_exp_arg_mul_I]
  rw [exponent, sinh_mul_I, ← ofReal_sin, add_re,
    show ν * ((y : ℂ) * I) = (y : ℂ) * (ν * I) by ring, re_ofReal_mul, mul_I_re,
    show ((l : ℂ) * ν) * ((Real.sin y : ℂ) * I) = ((l * Real.sin y : ℝ) : ℂ) * (ν * I) by
      push_cast; ring, re_ofReal_mul, mul_I_re, him]
  have hyπ := (abs_le_abs_of_mem_uIcc_zero hy).trans_lt (by rwa [abs_neg])
  have hN := mul_le_mul_of_nonneg_left hc (norm_nonneg ν)
  have hyφ := mem_uIcc.mp hy
  rcases le_total 0 φ with hφ₀ | hφ₀
  · have hy₀ : y ≤ 0 := by rcases hyφ with h | h <;> linarith
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hφ₀ ((le_abs_self φ).trans hφπ.le)
    have hsin' : Real.sin y ≤ 0 := by
      simpa only [Real.sin_neg, neg_nonneg] using
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -y) ((neg_le_abs y).trans hyπ.le)
    rw [abs_of_nonneg hsin] at hN
    rw [abs_of_nonpos hy₀]
    have h1 := mul_le_mul_of_nonneg_right hN (neg_nonneg.mpr hy₀)
    have h2 := mul_nonneg (mul_nonneg hl (neg_nonneg.mpr hsin'))
      (mul_nonneg (norm_nonneg ν) hsin)
    nlinarith
  · have hy₀ : 0 ≤ y := by rcases hyφ with h | h <;> linarith
    have hsin : Real.sin φ ≤ 0 := by
      simpa only [Real.sin_neg, neg_nonneg] using
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -φ) ((neg_le_abs φ).trans hφπ.le)
    have hsin' := Real.sin_nonneg_of_nonneg_of_le_pi hy₀ ((le_abs_self y).trans hyπ.le)
    rw [abs_of_nonpos hsin] at hN
    rw [abs_of_nonneg hy₀]
    have h1 := mul_le_mul_of_nonneg_right hN hy₀
    have h2 := mul_nonneg (mul_nonneg hl hsin')
      (mul_nonneg (norm_nonneg ν) (neg_nonneg.mpr hsin))
    nlinarith

/-- Bound for the shifted horizontal integral. -/
private theorem norm_integral_density_horizontal_le {ν : ℂ} {l φ κ c r : ℝ} {w : ℂ}
    (hl : 1 ≤ l) (hν : 0 < ‖ν‖) (hφ : φ = arg ν) (hk₀ : 0 < κ) (hk₁ : κ ≤ 1)
    (hk : κ - 1 ≤ Real.cos φ) (hc : c ≤ φ * Real.sin φ)
    (hrk : r ≤ κ / 2) (hrc : r ≤ c) (hw : ‖w - (l : ℂ)‖ ≤ r) :
    ‖∫ x in Ioi (0 : ℝ), density ν (w * ν) (horizontalPoint (-φ) x)‖ ≤ (‖ν‖ * (κ / 2))⁻¹ := by
  let b := ‖ν‖ * (κ / 2)
  have hb : 0 < b := mul_pos hν (half_pos hk₀)
  rw [← integral_positive_decay b hb]
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-(b * x))) (Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hb
  refine norm_integral_le_of_norm_le hI ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hR := re_exponent_horizontal_left hl hφ hk₁ hk hc hx.le
  have hP := re_perturbed_exponent_lower ν l w (horizontalPoint (-φ) x) hw
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  have hS := mul_le_mul_of_nonneg_left (norm_sinh_horizontalPoint_le (θ := -φ) hx.le)
      (mul_nonneg hν.le hr)
  have hsc : x ≤ Real.sinh x := by rw [← not_lt, Real.sinh_lt_self_iff]; exact not_lt.mpr hx.le
  have hxc := mul_le_mul_of_nonneg_left hsc hb.le
  have hcoef := mul_le_mul_of_nonneg_left hrk
    (mul_nonneg hν.le (Real.sinh_nonneg_iff.mpr hx.le))
  have hconst := mul_le_mul_of_nonneg_left hrc hν.le
  rw [density, norm_exp, neg_re]
  refine Real.exp_le_exp.mpr ?_
  dsimp [b] at hxc ⊢
  nlinarith

/-- Absolute exponential decay integrated along an oriented interval. -/
private theorem integral_uIoc_abs_decay_le {θ b : ℝ} (hb : 0 < b) :
    (∫ y in uIoc (0 : ℝ) θ, Real.exp (-(b * |y|))) ≤ b⁻¹ := by
  have h (u : ℝ) (hu : 0 ≤ u) : (∫ y in (0 : ℝ)..u, Real.exp (-(b * y))) ≤ b⁻¹ := by
    rw [intervalIntegral.integral_of_le hu, ← integral_positive_decay b hb]
    have hI : IntegrableOn (fun x : ℝ => Real.exp (-(b * x))) (Ioi 0) := by
      simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hb
    exact setIntegral_mono_set hI (.of_forall fun _ => (Real.exp_pos _).le)
      (.of_forall fun x hx => (Ioc_subset_Ioi_self hx : x ∈ Ioi 0))
  rcases le_total 0 θ with hθ | hθ
  · rw [uIoc_of_le hθ, ← intervalIntegral.integral_of_le hθ]
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun y hy => ?_)) (h θ hθ)
    rw [uIcc_of_le hθ] at hy
    rw [abs_of_nonneg hy.1]
  · rw [uIoc_comm, uIoc_of_le hθ, ← intervalIntegral.integral_of_le hθ]
    have hn := intervalIntegral.integral_comp_neg (f := fun y : ℝ => Real.exp (-(b * y)))
      (a := θ) (b := 0)
    simp only [neg_zero] at hn
    calc
      _ = ∫ y in θ..0, Real.exp (-(b * (-y))) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hθ] at hy
        rw [abs_of_nonpos hy.2]
      _ = ∫ y in (0 : ℝ)..(-θ), Real.exp (-(b * y)) := hn
      _ ≤ b⁻¹ := h (-θ) (neg_nonneg.mpr hθ)

/-- Bound for the vertical connector integral. -/
private theorem norm_integral_density_vertical_le {ν : ℂ} {l φ c : ℝ} {w : ℂ}
    (hl : 0 ≤ l) (hν : 0 < ‖ν‖) (hφ : φ = arg ν) (hφπ : |φ| < π) (hc₀ : 0 < c)
    (hc : c ≤ |Real.sin φ|) (hw : ‖w - (l : ℂ)‖ ≤ c / 2) :
    ‖∫ y in (0 : ℝ)..(-φ), density ν (w * ν) ((y : ℂ) * I)‖ ≤ (‖ν‖ * (c / 2))⁻¹ := by
  let b := ‖ν‖ * (c / 2)
  have hb : 0 < b := mul_pos hν (half_pos hc₀)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  refine le_trans ?_ (integral_uIoc_abs_decay_le (θ := -φ) hb)
  refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc ?_
  · exact (IntegrableOn.mono_set ((by unfold density exponent; fun_prop : Continuous
      (fun y : ℝ => ‖density ν (w * ν) ((y : ℂ) * I)‖)).integrableOn_Icc)
      uIoc_subset_uIcc)
  · exact (IntegrableOn.mono_set ((by fun_prop : Continuous
      (fun y : ℝ => Real.exp (-(b * |y|)))).integrableOn_Icc) uIoc_subset_uIcc)
  · intro y hy
    have hR := re_exponent_vertical_left hl hφ hφπ hc (uIoc_subset_uIcc hy)
    have hP := re_perturbed_exponent_lower ν l w ((y : ℂ) * I) hw
    rw [sinh_mul_I, ← ofReal_sin, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at hP
    have hN := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := y))
      (mul_nonneg hν.le (half_pos hc₀).le)
    rw [density, norm_exp, neg_re]
    refine Real.exp_le_exp.mpr ?_
    linarith

/-- Boundary primitive for the Anger differential equation. -/
private def odePrimitive (ν z : ℂ) (x : ℝ) : ℂ :=
  (ν - z * cosh (x : ℂ)) * density ν z (x : ℂ)

/-- Derivative of the boundary primitive. -/
private theorem hasDerivAt_odePrimitive (ν z : ℂ) (x : ℝ) :
    HasDerivAt (odePrimitive ν z)
      (z ^ 2 * horizontalMomentIntegrand ν 0 2 z x + z * horizontalMomentIntegrand ν 0 1 z x +
        (z ^ 2 - ν ^ 2) * horizontalMomentIntegrand ν 0 0 z x) x := by
  have hA : HasDerivAt (fun t : ℂ => ν - z * cosh t) (-(z * sinh (x : ℂ))) (x : ℂ) :=
    ((hasDerivAt_cosh (x : ℂ)).const_mul z).const_sub ν
  have hB : HasDerivAt (fun t : ℂ => exponent ν z t) (ν + z * cosh (x : ℂ)) (x : ℂ) := by
    change HasDerivAt ((fun t => ν * t) + fun t => z * sinh t) _ _
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (x : ℂ)).const_mul ν).add
      ((hasDerivAt_sinh (x : ℂ)).const_mul z))
  have h := (hA.mul hB.neg.cexp).comp_ofReal
  convert! h using 1
  simp only [horizontalMomentIntegrand, horizontalPoint, ofReal_zero, zero_mul, add_zero,
    density, pow_zero, pow_one, one_mul, Pi.neg_apply]
  linear_combination - (z ^ 2 * exp (-exponent ν z (x : ℂ))) *
    (cosh_sq_sub_sinh_sq (x := (x : ℂ)))

/-- The differential equation primitive decays at infinity. -/
private theorem tendsto_odePrimitive (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (odePrimitive ν z) atTop (𝓝 0) := by
  let K := (‖ν‖ + ‖z‖) * Real.exp ‖z‖
  refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => K * Real.exp (-x)) atTop (𝓝 0) by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K)
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_linear_le_sinh (‖ν‖ + 2) z.re hz]
    with x hx hxe
  have hr := re_exponent_horizontalPoint_lower (ν := ν) (z := z) (θ := 0) (B := ‖z‖)
    (a := z.re) hx (by simp) le_rfl
  simp only [horizontalPoint, ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero] at hr
  have hc : ‖ν - z * cosh (x : ℂ)‖ ≤ (‖ν‖ + ‖z‖) * Real.exp x := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ← ofReal_cosh, norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le,
      Real.cosh_eq]
    have he := Real.one_le_exp hx
    have he' : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    have hl := mul_le_mul_of_nonneg_left he (norm_nonneg ν)
    have hh := mul_le_mul_of_nonneg_left he' (norm_nonneg z)
    linarith
  calc
    ‖odePrimitive ν z x‖ ≤ ((‖ν‖ + ‖z‖) * Real.exp x) *
        Real.exp (‖ν‖ * x + ‖z‖ - z.re * Real.sinh x) := by
      rw [odePrimitive, norm_mul, density, norm_exp, neg_re]
      exact mul_le_mul hc (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ ≤ K * Real.exp (-x) := by
      dsimp [K]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith

/-- Differential identity among horizontal moments. -/
private theorem horizontalMoment_ode {ν z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * horizontalMoment ν 0 2 z + z * horizontalMoment ν 0 1 z +
      (z ^ 2 - ν ^ 2) * horizontalMoment ν 0 0 z = z - ν := by
  have hI (n : ℕ) := integrableOn_horizontalMomentIntegrand ν 0 n (z := z) (by simpa using hz)
  have h0 := (hI 0).const_mul (z ^ 2 - ν ^ 2)
  have h1 := (hI 1).const_mul z
  have h2 := (hI 2).const_mul (z ^ 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ => hasDerivAt_odePrimitive ν z x) ((h2.add h1).add h0) (tendsto_odePrimitive ν hz)
  have h21 : Integrable (fun x => z ^ 2 * horizontalMomentIntegrand ν 0 2 z x +
      z * horizontalMomentIntegrand ν 0 1 z x) (volume.restrict (Ioi 0)) := h2.add h1
  rw [integral_add h21 h0, integral_add h2 h1, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  simp only [odePrimitive, density, exponent, ofReal_zero, cosh_zero, mul_one, mul_zero,
    sinh_zero, add_zero, neg_zero, exp_zero, zero_sub, neg_sub] at h
  exact h

/-- Horizontal moment representation of Anger A. -/
private theorem angerA_eq_horizontalMoment (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    angerA ν z = horizontalMoment ν 0 0 z / π := by
  have h := angerA_eq_contourIntegral_of_right ν z 0 hz (fun y hy => by
    rw [uIcc_self] at hy
    rw [mem_singleton_iff.mp hy]
    simp)
  simpa only [contourIntegral, intervalIntegral.integral_same, mul_zero, add_zero] using h

/-- Differential expression applied to Anger A. -/
private def odeExpression (ν z : ℂ) : ℂ :=
  z ^ 2 * iteratedDeriv 2 (angerA ν) z + z * deriv (angerA ν) z + (z ^ 2 - ν ^ 2) * angerA ν z

/-- Evaluation of the differential expression on the right half-plane. -/
private theorem odeExpression_eq_of_re_pos (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    odeExpression ν z = (z - ν) / π := by
  have hd {w : ℂ} (hw : 0 < w.re) : deriv (angerA ν) w = horizontalMoment ν 0 1 w / π := by
    have he' : (angerA ν) =ᶠ[𝓝 w] fun w => horizontalMoment ν 0 0 w / π := by
      filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).mem_nhds hw]
        with v hv
      exact angerA_eq_horizontalMoment ν hv
    have d := (hasDerivAt_horizontalMoment ν 0 0 (z := w) (by simpa using hw)).div_const (π : ℂ)
    exact (d.congr_of_eventuallyEq he').deriv
  have hd₂ : iteratedDeriv 2 (angerA ν) z = horizontalMoment ν 0 2 z / π := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have d := (hasDerivAt_horizontalMoment ν 0 1 (z := z) (by simpa using hz)).div_const (π : ℂ)
    refine (d.congr_of_eventuallyEq ?_).deriv
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).mem_nhds hz]
      with w hw using hd hw
  rw [odeExpression, hd₂, hd hz, angerA_eq_horizontalMoment ν hz,
    ← horizontalMoment_ode (ν := ν) hz]
  ring

/-- Continuation of the differential identity. -/
private theorem odeExpression_eq (ν : ℂ) {θ : ℝ} (hθ : |θ| < π / 2) {z : ℂ}
    (hz : z ∈ halfPlane θ) : odeExpression ν z = (z - ν) / π := by
  have hA := analyticOnNhd_angerA_halfPlane ν hθ
  have hExpr : AnalyticOnNhd ℂ (odeExpression ν) (halfPlane θ) := by
    intro w hw
    have h := hA w hw
    unfold odeExpression
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((analyticAt_id.pow 2).mul h.deriv.deriv).add
      (analyticAt_id.mul h.deriv)).add (((analyticAt_id.pow 2).sub analyticAt_const).mul h)
  let w₀ : ℂ := exp (((-θ : ℝ) : ℂ) * I)
  have hw₀ : w₀ ∈ halfPlane θ := by
    change 0 < (w₀ * exp ((θ : ℂ) * I)).re
    dsimp only [w₀]
    rw [← exp_add]
    simp
  have hw₀' : 0 < w₀.re := by
    dsimp only [w₀]
    rw [exp_ofReal_mul_I_re, Real.cos_neg, ← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg θ, Real.pi_pos], hθ⟩
  refine hExpr.eqOn_of_preconnected_of_eventuallyEq
    (g := fun w => (w - ν) / π)
    (fun w _ => ((analyticAt_id (z := w)).sub analyticAt_const).div_const)
    (convex_halfPlane θ).isPreconnected hw₀ ?_ hz
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).mem_nhds hw₀']
    with w hw
  exact odeExpression_eq_of_re_pos ν hw

/-- Nearby scaled parameters remain in the rotated half-plane. -/
private theorem mem_halfPlane_mul_near {ν : ℂ} {l c r θ : ℝ} {w : ℂ}
    (hν : 0 < ‖ν‖) (hl : 0 < l) (hc : 0 < c) (hθ : c ≤ Real.cos (arg ν + θ))
    (hr : r ≤ l * c / 2) (hw : ‖w - (l : ℂ)‖ ≤ r) : w * ν ∈ halfPlane θ := by
  have h := re_mul_unit_change (v := (l : ℂ) * ν) (z := w * ν) θ
  rw [← sub_mul, norm_mul, mul_assoc, re_ofReal_mul, re_order_mul_unit] at h
  have hh := mul_le_mul_of_nonneg_left hθ (mul_nonneg hl.le hν.le)
  have he := mul_le_mul_of_nonneg_right (hw.trans hr) hν.le
  have hp := mul_pos hν (half_pos (mul_pos hl hc))
  change 0 < (w * ν * exp ((θ : ℂ) * I)).re
  nlinarith

/-- A sector bound yields a lower bound for the argument cosine. -/
private theorem cos_arg_lower {β : ℝ} {ν : ℂ} (hβ : β ≤ π) (hν : |arg ν| ≤ β) :
    Real.cos β ≤ Real.cos (arg ν) := by
  rw [← Real.cos_abs (arg ν)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hβ hν

/-- Uniform estimate in a right-sector disk. -/
private theorem positive_bound_right {l β : ℝ} (hl : 0 < l) (hβ₀ : 0 ≤ β) (hβ : β < π / 2) :
    ∃ r > (0 : ℝ), ∃ K : ℝ, ∀ {ν w : ℂ}, ν ≠ 0 → |arg ν| ≤ β → ‖w - (l : ℂ)‖ ≤ r →
      ‖angerA ν (w * ν)‖ ≤ K / ‖ν‖ ∧ w * ν ∈ halfPlane 0 := by
  let c := Real.cos β
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩
  let r := l * c / 2
  have hr : 0 < r := half_pos (mul_pos hl hc)
  let K := r⁻¹ / π
  refine ⟨r, hr, K, fun {ν w} hν harg hw => ?_⟩
  have hν0 := norm_pos_iff.mpr hν
  have hcos := cos_arg_lower (β := β) (by linarith [Real.pi_pos]) harg
  have hz : w * ν ∈ halfPlane 0 := mem_halfPlane_mul_near hν0 hl hc
    (by simpa only [add_zero] using hcos) le_rfl hw
  refine ⟨?_, hz⟩
  have hz' : 0 < (w * ν).re := by simpa [halfPlane] using hz
  have hre : ν.re = ‖ν‖ * Real.cos (arg ν) := by
    simpa only [ofReal_zero, zero_mul, exp_zero, mul_one, add_zero] using re_order_mul_unit ν 0
  have h := norm_integral_density_real_le hl hc hν0
    (show ‖ν‖ * c ≤ ν.re by rw [hre]; gcongr) hw
  rw [angerA_eq_horizontalMoment ν hz', norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp only [horizontalMoment, horizontalMomentIntegrand, pow_zero, one_mul, horizontalPoint,
    ofReal_zero, zero_mul, add_zero]
  refine (div_le_div_of_nonneg_right h Real.pi_pos.le).trans (le_of_eq ?_)
  simp only [K, r, mul_inv]
  ring

/-- Uniform estimate in a left-sector disk. -/
private theorem positive_bound_left {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ r > (0 : ℝ), ∃ K : ℝ, ∀ {ν w : ℂ}, ν ≠ 0 → π / 4 ≤ |arg ν| → |arg ν| ≤ π - δ →
      ‖w - (l : ℂ)‖ ≤ r → ‖angerA ν (w * ν)‖ ≤ K / ‖ν‖ ∧
        w * ν ∈ halfPlane (-(arg ν) / 2) := by
  let κ := min 1 (1 + Real.cos (π - δ))
  have hk : 0 < κ := lt_min zero_lt_one (by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π - δ) (y := π) (by linarith)
      le_rfl (by linarith)
    rw [Real.cos_pi] at h
    linarith)
  let d := Real.cos ((π - δ) / 2)
  have hd : 0 < d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd₁ : d ≤ 1 := Real.cos_le_one _
  obtain ⟨c, hc, hsin⟩ := sin_min_on_sector hδ hδπ
  let r := min (min (κ / 2) ((π / 4) * c)) (min (c / 2) (l * d / 2))
  have hl₀ : 0 < l := by linarith
  have hr : 0 < r := lt_min (lt_min (half_pos hk) (mul_pos (by positivity) hc))
    (lt_min (half_pos hc) (half_pos (mul_pos hl₀ hd)))
  have hrκ : r ≤ κ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrpc : r ≤ π / 4 * c := (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrd : r ≤ l * d / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, ((κ / 2)⁻¹ + (c / 2)⁻¹) / π, fun {ν w} hν harg₀ harg hw => ?_⟩
  have hν₀ := norm_pos_iff.mpr hν
  let φ := arg ν
  have hφπ : |φ| < π := lt_of_le_of_lt harg (by linarith)
  have hkcos : κ - 1 ≤ Real.cos φ := by
    have := min_le_right (1 : ℝ) (1 + Real.cos (π - δ))
    linarith [cos_arg_lower (ν := ν) (β := π - δ) (by linarith) harg]
  have hsin' : c ≤ |Real.sin φ| := hsin φ harg₀ harg
  have hsprod : π / 4 * c ≤ φ * Real.sin φ := by
    have hsign : 0 ≤ φ * Real.sin φ := by
      rcases le_total 0 φ with hφ | hφ
      · exact mul_nonneg hφ (Real.sin_nonneg_of_nonneg_of_le_pi hφ
          ((le_abs_self φ).trans hφπ.le))
      · refine mul_nonneg_of_nonpos_of_nonpos hφ ?_
        simpa only [Real.sin_neg, neg_nonneg] using Real.sin_nonneg_of_nonneg_of_le_pi
          (neg_nonneg.mpr hφ) ((neg_le_abs φ).trans hφπ.le)
    rw [← abs_of_nonneg hsign, abs_mul]
    gcongr
  have hwh : w * ν ∈ halfPlane (-φ / 2) := by
    refine mem_halfPlane_mul_near hν₀ hl₀ hd ?_ hrd hw
    change d ≤ Real.cos (φ + -φ / 2)
    rw [show φ + -φ / 2 = φ / 2 by ring, ← Real.cos_abs (φ / 2), abs_div, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith)
  have hwh' : w * ν ∈ halfPlane (-φ) := by
    apply mem_halfPlane_mul_near hν₀ hl₀ hd _ hrd hw
    simpa only [show arg ν + -φ = 0 from add_neg_cancel (arg ν), Real.cos_zero] using hd₁
  refine ⟨?_, hwh⟩
  have he := angerA_eq_contourIntegral ν (θ := -φ) (by rwa [abs_neg]) hwh' hwh
  rw [he, contourIntegral, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp only [horizontalMoment, horizontalMomentIntegrand, verticalMomentIntegrand,
    pow_zero, one_mul]
  have hH := norm_integral_density_horizontal_le hl hν₀ rfl hk (min_le_left _ _) hkcos hsprod
    hrκ hrpc hw
  have hV := norm_integral_density_vertical_le hl₀.le hν₀ rfl hφπ hc hsin' (hw.trans hrc)
  have hV' : ‖I * ∫ y in (0 : ℝ)..(-φ), density ν (w * ν) ((y : ℂ) * I)‖ ≤
      (‖ν‖ * (c / 2))⁻¹ := by
    rwa [norm_mul, norm_I, one_mul]
  have h := div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hH hV'))
    Real.pi_pos.le
  refine h.trans (le_of_eq ?_)
  simp only [mul_inv]
  ring

/-- A common rotated half-plane contains the scaled disk. -/
private theorem positive_sector_disc {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hδπ : δ < π)
    (hsector : 1 ≤ l ∨ π / 2 < δ) : ∃ r > (0 : ℝ), ∃ K : ℝ, ∀ {ν w : ℂ},
      ν ≠ 0 → |arg ν| ≤ π - δ → ‖w - (l : ℂ)‖ ≤ r → ‖angerA ν (w * ν)‖ ≤ K / ‖ν‖ ∧
        ∃ θ : ℝ, |θ| < π / 2 ∧ w * ν ∈ halfPlane θ := by
  by_cases hright : π / 2 < δ
  · obtain ⟨r, hr, K, hK⟩ := positive_bound_right hl (β := π - δ) (by linarith) (by linarith)
    exact ⟨r, hr, K, fun {ν w} hν harg hw =>
      ⟨(hK hν harg hw).1, 0, by simpa using half_pos Real.pi_pos, (hK hν harg hw).2⟩⟩
  have hl₁ := hsector.resolve_right hright
  obtain ⟨r₁, hr₁, K₁, hK₁⟩ := positive_bound_right hl (β := π / 4) (by positivity)
    (by linarith [Real.pi_pos])
  obtain ⟨r₂, hr₂, K₂, hK₂⟩ := positive_bound_left hl₁ hδ hδπ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max K₁ K₂, fun {ν w} hν harg hw => ?_⟩
  rcases le_total |arg ν| (π / 4) with hsmall | hlarge
  · obtain ⟨h, hz⟩ := hK₁ hν hsmall (hw.trans (min_le_left _ _))
    exact ⟨h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      0, by simpa using half_pos Real.pi_pos, hz⟩
  · obtain ⟨h, hz⟩ := hK₂ hν hlarge harg (hw.trans (min_le_right _ _))
    refine ⟨h.trans (div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      -arg ν / 2, ?_, hz⟩
    rw [abs_div, abs_neg, abs_two]
    linarith

/-- Local analyticity of the scaled Anger profile. -/
private theorem analyticAt_profile {ν w : ℂ} {θ : ℝ} (hθ : |θ| < π / 2)
    (hw : w * ν ∈ halfPlane θ) : AnalyticAt ℂ (fun u : ℂ => angerA ν (u * ν)) w := by
  let U := (fun u : ℂ => u * ν) ⁻¹' halfPlane θ
  have hU : IsOpen U := (isOpen_halfPlane θ).preimage (continuous_id.mul continuous_const)
  have hD : DifferentiableOn ℂ (fun u : ℂ => angerA ν (u * ν)) U := by
    intro u hu
    have hf := (analyticOnNhd_angerA_halfPlane ν hθ (u * ν) hu).differentiableAt
    have hg : DifferentiableAt ℂ (fun u : ℂ => u * ν) u := differentiableAt_id.mul_const ν
    exact (hf.comp u hg).differentiableWithinAt
  exact hD.analyticOnNhd hU w hw

/-- Differential equation for the scaled profile. -/
private theorem profile_ode {ν w : ℂ} {θ : ℝ} (hθ : |θ| < π / 2) (hw : w * ν ∈ halfPlane θ) :
    let f : ℂ → ℂ := fun u => angerA ν (u * ν)
    w ^ 2 * iteratedDeriv 2 f w + w * deriv f w + ν ^ 2 * (w ^ 2 - 1) * f w =
      ν * (w - 1) / π := by
  dsimp only
  let f : ℂ → ℂ := fun u => angerA ν (u * ν)
  have he (u : ℂ) (hu : u * ν ∈ halfPlane θ) : deriv f u = deriv (angerA ν) (u * ν) * ν := by
    have h := (analyticOnNhd_angerA_halfPlane ν hθ (u * ν) hu).differentiableAt.hasDerivAt
    have hd : HasDerivAt (fun t => t * ν) ν u := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id u).mul_const ν
    exact (h.comp u hd).deriv
  have he₂ : iteratedDeriv 2 f w = iteratedDeriv 2 (angerA ν) (w * ν) * ν ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have h := (analyticOnNhd_angerA_halfPlane ν hθ (w * ν) hw).deriv.differentiableAt.hasDerivAt
    have hd : HasDerivAt (fun u => u * ν) ν w := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id w).mul_const ν
    have hU : IsOpen ((fun u : ℂ => u * ν) ⁻¹' halfPlane θ) := (isOpen_halfPlane θ).preimage
      (continuous_id.mul continuous_const)
    have hdd := ((h.comp w hd).mul_const ν).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hw] with u hu using he u hu)
    rw [hdd.deriv]
    ring
  change w ^ 2 * iteratedDeriv 2 f w + w * deriv f w + ν ^ 2 * (w ^ 2 - 1) * f w = _
  rw [he₂, he w hw]
  have h := odeExpression_eq ν hθ hw
  dsimp only [odeExpression, f] at h ⊢
  linear_combination h

/-- The positive-order Anger integral is holomorphic near a positive real scale. Cauchy's estimates
bound all its scale derivatives uniformly by a constant times `|ν|⁻¹` on the stated order sector.
The scaled differential equation holds on the same neighborhood. -/
theorem exists_order_pos_derivative_bound {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hδπ : δ < π)
    (hsector : 1 ≤ l ∨ π / 2 < δ) : ∃ r > (0 : ℝ), ∃ K : ℝ, ∀ {ν : ℂ},
      ν ≠ 0 → |arg ν| ≤ π - δ →
        let f : ℂ → ℂ := fun w => angerA ν (w * ν)
        AnalyticAt ℂ f (l : ℂ) ∧
          (∀ᶠ w in 𝓝 (l : ℂ), w ^ 2 * iteratedDeriv 2 f w + w * deriv f w +
            ν ^ 2 * (w ^ 2 - 1) * f w = ν * (w - 1) / π) ∧
          ∀ n : ℕ, ‖iteratedDeriv n f l‖ ≤ n.factorial * K / r ^ n / ‖ν‖ := by
  obtain ⟨r, hr, K, hK⟩ := positive_sector_disc hl hδ hδπ hsector
  refine ⟨r, hr, K, fun {ν} hν harg => ?_⟩
  let f : ℂ → ℂ := fun w => angerA ν (w * ν)
  have ha (w : ℂ) (hw : w ∈ closedBall (l : ℂ) r) : AnalyticAt ℂ f w := by
    rw [mem_closedBall, dist_eq_norm] at hw
    obtain ⟨_, θ, hθ, hz⟩ := hK hν harg hw
    exact analyticAt_profile hθ hz
  refine ⟨ha _ (mem_closedBall_self hr.le), ?_, fun n => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (l : ℂ) hr] with w hw
    rw [mem_ball, dist_eq_norm] at hw
    obtain ⟨_, θ, hθ, hz⟩ := hK hν harg hw.le
    exact profile_ode hθ hz
  · have hDC : DiffContOnCl ℂ f (ball (l : ℂ) r) := by
      refine ⟨fun w hw => ?_, ?_⟩
      · exact (ha w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
      · rw [closure_ball _ hr.ne']
        exact fun w hw => (ha w hw).continuousAt.continuousWithinAt
    have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDC
      (C := K / ‖ν‖) fun w hw => by
        rw [mem_sphere, dist_eq_norm] at hw
        exact (hK hν harg hw.le).1
    convert h using 1
    ring


end DLMF.Struve.ScaledAnger
