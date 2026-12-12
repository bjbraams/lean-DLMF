/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.HankelAndPrymConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hankel integrals on the logarithmic plane

The fixed-radius reciprocal Gamma contour becomes two horizontal rays and one
vertical segment under the logarithm. Integrating its Gamma parameter gives
the logarithmic kernel in Olver, Chapter 8, §11, pp. 319–320. A rectangle crossing
the simple pole yields the exponential residue.
-/

public noncomputable section

open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology Interval

namespace DLMF.Gamma.VolterraHankel

/-- Rectangular coordinates on the logarithmic plane. -/
@[expose]
def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

/-- The real coordinate of a point on the logarithmic plane is its abscissa. -/
@[simp]
theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point, mul_re]

/-- The imaginary coordinate of a point on the logarithmic plane is its ordinate. -/
@[simp]
theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point, mul_im]

/-- The reciprocal Gamma kernel with the logarithmic differential included. -/
@[expose]
def kernel (s w : ℂ) : ℂ := exp (exp w + (1 - s) * w)

/-- The Hankel integral at logarithmic abscissa `c`, with counterclockwise orientation. -/
@[expose]
def contourIntegral (f : ℂ → ℂ) (c : ℝ) : ℂ :=
  (∫ u in Ioi c, f (point u π)) - (∫ u in Ioi c, f (point u (-π))) +
    I * ∫ y in -π..π, f (point c y)

/-- The exponential of a logarithmic point factors into modulus and phase. -/
private theorem exp_point (x y : ℝ) :
    exp (point x y) = (Real.exp x : ℂ) * exp ((y : ℂ) * I) := by
  rw [point, exp_add, ← ofReal_exp]

/-- The upper bank maps to the negative real ray under exponentiation. -/
private theorem exp_point_pi (x : ℝ) : exp (point x π) = -(Real.exp x : ℂ) := by
  rw [exp_point, exp_pi_mul_I, mul_neg_one]

/-- The lower bank maps to the negative real ray under exponentiation. -/
private theorem exp_point_neg_pi (x : ℝ) : exp (point x (-π)) = -(Real.exp x : ℂ) := by
  rw [exp_point, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

/-- The sum of the absolute coordinates bounds the norm on the logarithmic plane. -/
theorem norm_point_le (x y : ℝ) : ‖point x y‖ ≤ |x| + |y| := by
  simpa only [point, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] using
    norm_add_le (x : ℂ) ((y : ℂ) * I)

/-- A point on either bank with nonnegative abscissa has norm at most its abscissa plus `π`. -/
private theorem norm_point_pi_le {x : ℝ} (hx : 0 ≤ x) {y : ℝ} (hy : |y| = π) :
    ‖point x y‖ ≤ x + π := by
  simpa only [abs_of_nonneg hx, hy] using norm_point_le x y

/-- A polynomial times the double exponential on either horizontal ray is integrable. -/
theorem integrableOn_bankWeight (B : ℝ) (n : ℕ) (c : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ n) (Ioi c) := by
  let f (u : ℝ) := Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ n
  have hf : Continuous f := by unfold f; fun_prop
  have he : ∀ᶠ u in atTop, (max 1 (B + 1)) * u ≤ Real.exp u := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 1 (b := 1) zero_lt_one).bound
      (show 0 < (max 1 (B + 1))⁻¹ from inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with u hu hu₀
    simp only [pow_one, one_mul, Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg hu₀] at hu
    exact (le_inv_mul_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hu
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  let q := max c (max R 1)
  have hcq : c ≤ q := le_max_left _ _
  have hRq : R ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq : 1 ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have hbase := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n zero_lt_one).mono_set
    (Ioi_subset_Ioi (zero_le_one.trans hq))
  have htail : IntegrableOn f (Ioi q) := by
    refine (hbase.const_mul ((2 + π) ^ n)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu₁ : 1 ≤ u := hq.trans hu.le
    have hu₀ : 0 ≤ u := zero_le_one.trans hu₁
    have hB := mul_le_mul_of_nonneg_right (le_max_right 1 (B + 1)) hu₀
    have hE := hR u (hRq.trans hu.le)
    have hφ : 1 + u + π ≤ (2 + π) * u := by
      nlinarith only [hu₁, Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu₁)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [f]; positivity), one_mul]
    calc
      f u ≤ Real.exp (-u) * ((2 + π) * u) ^ n := by
        dsimp only [f]
        gcongr
        linarith only [hE, hB]
      _ = _ := by rw [mul_pow]; ring
  have hpart : IntegrableOn f (Ioc c q) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simpa only [Ioc_union_Ioi_eq_Ioi hcq] using hpart.union htail

/-- The Hankel moments are bounded on a horizontal bank by a double exponential and
a polynomial, uniformly when the parameter is in a bounded ball. -/
theorem norm_kernel_bank_mul_pow_le {B : ℝ} {s : ℂ} (hs : ‖1 - s‖ ≤ B)
    {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (‖kernel s (point u π)‖ * ‖point u π‖ ^ n ≤
      Real.exp (B * π) * (Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ n)) ∧
    (‖kernel s (point u (-π))‖ * ‖point u (-π)‖ ^ n ≤
      Real.exp (B * π) * (Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ n)) := by
  have h (y : ℝ) (hy : |y| = π) (he : exp (point u y) = -(Real.exp u : ℂ)) :
      ‖kernel s (point u y)‖ * ‖point u y‖ ^ n ≤
        Real.exp (B * π) * (Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ n) := by
    have hRe : (1 - s).re ≤ B :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hs)
    have hIm : |(1 - s).im| ≤ B := (Complex.abs_im_le_norm _).trans hs
    have hP : -((1 - s).im * y) ≤ B * π := by
      rw [← hy]
      exact (neg_le_abs _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hIm (abs_nonneg _))
    rw [kernel, norm_exp, add_re, he, neg_re, ofReal_re, mul_re, point_re, point_im]
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hRe hu, hP]
    · gcongr
      exact (norm_point_pi_le hu hy).trans (by linarith)
  exact ⟨h π (abs_of_pos Real.pi_pos) (exp_point_pi u),
    h (-π) (by rw [abs_neg, abs_of_pos Real.pi_pos]) (exp_point_neg_pi u)⟩

/-- Integrability of the Hankel kernel times every polynomial moment on the upper bank. -/
theorem integrableOn_upper_moment (s : ℂ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => kernel s (point u π) * point u π ^ n) (Ioi c) := by
  refine ((integrableOn_bankWeight ‖1 - s‖ n c).const_mul
    (Real.exp (‖1 - s‖ * π))).mono' (by unfold kernel point; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa only [norm_mul, norm_pow] using (norm_kernel_bank_mul_pow_le le_rfl (hc.trans hu.le) n).1

/-- Integrability of the Hankel kernel times every polynomial moment on the lower bank. -/
theorem integrableOn_lower_moment (s : ℂ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => kernel s (point u (-π)) * point u (-π) ^ n) (Ioi c) := by
  refine ((integrableOn_bankWeight ‖1 - s‖ n c).const_mul
    (Real.exp (‖1 - s‖ * π))).mono' (by unfold kernel point; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa only [norm_mul, norm_pow] using (norm_kernel_bank_mul_pow_le le_rfl (hc.trans hu.le) n).2

/-- The exponential substitution on a bank recovers the signed Hankel kernel. -/
private theorem bank_change (s : ℂ) (u y : ℝ)
    (hy : exp (point u y) = -(Real.exp u : ℂ)) :
    (Real.exp u : ℂ) * (exp (-(Real.exp u : ℂ)) * exp (-s * point u y)) =
      -kernel s (point u y) := by
  have h := calc
    kernel s (point u y) =
        exp (exp (point u y)) * exp (-s * point u y) * exp (point u y) := by
      rw [kernel, ← exp_add, ← exp_add]
      congr 1
      ring
    _ = -((Real.exp u : ℂ) * (exp (-(Real.exp u : ℂ)) * exp (-s * point u y))) := by
      rw [hy]
      ring
  rw [h]
  ring

/-- Euler's reciprocal Gamma Hankel formula in logarithmic coordinates. -/
theorem inv_Gamma_eq_contourIntegral (s : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    (Complex.Gamma s)⁻¹ = contourIntegral (kernel s) c / (2 * (π : ℂ) * I) := by
  let bank (r : ℝ) :=
    exp (-r) * (exp (-s * ((Real.log r : ℂ) - π * I)) -
      exp (-s * ((Real.log r : ℂ) + π * I)))
  have hB : (∫ r in Ioi (Real.exp c), bank r) =
      (∫ u in Ioi c, kernel s (point u π)) - ∫ u in Ioi c, kernel s (point u (-π)) := by
    have hu : IntegrableOn (fun u => kernel s (point u π)) (Ioi c) := by
      simpa only [pow_zero, mul_one] using integrableOn_upper_moment s 0 hc
    have hl : IntegrableOn (fun u => kernel s (point u (-π))) (Ioi c) := by
      simpa only [pow_zero, mul_one] using integrableOn_lower_moment s 0 hc
    rw [← integral_comp_exp_Ioi bank c, ← integral_sub hu hl]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    dsimp only [bank]
    simp only [Real.log_exp, Complex.real_smul]
    rw [show (u : ℂ) - (π : ℂ) * I = point u (-π) by simp [point, sub_eq_add_neg],
      show (u : ℂ) + (π : ℂ) * I = point u π from rfl]
    simp only [mul_sub]
    rw [bank_change s u (-π) (exp_point_neg_pi u), bank_change s u π (exp_point_pi u)]
    ring
  have hV : (∫ θ : ℝ in -π..π, exp (Real.exp c * exp (θ * I)) *
      exp (-s * ((Real.log (Real.exp c) : ℂ) + θ * I)) *
        (I * Real.exp c * exp (θ * I))) =
      I * ∫ θ : ℝ in -π..π, kernel s (point c θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [Real.log_exp, ← exp_point c θ, show ((c : ℂ) + (θ : ℂ) * I) = point c θ from rfl]
    have hθ : I * (Real.exp c : ℂ) * exp ((θ : ℂ) * I) = I * exp (point c θ) := by
      rw [exp_point, mul_assoc]
    rw [hθ]
    rw [kernel, exp_add, show (1 - s) * point c θ = -s * point c θ + point c θ by ring,
      exp_add]
    ring
  have h := (DLMF.Gamma.inv_Gamma_eq_hankel_fixed_radius s (Real.exp_pos c)).2.2
  change _ = ((∫ t in Ioi (Real.exp c), bank t) + _) / _ at h
  rw [hB, hV] at h
  exact h

/-- A unit gap in the real parts gives an exponential bound for the shifted Laplace kernel. -/
private theorem norm_exp_laplace_le {a ℓ v : ℝ} {w : ℂ}
    (hw : ℓ + 1 ≤ w.re) (hv : a < v) :
    ‖exp (((ℓ : ℂ) - w) * ((v : ℂ) - a))‖ ≤ Real.exp (-(v - a)) := by
  simp only [norm_exp, Real.exp_le_exp, mul_re, sub_re, sub_im, ofReal_im, ofReal_re,
    sub_self, mul_zero, sub_zero]
  calc
    (ℓ - w.re) * (v - a) ≤ (-1) * (v - a) :=
      mul_le_mul_of_nonneg_right (by linarith only [hw]) (sub_nonneg.mpr hv.le)
    _ = _ := by ring

/-- The shifted Laplace integral gives the reciprocal distance from the pole. -/
private theorem integral_exp_shift (a ℓ : ℝ) {w : ℂ} (hw : ℓ < w.re) :
    (∫ v in Ioi a, exp (((ℓ : ℂ) - w) * ((v : ℂ) - a))) = (w - ℓ)⁻¹ := by
  let d : ℂ := (ℓ : ℂ) - w
  have hd : d.re < 0 := by simp only [d, sub_re, ofReal_re, sub_neg.mpr hw]
  calc
    _ = exp (-(d * a)) * ∫ v in Ioi a, exp (d * v) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [← exp_add]
      congr 1
      unfold d
      ring
    _ = -1 / d := by
      rw [integral_exp_mul_complex_Ioi hd]
      have h : exp (-(d * a)) * exp (d * a) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      rw [← mul_div_assoc, mul_neg, h]
    _ = _ := by rw [neg_div, ← div_neg, show -d = w - ℓ by simp [d], one_div]

/-- Exchanging the Laplace and contour parameters inserts the reciprocal pole factor. -/
private theorem integral_laplace_swap (a ℓ : ℝ) {μ : Measure ℝ} [SigmaFinite μ]
    {q : ℝ → ℂ} (hq : Continuous q) (hK : Integrable (fun r => kernel a (q r)) μ)
    (hre : ∀ᵐ r ∂μ, ℓ + 1 ≤ (q r).re) :
    IntegrableOn (fun v : ℝ => exp ((ℓ : ℂ) * ((v : ℂ) - a)) * (∫ r, kernel v (q r) ∂μ))
      (Ioi a) ∧
    (∫ v in Ioi a, exp ((ℓ : ℂ) * ((v : ℂ) - a)) * (∫ r, kernel v (q r) ∂μ)) =
      ∫ r, kernel a (q r) / (q r - ℓ) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi a)
  let F (p : ℝ × ℝ) := kernel a (q p.1) * exp (((ℓ : ℂ) - q p.1) * ((p.2 : ℂ) - a))
  have hcont : Continuous F := by unfold F kernel; fun_prop
  have hv : ∀ᵐ v ∂ν, a < v := ae_restrict_mem measurableSet_Ioi
  have hExp : Integrable (fun v : ℝ => Real.exp (-(v - a))) ν := by
    have h := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) a).const_mul (Real.exp a)
    simp only [← Real.exp_add, neg_one_mul, neg_sub] at h ⊢
    convert h using 1
  have hF : Integrable F (μ.prod ν) := by
    refine (hK.norm.mul_prod hExp).mono' hcont.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (by
      change MeasurableSet {p : ℝ × ℝ | ‖F p‖ ≤ ‖kernel a (q p.1)‖ * Real.exp (-(p.2 - a))}
      exact measurableSet_le hcont.norm.measurable (by unfold kernel; fun_prop))).mpr
    filter_upwards [hre] with r hr
    filter_upwards [hv] with v hv'
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_exp_laplace_le hr hv') (norm_nonneg _)
  have he (v : ℝ) :
      exp ((ℓ : ℂ) * ((v : ℂ) - a)) * (∫ r, kernel v (q r) ∂μ) = ∫ r, F (r, v) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [F, kernel]
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  constructor
  · simp_rw [he]
    exact hF.integral_prod_right
  simp_rw [he]
  rw [← integral_integral_swap (μ := μ) (ν := ν) (f := fun r v => F (r, v)) hF]
  apply integral_congr_ae
  filter_upwards [hre] with r hr
  have hr' : ℓ < (q r).re := by linarith only [hr]
  rw [show (fun v => F (r, v)) =
    (fun v : ℝ => kernel a (q r) * exp (((ℓ : ℂ) - q r) * ((v : ℂ) - a))) from rfl,
    integral_const_mul, integral_exp_shift a ℓ hr', div_eq_mul_inv]

/-- The exponentially weighted reciprocal Gamma integral is a normalized shifted Hankel integral.
-/
private theorem integral_weighted_inv_Gamma (a ℓ : ℝ) (hℓ : 0 < ℓ) :
    (∫ v in Ioi a, exp ((ℓ : ℂ) * ((v : ℂ) - a)) * (Complex.Gamma v)⁻¹) =
      contourIntegral (fun w => kernel a w / (w - ℓ)) (ℓ + 1) / (2 * (π : ℂ) * I) := by
  let c : ℝ := ℓ + 1
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let U (v : ℝ) := ∫ u in Ioi c, kernel (v : ℂ) (point u π)
  let L (v : ℝ) := ∫ u in Ioi c, kernel (v : ℂ) (point u (-π))
  let V (v : ℝ) := ∫ y in Ioc (-π) π, kernel (v : ℂ) (point c y)
  let E (v : ℝ) := exp ((ℓ : ℂ) * ((v : ℂ) - a))
  have hcont {r : ℝ} : Continuous (fun u => point u r) := by unfold point; fun_prop
  have hcontV : Continuous (fun y => point c y) := by unfold point; fun_prop
  have hKV : Continuous (fun y => kernel (a : ℂ) (point c y)) := by
    unfold kernel point
    fun_prop
  have hU := integral_laplace_swap a ℓ (μ := volume.restrict (Ioi c)) (q := fun u => point u π)
    hcont (by simpa only [IntegrableOn, pow_zero, mul_one] using integrableOn_upper_moment a 0 hc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa only [point_re] using hu.le)
  have hL := integral_laplace_swap a ℓ (μ := volume.restrict (Ioi c)) (q := fun u => point u (-π))
    hcont (by simpa only [IntegrableOn, pow_zero, mul_one] using integrableOn_lower_moment a 0 hc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa only [point_re] using hu.le)
  have hV := integral_laplace_swap a ℓ (μ := volume.restrict (Ioc (-π) π)) (q := fun y => point c y)
    hcontV (hKV.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => by rw [point_re])
  have hp : -π ≤ π := neg_le_self Real.pi_pos.le
  have hpoint (v : ℝ) : E v * (Complex.Gamma v)⁻¹ =
      (E v * U v - E v * L v + I * (E v * V v)) / (2 * (π : ℂ) * I) := by
    rw [inv_Gamma_eq_contourIntegral _ hc]
    simp only [contourIntegral, intervalIntegral.integral_of_le hp, U, L, V]
    ring
  simp_rw [show (fun v : ℝ => exp ((ℓ : ℂ) * ((v : ℂ) - a)) * (Complex.Gamma v)⁻¹) =
    (fun v => (E v * U v - E v * L v + I * (E v * V v)) / (2 * (π : ℂ) * I)) from funext hpoint]
  have hUi : IntegrableOn (fun v => E v * U v) (Ioi a) := hU.1
  have hLi : IntegrableOn (fun v => E v * L v) (Ioi a) := hL.1
  have hVi : IntegrableOn (fun v => E v * V v) (Ioi a) := hV.1
  rw [integral_div]
  have hsum : (∫ v in Ioi a, E v * U v - E v * L v + I * (E v * V v)) =
      (∫ v in Ioi a, E v * U v - E v * L v) + ∫ v in Ioi a, I * (E v * V v) :=
    integral_add (f := fun v => E v * U v - E v * L v) (g := fun v => I * (E v * V v))
      (hUi.sub hLi) (hVi.const_mul I)
  rw [hsum, integral_sub hUi hLi, integral_const_mul]
  dsimp only [E, U, L, V]
  rw [hU.2, hL.2, hV.2, contourIntegral, intervalIntegral.integral_of_le hp]

/-- Integrating the Hankel reciprocal Gamma formula gives the logarithmic denominator
on a contour lying to the right of the pole. -/
theorem integral_eq_outer_contour (a t : ℝ) (ht : 1 < t)
    (hV : IntegrableOn (fun v : ℝ => t ^ (v - 1) / Real.Gamma v) (Ici a)) :
    ((∫ v in Ici a, t ^ (v - 1) / Real.Gamma v : ℝ) : ℂ) =
      ((t ^ (a - 1) : ℝ) : ℂ) *
        (contourIntegral (fun w => kernel a w / (w - Real.log t)) (Real.log t + 1) /
          (2 * (π : ℂ) * I)) := by
  have ht₀ := zero_lt_one.trans ht
  have ht₁ := Real.log_pos ht
  rw [integral_Ici_eq_integral_Ioi]
  have he := (Complex.ofRealCLM.integral_comp_comm (hV.mono_set Ioi_subset_Ici_self)).symm
  change ((∫ v in Ioi a, t ^ (v - 1) / Real.Gamma v : ℝ) : ℂ) =
    ∫ v in Ioi a, ((t ^ (v - 1) / Real.Gamma v : ℝ) : ℂ) at he
  rw [he, ← integral_weighted_inv_Gamma a _ ht₁, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [Gamma_ofReal, ← ofReal_inv, ← ofReal_sub, ← ofReal_mul, ← ofReal_exp,
    ← ofReal_mul, ← ofReal_mul]
  congr 1
  rw [div_eq_mul_inv, ← mul_assoc]
  congr 1
  rw [Real.rpow_def_of_pos ht₀, Real.rpow_def_of_pos ht₀, ← Real.exp_add]
  congr 1
  ring

/-- The polar denominator is separated from zero on either horizontal bank. -/
theorem norm_sub_real_ge_pi (x : ℝ) {y : ℝ} (hy : |y| = π) (ℓ : ℝ) :
    π ≤ ‖point x y - (ℓ : ℂ)‖ := by
  simpa only [sub_im, point_im, ofReal_im, sub_zero, hy] using
    Complex.abs_im_le_norm (point x y - (ℓ : ℂ))

/-- The polar logarithmic integrand is integrable on each horizontal bank. -/
theorem integrableOn_polar_bank (s : ℂ) (ℓ : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {y : ℝ} (hy : y = π ∨ y = -π) :
    IntegrableOn (fun u => kernel s (point u y) / (point u y - (ℓ : ℂ))) (Ioi c) := by
  have hy' : |y| = π := by rcases hy with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]
  have hK : IntegrableOn (fun u => kernel s (point u y)) (Ioi c) := by
    rcases hy with rfl | rfl
    · simpa only [pow_zero, mul_one] using integrableOn_upper_moment s 0 hc
    · simpa only [pow_zero, mul_one] using integrableOn_lower_moment s 0 hc
  have h := fun u => norm_sub_real_ge_pi u hy' ℓ
  have hF : Continuous (fun u => kernel s (point u y) / (point u y - (ℓ : ℂ))) := by
    refine Continuous.div (by unfold kernel point; fun_prop) (by unfold point; fun_prop) ?_
    exact fun u => norm_pos_iff.mp (Real.pi_pos.trans_le (h u))
  refine (hK.norm.div_const π).mono' hF.aestronglyMeasurable ?_
  filter_upwards with u
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) Real.pi_pos (norm_sub_real_ge_pi u hy' ℓ)

/-- A convergent half-line integral splits at an intermediate endpoint. -/
private theorem integral_Ioi_eq_interval_add {c d : ℝ} {f : ℝ → ℂ}
    (hcd : c ≤ d) (hf : IntegrableOn f (Ioi c)) :
    (∫ x in Ioi c, f x) = (∫ x in c..d, f x) + ∫ x in Ioi d, f x := by
  rw [intervalIntegral.integral_of_le hcd, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hcd)),
    Ioc_union_Ioi_eq_Ioi hcd]

open TauCeti.Contour in
/-- Closing the rectangle about the real pole contributes the kernel value times `2πi`. -/
private theorem rectangle_integral_pole (s : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let f := fun w => kernel s w / (w - (ℓ : ℂ))
    (∫ x in (0 : ℝ)..(ℓ + 1), f (point x (-π))) -
      (∫ x in (0 : ℝ)..(ℓ + 1), f (point x π)) +
      I * (∫ y in -π..π, f (point (ℓ + 1) y)) -
      I * (∫ y in -π..π, f (point 0 y)) =
        (2 * (π : ℂ) * I) * kernel s ℓ := by
  dsimp only
  let f (z : ℂ) := kernel s z / (z - (ℓ : ℂ))
  let p : ℂ := ℓ
  let A := point 0 (-π)
  let B := point (ℓ + 1) π
  let Q : Cycle := (rectPolygon A B).contourCycle
  have hint : p ∈ Ioo A.re B.re ×ℂ Ioo A.im B.im := by
    simp only [A, B, point_re, point_im, p, ofReal_re, ofReal_im, mem_reProdIm,
      mem_Ioo, neg_lt_zero]
    exact ⟨⟨hℓ, by linarith⟩, Real.pi_pos, Real.pi_pos⟩
  have hRe : A.re ≤ B.re := by simp only [A, B, point_re]; positivity
  have hIm : A.im ≤ B.im := by simp only [A, B, point_im]; exact neg_le_self Real.pi_pos.le
  have hp : p ∉ frontier (Rectangle A B) := by
    rw [← interior_rectangle hRe hIm] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hTrace : Cycle.trace Q = frontier (Rectangle A B) := by
    dsimp only [Q]
    rw [Polygon.trace_contourCycle, boundary_rectPolygon]
  have hK : Differentiable ℂ (kernel s) := by unfold kernel; fun_prop
  have hne {w : ℂ} (hw : w ∈ frontier (Rectangle A B)) : w - p ≠ 0 := by
    intro he
    have e : w = p := sub_eq_zero.mp he
    exact hp (e ▸ hw)
  have hf : ContinuousOn f (frontier (Rectangle A B)) :=
    hK.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const) fun _ hw => hne hw
  have hB : Cycle.integral f Q =
      (∫ x in (0 : ℝ)..(ℓ + 1), f (point x (-π))) -
      (∫ x in (0 : ℝ)..(ℓ + 1), f (point x π)) +
      I * (∫ y in -π..π, f (point (ℓ + 1) y)) -
      I * (∫ y in -π..π, f (point 0 y)) := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.integral_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def, integral_rectBoundary hf]
    simp only [A, B, point_re, point_im, smul_eq_mul]
    rfl
  rw [← hB]
  let g (z : ℂ) := dslope (kernel s) p z
  let j (z : ℂ) := (z - p)⁻¹
  have hg (z : ℂ) : AnalyticAt ℂ g z := (hK.analyticAt z).dslope p
  have hj : ContinuousOn j (Cycle.trace Q) := by
    rw [hTrace]
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun _ hw => hne hw
  have he : EqOn f (fun w => g w + kernel s p • j w) (Cycle.trace Q) := by
    rw [hTrace]
    intro w hw
    have hw' : w ≠ p := fun hw' => hp (hw' ▸ hw)
    simp only [f, g, j, dslope_of_ne _ hw', slope_def_field, smul_eq_mul,
      div_eq_mul_inv, sub_mul, sub_add_cancel, p]
  have hg0 : Cycle.integral g Q = 0 := by
    refine Cycle.homologyCauchyTheorem isOpen_univ
      (Cycle.isIn_iff.mpr (subset_univ _))
      (fun z _ => (hg z).differentiableAt.differentiableWithinAt) ?_
    exact Cycle.isNullHomologous_iff.mpr fun z hz => (hz (mem_univ z)).elim
  have hW : Cycle.windingNumber p Q = 1 := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def]
    exact windingNumber_rectBoundary_eq_one hint
  have hC : Cycle.integral j Q = 2 * (π : ℂ) * I := by
    have hjp := Cycle.windingNumber_eq_integral_of_not_mem_trace Q (hTrace ▸ hp)
    rw [hW] at hjp
    have hne : 2 * (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    apply mul_left_cancel₀ (inv_ne_zero hne)
    rw [inv_mul_cancel₀ hne]
    exact hjp.symm
  have hj' : ContinuousOn (fun w => kernel s p • j w) (Cycle.trace Q) :=
    hj.const_smul (kernel s p)
  have hAdd : Cycle.integral (fun w => g w + kernel s p • j w) Q =
      Cycle.integral g Q + Cycle.integral (fun w => kernel s p • j w) Q :=
    Cycle.integral_add (f := g) (g := fun w => kernel s p • j w)
      (fun z _ => (hg z).continuousAt.continuousWithinAt) hj'
  rw [Cycle.integral_congr he, hAdd, hg0, zero_add, Cycle.integral_smul, hC, smul_eq_mul]
  exact mul_comm _ _

/-- Moving the Hankel integral from the right of the pole to the imaginary axis
extracts the residue (e^{t}t^{1-a}) before normalization. -/
theorem contourIntegral_sub_eq_residue (s : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let f := fun w => kernel s w / (w - (ℓ : ℂ))
    contourIntegral f (ℓ + 1) - contourIntegral f 0 = (2 * (π : ℂ) * I) * kernel s ℓ := by
  dsimp only
  have h : (0 : ℝ) ≤ ℓ + 1 := by positivity
  rw [contourIntegral, contourIntegral,
    integral_Ioi_eq_interval_add h (integrableOn_polar_bank s ℓ le_rfl (Or.inl rfl)),
    integral_Ioi_eq_interval_add h (integrableOn_polar_bank s ℓ le_rfl (Or.inr rfl))]
  linear_combination rectangle_integral_pole s hℓ

/-- The exponential term removed from the Volterra integral leaves a Hankel
integral of fixed radius. -/
theorem integral_sub_exp_eq_contour (a t : ℝ) (ht : 1 < t)
    (hV : IntegrableOn (fun v : ℝ => t ^ (v - 1) / Real.Gamma v) (Ici a)) :
    (((∫ v in Ici a, t ^ (v - 1) / Real.Gamma v) - Real.exp t : ℝ) : ℂ) =
      ((t ^ (a - 1) : ℝ) : ℂ) *
        (contourIntegral (fun w => kernel a w / (w - Real.log t)) 0 / (2 * (π : ℂ) * I)) := by
  let f (w : ℂ) := kernel a w / (w - Real.log t)
  let K : ℂ := 2 * (π : ℂ) * I
  have hK : K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have h := contourIntegral_sub_eq_residue (a : ℂ) (Real.log_pos ht)
  change contourIntegral f (Real.log t + 1) - contourIntegral f 0 = K * kernel a (Real.log t) at h
  have ht₀ := zero_lt_one.trans ht
  have hexp : ((t ^ (a - 1) : ℝ) : ℂ) * kernel a (Real.log t) = (Real.exp t : ℂ) := by
    rw [kernel, Real.rpow_def_of_pos ht₀, ofReal_exp, ← exp_add, ← ofReal_exp, Real.exp_log ht₀]
    push_cast
    congr 1
    ring
  rw [ofReal_sub, integral_eq_outer_contour a t ht hV]
  change ((t ^ (a - 1) : ℝ) : ℂ) * (contourIntegral f (Real.log t + 1) / K) - _ =
    ((t ^ (a - 1) : ℝ) : ℂ) * (contourIntegral f 0 / K)
  rw [sub_eq_iff_eq_add.mp h, add_div, mul_add, mul_div_cancel_left₀ _ hK, hexp,
    add_sub_cancel_left]

end DLMF.Gamma.VolterraHankel
