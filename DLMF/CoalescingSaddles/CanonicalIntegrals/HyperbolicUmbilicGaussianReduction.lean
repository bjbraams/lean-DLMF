/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Airy.Basic.Definitions
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import DLMF.Airy.IntegralRepresentations.Oscillatory
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries

/-!
# Gaussian reduction of the hyperbolic umbilic

For real parameters, the integral in DLMF 36.2.5 over two cubic contours
can be shifted to a horizontal product contour in the upper half-plane.
Mean and half-difference coordinates separate a transverse Gaussian.
Mathlib's `integral_cexp_quadratic` integrates it with the principal half power.

The cubic contour also gives the fold-Airy formula for a complex linear
coefficient. Absolute integrability of the cubic contours supports both reductions.

## Main results

* `HyperbolicUmbilic.integrable_hyperbolicUmbilicContourIntegrand`.
* `HyperbolicUmbilic.integral_foldContourIntegrand_eq_airyAi`.
* `HyperbolicUmbilic.integral_exp_cubic_add_mul_I_eq_airyAi`.
* `HyperbolicUmbilic.hyperbolicUmbilicIntegral_eq_horizontal`.
* `HyperbolicUmbilic.hyperbolicUmbilicIntegral_eq_gaussianHorizontal`.
-/

public noncomputable section

open Complex Filter Set Metric MeasureTheory Asymptotics
open scoped Real Topology

namespace DLMF.CoalescingSaddles.HyperbolicUmbilic

/-- `Im t³ = |r|³` on the cubic V-contour `t = cuspoidContour 1 r`. -/
private lemma im_cuspoidContour_one_pow_three (r : ℝ) : (cuspoidContour 1 r ^ 3).im = |r| ^ 3 := by
  have h := cuspoidContour_pow 1 r
  norm_num at h
  rw [h, I_mul_im, ← ofReal_pow, ofReal_re]

/-- Elementary bound `B a² + A a ≤ a³ - a²/2 + (B + 1)³ + A²/2` for `a, A, B ≥ 0`. -/
private lemma mul_sq_add_mul_le_cube_bound {a A B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    B * a ^ 2 + A * a ≤ a ^ 3 - a ^ 2 / 2 + (B + 1) ^ 3 + A ^ 2 / 2 := by
  have h1 : A * a ≤ a ^ 2 / 2 + A ^ 2 / 2 := by nlinarith [sq_nonneg (A - a)]
  have h2 : 0 ≤ a ^ 2 * (a - (B + 1)) + (B + 1) ^ 3 := by
    rcases le_total (B + 1) a with h | h
    · have : 0 ≤ a ^ 2 * (a - (B + 1)) := mul_nonneg (sq_nonneg a) (by linarith)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ B + 1) 3]
    · have ha2 : a ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
      have : a ^ 2 * (B + 1 - a) ≤ (B + 1) ^ 2 * (B + 1) :=
        mul_le_mul ha2 (by linarith) (by linarith) (sq_nonneg _)
      nlinarith
  nlinarith

/-- `Im(c t) ≥ -‖c‖ |r|` on the cubic V-contour. -/
private lemma neg_norm_mul_le_im_mul_cuspoidContour_one (c : ℂ) (r : ℝ) :
    -(‖c‖ * |r|) ≤ (c * cuspoidContour 1 r).im := by
  have := neg_abs_le (c * cuspoidContour 1 r).im
  have h2 := abs_im_le_norm (c * cuspoidContour 1 r)
  rw [norm_mul, norm_cuspoidContour] at h2
  linarith

/-- Gaussian bound for the cubic integrand with a complex linear coefficient. -/
private lemma norm_foldContourIntegrand_le (c : ℂ) (r : ℝ) :
    ‖cuspoidContourDir 1 r * exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r))‖ ≤
      Real.exp (1 + ‖c‖ ^ 2 / 2) * Real.exp (-(1 / 2) * r ^ 2) := by
  rw [norm_mul, norm_cuspoidContourDir, one_mul, norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)).re =
      -((cuspoidContour 1 r ^ 3).im + (c * cuspoidContour 1 r).im) := by
    simp [mul_re, add_im]
  rw [hre, im_cuspoidContour_one_pow_three]
  have h1 := neg_norm_mul_le_im_mul_cuspoidContour_one c r
  have h2 := mul_sq_add_mul_le_cube_bound (A := ‖c‖) (abs_nonneg r) (le_refl (0 : ℝ))
  rw [sq_abs] at h2
  nlinarith

/-- Measurability of the cubic integrand with complex linear coefficient. -/
private lemma measurable_foldContourIntegrand (c : ℂ) :
    Measurable fun r : ℝ =>
      cuspoidContourDir 1 r * exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)) :=
  (measurable_cuspoidContourDir 1).mul (measurable_exp.comp (measurable_const.mul
    (((measurable_cuspoidContour 1).pow_const 3).add
      (measurable_const.mul (measurable_cuspoidContour 1)))))

/-- Integrability of the cubic integrand with complex linear coefficient. -/
private lemma integrable_foldContourIntegrand (c : ℂ) :
    Integrable fun r : ℝ =>
      cuspoidContourDir 1 r * exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)) :=
  Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
    (measurable_foldContourIntegrand c).aestronglyMeasurable
    (ae_of_all _ fun r => by simpa using norm_foldContourIntegrand_le c r)

/-- The fold integral with a complex linear coefficient:
`∫ exp(i(t³ + ct)) dt = (2π/3^{1/3}) Ai(c/3^{1/3})` over the cubic V-contour (36.2.13 for
complex `c`). -/
theorem integral_foldContourIntegrand_eq_airyAi (c : ℂ) :
    ∫ r : ℝ, cuspoidContourDir 1 r *
        exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)) =
      2 * π / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        DLMF.Airy.airyAi (c / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) := by
  set a : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ) with ha_def
  have ha : 0 < a := by positivity
  have ha3 : (a : ℂ) ^ 3 = 3 := by
    have : a ^ 3 = 3 := by
      rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact_mod_cast this
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  set w : ℂ := c / a with hw_def
  have hw : (a : ℂ) * w = c := by rw [hw_def]; field_simp
  clear_value w
  set Kf : ℂ → ℂ := fun t => exp (t ^ 3 / 3 - w * t) with hKf
  set F : ℝ → ℂ := fun r => cuspoidContourDir 1 r *
    exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)) with hF
  have hint : Integrable F := integrable_foldContourIntegrand c
  set u : ℂ := exp (((π / 6 : ℝ) : ℂ) * I) with hu
  have hu3 : u ^ 3 = I := DLMF.Airy.IntegralRepresentation.exp_sixth_cube
  have hθ : (cuspoidAngle 1 : ℂ) = ((π / 6 : ℝ) : ℂ) := by
    unfold cuspoidAngle; push_cast; ring
  have hv : exp (((-π / 3 : ℝ) : ℂ) * I) = -I * u := DLMF.Airy.IntegralRepresentation.exp_neg_third
  have hv' : exp (((π / 3 : ℝ) : ℂ) * I) = u ^ 2 := by
    rw [hu, ← exp_nat_mul]; congr 1; push_cast; ring
  have hm : exp (-(cuspoidAngle 1 : ℂ) * I) = -I * u ^ 2 := by
    rw [neg_mul, exp_neg, hθ, ← hu]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-I) * hu3 - I_sq
  -- the right ray
  set g : ℝ → ℂ := fun ρ : ℝ =>
    exp (((-π / 3 : ℝ) : ℂ) * I) * Kf ((ρ : ℂ) * exp (((-π / 3 : ℝ) : ℂ) * I)) with hg
  have hR : ∫ r in Ioi (0 : ℝ), F r =
      I * (a⁻¹ : ℝ) * DLMF.Airy.rayIntegral Kf (-π / 3) 0 := by
    have h1 : ∀ r ∈ Ioi (0 : ℝ), F r = I * g (a * r) := by
      intro r hr
      simp only [hF, hg, hKf]
      rw [cuspoidContour, cuspoidContourDir_of_nonneg 1 (le_of_lt hr), hθ, hv, ← hu]
      have e : I * (((r : ℂ) * u) ^ 3 + c * ((r : ℂ) * u)) =
          (((a * r : ℝ) : ℂ) * (-I * u)) ^ 3 / 3 - w * (((a * r : ℝ) : ℂ) * (-I * u)) := by
        push_cast
        linear_combination ((a : ℂ) ^ 3 * (r : ℂ) ^ 3 * I * u ^ 3 / 3) * I_sq +
          (-(r : ℂ) ^ 3 * I * u ^ 3 / 3) * ha3 + (-I * r * u) * hw
      rw [e]
      linear_combination (u * exp ((((a * r : ℝ) : ℂ) * (-I * u)) ^ 3 / 3 -
        w * (((a * r : ℝ) : ℂ) * (-I * u)))) * I_sq
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      integral_comp_mul_left_Ioi g 0 ha, mul_zero, hg, DLMF.Airy.rayIntegral, Complex.real_smul]
    ring
  -- the left ray
  set g' : ℝ → ℂ := fun ρ : ℝ =>
    exp (((π / 3 : ℝ) : ℂ) * I) * Kf ((ρ : ℂ) * exp (((π / 3 : ℝ) : ℂ) * I)) with hg'
  have hL : ∫ r in Iic (0 : ℝ), F r =
      -I * (a⁻¹ : ℝ) * DLMF.Airy.rayIntegral Kf (π / 3) 0 := by
    have := integral_comp_neg_Ioi 0 F
    rw [neg_zero] at this
    rw [← this]
    have h1 : ∀ r ∈ Ioi (0 : ℝ), F (-r) = -I * g' (a * r) := by
      intro r hr
      simp only [hF, hg', hKf]
      rw [cuspoidContour, cuspoidContourDir_of_odd_of_neg (by decide : ¬ Even 1)
        (by linarith [hr.out] : -r < 0), hm, hv']
      have e : I * ((((-r : ℝ) : ℂ) * (-I * u ^ 2)) ^ 3 + c * (((-r : ℝ) : ℂ) * (-I * u ^ 2)))
          = (((a * r : ℝ) : ℂ) * u ^ 2) ^ 3 / 3 - w * (((a * r : ℝ) : ℂ) * u ^ 2) := by
        push_cast
        linear_combination ((r : ℂ) ^ 3 * u ^ 6 * (I ^ 2 - 1) + c * r * u ^ 2) * I_sq +
          (-(r : ℂ) ^ 3 * u ^ 6 / 3) * ha3 + ((r : ℂ) * u ^ 2) * hw
      rw [e]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      integral_comp_mul_left_Ioi g' 0 ha, mul_zero, hg', DLMF.Airy.rayIntegral, Complex.real_smul]
    ring
  -- the Airy contour integral as two rays
  have hKd : Differentiable ℂ Kf := by rw [hKf]; fun_prop
  obtain ⟨G, hG⟩ := hKd.isExactOn_univ
  have hKc : Continuous Kf := by rw [hKf]; fun_prop
  have hcont := DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays
    (fun t => hG t (mem_univ t)) hKc (-π / 3) (π / 3)
    (DLMF.Airy.IntegralRepresentation.integrableOn_ray w
        (DLMF.Airy.IntegralRepresentation.exp_three_mul _ (-1)
      (by push_cast; ring)))
    (DLMF.Airy.IntegralRepresentation.integrableOn_ray w
        (DLMF.Airy.IntegralRepresentation.exp_three_mul _ 0
      (by push_cast; ring)))
  have hAi := DLMF.Airy.airyAi_contour_integral w
  rw [← hKf, hcont] at hAi
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := 0),
    hL, hR, hAi]
  generalize DLMF.Airy.rayIntegral Kf (-π / 3) 0 = A
  generalize DLMF.Airy.rayIntegral Kf (π / 3) 0 = B
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (A - B) * I_sq

/-- `Im(c t) ≥ -|c| |r|` on the cubic V-contour, real `c`. -/
private lemma neg_abs_mul_le_im_ofReal_mul_cuspoidContour_one (c : ℝ) (r : ℝ) :
    -(|c| * |r|) ≤ ((c : ℂ) * cuspoidContour 1 r).im := by
  simpa using neg_norm_mul_le_im_mul_cuspoidContour_one (c : ℂ) r

/-- Gaussian bound for the hyperbolic umbilic integrand on the product of V-contours. -/
private lemma norm_hyperbolicUmbilicContourIntegrand_le (x y z : ℝ) (p : ℝ × ℝ) :
    ‖cuspoidContourDir 1 p.1 * cuspoidContourDir 1 p.2 *
        exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 p.1) (cuspoidContour 1 p.2) x y z)‖
      ≤ Real.exp (2 * (|z| / 2 + 1) ^ 3 + x ^ 2 / 2 + y ^ 2 / 2) *
        (Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2)) := by
  rw [norm_mul, norm_mul, norm_cuspoidContourDir, norm_cuspoidContourDir, one_mul, one_mul,
    norm_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set σ := cuspoidContour 1 p.1
  set τ := cuspoidContour 1 p.2
  have hre : (I * hyperbolicUmbilicPotential σ τ x y z).re =
      -((σ ^ 3).im + (τ ^ 3).im + ((z : ℂ) * (σ * τ)).im + ((y : ℂ) * τ).im +
        ((x : ℂ) * σ).im) := by
    simp only [hyperbolicUmbilicPotential, mul_re, I_re, I_im, add_im, zero_mul, one_mul,
      zero_sub]
    ring_nf
  rw [hre, im_cuspoidContour_one_pow_three, im_cuspoidContour_one_pow_three]
  have h1 := neg_abs_mul_le_im_ofReal_mul_cuspoidContour_one x p.1
  have h2 := neg_abs_mul_le_im_ofReal_mul_cuspoidContour_one y p.2
  have h3 : -(|z| * (|p.1| * |p.2|)) ≤ ((z : ℂ) * (σ * τ)).im := by
    have := neg_abs_le ((z : ℂ) * (σ * τ)).im
    have h := abs_im_le_norm ((z : ℂ) * (σ * τ))
    rw [norm_mul, norm_mul, norm_cuspoidContour, norm_cuspoidContour, norm_real,
      Real.norm_eq_abs] at h
    linarith
  have h4 : |z| * (|p.1| * |p.2|) ≤ |z| / 2 * |p.1| ^ 2 + |z| / 2 * |p.2| ^ 2 := by
    nlinarith [sq_nonneg (|p.1| - |p.2|), abs_nonneg z]
  have hB : 0 ≤ |z| / 2 := by positivity
  have c1 := mul_sq_add_mul_le_cube_bound (A := |x|) (abs_nonneg p.1) hB
  have c2 := mul_sq_add_mul_le_cube_bound (A := |y|) (abs_nonneg p.2) hB
  rw [sq_abs] at c1 c2
  rw [sq_abs p.1, sq_abs p.2] at h4
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [hx2] at c1; rw [hy2] at c2
  nlinarith

/-- Measurability of the hyperbolic umbilic integrand. -/
private lemma measurable_hyperbolicUmbilicContourIntegrand (x y z : ℝ) :
    Measurable fun p : ℝ × ℝ => cuspoidContourDir 1 p.1 * cuspoidContourDir 1 p.2 *
      exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 p.1) (cuspoidContour 1 p.2) x y z) := by
  have h1 : Measurable fun p : ℝ × ℝ => cuspoidContour 1 p.1 :=
    (measurable_cuspoidContour 1).comp measurable_fst
  have h2 : Measurable fun p : ℝ × ℝ => cuspoidContour 1 p.2 :=
    (measurable_cuspoidContour 1).comp measurable_snd
  refine (((measurable_cuspoidContourDir 1).comp measurable_fst).mul
    ((measurable_cuspoidContourDir 1).comp measurable_snd)).mul (measurable_exp.comp
    (measurable_const.mul ?_))
  unfold hyperbolicUmbilicPotential
  exact ((((h1.pow_const 3).add (h2.pow_const 3)).add
    ((measurable_const.mul h1).mul h2)).add (measurable_const.mul h2)).add
    (measurable_const.mul h1)

/-- The integrand of `hyperbolicUmbilicIntegral` is integrable on `ℝ²`. -/
theorem integrable_hyperbolicUmbilicContourIntegrand (x y z : ℝ) :
    Integrable (fun p : ℝ × ℝ => cuspoidContourDir 1 p.1 * cuspoidContourDir 1 p.2 *
      exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 p.1) (cuspoidContour 1 p.2) x y z))
      (volume : Measure (ℝ × ℝ)) := by
  have hg := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact hg.mul_prod hg
  exact Integrable.mono' (hprod.const_mul _)
    (measurable_hyperbolicUmbilicContourIntegrand x y z).aestronglyMeasurable
    (ae_of_all _ fun p => norm_hyperbolicUmbilicContourIntegrand_le x y z p)

/-! ### One-dimensional representations of the umbilic integrals (§36.2(i)) -/

/-- The horizontal cubic integrand has a Gaussian majorant at every positive height. -/
private lemma integrable_exp_cubic_add_mul_I (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun s : ℝ =>
      exp (I * (((s : ℂ) + δ * I) ^ 3 + c * ((s : ℂ) + δ * I)))) := by
  let d : ℂ := δ
  have hb : (-(3 : ℂ) * d).re < 0 := by
    change (-(3 : ℂ) * (δ : ℂ)).re < 0
    rw [← ofReal_ofNat, ← ofReal_neg, ← ofReal_mul, ofReal_re]
    linarith
  have hg := integrable_cexp_quadratic' hb (I * (c - 3 * d ^ 2)) (d ^ 3 - c * d)
  refine hg.norm.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  have h : I * (((s : ℂ) + d * I) ^ 3 + c * ((s : ℂ) + d * I)) =
      I * (s : ℂ) ^ 3 + (-(3 : ℂ) * d * (s : ℂ) ^ 2 + I * (c - 3 * d ^ 2) * s +
        (d ^ 3 - c * d)) := by
    linear_combination (3 * d * (s : ℂ) ^ 2 + 3 * I * d ^ 2 * s +
      d ^ 3 * (I ^ 2 - 1) + c * d) * I_sq
  change ‖exp (I * (((s : ℂ) + d * I) ^ 3 + c * ((s : ℂ) + d * I)))‖ ≤ _
  rw [h, exp_add, norm_mul, ← ofReal_pow, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

/-- A unit upward shift makes the cubic exponential integrable. -/
private lemma integrable_exp_cubic_add_I (c : ℂ) :
    Integrable (fun s : ℝ => exp (I * (((s : ℂ) + I) ^ 3 + c * ((s : ℂ) + I)))) := by
  simpa only [ofReal_one, one_mul] using integrable_exp_cubic_add_mul_I c zero_lt_one

/-- The coordinates of the cubic V-contour at the right endpoint. -/
theorem cuspoidContour_one_eq_right {R : ℝ} (hR : 0 ≤ R) :
    cuspoidContour 1 R = ((Real.sqrt 3 / 2 * R : ℝ) : ℂ) + ((R / 2 : ℝ) : ℂ) * I := by
  have hθ : cuspoidAngle 1 = π / 6 := by unfold cuspoidAngle; norm_num
  rw [cuspoidContour, cuspoidContourDir_of_nonneg 1 hR, hθ, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

/-- The coordinates of the cubic V-contour at the left endpoint. -/
theorem cuspoidContour_one_eq_left {R : ℝ} (hR : 0 < R) :
    cuspoidContour 1 (-R) = ((-(Real.sqrt 3 / 2 * R) : ℝ) : ℂ) + ((R / 2 : ℝ) : ℂ) * I := by
  have hθ : cuspoidAngle 1 = π / 6 := by unfold cuspoidAngle; norm_num
  rw [cuspoidContour, cuspoidContourDir_of_odd_of_neg (by decide : ¬ Even 1) (neg_neg_of_pos hR),
    hθ, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

/-- Replacing the cubic V-contour by a translated horizontal line preserves its integral
for every complex linear coefficient. -/
private lemma integral_exp_cubicContour_eq_add_mul_I (c : ℂ) {δ : ℝ} (hδ : 1 ≤ δ)
    (hc : Integrable (fun r : ℝ => cuspoidContourDir 1 r *
      exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)))) :
    (∫ r : ℝ, cuspoidContourDir 1 r *
      exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r))) =
      ∫ s : ℝ, exp (I * (((s : ℂ) + (δ : ℂ) * I) ^ 3 + c * ((s : ℂ) + (δ : ℂ) * I))) := by
  let f : ℂ → ℂ := fun w => exp (I * (w ^ 3 + c * w))
  have hf : Differentiable ℂ f := by dsimp only [f]; fun_prop
  obtain ⟨G, hG₀⟩ := hf.isExactOn_univ
  have hG (z : ℂ) : HasDerivAt G (f z) z := hG₀ z (mem_univ z)
  let d := cuspoidContourDir 1
  let P := cuspoidContour 1
  have hV (R : ℝ) (hR : 0 < R) :
      (∫ r in -R..R, d r * f (P r)) = G (P R) - G (P (-R)) := by
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (a := -R) (b := 0)) (hc.intervalIntegrable (a := 0) (b := R))
    rw [← hSplit]
    have hL : (∫ r in -R..0, d r * f (P r)) = ∫ r in -R..0, d (-1) * f (r * d (-1)) := by
      rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hR.le), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (neg_nonpos.mpr hR.le), integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      simp only [P, d, cuspoidContour, cuspoidContourDir_of_neg hr.2]
    have hRt : (∫ r in 0..R, d r * f (P r)) = ∫ r in 0..R, d 1 * f (r * d 1) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      simp only [P, d, cuspoidContour, cuspoidContourDir_of_nonneg 1 hr.1,
        cuspoidContourDir_of_nonneg 1 zero_le_one]
    rw [hL, hRt, DLMF.Airy.IntegralRepresentation.integral_segment hG hf.continuous,
      DLMF.Airy.IntegralRepresentation.integral_segment hG hf.continuous]
    have hleft : P (-R) = ((-R : ℝ) : ℂ) * d (-1) := by
      simp only [P, d, cuspoidContour, cuspoidContourDir_of_neg (neg_neg_of_pos hR)]
    have hright : P R = (R : ℂ) * d 1 := by
      simp only [P, d, cuspoidContour, cuspoidContourDir_of_nonneg 1 hR.le,
        cuspoidContourDir_of_nonneg 1 zero_le_one]
    rw [hleft, hright, ofReal_zero, zero_mul, zero_mul]
    ring
  have hH (a b : ℝ) : (∫ r in a..b, f ((r : ℂ) + (δ : ℂ) * I)) =
      G ((b : ℂ) + (δ : ℂ) * I) - G ((a : ℂ) + (δ : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r _
      have hp : HasDerivAt (fun s : ℝ => (s : ℂ) + (δ : ℂ) * I) 1 r := by
        simpa only [id_eq] using ((hasDerivAt_id (r : ℂ)).comp_ofReal.add_const ((δ : ℂ) * I))
      simpa only [Function.comp_def, one_mul, mul_one] using (hG ((r : ℂ) + (δ : ℂ) * I)).comp r hp
    · exact (hf.continuous.comp (continuous_ofReal.add continuous_const)).intervalIntegrable a b
  have hLift (r b : ℝ) : (∫ t in δ..b, I * f ((r : ℂ) + (t : ℂ) * I)) =
      G ((r : ℂ) + (b : ℂ) * I) - G ((r : ℂ) + (δ : ℂ) * I) := by
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => G ((r : ℂ) + (s : ℂ) * I))
        (I * f ((r : ℂ) + (t : ℂ) * I)) t := by
      have hp : HasDerivAt (fun s : ℝ => (r : ℂ) + (s : ℂ) * I) I t := by
        simpa only [id_eq, one_mul] using
          (((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (r : ℂ))
      simpa only [Function.comp_def, mul_comm I] using (hG ((r : ℂ) + (t : ℂ) * I)).comp t hp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := δ) (b := b)
      (fun t _ => hd t)
      ((continuous_const.mul (hf.continuous.comp (by fun_prop))).intervalIntegrable _ _)
    exact h
  let s (R : ℝ) := Real.sqrt 3 / 2 * R
  have hsq (R : ℝ) : s R ^ 2 = 3 / 4 * R ^ 2 := by
    dsimp only [s]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [congrArg (· * R ^ 2) hs]
  have hSide (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      Tendsto (fun R : ℝ => ∫ θ in δ..R / 2, I * f (((ε * s R : ℝ) : ℂ) + (θ : ℂ) * I))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => R * Real.exp (-R)) ?_
      (by simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    filter_upwards [eventually_ge_atTop (2 * δ), eventually_ge_atTop ‖c‖] with R hR hRc
    have hR0 : 0 ≤ R := by linarith
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hb (θ : ℝ) (hθ : θ ∈ uIcc δ (R / 2)) :
        ‖I * f (((ε * s R : ℝ) : ℂ) + (θ : ℂ) * I)‖ ≤ Real.exp (-(R ^ 2)) := by
      rw [uIcc_of_le (by linarith)] at hθ
      let w := (((ε * s R : ℝ) : ℂ) + (θ : ℂ) * I)
      have hRe : w.re = ε * s R := by simp only [w, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
      have hIm : w.im = θ := by simp only [w, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      have hRe2 : w.re ^ 2 = 3 / 4 * R ^ 2 := by rw [hRe, mul_pow, hε2, one_mul, hsq]
      have hθ2 : θ ^ 2 ≤ (R / 2) ^ 2 :=
        (sq_le_sq₀ (by linarith [hθ.1]) (by positivity)).2 hθ.2
      have hn : ‖w‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR0).mp (by
        rw [← normSq_eq_norm_sq, normSq_apply, ← pow_two, ← pow_two, hRe2, hIm]
        linarith)
      have hcub : (w ^ 3).im = (3 * w.re ^ 2 - w.im ^ 2) * w.im := by
        simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]
        ring
      have hcub' : 2 * R ^ 2 ≤ (w ^ 3).im := by
        rw [hcub, hRe2, hIm]
        have hh : 2 * R ^ 2 ≤ 3 * (3 / 4 * R ^ 2) - θ ^ 2 := by linarith
        exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * R ^ 2) (hδ.trans hθ.1)).trans
          (mul_le_mul_of_nonneg_right hh (by linarith [hθ.1]))
      have hlin : - (‖c‖ * R) ≤ (c * w).im := by
        calc
          - (‖c‖ * R) ≤ -‖c * w‖ := by
            rw [norm_mul]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
          _ ≤ _ := (neg_le_neg (abs_im_le_norm _)).trans (neg_abs_le _)
      rw [norm_mul, norm_I, one_mul]
      dsimp only [f]
      rw [norm_exp, I_mul_re, add_im]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hRc hR0]
    have hl : ‖∫ θ in δ..R / 2, I * f (((ε * s R : ℝ) : ℂ) + (θ : ℂ) * I)‖ ≤
        Real.exp (-(R ^ 2)) * |R / 2 - δ| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hb t (uIoc_subset_uIcc ht))
    calc
      _ ≤ _ := hl
      _ ≤ R * Real.exp (-R) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ R / 2 - δ), mul_comm]
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hR0
  have hVt := intervalIntegral_tendsto_integral hc tendsto_neg_atTop_atBot tendsto_id
  have hspos : 0 < Real.sqrt 3 / 2 := by positivity
  have hSt : Tendsto s atTop atTop := tendsto_id.const_mul_atTop hspos
  have hHt := intervalIntegral_tendsto_integral
    (integrable_exp_cubic_add_mul_I c (zero_lt_one.trans_le hδ))
    (tendsto_neg_atTop_atBot.comp hSt) hSt
  have hT := hHt.add ((hSide 1 (Or.inl rfl)).sub (hSide (-1) (Or.inr rfl)))
  simp only [sub_zero, add_zero] at hT
  apply tendsto_nhds_unique hVt
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_def, id_eq, one_mul, neg_one_mul]
  have hV' := hV R hR
  dsimp only [d, f, P] at hV'
  rw [hV', hH, hLift, hLift, cuspoidContour_one_eq_right hR.le,
    cuspoidContour_one_eq_left hR]
  dsimp only [s]
  ring

/-- The cubic contour integral agrees with the integral on the line of height one. -/
private lemma integral_exp_cubicContour_eq_add_I (c : ℂ)
    (hc : Integrable (fun r : ℝ => cuspoidContourDir 1 r *
      exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r)))) :
    (∫ r : ℝ, cuspoidContourDir 1 r *
      exp (I * (cuspoidContour 1 r ^ 3 + c * cuspoidContour 1 r))) =
      ∫ s : ℝ, exp (I * (((s : ℂ) + I) ^ 3 + c * ((s : ℂ) + I))) := by
  simpa only [ofReal_one, one_mul] using integral_exp_cubicContour_eq_add_mul_I c le_rfl hc

/-- The fold integral with any complex linear coefficient on a horizontal line of height
at least one. -/
theorem integral_exp_cubic_add_mul_I_eq_airyAi (c : ℂ) {δ : ℝ} (hδ : 1 ≤ δ) :
    Integrable (fun s : ℝ => exp (I * (((s : ℂ) + δ * I) ^ 3 + c * ((s : ℂ) + δ * I)))) ∧
    (∫ s : ℝ, exp (I * (((s : ℂ) + δ * I) ^ 3 + c * ((s : ℂ) + δ * I)))) =
      2 * π / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        DLMF.Airy.airyAi (c / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) :=
  ⟨integrable_exp_cubic_add_mul_I c (zero_lt_one.trans_le hδ),
    (integral_exp_cubicContour_eq_add_mul_I c hδ (integrable_foldContourIntegrand c)).symm.trans
      (integral_foldContourIntegrand_eq_airyAi c)⟩

/-- One horizontal contour and one cubic V-contour give an absolutely integrable kernel. -/
private lemma integrable_hyperbolicUmbilic_mixed (x y z : ℝ) :
    Integrable (fun p : ℝ × ℝ => cuspoidContourDir 1 p.2 *
      exp (I * hyperbolicUmbilicPotential ((p.1 : ℂ) + I) (cuspoidContour 1 p.2) x y z)) := by
  let C := (|z| ^ 2 / 4 + 1) ^ 3 + (|y| + |z|) ^ 2 / 2 + 1 + |x|
  have hG : Integrable (fun p : ℝ × ℝ =>
      Real.exp C * (Real.exp (-2 * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2))) := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))).const_mul _
  have hm : Measurable (fun p : ℝ × ℝ => cuspoidContourDir 1 p.2 *
      exp (I * hyperbolicUmbilicPotential ((p.1 : ℂ) + I) (cuspoidContour 1 p.2) x y z)) := by
    have hcontour : Measurable (fun p : ℝ × ℝ => cuspoidContour 1 p.2) :=
      (measurable_cuspoidContour 1).comp measurable_snd
    have hdir : Measurable (fun p : ℝ × ℝ => cuspoidContourDir 1 p.2) :=
      (measurable_cuspoidContourDir 1).comp measurable_snd
    unfold hyperbolicUmbilicPotential
    fun_prop
  refine hG.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  let s := (p.1 : ℂ) + I
  let t := cuspoidContour 1 p.2
  have hs : s.im = 1 := by simp only [s, add_im, ofReal_im, I_im, zero_add]
  have hsC : (s ^ 3).im = 3 * p.1 ^ 2 - 1 := by
    simp only [s, pow_succ, pow_zero, one_mul, mul_im, mul_re, add_im, ofReal_im,
      I_im, zero_add, add_re, ofReal_re, I_re, add_zero, mul_one, one_mul]
    ring
  have ht : (t ^ 3).im = |p.2| ^ 3 := im_cuspoidContour_one_pow_three p.2
  have hY := neg_abs_mul_le_im_ofReal_mul_cuspoidContour_one y p.2
  have hsN : ‖s‖ ≤ |p.1| + 1 := by
    have hn := norm_add_le (p.1 : ℂ) I
    rw [norm_real, Real.norm_eq_abs, norm_I] at hn
    exact hn
  have hZo : -( |z| * (|p.1| + 1) * |p.2|) ≤ ((z : ℂ) * s * t).im := by
    have hZa := abs_im_le_norm ((z : ℂ) * s * t)
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_cuspoidContour] at hZa
    exact (neg_le_neg (hZa.trans (by gcongr))).trans (neg_abs_le _)
  have hq : |z| * |p.1| * |p.2| ≤ p.1 ^ 2 + (|z| ^ 2 / 4) * |p.2| ^ 2 := by
    nlinarith [sq_nonneg (|p.1| - |z| * |p.2| / 2), sq_abs p.1]
  have hc := mul_sq_add_mul_le_cube_bound (a := |p.2|) (B := |z| ^ 2 / 4)
    (A := |y| + |z|) (abs_nonneg _) (by positivity)
  rw [norm_mul, norm_cuspoidContourDir, one_mul, norm_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hIm : (I * hyperbolicUmbilicPotential s t x y z).re =
      -((s ^ 3).im + (t ^ 3).im + ((z : ℂ) * s * t).im + ((y : ℂ) * t).im + x) := by
    simp only [I_mul_re, hyperbolicUmbilicPotential, add_im, im_ofReal_mul, hs, mul_one]
  rw [hIm, hsC, ht]
  have hx := neg_abs_le x
  dsimp only [C]
  nlinarith only [hZo, hY, hq, hc, hx, sq_abs p.2]

/-- The product of two horizontal cubic contours has Gaussian decay in the real coordinates. -/
theorem integrable_hyperbolicUmbilic_horizontal (x y z : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      exp (I * hyperbolicUmbilicPotential ((p.1 : ℂ) + I) ((p.2 : ℂ) + I) x y z)) := by
  have hg : Integrable (fun t : ℝ => Real.exp (-3 * t ^ 2 - z * t)) := by
    have h := (integrable_cexp_quadratic' (b := (-3 : ℂ)) (by norm_num) (-(z : ℂ)) 0).norm
    refine h.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    have he : -3 * (t : ℂ) ^ 2 + -(z : ℂ) * t + 0 = ((-3 * t ^ 2 - z * t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, norm_exp, ofReal_re]
  rw [Measure.volume_eq_prod]
  refine ((hg.mul_prod hg).const_mul (Real.exp (2 - x - y))).mono' (by
    unfold hyperbolicUmbilicPotential
    fun_prop) (Eventually.of_forall fun p => ?_)
  have hIm (t : ℝ) : (((t : ℂ) + I) ^ 3).im = 3 * t ^ 2 - 1 := by
    simp only [pow_succ, pow_zero, one_mul, mul_im, mul_re, add_im, ofReal_im,
      I_im, zero_add, add_re, ofReal_re, I_re, add_zero, mul_one, one_mul]
    ring
  rw [norm_exp, I_mul_re, hyperbolicUmbilicPotential, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [add_im, hIm, ofReal_im, I_im, zero_add, mul_one, mul_im,
    add_re, ofReal_re, I_re, add_zero, mul_re, zero_mul, sub_zero]
  linarith

/-- A horizontal product contour represents the hyperbolic umbilic integral. -/
theorem hyperbolicUmbilicIntegral_eq_horizontal (x y z : ℝ) :
    hyperbolicUmbilicIntegral x y z = ∫ p : ℝ × ℝ,
      exp (I * hyperbolicUmbilicPotential ((p.1 : ℂ) + I) ((p.2 : ℂ) + I) x y z) := by
  let d := cuspoidContourDir 1
  let P := cuspoidContour 1
  let F : ℂ → ℂ → ℂ := fun s t => exp (I * hyperbolicUmbilicPotential s t x y z)
  let K (r : ℝ) : ℂ := (r : ℂ) + I
  let V (p : ℝ × ℝ) := d p.1 * d p.2 * F (P p.1) (P p.2)
  let M (p : ℝ × ℝ) := d p.2 * F (K p.1) (P p.2)
  let H (p : ℝ × ℝ) := F (K p.1) (K p.2)
  have hVV : Integrable V ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_hyperbolicUmbilicContourIntegrand x y z
  have hMix : Integrable M ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_hyperbolicUmbilic_mixed x y z
  have hHH : Integrable H ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_hyperbolicUmbilic_horizontal x y z
  have hFact (s t : ℂ) : F s t = exp (I * (t ^ 3 + (y : ℂ) * t)) *
      exp (I * (s ^ 3 + ((x : ℂ) + (z : ℂ) * t) * s)) := by
    dsimp only [F, hyperbolicUmbilicPotential]
    rw [← exp_add]
    congr 1
    ring
  have hFact' (s t : ℂ) : F s t = exp (I * (s ^ 3 + (x : ℂ) * s)) *
      exp (I * (t ^ 3 + ((y : ℂ) + (z : ℂ) * s) * t)) := by
    dsimp only [F, hyperbolicUmbilicPotential]
    rw [← exp_add]
    congr 1
    ring
  have hFirst (q : ℝ) : (∫ r, V (r, q)) = ∫ r, M (r, q) := by
    let c : ℂ := (x : ℂ) + (z : ℂ) * P q
    let B : ℂ := d q * exp (I * (P q ^ 3 + (y : ℂ) * P q))
    have h1 (r : ℝ) : V (r, q) = B * (d r * exp (I * (P r ^ 3 + c * P r))) := by
      dsimp only [V, B, c]
      rw [hFact]
      ring
    have h2 (r : ℝ) : M (r, q) = B * exp (I * (K r ^ 3 + c * K r)) := by
      dsimp only [M, B, c]
      rw [hFact, mul_assoc]
    simp_rw [h1, h2]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact integral_exp_cubicContour_eq_add_I c (integrable_foldContourIntegrand c)
  have hSecond (r : ℝ) : (∫ q, M (r, q)) = ∫ q, H (r, q) := by
    let c : ℂ := (y : ℂ) + (z : ℂ) * K r
    let B := exp (I * (K r ^ 3 + (x : ℂ) * K r))
    have h1 (q : ℝ) : M (r, q) = B * (d q * exp (I * (P q ^ 3 + c * P q))) := by
      dsimp only [M, B, c]
      rw [hFact']
      ring
    have h2 (q : ℝ) : H (r, q) = B * exp (I * (K q ^ 3 + c * K q)) := hFact' _ _
    simp_rw [h1, h2]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact integral_exp_cubicContour_eq_add_I c (integrable_foldContourIntegrand c)
  calc
    hyperbolicUmbilicIntegral x y z = ∫ p : ℝ × ℝ, V p := rfl
    _ = ∫ q : ℝ, ∫ r : ℝ, V (r, q) := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hVV]
    _ = ∫ q : ℝ, ∫ r : ℝ, M (r, q) := by simp only [hFirst]
    _ = ∫ r : ℝ, ∫ q : ℝ, M (r, q) := (integral_integral_swap hMix).symm
    _ = ∫ r : ℝ, ∫ q : ℝ, H (r, q) := by simp only [hSecond]
    _ = ∫ p : ℝ × ℝ, H p := by rw [Measure.volume_eq_prod, integral_prod _ hHH]

/-- Completing the linear change of variables from the two horizontal contours to
their mean and half-difference. -/
private lemma hyperbolicUmbilicPotential_diagonal (x y z : ℝ) (u v : ℂ) :
    hyperbolicUmbilicPotential (u + (z : ℂ) / 6 + v) (u + (z : ℂ) / 6 - v) x y z =
      2 * u ^ 3 + 2 * z * u ^ 2 + ((z : ℂ) ^ 2 / 2 + x + y) * u +
        ((z : ℂ) ^ 3 / 27 + z * (x + y) / 6) + 6 * u * v ^ 2 + (x - y : ℂ) * v := by
  unfold hyperbolicUmbilicPotential
  ring

/-- The diagonal change of horizontal coordinates has absolute determinant two. -/
private lemma hyperbolicUmbilicIntegral_eq_diagonal (x y z : ℝ) :
    let f : ℝ × ℝ → ℂ := fun p => exp (I * hyperbolicUmbilicPotential
      ((p.1 : ℂ) + I + (z : ℂ) / 6 + p.2) ((p.1 : ℂ) + I + (z : ℂ) / 6 - p.2) x y z)
    Integrable f ∧ hyperbolicUmbilicIntegral x y z = 2 * ∫ p : ℝ × ℝ, f p := by
  let d : ℝ := z / 6
  let μ : Measure ℝ := volume
  let κ : ENNReal := ENNReal.ofReal (1 / 2)
  let A : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.prodComm).trans
      ((MeasurableEquiv.shearAddRight ℝ).trans (MeasurableEquiv.prodComm))
  let B : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.mulLeft₀ (-2 : ℝ) (by norm_num))
  let C := MeasurableEquiv.shearAddRight ℝ
  let D := MeasurableEquiv.addRight (d, d)
  let E := A.trans (B.trans (C.trans D))
  have hA : MeasurePreserving A (μ.prod μ) (μ.prod μ) := by
    convert measurePreserving_add_prod μ μ using 1
    funext p
    exact Prod.ext (add_comm _ _) rfl
  have hB : MeasurePreserving B (μ.prod μ) (κ • μ.prod μ) := by
    rw [← Measure.prod_smul_right]
    have hm : Measure.map (fun t : ℝ => (-2 : ℝ) * t) μ = κ • μ := by
      rw [show (fun t : ℝ => (-2 : ℝ) * t) = ((-2 : ℝ) • ·) by rfl,
        Measure.map_addHaar_smul μ (by norm_num : (-2 : ℝ) ≠ 0)]
      norm_num [κ, Module.finrank_self, abs_of_neg (by norm_num : (-2 : ℝ)⁻¹ < 0)]
    exact (MeasurePreserving.id μ).skew_product (g := fun _ t => (-2 : ℝ) * t)
      (by fun_prop) (Eventually.of_forall fun _ => hm)
  have hC : MeasurePreserving C (μ.prod μ) (μ.prod μ) := measurePreserving_prod_add μ μ
  have hD : MeasurePreserving D (μ.prod μ) (μ.prod μ) := measurePreserving_add_right _ _
  have hCD := hD.comp hC
  have hCDκ : MeasurePreserving (D ∘ C) (κ • μ.prod μ) (κ • μ.prod μ) :=
    ⟨hCD.measurable, by rw [Measure.map_smul κ hCD.measurable.aemeasurable, hCD.map_eq]⟩
  have hE : MeasurePreserving E (μ.prod μ) (κ • μ.prod μ) :=
    hCDκ.comp (hB.comp hA)
  let F : ℝ × ℝ → ℂ := fun p =>
    exp (I * hyperbolicUmbilicPotential ((p.1 : ℂ) + I) ((p.2 : ℂ) + I) x y z)
  have hF : Integrable F (μ.prod μ) := by
    dsimp only [μ]
    rw [← Measure.volume_eq_prod]
    exact integrable_hyperbolicUmbilic_horizontal x y z
  have hT (p : ℝ × ℝ) : E p = (p.1 + d + p.2, p.1 + d - p.2) := by
    change ((p.2 + p.1) + d, (p.2 + p.1) + -2 * p.2 + d) = _
    exact Prod.ext (by ring) (by ring)
  let f : ℝ × ℝ → ℂ := fun p => exp (I * hyperbolicUmbilicPotential
    ((p.1 : ℂ) + I + (z : ℂ) / 6 + p.2) ((p.1 : ℂ) + I + (z : ℂ) / 6 - p.2) x y z)
  have hfe (p : ℝ × ℝ) : F (E p) = f p := by
    rw [hT]
    dsimp only [F, f, d, Prod.fst, Prod.snd]
    push_cast
    congr 3 <;> ring
  have h1 := hE.integrable_comp_of_integrable (hF.smul_measure ENNReal.ofReal_ne_top)
  have h2 := hE.integral_comp' F
  rw [show F ∘ E = f from funext hfe] at h1
  simp only [hfe, integral_smul_measure, κ,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 : ℝ) / 2), Complex.real_smul] at h2
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod]
    exact h1
  · rw [hyperbolicUmbilicIntegral_eq_horizontal x y z, Measure.volume_eq_prod]
    change (∫ p, F p ∂(μ.prod μ)) = 2 * ∫ p, f p ∂(μ.prod μ)
    rw [h2]
    push_cast
    ring

/-- The cubic kernel after transverse Gaussian integration. It uses the principal
half power of `π / (-(6 * I * u))` on the upper half-plane. -/
@[expose]
def hyperbolicGaussianIntegrand (x y z : ℝ) (u : ℂ) : ℂ :=
  ((π : ℂ) / (-(6 * I * u))) ^ (1 / 2 : ℂ) *
    exp (I * (2 * u ^ 3 + 2 * z * u ^ 2 + ((z : ℂ) ^ 2 / 2 + x + y) * u -
      ((y : ℂ) - x) ^ 2 / (24 * u)))

/-- Defining equation of `hyperbolicGaussianIntegrand`. -/
theorem hyperbolicGaussianIntegrand_def (x y z : ℝ) (u : ℂ) :
    hyperbolicGaussianIntegrand x y z u =
      ((π : ℂ) / (-(6 * I * u))) ^ (1 / 2 : ℂ) *
        exp (I * (2 * u ^ 3 + 2 * z * u ^ 2 + ((z : ℂ) ^ 2 / 2 + x + y) * u -
          ((y : ℂ) - x) ^ 2 / (24 * u))) :=
  rfl

/-- Integrating the transverse Gaussian gives a single integral on a horizontal line. -/
theorem hyperbolicUmbilicIntegral_eq_gaussianHorizontal (x y z : ℝ) :
    Integrable (fun r : ℝ => hyperbolicGaussianIntegrand x y z ((r : ℂ) + I)) ∧
    hyperbolicUmbilicIntegral x y z =
      2 * exp (I * ((z : ℂ) ^ 3 / 27 + z * (x + y) / 6)) *
        ∫ r : ℝ, hyperbolicGaussianIntegrand x y z ((r : ℂ) + I) := by
  obtain ⟨hI, hEq⟩ := hyperbolicUmbilicIntegral_eq_diagonal x y z
  let f : ℝ × ℝ → ℂ := fun p => exp (I * hyperbolicUmbilicPotential
    ((p.1 : ℂ) + I + (z : ℂ) / 6 + p.2) ((p.1 : ℂ) + I + (z : ℂ) / 6 - p.2) x y z)
  let b : ℂ := (z : ℂ) ^ 3 / 27 + z * (x + y) / 6
  have hG (r : ℝ) :
      (∫ t : ℝ, f (r, t)) = exp (I * b) * hyperbolicGaussianIntegrand x y z ((r : ℂ) + I) := by
    let u : ℂ := (r : ℂ) + I
    let p : ℂ := 2 * u ^ 3 + 2 * z * u ^ 2 + ((z : ℂ) ^ 2 / 2 + x + y) * u
    have hU : u.im = 1 := by simp only [u, add_im, ofReal_im, I_im, zero_add]
    have hU₀ : u ≠ 0 := by
      intro hu
      rw [hu, zero_im] at hU
      exact zero_ne_one hU
    have hB : (6 * I * u).re < 0 := by
      rw [mul_assoc, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, re_ofReal_mul, I_mul_re]
      simp only [hU]
      norm_num
    have he (t : ℝ) : f (r, t) = exp ((6 * I * u) * (t : ℂ) ^ 2 +
        (I * ((x : ℂ) - y)) * (t : ℂ) + I * (p + b)) := by
      dsimp only [f, p, u, b, Prod.fst, Prod.snd]
      rw [hyperbolicUmbilicPotential_diagonal]
      congr 1
      ring
    simp_rw [he]
    rw [integral_cexp_quadratic hB]
    have hR : I * (p + b) - (I * ((x : ℂ) - y)) ^ 2 / (4 * (6 * I * u)) =
        I * b + I * (p - ((y : ℂ) - x) ^ 2 / (24 * u)) := by
      field_simp [hU₀, I_ne_zero]
      ring
    rw [hR, exp_add]
    dsimp only [hyperbolicGaussianIntegrand, p, u]
    ring
  have hI' : Integrable f ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  have hF := hI'.integral_prod_left
  simp_rw [hG] at hF
  have hK := hF.const_mul (exp (I * b))⁻¹
  simp_rw [← mul_assoc, inv_mul_cancel₀ (exp_ne_zero _), one_mul] at hK
  refine ⟨hK, ?_⟩
  rw [hEq, Measure.volume_eq_prod, integral_prod _ hI']
  simp_rw [hG]
  rw [integral_const_mul, mul_assoc]

end DLMF.CoalescingSaddles.HyperbolicUmbilic
