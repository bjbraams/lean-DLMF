/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import DLMF.Airy.Basic.Definitions
import DLMF.Core.Basic
import DLMF.Bessel.Schlafli
import DLMF.Bessel.TransitionScaleKernel
import DLMF.Airy.IntegralRepresentations.Oscillatory
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Contour deformation at the Bessel transition

Schläfli's angular contour is deformed through the two cubic saddle rays.
Horizontal connectors at height `±π` and vertical connectors away from the
saddle contribute errors of order `m⁻³`, uniformly for bounded values of the
transition parameter. Here the Bessel order is `m³`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set DLMF.Core
open scoped Real Topology Interval

namespace DLMF.Bessel.TransitionScale

/-- Integral along a line segment in affine coordinates. -/
private theorem integral_affineLine {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (b u : ℂ) (l r : ℝ) :
    (∫ t in l..r, u * f (b + (t : ℂ) * u)) =
      primitive f (b + (r : ℂ) * u) - primitive f (b + (l : ℂ) * u) := by
  have hc : Continuous (fun t : ℝ => b + (t : ℂ) * u) := by fun_prop
  have hi : Continuous (fun t : ℝ => u * f (b + (t : ℂ) * u)) :=
    continuous_const.mul (hf.continuous.comp hc)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => primitive f (b + (t : ℂ) * u)) ?_ (hi.intervalIntegrable l r)
  intro t _
  have hl := (((hasDerivAt_id (t : ℂ)).mul_const u).const_add b)
  have hd := (hasDerivAt_primitive hf (b + (t : ℂ) * u)).comp (t : ℂ) hl
  have hh := hd.comp_ofReal
  have hd' : HasDerivAt (fun t : ℝ => primitive f (b + (t : ℂ) * u))
      (f (b + (t : ℂ) * u) * u) t := by
    simpa only [Function.comp_def, id_eq, one_mul, mul_one] using hh
  exact hd'.congr_deriv (mul_comm _ _)

/-- Identify the Schläfli exponent at the transition argument. -/
private theorem exponent_eq_at_argument (m : ℝ) (a u : ℂ) :
    exponent m a u = ((m : ℂ) ^ 3 + a * m) * sinh u - (m : ℂ) ^ 3 * u := by
  unfold exponent
  ring

/-- Real part of sinh on a vertical line. -/
private theorem re_sinh_ofReal_add_mul_I (x y : ℝ) :
    (sinh ((x : ℂ) + y * I)).re = Real.sinh x * Real.cos y := by
  rw [sinh_add, sinh_mul_I, cosh_mul_I]
  simp only [← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_mul, sub_self, add_zero]

/-- Hyperbolic sine on the imaginary axis. -/
private theorem sinh_ofReal_mul_I (t : ℝ) :
    sinh ((t : ℂ) * I) = I * (Real.sin t : ℂ) := by
  rw [sinh_mul_I, ofReal_sin]
  ring

/-- The lower saddle direction cubes to minus one. -/
private theorem saddleRayAngle_neg :
    exp (3 * ((↑(-π / 3 : ℝ) : ℂ) * I)) = -1 := by
  rw [show (3 : ℂ) * (↑(-π / 3 : ℝ) * I) = -(π * I) by push_cast; ring,
    exp_neg_pi_mul_I]

/-- The upper saddle direction cubes to minus one. -/
private theorem saddleRayAngle_pos :
    exp (3 * ((↑(π / 3 : ℝ) : ℂ) * I)) = -1 := by
  rw [show (3 : ℂ) * (↑(π / 3 : ℝ) * I) = π * I by push_cast; ring, exp_pi_mul_I]

/-- Choice of the upper or lower cubic descent angle. -/
private def saddleAngle (s : Bool) : ℝ := if s then π / 3 else -π / 3

/-- Radius where the saddle ray meets the vertical contour. -/
private def saddleRadius : ℝ := 1 / 4

/-- Real coordinate of the end of either saddle ray. -/
private def saddleAbscissa : ℝ := saddleRadius / 2

/-- Height of the endpoint of the upper saddle ray. -/
private def saddleOrdinate : ℝ := saddleRadius * Real.sin (π / 3)

/-- Assign the upper or lower sign to a height. -/
private def signedOrdinate (s : Bool) (x : ℝ) : ℝ := if s then x else -x

/-- The upper saddle endpoint lies above the real axis. -/
private theorem saddleOrdinate_pos : 0 < saddleOrdinate := by
  unfold saddleOrdinate saddleRadius
  exact mul_pos (by norm_num)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

/-- The upper saddle endpoint has height at most π. -/
private theorem saddleOrdinate_le_pi : saddleOrdinate ≤ π := by
  have h := Real.sin_le_one (π / 3)
  unfold saddleOrdinate saddleRadius
  linarith [Real.pi_gt_three]

/-- Cartesian coordinates of a saddle ray endpoint. -/
private theorem saddleRay_endpoint (s : Bool) :
    (saddleRadius : ℂ) * exp (saddleAngle s * I) =
      (saddleAbscissa : ℂ) + signedOrdinate s saddleOrdinate * I := by
  have hc : Real.cos (saddleAngle s) = 1 / 2 := by
    cases s <;> simp [saddleAngle, show -π / 3 = -(π / 3) by ring, Real.cos_pi_div_three]
  apply Complex.ext
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re, hc]
    simp [mul_re, saddleAbscissa, div_eq_mul_inv]
  · rw [im_ofReal_mul, exp_ofReal_mul_I_im]
    cases s <;> simp [saddleAngle, signedOrdinate, mul_im, saddleOrdinate,
      show -π / 3 = -(π / 3) by ring]

/-- Both saddle directions cube to minus one. -/
private theorem saddleRayAngle_spec (s : Bool) :
    exp (3 * ((saddleAngle s : ℂ) * I)) = -1 := by
  cases s
  · exact saddleRayAngle_neg
  · exact saddleRayAngle_pos

/-- Upper bound for the real part of sinh minus the argument on the vertical segment. -/
private theorem re_sinh_sub_self_vertical_le {y : ℝ}
    (hy : saddleOrdinate ≤ |y|) (hy' : |y| ≤ π) :
    (sinh ((saddleAbscissa : ℂ) + y * I) - ((saddleAbscissa : ℂ) + y * I)).re ≤
      -saddleRadius ^ 3 / 12 := by
  have h := re_sinh_sub_self_ray_le (saddleRayAngle_spec true)
    (show 0 ≤ saddleRadius by norm_num [saddleRadius]) (show saddleRadius ≤ 1 / 4 by rfl)
  rw [saddleRay_endpoint true] at h
  simp only [signedOrdinate, ↓reduceIte] at h
  have hr (v : ℝ) :
      (sinh ((saddleAbscissa : ℂ) + v * I) - ((saddleAbscissa : ℂ) + v * I)).re =
        Real.sinh saddleAbscissa * Real.cos v - saddleAbscissa := by
    rw [sub_re, re_sinh_ofReal_add_mul_I]
    simp [mul_re]
  rw [hr] at h ⊢
  have hc : Real.cos y ≤ Real.cos saddleOrdinate := by
    rw [← Real.cos_abs y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi saddleOrdinate_pos.le hy' hy
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hc
    ((Real.sinh_nonneg_iff).mpr (by norm_num [saddleAbscissa, saddleRadius]))) _).trans h

/-- Points on either vertical segment lie beyond the saddle height. -/
private theorem saddleOrdinate_le_abs_of_mem {y : ℝ} (s : Bool)
    (hy : y ∈ uIoc (signedOrdinate s saddleOrdinate) (signedOrdinate s π)) :
    saddleOrdinate ≤ |y| ∧ |y| ≤ π := by
  cases s
  · rw [show signedOrdinate false saddleOrdinate = -saddleOrdinate from rfl,
      show signedOrdinate false π = -π from rfl,
      uIoc_of_ge (neg_le_neg saddleOrdinate_le_pi)] at hy
    rw [abs_of_nonpos (hy.2.trans (neg_nonpos.mpr saddleOrdinate_pos.le))]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · rw [show signedOrdinate true saddleOrdinate = saddleOrdinate from rfl,
      show signedOrdinate true π = π from rfl, uIoc_of_le saddleOrdinate_le_pi] at hy
    rw [abs_of_nonneg (saddleOrdinate_pos.le.trans hy.1.le)]
    exact ⟨hy.1.le, hy.2⟩

/-- Pointwise majorant for the radial Schläfli integrand. -/
private theorem norm_schlafli_radial_integrand_le {ν t : ℝ} {z : ℂ}
    (hz : 0 ≤ z.re) (ht : 0 ≤ t) :
    ‖exp (-(z * Real.sinh t) - (ν : ℂ) * t)‖ ≤ Real.exp (-ν * t) := by
  rw [norm_exp, sub_re, neg_re, re_mul_ofReal, re_ofReal_mul, ofReal_re]
  apply Real.exp_le_exp.mpr
  have hh := (Real.sinh_nonneg_iff).mpr ht
  linarith [mul_nonneg hz hh]

/-- Absolute convergence of the radial Schläfli integral. -/
private theorem integrableOn_schlafli_radial {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ => exp (-(z * Real.sinh t) - (ν : ℂ) * t)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hν).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_schlafli_radial_integrand_le hz ht.le

/-- Tail bound for the radial Schläfli integral. -/
private theorem norm_schlafli_radial_tail_le {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 ≤ z.re)
    {b : ℝ} (hb : 0 ≤ b) :
    ‖∫ t in Ioi b, exp (-(z * Real.sinh t) - (ν : ℂ) * t)‖ ≤ Real.exp (-ν * b) / ν := by
  calc
    _ ≤ ∫ t in Ioi b, Real.exp (-ν * t) := by
      apply norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi b hν)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_schlafli_radial_integrand_le hz (hb.trans ht.le)
    _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hν), div_neg]; ring

/-- Bound for the full radial Schläfli integral. -/
private theorem norm_schlafli_radial_le {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    ‖∫ t in Ioi (0 : ℝ), exp (-(z * Real.sinh t) - (ν : ℂ) * t)‖ ≤ 1 / ν := by
  simpa only [mul_zero, Real.exp_zero] using norm_schlafli_radial_tail_le hν hz.le le_rfl

/-- Unit bound for the sine of a real multiple of π. -/
private theorem norm_sin_ofReal_mul_pi_le (ν : ℝ) : ‖sin ((ν : ℂ) * π)‖ ≤ 1 := by
  rw [← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- Hyperbolic sine on the horizontal Schläfli segments. -/
private theorem sinh_schlafli_horizontal (s : Bool) (t : ℝ) :
    sinh ((↑(signedOrdinate s π) : ℂ) * I + (t : ℂ)) = -sinh t := by
  cases s
  · rw [show signedOrdinate false π = -π from rfl, ofReal_neg, neg_mul, add_comm,
      ← sub_eq_add_neg, sinh_sub_pi_mul_I]
  · rw [show signedOrdinate true π = π from rfl, add_comm, sinh_add_pi_mul_I]

/-- Norm estimate along the horizontal contour. -/
private theorem norm_horizontal_le {m : ℝ} {a : ℂ} (hm : 0 < m)
    (hz : 0 < (((m : ℂ) ^ 3) + a * m).re) (s : Bool) :
    ‖∫ t in (0 : ℝ)..saddleAbscissa,
      exp (exponent m a ((↑(signedOrdinate s π) : ℂ) * I + t))‖ ≤ 1 / m ^ 3 := by
  let z : ℂ := (m : ℂ) ^ 3 + a * m
  have h0 : 0 ≤ saddleAbscissa := by norm_num [saddleAbscissa, saddleRadius]
  have hc : Continuous (fun t : ℝ => Real.exp (-(m ^ 3) * t)) := by fun_prop
  have hb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) saddleAbscissa) :
      ‖exp (exponent m a ((↑(signedOrdinate s π) : ℂ) * I + t))‖ ≤
        Real.exp (-(m ^ 3) * t) := by
    rw [norm_exp, exponent_eq_at_argument, sinh_schlafli_horizontal, ← ofReal_sinh]
    apply Real.exp_le_exp.mpr
    change (z * -(Real.sinh t : ℂ) - (m : ℂ) ^ 3 *
      ((↑(signedOrdinate s π) : ℂ) * I + t)).re ≤ _
    rw [sub_re, mul_neg, neg_re, re_mul_ofReal, ← ofReal_pow, re_ofReal_mul]
    simp only [add_re, mul_re, I_re, I_im, mul_zero, ofReal_im, zero_mul,
      sub_zero, zero_add, ofReal_re]
    have hn := mul_nonneg hz.le ((Real.sinh_nonneg_iff).mpr ht.1.le)
    linarith
  calc
    _ ≤ ∫ t in (0 : ℝ)..saddleAbscissa, Real.exp (-(m ^ 3) * t) :=
      intervalIntegral.norm_integral_le_of_norm_le h0 (ae_of_all _ hb)
        (hc.intervalIntegrable _ _)
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(m ^ 3) * t) := by
      rw [intervalIntegral.integral_of_le h0]
      exact setIntegral_mono_set (exp_neg_integrableOn_Ioi 0 (pow_pos hm 3))
        (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ Ioc_subset_Ioi_self)
    _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (pow_pos hm 3))]; simp

/-- Express the angular integral as a difference of primitive values. -/
private theorem angular_eq_primitive_difference {m : ℝ} {a : ℂ} :
    let z := (m : ℂ) ^ 3 + a * m
    let P := primitive (fun u => exp (exponent m a u))
    (1 / (2 * π) * ∫ t in (-π)..π,
      exp (I * (z * Real.sin t - (m : ℂ) ^ 3 * t))) =
        (P (π * I) - P (-(π * I))) / (2 * π * I) := by
  intro z P
  have hE : Differentiable ℂ (fun u => exp (exponent m a u)) := by
    unfold exponent Complex.sinh
    fun_prop
  have h := integral_affineLine hE 0 I (-π) π
  have he (t : ℝ) :
      exp (exponent m a ((t : ℂ) * I)) =
        exp (I * (z * Real.sin t - (m : ℂ) ^ 3 * t)) := by
    rw [exponent_eq_at_argument, sinh_ofReal_mul_I]
    congr 1
    dsimp only [z]
    ring
  simp only [zero_add, he, intervalIntegral.integral_const_mul, ofReal_neg, neg_mul] at h
  dsimp only [P]
  rw [← h]
  field_simp [I_ne_zero]

/-- Uniform bound for sinh on the vertical contour. -/
private theorem norm_sinh_abscissa_exists_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, |y| ≤ π →
      ‖sinh ((saddleAbscissa : ℂ) + y * I)‖ ≤ B := by
  obtain ⟨B, hB⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn (fun y : ℝ => sinh ((saddleAbscissa : ℂ) + y * I)) (Icc (-π) π) from
        (by fun_prop : Continuous (fun y : ℝ => sinh ((saddleAbscissa : ℂ) + y * I))).continuousOn)
  exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y (abs_le.mp hy)).trans (le_max_left _ _)⟩

/-- Distance between two heights with the same choice of sign. -/
private theorem abs_signedOrdinate_sub (s : Bool) :
    |signedOrdinate s π - signedOrdinate s saddleOrdinate| ≤ π := by
  have hp := sub_nonneg.mpr saddleOrdinate_le_pi
  cases s
  · change |-π - -saddleOrdinate| ≤ π
    rw [show -π - -saddleOrdinate = -(π - saddleOrdinate) by ring, abs_neg, abs_of_nonneg hp]
    exact sub_le_self _ saddleOrdinate_pos.le
  · change |π - saddleOrdinate| ≤ π
    rw [abs_of_nonneg hp]
    exact sub_le_self _ saddleOrdinate_pos.le

/-- Exponential estimate for the vertical contour contribution. -/
private theorem norm_vertical_le_exp {A m B : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    (hbound : ∀ y : ℝ, |y| ≤ π → ‖sinh ((saddleAbscissa : ℂ) + y * I)‖ ≤ B)
    (hmAB : 2 * A * B / (saddleRadius ^ 3 / 12) ≤ m ^ 2)
    {a : ℂ} (ha : ‖a‖ ≤ A) (s : Bool) :
    ‖∫ y in signedOrdinate s saddleOrdinate..signedOrdinate s π,
      I * exp (exponent m a ((saddleAbscissa : ℂ) + y * I))‖ ≤
        π * Real.exp (-(m ^ 3 * (saddleRadius ^ 3 / 12) / 2)) := by
  let d : ℝ := saddleRadius ^ 3 / 12
  have hd : 0 < d := by norm_num [d, saddleRadius]
  have hscale : 2 * A * B * m ≤ m ^ 3 * d := by
    have hh := (div_le_iff₀ hd).mp hmAB
    have hp := mul_le_mul_of_nonneg_right hh hm.le
    linarith only [hp]
  have hpoint (y : ℝ) (hy : y ∈ uIoc (signedOrdinate s saddleOrdinate) (signedOrdinate s π)) :
      ‖I * exp (exponent m a ((saddleAbscissa : ℂ) + y * I))‖ ≤
        Real.exp (-(m ^ 3 * d / 2)) := by
    obtain ⟨hyl, hyu⟩ := saddleOrdinate_le_abs_of_mem s hy
    let u := (saddleAbscissa : ℂ) + y * I
    have hu : (sinh u - u).re ≤ -d := by
      simpa only [d, neg_div] using re_sinh_sub_self_vertical_le hyl hyu
    have hP : (a * m * sinh u).re ≤ A * m * B := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hm.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_right ha hm.le) (hbound y hyu) (norm_nonneg _)
        (mul_nonneg hA hm.le)
    rw [norm_mul, norm_I, one_mul, norm_exp, exponent, add_re, ← ofReal_pow, re_ofReal_mul]
    apply Real.exp_le_exp.mpr
    change m ^ 3 * (sinh u - u).re + (a * m * sinh u).re ≤ _
    have hh := mul_le_mul_of_nonneg_left hu (pow_nonneg hm.le 3)
    linarith only [hh, hP, hscale]
  calc
    _ ≤ Real.exp (-(m ^ 3 * d / 2)) *
        |signedOrdinate s π - signedOrdinate s saddleOrdinate| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    _ ≤ _ := by
      rw [mul_comm π]
      exact mul_le_mul_of_nonneg_left (abs_signedOrdinate_sub s) (Real.exp_pos _).le

/-- Bound for the vertical contour contribution. -/
private theorem norm_vertical_le {A m B : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    (hbound : ∀ y : ℝ, |y| ≤ π → ‖sinh ((saddleAbscissa : ℂ) + y * I)‖ ≤ B)
    (hmAB : 2 * A * B / (saddleRadius ^ 3 / 12) ≤ m ^ 2)
    {a : ℂ} (ha : ‖a‖ ≤ A) (s : Bool) :
    ‖∫ y in signedOrdinate s saddleOrdinate..signedOrdinate s π,
      I * exp (exponent m a ((saddleAbscissa : ℂ) + y * I))‖ ≤
        (2 * π / (saddleRadius ^ 3 / 12)) / m ^ 3 := by
  let d : ℝ := saddleRadius ^ 3 / 12
  have hd : 0 < d := by norm_num [d, saddleRadius]
  have hsmall : Real.exp (-(m ^ 3 * d / 2)) ≤ 2 / (m ^ 3 * d) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have hh : m ^ 3 * d ≤ 2 * Real.exp (m ^ 3 * d / 2) := by
      linarith [Real.add_one_le_exp (m ^ 3 * d / 2)]
    calc
      _ ≤ (Real.exp (m ^ 3 * d / 2))⁻¹ * (2 * Real.exp (m ^ 3 * d / 2)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [Real.exp_ne_zero]
  calc
    _ ≤ π * Real.exp (-(m ^ 3 * d / 2)) := norm_vertical_le_exp hA hm hbound hmAB ha s
    _ ≤ π * (2 / (m ^ 3 * d)) := mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le
    _ = _ := by ring

/-- Express the primitive error after truncating at the saddle endpoint. -/
private theorem primitive_sub_saddleRay_eq {m : ℝ} {a : ℂ} (s : Bool) :
    let E := fun u => exp (exponent m a u)
    let w := (↑(signedOrdinate s π) : ℂ) * I
    primitive E w -
      (∫ t in (0 : ℝ)..saddleRadius, exp (saddleAngle s * I) * E (t * exp (saddleAngle s * I))) =
      (∫ y in signedOrdinate s saddleOrdinate..signedOrdinate s π,
        I * E ((saddleAbscissa : ℂ) + y * I)) -
        ∫ t in (0 : ℝ)..saddleAbscissa, E (w + t) := by
  intro E w
  have he : Differentiable ℂ E := by unfold E exponent Complex.sinh; fun_prop
  let P := primitive E
  let zg : ℂ := (saddleAbscissa : ℂ) + ↑(signedOrdinate s saddleOrdinate) * I
  let zv : ℂ := (saddleAbscissa : ℂ) + w
  have hg : (∫ t in (0 : ℝ)..saddleRadius,
      exp (saddleAngle s * I) * E (t * exp (saddleAngle s * I))) = P zg := by
    simpa only [zero_add, ofReal_zero, zero_mul, saddleRay_endpoint,
      primitive_zero, sub_zero, P, zg]
      using integral_affineLine he 0 (exp (saddleAngle s * I)) 0 saddleRadius
  have hv : (∫ y in signedOrdinate s saddleOrdinate..signedOrdinate s π,
      I * E ((saddleAbscissa : ℂ) + y * I)) = P zv - P zg := by
    exact integral_affineLine he saddleAbscissa I (signedOrdinate s saddleOrdinate)
      (signedOrdinate s π)
  have hh : (∫ t in (0 : ℝ)..saddleAbscissa, E (w + t)) = P zv - P w := by
    simpa only [mul_one, one_mul, ofReal_zero, add_zero, zero_add, add_comm w, P, zv]
      using integral_affineLine he w 1 0 saddleAbscissa
  rw [hg, hv, hh]
  change P w - P zg = _
  ring

/-- Simultaneous error bounds for the two saddle contours. -/
private theorem exists_saddleContour_bounds (A : ℝ) :
    ∃ B M : ℝ, 0 < M ∧ (∀ y : ℝ, |y| ≤ π → ‖sinh ((saddleAbscissa : ℂ) + y * I)‖ ≤ B) ∧
      ∀ m : ℝ, M ≤ m → 1 ≤ m ∧ 2 * A * B / (saddleRadius ^ 3 / 12) ≤ m ^ 2 ∧
        ∀ a : ℂ, ‖a‖ ≤ A → 0 < (((m : ℂ) ^ 3) + a * m).re := by
  obtain ⟨B, -, hbound⟩ := norm_sinh_abscissa_exists_bound
  let d : ℝ := saddleRadius ^ 3 / 12
  let M := max 1 (max (A + 1) (2 * A * B / d))
  refine ⟨B, M, zero_lt_one.trans_le (le_max_left _ _), hbound, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have hmA : A + 1 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hmm : m ≤ m ^ 2 := by nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr hm1)]
  have hmAB : 2 * A * B / d ≤ m ^ 2 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hm).trans hmm
  refine ⟨hm1, hmAB, fun a ha => ?_⟩
  rw [add_re, ← ofReal_pow, ofReal_re, re_mul_ofReal]
  have haR : -A ≤ a.re := by linarith [abs_re_le_norm a, neg_abs_le a.re]
  have hp : 0 < m ^ 2 - A := by linarith
  have hprod := mul_pos hm0 hp
  nlinarith [mul_le_mul_of_nonneg_right haR hm0.le]

/-- Uniform contour error after replacing the angular endpoints by the saddle rays. -/
private theorem exists_norm_primitive_sub_saddleRay_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ m : ℝ, M ≤ m → ∀ a : ℂ, ‖a‖ ≤ A →
      0 < (((m : ℂ) ^ 3) + a * m).re ∧
        ∀ s : Bool,
          ‖primitive (fun u => exp (exponent m a u)) (↑(signedOrdinate s π) * I) -
            ∫ t in (0 : ℝ)..saddleRadius,
              exp (saddleAngle s * I) * exp (exponent m a (t * exp (saddleAngle s * I)))‖ ≤
                C / m ^ 3 := by
  obtain ⟨B, M, hM, hbound, hB⟩ := exists_saddleContour_bounds A
  let d : ℝ := saddleRadius ^ 3 / 12
  have hd : 0 < d := by norm_num [d, saddleRadius]
  refine ⟨2 * π / d + 1, M, by positivity, hM, ?_⟩
  intro m hm a ha
  obtain ⟨hm1, hmAB, hz⟩ := hB m hm
  have hm0 := zero_lt_one.trans_le hm1
  refine ⟨hz a ha, fun s => ?_⟩
  have he := primitive_sub_saddleRay_eq (m := m) (a := a) s
  dsimp only at he
  rw [he]
  have hv := norm_vertical_le hA hm0 hbound hmAB ha s
  have hh := norm_horizontal_le hm0 (hz a ha) s
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (2 * π / d) / m ^ 3 + 1 / m ^ 3 := add_le_add hv hh
    _ = _ := by ring

/-- The positive cube root of two cubes to two. -/
private theorem two_rpow_one_third_cubed : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Rescale the cubic exponential integral to an Airy ray integral. -/
private theorem integral_cubicExponent_eq_airy_ray {m : ℝ} (hm : 0 < m) (a : ℂ) (θ : ℝ) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    (∫ r in Ioi (0 : ℝ), exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I)))) =
      (c / m : ℝ) * DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 + c * a * t)) θ 0 := by
  intro c
  have hc : 0 < c := by positivity
  have hc3 : c ^ 3 = 2 := two_rpow_one_third_cubed
  have hc3' : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc3
  let G (r : ℝ) : ℂ :=
    exp (θ * I) * exp (((r : ℂ) * exp (θ * I)) ^ 3 / 3 + c * a * ((r : ℂ) * exp (θ * I)))
  have he (r : ℝ) :
      exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I))) = G ((m / c) * r) := by
    dsimp only [G, cubicExponent]
    congr 2
    push_cast
    have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    field_simp [hc']
    rw [hc3']
    ring
  simp_rw [he]
  rw [integral_comp_mul_left_Ioi G 0 (div_pos hm hc), mul_zero, inv_div,
    Complex.real_smul, DLMF.Airy.rayIntegral]

/-- Express the cubic model integral in terms of Ai. -/
private theorem modelCubicIntegral_eq_airy {m : ℝ} (hm : 0 < m) (a : ℂ) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    let G (θ : ℝ) := ∫ r in Ioi (0 : ℝ),
      exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I)))
    (G (saddleAngle true) - G (saddleAngle false)) / (2 * π * I) =
      (c / m : ℝ) * DLMF.Airy.airyAi (-c * a) := by
  intro c G
  let f (z : ℂ) := exp (z ^ 3 / 3 - (-c * a) * z)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hi {θ : ℝ} (hθ : exp (3 * ((θ : ℂ) * I)) = -1) :
      IntegrableOn (fun t : ℝ => exp (θ * I) * f (t * exp (θ * I))) (Ioi 0) :=
    DLMF.Airy.IntegralRepresentation.integrableOn_ray (-c * a) hθ
  have hC := DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays
    (hasDerivAt_primitive hf) hf.continuous (saddleAngle false) (saddleAngle true)
    (hi (saddleRayAngle_spec false)) (hi (saddleRayAngle_spec true))
  have hg (θ : ℝ) : G θ = (c / m : ℝ) * DLMF.Airy.rayIntegral f θ 0 := by
    have he : (fun t : ℂ => exp (t ^ 3 / 3 + c * a * t)) = f := by
      funext t
      dsimp only [f]
      congr 1
      ring
    exact he ▸ integral_cubicExponent_eq_airy_ray hm a θ
  rw [DLMF.Airy.airyAi_contour_integral, hg, hg]
  change _ = (c / m : ℝ) * (DLMF.Airy.contourIntegral f (saddleAngle false) (saddleAngle true) /
    (2 * π * I))
  rw [hC]
  ring

/-- Uniform cubic-order error for the Airy approximation at order `m³`. -/
theorem exists_norm_besselJ_cubicOrder_sub_airy_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ m : ℝ, M ≤ m → ∀ a : ℂ, ‖a‖ ≤ A →
      ‖besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + a * m) -
        ((2 : ℝ) ^ (1 / 3 : ℝ) / m : ℝ) *
          DLMF.Airy.airyAi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * a)‖ ≤ C / m ^ 3 := by
  obtain ⟨C, M, hC, hM, hP⟩ := exists_norm_primitive_sub_saddleRay_le hA
  obtain ⟨L, hL, hQ⟩ :=
    exists_norm_integral_exponent_ray_sub_cubic_le hA (by norm_num [saddleRadius])
      (show saddleRadius ≤ 1 / 4 by rfl)
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  refine ⟨(C + L + 1) / π, M, by positivity, hM, ?_⟩
  intro m hm a ha
  have hm0 : 0 < m := hM.trans_le hm
  obtain ⟨hz, hP'⟩ := hP m hm a ha
  let z : ℂ := (m : ℂ) ^ 3 + a * m
  let P := primitive (fun u => exp (exponent m a u))
  let G (s : Bool) : ℂ := ∫ r in Ioi (0 : ℝ),
    exp (saddleAngle s * I) * exp (cubicExponent m a (r * exp (saddleAngle s * I)))
  let R : ℂ := ∫ t in Ioi (0 : ℝ), exp (-(z * Real.sinh t) - (m : ℂ) ^ 3 * t)
  have hPG (s : Bool) : ‖P (↑(signedOrdinate s π) * I) - G s‖ ≤ (C + L) / m ^ 3 := by
    let V : ℂ := ∫ t in (0 : ℝ)..saddleRadius,
      exp (saddleAngle s * I) * exp (exponent m a (t * exp (saddleAngle s * I)))
    have hsplit : P (↑(signedOrdinate s π) * I) - G s =
        P (↑(signedOrdinate s π) * I) - V + (V - G s) := by ring
    rw [hsplit]
    calc
      _ ≤ ‖P (↑(signedOrdinate s π) * I) - V‖ + ‖V - G s‖ := norm_add_le _ _
      _ ≤ C / m ^ 3 + L / m ^ 3 := add_le_add (hP' s)
        (hQ m hm0 a ha (saddleAngle s) (saddleRayAngle_spec s))
      _ = _ := by ring
  have hR : ‖R‖ ≤ 1 / m ^ 3 := by
    simpa only [R, ofReal_pow] using norm_schlafli_radial_le (pow_pos hm0 3) hz
  have hform : besselJ ((m : ℂ) ^ 3) z =
      (P (π * I) - P (-(π * I))) / (2 * π * I) - sin ((m : ℂ) ^ 3 * π) / π * R := by
    rw [besselJ_eq_schlafli _ hz, integral_cos_eq_symm_exp]
    exact congrArg (fun t : ℂ => t - sin ((m : ℂ) ^ 3 * π) / π * R)
      (angular_eq_primitive_difference (m := m) (a := a))
  have hG : (G true - G false) / (2 * π * I) = (c / m : ℝ) * DLMF.Airy.airyAi (-c * a) :=
    modelCubicIntegral_eq_airy hm0 a
  have hD : ‖(P (π * I) - G true) - (P (-(π * I)) - G false)‖ ≤ 2 * (C + L) / m ^ 3 := by
    calc
      _ ≤ ‖P (π * I) - G true‖ + ‖P (-(π * I)) - G false‖ := norm_sub_le _ _
      _ ≤ (C + L) / m ^ 3 + (C + L) / m ^ 3 := add_le_add (hPG true)
        (by simpa only [signedOrdinate, Bool.false_eq_true, ↓reduceIte, ofReal_neg, neg_mul]
          using hPG false)
      _ = _ := by ring
  have hRad : ‖sin ((m : ℂ) ^ 3 * π) / π * R‖ ≤ 1 / (π * m ^ 3) := by
    have hsin := norm_sin_ofReal_mul_pi_le (m ^ 3)
    rw [ofReal_pow] at hsin
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc
      _ ≤ (1 / π) * (1 / m ^ 3) :=
        mul_le_mul (div_le_div_of_nonneg_right hsin Real.pi_pos.le) hR (norm_nonneg _)
          (by positivity)
      _ = _ := by ring
  change ‖besselJ ((m : ℂ) ^ 3) z - (c / m : ℝ) * DLMF.Airy.airyAi (-c * a)‖ ≤ _
  rw [hform, ← hG]
  have he : (P (π * I) - P (-(π * I))) / (2 * π * I) -
      sin ((m : ℂ) ^ 3 * π) / π * R - (G true - G false) / (2 * π * I) =
        ((P (π * I) - G true) - (P (-(π * I)) - G false)) / (2 * π * I) -
          sin ((m : ℂ) ^ 3 * π) / π * R := by ring
  rw [he]
  calc
    _ ≤ ‖((P (π * I) - G true) - (P (-(π * I)) - G false)) / (2 * π * I)‖ +
      ‖sin ((m : ℂ) ^ 3 * π) / π * R‖ := norm_sub_le _ _
    _ ≤ (2 * (C + L) / m ^ 3) / (2 * π) + 1 / (π * m ^ 3) := by
      rw [norm_div, norm_mul, norm_mul, norm_I, mul_one, norm_ofNat, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact add_le_add (div_le_div_of_nonneg_right hD (by positivity)) hRad
    _ = _ := by ring

/-- Angular Schläfli primitive corrected by the radial integral. -/
private def schlafliCompensatedPrimitive (m : ℝ) (a : ℂ) (s : Bool) : ℂ :=
  let z := (m : ℂ) ^ 3 + a * m
  let w := (↑(signedOrdinate s π) : ℂ) * I
  primitive (fun u => exp (exponent m a u)) w +
    exp (-(m : ℂ) ^ 3 * w) * ∫ t in Ioi (0 : ℝ), exp (-(z * Real.sinh t) - (m : ℂ) ^ 3 * t)

/-- Represent Bessel J by the two compensated primitives. -/
private theorem besselJ_eq_compensated_primitives {m : ℝ} {a : ℂ}
    (hz : 0 < (((m : ℂ) ^ 3) + a * m).re) :
    besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + a * m) =
      (schlafliCompensatedPrimitive m a true - schlafliCompensatedPrimitive m a false) /
        (2 * π * I) := by
  rw [besselJ_eq_schlafli _ hz, integral_cos_eq_symm_exp]
  have h := angular_eq_primitive_difference (m := m) (a := a)
  dsimp only at h
  rw [h]
  simp only [schlafliCompensatedPrimitive, signedOrdinate, Bool.false_eq_true, ↓reduceIte,
    ofReal_neg, neg_mul, Complex.sin]
  simp only [div_eq_mul_inv, mul_inv, inv_I]
  have h : -((m : ℂ) ^ 3 * -((π : ℂ) * I)) = ((m : ℂ) ^ 3 * π) * I := by ring
  have h' : -((m : ℂ) ^ 3 * ((π : ℂ) * I)) = -((m : ℂ) ^ 3 * π * I) := by ring
  rw [h, h']
  ring

/-- Bound exponential decay by an inverse square. -/
private theorem exp_neg_mul_le_inv_sq {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    Real.exp (-(b * x)) ≤ 2 / (b ^ 2 * x ^ 2) := by
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have he : b ^ 2 * x ^ 2 ≤ 2 * Real.exp (b * x) := by
    have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hb.le hx.le)
    nlinarith [mul_nonneg hb.le hx.le]
  calc
    _ ≤ (Real.exp (b * x))⁻¹ * (2 * Real.exp (b * x)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp [Real.exp_ne_zero]

/-- On each signed half of the contour the radial term cancels the horizontal
connector up to an exponentially small tail. -/
private theorem exists_norm_compensatedPrimitive_sub_saddleRay_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ m : ℝ, M ≤ m → ∀ a : ℂ, ‖a‖ ≤ A →
      1 ≤ m ∧ 0 < (((m : ℂ) ^ 3) + a * m).re ∧
        ∀ s : Bool,
          ‖schlafliCompensatedPrimitive m a s -
            ∫ t in (0 : ℝ)..saddleRadius,
              exp (saddleAngle s * I) * exp (exponent m a (t * exp (saddleAngle s * I)))‖ ≤
                C / m ^ 5 := by
  obtain ⟨B, M, hM, hbound, hB⟩ := exists_saddleContour_bounds A
  let d : ℝ := saddleRadius ^ 3 / 24
  let b := saddleAbscissa
  have hd : 0 < d := by norm_num [d, saddleRadius]
  have hb : 0 < b := by norm_num [b, saddleAbscissa, saddleRadius]
  refine ⟨2 * π / d ^ 2 + 2 / b ^ 2, M, by positivity, hM, ?_⟩
  intro m hm a ha
  obtain ⟨hm1, hmAB, hz⟩ := hB m hm
  have hm0 := zero_lt_one.trans_le hm1
  refine ⟨hm1, hz a ha, fun s => ?_⟩
  let z : ℂ := (m : ℂ) ^ 3 + a * m
  let w : ℂ := ↑(signedOrdinate s π) * I
  let E (u : ℂ) := exp (exponent m a u)
  let R (t : ℝ) := exp (-(z * Real.sinh t) - (m : ℂ) ^ 3 * t)
  let V := ∫ y in signedOrdinate s saddleOrdinate..signedOrdinate s π,
    I * E ((saddleAbscissa : ℂ) + y * I)
  let P := primitive E
  let phase := exp (-(m : ℂ) ^ 3 * w)
  have he := primitive_sub_saddleRay_eq (m := m) (a := a) s
  dsimp only at he
  have hH : (∫ t in (0 : ℝ)..b, E (w + t)) = phase * ∫ t in (0 : ℝ)..b, R t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [E, R, w, phase]
    rw [exponent_eq_at_argument, sinh_schlafli_horizontal, ← ofReal_sinh, ← exp_add]
    congr 1
    dsimp only [z]
    ring
  have hR : IntegrableOn R (Ioi 0) := by
    simpa only [R, ofReal_pow] using integrableOn_schlafli_radial (pow_pos hm0 3) (hz a ha).le
  have hsplit : (∫ t in Ioi (0 : ℝ), R t) =
      (∫ t in (0 : ℝ)..b, R t) + ∫ t in Ioi b, R t := by
    rw [← Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hR.mono_set Ioc_subset_Ioi_self) (hR.mono_set (Ioi_subset_Ioi hb.le)),
      ← intervalIntegral.integral_of_le hb.le]
  have hEq : schlafliCompensatedPrimitive m a s -
      (∫ t in (0 : ℝ)..saddleRadius, exp (saddleAngle s * I) * E (t * exp (saddleAngle s * I))) =
        V + phase * ∫ t in Ioi b, R t := by
    have he' : P w -
        (∫ t in (0 : ℝ)..saddleRadius, exp (saddleAngle s * I) * E (t * exp (saddleAngle s * I))) =
          V - (∫ t in (0 : ℝ)..b, E (w + t)) := he
    rw [hH] at he'
    change P w + phase * (∫ t in Ioi (0 : ℝ), R t) - _ = _
    rw [hsplit]
    linear_combination he'
  have hphase : ‖phase‖ = 1 := by
    dsimp only [phase, w]
    rw [show -(m : ℂ) ^ 3 * (↑(signedOrdinate s π) * I) =
      (↑(-(m ^ 3) * signedOrdinate s π) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hv : ‖V‖ ≤ π * Real.exp (-(d * m ^ 3)) := by
    have h := norm_vertical_le_exp hA hm0 hbound hmAB ha s
    have he : -(m ^ 3 * (saddleRadius ^ 3 / 12) / 2) = -(d * m ^ 3) := by
      dsimp only [d]
      ring
    simpa only [V, E, he] using h
  have ht : ‖∫ t in Ioi b, R t‖ ≤ Real.exp (-(b * m ^ 3)) / m ^ 3 := by
    simpa only [R, ofReal_pow, neg_mul, mul_comm b] using
      norm_schlafli_radial_tail_le (pow_pos hm0 3) (hz a ha).le hb.le
  have hm5 : m ^ 5 ≤ m ^ 6 := pow_le_pow_right₀ hm1 (by decide)
  have hm3 : 1 ≤ m ^ 3 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hm1 3
  have hscale {c : ℝ} (hc : 0 < c) : Real.exp (-(c * m ^ 3)) ≤ (2 / c ^ 2) / m ^ 5 := by
    refine (exp_neg_mul_le_inv_sq hc (pow_pos hm0 3)).trans ?_
    rw [show (m ^ 3) ^ 2 = m ^ 6 by ring, ← div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm5
  rw [hEq]
  calc
    _ ≤ ‖V‖ + ‖phase * ∫ t in Ioi b, R t‖ := norm_add_le _ _
    _ ≤ π * Real.exp (-(d * m ^ 3)) + Real.exp (-(b * m ^ 3)) / m ^ 3 := by
      rw [norm_mul, hphase, one_mul]
      exact add_le_add hv ht
    _ ≤ π * ((2 / d ^ 2) / m ^ 5) + (2 / b ^ 2) / m ^ 5 :=
      add_le_add (mul_le_mul_of_nonneg_left (hscale hd) Real.pi_pos.le)
        ((div_le_self (Real.exp_pos _).le hm3).trans (hscale hb))
    _ = _ := by ring

/-- Moment of the Airy exponential along a saddle ray. -/
private def airySaddleMoment (n : ℕ) (z : ℂ) (θ : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), exp (θ * I) * ((r : ℂ) * exp (θ * I)) ^ n *
    exp (((r : ℂ) * exp (θ * I)) ^ 3 / 3 - z * ((r : ℂ) * exp (θ * I)))

/-- Identify a saddle moment with the corresponding Reid ray integral. -/
private theorem airySaddleMoment_eq_reidRay (n : ℕ) (z : ℂ) (θ : ℝ) :
    airySaddleMoment n z θ = (-1 : ℂ) ^ (n + 1) * DLMF.Airy.reidRay z (-n) (θ + π) 0 := by
  rw [airySaddleMoment, DLMF.Airy.reidRay, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  let u := (r : ℂ) * exp (θ * I)
  let w := log (r : ℂ) + ((θ + π : ℝ) : ℂ) * I
  have hw : exp w = -u := by
    dsimp only [w, u]
    rw [exp_add, exp_log (ofReal_ne_zero.mpr hr.ne'), DLMF.Airy.exp_add_pi_mul_I, mul_neg]
  have h3 : exp (3 * w) = (-u) ^ 3 := by
    rw [← hw, ← exp_nat_mul]
    norm_num
  have hn : exp ((n : ℂ) * w) = (-u) ^ n := by rw [← hw, exp_nat_mul]
  have hK : DLMF.Airy.reidKernel z (-n) w = (-u) ^ n * exp (u ^ 3 / 3 - z * u) := by
    rw [DLMF.Airy.reidKernel, neg_neg, hw, h3]
    rw [show (n : ℂ) * w + z * -u - (-u) ^ 3 / 3 =
      (n : ℂ) * w + (u ^ 3 / 3 - z * u) by ring, exp_add, hn]
  let v := exp (u ^ 3 / 3 - z * u)
  change exp (θ * I) * u ^ n * v =
    (-1 : ℂ) ^ (n + 1) * (exp (((θ + π : ℝ) : ℂ) * I) * DLMF.Airy.reidKernel z (-n) w)
  change DLMF.Airy.reidKernel z (-n) w = (-u) ^ n * v at hK
  rw [DLMF.Airy.exp_add_pi_mul_I, hK, neg_eq_neg_one_mul u, mul_pow, pow_succ]
  have hsign : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = exp (θ * I) * u ^ n * v * ((-1 : ℂ) ^ n * (-1) ^ n) := by
      simp only [hsign, u, mul_pow, mul_one]
    _ = _ := by ring

/-- Differentiate a ray moment by increasing its degree. -/
private theorem hasDerivAt_airySaddleMoment (n : ℕ) (z : ℂ) {θ : ℝ}
    (hθ : exp (3 * ((θ : ℂ) * I)) = -1) :
    HasDerivAt (fun z => airySaddleMoment n z θ) (-airySaddleMoment (n + 1) z θ) z := by
  have hθ' : exp (3 * (((θ + π : ℝ) : ℂ) * I)) = 1 := by
    have h : exp ((θ : ℂ) * I) ^ 3 = -1 := by rw [← exp_nat_mul]; exact hθ
    rw [show (3 : ℂ) = (3 : ℕ) by norm_num, exp_nat_mul, DLMF.Airy.exp_add_pi_mul_I]
    rw [show (-exp ((θ : ℂ) * I)) ^ 3 = -(exp ((θ : ℂ) * I) ^ 3) by ring, h, neg_neg]
  simp_rw [airySaddleMoment_eq_reidRay]
  have h := (DLMF.Airy.hasDerivAt_reidRay hθ' (-(n : ℂ)) (le_refl (0 : ℝ))
      (Or.inr (by simp)) z).const_mul ((-1 : ℂ) ^ (n + 1))
  convert h using 1
  push_cast
  rw [show -(n : ℂ) - 1 = -((n : ℂ) + 1) by ring, pow_succ]
  ring

/-- Normalized difference of the upper and lower saddle moments. -/
private def airyContourMoment (n : ℕ) (z : ℂ) : ℂ :=
  (airySaddleMoment n z (saddleAngle true) - airySaddleMoment n z (saddleAngle false)) /
    (2 * π * I)

/-- Derivative recurrence for Airy contour moments. -/
private theorem hasDerivAt_airyContourMoment (n : ℕ) (z : ℂ) :
    HasDerivAt (airyContourMoment n) (-airyContourMoment (n + 1) z) z := by
  have hp := hasDerivAt_airySaddleMoment n z (saddleRayAngle_spec true)
  have hn := hasDerivAt_airySaddleMoment n z (saddleRayAngle_spec false)
  unfold airyContourMoment
  refine ((hp.sub hn).div_const (2 * π * I)).congr_deriv ?_
  ring

/-- The zeroth contour moment equals Ai. -/
private theorem airyContourMoment_zero (z : ℂ) : airyContourMoment 0 z = DLMF.Airy.airyAi z := by
  let f (u : ℂ) := exp (u ^ 3 / 3 - z * u)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hi {θ : ℝ} (hθ : exp (3 * ((θ : ℂ) * I)) = -1) :
      IntegrableOn (fun t : ℝ => exp (θ * I) * f (t * exp (θ * I))) (Ioi 0) :=
    DLMF.Airy.IntegralRepresentation.integrableOn_ray z hθ
  have hC := DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays
    (hasDerivAt_primitive hf) hf.continuous (saddleAngle false) (saddleAngle true)
    (hi (saddleRayAngle_spec false)) (hi (saddleRayAngle_spec true))
  rw [DLMF.Airy.airyAi_contour_integral]
  change _ = DLMF.Airy.contourIntegral f (saddleAngle false) (saddleAngle true) / _
  rw [hC]
  simp only [airyContourMoment, airySaddleMoment, pow_zero, mul_one, DLMF.Airy.rayIntegral, f,
    sub_eq_add_neg, add_comm]

open DLMF.Airy in
/-- Express the third and fifth contour moments in terms of Ai and its derivative. -/
private theorem airyContourMoment_three_five (z : ℂ) :
    airyContourMoment 3 z = -(DLMF.Airy.airyAi z + z * DLMF.Airy.airyAiDeriv z) ∧
    airyContourMoment 5 z = -(4 * z * DLMF.Airy.airyAi z + z ^ 2 * DLMF.Airy.airyAiDeriv z) := by
  have h1 (z : ℂ) : airyContourMoment 1 z = -airyAiDeriv z := by
    have h := hasDerivAt_airyContourMoment 0 z
    rw [show airyContourMoment 0 = airyAi from funext airyContourMoment_zero] at h
    linear_combination -h.unique (hasDerivAt_airyAi z)
  have h2 (z : ℂ) : airyContourMoment 2 z = z * airyAi z := by
    have h := hasDerivAt_airyContourMoment 1 z
    rw [show airyContourMoment 1 = fun z => -airyAiDeriv z from funext h1] at h
    linear_combination -h.unique (hasDerivAt_airyAiDeriv z).neg
  have h3 (z : ℂ) : airyContourMoment 3 z = -(airyAi z + z * airyAiDeriv z) := by
    have h := hasDerivAt_airyContourMoment 2 z
    rw [show airyContourMoment 2 = fun z => z * airyAi z from funext h2] at h
    have he := h.unique ((hasDerivAt_id z).mul (hasDerivAt_airyAi z))
    simp only [id_eq] at he
    linear_combination -he
  have h4 (z : ℂ) : airyContourMoment 4 z = 2 * airyAiDeriv z + z ^ 2 * airyAi z := by
    have h := hasDerivAt_airyContourMoment 3 z
    rw [show airyContourMoment 3 = fun z => -(airyAi z + z * airyAiDeriv z) from funext h3] at h
    have he := h.unique ((hasDerivAt_airyAi z).add
      ((hasDerivAt_id z).mul (hasDerivAt_airyAiDeriv z))).neg
    simp only [id_eq] at he
    linear_combination -he
  refine ⟨h3 z, ?_⟩
  have h := hasDerivAt_airyContourMoment 4 z
  rw [show airyContourMoment 4 = fun z => 2 * airyAiDeriv z + z ^ 2 * airyAi z from funext h4] at h
  have he := h.unique (((hasDerivAt_airyAiDeriv z).const_mul 2).add
    (((hasDerivAt_id z).pow 2).mul (hasDerivAt_airyAi z)))
  simp only [Pi.pow_apply, id_eq] at he
  linear_combination -he

/-- Convert a cubic integral with a monomial weight to an Airy moment. -/
private theorem integral_cubicExponent_pow_eq_airyMoment {m : ℝ} (hm : 0 < m)
    (a : ℂ) (θ : ℝ) (n : ℕ) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    (∫ r in Ioi (0 : ℝ), exp (θ * I) * ((r : ℂ) * exp (θ * I)) ^ n *
      exp (cubicExponent m a (r * exp (θ * I)))) =
      ((c / m) ^ (n + 1) : ℝ) * airySaddleMoment n (-c * a) θ := by
  intro c
  have hc : 0 < c := by positivity
  have hc3 : (c : ℂ) ^ 3 = 2 := by exact_mod_cast two_rpow_one_third_cubed
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  let G (r : ℝ) : ℂ := exp (θ * I) * ((r : ℂ) * exp (θ * I)) ^ n *
    exp (((r : ℂ) * exp (θ * I)) ^ 3 / 3 - (-c * a) * ((r : ℂ) * exp (θ * I)))
  have he (r : ℝ) :
      exp (θ * I) * ((r : ℂ) * exp (θ * I)) ^ n *
        exp (cubicExponent m a (r * exp (θ * I))) =
        ((c / m) ^ n : ℝ) * G ((m / c) * r) := by
    let u : ℂ := r * exp (θ * I)
    have hu : (↑((m / c) * r) : ℂ) * exp (θ * I) = ((m : ℂ) / c) * u := by
      dsimp only [u]
      push_cast
      ring
    have hC : cubicExponent m a u = (((m : ℂ) / c) * u) ^ 3 / 3 -
        (-c * a) * (((m : ℂ) / c) * u) := by
      unfold cubicExponent
      field_simp [hc']
      rw [hc3]
      ring
    change exp (θ * I) * u ^ n * exp (cubicExponent m a u) =
      ((c / m) ^ n : ℝ) * G ((m / c) * r)
    dsimp only [G]
    rw [hu, ← hC, mul_pow, ofReal_pow, ofReal_div]
    have hprod : ((c : ℂ) / m) ^ n * ((m : ℂ) / c) ^ n = 1 := by
      rw [← mul_pow, show (c : ℂ) / m * ((m : ℂ) / c) = 1 by field_simp [hm', hc'],
        one_pow]
    calc
      _ = exp (θ * I) * u ^ n * exp (cubicExponent m a u) *
          (((c : ℂ) / m) ^ n * ((m : ℂ) / c) ^ n) := by
        simp only [hprod, u, mul_pow, mul_one]
      _ = _ := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_comp_mul_left_Ioi G 0 (div_pos hm hc), mul_zero, inv_div,
    Complex.real_smul, pow_succ, ofReal_mul]
  change ((↑((c / m) ^ n) : ℂ) * ((c / m : ℝ) * airySaddleMoment n (-c * a) θ)) = _
  ring

/-- Cubic ray integral with the first quintic correction. -/
private def quinticModelRay (m : ℝ) (a : ℂ) (θ : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I))) *
    (1 + quinticCorrection m a (r * exp (θ * I)))

/-- Decompose the corrected ray integral into cubic moments. -/
private theorem quinticModelRay_eq {m A : ℝ} (hm : 0 < m) {a : ℂ} (ha : ‖a‖ ≤ A)
    {θ : ℝ} (hθ : exp (3 * ((θ : ℂ) * I)) = -1) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    let w : ℂ := -c * a
    quinticModelRay m a θ =
      (c / m : ℝ) * airySaddleMoment 0 w θ +
        (a * m / 6) * ((c / m) ^ (4 : ℕ) : ℝ) * airySaddleMoment 3 w θ +
        ((m : ℂ) ^ 3 / 120) * ((c / m) ^ (6 : ℕ) : ℝ) * airySaddleMoment 5 w θ := by
  intro c w
  let f (n : ℕ) (r : ℝ) := exp (θ * I) * ((r : ℂ) * exp (θ * I)) ^ n *
    exp (cubicExponent m a (r * exp (θ * I)))
  let p := a * m / 6
  let q := (m : ℂ) ^ 3 / 120
  have he (r : ℝ) : exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I))) *
      (1 + quinticCorrection m a (r * exp (θ * I))) =
        f 0 r + p * f 3 r + q * f 5 r := by
    dsimp only [f, p, q, quinticCorrection]
    ring
  have hi : ∀ n : ℕ, IntegrableOn (f n) (Ioi 0) := integrableOn_cubicRay_pow hθ hm ha
  unfold quinticModelRay
  simp_rw [he]
  have hsum : IntegrableOn (fun r => f 0 r + p * f 3 r) (Ioi 0) :=
    (hi 0).add ((hi 3).const_mul p)
  rw [integral_add hsum ((hi 5).const_mul q),
    integral_add (hi 0) ((hi 3).const_mul p), integral_const_mul, integral_const_mul]
  dsimp only [f]
  rw [integral_cubicExponent_pow_eq_airyMoment hm a θ 0,
    integral_cubicExponent_pow_eq_airyMoment hm a θ 3,
    integral_cubicExponent_pow_eq_airyMoment hm a θ 5]
  dsimp only [p, q, c, w]
  norm_num only [zero_add, pow_one]
  ring

open DLMF.Airy in
/-- Evaluate the corrected model via Ai and its derivative. -/
private theorem quinticModel_eq_airy {m A : ℝ} (hm : 0 < m) {a : ℂ} (ha : ‖a‖ ≤ A) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    let w : ℂ := -c * a
    (quinticModelRay m a (saddleAngle true) - quinticModelRay m a (saddleAngle false)) /
      (2 * π * I) =
      (c / m : ℝ) * (airyAi w +
        (-(a / 5) * airyAi w + 3 * c * a ^ 2 / 10 * airyAiDeriv w) / (m : ℂ) ^ 2) := by
  intro c w
  have hc3 : (c : ℂ) ^ 3 = 2 := by exact_mod_cast two_rpow_one_third_cubed
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hp := quinticModelRay_eq hm ha (saddleRayAngle_spec true)
  have hn := quinticModelRay_eq hm ha (saddleRayAngle_spec false)
  change quinticModelRay m a (saddleAngle true) =
    (c / m : ℝ) * airySaddleMoment 0 w (saddleAngle true) +
    (a * m / 6) * ((c / m) ^ (4 : ℕ) : ℝ) * airySaddleMoment 3 w (saddleAngle true) +
    ((m : ℂ) ^ 3 / 120) * ((c / m) ^ (6 : ℕ) : ℝ) *
      airySaddleMoment 5 w (saddleAngle true) at hp
  change quinticModelRay m a (saddleAngle false) =
    (c / m : ℝ) * airySaddleMoment 0 w (saddleAngle false) +
    (a * m / 6) * ((c / m) ^ (4 : ℕ) : ℝ) * airySaddleMoment 3 w (saddleAngle false) +
    ((m : ℂ) ^ 3 / 120) * ((c / m) ^ (6 : ℕ) : ℝ) *
      airySaddleMoment 5 w (saddleAngle false) at hn
  calc
    _ = (c / m : ℝ) * airyContourMoment 0 w +
        (a * m / 6) * ((c / m) ^ (4 : ℕ) : ℝ) * airyContourMoment 3 w +
        ((m : ℂ) ^ 3 / 120) * ((c / m) ^ (6 : ℕ) : ℝ) * airyContourMoment 5 w := by
      rw [hp, hn]
      unfold airyContourMoment
      ring
    _ = _ := by
      rw [airyContourMoment_zero, (airyContourMoment_three_five w).1,
        (airyContourMoment_three_five w).2]
      simp only [ofReal_pow, ofReal_div]
      dsimp only [w]
      have h4 : (c : ℂ) ^ 4 = 2 * c := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hc3]
      have h5 : (c : ℂ) ^ 5 = 2 * (c : ℂ) ^ 2 := by
        rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hc3]
      have h7 : (c : ℂ) ^ 7 = 4 * c := by
        rw [show (7 : ℕ) = 3 + 4 by decide, pow_add, hc3, h4]
        ring
      have h8 : (c : ℂ) ^ 8 = 4 * (c : ℂ) ^ 2 := by
        rw [show (8 : ℕ) = 7 + 1 by decide, pow_succ, h7]
        ring
      field_simp [hm']
      ring_nf
      rw [h4, h5, h7, h8]
      ring

/-- The two-term Airy approximation for Bessel order m cubed, uniformly for bounded
complex shifts. The error of the unscaled Bessel function is of order (m^{-5}). -/
theorem exists_norm_besselJ_quinticOrder_sub_airy_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ m : ℝ, M ≤ m → ∀ a : ℂ, ‖a‖ ≤ A →
      let c : ℝ := 2 ^ (1 / 3 : ℝ)
      let w : ℂ := -c * a
      ‖besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + a * m) -
        (c / m : ℝ) * (DLMF.Airy.airyAi w +
          (-(a / 5) * DLMF.Airy.airyAi w + 3 * c * a ^ 2 / 10 * DLMF.Airy.airyAiDeriv w) /
              (m : ℂ) ^ 2)‖ ≤ C / m ^ 5 := by
  obtain ⟨C, M, hC, hM, hP⟩ := exists_norm_compensatedPrimitive_sub_saddleRay_le hA
  obtain ⟨L, hL, hQ⟩ :=
    exists_norm_integral_exponent_ray_sub_quintic_le hA (by norm_num [saddleRadius])
      (show saddleRadius ≤ 1 / 4 by rfl)
  refine ⟨(C + L) / π, M, by positivity, hM, ?_⟩
  intro m hm a ha c w
  obtain ⟨hm1, hz, hP'⟩ := hP m hm a ha
  have hm0 := hM.trans_le hm
  let F (s : Bool) := schlafliCompensatedPrimitive m a s
  let G (s : Bool) := quinticModelRay m a (saddleAngle s)
  have hFG (s : Bool) : ‖F s - G s‖ ≤ (C + L) / m ^ 5 := by
    let V : ℂ := ∫ t in (0 : ℝ)..saddleRadius,
      exp (saddleAngle s * I) * exp (exponent m a (t * exp (saddleAngle s * I)))
    rw [show F s - G s = F s - V + (V - G s) by ring]
    calc
      _ ≤ ‖F s - V‖ + ‖V - G s‖ := norm_add_le _ _
      _ ≤ C / m ^ 5 + L / m ^ 5 := add_le_add (hP' s)
        (hQ m hm1 a ha (saddleAngle s) (saddleRayAngle_spec s))
      _ = _ := by ring
  have hJ : besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + a * m) =
      (F true - F false) / (2 * π * I) := besselJ_eq_compensated_primitives hz
  have hG := quinticModel_eq_airy hm0 ha
  dsimp only at hG
  change _ ≤ (C + L) / π / m ^ 5
  rw [hJ, ← hG]
  change ‖(F true - F false) / (2 * π * I) -
    (G true - G false) / (2 * π * I)‖ ≤ _
  rw [← sub_div, show F true - F false - (G true - G false) =
    (F true - G true) - (F false - G false) by ring, norm_div]
  have hπ : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hπ]
  calc
    _ ≤ (‖F true - G true‖ + ‖F false - G false‖) / (2 * π) :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ ≤ ((C + L) / m ^ 5 + (C + L) / m ^ 5) / (2 * π) :=
      div_le_div_of_nonneg_right (add_le_add (hFG true) (hFG false)) (by positivity)
    _ = _ := by ring

end DLMF.Bessel.TransitionScale
