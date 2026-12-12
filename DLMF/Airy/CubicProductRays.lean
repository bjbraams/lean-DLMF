/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Airy.IntegralRepresentations
import DLMF.Airy.Basic.Properties
import DLMFMathlib.Analysis.Complex.RotateRay
import DLMFMathlib.Analysis.MellinCubicLaplace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Contours for the cubic Airy product

The bilateral Laplace transform of Ai squared turns the damped Airy product
into two ray integrals. The descending vertical ray rotates to the cubic decay
ray. An integrable bound permits removal of the damping on that ray and on the
negative real ray, where the limits are cubic Gamma moments.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace DLMF.Airy.CubicProducts

/-- Kernel after applying the bilateral Laplace transform of Ai squared to an Airy ray. -/
@[expose]
def productLaplaceKernel (δ : ℝ) (s : ℂ) : ℂ :=
  exp (s ^ 3 / 3 + ((δ : ℂ) - s) ^ 3 / 12) * ((δ : ℂ) - s) ^ (-(1 / 2) : ℂ)

set_option maxHeartbeats 600000 in
/-- Factorization of the shifted Airy product kernel. -/
private theorem shiftedProductKernel_eq (δ : ℝ) (z : ℂ) :
    productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + z) =
      exp ((δ : ℂ)^3 / 27 + (δ : ℂ) * z ^ 2 / 2 + z ^ 3 / 4) *
        (((2 * δ / 3 : ℝ) : ℂ) - z) ^ (-(1 / 2) : ℂ) := by
  have h₁ : ((((δ / 3 : ℝ) : ℂ) + z) ^ 3 / 3 +
      ((δ : ℂ) - (((δ / 3 : ℝ) : ℂ) + z)) ^ 3 / 12) =
      (δ : ℂ) ^ 3 / 27 + (δ : ℂ) * z ^ 2 / 2 + z ^ 3 / 4 := by
    push_cast
    ring
  have h₂ : (δ : ℂ) - (((δ / 3 : ℝ) : ℂ) + z) = ((2 * δ / 3 : ℝ) : ℂ) - z := by
    push_cast
    ring
  exact congrArg₂ (· * ·) (congrArg exp h₁) (congrArg (fun w : ℂ => w ^ (-(1 / 2) : ℂ)) h₂)

/-- Real part of a power in polar coordinates. -/
private theorem re_pow_polar (t θ : ℝ) (n : ℕ) :
    (((t : ℂ) * exp ((θ : ℂ) * I)) ^ n).re = t ^ n * Real.cos (n * θ) := by
  rw [mul_pow, ← ofReal_pow, re_ofReal_mul, ← exp_nat_mul,
    show (n : ℂ) * ((θ : ℂ) * I) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re]

/-- Negative upper bound for sine in the specified angular range. -/
private theorem sin_le_neg_half_of_angle {θ : ℝ}
    (hθ : θ ∈ Icc (-(π / 2)) (-(π / 3))) : Real.sin θ ≤ -(1 / 2) := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two hθ.1
    (by linarith [Real.pi_pos] : -(π / 6) ≤ π / 2)
    (hθ.2.trans (by linarith [Real.pi_pos] : -(π / 3) ≤ -(π / 6)))
  simpa only [Real.sin_neg, Real.sin_pi_div_six] using h

/-- Majorize the power factor of the shifted product kernel. -/
private theorem norm_shiftedProductPower_le (δ : ℝ) {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Icc (-(π / 2)) (-(π / 3))) :
    ‖(((2 * δ / 3 : ℝ) : ℂ) - t * exp ((θ : ℂ) * I)) ^ (-(1 / 2) : ℂ)‖ ≤
      (2 : ℝ) * t ^ (-(1 / 2) : ℝ) := by
  let z := ((2 * δ / 3 : ℝ) : ℂ) - t * exp ((θ : ℂ) * I)
  have he : z.im = -(t * Real.sin θ) := by
    rw [show z = _ from rfl, sub_im, ofReal_im, zero_sub, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hi : t / 2 ≤ z.im := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left (sin_le_neg_half_of_angle hθ) ht.le]
  have hn : t / 2 ≤ ‖z‖ := hi.trans (im_le_norm z)
  have h : ‖z ^ (-(1 / 2) : ℂ)‖ = ‖z‖ ^ (-(1 / 2) : ℝ) := by
    simpa only [ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat] using norm_cpow_real z (-(1 / 2))
  change ‖z ^ (-(1 / 2) : ℂ)‖ ≤ _
  rw [h]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hn (by norm_num)).trans ?_
  rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
  have h₂ : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    simpa only [Real.rpow_neg_one, one_div] using H
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg ht.le (-(1 / 2))) ])

/-- Differentiability of the shifted kernel along the ray. -/
private theorem differentiable_shiftedProduct_ray (δ : ℝ) {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Icc (-(π / 2)) (-(π / 3))) :
    DifferentiableAt ℂ (fun z : ℂ => productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + z))
      (t * exp ((θ : ℂ) * I)) := by
  have hS : ((2 * δ / 3 : ℝ) : ℂ) - t * exp ((θ : ℂ) * I) ∈ slitPlane := by
    right
    rw [sub_im, ofReal_im, zero_sub, im_ofReal_mul, exp_ofReal_mul_I_im, neg_ne_zero]
    exact mul_ne_zero ht.ne' ((sin_le_neg_half_of_angle hθ).trans_lt (by norm_num)).ne
  simp_rw [shiftedProductKernel_eq]
  have hC : DifferentiableAt ℂ (fun z : ℂ => exp ((δ : ℂ)^3 / 27 + (δ : ℂ) * z ^ 2 / 2 + z ^ 3 / 4))
      (t * exp ((θ : ℂ) * I)) := by fun_prop
  have hd : DifferentiableAt ℂ (fun z : ℂ => ((2 * δ / 3 : ℝ) : ℂ) - z)
      (t * exp ((θ : ℂ) * I)) := by fun_prop
  exact hC.mul (hd.cpow_const hS)

/-- Polar representation of the real part of the shifted exponent. -/
private theorem re_shiftedProductExponent_polar (δ t θ : ℝ) :
    (((δ : ℂ)^3 / 27 + (δ : ℂ) * ((t : ℂ) * exp ((θ : ℂ) * I)) ^ 2 / 2 +
      ((t : ℂ) * exp ((θ : ℂ) * I)) ^ 3 / 4).re) =
        δ ^ 3 / 27 + δ * t ^ 2 * Real.cos (2 * θ) / 2 + t ^ 3 * Real.cos (3 * θ) / 4 := by
  simp only [add_re, div_ofNat_re, re_ofReal_mul, re_pow_polar]
  norm_num [mul_assoc, ← ofReal_pow]

/-- Majorant for the shifted product on a ray. -/
private theorem norm_shiftedProductRay_le {δ : ℝ} (hδ : 0 < δ) {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Icc (-(π / 2)) (-(π / 3))) :
    ‖productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * exp ((θ : ℂ) * I))‖ ≤
      (2 * Real.exp (δ ^ 3 / 27)) * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(δ * t ^ 2 / 4))) := by
  have h₂ : Real.cos (2 * θ) ≤ -(1 / 2) := by
    have H := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : 0 ≤ 2 * π / 3)
      (by linarith [hθ.1] : -(2 * θ) ≤ π)
      (by linarith [hθ.2] : 2 * π / 3 ≤ -(2 * θ))
    have h : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    simpa only [Real.cos_neg, h] using H
  have h₃ : Real.cos (3 * θ) ≤ 0 := by
    have H := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [hθ.2, Real.pi_pos] : π / 2 ≤ -(3 * θ))
      (by linarith [hθ.1] : -(3 * θ) ≤ π + π / 2)
    rwa [Real.cos_neg] at H
  rw [shiftedProductKernel_eq, norm_mul, norm_exp, re_shiftedProductExponent_polar]
  calc
    _ ≤ Real.exp (δ ^ 3 / 27 - δ * t ^ 2 / 4) * (2 * t ^ (-(1 / 2) : ℝ)) := by
      apply mul_le_mul ?_ (norm_shiftedProductPower_le δ ht hθ) (norm_nonneg _) (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ δ * t ^ 2 by positivity)
      have h' := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.le 3) h₃
      linarith
    _ = _ := by rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring

/-- The descending vertical-ray integral can be taken along the translated cubic decay ray. -/
private theorem integral_productKernel_vertical_eq_ray {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in Ioi (0 : ℝ), productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t * I)) =
      I * exp (((-(π / 3) : ℝ) : ℂ) * I) *
        ∫ t in Ioi (0 : ℝ), productLaplaceKernel δ
          (((δ / 3 : ℝ) : ℂ) + t * exp (((-(π / 3) : ℝ) : ℂ) * I)) := by
  let e (θ : ℝ) := exp ((θ : ℂ) * I)
  let α : ℝ := -(π / 6)
  let β : ℝ := -(π / 3)
  let f (z : ℂ) := productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + e β * z)
  let C := 2 * Real.exp (δ ^ 3 / 27)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have ha : α ≤ 0 := by dsimp [α]; linarith [Real.pi_pos]
  have hm (y : ℝ) (hy : y ∈ uIcc 0 α) : β + y ∈ Icc (-(π / 2)) (-(π / 3)) := by
    rw [uIcc_comm, uIcc_of_le ha] at hy
    exact ⟨by dsimp only [β, α] at *; linarith [hy.1],
      by dsimp only [β] at *; linarith [hy.2]⟩
  have he (y : ℝ) (z : ℝ) : e β * ((z : ℂ) * e y) = (z : ℂ) * e (β + y) := by
    simp only [e, ofReal_add, add_mul, exp_add]
    ring
  have H := integral_Ioi_eq_exp_mul_integral_Ioi_rotate (f := f) (C := C) (α := α)
    (σ := 1 / 2) (κ := δ / 4) (by norm_num) (by positivity)
    (fun r hr y hy => by
      have D : DifferentiableAt ℂ (fun z : ℂ => productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + z))
          (e β * ((r : ℂ) * e y)) := by
        rw [he]
        exact differentiable_shiftedProduct_ray δ hr (hm y hy)
      change DifferentiableAt ℂ f (r * e y)
      have M : DifferentiableAt ℂ (fun z : ℂ => e β * z) (r * e y) := by fun_prop
      exact D.comp (r * e y) M)
    (fun r hr _ y hy => by
      have H := norm_shiftedProductRay_le hδ hr (hm y hy)
      change ‖f (r * e y)‖ ≤ C * r ^ (1 / 2 - 1 : ℝ)
      change ‖productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + e β * ((r : ℂ) * e y))‖ ≤ _
      rw [he, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
      refine H.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (by positivity))))
    (fun r hr y hy => by
      have hr₀ : 0 < r := zero_lt_one.trans_le hr
      have H := norm_shiftedProductRay_le hδ hr₀ (hm y hy)
      change ‖f (r * e y)‖ ≤ C * Real.exp (-(δ / 4) * r)
      change ‖productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + e β * ((r : ℂ) * e y))‖ ≤ _
      rw [he]
      refine H.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hT : r ≤ r ^ 2 := by nlinarith
      have hP : r ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
      calc
        _ ≤ 1 * Real.exp (-(δ / 4) * r) := by
          refine mul_le_mul hP (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le zero_le_one
          nlinarith [mul_le_mul_of_nonneg_left hT hδ.le]
        _ = _ := one_mul _)
  have hαβ : e (β + α) = -I := by
    have heq : β + α = -(π / 2) := by dsimp only [α, β]; ring
    rw [heq]
    change exp (((-(π / 2) : ℝ) : ℂ) * I) = -I
    rw [ofReal_neg, ofReal_div, ofReal_ofNat, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  change (∫ r in Ioi (0 : ℝ), f r) = e α * ∫ r in Ioi (0 : ℝ), f (r * e α) at H
  simp_rw [f, he, hαβ, mul_neg, ← sub_eq_add_neg, mul_comm (e β)] at H
  change _ = I * e β * (∫ t in Ioi (0 : ℝ), productLaplaceKernel δ
    (((δ / 3 : ℝ) : ℂ) + t * e β))
  rw [H]
  have hh : I * e β * e α = 1 := by
    rw [mul_assoc, show e β * e α = e (β + α) by simp only [e, ofReal_add, add_mul, exp_add], hαβ,
      mul_neg, I_mul_I, neg_neg]
  rw [← mul_assoc (I * e β), hh, one_mul]

/-- Unit direction at angle negative π over three. -/
private def lowerRayDirection : ℂ := exp (((-(π / 3) : ℝ) : ℂ) * I)

/-- The lower ray direction cubes to minus one. -/
private theorem lowerRayDirection_cube : lowerRayDirection ^ 3 = -1 := by
  rw [lowerRayDirection, ← exp_nat_mul]
  exact IntegralRepresentation.exp_three_mul (-(π / 3)) (-1) (by push_cast; ring)

/-- Continuity of the product Laplace kernel at admissible points. -/
private theorem continuousAt_productLaplaceKernel {δ : ℝ} {s : ℂ}
    (hs : (δ : ℂ) - s ∈ slitPlane) :
    ContinuousAt (fun p : ℝ × ℂ => productLaplaceKernel p.1 p.2) (δ, s) := by
  unfold productLaplaceKernel
  have h : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ) - p.2) := by fun_prop
  have hp : ContinuousAt (fun z : ℂ => z ^ (-(1 / 2) : ℂ)) ((δ : ℂ) - s) :=
    continuousAt_cpow_const hs
  have hp' : ContinuousAt (fun p : ℝ × ℂ => ((p.1 : ℂ) - p.2) ^ (-(1 / 2) : ℂ)) (δ, s) := by
    simpa only [Function.comp_def] using hp.comp (x := (δ, s)) h.continuousAt
  exact (by fun_prop : ContinuousAt (fun p : ℝ × ℂ =>
    exp (p.2 ^ 3 / 3 + ((p.1 : ℂ) - p.2) ^ 3 / 12)) (δ, s)).mul hp'

/-- Measurability of the product Laplace kernel. -/
private theorem productLaplaceKernel_measurable (δ : ℝ) : Measurable (productLaplaceKernel δ) := by
  unfold productLaplaceKernel
  fun_prop

/-- A uniform integrable majorant on the translated negative ray. -/
theorem norm_productKernel_real_le {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t)‖ ≤
      Real.exp 9 * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 8) * t ^ 3)) := by
  rw [sub_eq_add_neg, shiftedProductKernel_eq]
  have hz : 0 < 2 * δ / 3 + t := by linarith
  have hpow : (((2 * δ / 3 : ℝ) : ℂ) - -(t : ℂ)) ^ (-(1 / 2) : ℂ) =
      (((2 * δ / 3 + t : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [sub_neg_eq_add, ← ofReal_add, ofReal_cpow hz.le]
    push_cast
    ring_nf
  rw [hpow, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _), norm_exp]
  have he : (((δ : ℂ) ^ 3 / 27 + (δ : ℂ) * (-(t : ℂ)) ^ 2 / 2 + (-(t : ℂ)) ^ 3 / 4)).re =
      δ ^ 3 / 27 + δ * t ^ 2 / 2 - t ^ 3 / 4 := by
    have H : ((δ ^ 3 / 27 + δ * (-t) ^ 2 / 2 + (-t) ^ 3 / 4 : ℝ) : ℂ) =
        (δ : ℂ) ^ 3 / 27 + (δ : ℂ) * (-(t : ℂ)) ^ 2 / 2 + (-(t : ℂ)) ^ 3 / 4 := by
      push_cast; rfl
    rw [← H, ofReal_re]
    ring
  rw [he]
  have hD₃ := pow_le_pow_left₀ hδ h1 3
  have hD₂ := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  have he : δ ^ 3 / 27 + δ * t ^ 2 / 2 - t ^ 3 / 4 ≤ 9 - (1 / 8) * t ^ 3 := by
    by_cases h : t ≤ 4
    · have hT := pow_le_pow_left₀ ht.le h 2
      have hT₃ : 0 ≤ t ^ 3 := pow_nonneg ht.le _
      linarith
    · have hT : 4 * t ^ 2 ≤ t ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg t)]
      linarith
  calc
    _ ≤ Real.exp (9 + (-(1 / 8) * t ^ 3)) * t ^ (-(1 / 2) : ℝ) := by
      refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (Real.rpow_nonneg hz.le _)
        (Real.exp_pos _).le
      exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
    _ = _ := by rw [Real.exp_add]; ring

/-- Pointwise majorant for the product kernel on the lower ray. -/
private theorem norm_productKernel_lowerRay_le {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) {t : ℝ}
    (ht : 0 < t) :
    ‖productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * lowerRayDirection)‖ ≤
      2 * Real.exp 1 * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4) * t ^ 3)) := by
  have hθ : -(π / 3) ∈ Icc (-(π / 2)) (-(π / 3)) := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have h₂ : Real.cos (2 * -(π / 3)) = -(1 / 2) := by
    rw [show 2 * -(π / 3) = -(π - π / 3) by ring, Real.cos_neg, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h₃ : Real.cos (3 * -(π / 3)) = -1 := by
    rw [show 3 * -(π / 3) = -π by ring, Real.cos_neg, Real.cos_pi]
  rw [lowerRayDirection, shiftedProductKernel_eq, norm_mul, norm_exp,
    re_shiftedProductExponent_polar,
    h₂, h₃]
  have hQ : 0 ≤ δ * t ^ 2 := by positivity
  have h₁ := pow_le_pow_left₀ hδ h1 3
  calc
    _ ≤ Real.exp (1 + (-(1 / 4) * t ^ 3)) * (2 * t ^ (-(1 / 2) : ℝ)) := by
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (norm_shiftedProductPower_le δ ht hθ)
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

/-- The cubic majorants on the real and rotated rays are integrable. -/
theorem integrableOn_productKernel_bound (C : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => C * (t ^ (-(1 / 2) : ℝ) * Real.exp (-a * t ^ 3))) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := -(1 / 2))
    (by norm_num) (by norm_num) ha
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at H
  simp only [Real.rpow_natCast] at H
  exact H.const_mul C

/-- The positive damping parameter is eventually at most one as it tends to zero. -/
theorem eventually_unit_pos :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 := by
  have h : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 := Iio_mem_nhds zero_lt_one
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with δ h0 h1
  exact ⟨h0, h1.le⟩

/-- Pointwise limit of the shifted Laplace kernel. -/
private theorem tendsto_productLaplaceKernel_point {d : ℂ} {t : ℝ} (hS : -(t * d) ∈ slitPlane) :
    Tendsto (fun δ : ℝ => productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * d))
      (𝓝[>] 0) (𝓝 (productLaplaceKernel 0 (t * d))) := by
  let g (δ : ℝ) : ℝ × ℂ := (δ, ((δ / 3 : ℝ) : ℂ) + (t : ℂ) * d)
  let k (v : ℝ × ℂ) := productLaplaceKernel v.1 v.2
  have ha : Continuous (fun δ : ℝ => ((δ / 3 : ℝ) : ℂ)) :=
    continuous_ofReal.comp (continuous_id.div_const 3)
  have hc : Continuous g := continuous_id.prodMk (ha.add continuous_const)
  have he : g 0 = ((0 : ℝ), (t : ℂ) * d) := by simp [g]
  have hT : ((0 : ℝ) : ℂ) - t * d ∈ slitPlane := by simpa only [ofReal_zero, zero_sub] using hS
  have H : Tendsto k (𝓝 ((0 : ℝ), (t : ℂ) * d)) (𝓝 (k (0, (t : ℂ) * d))) :=
    (continuousAt_productLaplaceKernel hT).tendsto
  have hGc : Tendsto g (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), (t : ℂ) * d)) := by
    rw [← he]
    exact hc.tendsto 0
  have hG := hGc.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  simpa only [Function.comp_def, k, g] using H.comp hG

/-- Pass to the limit under a ray integral. -/
private theorem tendsto_integral_productKernel_ray {d : ℂ} {a C : ℝ} (ha : 0 < a)
    (hS : ∀ t : ℝ, 0 < t → -(t * d) ∈ slitPlane)
    (hB : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ t : ℝ, 0 < t →
      ‖productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * d)‖ ≤
        C * (t ^ (-(1 / 2) : ℝ) * Real.exp (-a * t ^ 3))) :
    Tendsto (fun δ : ℝ => ∫ t : ℝ in Ioi 0,
        productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * d))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 (t * d))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (δ t : ℝ) := productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * d)
  let f (t : ℝ) := productLaplaceKernel 0 (t * d)
  let B (t : ℝ) := C * (t ^ (-(1 / 2) : ℝ) * Real.exp (-a * t ^ 3))
  change Tendsto (fun δ : ℝ => ∫ t, F δ t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, f t ∂μ))
  have hM (δ : ℝ) : AEStronglyMeasurable (F δ) μ := by
    have hg : Measurable (fun t : ℝ => ((δ / 3 : ℝ) : ℂ) + (t : ℂ) * d) := by fun_prop
    exact ((productLaplaceKernel_measurable δ).comp hg).aestronglyMeasurable
  have hm : ∀ᵐ t : ℝ ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hMeas : ∀ᶠ δ : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F δ) μ := Eventually.of_forall hM
  have hBound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ t : ℝ ∂μ, ‖F δ t‖ ≤ B t :=
    eventually_unit_pos.mono fun δ hδ => hm.mono fun t ht => hB δ hδ.1.le hδ.2 t ht
  have hI : Integrable B μ := integrableOn_productKernel_bound C ha
  have hlim : ∀ᵐ t : ℝ ∂μ, Tendsto (fun δ => F δ t) (𝓝[>] 0) (𝓝 (f t)) :=
    hm.mono fun t ht => tendsto_productLaplaceKernel_point (hS t ht)
  exact tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := f) B
    hMeas hBound hI hlim

/-- Limit of the product kernel integral on the real axis. -/
private theorem tendsto_integral_productKernel_real :
    Tendsto (fun δ : ℝ => ∫ t : ℝ in Ioi 0, productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 (-(t : ℂ)))) := by
  have h := tendsto_integral_productKernel_ray (d := -1) (a := 1 / 8) (C := Real.exp 9)
    (by norm_num)
    (fun t ht => by simpa only [mul_neg, mul_one, neg_neg] using ofReal_mem_slitPlane.mpr ht)
    (fun δ hδ h1 t ht => by simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using
      norm_productKernel_real_le hδ h1 ht)
  simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h

/-- Limit of the product kernel integral on the lower ray. -/
private theorem tendsto_integral_productKernel_lowerRay :
    Tendsto (fun δ : ℝ => ∫ t : ℝ in Ioi 0,
        productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) + t * lowerRayDirection))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 (t * lowerRayDirection))) := by
  refine tendsto_integral_productKernel_ray (a := 1 / 4) (C := 2 * Real.exp 1) (by norm_num)
    ?_ (fun _ hδ h1 _ ht => norm_productKernel_lowerRay_le hδ h1 ht)
  intro t ht
  have hθ : -(π / 3) ∈ Icc (-(π / 2)) (-(π / 3)) := ⟨by linarith [Real.pi_pos], le_rfl⟩
  right
  rw [neg_im, im_ofReal_mul, lowerRayDirection, exp_ofReal_mul_I_im]
  exact neg_ne_zero.mpr (mul_ne_zero ht.ne' ((sin_le_neg_half_of_angle hθ).trans_lt (by
    norm_num)).ne)

/-- The zero-shift kernel is a cubic exponential times an inverse square root. -/
private theorem productKernel_at_zero (s : ℂ) :
    productLaplaceKernel 0 s = exp (s ^ 3 / 4) * (-s) ^ (-(1 / 2) : ℂ) := by
  unfold productLaplaceKernel
  rw [ofReal_zero, zero_sub]
  congr 2
  ring

/-- Principal power evaluation for the lower ray direction. -/
private theorem lowerRayDirection_power : (-lowerRayDirection) ^ (-(1 / 2) : ℂ) =
  lowerRayDirection := by
  have h : -lowerRayDirection = exp ((2 * π * I) / 3) := by
    rw [lowerRayDirection, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add]
    congr 1
    push_cast
    ring
  rw [h, cpow_def_of_ne_zero (exp_ne_zero _), Complex.log_exp]
  · unfold lowerRayDirection
    congr 1
    push_cast
    ring
  · have H : ((2 * π * I) / 3).im = 2 * π / 3 := by simp [mul_im]
    rw [H]
    linarith [Real.pi_pos]
  · have H : ((2 * π * I) / 3).im = 2 * π / 3 := by simp [mul_im]
    rw [H]
    linarith [Real.pi_pos]

/-- Gamma integral evaluation of the zero-shift kernel along a descent ray. -/
private theorem integral_productKernel_at_zero (d : ℂ) (hD : d ^ 3 = -1) :
    (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 ((t : ℂ) * d)) =
      (-d) ^ (-(1 / 2) : ℂ) * (Gamma (1 / 6) * (4 : ℂ) ^ (1 / 6 : ℂ) / 3) := by
  calc
    (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 ((t : ℂ) * d)) =
        (-d) ^ (-(1 / 2) : ℂ) *
          ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-(1 / 2) : ℂ) * exp (-((1 / 4 : ℂ) * (t : ℂ) ^ 3)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change productLaplaceKernel 0 ((t : ℂ) * d) = _
      rw [productKernel_at_zero, mul_pow, hD,
        show -((t : ℂ) * d) = (t : ℂ) * (-d) by ring,
        TauCeti.ofReal_mul_cpow ht.le]
      have h : (t : ℂ) ^ 3 * -1 / 4 = -((1 / 4 : ℂ) * (t : ℂ) ^ 3) := by ring
      rw [h]
      ring
    _ = _ := by
      rw [Complex.CubicLaplace.integral_cpow_mul_exp_neg_mul_cube (by norm_num) (by norm_num)]
      have h : (-(1 / 2 : ℂ) + 1) / 3 = 1 / 6 := by norm_num
      rw [h]
      have hp : (1 / 4 : ℂ) ^ (-(1 / 6) : ℂ) = (4 : ℂ) ^ (1 / 6 : ℂ) := by
        have hR : (1 / 4 : ℝ) ^ (-(1 / 6) : ℝ) = (4 : ℝ) ^ (1 / 6 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        simpa only [ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4),
          ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4), ofReal_div, ofReal_one, ofReal_neg,
          ofReal_ofNat] using congrArg Complex.ofReal hR
      rw [hp]

/-- The limit of the two transformed rays is obtained from a cubic Gamma moment. -/
theorem tendsto_productLaplaceRay_sum :
    Tendsto (fun δ : ℝ =>
      (∫ t : ℝ in Ioi 0, productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t * I)) +
        I * ∫ t : ℝ in Ioi 0, productLaplaceKernel δ (((δ / 3 : ℝ) : ℂ) - t))
      (𝓝[>] 0)
      (𝓝 (((Real.sqrt 3 : ℂ) + I) / 2 * (Gamma (1 / 6) * (4 : ℂ) ^ (1 / 6 : ℂ) / 3))) := by
  let J := Gamma (1 / 6) * (4 : ℂ) ^ (1 / 6 : ℂ) / 3
  have hR : (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 (-(t : ℂ))) = J := by
    simpa only [mul_neg, mul_one, neg_neg, one_cpow, one_mul] using
      integral_productKernel_at_zero (-1) (by norm_num)
  have hL : (∫ t : ℝ in Ioi 0, productLaplaceKernel 0 (t * lowerRayDirection)) =
      lowerRayDirection * J := by
    rw [integral_productKernel_at_zero _ lowerRayDirection_cube, lowerRayDirection_power]
  have H := (tendsto_integral_productKernel_lowerRay.const_mul (I * lowerRayDirection)).add
    (tendsto_integral_productKernel_real.const_mul I)
  rw [hL, hR] at H
  have he : I * lowerRayDirection * (lowerRayDirection * J) + I * J =
      ((Real.sqrt 3 : ℂ) + I) / 2 * J := by
    have h : I * lowerRayDirection ^ 2 = exp (-(π * I / 6)) := by
      calc
        I * lowerRayDirection ^ 2 = exp ((π : ℂ) / 2 * I) * lowerRayDirection ^ 2 := by
          rw [exp_pi_div_two_mul_I]
        _ = _ := by
          rw [lowerRayDirection, ← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
    calc
      _ = (I * lowerRayDirection ^ 2 + I) * J := by ring
      _ = _ := by
        rw [h, exp_neg_pi_I_div_six, ofReal_div, ofReal_ofNat]
        ring
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [eventually_unit_pos] with δ hδ
  rw [integral_productKernel_vertical_eq_ray hδ.1, lowerRayDirection]

end DLMF.Airy.CubicProducts
