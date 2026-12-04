/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.RCLike.Sqrt

import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Neumann
import DLMF.Legendre.SchlafliMehlerIntegral
import DLMFMathlib.Analysis.Integral.BoundedPowerKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The mixed finite and infinite Schläfli integrals

The real and complex forms of Kristensson, Example 6.1, pp. 115–118,
express the Legendre Q function as a cosine integral and a hyperbolic tail.
On the real ray a strip contour passes below the branch point at `arcosh x`;
dominated convergence gives its limiting boundary values. The finite
integral and the tail are holomorphic in the principal Legendre domain, so
the real identity continues to that slit plane.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ComplexOrder Real Topology

namespace DLMF.Legendre

/-- The exponential times the reciprocal square root used on the strip. -/
private def mixedContourKernel (x : ℝ) (r w : ℂ) : ℂ :=
  exp (-r * w) / sqrt (x - cosh w)

/-- The continuous square-root value on the closed upper half-plane. -/
private def sqrtFromUpper (w : ℂ) : ℂ :=
  (Real.sqrt ((‖w‖ + w.re) / 2) : ℂ) +
    (Real.sqrt ((‖w‖ - w.re) / 2) : ℂ) * I

/-- The upper-half-plane formula extends continuously to all complex arguments. -/
private theorem continuous_sqrtFromUpper : Continuous sqrtFromUpper := by
  unfold sqrtFromUpper
  fun_prop

/-- The upper-half-plane value is the principal square root. -/
private theorem sqrtFromUpper_eq {w : ℂ} (hw : 0 ≤ w.im) : sqrtFromUpper w = sqrt w := by
  rw [sqrt_eq_real_add_ite, sqrtFromUpper, ite_eq_left hw, one_mul]

/-- The real and imaginary parts of the shifted hyperbolic cosine. -/
private theorem cosh_ofReal_add_mul_I (u v : ℝ) :
    cosh ((u : ℂ) + (v : ℂ) * I) = (Real.cosh u * Real.cos v : ℝ) +
      (Real.sinh u * Real.sin v : ℝ) * I := by
  rw [cosh_add, cosh_mul_I, sinh_mul_I]
  simp only [ofReal_mul, ofReal_cosh, ofReal_cos, ofReal_sinh, ofReal_sin]
  ring

/-- The square-root argument lies in the closed upper half-plane. -/
private theorem mixed_shift_im_nonneg (x : ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : v ∈ Icc (-π) 0) : 0 ≤ ((x : ℂ) - cosh ((u : ℂ) + (v : ℂ) * I)).im := by
  have hs : Real.sin v ≤ 0 := by
    have H := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hv.2) (by linarith [hv.1])
    simpa only [Real.sin_neg, neg_nonneg] using H
  simp only [cosh_ofReal_add_mul_I, sub_im, ofReal_im, add_im, mul_I_im, ofReal_re,
    zero_add, zero_sub, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.sinh_nonneg_iff.mpr hu) hs

/-- The square-root argument avoids the cut below the real contour edge. -/
private theorem mixed_shift_mem_slitPlane {x u v : ℝ} (hx : 1 < x) (hu : 0 ≤ u)
    (hv : v ∈ Ico (-π) 0) : (x : ℂ) - cosh ((u : ℂ) + (v : ℂ) * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff, cosh_ofReal_add_mul_I]
  rcases eq_or_lt_of_le hu with rfl | hu
  · left
    simp only [Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul, ofReal_zero,
      add_zero, sub_re, ofReal_re]
    linarith [Real.cos_le_one v]
  rcases eq_or_lt_of_le hv.1 with h | h
  · left
    rw [← h]
    simp only [Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, ofReal_zero, zero_mul,
      add_zero, Real.cos_neg, Real.cos_pi, mul_neg, mul_one, sub_re, ofReal_re]
    linarith [Real.cosh_pos u]
  · right
    have hs : Real.sin v < 0 := by
      have H := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hv.2) (by linarith)
      simpa only [Real.sin_neg, neg_pos] using H
    simp only [sub_im, ofReal_im, add_im, mul_I_im, ofReal_re, zero_add, zero_sub,
      neg_ne_zero]
    exact mul_ne_zero (Real.sinh_pos_iff.mpr hu).ne' hs.ne

/-- An imaginary shift cannot decrease the distance of the argument from zero. -/
private theorem abs_sub_cosh_le_norm_mixed_shift {x : ℝ} (hx : 1 < x) (u v : ℝ) :
    |x - Real.cosh u| ≤ ‖(x : ℂ) - cosh ((u : ℂ) + (v : ℂ) * I)‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, Complex.sq_norm, Complex.normSq_apply, cosh_ofReal_add_mul_I]
  simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    sub_im, add_im, mul_I_im, zero_add, zero_sub]
  have hc : 1 ≤ Real.cosh u := Real.one_le_cosh _
  have hθ : Real.cos v ≤ 1 := Real.cos_le_one _
  have he : 0 ≤ (1 - Real.cos v) * (2 * x * Real.cosh u - (1 + Real.cos v)) := by
    refine mul_nonneg (by linarith) ?_
    have h := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 2 * x)
    linarith
  have hs := Real.cosh_sq_sub_sinh_sq u
  have ht := Real.sin_sq_add_cos_sq v
  have hdecomp :
      (x - Real.cosh u * Real.cos v) * (x - Real.cosh u * Real.cos v) +
      (- (Real.sinh u * Real.sin v)) * (- (Real.sinh u * Real.sin v)) -
        (x - Real.cosh u) ^ 2 =
      (1 - Real.cos v) * (2 * x * Real.cosh u - (1 + Real.cos v)) := by
    linear_combination Real.cosh u ^ 2 * ht - Real.sin v ^ 2 * hs - ht
  linarith

/-- The hyperbolic sine is at least the identity on the positive ray. -/
private theorem le_sinh_of_nonneg (t : ℝ) (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  simpa only [one_mul, sub_zero, Real.sinh_zero] using
    (mul_sub_le_image_sub_of_le_deriv Real.differentiable_sinh (C := 1)
      (fun z => (Real.hasDerivAt_sinh z).deriv ▸ Real.one_le_cosh z) ht)

/-- The unshifted square-root argument grows linearly away from its zero. -/
private theorem abs_sub_cosh_ge_linear {x t : ℝ} (hx : 1 < x) (ht : 0 ≤ t) :
    Real.sinh (Real.arcosh x / 2) * |t - Real.arcosh x| ≤ |x - Real.cosh t| := by
  let η := Real.arcosh x
  let u := (t + η) / 2
  let v := (t - η) / 2
  have hη : 0 < η := Real.arcosh_pos hx
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv : |t - η| = 2 * |v| := by
    rw [show t - η = 2 * v by dsimp only [v]; ring, abs_mul, abs_of_nonneg (by norm_num)]
  have he : Real.cosh t - Real.cosh η = 2 * Real.sinh u * Real.sinh v := by
    have hu1 : u + v = t := by dsimp only [u, v]; ring
    have hu2 : u - v = η := by dsimp only [u, v]; ring
    rw [← hu1, ← hu2, Real.cosh_add, Real.cosh_sub]
    ring
  have hηu : Real.sinh (η / 2) ≤ Real.sinh u := Real.sinh_le_sinh.mpr (by
    dsimp only [u]; linarith)
  have hvS : |v| ≤ |Real.sinh v| := by
    by_cases h : 0 ≤ v
    · simpa only [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        using le_sinh_of_nonneg v h
    · rw [abs_of_nonpos (le_of_not_ge h), abs_of_nonpos (Real.sinh_nonpos_iff.mpr (le_of_not_ge h))]
      simpa only [Real.sinh_neg] using le_sinh_of_nonneg (-v) (by linarith)
  change Real.sinh (η / 2) * |t - η| ≤ |x - Real.cosh t|
  rw [← Real.cosh_arcosh hx.le]
  change Real.sinh (η / 2) * |t - η| ≤ |Real.cosh η - Real.cosh t|
  rw [abs_sub_comm (Real.cosh η), he, hv, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]
  calc
    _ = 2 * (Real.sinh (η / 2) * |v|) := by ring
    _ ≤ 2 * (Real.sinh u * |Real.sinh v|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hηu hvS (abs_nonneg _) (Real.sinh_nonneg_iff.mpr hu))
        (by norm_num)
    _ = _ := by ring

/-- The norm of the principal square root is the square root of the norm. -/
private theorem norm_sqrt_mixed (w : ℂ) : ‖sqrt w‖ = Real.sqrt ‖w‖ := by
  rw [Complex.sqrt, ← ofReal_ofNat, ← ofReal_inv, norm_cpow_real, Real.sqrt_eq_rpow]
  norm_num

/-- The shifted kernel is bounded by the unshifted singular denominator. -/
private theorem norm_mixedContourKernel_le {x : ℝ} (hx : 1 < x) (r : ℂ) {u v : ℝ}
    (hv : v ∈ Icc (-π) 0) (hn : 0 < |x - Real.cosh u|) :
    ‖mixedContourKernel x r ((u : ℂ) + (v : ℂ) * I)‖ ≤
      Real.exp (π * |r.im|) * Real.exp (-r.re * u) / Real.sqrt |x - Real.cosh u| := by
  have hπ := Real.pi_pos
  have hvabs : |v| ≤ π := abs_le.mpr ⟨hv.1, hv.2.trans hπ.le⟩
  have hnum : (-r * ((u : ℂ) + (v : ℂ) * I)).re ≤ π * |r.im| + -r.re * u := by
    have hre : ((u : ℂ) + (v : ℂ) * I).re = u := by simp
    have him : ((u : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [neg_mul, neg_re, mul_re, hre, him]
    have h := (le_abs_self (r.im * v)).trans (by
      simpa only [abs_mul, mul_comm] using
        (mul_le_mul_of_nonneg_left hvabs (abs_nonneg r.im)))
    linarith
  rw [mixedContourKernel, norm_div, norm_exp, norm_sqrt_mixed, ← Real.exp_add]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr hn)
    (Real.sqrt_le_sqrt (abs_sub_cosh_le_norm_mixed_shift hx u v)) |>.trans
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hnum) (Real.sqrt_nonneg _))

/-- The contour kernel is holomorphic where its argument avoids the cut. -/
private theorem differentiableAt_mixedContourKernel {x : ℝ} (r : ℂ) {w : ℂ}
    (hw : (x : ℂ) - cosh w ∈ slitPlane) :
    DifferentiableAt ℂ (mixedContourKernel x r) w := by
  have hs : sqrt ((x : ℂ) - cosh w) ≠ 0 := by
    rw [sqrt_eq_exp (slitPlane_ne_zero hw)]
    exact exp_ne_zero _
  unfold mixedContourKernel Complex.sqrt
  fun_prop (disch := assumption)

/-- Cauchy–Goursat relates the four sides of a horizontal strip rectangle. -/
private theorem mixed_rectangle_eq {x T δ : ℝ} (hx : 1 < x) (hT : 0 ≤ T)
    (hδ : δ ∈ Ico (-π) 0) (r : ℂ) :
    (∫ u in (0 : ℝ)..T, mixedContourKernel x r ((u : ℂ) + (δ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..T, mixedContourKernel x r ((u : ℂ) + (-π : ℝ) * I)) +
      I * (∫ v in (-π : ℝ)..δ, mixedContourKernel x r ((T : ℂ) + (v : ℂ) * I)) -
      I * (∫ v in (-π : ℝ)..δ, mixedContourKernel x r ((v : ℂ) * I)) := by
  let a : ℂ := (- (π : ℂ)) * I
  let b : ℂ := (T : ℂ) + (δ : ℂ) * I
  have haR : a.re = 0 := by simp [a]
  have haI : a.im = -π := by simp [a]
  have hbR : b.re = T := by simp [b]
  have hbI : b.im = δ := by simp [b]
  have hD : DifferentiableOn ℂ (mixedContourKernel x r)
      (uIcc a.re b.re ×ℂ uIcc a.im b.im) := by
    rw [haR, haI, hbR, hbI, uIcc_of_le hT, uIcc_of_le hδ.1]
    intro w hw
    have he : (x : ℂ) - cosh w ∈ slitPlane := by
      conv in cosh w => rw [← re_add_im w]
      exact mixed_shift_mem_slitPlane hx hw.1.1 ⟨hw.2.1, hw.2.2.trans_lt hδ.2⟩
    exact (differentiableAt_mixedContourKernel r he).differentiableWithinAt
  have H := integral_boundary_rect_eq_zero_of_differentiableOn (mixedContourKernel x r) a b hD
  simp only [haR, haI, hbR, hbI, ofReal_zero, zero_add, smul_eq_mul] at H
  linear_combination -H

/-- The boundary extension uses the square root from the upper half-plane. -/
private def mixedContourKernelUpper (x : ℝ) (r w : ℂ) : ℂ :=
  exp (-r * w) / sqrtFromUpper (x - cosh w)

/-- The boundary extension agrees with the contour kernel in the strip. -/
private theorem mixedContourKernelUpper_eq (x : ℝ) (r : ℂ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : v ∈ Icc (-π) 0) :
    mixedContourKernelUpper x r ((u : ℂ) + (v : ℂ) * I) =
      mixedContourKernel x r ((u : ℂ) + (v : ℂ) * I) := by
  rw [mixedContourKernelUpper, mixedContourKernel, sqrtFromUpper_eq (mixed_shift_im_nonneg x hu hv)]

/-- The boundary extension is continuous away from its zero denominator. -/
private theorem continuousAt_mixedContourKernelUpper (x : ℝ) (r : ℂ) {w : ℂ}
    (hw : sqrtFromUpper ((x : ℂ) - cosh w) ≠ 0) :
    ContinuousAt (mixedContourKernelUpper x r) w := by
  unfold mixedContourKernelUpper
  have hc : Continuous (fun z : ℂ => (x : ℂ) - cosh z) := by fun_prop
  exact (by fun_prop : ContinuousAt (fun z : ℂ => exp (-r * z)) w).div
    (continuous_sqrtFromUpper.comp hc).continuousAt hw

/-- Only the hyperbolic endpoint gives a zero denominator on the positive ray. -/
private theorem abs_sub_cosh_pos_of_ne_arcosh {x u : ℝ} (hx : 1 < x) (hu : 0 ≤ u)
    (hne : u ≠ Real.arcosh x) : 0 < |x - Real.cosh u| :=
  (mul_pos (Real.sinh_pos_iff.mpr (half_pos (Real.arcosh_pos hx)))
    (abs_pos.mpr (sub_ne_zero.mpr hne))).trans_le (abs_sub_cosh_ge_linear hx hu)

/-- A translated integrable inverse square root bounds the horizontal edges. -/
private theorem norm_mixedContourKernel_le_majorant {x T : ℝ} (hx : 1 < x) (r : ℂ)
    {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc (-π) 0) (hne : u ≠ Real.arcosh x) :
    ‖mixedContourKernel x r ((u : ℂ) + (v : ℂ) * I)‖ ≤
      (Real.exp (π * |r.im|) * Real.exp (|r.re| * T) /
        Real.sqrt (Real.sinh (Real.arcosh x / 2))) / Real.sqrt |u - Real.arcosh x| := by
  have hn := abs_sub_cosh_pos_of_ne_arcosh hx hu.1 hne
  have hexp : Real.exp (-r.re * u) ≤ Real.exp (|r.re| * T) := by
    refine Real.exp_le_exp.mpr ?_
    exact (mul_le_mul_of_nonneg_right (neg_le_abs r.re) hu.1).trans
      (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
  have hs : 0 < Real.sinh (Real.arcosh x / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (Real.arcosh_pos hx))
  refine (norm_mixedContourKernel_le hx r hv hn).trans ?_
  calc
    _ ≤ Real.exp (π * |r.im|) * Real.exp (|r.re| * T) / Real.sqrt |x - Real.cosh u| :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)
        (Real.sqrt_nonneg _)
    _ ≤ Real.exp (π * |r.im|) * Real.exp (|r.re| * T) /
        Real.sqrt (Real.sinh (Real.arcosh x / 2) * |u - Real.arcosh x|) :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr (mul_pos hs (abs_pos.mpr (sub_ne_zero.mpr hne))))
        (Real.sqrt_le_sqrt (abs_sub_cosh_ge_linear hx hu.1))
    _ = _ := by rw [Real.sqrt_mul hs.le, div_div]

/-- The inverse square root of an absolute distance is locally integrable. -/
private theorem intervalIntegrable_inv_sqrt_abs_sub (a b c : ℝ) :
    IntervalIntegrable (fun t => (Real.sqrt |t - c|)⁻¹) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_cpow' (a := a - c) (b := b - c)
    (r := ((-(1 / 2) : ℝ) : ℂ)) (by norm_num)).norm
  have h' := (h.comp_sub_right c)
  rw [sub_add_cancel, sub_add_cancel] at h'
  convert h' using 1
  funext t
  rw [norm_cpow_real, norm_real, Real.norm_eq_abs, Real.sqrt_eq_rpow, Real.rpow_neg (abs_nonneg _)]

/-- Approach the real axis from the lower strip. -/
private theorem eventually_mem_mixed_lower :
    ∀ᶠ v : ℝ in 𝓝[<] 0, v ∈ Ico (-π) 0 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ici_mem_nhds (neg_neg_of_pos Real.pi_pos))] with v hv hlow
  exact ⟨hlow, hv⟩

/-- Dominated convergence gives the real boundary integral from below. -/
private theorem tendsto_mixed_horizontal {x T : ℝ} (hx : 1 < x) (hT : 0 ≤ T) (r : ℂ) :
    Tendsto (fun v : ℝ => ∫ u in (0 : ℝ)..T, mixedContourKernel x r ((u : ℂ) + (v : ℂ) * I))
      (𝓝[<] 0) (𝓝 (∫ u in (0 : ℝ)..T, mixedContourKernelUpper x r u)) := by
  let C := Real.exp (π * |r.im|) * Real.exp (|r.re| * T) /
    Real.sqrt (Real.sinh (Real.arcosh x / 2))
  have hη : ∀ᵐ u : ℝ ∂volume, u ≠ Real.arcosh x := by simp [ae_iff]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun u => C / Real.sqrt |u - Real.arcosh x|) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_mem_mixed_lower] with v hv
    have hc : ContinuousOn (fun u : ℝ => mixedContourKernel x r ((u : ℂ) + (v : ℂ) * I))
        (Icc 0 T) :=
      fun u hu => ((differentiableAt_mixedContourKernel r
        (mixed_shift_mem_slitPlane hx hu.1 hv)).continuousAt.comp'
        (f := fun u : ℝ => (u : ℂ) + (v : ℂ) * I) (x := u) (by fun_prop)).continuousWithinAt
    rw [uIoc_of_le hT]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [eventually_mem_mixed_lower] with v hv
    filter_upwards [hη] with u hu hmem
    rw [uIoc_of_le hT] at hmem
    exact norm_mixedContourKernel_le_majorant hx r (Ioc_subset_Icc_self hmem)
      ⟨hv.1, hv.2.le⟩ hu
  · simpa only [div_eq_mul_inv] using
      (intervalIntegrable_inv_sqrt_abs_sub 0 T (Real.arcosh x)).const_mul C
  · filter_upwards [hη] with u hu hmem
    rw [uIoc_of_le hT] at hmem
    have hn := abs_sub_cosh_pos_of_ne_arcosh hx hmem.1.le hu
    have hne : (x : ℂ) - cosh (u : ℂ) ≠ 0 := by
      rw [← ofReal_cosh, ← ofReal_sub, ofReal_ne_zero]
      exact abs_pos.mp hn
    have hs : sqrtFromUpper ((x : ℂ) - cosh (u : ℂ)) ≠ 0 := by
      rw [sqrtFromUpper_eq (by simp), sqrt_eq_exp hne]
      exact exp_ne_zero _
    have ht : Tendsto (fun v : ℝ => (u : ℂ) + (v : ℂ) * I) (𝓝[<] 0) (𝓝 (u : ℂ)) := by
      simpa only [ofReal_zero, zero_mul, add_zero] using
        (show ContinuousAt (fun v : ℝ => (u : ℂ) + (v : ℂ) * I) 0 by fun_prop).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ((continuousAt_mixedContourKernelUpper x r hs).tendsto.comp ht).congr' ?_
    filter_upwards [eventually_mem_mixed_lower] with v hv
    exact mixedContourKernelUpper_eq x r hmem.1.le ⟨hv.1, hv.2.le⟩

/-- A vertical side away from the hyperbolic endpoint has no singularity. -/
private theorem mixed_vertical_denominator_ne {x u v : ℝ} (hx : 1 < x) (hu : 0 ≤ u)
    (hu' : u ≠ Real.arcosh x) (hv : v ∈ Icc (-π) 0) :
    sqrtFromUpper ((x : ℂ) - cosh ((u : ℂ) + (v : ℂ) * I)) ≠ 0 := by
  have hn := (abs_sub_cosh_pos_of_ne_arcosh hx hu hu').trans_le
    (abs_sub_cosh_le_norm_mixed_shift hx u v)
  rw [sqrtFromUpper_eq (mixed_shift_im_nonneg x hu hv), sqrt_eq_exp (norm_pos_iff.mp hn)]
  exact exp_ne_zero _

/-- Continuity gives the limiting integral on each vertical edge. -/
private theorem tendsto_mixed_vertical {x u : ℝ} (hx : 1 < x) (hu : 0 ≤ u)
    (hu' : u ≠ Real.arcosh x) (r : ℂ) :
    Tendsto (fun v : ℝ => ∫ y in (-π : ℝ)..v, mixedContourKernel x r ((u : ℂ) + (y : ℂ) * I))
      (𝓝[<] 0) (𝓝 (∫ y in (-π : ℝ)..0, mixedContourKernelUpper x r ((u : ℂ) + (y : ℂ) * I))) := by
  have hπ : (-π : ℝ) ≤ 0 := (neg_nonpos.mpr Real.pi_pos.le)
  let F (y : ℝ) := mixedContourKernelUpper x r ((u : ℂ) + (y : ℂ) * I)
  have hc : ContinuousOn F (Icc (-π) 0) := by
    intro y hy
    exact ((continuousAt_mixedContourKernelUpper x r
      (mixed_vertical_denominator_ne hx hu hu' hy)).comp'
      (f := fun y : ℝ => (u : ℂ) + (y : ℂ) * I) (x := y) (by fun_prop)).continuousWithinAt
  have hI := intervalIntegral.continuousOn_primitive_interval'
    (hc.intervalIntegrable_of_Icc (μ := volume) hπ) left_mem_uIcc
  rw [uIcc_of_le hπ] at hI
  have hN : 𝓝[<] (0 : ℝ) ≤ 𝓝[Icc (-π) 0] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact eventually_mem_mixed_lower.mono fun _ hv => ⟨hv.1, hv.2.le⟩
  refine ((hI 0 ⟨hπ, le_rfl⟩).tendsto.mono_left hN).congr' ?_
  filter_upwards [eventually_mem_mixed_lower] with v hv
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hv.1] at hy
  exact mixedContourKernelUpper_eq x r hu ⟨hy.1, hy.2.trans hv.2.le⟩

/-- The rectangular identity includes its limiting real boundary. -/
private theorem mixed_rectangle_boundary {x T : ℝ} (hx : 1 < x) (hT : Real.arcosh x < T)
    (r : ℂ) :
    (∫ u in (0 : ℝ)..T, mixedContourKernelUpper x r (u : ℂ)) =
      (∫ u in (0 : ℝ)..T, mixedContourKernel x r ((u : ℂ) + (-π : ℝ) * I)) +
      I * (∫ v in (-π : ℝ)..0, mixedContourKernelUpper x r ((T : ℂ) + (v : ℂ) * I)) -
      I * (∫ v in (-π : ℝ)..0, mixedContourKernelUpper x r ((v : ℂ) * I)) := by
  have hη := Real.arcosh_pos hx
  have hT0 := hη.le.trans hT.le
  have hR := tendsto_mixed_vertical hx hT0 hT.ne' r
  have hL := tendsto_mixed_vertical hx (le_rfl : (0 : ℝ) ≤ 0) hη.ne r
  simp only [ofReal_zero, zero_add] at hL
  refine tendsto_nhds_unique (tendsto_mixed_horizontal hx hT0 r) ?_
  refine ((tendsto_const_nhds.add (hR.const_mul I)).sub (hL.const_mul I)).congr' ?_
  filter_upwards [eventually_mem_mixed_lower] with v hv
  exact (mixed_rectangle_eq hx hT0 hv r).symm

/-- An exponential lower bound gives a square-root lower bound. -/
private theorem exp_half_div_two_le_sqrt {d u : ℝ} (h : Real.exp u / 4 ≤ d) :
    Real.exp (u / 2) / 2 ≤ Real.sqrt d := by
  have h1 : Real.sqrt (Real.exp u / 4) = Real.exp (u / 2) / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow, sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring]
    norm_num
  rw [← h1]
  exact Real.sqrt_le_sqrt h

/-- Division by the square-root exponential combines the decay rates. -/
private theorem exp_div_exp_half (a t : ℝ) :
    Real.exp (-a * t) / (Real.exp (t / 2) / 2) =
      2 * Real.exp (-(a + 1 / 2) * t) := by
  rw [div_div_eq_mul_div, mul_comm (Real.exp (-a * t)) 2, mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

/-- The right side of the rectangle tends to zero as its real part grows. -/
private theorem tendsto_mixed_right {x : ℝ} (hx : 1 < x) {r : ℂ} (hr : -(1 / 2 : ℝ) < r.re) :
    Tendsto (fun u : ℝ =>
      ∫ v in (-π : ℝ)..0, mixedContourKernelUpper x r ((u : ℂ) + (v : ℂ) * I))
      atTop (𝓝 0) := by
  let c := -(r.re + 1 / 2)
  have hc : c < 0 := by dsimp only [c]; linarith
  have h0 : Tendsto (fun u : ℝ => (Real.exp (π * |r.im|) * 2 * π) * Real.exp (c * u))
      atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
    simpa only [mul_zero, Function.comp_def, id_eq] using
      H.const_mul (Real.exp (π * |r.im|) * 2 * π)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (0 : ℝ), Real.tendsto_exp_atTop.eventually_ge_atTop (4 * x)]
    with u hu heu
  have hE : Real.exp u / 4 ≤ Real.cosh u - x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-u)]
  have h1 : Real.cosh u - x > 0 := (by positivity : 0 < Real.exp u / 4).trans_le hE
  have h2 : |x - Real.cosh u| = Real.cosh u - x := by
    rw [abs_of_neg (by linarith)]
    ring
  have hbound (v : ℝ) (hv : v ∈ uIoc (-π) 0) :
      ‖mixedContourKernelUpper x r ((u : ℂ) + (v : ℂ) * I)‖ ≤
        Real.exp (π * |r.im|) * 2 * Real.exp (c * u) := by
    rw [uIoc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at hv
    have hv' := Ioc_subset_Icc_self hv
    rw [mixedContourKernelUpper_eq x r hu hv']
    refine (norm_mixedContourKernel_le hx r hv' (by rwa [h2])).trans ?_
    have hb := div_le_div_of_nonneg_left (Real.exp_pos (-r.re * u)).le
      (by positivity : 0 < Real.exp (u / 2) / 2) (exp_half_div_two_le_sqrt hE)
    calc
      _ = Real.exp (π * |r.im|) * (Real.exp (-r.re * u) / Real.sqrt (Real.cosh u - x)) := by
        rw [h2, mul_div_assoc]
      _ ≤ Real.exp (π * |r.im|) * (Real.exp (-r.re * u) / (Real.exp (u / 2) / 2)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := by rw [exp_div_exp_half, ← mul_assoc]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_neg_eq_add, zero_add, abs_of_nonneg Real.pi_pos.le] at H
  exact H.trans_eq (by ring)

/-- The real hyperbolic kernel after its positive square-root normalization. -/
private def mixedMehlerKernel (x : ℝ) (r : ℂ) (t : ℝ) : ℂ :=
  exp (-r * t) / (Real.sqrt (Real.cosh t - x) : ℂ)

/-- The real infinite-tail kernel from the lower horizontal edge. -/
private def mixedTailKernel (x : ℝ) (r : ℂ) (t : ℝ) : ℂ :=
  exp (-r * t) / (Real.sqrt (x + Real.cosh t) : ℂ)

/-- The exponential kernel from the vertical edge on the imaginary axis. -/
private def mixedCircleKernel (x : ℝ) (r : ℂ) (t : ℝ) : ℂ :=
  exp (I * r * t) / (Real.sqrt (x - Real.cos t) : ℂ)

/-- A nonnegative real argument has its real square root. -/
private theorem sqrt_ofReal_of_nonneg_mixed {a : ℝ} (ha : 0 ≤ a) :
    sqrt (a : ℂ) = (Real.sqrt a : ℂ) := by
  simpa only [ofReal_re] using
    (Complex.sqrt_of_nonneg (show (0 : ℂ) ≤ (a : ℂ) by exact_mod_cast ha))

/-- The lower edge gives the tail kernel with its exponential phase. -/
private theorem mixed_lower_edge {x : ℝ} (hx : 1 < x) (r : ℂ) (t : ℝ) :
    mixedContourKernel x r ((t : ℂ) + (-π : ℝ) * I) = exp (I * r * π) * mixedTailKernel x r t := by
  have ha : 0 ≤ x + Real.cosh t := by linarith [Real.cosh_pos t]
  have hc : cosh ((t : ℂ) + (-π : ℝ) * I) = -(Real.cosh t : ℂ) := by
    rw [cosh_ofReal_add_mul_I]
    norm_num
  have hb : (x : ℂ) - -(Real.cosh t : ℂ) = ((x + Real.cosh t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mixedContourKernel, hc, hb, sqrt_ofReal_of_nonneg_mixed ha, mixedTailKernel,
    ← mul_div_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- Reflection of the imaginary parameter gives the circular kernel. -/
private theorem mixed_left_edge {x : ℝ} (hx : 1 < x) (r : ℂ) (t : ℝ) (ht : t ∈ Icc (-π) 0) :
    mixedContourKernelUpper x r ((t : ℂ) * I) = mixedCircleKernel x r (-t) := by
  have ha : 0 ≤ x - Real.cos t := by linarith [Real.cos_le_one t]
  have he := mixedContourKernelUpper_eq x r (u := 0) le_rfl ht
  simp only [ofReal_zero, zero_add] at he
  rw [he, mixedContourKernel, cosh_mul_I, ← ofReal_cos, ← ofReal_sub,
    sqrt_ofReal_of_nonneg_mixed ha, mixedCircleKernel, Real.cos_neg, ofReal_neg]
  congr 2
  ring

/-- Beyond the hyperbolic endpoint its reciprocal square root contributes the factor `-I`. -/
private theorem mixed_real_edge_after {x t : ℝ} (hx : 1 < x) (ht : Real.arcosh x ≤ t) (r : ℂ) :
    mixedContourKernelUpper x r (t : ℂ) = -I * mixedMehlerKernel x r t := by
  have ht0 : 0 ≤ t := (Real.arcosh_pos hx).le.trans ht
  have ha : 0 ≤ Real.cosh t - x := by
    rw [← Real.cosh_arcosh hx.le]
    exact sub_nonneg.mpr (Real.cosh_strictMonoOn.monotoneOn (Real.arcosh_pos hx).le ht0 ht)
  have he := mixedContourKernelUpper_eq x r ht0
    (v := 0) (right_mem_Icc.mpr (neg_nonpos.mpr Real.pi_pos.le))
  simp only [ofReal_zero, zero_mul, add_zero] at he
  rw [he, mixedContourKernel, mixedMehlerKernel, ← ofReal_cosh,
    show (x : ℂ) - (Real.cosh t : ℂ) = -((Real.cosh t - x : ℝ) : ℂ) by push_cast; ring]
  have hnonneg : (0 : ℂ) ≤ (Real.cosh t - x : ℝ) := by exact_mod_cast ha
  rw [sqrt_neg_of_nonneg hnonneg, sqrt_ofReal_of_nonneg_mixed ha]
  simp only [div_eq_mul_inv, mul_inv, inv_I]
  ring

/-- Before the hyperbolic endpoint the denominator is a real square root. -/
private theorem mixed_real_edge_before {x t : ℝ} (hx : 1 < x) (ht : t ∈ Icc 0 (Real.arcosh x))
    (r : ℂ) :
    mixedContourKernelUpper x r (t : ℂ) =
      exp (-r * t) / (Real.sqrt (x - Real.cosh t) : ℂ) := by
  have he := mixedContourKernelUpper_eq x r ht.1
    (v := 0) (right_mem_Icc.mpr (neg_nonpos.mpr Real.pi_pos.le))
  simp only [ofReal_zero, zero_mul, add_zero] at he
  have ha : 0 ≤ x - Real.cosh t := by
    rw [← Real.cosh_arcosh hx.le]
    exact sub_nonneg.mpr (Real.cosh_strictMonoOn.monotoneOn ht.1 (Real.arcosh_pos hx).le ht.2)
  rw [he, mixedContourKernel, ← ofReal_cosh, ← ofReal_sub, sqrt_ofReal_of_nonneg_mixed ha]

/-- The circular kernel is continuous on the real axis. -/
private theorem continuous_mixedCircleKernel {x : ℝ} (hx : 1 < x) (r : ℂ) :
    Continuous (mixedCircleKernel x r) := by
  unfold mixedCircleKernel
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [Real.cos_le_one t])).ne'

set_option maxHeartbeats 500000 in
/-- The tail kernel decays exponentially for `Re r > -1/2`. -/
private theorem integrableOn_mixedTailKernel {x : ℝ} (hx : 1 < x) {r : ℂ}
    (hr : -(1 / 2 : ℝ) < r.re) : IntegrableOn (mixedTailKernel x r) (Ioi 0) := by
  let c := -(r.re + 1 / 2)
  have hc : c < 0 := by dsimp only [c]; linarith
  have hpos (t : ℝ) : 0 < x + Real.cosh t := by linarith [Real.cosh_pos t]
  have hC : Continuous (mixedTailKernel x r) := by
    unfold mixedTailKernel
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun t => ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos t)).ne'
  refine ((integrableOn_exp_mul_Ioi hc 0).const_mul 2).mono' hC.aestronglyMeasurable ?_
  filter_upwards with t
  have hE : Real.exp t / 4 ≤ x + Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos t, Real.exp_pos (-t)]
  rw [mixedTailKernel, norm_div, norm_exp, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (-r.re * t) / (Real.exp (t / 2) / 2) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (exp_half_div_two_le_sqrt hE)
    _ = _ := exp_div_exp_half r.re t

/-- The real boundary singularity is integrable. -/
private theorem intervalIntegrable_mixedContourKernelUpper_real {x T : ℝ}
    (hx : 1 < x) (hT : 0 ≤ T) (r : ℂ) :
    IntervalIntegrable (fun t : ℝ => mixedContourKernelUpper x r (t : ℂ)) volume 0 T := by
  let C := Real.exp (π * |r.im|) * Real.exp (|r.re| * T) /
    Real.sqrt (Real.sinh (Real.arcosh x / 2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM : IntegrableOn (fun u : ℝ => C / Real.sqrt |u - Real.arcosh x|) (Ioc 0 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    simpa only [div_eq_mul_inv] using
      (intervalIntegrable_inv_sqrt_abs_sub 0 T (Real.arcosh x)).const_mul C
  have hm : Measurable (fun t : ℝ => mixedContourKernelUpper x r (t : ℂ)) := by
    unfold mixedContourKernelUpper
    exact (by fun_prop : Continuous (fun t : ℝ => exp (-r * (t : ℂ)))).measurable.div
      (continuous_sqrtFromUpper.comp (by fun_prop)).measurable
  refine hM.mono' hm.aestronglyMeasurable ?_
  have hη : ∀ᵐ u : ℝ ∂volume, u ≠ Real.arcosh x := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hη] with t ht ht'
  have hv : (0 : ℝ) ∈ Icc (-π) 0 := ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩
  have hEq := mixedContourKernelUpper_eq x r ht.1.le hv
  simp only [ofReal_zero, zero_mul, add_zero] at hEq
  rw [hEq]
  simpa only [ofReal_zero, zero_mul, add_zero] using
    norm_mixedContourKernel_le_majorant hx r (Ioc_subset_Icc_self ht) hv ht'

/-- The real boundary has a finite segment and a convergent hyperbolic tail. -/
private theorem tendsto_integral_mixed_real_edge {x : ℝ} (hx : 1 < x) (r : ℂ)
    (hMehler : IntegrableOn (mixedMehlerKernel x r) (Ioi (Real.arcosh x))) :
    Tendsto (fun u : ℝ => ∫ t in (0 : ℝ)..u, mixedContourKernelUpper x r (t : ℂ)) atTop
      (𝓝 ((∫ t in (0 : ℝ)..Real.arcosh x, mixedContourKernelUpper x r (t : ℂ)) -
        I * ∫ t in Ioi (Real.arcosh x), mixedMehlerKernel x r t)) := by
  let η := Real.arcosh x
  let f (t : ℝ) := mixedContourKernelUpper x r (t : ℂ)
  have hη := Real.arcosh_pos hx
  have hlim := intervalIntegral_tendsto_integral_Ioi η hMehler tendsto_id
  refine (tendsto_const_nhds.sub (hlim.const_mul I)).congr' ?_
  filter_upwards [eventually_ge_atTop η] with T hT
  have h0 := intervalIntegrable_mixedContourKernelUpper_real hx hη.le r
  have hT0 := intervalIntegrable_mixedContourKernelUpper_real hx (hη.le.trans hT) r
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 (h0.symm.trans hT0)]
  have he : (∫ t in η..T, f t) = -I * ∫ t in η..T, mixedMehlerKernel x r t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => mixed_real_edge_after hx ?_ r
    rw [uIcc_of_le hT] at ht
    exact ht.1
  change _ = _ + ∫ t in η..T, f t
  rw [he]
  simp only [id_eq, neg_mul, sub_eq_add_neg]

/-- Moving the rectangle to infinity gives the contour shift. -/
private theorem mixed_contour_shift {x : ℝ} (hx : 1 < x) {r : ℂ}
    (hr : -(1 / 2 : ℝ) < r.re)
    (hMehler : IntegrableOn (mixedMehlerKernel x r) (Ioi (Real.arcosh x))) :
    (∫ t in (0 : ℝ)..Real.arcosh x, mixedContourKernelUpper x r (t : ℂ)) -
      I * (∫ t in Ioi (Real.arcosh x), mixedMehlerKernel x r t) =
      exp (I * r * π) * (∫ t in Ioi (0 : ℝ), mixedTailKernel x r t) -
        I * (∫ t in (0 : ℝ)..π, mixedCircleKernel x r t) := by
  have hR := tendsto_mixed_right hx hr
  have hL : (∫ y in (-π : ℝ)..0, mixedContourKernelUpper x r ((y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..π, mixedCircleKernel x r y := by
    calc
      _ = ∫ y in (-π : ℝ)..0, mixedCircleKernel x r (-y) := by
        refine intervalIntegral.integral_congr fun y hy => mixed_left_edge hx r y ?_
        rwa [uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at hy
      _ = _ := by rw [intervalIntegral.integral_comp_neg, neg_zero, neg_neg]
  have hB := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_mixedTailKernel hx hr) tendsto_id
  have hlim := ((hB.const_mul (exp (I * r * π))).add (hR.const_mul I)).sub
    (tendsto_const_nhds (x := I * (∫ t in (0 : ℝ)..π, mixedCircleKernel x r t)))
  apply tendsto_nhds_unique (tendsto_integral_mixed_real_edge hx r hMehler)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.arcosh x)] with T hT
  have hbot : (∫ u in (0 : ℝ)..T, mixedContourKernel x r ((u : ℂ) + (-π : ℝ) * I)) =
      exp (I * r * π) * ∫ u in (0 : ℝ)..T, mixedTailKernel x r u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => mixed_lower_edge hx r u
  rw [mixed_rectangle_boundary hx hT r, hL, hbot, id_eq]

/-- The real hyperbolic kernel integrates to the scaled Legendre Q function. -/
private theorem mixedMehlerIntegral_eq {x : ℝ} (hx : 1 < x) (ν : ℂ) (hν : -1 < ν.re) :
    IntegrableOn (mixedMehlerKernel x (ν + 1 / 2)) (Ioi (Real.arcosh x)) ∧
      (∫ t in Ioi (Real.arcosh x), mixedMehlerKernel x (ν + 1 / 2) t) =
        (Real.sqrt 2 : ℂ) * associatedQ ν 0 x := by
  obtain ⟨hi, he⟩ := mehlerRepresentation_ofReal ν hν hx
  let f (t : ℝ) := exp (-(ν + 1 / 2) * t) / (Real.sqrt (2 * (Real.cosh t - x)) : ℂ)
  have hc : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpoint (t : ℝ) (ht : t ∈ Ioi (Real.arcosh x)) :
      (Real.sqrt 2 : ℂ) * f t = mixedMehlerKernel x (ν + 1 / 2) t := by
    have hc' : 0 < Real.cosh t - x := by
      rw [← Real.cosh_arcosh hx.le]
      exact sub_pos.mpr (Real.cosh_strictMonoOn (Real.arcosh_pos hx).le
        ((Real.arcosh_pos hx).le.trans (mem_Ioi.mp ht).le) ht)
    have hne : (Real.sqrt (Real.cosh t - x) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc').ne'
    unfold f mixedMehlerKernel
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_mul]
    field_simp [hc, hne]
  have hi' : IntegrableOn (fun t => (Real.sqrt 2 : ℂ) * f t) (Ioi (Real.arcosh x)) :=
    hi.const_mul _
  refine ⟨hi'.congr_fun hpoint measurableSet_Ioi, ?_⟩
  rw [he, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (hpoint t ht).symm

/-- The finite real segment conjugates with the degree. -/
private theorem conj_mixed_before {x : ℝ} (hx : 1 < x) (r : ℂ) :
    conj (∫ t in (0 : ℝ)..Real.arcosh x, mixedContourKernelUpper x (conj r) (t : ℂ)) =
      ∫ t in (0 : ℝ)..Real.arcosh x, mixedContourKernelUpper x r (t : ℂ) := by
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (Real.arcosh_pos hx).le] at ht
  rw [mixed_real_edge_before hx ht, mixed_real_edge_before hx ht]
  simp only [map_div₀, ← exp_conj, map_mul, map_neg, conj_conj, conj_ofReal]

/-- Conjugation supplies the opposite contour shift. -/
private theorem mixed_contour_shift_conj {x : ℝ} (hx : 1 < x) {r : ℂ}
    (hr : -(1 / 2 : ℝ) < r.re)
    (hMehler : IntegrableOn (mixedMehlerKernel x (conj r)) (Ioi (Real.arcosh x))) :
    (∫ t in (0 : ℝ)..Real.arcosh x, mixedContourKernelUpper x r (t : ℂ)) +
      I * (∫ t in Ioi (Real.arcosh x), mixedMehlerKernel x r t) =
      exp (-I * r * π) * (∫ t in Ioi (0 : ℝ), mixedTailKernel x r t) +
        I * (∫ t in (0 : ℝ)..π, mixedCircleKernel x (-r) t) := by
  have H := congrArg (conj : ℂ → ℂ) (mixed_contour_shift hx
    (r := conj r) (by simpa only [conj_re] using hr) hMehler)
  simp only [map_sub, map_mul, ← exp_conj, conj_I, conj_conj, conj_ofReal, neg_mul,
    sub_neg_eq_add, conj_mixed_before hx] at H
  rw [← integral_conj, ← integral_conj, ← intervalIntegral.intervalIntegral_conj] at H
  have hM : (fun t : ℝ => conj (mixedMehlerKernel x (conj r) t)) = mixedMehlerKernel x r := by
    funext t
    simp only [mixedMehlerKernel, map_div₀, ← exp_conj, map_mul, map_neg, conj_conj, conj_ofReal]
  have hB : (fun t : ℝ => conj (mixedTailKernel x (conj r) t)) = mixedTailKernel x r := by
    funext t
    simp only [mixedTailKernel, map_div₀, ← exp_conj, map_mul, map_neg, conj_conj, conj_ofReal]
  have hC : (fun t : ℝ => conj (mixedCircleKernel x (conj r) t)) = mixedCircleKernel x (-r) := by
    funext t
    simp only [mixedCircleKernel, map_div₀, ← exp_conj, map_mul, conj_I, conj_conj, conj_ofReal,
      neg_mul, mul_neg]
  simp only [hM, hB, hC, neg_mul] at H ⊢
  exact H

/-- The two circular kernels combine to the cosine integral. -/
private theorem mixed_circle_sum {x : ℝ} (hx : 1 < x) (r : ℂ) :
    (∫ t in (0 : ℝ)..π, mixedCircleKernel x r t) +
      (∫ t in (0 : ℝ)..π, mixedCircleKernel x (-r) t) =
      2 * ∫ t in (0 : ℝ)..π, cos (r * t) / (Real.sqrt (x - Real.cos t) : ℂ) := by
  rw [← intervalIntegral.integral_add ((continuous_mixedCircleKernel hx r).intervalIntegrable 0 π)
    ((continuous_mixedCircleKernel hx (-r)).intervalIntegrable 0 π),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mixedCircleKernel, mixedCircleKernel, Complex.cos,
    show I * r * (t : ℂ) = r * t * I by ring,
    show I * -r * (t : ℂ) = -(r * t) * I by ring]
  ring

/-- The difference of the two exponential phases is the sine factor. -/
private theorem exp_sub_exp_neg_I (r : ℂ) :
    exp (I * r * π) - exp (-I * r * π) = 2 * I * sin (π * r) := by
  rw [Complex.sin, show I * r * π = (π : ℂ) * r * I by ring,
    show -I * r * π = -((π : ℂ) * r) * I by ring]
  calc
    _ = (exp (-((π : ℂ) * r) * I) - exp ((π : ℂ) * r * I)) * I ^ 2 := by rw [I_sq]; ring
    _ = _ := by ring

/-- Subtracting the contour shifts isolates the hyperbolic integral. -/
private theorem mixedMehlerIntegral_eq_circle_sub_tail {x : ℝ} (hx : 1 < x)
    {r : ℂ} (hr : -(1 / 2 : ℝ) < r.re)
    (hMehler : IntegrableOn (mixedMehlerKernel x r) (Ioi (Real.arcosh x)))
    (hMehlerConj : IntegrableOn (mixedMehlerKernel x (conj r)) (Ioi (Real.arcosh x))) :
    (∫ t in Ioi (Real.arcosh x), mixedMehlerKernel x r t) =
      (∫ t in (0 : ℝ)..π, cos (r * t) / (Real.sqrt (x - Real.cos t) : ℂ)) -
        sin (π * r) * ∫ t in Ioi (0 : ℝ), mixedTailKernel x r t := by
  have h := mixed_contour_shift hx hr hMehler
  have hconj := mixed_contour_shift_conj hx hr hMehlerConj
  have hsum := mixed_circle_sum hx r
  have hsin := exp_sub_exp_neg_I r
  apply mul_left_cancel₀ (a := 2 * I) (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination hconj - h - (∫ t in Ioi (0 : ℝ), mixedTailKernel x r t) * hsin + I * hsum

/-- Kristensson, Example 6.1, (6.5), pp. 115–118: a finite/infinite real-integral
combination for Hobson's `Q_ν(z)`, with absolute convergence of its infinite tail. -/
theorem associatedQ_zero_order_eq_mixed_integrals {ν : ℂ} (hν : -1 < ν.re)
    {z : ℝ} (hz : 1 < z) :
    IntegrableOn (fun t : ℝ => exp (-(ν + 1 / 2) * t) /
      (Real.sqrt (z + Real.cosh t) : ℂ)) (Ioi 0) ∧
    associatedQ ν 0 z = (Real.sqrt 2 : ℂ)⁻¹ *
      ((∫ t : ℝ in 0..Real.pi, cos ((ν + 1 / 2) * t) /
        (Real.sqrt (z - Real.cos t) : ℂ)) - cos (Real.pi * ν) *
          ∫ t : ℝ in Ioi 0, exp (-(ν + 1 / 2) * t) /
            (Real.sqrt (z + Real.cosh t) : ℂ)) := by
  let r := ν + 1 / 2
  have hr : -(1 / 2 : ℝ) < r.re := by simp [r]; linarith
  obtain ⟨hi, he⟩ := mixedMehlerIntegral_eq hz ν hν
  have hi' : IntegrableOn (mixedMehlerKernel z (conj r)) (Ioi (Real.arcosh z)) := by
    simpa only [r, map_add, map_div₀, map_one, map_ofNat] using
      (mixedMehlerIntegral_eq hz (conj ν) (by simpa only [conj_re] using hν)).1
  refine ⟨integrableOn_mixedTailKernel hz hr, ?_⟩
  have H := mixedMehlerIntegral_eq_circle_sub_tail hz hr hi hi'
  rw [he] at H
  have hπ : sin (π * r) = cos (π * ν) := by
    rw [show (π : ℂ) * r = π * ν + π / 2 by dsimp only [r]; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, mul_zero, mul_one, zero_add]
  rw [hπ] at H
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr H

/-- The finite cosine integral is holomorphic on the principal domain. -/
private theorem mixed_circle_complex_analysis (r : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    IntervalIntegrable (fun t : ℝ => cos (r * t) / sqrt (z - Real.cos t)) volume 0 π ∧
      AnalyticOnNhd ℂ (fun w : ℂ => ∫ t : ℝ in 0..π, cos (r * t) / sqrt (w - Real.cos t))
        {w : ℂ | w - 1 ∈ slitPlane} := by
  let a (t : ℝ) := 1 - Real.cos t
  let g (t : ℝ) := cos (r * t)
  let s : ℂ := -(2⁻¹ : ℂ)
  have ha : Continuous a := by dsimp only [a]; fun_prop
  have hag (t : ℝ) : 0 ≤ a t := sub_nonneg.mpr (Real.cos_le_one t)
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hb : Continuous (fun t : ℝ => 1 + a t) := continuous_const.add ha
  have hi : IntegrableOn (fun t => ‖g t‖ * (1 + a t) ^ s.re) (Ioc 0 π) := by
    have hpower := hb.rpow_const (p := s.re) (fun t => Or.inl (by linarith [hag t]))
    have H := (hg.norm.mul hpower).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := 0) (b := π))
    exact H.mono_set Ioc_subset_Icc_self
  have hEq (w : ℂ) (t : ℝ) : g t * ((a t : ℂ) + (w - 1)) ^ s =
      cos (r * t) / sqrt (w - Real.cos t) := by
    have h := show ((a t : ℂ) + (w - 1)) = w - Real.cos t by dsimp only [a]; push_cast; ring
    rw [h, Complex.sqrt, div_eq_mul_inv, ← cpow_neg]
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    exact (integrable_mul_shifted_cpow ha hg hag hz hi).congr (Eventually.of_forall (hEq z))
  · intro w hw
    have hA := analyticOnNhd_integral_mul_shifted_cpow ha hg hag hi (w - 1) hw
    have h := hA.comp (f := fun v : ℂ => v - 1) (x := w) (by fun_prop)
    have heq : (fun v : ℂ => ∫ t : ℝ in 0..π, cos (r * t) / sqrt (v - Real.cos t)) =
        fun v : ℂ => ∫ t in Ioc (0 : ℝ) π, g t * ((a t : ℂ) + (v - 1)) ^ s := by
      funext v
      rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ => (hEq v t).symm
    rw [heq]
    exact h

/-- The tail integral is holomorphic on the principal domain. -/
private theorem mixed_tail_complex_analysis {r : ℂ} (hr : -(1 / 2 : ℝ) < r.re)
    {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => exp (-r * t) / sqrt (z + Real.cosh t)) (Ioi 0) ∧
      AnalyticOnNhd ℂ (fun w : ℂ => ∫ t in Ioi (0 : ℝ), exp (-r * t) / sqrt (w + Real.cosh t))
        {w : ℂ | w - 1 ∈ slitPlane} := by
  let a (t : ℝ) := 1 + Real.cosh t
  let g (t : ℝ) := exp (-r * t)
  let s : ℂ := -(2⁻¹ : ℂ)
  have ha : Continuous a := by dsimp only [a]; fun_prop
  have hag (t : ℝ) : 0 ≤ a t := by dsimp only [a]; linarith [Real.cosh_pos t]
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hi : IntegrableOn (fun t => ‖g t‖ * (1 + a t) ^ s.re) (Ioi 0) := by
    have H := (integrableOn_mixedTailKernel (by norm_num : (1 : ℝ) < 2) hr).norm
    have hpoint (t : ℝ) : ‖mixedTailKernel 2 r t‖ = ‖g t‖ * (1 + a t) ^ s.re := by
      have hreal : 0 ≤ 2 + Real.cosh t := by linarith [Real.cosh_pos t]
      have hbase : 2 + Real.cosh t = 1 + a t := by dsimp only [a]; ring
      have hs : s.re = -(1 / 2 : ℝ) := by norm_num [s, Complex.inv_re, Complex.normSq_ofNat]
      rw [mixedTailKernel, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hreal, hbase, hs]
    exact H.congr (Eventually.of_forall hpoint)
  have hEq (w : ℂ) (t : ℝ) : g t * ((a t : ℂ) + (w - 1)) ^ s =
      exp (-r * t) / sqrt (w + Real.cosh t) := by
    have h := show ((a t : ℂ) + (w - 1)) = w + Real.cosh t by dsimp only [a]; push_cast; ring
    rw [h, Complex.sqrt, div_eq_mul_inv, ← cpow_neg]
  refine ⟨(integrable_mul_shifted_cpow ha hg hag hz hi).congr (Eventually.of_forall (hEq z)), ?_⟩
  intro w hw
  have hA := analyticOnNhd_integral_mul_shifted_cpow ha hg hag hi (w - 1) hw
  have H := hA.comp (f := fun v : ℂ => v - 1) (x := w) (by fun_prop)
  have heq : (fun v : ℂ => ∫ t in Ioi (0 : ℝ), exp (-r * t) / sqrt (v + Real.cosh t)) =
      fun v : ℂ => ∫ t in Ioi (0 : ℝ), g t * ((a t : ℂ) + (v - 1)) ^ s := by
    funext v
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (hEq v t).symm
  rw [heq]
  exact H

/-- The mixed finite/infinite representation continues to the whole principal
Hobson cut using correlated principal complex square roots. Both integrability
statements are explicit. Kristensson, Chapter 6, Example 6.1, (6.5), pp. 115–118. -/
theorem associatedQ_zero_order_eq_mixed_integrals_complex {ν : ℂ} (hν : -1 < ν.re)
    {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    IntervalIntegrable (fun t : ℝ => cos ((ν + 1 / 2) * t) /
      sqrt (z - Real.cos t)) volume 0 Real.pi ∧
    IntegrableOn (fun t : ℝ => exp (-(ν + 1 / 2) * t) /
      sqrt (z + Real.cosh t)) (Ioi 0) ∧
    associatedQ ν 0 z = (Real.sqrt 2 : ℂ)⁻¹ *
      ((∫ t : ℝ in 0..Real.pi, cos ((ν + 1 / 2) * t) / sqrt (z - Real.cos t)) -
        cos (Real.pi * ν) *
          ∫ t : ℝ in Ioi 0, exp (-(ν + 1 / 2) * t) / sqrt (z + Real.cosh t)) := by
  let r := ν + 1 / 2
  have hr : -(1 / 2 : ℝ) < r.re := by simp [r]; linarith
  obtain ⟨hc, hcA⟩ := mixed_circle_complex_analysis r hz
  obtain ⟨ht, htA⟩ := mixed_tail_complex_analysis hr hz
  refine ⟨hc, ht, ?_⟩
  have hQ : AnalyticOnNhd ℂ (associatedQ ν 0) {w : ℂ | w - 1 ∈ slitPlane} := by
    intro w hw
    exact analyticAt_const.mul (olverQ_analytic ν 0 w hw)
  have hcos : AnalyticOnNhd ℂ (fun _ : ℂ => cos (π * ν)) {w : ℂ | w - 1 ∈ slitPlane} :=
    analyticOnNhd_const
  have hscale : AnalyticOnNhd ℂ (fun _ : ℂ => (Real.sqrt 2 : ℂ)⁻¹)
      {w : ℂ | w - 1 ∈ slitPlane} := analyticOnNhd_const
  have hR := hscale.mul (hcA.sub (hcos.mul htA))
  refine eq_of_eqOn_real_ray hQ hR ?_ hz
  intro x hx
  have hC : (∫ t in (0 : ℝ)..π, cos (r * t) / sqrt ((x : ℂ) - Real.cos t)) =
      ∫ t in (0 : ℝ)..π, cos (r * t) / (Real.sqrt (x - Real.cos t) : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← ofReal_sub, sqrt_ofReal_of_nonneg_mixed (by linarith [Real.cos_le_one t])]
  have hT : (∫ t in Ioi (0 : ℝ), exp (-r * t) / sqrt ((x : ℂ) + Real.cosh t)) =
      ∫ t in Ioi (0 : ℝ), exp (-r * t) / (Real.sqrt (x + Real.cosh t) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← ofReal_add, sqrt_ofReal_of_nonneg_mixed (by linarith [Real.cosh_pos t])]
  simp only [Pi.sub_apply]
  rw [hC, hT]
  exact (associatedQ_zero_order_eq_mixed_integrals hν hx).2

end DLMF.Legendre
