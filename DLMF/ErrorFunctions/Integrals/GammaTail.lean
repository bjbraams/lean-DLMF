/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic.Functions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import DLMF.IncompleteGamma.SpecialValues
import DLMF.IncompleteGamma.Representations.LowerBarnes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The shifted gamma-tail integral for the complementary error function

Temme, *Special Functions* (1996), Chapter 11, Exercise 11.1, pages 310–311.
This is the positive-real Laplace integral used to derive the signed error-function
asymptotic remainder. The proof rescales the incomplete-gamma Laplace integral;
absolute convergence follows from Mathlib's integrability of the decaying exponential.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace DLMF.Confluent

/-- The normalized shifted gamma-tail kernel is absolutely integrable.
Temme Exercise 11.1, synopsis TEM-11-21. -/
theorem Real.integrableOn_erfc_gammaTail_kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => _root_.Real.exp (-t) *
      (1 + t / x ^ 2) ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    intro t ht
    have ht0 : 0 < t := ht
    have hc : ContinuousAt (fun s : ℝ => 1 + s / x ^ 2) t :=
      continuousAt_const.add (continuousAt_id.div_const _)
    exact (hc.rpow_const (Or.inl (by positivity))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg ht0.le hx2.le])
        (by norm_num))

/-- The complementary error function as the source's shifted gamma-tail integral.
Temme Exercise 11.1, synopsis TEM-11-21. -/
theorem erfc_eq_gammaTail_integral {x : ℝ} (hx : 0 < x) :
    erfc x = _root_.Real.exp (-x ^ 2) / (_root_.Real.sqrt π * x) *
      ((∫ t in Ioi (0 : ℝ), _root_.Real.exp (-t) *
        (1 + t / x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hg := upperIncompleteGamma_laplace_integral_complex (1 / 2)
    (z := (x : ℂ) ^ 2) (by simpa only [sq, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero] using hx2)
  rw [upperIncompleteGamma_half_square (by simpa using hx),
    sq_cpow_of_re_pos (by simpa using hx)] at hg
  norm_num only [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one,
    show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num] at hg
  have hs := integral_comp_mul_left_Ioi
    (fun t : ℝ => Real.exp (-t) * (1 + t / x ^ 2) ^ (-(1 / 2 : ℝ))) 0 hx2
  simp only [mul_zero, smul_eq_mul] at hs
  have hi : (∫ t : ℝ in Ioi 0, exp (-(x : ℂ) ^ 2 * t) *
      (1 + (t : ℂ)) ^ (-(1 / 2 : ℂ))) =
      ((x ^ 2)⁻¹ : ℝ) * ((∫ t : ℝ in Ioi 0,
        Real.exp (-t) * (1 + t / x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    calc
      _ = ∫ t : ℝ in Ioi 0, ((Real.exp (-(x ^ 2 * t)) *
          (1 + x ^ 2 * t / x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [mul_div_cancel_left₀ t hx2.ne']
        rw [Complex.ofReal_mul, Complex.ofReal_exp,
          Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + t)]
        simp only [ofReal_neg, ofReal_mul, ofReal_pow, ofReal_add, ofReal_one,
          ofReal_div, ofReal_ofNat, neg_mul]
      _ = ((∫ t : ℝ in Ioi 0, Real.exp (-(x ^ 2 * t)) *
          (1 + x ^ 2 * t / x ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) :=
        integral_complex_ofReal
      _ = _ := by exact_mod_cast hs
  rw [hi] at hg
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : exp (-(x : ℂ) ^ 2) = (Real.exp (-x ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_pow]
  rw [he] at hg
  push_cast at hg ⊢
  field_simp at hg ⊢
  linear_combination hg

end DLMF.Confluent
