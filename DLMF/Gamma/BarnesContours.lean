/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.BarnesContours.Integrability
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import DLMF.Gamma.BarnesContours.FirstLemmaTools
import DLMF.Hypergeometric.BarnesContours
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Saalschutz

/-!
# Barnes Gamma integrals on contours with finite deformations

The binomial integral and Barnes's first lemma hold for any upward contour with
vertical tails separating the two Gamma pole families. Sources: Kristensson,
*Second Order Differential Equations*, Chapter 5, Corollary 5.3 and Lemma 5.6,
pp. 84–88; Andrews–Askey–Roy, *Special Functions*, Chapter 2, §2.4.
The geometry is `Complex.BarnesContour`; actual absolute integrability is asserted
separately from each evaluated integral.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Nat Real

namespace DLMF.Gamma

open DLMF.Hypergeometric

/-- The binomial Barnes integrand is absolutely integrable on every pole-separating
contour in the complete cut `abs(arg(-z))<pi`. Kristensson, Chapter 5,
Corollary 5.3, p. 84. -/
theorem isIntegrable_barnes_binomial {a z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) :
    C.IsIntegrable (fun s => Gamma (a + s) * Gamma (-s) * (-z) ^ s) := by
  have hw := (mem_slitPlane_iff_arg.mp hz).2
  have harg : |(-z).arg| < Real.pi := abs_lt.mpr
    ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hz).1⟩
  have hg := isIntegrable_barnesGammaProduct_mul_cpow C hw
    (by convert harg using 1; norm_num)
  simpa only [Fin.prod_univ_one, Matrix.cons_val_zero, zero_sub] using hg


/-- Binomial evaluation of the diagonal regularized Gauss function on its principal domain. -/
private theorem regularizedGaussHypergeometric_diagonal_eq_binomial {a z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hz : z ∈ cutPlane) :
    regularizedGaussHypergeometric a a a z = (1 - z) ^ (-a) / Gamma a := by
  refine eqOn_cutPlane_of_eqOn_disk
    (f := regularizedGaussHypergeometric a a a) (g := fun w => (1 - w) ^ (-a) / Gamma a)
    (fun w hw => analyticAt_regularizedGaussHypergeometric a a a hw)
    (fun _ hw => ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw).div_const)
    (fun w hw => ?_) hz
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw]
  refine (hasSum_regularizedGaussHypergeometricFun_coeff a a a hw).unique
    (((hasSum_one_sub_cpow_neg a hw).div_const (Gamma a)).congr_fun fun n => ?_)
  rw [(div_eq_iff (Gamma_ne_zero ha)).mp (Gamma_add_nat_div_Gamma_eq (n := n) a ha)]
  field [pochhammer_ne_zero_of_not_neg_nat ha n, Gamma_ne_zero ha,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Duplicate the left pole parameter without changing the contour. -/
private def duplicateLeft {a : ℂ} (C : BarnesContour ![a] ![(0 : ℂ)]) :
    BarnesContour ![a, a] ![(0 : ℂ)] where
  baseline := C.baseline
  height := C.height
  curve := C.curve
  height_pos := C.height_pos
  left_height := fun i => by fin_cases i <;> exact C.left_height 0
  right_height := C.right_height
  baseline_lt_right := C.baseline_lt_right
  baseline_ne_left := fun i => by fin_cases i <;> exact C.baseline_ne_left 0
  piecewiseC1 := C.piecewiseC1
  lower_endpoint := C.lower_endpoint
  upper_endpoint := C.upper_endpoint
  avoids_left := fun i => by fin_cases i <;> exact C.avoids_left 0
  avoids_right := C.avoids_right
  separates_left := fun i => by fin_cases i <;> exact C.separates_left 0
  separates_right := C.separates_right

/-- Reduce the diagonal Gauss contour integral to the binomial contour integral. -/
private theorem integral_gauss_diagonal_eq_binomial {a z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) :
    (duplicateLeft C).integral (barnesIntegrand a a a z) =
      C.integral (fun s => Gamma (a + s) * Gamma (-s) * (-z) ^ s) := by
  have he (s : ℂ) (hs : ∀ k : ℕ, s ≠ -a - k) :
      barnesIntegrand a a a z s = Gamma (a + s) * Gamma (-s) * (-z) ^ s := by
    have hg : Gamma (a + s) ≠ 0 :=
      Gamma_ne_zero fun k hk => hs k (by linear_combination hk)
    rw [barnesIntegrand_def]
    field_simp
  have hline (t : ℝ) : ∀ k : ℕ, (C.baseline : ℂ) + I * t ≠ -a - k := by
    intro k hk
    apply C.baseline_ne_left 0 k
    simpa using congrArg Complex.re hk
  rw [BarnesContour.integral_def, C.integral_def]
  congr 1
  · congr 1
    · exact setIntegral_congr_fun measurableSet_Iio fun t _ => by
        erw [he _ (hline t)]
    · exact intervalIntegral.integral_congr fun t ht => by
        have htc : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
        erw [he _ fun k => C.avoids_left 0 k t htc]
        rfl
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      erw [he _ (hline t)]

/-- The binomial Barnes identity permits finite contour deformations even when no
single pole-separating straight vertical line exists. Kristensson, Chapter 5,
Corollary 5.3, p. 84; AAR Chapter 2, §2.4. -/
theorem Gamma_mul_one_sub_cpow_neg_barnesContour {a z : ℂ}
    (C : BarnesContour ![a] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) :
    Gamma a * (1 - z) ^ (-a) =
      C.integral (fun s => Gamma (a + s) * Gamma (-s) * (-z) ^ s) /
        (2 * Real.pi * I) := by
  have ha (k : ℕ) : a ≠ -k := by
    intro hk
    have hL := C.separates_left 0 k
    have hR := C.separates_right 0 0
    have hb : C.baseline < 0 := by simpa using C.baseline_lt_right 0
    simp only [Matrix.cons_val_zero, hk, neg_neg, sub_self, zero_re, hb, ite_true] at hL
    simp only [Matrix.cons_val_zero, Nat.cast_zero, add_zero] at hR
    exact zero_ne_one (hR.symm.trans hL)
  have hz' : z ∈ cutPlane := by
    apply mem_cutPlane.mpr
    rcases mem_slitPlane_iff.mp hz with hr | hi
    · left
      simp only [neg_re] at hr
      simp only [sub_re, one_re]
      linarith
    · right
      simpa only [neg_im, neg_ne_zero, sub_im, one_im, zero_sub] using hi
  have hG := regularizedGaussHypergeometric_eq_barnesContour (c := a) (duplicateLeft C) hz
  rw [regularizedGaussHypergeometric_diagonal_eq_binomial ha hz',
    integral_gauss_diagonal_eq_binomial C] at hG
  have hκ : 2 * (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hg := Gamma_ne_zero ha
  have h := (eq_div_iff (mul_ne_zero (mul_ne_zero hκ hg) hg)).mp hG
  apply (eq_div_iff hκ).mpr
  field_simp at h
  linear_combination h

/-- The four-Gamma kernel of Barnes's first lemma is absolutely integrable on
every separating contour. Kristensson, Chapter 5, Lemma 5.6, pp. 86–88;
AAR Chapter 2, Barnes's first lemma. -/
theorem isIntegrable_barnes_first {a b c d : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) :
    C.IsIntegrable (fun s =>
      Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) := by
  exact BarnesFirst.isIntegrable_kernel C

/-- Barnes's first lemma with arbitrary finite pole-separating deformations and
vertical tails. Opposite pole coincidences are ruled out by the contour data;
no positivity condition on the parameter real parts is added. Kristensson,
Chapter 5, Lemma 5.6, pp. 86–88; AAR Chapter 2, §2.4. -/
theorem barnes_first_lemma_contour {a b c d : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) :
    C.integral (fun s =>
      Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) /
        (2 * Real.pi * I) =
      Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
        Gamma (a + b + c + d) := by
  exact BarnesFirst.integral_kernel_div_eq C

end DLMF.Gamma
