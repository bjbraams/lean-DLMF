/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.Basic.AskeyWilsonEquation
public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMFMathlib.Analysis.Complex.CircleIntegral
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Tactic.Polynomial.Basic

/-!
# Askey–Wilson orthogonality from its spectral equation

The paired Askey–Wilson weight of DLMF 18.28.2–18.28.3 makes the finite spectral equation
18.28.6_1 self-adjoint. Canceling the inverse Pearson factors gives a kernel analytic
through the closed shift annulus for every parameter of norm less than one. Cauchy's annular
deformation transfers the positive polynomial shift across the bilinear contour pairing.
Distinct eigenvalues and Laurent inversion then give the ordinary angular integral.

The normalized Laurent family is used throughout. The ordinary polynomial normalization
and real squared-norm weight are recovered by its existing Laurent representation and
conjugation of infinite shifted factorials. No evaluation of a beta integral is required.

The proof reuses Mathlib's Cauchy theorem through
`circleIntegral.integral_inv_smul_comp_mul_eq_of_differentiableOn_annulus` and the
normed-space-valued half-period formula in `DLMFMathlib.Analysis.Complex.CircleIntegral`.
-/

public noncomputable section

open Complex Set Metric MeasureTheory DLMF.QSeries
open scoped Topology

namespace DLMF.OrthogonalPolynomials.AskeyWilsonContour
/-- The canceled paired kernel with an independent inverse-variable shift. -/
private def shiftKernel (a : Fin 4 → ℂ) (q c z : ℂ) : ℂ :=
  qPochhammerInf (z ^ 2) q * qPochhammerInf (c ^ 2 * z⁻¹ ^ 2) q /
    ∏ i, qPochhammerInf (a i * z) q * qPochhammerInf (a i * c * z⁻¹) q
/-- The product quotient defining the canceled paired kernel. -/
private theorem shiftKernel_def (a : Fin 4 → ℂ) (q c z : ℂ) : shiftKernel a q c z =
    qPochhammerInf (z ^ 2) q * qPochhammerInf (c ^ 2 * z⁻¹ ^ 2) q /
      ∏ i, qPochhammerInf (a i * z) q * qPochhammerInf (a i * c * z⁻¹) q := by
  simp only [shiftKernel]
/-- The paired Askey–Wilson weight with all parameter divisions totalized. -/
private def weight (a : Fin 4 → ℂ) (q z : ℂ) : ℂ := shiftKernel a q 1 z
/-- The paired infinite-product definition of the weight. -/
private theorem weight_def (a : Fin 4 → ℂ) (q z : ℂ) : weight a q z =
    qPochhammerInf (z ^ 2) q * qPochhammerInf (z⁻¹ ^ 2) q /
      ∏ i, qPochhammerInf (a i * z) q * qPochhammerInf (a i * z⁻¹) q := by
  simp only [weight, shiftKernel_def, one_pow, one_mul, mul_one]
/-- The normalized polynomial with its four parameters indexed uniformly. -/
private def polynomial (a : Fin 4 → ℂ) (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  askeyWilsonLaurent (a 0) (a 1) (a 2) (a 3) q n z
/-- The Askey–Wilson Laurent polynomial with its four indexed parameters. -/
private theorem polynomial_def (a : Fin 4 → ℂ) (q : ℂ) (n : ℕ) (z : ℂ) : polynomial a q n z =
    askeyWilsonLaurent (a 0) (a 1) (a 2) (a 3) q n z := by simp only [polynomial]
/-- The canceled kernel is analytic when the shifted inverse arguments stay in the unit disk. -/
private theorem analyticAt_shiftKernel {a : Fin 4 → ℂ} {q c z : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ i, ‖a i‖ < 1) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1) (hcz : ‖c‖ ≤ ‖z‖) :
    AnalyticAt ℂ (shiftKernel a q c) z := by
  have harg (i : Fin 4) : ‖a i * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz1).trans_lt (ha i)
  have harg' (i : Fin 4) : ‖a i * c * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv]
    calc
      ‖a i‖ * ‖c‖ * ‖z‖⁻¹ = ‖a i‖ * (‖c‖ / ‖z‖) := by ring
      _ ≤ ‖a i‖ := mul_le_of_le_one_right (norm_nonneg _)
        ((div_le_one (norm_pos_iff.mpr hz0)).mpr hcz)
      _ < 1 := ha i
  have hden : (∏ i, qPochhammerInf (a i * z) q * qPochhammerInf (a i * c * z⁻¹) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one (harg i) hq)
      (qPochhammerInf_ne_zero_of_norm_lt_one (harg' i) hq)
  have hP (w : ℂ) : AnalyticAt ℂ (fun u => qPochhammerInf u q) w :=
    analyticOnNhd_qPochhammerInf hq w (Set.mem_univ w)
  have hi : AnalyticAt ℂ (fun u : ℂ => u⁻¹) z := analyticAt_id.inv hz0
  have hNumerator : AnalyticAt ℂ (fun u : ℂ => qPochhammerInf (u ^ 2) q *
      qPochhammerInf (c ^ 2 * u⁻¹ ^ 2) q) z :=
    ((hP _).comp (f := fun u : ℂ => u ^ 2) (analyticAt_id.pow 2)).fun_mul
      ((hP _).comp (f := fun u : ℂ => c ^ 2 * u⁻¹ ^ 2)
        (analyticAt_const.fun_mul (hi.pow 2)))
  have hDenominator : AnalyticAt ℂ (fun u : ℂ =>
      ∏ i, qPochhammerInf (a i * u) q * qPochhammerInf (a i * c * u⁻¹) q) z := by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact ((hP _).comp (f := fun u : ℂ => a i * u)
      (analyticAt_const.fun_mul analyticAt_id)).fun_mul
        ((hP _).comp (f := fun u : ℂ => a i * c * u⁻¹) (analyticAt_const.fun_mul hi))
  exact hNumerator.fun_div hDenominator hden
/-- The paired weight is analytic on the unit circle for interior parameter norms. -/
private theorem analyticAt_weight {a : Fin 4 → ℂ} {q z : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ i, ‖a i‖ < 1) (hz : ‖z‖ = 1) : AnalyticAt ℂ (weight a q) z := by
  exact analyticAt_shiftKernel hq ha
    (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) hz.le (by rw [norm_one, hz])
/-- Laurent inversion preserves the paired weight, including its totalized origin. -/
private theorem weight_inv (a : Fin 4 → ℂ) (q z : ℂ) : weight a q z⁻¹ = weight a q z := by
  simp only [weight_def, inv_inv]
  congr 1
  · ring
  · apply Finset.prod_congr rfl
    intro i _
    ring
/-- Inversion preserves the normalized polynomial. -/
private theorem polynomial_inv (a : Fin 4 → ℂ) (q z : ℂ) (n : ℕ) :
    polynomial a q n z⁻¹ = polynomial a q n z := askeyWilsonLaurent_inv _ _ _ _ _ _ _
/-- The normalized polynomial is analytic on the punctured Laurent plane. -/
private theorem analyticAt_polynomial (a : Fin 4 → ℂ) (q : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (polynomial a q n) z := analyticAt_askeyWilsonLaurent _ _ _ _ _ _ hz
end DLMF.OrthogonalPolynomials.AskeyWilsonContour

namespace DLMF.OrthogonalPolynomials.AskeyWilsonContour
/-- Scaling the inverse Pearson kernel exchanges the two Laurent arguments. -/
private theorem shiftKernel_mul_eq_inv (a : Fin 4 → ℂ) {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) :
    shiftKernel a q q (q * z) = shiftKernel a q q z⁻¹ := by
  have hn : q ^ 2 * (q * z)⁻¹ ^ 2 = z⁻¹ ^ 2 := by field_simp [hq, hz]
  have hd (i : Fin 4) : a i * q * (q * z)⁻¹ = a i * z⁻¹ := by field_simp [hq, hz]
  rw [shiftKernel_def, shiftKernel_def, hn, mul_pow, inv_inv]
  simp_rw [hd]
  have hnum : qPochhammerInf (q ^ 2 * z ^ 2) q * qPochhammerInf (z⁻¹ ^ 2) q =
      qPochhammerInf (z⁻¹ ^ 2) q * qPochhammerInf (q ^ 2 * z ^ 2) q := mul_comm _ _
  rw [hnum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he : a i * (q * z) = a i * q * z := by ring
  rw [he]
  ring
/-- Canceling the inverse Pearson factors leaves an identity valid also at the endpoints. -/
private theorem shiftKernel_mul_inverse_factors {a : Fin 4 → ℂ} {q z : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ i, ‖a i‖ < 1) (hz : ‖z‖ = 1) :
    shiftKernel a q q z * ((1 - z⁻¹ ^ 2) * (1 - q * z⁻¹ ^ 2)) =
      weight a q z * ∏ i, (1 - a i * z⁻¹) := by
  have harg (i : Fin 4) : ‖a i * z‖ < 1 := by simpa only [norm_mul, hz, mul_one] using ha i
  have harg' (i : Fin 4) : ‖a i * z⁻¹‖ < 1 := by
    simpa only [norm_mul, norm_inv, hz, inv_one, mul_one] using ha i
  have hD : (∏ i, qPochhammerInf (a i * z) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => qPochhammerInf_ne_zero_of_norm_lt_one (harg i) hq
  have hE : (∏ i, qPochhammerInf (a i * z⁻¹) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => qPochhammerInf_ne_zero_of_norm_lt_one (harg' i) hq
  have hSplit : (∏ i, qPochhammerInf (a i * z⁻¹) q) =
      (∏ i, (1 - a i * z⁻¹)) * ∏ i, qPochhammerInf (a i * q * z⁻¹) q := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (qPochhammerInf_shift (a := a i * z⁻¹) hq)
  have hB : qPochhammerInf (z⁻¹ ^ 2) q =
      ((1 - z⁻¹ ^ 2) * (1 - q * z⁻¹ ^ 2)) * qPochhammerInf (q ^ 2 * z⁻¹ ^ 2) q := by
    rw [qPochhammerInf_shift hq, mul_comm (z⁻¹ ^ 2) q, qPochhammerInf_shift hq]
    rw [show q * z⁻¹ ^ 2 * q = q ^ 2 * z⁻¹ ^ 2 by ring]
    ring
  have hFactors : (∏ i, (1 - a i * z⁻¹)) ≠ 0 ∧
      (∏ i, qPochhammerInf (a i * q * z⁻¹) q) ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [← hSplit]
    exact hE
  have hAlg (A B C D E P α : ℂ) (hB : B = α * C)
      (hD : D ≠ 0) (hE : E ≠ 0) (hP : P ≠ 0) :
      A * C / (E * D) * α = A * B / (E * (P * D)) * P := by
    rw [hB]
    field_simp [hD, hE, hP]
  rw [shiftKernel_def, weight_def, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hSplit]
  exact hAlg _ _ _ _ _ _ _ hB hFactors.2 hD hFactors.1
/-- The canceled kernels satisfy both polynomial Pearson identities on the unit circle. -/
private theorem shiftKernel_mul_factors {a : Fin 4 → ℂ} {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : ∀ i, ‖a i‖ < 1) (hz : ‖z‖ = 1) :
    ((1 - z ^ 2) * (1 - q * z ^ 2)) * shiftKernel a q q (q * z) =
      weight a q z * (∏ i, (1 - a i * z)) ∧
    ((1 - z ^ 2) * (z ^ 2 - q)) * shiftKernel a q q z =
      -weight a q z * (∏ i, (z - a i)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  constructor
  · have h := shiftKernel_mul_inverse_factors hq ha (z := z⁻¹)
      (by rw [norm_inv, hz, inv_one])
    rw [inv_inv, weight_inv, ← shiftKernel_mul_eq_inv a hq0 hz0] at h
    simpa only [mul_comm] using h
  · have h := shiftKernel_mul_inverse_factors hq ha hz
    have hf : z ^ 4 * ((1 - z⁻¹ ^ 2) * (1 - q * z⁻¹ ^ 2)) =
        -((1 - z ^ 2) * (z ^ 2 - q)) := by
      field_simp [hz0]
      ring
    have hp : z ^ 4 * (∏ i, (1 - a i * z⁻¹)) = ∏ i, (z - a i) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      field_simp [hz0]
    linear_combination -(z ^ 4) * h + shiftKernel a q q z * hf - weight a q z * hp
end DLMF.OrthogonalPolynomials.AskeyWilsonContour

namespace DLMF.OrthogonalPolynomials.AskeyWilsonContour
/-- The canceled inverse Pearson kernel transfers a polynomial shift across the unit contour. -/
private theorem integral_shiftKernel_mul_shift {a : Fin 4 → ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ∀ i, ‖a i‖ < 1) (m n : ℕ) :
    (∮ z in C(0, 1), shiftKernel a q q ((q : ℂ) * z) *
      polynomial a q m ((q : ℂ) * z) * polynomial a q n z / z) =
      ∮ z in C(0, 1), shiftKernel a q q z * polynomial a q m z * polynomial a q n (z / q) / z := by
  let F (z : ℂ) := shiftKernel a q q z * polynomial a q m z * polynomial a q n (z / q)
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hqC : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hA (z : ℂ) (hzr : q ≤ ‖z‖) (hz1 : ‖z‖ ≤ 1) : AnalyticAt ℂ F z := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hq0.trans_le hzr)
    have hP : AnalyticAt ℂ (fun u : ℂ => polynomial a q n (u / q)) z :=
      (analyticAt_polynomial a q n (div_ne_zero hz0 hqC)).comp
        (f := fun u : ℂ => u / q) analyticAt_id.div_const
    exact ((analyticAt_shiftKernel hq ha hz0 hz1
      (by simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hzr)).fun_mul
        (analyticAt_polynomial a q m hz0)).fun_mul hP
  have hc : ContinuousOn F (closedBall 0 1 \ ball 0 q) := by
    intro z hz
    exact (hA z (by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2)
      (by simpa only [mem_closedBall, dist_zero_right] using hz.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℂ F (ball 0 1 \ closedBall 0 q) := by
    intro z hz
    exact (hA z (by
      have h : q < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hz.2
      exact h.le) (by
      have h : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz.1
      exact h.le)).differentiableAt.differentiableWithinAt
  have hTransfer := circleIntegral.integral_inv_smul_comp_mul_eq_of_differentiableOn_annulus
    hq0 hq1.le F hc hd
  calc
    _ = ∮ z in C(0, 1), z⁻¹ • F ((q : ℂ) * z) := by
      apply circleIntegral.integral_congr zero_le_one
      intro z _
      dsimp only [F]
      rw [show (q : ℂ) * z / q = z by field_simp [hqC]]
      simp only [smul_eq_mul, div_eq_mul_inv]
      ring
    _ = _ := hTransfer
    _ = _ := by
      apply circleIntegral.integral_congr zero_le_one
      intro z _
      dsimp only [F]
      simp only [smul_eq_mul, div_eq_mul_inv]
      ring
/-- The eigenvalue of the unshifted Askey–Wilson operator in DLMF 18.28.6_1. -/
private def eigenvalue (a : Fin 4 → ℂ) (q : ℂ) (n : ℕ) : ℂ :=
  q⁻¹ ^ n + (∏ i, a i) * q ^ ((n : ℤ) - 1)
/-- The defining sum of the two spectral powers. -/
private theorem eigenvalue_def (a : Fin 4 → ℂ) (q : ℂ) (n : ℕ) : eigenvalue a q n =
    q⁻¹ ^ n + (∏ i, a i) * q ^ ((n : ℤ) - 1) := by simp only [eigenvalue]
/-- The finite spectral equation for the paired weight has its apparent endpoint poles canceled. -/
private theorem polynomial_difference_equation_weight {a : Fin 4 → ℂ} {q z : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : ∀ i, ‖a i‖ < 1) (hz : ‖z‖ = 1) (n : ℕ) :
    shiftKernel a q q (q * z) * polynomial a q n (q * z) +
      shiftKernel a q q z * polynomial a q n (z / q) +
        ((1 + (∏ i, a i) / q) * weight a q z -
          shiftKernel a q q (q * z) - shiftKernel a q q z) * polynomial a q n z =
      eigenvalue a q n * weight a q z * polynomial a q n z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hqN : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hP1 : qPochhammerInf 1 q = 0 := by
    rw [qPochhammerInf_shift hq]
    simp only [sub_self, zero_mul]
  by_cases hs : z ^ 2 = 1
  · have hsi : z⁻¹ ^ 2 = 1 := by rw [inv_pow, hs, inv_one]
    have hK : shiftKernel a q q z = 0 := by
      simp only [shiftKernel_def, hs, hP1, zero_mul, zero_div]
    have hKi : shiftKernel a q q (q * z) = 0 := by
      rw [shiftKernel_mul_eq_inv a hq0 hz0]
      simp only [shiftKernel_def, hsi, hP1, zero_mul, zero_div]
    have hW : weight a q z = 0 := by
      simp only [weight_def, hs, hP1, zero_mul, zero_div]
    rw [hK, hKi, hW]
    ring
  let T := ∏ i, a i
  let P := polynomial a q n
  let B := (1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)
  have hU : 1 - q * z ^ 2 ≠ 0 := by
    have hnorm : ‖q * z ^ 2‖ < 1 := by simpa only [norm_mul, norm_pow, hz, one_pow,
      mul_one] using hq
    simpa only [pow_zero, mul_one] using one_sub_mul_pow_ne_zero_of_norm hnorm hq 0
  have hV : z ^ 2 - q ≠ 0 := by
    intro he
    have hnorm := congrArg norm (sub_eq_zero.mp he)
    rw [norm_pow, hz, one_pow] at hnorm
    exact hq.ne hnorm.symm
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs)) hU) hV
  have hRegular (k : ℕ) :
      (1 - a 0 * a 1 * q ^ k) * (1 - a 0 * a 2 * q ^ k) *
        (1 - a 0 * a 3 * q ^ k) * (1 - q ^ (k + 1)) ≠ 0 := by
    have hnorm (i : Fin 4) : ‖a 0 * a i‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha i).le).trans_lt (ha 0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (one_sub_mul_pow_ne_zero_of_norm (hnorm 1) hq k)
      (one_sub_mul_pow_ne_zero_of_norm (hnorm 2) hq k))
      (one_sub_mul_pow_ne_zero_of_norm (hnorm 3) hq k))
      (qPochhammerInf_pow_succ_ne_zero hq k)
  have hSpec : q ^ n *
      ((∏ i, (1 - a i * z)) * (z ^ 2 - q) * (P (q * z) - P z) -
        (∏ i, (z - a i)) * (1 - q * z ^ 2) * (P (z / q) - P z)) =
      (1 - q ^ n) * (1 - T * q ^ ((n : ℤ) - 1)) * B * P z := by
    simpa only [P, polynomial_def, T, B, Fin.prod_univ_four] using
      askeyWilsonLaurent_difference_equation_mul' (a := a 0) (b := a 1) (c := a 2)
        (d := a 3) hq0 hz0 n (fun k _ => hRegular k)
  have hL : q ^ n * (eigenvalue a q n - (1 + T / q)) =
      (1 - q ^ n) * (1 - T * q ^ ((n : ℤ) - 1)) := by
    have hpow : q ^ ((n : ℤ) - 1) = q ^ n / q := by
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_one]
    simp only [eigenvalue_def, T, hpow, inv_pow]
    field_simp [hqN, hq0]
    ring
  obtain ⟨h₁, h₂⟩ := shiftKernel_mul_factors hq hq0 ha hz
  apply mul_left_cancel₀ (mul_ne_zero hqN hB)
  dsimp only [T, P, B] at hL hSpec ⊢
  linear_combination
    q ^ n * (z ^ 2 - q) * (polynomial a q n (q * z) - polynomial a q n z) * h₁ +
    q ^ n * (1 - q * z ^ 2) * (polynomial a q n (z / q) - polynomial a q n z) * h₂ +
    weight a q z * hSpec -
      ((1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)) * weight a q z * polynomial a q n z * hL
end DLMF.OrthogonalPolynomials.AskeyWilsonContour

namespace DLMF.OrthogonalPolynomials.AskeyWilsonContour
/-- Distinct natural degrees have distinct Askey–Wilson spectral values in the unit domain. -/
private theorem eigenvalue_ne {a : Fin 4 → ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ∀ i, ‖a i‖ < 1) {m n : ℕ} (hmn : m ≠ n) :
    eigenvalue a q m ≠ eigenvalue a q n := by
  let T := ∏ i, a i
  have hqC : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hT : ‖T‖ < 1 := by
    dsimp only [T]
    rw [Fin.prod_univ_four, norm_mul, norm_mul, norm_mul]
    calc
      ‖a 0‖ * ‖a 1‖ * ‖a 2‖ * ‖a 3‖ ≤ ‖a 0‖ * ‖a 1‖ * ‖a 2‖ :=
        mul_le_of_le_one_right (by positivity) (ha 3).le
      _ ≤ ‖a 0‖ * ‖a 1‖ := mul_le_of_le_one_right (by positivity) (ha 2).le
      _ ≤ ‖a 0‖ := mul_le_of_le_one_right (norm_nonneg _) (ha 1).le
      _ < 1 := ha 0
  have hsum : 1 ≤ m + n := by omega
  have hp : (q : ℂ) ^ m * (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ (m + n - 1) := by
    calc
      _ = (q : ℂ) ^ (m + n) := (pow_add _ _ _).symm
      _ = (q : ℂ) ^ ((m + n - 1) + 1) :=
        (congrArg (fun j : ℕ => (q : ℂ) ^ j) (Nat.sub_add_cancel hsum)).symm
      _ = _ := pow_succ' _ _
  have hnorm : ‖T * (q : ℂ) ^ (m + n - 1)‖ < 1 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ hq0.le hq1.le)).trans_lt hT
  have hnon : 1 - T * (q : ℂ) ^ (m + n - 1) ≠ 0 := by
    intro he
    have H : T * (q : ℂ) ^ (m + n - 1) = 1 := (sub_eq_zero.mp he).symm
    rw [H, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hlast : (q : ℂ) - T * (q : ℂ) ^ m * (q : ℂ) ^ n ≠ 0 := by
    have he : (q : ℂ) - T * (q : ℂ) ^ m * (q : ℂ) ^ n =
        (q : ℂ) * (1 - T * (q : ℂ) ^ (m + n - 1)) := by
      rw [show T * (q : ℂ) ^ m * (q : ℂ) ^ n =
        T * ((q : ℂ) ^ m * (q : ℂ) ^ n) by ring, hp]
      ring
    rw [he]
    exact mul_ne_zero hqC hnon
  intro he
  have hpow (j : ℕ) : (q : ℂ) ^ ((j : ℤ) - 1) = (q : ℂ) ^ j / q := by
    rw [zpow_sub₀ hqC, zpow_natCast, zpow_one]
  simp only [eigenvalue_def, hpow, inv_pow] at he
  field_simp [hqC, pow_ne_zero m hqC, pow_ne_zero n hqC] at he
  have hfactor : ((q : ℂ) ^ n - (q : ℂ) ^ m) *
      ((q : ℂ) - T * (q : ℂ) ^ m * (q : ℂ) ^ n) = 0 := by
    dsimp only [T]
    linear_combination he
  have hpowC := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hlast)
  have hpowR : q ^ n = q ^ m := by exact_mod_cast hpowC
  exact hmn ((pow_right_injective₀ hq0 hq1.ne) hpowR).symm
end DLMF.OrthogonalPolynomials.AskeyWilsonContour

namespace DLMF.OrthogonalPolynomials.AskeyWilsonContour
set_option maxHeartbeats 1000000 in
/-- The bilinear Askey–Wilson contour integral vanishes at distinct degrees. -/
private theorem integral_weight_mul_eq_zero {a : Fin 4 → ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ∀ i, ‖a i‖ < 1) {m n : ℕ} (hmn : m ≠ n) :
    (∮ z in C(0, 1), weight a q z * polynomial a q m z * polynomial a q n z / z) = 0 := by
  let C (k : ℕ) := polynomial a q k
  let V (z : ℂ) := (1 + (∏ i, a i) / q) * weight a q z -
    shiftKernel a q q ((q : ℂ) * z) - shiftKernel a q q z
  let J (k l : ℕ) := ∮ z in C(0, 1),
    shiftKernel a q q z * C k z * C l (z / q) / z
  let B (k l : ℕ) := ∮ z in C(0, 1), weight a q z * C k z * C l z / z
  let S (k l : ℕ) := ∮ z in C(0, 1), V z * C k z * C l z / z
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hqC : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hK (z : ℂ) (hz : ‖z‖ = 1) : AnalyticAt ℂ (shiftKernel a q q) z := by
    exact analyticAt_shiftKernel hq ha (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) hz.le
      (by rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0, hz]; exact hq1.le)
  have hKq (z : ℂ) (hz : ‖z‖ = 1) :
      AnalyticAt ℂ (fun u : ℂ => shiftKernel a q q ((q : ℂ) * u)) z := by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have hnorm : ‖(q : ℂ) * z‖ = q := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hq0, hz, mul_one]
    exact (analyticAt_shiftKernel hq ha (mul_ne_zero hqC hz0)
      (by rw [hnorm]; exact hq1.le)
      (by rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0, hnorm])).comp
        (f := fun u : ℂ => (q : ℂ) * u) (analyticAt_const.fun_mul analyticAt_id)
  have hCP (k : ℕ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (C k) z :=
    analyticAt_polynomial a q k hz
  have hV (z : ℂ) (hz : ‖z‖ = 1) : AnalyticAt ℂ V z :=
    ((analyticAt_const.fun_mul (analyticAt_weight hq ha hz)).fun_sub (hKq z hz)).fun_sub
      (hK z hz)
  have hJ (k l : ℕ) : CircleIntegrable
      (fun z => shiftKernel a q q z * C k z * C l (z / q) / z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hP : AnalyticAt ℂ (fun u : ℂ => C l (u / q)) z :=
      (hCP l (div_ne_zero hz0 hqC)).comp (f := fun u : ℂ => u / q) analyticAt_id.div_const
    exact ((((hK z hz1).fun_mul (hCP k hz0)).fun_mul hP).fun_div analyticAt_id hz0)
      |>.continuousAt.continuousWithinAt
  have hL (k l : ℕ) : CircleIntegrable
      (fun z => shiftKernel a q q ((q : ℂ) * z) * C k ((q : ℂ) * z) * C l z / z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hP : AnalyticAt ℂ (fun u : ℂ => C k ((q : ℂ) * u)) z :=
      (hCP k (mul_ne_zero hqC hz0)).comp (f := fun u : ℂ => (q : ℂ) * u)
        (analyticAt_const.fun_mul analyticAt_id)
    exact ((((hKq z hz1).fun_mul hP).fun_mul (hCP l hz0)).fun_div analyticAt_id hz0)
      |>.continuousAt.continuousWithinAt
  have hS (k l : ℕ) : CircleIntegrable (fun z => V z * C k z * C l z / z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    exact ((((hV z hz1).fun_mul (hCP k hz0)).fun_mul (hCP l hz0)).fun_div analyticAt_id hz0)
      |>.continuousAt.continuousWithinAt
  have hspec (k l : ℕ) : eigenvalue a q k * B k l = J k l + J l k + S k l := by
    have hpoint :
        (∮ z in C(0, 1),
          (shiftKernel a q q ((q : ℂ) * z) * C k ((q : ℂ) * z) * C l z / z +
            shiftKernel a q q z * C k (z / q) * C l z / z) + V z * C k z * C l z / z) =
          ∮ z in C(0, 1), eigenvalue a q k * (weight a q z * C k z * C l z / z) := by
      apply circleIntegral.integral_congr zero_le_one
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
      have he := polynomial_difference_equation_weight hq hqC ha hz1 k
      dsimp only [C, V]
      linear_combination (polynomial a q l z / z) * he
    rw [circleIntegral.integral_const_mul] at hpoint
    have hrev : (∮ z in C(0, 1), shiftKernel a q q z * C k (z / q) * C l z / z) =
        J l k := by
      apply circleIntegral.integral_congr zero_le_one
      intro z _
      dsimp only [J]
      ring
    have hrevI : CircleIntegrable
        (fun z => shiftKernel a q q z * C k (z / q) * C l z / z) 0 1 := by
      apply (hJ l k).congr_codiscreteWithin
      exact Filter.Eventually.of_forall fun z => by ring
    have hpairI : CircleIntegrable
        (fun z => shiftKernel a q q ((q : ℂ) * z) * C k ((q : ℂ) * z) * C l z / z +
          shiftKernel a q q z * C k (z / q) * C l z / z) 0 1 := (hL k l).add hrevI
    rw [circleIntegral.integral_add hpairI (hS k l),
      circleIntegral.integral_add (hL k l) hrevI, hrev] at hpoint
    have ht := integral_shiftKernel_mul_shift hq0 hq1 ha k l
    dsimp only [C, J, B, S] at hpoint ⊢
    rw [ht] at hpoint
    exact hpoint.symm
  have hsymB : B n m = B m n := by
    apply circleIntegral.integral_congr zero_le_one
    intro z _
    dsimp only [B]
    ring
  have hsymS : S n m = S m n := by
    apply circleIntegral.integral_congr zero_le_one
    intro z _
    dsimp only [S]
    ring
  have h₁ := hspec m n
  have h₂ := hspec n m
  rw [hsymB, hsymS, add_comm (J n m)] at h₂
  have hdiff := eigenvalue_ne hq0 hq1 ha hmn
  have he : (eigenvalue a q m - eigenvalue a q n) * B m n = 0 := by
    linear_combination h₁ - h₂
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hdiff)
end DLMF.OrthogonalPolynomials.AskeyWilsonContour

namespace DLMF.OrthogonalPolynomials.AskeyWilsonContour
/-- The paired angular weight is the Laurent-circle weight without a choice of square root. -/
private theorem weight_exp (a : Fin 4 → ℂ) (q : ℂ) (θ : ℝ) : weight a q (exp (I * θ)) =
    DLMF.QHypergeometric.pairedShiftedFactorial 1 q (2 * θ) /
      ∏ i, DLMF.QHypergeometric.pairedShiftedFactorial (a i) q θ := by
  have htwo : exp (I * ((2 * θ : ℝ) : ℂ)) = (exp (I * θ)) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [weight_def, DLMF.QHypergeometric.pairedShiftedFactorial_def, one_mul,
    neg_mul, exp_neg, htwo, inv_pow]
/-- The paired Askey–Wilson angular integral vanishes at distinct degrees. -/
private theorem integral_weight_exp_mul_eq_zero {a : Fin 4 → ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ∀ i, ‖a i‖ < 1) {m n : ℕ} (hmn : m ≠ n) :
    (∫ θ in (0 : ℝ)..Real.pi, weight a q (exp (I * θ)) *
      polynomial a q m (exp (I * θ)) * polynomial a q n (exp (I * θ))) = 0 := by
  let F (z : ℂ) := weight a q z * polynomial a q m z * polynomial a q n z
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hF : ContinuousOn F (sphere 0 1) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    exact (((analyticAt_weight hq ha hz1).fun_mul (analyticAt_polynomial a q m hz0)).fun_mul
      (analyticAt_polynomial a q n hz0)).continuousAt.continuousWithinAt
  have hinv (z : ℂ) (_ : ‖z‖ = 1) : F z⁻¹ = F z := by
    dsimp only [F]
    rw [weight_inv, polynomial_inv, polynomial_inv]
  have hHalf := circleIntegral.integral_inv_smul_eq_two_I_smul_integral F hF hinv
  have hCircle : (∮ z in C(0, 1), z⁻¹ • F z) = 0 := by
    calc
      _ = ∮ z in C(0, 1), weight a q z * polynomial a q m z * polynomial a q n z / z := by
        apply circleIntegral.integral_congr zero_le_one
        intro z _
        dsimp only [F]
        simp only [smul_eq_mul, div_eq_mul_inv]
        ring
      _ = 0 := integral_weight_mul_eq_zero hq0 hq1 ha hmn
  have hI : (2 * I) * (∫ θ in (0 : ℝ)..Real.pi, F (exp (I * θ))) = 0 := by
    simpa only [smul_eq_mul] using hHalf.symm.trans hCircle
  exact (mul_eq_zero.mp hI).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
end DLMF.OrthogonalPolynomials.AskeyWilsonContour

namespace DLMF.OrthogonalPolynomials
open AskeyWilsonContour in
/-- Paired orthogonality of the normalized Laurent polynomials for a positive real base
and four arbitrary complex parameters of norm less than one. -/
theorem integral_askeyWilsonLaurent_mul_eq_zero {a b c d : ℂ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hd : ‖d‖ < 1) {m n : ℕ} (hmn : m ≠ n) :
    (∫ θ in (0 : ℝ)..Real.pi,
      askeyWilsonLaurent a b c d q m (exp (I * θ)) *
        askeyWilsonLaurent a b c d q n (exp (I * θ)) *
        (DLMF.QHypergeometric.pairedShiftedFactorial 1 q (2 * θ) /
          (DLMF.QHypergeometric.pairedShiftedFactorial a q θ *
            DLMF.QHypergeometric.pairedShiftedFactorial b q θ *
            DLMF.QHypergeometric.pairedShiftedFactorial c q θ *
            DLMF.QHypergeometric.pairedShiftedFactorial d q θ))) = 0 := by
  let A : Fin 4 → ℂ := ![a, b, c, d]
  have hA0 : A 0 = a := rfl
  have hA1 : A 1 = b := rfl
  have hA2 : A 2 = c := rfl
  have hA3 : A 3 = d := rfl
  have hA : ∀ i, ‖A i‖ < 1 := by
    intro i
    fin_cases i
    · simpa [A] using ha
    · simpa [A] using hb
    · simpa [A] using hc
    · simpa [A] using hd
  have ht := integral_weight_exp_mul_eq_zero hq0 hq1 hA hmn
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [weight_exp, polynomial_def, polynomial_def, Fin.prod_univ_four, hA0, hA1, hA2, hA3]
  ring
end DLMF.OrthogonalPolynomials
