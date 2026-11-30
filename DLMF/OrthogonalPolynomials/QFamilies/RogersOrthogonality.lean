/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import DLMF.QSeries.Basic.Series
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.OrthogonalPolynomials.Basic.RogersEquation
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMFMathlib.Analysis.Complex.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Rogers orthogonality by a contour shift

The finite Rogers difference equation is symmetric for the paired shifted-factorial weight
on the unit circle. Canceling its apparent Pearson poles gives a kernel analytic across the
closed shift annulus. Cauchy's theorem transfers a polynomial shift across the bilinear
pairing; distinct spectral values then give orthogonality, including complex parameters.

The circle scaling and inversion-symmetry steps use the normed-space-valued APIs of
`DLMFMathlib.Analysis.Complex.CircleIntegral`.
-/

public section

open Complex Set Metric MeasureTheory
open DLMF.QSeries
open scoped Topology

noncomputable section

namespace DLMF.OrthogonalPolynomials
namespace RogersContour

/-- The paired Rogers weight in its Laurent variable. -/
private def weight (β q z : ℂ) : ℂ :=
  qPochhammerInf (z ^ 2) q * qPochhammerInf (z⁻¹ ^ 2) q /
    (qPochhammerInf (β * z ^ 2) q * qPochhammerInf (β * z⁻¹ ^ 2) q)
/-- The product quotient defining the Rogers contour weight. -/
private theorem weight_def (β q z : ℂ) : weight β q z =
    qPochhammerInf (z ^ 2) q * qPochhammerInf (z⁻¹ ^ 2) q /
      (qPochhammerInf (β * z ^ 2) q * qPochhammerInf (β * z⁻¹ ^ 2) q) := rfl
/-- The q-Pearson product after canceling its first inverse factor. -/
private def shiftKernel (β q z : ℂ) : ℂ :=
  qPochhammerInf (z ^ 2) q * qPochhammerInf (q * z⁻¹ ^ 2) q /
    (qPochhammerInf (β * z ^ 2) q * qPochhammerInf (β * q * z⁻¹ ^ 2) q)
/-- The shifted product quotient with its removable Pearson factor canceled. -/
private theorem shiftKernel_def (β q z : ℂ) : shiftKernel β q z =
    qPochhammerInf (z ^ 2) q * qPochhammerInf (q * z⁻¹ ^ 2) q /
      (qPochhammerInf (β * z ^ 2) q * qPochhammerInf (β * q * z⁻¹ ^ 2) q) := rfl
/-- The canceled shiftKernel is analytic across its closed shift annulus. -/
private theorem analyticAt_shiftKernel {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {z : ℂ} (hzr : r ≤ ‖z‖) (hz1 : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (shiftKernel β ((r : ℂ) ^ 2)) z := by
  have hq : ‖(r : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hr0.trans_le hzr)
  have harg : ‖β * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg β)
      (pow_le_one₀ (norm_nonneg z) hz1)).trans_lt hβ
  have harg' : ‖β * (r : ℂ) ^ 2 * z⁻¹ ^ 2‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
    have hp : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    calc
      ‖β‖ * r ^ 2 * ‖z‖⁻¹ ^ 2 = ‖β‖ * (r ^ 2 / ‖z‖ ^ 2) := by rw [inv_pow]; ring
      _ ≤ ‖β‖ := mul_le_of_le_one_right (norm_nonneg _)
        ((div_le_one (sq_pos_of_pos (hr0.trans_le hzr))).mpr hp)
      _ < 1 := hβ
  have hden := mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one harg hq)
    (qPochhammerInf_ne_zero_of_norm_lt_one harg' hq)
  have hP (w : ℂ) : AnalyticAt ℂ (fun a => qPochhammerInf a ((r : ℂ) ^ 2)) w :=
    (differentiable_qPochhammerInf_left hq).analyticAt w
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹ ^ 2) z := (analyticAt_id.inv hz0).pow 2
  exact (((hP _).comp (analyticAt_id.pow 2)).mul
    ((hP _).comp (analyticAt_const.mul hi))).div
    (((hP _).comp (analyticAt_const.mul (analyticAt_id.pow 2))).mul
      ((hP _).comp (analyticAt_const.mul hi))) hden
/-- The regularized Rogers shiftKernel transfers one polynomial shift across its contour. -/
private theorem integral_shiftKernel_mul_shift {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (m n : ℕ) :
    (∮ z in C(0, 1), shiftKernel β ((r : ℂ) ^ 2) ((r : ℂ) * z) *
      qGegenbauer β ((r : ℂ) ^ 2) m ((r : ℂ) * z) *
      qGegenbauer β ((r : ℂ) ^ 2) n z / z) =
    ∮ z in C(0, 1), shiftKernel β ((r : ℂ) ^ 2) z *
      qGegenbauer β ((r : ℂ) ^ 2) m z *
      qGegenbauer β ((r : ℂ) ^ 2) n (z / r) / z := by
  let F (z : ℂ) := shiftKernel β ((r : ℂ) ^ 2) z *
    qGegenbauer β ((r : ℂ) ^ 2) m z * qGegenbauer β ((r : ℂ) ^ 2) n (z / r) / z
  have hA (z : ℂ) (hzr : r ≤ ‖z‖) (hz1 : ‖z‖ ≤ 1) : AnalyticAt ℂ F z := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hr0.trans_le hzr)
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
    have hQm : AnalyticAt ℂ (qGegenbauer β ((r : ℂ) ^ 2) m) z :=
      analyticAt_qGegenbauer β ((r : ℂ) ^ 2) m hz0
    have hQn : AnalyticAt ℂ (fun w : ℂ => qGegenbauer β ((r : ℂ) ^ 2) n (w / r)) z :=
      (analyticAt_qGegenbauer β ((r : ℂ) ^ 2) n (z := z / (r : ℂ))
        (div_ne_zero hz0 hrC)).comp
          (f := fun w : ℂ => w / r) (analyticAt_id.div_const)
    exact (((analyticAt_shiftKernel hβ hr0 hr1 hzr hz1).mul hQm).mul hQn).div
      analyticAt_id hz0
  have hscale (H : ℂ → ℂ) : (∮ z in C(0, r), H z / z) =
      ∮ z in C(0, 1), H ((r : ℂ) * z) / z := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      circleIntegral.integral_inv_smul_eq_integral_unit hr0.ne' H
  have hcircle : (∮ z in C(0, 1), F z) = ∮ z in C(0, r), F z := by
    apply circleIntegral_eq_of_differentiable_on_annulus_off_countable hr0 hr1.le
      (s := ∅) countable_empty
    · intro z hz
      have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz.1
      have hzr : r ≤ ‖z‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2
      exact (hA z hzr hz1).continuousAt.continuousWithinAt
    · intro z hz
      have hz1 : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz.1.1
      have hzr : r < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hz.1.2
      exact (hA z hzr.le hz1.le).differentiableAt
  calc
    _ = ∮ z in C(0, r), F z := by
      dsimp only [F]
      rw [hscale]
      apply circleIntegral.integral_congr zero_le_one
      intro z _
      have harg : (r : ℂ) * z / r = z := by
        field_simp [ofReal_ne_zero.mpr hr0.ne']
      dsimp only
      rw [harg]
    _ = _ := hcircle.symm
/-- The canceled shifted products satisfy the two Pearson factor identities on the circle. -/
private theorem shiftKernel_mul_factors {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (1 - z ^ 2) * shiftKernel β ((r : ℂ) ^ 2) ((r : ℂ) * z) =
        (1 - β * z ^ 2) * weight β ((r : ℂ) ^ 2) z ∧
      (1 - z ^ 2) * shiftKernel β ((r : ℂ) ^ 2) z =
        (β - z ^ 2) * weight β ((r : ℂ) ^ 2) z := by
  let q : ℂ := (r : ℂ) ^ 2
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hnon (w : ℂ) (hw : ‖w‖ ≤ 1) : qPochhammerInf (β * w) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ) hq
  have hzsq : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hzisq : ‖z⁻¹ ^ 2‖ = 1 := by rw [norm_pow, norm_inv, hz, inv_one, one_pow]
  have hden₁ := hnon (z ^ 2) hzsq.le
  have hden₂ := hnon (z⁻¹ ^ 2) hzisq.le
  have hden₃ := hnon (q * z ^ 2) (by rw [norm_mul, hzsq, mul_one]; exact hq.le)
  have hden₄ := hnon (q * z⁻¹ ^ 2) (by rw [norm_mul, hzisq, mul_one]; exact hq.le)
  have hsq : ((r : ℂ) * z) ^ 2 = q * z ^ 2 := by rw [mul_pow]
  have hi : q * ((r : ℂ) * z)⁻¹ ^ 2 = z⁻¹ ^ 2 := by
    dsimp [q]
    field_simp [hrC, hz0]
  have hb₂ : β * q * ((r : ℂ) * z)⁻¹ ^ 2 = β * z⁻¹ ^ 2 := by rw [mul_assoc, hi]
  have hkernel : shiftKernel β q ((r : ℂ) * z) =
      qPochhammerInf (q * z ^ 2) q * qPochhammerInf (z⁻¹ ^ 2) q /
        (qPochhammerInf (β * (q * z ^ 2)) q * qPochhammerInf (β * z⁻¹ ^ 2) q) := by
    simp only [shiftKernel, hsq, hi, hb₂]
  have hP₀ : qPochhammerInf (z ^ 2) q =
      (1 - z ^ 2) * qPochhammerInf (q * z ^ 2) q := by
    rw [qPochhammerInf_shift (a := z ^ 2) hq, mul_comm (z ^ 2) q]
  have hP₁ : qPochhammerInf (z⁻¹ ^ 2) q =
      (1 - z⁻¹ ^ 2) * qPochhammerInf (q * z⁻¹ ^ 2) q := by
    rw [qPochhammerInf_shift (a := z⁻¹ ^ 2) hq, mul_comm (z⁻¹ ^ 2) q]
  have hB₀ : qPochhammerInf (β * z ^ 2) q =
      (1 - β * z ^ 2) * qPochhammerInf (β * (q * z ^ 2)) q := by
    rw [qPochhammerInf_shift (a := β * z ^ 2) hq]
    congr 2
    ring
  have hB₁ : qPochhammerInf (β * z⁻¹ ^ 2) q =
      (1 - β * z⁻¹ ^ 2) * qPochhammerInf (β * (q * z⁻¹ ^ 2)) q := by
    rw [qPochhammerInf_shift (a := β * z⁻¹ ^ 2) hq]
    congr 2
    ring
  have hRatio (x y U V A B C D : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
      (hC : C = x * U) (hD' : D = y * A) :
      x * (U * V / (A * B)) = y * (C * V / (D * B)) := by
    field_simp [hA, hB, hD]
    rw [hC, hD']
    ring
  have hRatio' (x y c d U V A B C D : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
      (hC : C = c * V) (hD' : D = d * B) (hxy : x * d = y * c) :
      x * (U * V / (A * B)) = y * (U * C / (A * D)) := by
    field_simp [hA, hB, hD]
    rw [hC, hD']
    linear_combination (U * V * B) * hxy
  constructor
  · rw [hkernel]
    dsimp only [weight]
    exact hRatio _ _ _ _ _ _ _ _ hden₃ hden₂ hden₁ hP₀ hB₀
  · dsimp only [shiftKernel, weight]
    simp only [mul_assoc]
    exact hRatio' _ _ _ _ _ _ _ _ _ _ hden₁ hden₄ hden₂ hP₁ hB₁ (by
      field_simp [hz0]
      ring)
/-- The Rogers eigen-equation after multiplying by its nonsingular contour weight. -/
private theorem qGegenbauer_difference_equation_weight {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (r : ℂ) ^ n * (shiftKernel β ((r : ℂ) ^ 2) ((r : ℂ) * z) *
        qGegenbauer β ((r : ℂ) ^ 2) n ((r : ℂ) * z) +
      shiftKernel β ((r : ℂ) ^ 2) z * qGegenbauer β ((r : ℂ) ^ 2) n (z / r)) =
      (1 + β * ((r : ℂ) ^ 2) ^ n) * weight β ((r : ℂ) ^ 2) z *
        qGegenbauer β ((r : ℂ) ^ 2) n z := by
  let q : ℂ := (r : ℂ) ^ 2
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  by_cases hsq : z ^ 2 = 1
  · have hzisq : z⁻¹ ^ 2 = 1 := by rw [inv_pow, hsq, inv_one]
    have hP : qPochhammerInf 1 q = 0 := by
      rw [qPochhammerInf_shift hq]
      simp only [sub_self, zero_mul]
    have hi : q * ((r : ℂ) * z)⁻¹ ^ 2 = z⁻¹ ^ 2 := by
      dsimp [q]
      field_simp [hrC, hz0]
    have hK : shiftKernel β q ((r : ℂ) * z) = 0 := by
      simp only [shiftKernel, hi, hzisq, hP, mul_zero, zero_div]
    dsimp only [q] at hK hP
    rw [hK]
    simp only [shiftKernel, weight, hsq, hzisq, hP, zero_mul, mul_zero, zero_div, zero_add]
  · have hp := shiftKernel_mul_factors hβ hr0 hr1 hz
    have he := qGegenbauer_difference_equation_mul hq (r := (r : ℂ)) rfl hrC hz0 β n
    apply mul_left_cancel₀ (sub_ne_zero.mpr (fun h => hsq h.symm) : 1 - z ^ 2 ≠ 0)
    linear_combination weight β q z * he +
      (r : ℂ) ^ n * qGegenbauer β q n ((r : ℂ) * z) * hp.1 +
      (r : ℂ) ^ n * qGegenbauer β q n (z / r) * hp.2
/-- The paired weight is analytic wherever its denominator and Laurent variable are nonzero. -/
private theorem analyticAt_weight {β q z : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hd : qPochhammerInf (β * z ^ 2) q * qPochhammerInf (β * z⁻¹ ^ 2) q ≠ 0) :
    AnalyticAt ℂ (weight β q) z := by
  have hP (w : ℂ) : AnalyticAt ℂ (fun a => qPochhammerInf a q) w :=
    (differentiable_qPochhammerInf_left hq).analyticAt w
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹ ^ 2) z := (analyticAt_id.inv hz0).pow 2
  exact (((hP _).comp (analyticAt_id.pow 2)).mul ((hP _).comp hi)).div
    (((hP _).comp (analyticAt_const.mul (analyticAt_id.pow 2))).mul
      ((hP _).comp (analyticAt_const.mul hi))) hd
/-- The Rogers spectral values at different natural degrees are distinct. -/
private theorem eigenvalue_ne {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {m n : ℕ} (hmn : m ≠ n) :
    (1 + β * ((r : ℂ) ^ 2) ^ m) / (r : ℂ) ^ m ≠
      (1 + β * ((r : ℂ) ^ 2) ^ n) / (r : ℂ) ^ n := by
  intro he
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hx := (div_eq_div_iff (pow_ne_zero m hrC) (pow_ne_zero n hrC)).mp he
  have hs (k : ℕ) : ((r : ℂ) ^ 2) ^ k = ((r : ℂ) ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
  rw [hs m, hs n] at hx
  have hfactor : ((r : ℂ) ^ n - (r : ℂ) ^ m) *
      (1 - β * (r : ℂ) ^ m * (r : ℂ) ^ n) = 0 := by
    linear_combination hx
  have hnorm : ‖β * (r : ℂ) ^ m * (r : ℂ) ^ n‖ < 1 := by
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg β) (pow_nonneg hr0.le m))
      (pow_le_one₀ hr0.le hr1.le)).trans
        (mul_le_of_le_one_right (norm_nonneg β) (pow_le_one₀ hr0.le hr1.le))).trans_lt hβ
  have hlast : 1 - β * (r : ℂ) ^ m * (r : ℂ) ^ n ≠ 0 := by
    intro h
    have hv : β * (r : ℂ) ^ m * (r : ℂ) ^ n = 1 := (sub_eq_zero.mp h).symm
    rw [hv, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hpowC := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hlast)
  have hpowR : r ^ n = r ^ m := by exact_mod_cast hpowC
  exact hmn ((pow_right_injective₀ hr0 hr1.ne) hpowR).symm
set_option maxHeartbeats 1000000 in
/-- The Rogers bilinear contour vanishes at distinct degrees. -/
private theorem integral_weight_mul_eq_zero {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {m n : ℕ} (hmn : m ≠ n) :
    (∮ z in C(0, 1), weight β ((r : ℂ) ^ 2) z *
      qGegenbauer β ((r : ℂ) ^ 2) m z * qGegenbauer β ((r : ℂ) ^ 2) n z / z) = 0 := by
  let q : ℂ := (r : ℂ) ^ 2
  let C (k : ℕ) (z : ℂ) := qGegenbauer β q k z
  let J (k l : ℕ) := ∮ z in C(0, 1), shiftKernel β q z * C k z * C l (z / r) / z
  let B (k l : ℕ) := ∮ z in C(0, 1), weight β q z * C k z * C l z / z
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hJ (k l : ℕ) : CircleIntegrable
      (fun z => shiftKernel β q z * C k z * C l (z / r) / z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hdiv : AnalyticAt ℂ (fun w : ℂ => w / (r : ℂ)) z :=
      analyticAt_id.div_const
    have hC : AnalyticAt ℂ (fun z => C l (z / r)) z :=
      (analyticAt_qGegenbauer β q l (div_ne_zero hz0 hrC)).comp (f := fun w : ℂ => w / (r : ℂ)) hdiv
    exact ((((analyticAt_shiftKernel hβ hr0 hr1 (by rw [hz1]; exact hr1.le)
      (by rw [hz1])).mul (analyticAt_qGegenbauer β q k hz0)).mul hC).div
        analyticAt_id hz0).continuousAt.continuousWithinAt
  have hL (k l : ℕ) : CircleIntegrable
      (fun z => shiftKernel β q ((r : ℂ) * z) * C k ((r : ℂ) * z) * C l z / z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hrz : ‖(r : ℂ) * z‖ = r := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]
    have hK : AnalyticAt ℂ (fun z => shiftKernel β q ((r : ℂ) * z)) z :=
      (analyticAt_shiftKernel hβ hr0 hr1 (by rw [hrz])
        (by rw [hrz]; exact hr1.le)).comp (analyticAt_const.mul analyticAt_id)
    have hC : AnalyticAt ℂ (fun z => C k ((r : ℂ) * z)) z :=
      (analyticAt_qGegenbauer β q k (mul_ne_zero hrC hz0)).comp
        (analyticAt_const.mul analyticAt_id)
    exact (((hK.mul hC).mul (analyticAt_qGegenbauer β q l hz0)).div
      analyticAt_id hz0).continuousAt.continuousWithinAt
  have hspec (k l : ℕ) : (r : ℂ) ^ k * (J k l + J l k) = (1 + β * q ^ k) * B k l := by
    have hpoint : (∮ z in C(0, 1), (r : ℂ) ^ k *
        (shiftKernel β q ((r : ℂ) * z) * C k ((r : ℂ) * z) * C l z / z +
          shiftKernel β q z * C k (z / r) * C l z / z)) =
        ∮ z in C(0, 1), (1 + β * q ^ k) * (weight β q z * C k z * C l z / z) := by
      apply circleIntegral.integral_congr zero_le_one
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
      have he := qGegenbauer_difference_equation_weight hβ hr0 hr1 hz1 k
      dsimp only [C, q]
      linear_combination (qGegenbauer β ((r : ℂ) ^ 2) l z / z) * he
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul] at hpoint
    have hrev : (∮ z in C(0, 1), shiftKernel β q z * C k (z / r) * C l z / z) = J l k := by
      apply circleIntegral.integral_congr zero_le_one
      intro z _
      dsimp only
      ring
    have hrevI : CircleIntegrable
        (fun z => shiftKernel β q z * C k (z / r) * C l z / z) 0 1 := by
      apply (hJ l k).congr_codiscreteWithin
      exact Filter.Eventually.of_forall (fun z => by dsimp only; ring)
    rw [circleIntegral.integral_add (hL k l) hrevI, hrev] at hpoint
    have ht := integral_shiftKernel_mul_shift hβ hr0 hr1 k l
    dsimp only [C, q, J, B] at hpoint ⊢
    rw [ht] at hpoint
    exact hpoint
  have hsym : B n m = B m n := by
    apply circleIntegral.integral_congr zero_le_one
    intro z _
    dsimp only
    ring
  have he₁ := hspec m n
  have he₂ := hspec n m
  rw [hsym, add_comm (J n m)] at he₂
  have hm : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m hrC
  have hn : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n hrC
  have hdiff := eigenvalue_ne hβ hr0 hr1 hmn
  have hz : ((1 + β * q ^ m) / (r : ℂ) ^ m -
      (1 + β * q ^ n) / (r : ℂ) ^ n) * B m n = 0 := by
    field_simp [hm, hn]
    linear_combination (r : ℂ) ^ m * he₂ - (r : ℂ) ^ n * he₁
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdiff)
/-- The Rogers paired-weight angular integral vanishes at distinct degrees. -/
private theorem integral_weight_exp_mul_eq_zero {β : ℂ} (hβ : ‖β‖ < 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {m n : ℕ} (hmn : m ≠ n) :
    (∫ θ in (0 : ℝ)..Real.pi, weight β ((r : ℂ) ^ 2) (exp (I * θ)) *
      qGegenbauer β ((r : ℂ) ^ 2) m (exp (I * θ)) *
        qGegenbauer β ((r : ℂ) ^ 2) n (exp (I * θ))) = 0 := by
  let q : ℂ := (r : ℂ) ^ 2
  let F (z : ℂ) := weight β q z * qGegenbauer β q m z * qGegenbauer β q n z
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  have hF : ContinuousOn F (sphere 0 1) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hd₁ : qPochhammerInf (β * z ^ 2) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (by simpa [norm_mul, norm_pow, hz1] using hβ) hq
    have hd₂ : qPochhammerInf (β * z⁻¹ ^ 2) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (by simpa [norm_mul, norm_pow, norm_inv, hz1]
        using hβ) hq
    exact (((analyticAt_weight hq hz0 (mul_ne_zero hd₁ hd₂)).mul
      (analyticAt_qGegenbauer β q m hz0)).mul
        (analyticAt_qGegenbauer β q n hz0)).continuousAt.continuousWithinAt
  have hinv (z : ℂ) (_ : ‖z‖ = 1) : F z⁻¹ = F z := by
    dsimp only [F]
    rw [qGegenbauer_inv, qGegenbauer_inv]
    simp only [weight, inv_inv, mul_comm]
  have hh : (∮ z in C(0, 1), F z / z) =
      2 * I * ∫ θ in (0 : ℝ)..Real.pi, F (exp (I * θ)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      circleIntegral.integral_inv_smul_eq_two_I_smul_integral F hF hinv
  have hz := integral_weight_mul_eq_zero hβ hr0 hr1 hmn
  rw [hz] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
/-- The Laurent weight is the paired shifted-factorial weight at a real angle. -/
private theorem weight_exp (β q : ℂ) (θ : ℝ) :
    weight β q (exp (I * θ)) =
      DLMF.QHypergeometric.pairedShiftedFactorial 1 q (2 * θ) /
        DLMF.QHypergeometric.pairedShiftedFactorial β q (2 * θ) := by
  have hs : exp (I * θ) ^ 2 = exp (I * ((2 * θ : ℝ) : ℂ)) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hi : (exp (I * θ))⁻¹ ^ 2 = exp (-I * ((2 * θ : ℝ) : ℂ)) := by
    rw [inv_pow, hs, ← exp_neg]
    congr 1
    ring
  simp only [weight, DLMF.QHypergeometric.pairedShiftedFactorial_def, one_mul, hs, hi]
end RogersContour

open RogersContour in
/-- Rogers orthogonality with paired products for a real base and complex parameter.
This is stronger than DLMF, which assumes a real parameter and uses a squared-norm weight. -/
@[dlmf 18.28.E15 "stronger than DLMF: complex parameter and paired-product weight"]
theorem qGegenbauer_orthogonal' {β : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : ‖β‖ < 1) {m n : ℕ} (hmn : m ≠ n) :
    (∫ θ in (0 : ℝ)..Real.pi, qGegenbauer β q m (exp (I * θ)) *
      qGegenbauer β q n (exp (I * θ)) *
        (DLMF.QHypergeometric.pairedShiftedFactorial 1 q (2 * θ) /
          DLMF.QHypergeometric.pairedShiftedFactorial β q (2 * θ))) = 0 := by
  have hr0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hr1 : Real.sqrt q < 1 := by
    nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_nonneg q]
  have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq0.le
  have ht := integral_weight_exp_mul_eq_zero hβ hr0 hr1 hmn
  rw [hs] at ht
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [weight_exp]
  ring

end DLMF.OrthogonalPolynomials
