/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Joukowski coordinates for ellipses with foci zero and one

The branch and locus formulas used for convergence domains of Heun Jacobi series,
from Kristensson, *Second Order Differential Equations*, Appendix D and §8.4. The outer
inverse coordinate `outerInverse z = (√(1 - 1/z) + 1) / (√(1 - 1/z) - 1)` (principal root)
maps the complement of the focal segment `[0, 1]` to the exterior of the unit disc; its
modulus levels are the confocal ellipses `‖z‖ + ‖z - 1‖ = const`. The `focalRatio` extends
the reciprocal modulus continuously across the segment.

## Main results

* `Complex.Joukowski.norm_outerInverse_gt_one`, `eq_joukowski_outerInverse`,
  `norm_add_norm_sub_one`: Lemma D.1.
* `Complex.Joukowski.ellipseParametrization_coordinates`: the ellipse in coordinates.
* `Complex.Joukowski.focalRatio_eq_one_iff`, `focalRatio_gt_iff`: the extended ratio.
* `Complex.norm_sub_eq_radius_iff`, `Complex.norm_sub_eq_mul_norm_sub_iff`,
  `Complex.norm_sub_eq_norm_sub_iff_re`: circles, Apollonius circles and bisectors.
-/

public section

open Set
open scoped Real

noncomputable section

namespace Complex.Joukowski

/-- Kristensson, Appendix D, Lemma D.1: the outer inverse coordinate for the focal
segment `[0,1]`. The square root is principal; assertions below exclude the segment. -/
def outerInverse (z : ℂ) : ℂ := (Complex.sqrt (1 - z⁻¹) + 1) /
  (Complex.sqrt (1 - z⁻¹) - 1)

/-- The formula for the outer inverse coordinate, Kristensson, Lemma D.1. -/
theorem outerInverse_def (z : ℂ) : outerInverse z =
    (Complex.sqrt (1 - z⁻¹) + 1) / (Complex.sqrt (1 - z⁻¹) - 1) := by
  unfold outerInverse; rfl

/-- Kristensson, Lemma D.1: off the focal segment the principal root has positive
real part, so the outer inverse has modulus strictly greater than one. -/
theorem norm_outerInverse_gt_one {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    1 < ‖outerInverse z‖ := by
  sorry

/-- Kristensson, Appendix D: inversion of the Joukowski coordinate. -/
theorem eq_joukowski_outerInverse {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    z = (2 - outerInverse z - (outerInverse z)⁻¹) / 4 := by
  sorry

/-- Kristensson, Lemma D.1: the sum of the distances to the foci in the inverse
coordinate. This identifies its level curves with ellipses. -/
theorem norm_add_norm_sub_one {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ‖z‖ + ‖z - 1‖ = (‖outerInverse z‖ + ‖outerInverse z‖⁻¹) / 2 := by
  sorry

/-- Kristensson, Lemma D.1: equality of inverse-coordinate moduli is precisely
equality of the sums of focal distances. -/
theorem norm_outerInverse_eq_iff {a z : ℂ}
    (ha : a ∉ segment ℝ (0 : ℂ) 1) (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ‖outerInverse z‖ = ‖outerInverse a‖ ↔ ‖z‖ + ‖z - 1‖ = ‖a‖ + ‖a - 1‖ := by
  sorry

/-- Kristensson, Lemma D.1: strict modulus comparison is the interior comparison
of the corresponding confocal ellipses. -/
theorem norm_outerInverse_lt_iff {a z : ℂ}
    (ha : a ∉ segment ℝ (0 : ℂ) 1) (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ‖outerInverse z‖ < ‖outerInverse a‖ ↔ ‖z‖ + ‖z - 1‖ < ‖a‖ + ‖a - 1‖ := by
  sorry

/-- Kristensson, Appendix D, pp. 157–158, 205–208: the elliptic parametrization
obtained by restricting the Joukowski map to a circle of radius `R`. -/
@[expose] def ellipseParametrization (R t : ℝ) : ℂ :=
  (2 - R * Complex.exp (t * I) - R⁻¹ * Complex.exp (-t * I)) / 4

/-- The formula for the ellipse parametrization, Kristensson, Appendix D. -/
theorem ellipseParametrization_def (R t : ℝ) :
    ellipseParametrization R t =
      (2 - R * Complex.exp (t * I) - R⁻¹ * Complex.exp (-t * I)) / 4 := rfl

/-- Kristensson, Appendix D: the real and imaginary coordinates give center
`1/2` and semiaxes `(R + R⁻¹)/4`, `(R - R⁻¹)/4` when `R > 1`. -/
theorem ellipseParametrization_coordinates (R t : ℝ) :
    (ellipseParametrization R t).re = 1 / 2 - (R + R⁻¹) / 4 * Real.cos t ∧
      (ellipseParametrization R t).im = -(R - R⁻¹) / 4 * Real.sin t := by
  rw [ellipseParametrization_def]
  have h1 : Complex.exp (t * I) = Real.cos t + Real.sin t * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have h2 : Complex.exp (-t * I) = Real.cos t - Real.sin t * I := by
    rw [← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      ofReal_neg]; ring
  rw [h1, h2]
  constructor
  · simp [div_ofNat_re, cos_ofReal_re]; ring
  · simp [div_ofNat_im, sin_ofReal_re]; ring

/-- Kristensson, Appendix D: the parametrization traverses the complete ellipse
with foci `0,1` and prescribed sum of focal distances. -/
theorem exists_ellipseParametrization_iff {R : ℝ} (hR : 1 < R) (z : ℂ) :
    (∃ t ∈ Icc 0 (2 * Real.pi), z = ellipseParametrization R t) ↔
      ‖z‖ + ‖z - 1‖ = (R + R⁻¹) / 2 := by
  sorry


/-- The reciprocal outer Joukowski modulus, extended continuously across the focal
segment by the value one. The focal-distance formula avoids choosing a square-root
branch at a focus. Kristensson, Appendix D, Lemma D.1, pp. 205–208. -/
def focalRatio (z : ℂ) : ℝ :=
  ‖z‖ + ‖z - 1‖ - Real.sqrt ((‖z‖ + ‖z - 1‖) ^ 2 - 1)

/-- The defining focal-distance formula for the continuous ratio. -/
theorem focalRatio_def (z : ℂ) : focalRatio z =
    ‖z‖ + ‖z - 1‖ - Real.sqrt ((‖z‖ + ‖z - 1‖) ^ 2 - 1) := by
  unfold focalRatio; rfl

/-- The focal ratio is continuous even at the segment and its two foci. -/
theorem continuous_focalRatio : Continuous focalRatio := by
  unfold focalRatio
  fun_prop

/-- The ratio equals one at the first focus. -/
@[simp] theorem focalRatio_zero : focalRatio 0 = 1 := by
  simp [focalRatio]

/-- The ratio equals one at the second focus. -/
@[simp] theorem focalRatio_one : focalRatio 1 = 1 := by
  simp [focalRatio]

/-- Off the focal segment this is exactly the reciprocal outer inverse modulus.
Kristensson, Appendix D, Lemma D.1, pp. 205–208. -/
theorem focalRatio_eq_inv_norm_outerInverse {z : ℂ}
    (hz : z ∉ segment ℝ (0 : ℂ) 1) : focalRatio z = ‖outerInverse z‖⁻¹ := by
  sorry

/-- The focal segment is precisely the level set on which the extended ratio is one.
Kristensson, Appendix D, Lemma D.1, pp. 205–208. -/
theorem focalRatio_eq_one_iff (z : ℂ) :
    focalRatio z = 1 ↔ z ∈ segment ℝ (0 : ℂ) 1 := by
  sorry

/-- The extended ratio is positive and at most one everywhere. By `focalRatio_eq_one_iff`,
the value one is attained exactly on the focal segment. Kristensson, Appendix D, Lemma D.1, pp.
205–208. -/
theorem focalRatio_pos_and_le_one (z : ℂ) :
    0 < focalRatio z ∧ focalRatio z ≤ 1 := by
  sorry

/-- The interior comparison includes the complete focal segment without excluding
its endpoints. Kristensson, Appendix D, Lemma D.1, pp. 205–208. -/
theorem focalRatio_gt_iff {a : ℂ} (ha : a ∉ segment ℝ (0 : ℂ) 1) (z : ℂ) :
    focalRatio a < focalRatio z ↔ ‖z‖ + ‖z - 1‖ < ‖a‖ + ‖a - 1‖ := by
  sorry


end Complex.Joukowski

namespace Complex

/-- Kristensson, Appendix D, (D.1)–(D.2): the equation of a circle, including
a circle of radius zero, written using conjugation. -/
theorem norm_sub_eq_radius_iff {z c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z - c‖ = r ↔ z * star z - star c * z - c * star z +
      (‖c‖ ^ 2 : ℝ) - (r ^ 2 : ℝ) = 0 := by
  have hid : z * star z - star c * z - c * star z + (‖c‖ ^ 2 : ℝ) - (r ^ 2 : ℝ) =
      ((‖z - c‖ ^ 2 - r ^ 2 : ℝ) : ℂ) := by
    have e1 : (z - c) * star (z - c) = ((‖z - c‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_def, mul_conj, normSq_eq_norm_sq]
    have e2 : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_def, mul_conj, normSq_eq_norm_sq]
    rw [ofReal_sub, ← e1, ← e2, star_sub]
    ring
  rw [hid, ofReal_eq_zero, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr]

/-- Kristensson, Appendix D, (D.3): the Apollonius circle for a distance ratio
different from one. -/
theorem norm_sub_eq_mul_norm_sub_iff {a b z : ℂ} {k : ℝ}
    (hk : 0 < k) (hk1 : k ≠ 1) :
    ‖z - a‖ = k * ‖z - b‖ ↔
      ‖z - (a - (k : ℂ) ^ 2 * b) / (1 - (k : ℂ) ^ 2)‖ =
        k * ‖a - b‖ / |1 - k ^ 2| := by
  have hd : (1 - k ^ 2 : ℝ) ≠ 0 := by
    intro h
    have : (k - 1) * (k + 1) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h' | h'
    · exact hk1 (by linarith)
    · linarith
  have hdC : (1 - (k : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  have hw : ‖z - (a - (k : ℂ) ^ 2 * b) / (1 - (k : ℂ) ^ 2)‖ =
      ‖((1 - k ^ 2 : ℝ) : ℂ) * z - (a - (k : ℂ) ^ 2 * b)‖ / |1 - k ^ 2| := by
    rw [eq_div_iff (abs_ne_zero.mpr hd), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
    congr 1
    push_cast
    field_simp
  have key : ‖((1 - k ^ 2 : ℝ) : ℂ) * z - (a - (k : ℂ) ^ 2 * b)‖ ^ 2 - k ^ 2 * ‖a - b‖ ^ 2 =
      (1 - k ^ 2) * (‖z - a‖ ^ 2 - k ^ 2 * ‖z - b‖ ^ 2) := by
    rw [show (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im]
    ring
  rw [hw, div_left_inj₀ (abs_ne_zero.mpr hd),
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    mul_pow, mul_pow]
  constructor <;> intro h
  · rw [h, sub_self, mul_zero, sub_eq_zero] at key
    exact key
  · rw [h, sub_self] at key
    have := (mul_eq_zero.mp key.symm).resolve_left hd
    linarith

/-- Kristensson, Appendix D, (D.3): the unit distance-ratio locus is the
perpendicular bisector, expressed by its real inner product equation. -/
theorem norm_sub_eq_norm_sub_iff_re (a b z : ℂ) :
    ‖z - a‖ = ‖z - b‖ ↔
      ((z - (a + b) / 2) * star (b - a)).re = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, mul_re, star_def, conj_re, conj_im, add_re, add_im, div_ofNat_re,
    div_ofNat_im]
  constructor <;> intro h <;> linarith

end Complex
