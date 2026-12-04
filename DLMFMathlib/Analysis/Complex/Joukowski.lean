/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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

private theorem real_mem_focalSegment_iff (x : ℝ) :
    (x : ℂ) ∈ segment ℝ (0 : ℂ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add, Complex.real_smul, mul_one]
  exact ⟨fun ⟨y, hy, hyx⟩ => ofReal_injective hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩

private theorem eq_of_mem_focalSegment {z : ℂ} (hz : z ∈ segment ℝ (0 : ℂ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, (x : ℂ) = z := by
  rw [segment_eq_image] at hz
  simpa only [smul_zero, zero_add, Complex.real_smul, mul_one, mem_image] using hz

private theorem sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Complex.sqrt, pow_two, ← cpow_add _ _ hz, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,
    cpow_one]

private theorem sqrt_one_sub_inv_re_pos {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    0 < (Complex.sqrt (1 - z⁻¹)).re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  by_cases hzI : z.im = 0
  · have hForm : z = ((z.re : ℝ) : ℂ) := by
      exact Complex.ext (by simp) (by simp [hzI])
    have hre : z.re < 0 ∨ 1 < z.re := by
      by_contra! h
      exact hz (hForm ▸ (real_mem_focalSegment_iff _).2 h)
    have hpos : 0 < 1 - (z.re)⁻¹ := by
      rcases hre with hr | hr
      · linarith [inv_lt_zero'.mpr hr]
      · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
    have hreal : (1 - z⁻¹).re = 1 - (z.re)⁻¹ := by
      nth_rw 1 [hForm]
      simp only [← ofReal_inv, ← ofReal_one, ← ofReal_sub, ofReal_re]
    linarith [norm_nonneg (1 - z⁻¹)]
  · have him : (1 - z⁻¹).im ≠ 0 := by
      rw [sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
      have hz₀ : z ≠ 0 := fun h => hzI (by simpa only [zero_im] using congrArg Complex.im h)
      exact div_ne_zero hzI (normSq_pos.mpr hz₀).ne'
    have hh := Complex.sq_norm_sub_sq_re (1 - z⁻¹)
    have hlt : -(1 - z⁻¹).re < ‖1 - z⁻¹‖ := by
      by_contra! h
      have hh₂ := pow_le_pow_left₀ (norm_nonneg (1 - z⁻¹)) h 2
      nlinarith [sq_pos_of_ne_zero him]
    linarith

private theorem sqrt_one_sub_inv_ne_one {z : ℂ} (hz : z ≠ 0) :
    Complex.sqrt (1 - z⁻¹) ≠ 1 := by
  intro h
  have he := sqrt_sq (1 - z⁻¹)
  rw [h, one_pow, eq_comm, sub_eq_self] at he
  exact inv_ne_zero hz he

/-- The outer inverse coordinate is continuous off the focal segment. -/
theorem continuousAt_outerInverse {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ContinuousAt outerInverse z := by
  have hz₀ : z ≠ 0 := fun h => hz (h ▸ left_mem_segment ℝ (0 : ℂ) 1)
  have hs : 1 - z⁻¹ ∈ slitPlane := by
    by_cases hi : (1 - z⁻¹).im = 0
    · left
      by_contra! h
      have hp := sqrt_one_sub_inv_re_pos hz
      rw [Complex.sqrt, cpow_inv_two_re, ← abs_re_eq_norm.mpr hi, abs_of_nonpos h,
        neg_add_cancel, zero_div, Real.sqrt_zero] at hp
      exact lt_irrefl _ hp
    · exact Or.inr hi
  have hc : ContinuousAt (fun w : ℂ => 1 - w⁻¹) z :=
    continuousAt_const.sub (continuousAt_id.inv₀ hz₀)
  have hS : ContinuousAt (fun w : ℂ => Complex.sqrt (1 - w⁻¹)) z := by
    simp only [Complex.sqrt]
    exact hc.cpow continuousAt_const hs
  exact (hS.add continuousAt_const).div (hS.sub continuousAt_const)
    (sub_ne_zero.mpr (sqrt_one_sub_inv_ne_one hz₀))

/-- Kristensson, Lemma D.1: off the focal segment the principal root has positive
real part, so the outer inverse has modulus strictly greater than one. -/
theorem norm_outerInverse_gt_one {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    1 < ‖outerInverse z‖ := by
  have hz₀ : z ≠ 0 := fun h => hz (h ▸ left_mem_segment ℝ (0 : ℂ) 1)
  let w := Complex.sqrt (1 - z⁻¹)
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr (sqrt_one_sub_inv_ne_one hz₀)
  rw [outerInverse_def, norm_div, one_lt_div (norm_pos_iff.mpr hw)]
  change ‖w - 1‖ < ‖w + 1‖
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im,
    add_zero, sub_zero]
  nlinarith [sqrt_one_sub_inv_re_pos hz]

/-- Kristensson, Appendix D: inversion of the Joukowski coordinate. -/
theorem eq_joukowski_outerInverse {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    z = (2 - outerInverse z - (outerInverse z)⁻¹) / 4 := by
  have hz₀ : z ≠ 0 := fun h => hz (h ▸ left_mem_segment ℝ (0 : ℂ) 1)
  let w := Complex.sqrt (1 - z⁻¹)
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr (sqrt_one_sub_inv_ne_one hz₀)
  have hw' : w + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at he
    linarith [sqrt_one_sub_inv_re_pos hz]
  have hsq : w ^ 2 = 1 - z⁻¹ := sqrt_sq _
  rw [outerInverse_def, inv_div]
  change z = (2 - (w + 1) / (w - 1) - (w - 1) / (w + 1)) / 4
  field_simp [hw, hw']
  have hh := mul_inv_cancel₀ hz₀
  linear_combination 4 * z * hsq - 4 * hh

private theorem norm_sum_joukowski {w : ℂ} (hw : w ≠ 0) :
    let z := (2 - w - w⁻¹) / 4
    ‖z‖ + ‖z - 1‖ = (‖w‖ + ‖w‖⁻¹) / 2 := by
  let z := (2 - w - w⁻¹) / 4
  have hz : z = -(w - 1) ^ 2 / (4 * w) := by
    dsimp only [z]
    field_simp [hw]
    ring
  have hz' : z - 1 = -(w + 1) ^ 2 / (4 * w) := by
    dsimp only [z]
    field_simp [hw]
    ring
  have hs : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, sub_re, add_im, sub_im, one_re, one_im,
      add_zero, sub_zero]
    ring
  change ‖z‖ + ‖z - 1‖ = _
  rw [hz', hz]
  simp only [norm_div, norm_neg, norm_pow, norm_mul, norm_ofNat]
  field_simp [norm_ne_zero_iff.mpr hw]
  linear_combination 2 * hs

private theorem strictMonoOn_outer_modulus_sum :
    StrictMonoOn (fun r : ℝ => (r + r⁻¹) / 2) (Ioi 1) := by
  intro x hx y hy hxy
  change 1 < x at hx
  change 1 < y at hy
  have hxy' : 1 < x * y := by nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  have hpos : 0 < 1 - (x * y)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hxy')
  have he : (y + y⁻¹) / 2 - (x + x⁻¹) / 2 = (y - x) * (1 - (x * y)⁻¹) / 2 := by
    rw [mul_inv]
    field_simp [show x ≠ 0 by linarith, show y ≠ 0 by linarith]
    ring
  change (x + x⁻¹) / 2 < (y + y⁻¹) / 2
  exact sub_pos.mp (he ▸ (div_pos (mul_pos (sub_pos.mpr hxy) hpos) two_pos))

/-- Kristensson, Lemma D.1: the sum of the distances to the foci in the inverse
coordinate. This identifies its level curves with ellipses. -/
theorem norm_add_norm_sub_one {z : ℂ} (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ‖z‖ + ‖z - 1‖ = (‖outerInverse z‖ + ‖outerInverse z‖⁻¹) / 2 := by
  have h := norm_outerInverse_gt_one hz
  have hw : outerInverse z ≠ 0 :=
    norm_ne_zero_iff.mp (by positivity)
  have he := norm_sum_joukowski hw
  dsimp only at he
  rwa [← eq_joukowski_outerInverse hz] at he

/-- Kristensson, Lemma D.1: equality of inverse-coordinate moduli is precisely
equality of the sums of focal distances. -/
theorem norm_outerInverse_eq_iff {a z : ℂ}
    (ha : a ∉ segment ℝ (0 : ℂ) 1) (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ‖outerInverse z‖ = ‖outerInverse a‖ ↔ ‖z‖ + ‖z - 1‖ = ‖a‖ + ‖a - 1‖ := by
  rw [norm_add_norm_sub_one ha, norm_add_norm_sub_one hz]
  refine ⟨fun h => by rw [h], ?_⟩
  exact strictMonoOn_outer_modulus_sum.injOn
    (norm_outerInverse_gt_one hz) (norm_outerInverse_gt_one ha)

/-- Kristensson, Lemma D.1: strict modulus comparison is the interior comparison
of the corresponding confocal ellipses. -/
theorem norm_outerInverse_lt_iff {a z : ℂ}
    (ha : a ∉ segment ℝ (0 : ℂ) 1) (hz : z ∉ segment ℝ (0 : ℂ) 1) :
    ‖outerInverse z‖ < ‖outerInverse a‖ ↔ ‖z‖ + ‖z - 1‖ < ‖a‖ + ‖a - 1‖ := by
  rw [norm_add_norm_sub_one ha, norm_add_norm_sub_one hz]
  exact (strictMonoOn_outer_modulus_sum.lt_iff_lt
    (norm_outerInverse_gt_one hz) (norm_outerInverse_gt_one ha)).symm

private theorem one_le_norm_sum (z : ℂ) : 1 ≤ ‖z‖ + ‖z - 1‖ := by
  simpa only [add_sub_cancel, norm_one, norm_sub_rev (1 : ℂ) z] using norm_add_le z (1 - z)

private theorem one_lt_outer_modulus_sum {R : ℝ} (hR : 1 < R) : 1 < (R + R⁻¹) / 2 := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  calc
    1 < 1 + (R - 1) ^ 2 / (2 * R) :=
      lt_add_of_pos_right _ (div_pos (sq_pos_of_pos (sub_pos.mpr hR)) (mul_pos two_pos hR₀))
    _ = (R + R⁻¹) / 2 := by
      field_simp [hR₀.ne']
      ring

private theorem norm_sum_eq_one_iff (z : ℂ) :
    ‖z‖ + ‖z - 1‖ = 1 ↔ z ∈ segment ℝ (0 : ℂ) 1 := by
  constructor
  · intro h
    by_contra hz
    have := one_lt_outer_modulus_sum (norm_outerInverse_gt_one hz)
    rw [← norm_add_norm_sub_one hz, h] at this
    exact lt_irrefl _ this
  · intro hz
    obtain ⟨x, hx, rfl⟩ := eq_of_mem_focalSegment hz
    rw [norm_real, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hx.1, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring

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
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hmap (t : ℝ) :
      let w := (R : ℂ) * exp ((t : ℂ) * I)
      ellipseParametrization R t = (2 - w - w⁻¹) / 4 := by
    dsimp only [ellipseParametrization]
    rw [neg_mul, Complex.exp_neg, mul_inv, ofReal_inv]
  constructor
  · intro ⟨t, _, hz⟩
    rw [hz, hmap t]
    let w := (R : ℂ) * exp ((t : ℂ) * I)
    have hw : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hR₀.ne') (exp_ne_zero _)
    have hn : ‖w‖ = R := by
      simp only [w, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs,
        abs_of_pos hR₀, mul_one]
    simpa only [hn] using norm_sum_joukowski hw
  · intro hz
    have hz' : z ∉ segment ℝ (0 : ℂ) 1 := by
      intro hz'
      have h := (norm_sum_eq_one_iff z).2 hz'
      rw [h] at hz
      exact (one_lt_outer_modulus_sum hR).ne' hz.symm
    let w := outerInverse z
    have hw : 1 < ‖w‖ := norm_outerInverse_gt_one hz'
    have hR' : ‖w‖ = R := strictMonoOn_outer_modulus_sum.injOn hw hR
      ((norm_add_norm_sub_one hz').symm.trans hz)
    let t := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
    have ht : t ∈ Icc 0 (2 * Real.pi) := by
      have hlo := neg_pi_lt_arg w
      have hhi := arg_le_pi w
      dsimp only [t]
      split_ifs with h
      · exact ⟨h, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith [lt_of_not_ge h]⟩
    have hE : exp ((t : ℂ) * I) = exp ((w.arg : ℂ) * I) := by
      dsimp only [t]
      split_ifs with h
      · rfl
      · push_cast
        rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    have hform : (R : ℂ) * exp ((t : ℂ) * I) = w := by
      rw [hE, ← hR']
      exact norm_mul_exp_arg_mul_I w
    refine ⟨t, ht, ?_⟩
    rw [hmap t, hform]
    exact eq_joukowski_outerInverse hz'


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
  let R := ‖outerInverse z‖
  have hR : 1 < R := norm_outerInverse_gt_one hz
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hinv := inv_lt_one_of_one_lt₀ hR
  have hpos : 0 ≤ (R - R⁻¹) / 2 := by linarith
  have he : ((R - R⁻¹) / 2) ^ 2 = ((R + R⁻¹) / 2) ^ 2 - 1 := by
    field_simp [hR₀.ne']
    ring
  have hval : Real.sqrt (((R + R⁻¹) / 2) ^ 2 - 1) = (R - R⁻¹) / 2 := by
    rw [← he, Real.sqrt_sq hpos]
  rw [focalRatio_def, norm_add_norm_sub_one hz]
  change (R + R⁻¹) / 2 - Real.sqrt (((R + R⁻¹) / 2) ^ 2 - 1) = R⁻¹
  rw [hval]
  ring

private theorem focalRatio_eq_inv_sum (z : ℂ) :
    focalRatio z =
      (‖z‖ + ‖z - 1‖ + Real.sqrt ((‖z‖ + ‖z - 1‖) ^ 2 - 1))⁻¹ := by
  let s := ‖z‖ + ‖z - 1‖
  have hs : 1 ≤ s := one_le_norm_sum z
  have h := Real.sq_sqrt (show 0 ≤ s ^ 2 - 1 by nlinarith)
  change s - Real.sqrt (s ^ 2 - 1) = (s + Real.sqrt (s ^ 2 - 1))⁻¹
  rw [← one_div]
  apply (eq_div_iff (by positivity : s + Real.sqrt (s ^ 2 - 1) ≠ 0)).2
  linear_combination -h

/-- The focal segment is precisely the level set on which the extended ratio is one.
Kristensson, Appendix D, Lemma D.1, pp. 205–208. -/
theorem focalRatio_eq_one_iff (z : ℂ) :
    focalRatio z = 1 ↔ z ∈ segment ℝ (0 : ℂ) 1 := by
  rw [← norm_sum_eq_one_iff z, focalRatio_eq_inv_sum, inv_eq_one]
  have hs := one_le_norm_sum z
  constructor
  · intro h
    linarith [Real.sqrt_nonneg ((‖z‖ + ‖z - 1‖) ^ 2 - 1)]
  · intro h
    simp [h]

/-- The extended ratio is positive and at most one everywhere. By `focalRatio_eq_one_iff`,
the value one is attained exactly on the focal segment. Kristensson, Appendix D, Lemma D.1, pp.
205–208. -/
theorem focalRatio_pos_and_le_one (z : ℂ) :
    0 < focalRatio z ∧ focalRatio z ≤ 1 := by
  rw [focalRatio_eq_inv_sum]
  have h : 1 ≤ ‖z‖ + ‖z - 1‖ + Real.sqrt ((‖z‖ + ‖z - 1‖) ^ 2 - 1) :=
    (one_le_norm_sum z).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

/-- The interior comparison includes the complete focal segment without excluding
its endpoints. Kristensson, Appendix D, Lemma D.1, pp. 205–208. -/
theorem focalRatio_gt_iff {a : ℂ} (ha : a ∉ segment ℝ (0 : ℂ) 1) (z : ℂ) :
    focalRatio a < focalRatio z ↔ ‖z‖ + ‖z - 1‖ < ‖a‖ + ‖a - 1‖ := by
  have hmono : StrictMonoOn (fun s : ℝ => s + Real.sqrt (s ^ 2 - 1)) (Ici 1) := by
    intro x hx y hy hxy
    have h₀ : 0 ≤ x := zero_le_one.trans hx
    apply add_lt_add_of_lt_of_le hxy
    exact Real.sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ h₀ hxy.le 2) _)
  let A := ‖a‖ + ‖a - 1‖
  let Z := ‖z‖ + ‖z - 1‖
  have hA : 1 < A := by
    rw [show A = ‖a‖ + ‖a - 1‖ by rfl, norm_add_norm_sub_one ha]
    exact one_lt_outer_modulus_sum (norm_outerInverse_gt_one ha)
  have hZ : 1 ≤ Z := one_le_norm_sum z
  rw [focalRatio_eq_inv_sum, focalRatio_eq_inv_sum]
  change (A + Real.sqrt (A ^ 2 - 1))⁻¹ < (Z + Real.sqrt (Z ^ 2 - 1))⁻¹ ↔ Z < A
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  exact hmono.lt_iff_lt hZ hA.le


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
