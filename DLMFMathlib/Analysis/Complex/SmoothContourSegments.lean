/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Path
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds

/-!
# Smooth contours with stationary ends

A contour segment is a continuously differentiable path on the real line that is
constant outside the unit interval. The stationary ends permit smooth concatenation.
A smooth parametrization of a line segment has the winding number of the affine
parametrization, and concatenation adds winding numbers away from the trace.
-/

public noncomputable section

open Set MeasureTheory TauCeti.Contour

namespace Complex

/-- A continuously differentiable path constant before zero and after one. -/
structure SmoothContourSegment (a b : ℂ) where
  /-- The parametrized curve. -/
  curve : ℝ → ℂ
  /-- The curve is continuously differentiable. -/
  smooth : ContDiff ℝ 1 curve
  /-- The curve starts at the initial endpoint. -/
  eq_left : ∀ t ≤ 0, curve t = a
  /-- The curve ends at the terminal endpoint. -/
  eq_right : ∀ t ≥ 1, curve t = b

namespace SmoothContourSegment

variable {a b c : ℂ}

/-- The underlying path on the unit interval. -/
@[expose]
def toPath (p : SmoothContourSegment a b) : Path a b where
  toFun t := p.curve t
  continuous_toFun := p.smooth.continuous.comp continuous_subtype_val
  source' := p.eq_left 0 le_rfl
  target' := p.eq_right 1 le_rfl

/-- The path evaluates to the underlying curve. -/
theorem toPath_apply (p : SmoothContourSegment a b) (t : unitInterval) :
    p.toPath t = p.curve t := rfl

/-- Extending the underlying path recovers the original stationary curve. -/
theorem extend_toPath (p : SmoothContourSegment a b) : ⇑p.toPath.extend = p.curve := by
  funext t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [Path.extend_apply _ ht, toPath_apply]
  · by_cases h : t ≤ 0
    · rw [Path.extend_of_le_zero _ h, p.eq_left _ h]
    · have h' : 1 ≤ t := le_of_lt (lt_of_not_ge (fun ht' => ht ⟨le_of_not_ge h, ht'⟩))
      rw [Path.extend_of_one_le _ h', p.eq_right _ h']

/-- The smooth line segment from `a` to `b`, stationary at both endpoints. -/
@[expose]
def line (a b : ℂ) : SmoothContourSegment a b where
  curve t := a + Real.smoothTransition t • (b - a)
  smooth := contDiff_const.add (Real.smoothTransition.contDiff.smul_const (b - a))
  eq_left t ht := by rw [Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero]
  eq_right t ht := by rw [Real.smoothTransition.one_of_one_le ht, one_smul, add_sub_cancel]

/-- Every point of the smooth line path lies on the straight segment. -/
theorem line_curve_mem_segment (a b : ℂ) (t : ℝ) : (line a b).curve t ∈ segment ℝ a b := by
  have ht : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [segment_eq_image_lineMap]
  refine ⟨_, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module', add_comm]
  rfl

/-- Straight segments avoid every point outside their closed trace. -/
theorem line_curve_ne {w : ℂ} (hw : w ∉ segment ℝ a b) (t : ℝ) :
    (line a b).curve t ≠ w :=
  fun h => hw (h ▸ line_curve_mem_segment a b t)

/-- A positively oriented circle starting at its rightmost point when the radius is positive. -/
@[expose]
def circle (c : ℂ) (r : ℝ) : SmoothContourSegment (c + r) (c + r) where
  curve t := circleMap c r ((2 * Real.pi) * Real.smoothTransition t)
  smooth := (contDiff_circleMap c r).comp
    (contDiff_const.mul (Real.smoothTransition.contDiff : ContDiff ℝ 1 _))
  eq_left t ht := by rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero]; simp [circleMap]
  eq_right t ht := by
    rw [Real.smoothTransition.one_of_one_le ht, mul_one]
    simp [circleMap, exp_two_pi_mul_I]

/-- Every point of the smooth circle has the specified distance from its center. -/
theorem circle_curve_mem_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (circle c r).curve t ∈ Metric.sphere c r :=
  circleMap_mem_sphere c hr _

/-- Concatenation is smooth because each path is stationary at the common endpoint. -/
@[expose]
def trans (p : SmoothContourSegment a b) (q : SmoothContourSegment b c) :
    SmoothContourSegment a c where
  curve t := p.curve (2 * t) + q.curve (2 * t - 1) - b
  smooth := by
    have hscale : ContDiff ℝ 1 (fun t : ℝ => 2 * t) := contDiff_const.mul contDiff_id
    exact ((p.smooth.comp hscale).add
      (q.smooth.comp (hscale.sub contDiff_const))).sub contDiff_const
  eq_left t ht := by
    rw [p.eq_left _ (by linarith), q.eq_left _ (by linarith), add_sub_cancel_right]
  eq_right t ht := by
    rw [p.eq_right _ (by linarith), q.eq_right _ (by linarith), add_sub_cancel_left]

/-- Taking the underlying path commutes with concatenation. -/
theorem toPath_trans (p : SmoothContourSegment a b) (q : SmoothContourSegment b c) :
    (p.trans q).toPath = p.toPath.trans q.toPath := by
  ext t
  rw [toPath_apply, Path.trans_apply]
  dsimp only [trans]
  split_ifs with h
  · rw [q.eq_left _ (by linarith), add_sub_cancel_right, toPath_apply]
  · rw [p.eq_right _ (by linarith), add_sub_cancel_left, toPath_apply]

/-- A point avoided by both segments is avoided by their concatenation. -/
theorem trans_curve_ne {p : SmoothContourSegment a b} {q : SmoothContourSegment b c} {w : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.curve t ≠ w)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, q.curve t ≠ w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p.trans q).curve t ≠ w := by
  have ht' : (p.trans q).curve t = (p.toPath.trans q.toPath) ⟨t, ht⟩ := by
    rw [← toPath_trans, toPath_apply]
  rw [ht', Path.trans_apply]
  split_ifs with h
  · exact hp _ (by constructor <;> linarith [ht.1, ht.2])
  · exact hq _ (by constructor <;> linarith [ht.1, ht.2])

/-- Concatenation adds winding numbers away from both contours. -/
theorem windingNumber_trans {p : SmoothContourSegment a b}
    {q : SmoothContourSegment b c} {w : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.curve t ≠ w)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, q.curve t ≠ w) :
    windingNumber (p.trans q).curve 0 1 w =
      windingNumber p.curve 0 1 w + windingNumber q.curve 0 1 w := by
  have hpAC : AbsolutelyContinuousOnInterval p.toPath.extend 0 1 := by
    rw [extend_toPath]
    exact p.smooth.contDiffOn.absolutelyContinuousOnInterval
  have hqAC : AbsolutelyContinuousOnInterval q.toPath.extend 0 1 := by
    rw [extend_toPath]
    exact q.smooth.contDiffOn.absolutelyContinuousOnInterval
  simpa only [← toPath_trans, extend_toPath] using
    hpAC.windingNumber_path_trans hqAC (fun t => hp t t.2) (fun t => hq t t.2)

/-- A reparametrized line has the winding number of the affine line segment. -/
theorem windingNumber_line {w : ℂ} (hw : w ∉ segment ℝ a b) :
    windingNumber (line a b).curve 0 1 w =
      windingNumber (fun t : ℝ => a + t • (b - a)) 0 1 w := by
  let γ (t : ℝ) := a + t • (b - a)
  have hc : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul_const (b - a))
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hav : ∀ u ∈ Real.smoothTransition '' uIcc (0 : ℝ) 1, γ u ≠ w := by
    rintro u ⟨t, -, rfl⟩ h
    apply hw
    rw [← h]
    simpa only [line, γ] using line_curve_mem_segment a b t
  have H := windingNumber_comp_reparam
    (fun t _ => (hs.differentiable (by norm_num) t).hasDerivAt)
    (hs.continuous_deriv le_rfl).continuousOn (fun u _ => hc.differentiable (by norm_num) u)
    (hc.continuous_deriv le_rfl).continuousOn hav
  simpa only [line, γ, Function.comp_def, Real.smoothTransition.zero,
    Real.smoothTransition.one] using H

/-- Reversing a straight segment negates its winding number. -/
theorem windingNumber_line_swap {w : ℂ} (hw : w ∉ segment ℝ a b) :
    windingNumber (line b a).curve 0 1 w = -windingNumber (line a b).curve 0 1 w := by
  rw [windingNumber_line (by rwa [segment_symm]), windingNumber_line hw]
  exact windingNumber_segment_swap hw

/-- A constant smooth line has winding number zero. -/
@[simp]
theorem windingNumber_line_self (a w : ℂ) : windingNumber (line a a).curve 0 1 w = 0 := by
  simpa only [line, sub_self, smul_zero, add_zero] using windingNumber_const a 0 1 w

/-- The stationary circular path winds as the ordinary angular parametrization does. -/
theorem windingNumber_circle {c w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : w ∉ Metric.sphere c r) :
    windingNumber (circle c r).curve 0 1 w =
      windingNumber (circleMap c r) 0 (2 * Real.pi) w := by
  have hc : ContDiff ℝ 1 (circleMap c r) := contDiff_circleMap c r
  let θ (t : ℝ) := (2 * Real.pi) * Real.smoothTransition t
  have hθ : ContDiff ℝ 1 θ := contDiff_const.mul Real.smoothTransition.contDiff
  have hav : ∀ t ∈ θ '' uIcc (0 : ℝ) 1, circleMap c r t ≠ w :=
    fun t _ h => hw (h ▸ circleMap_mem_sphere c hr t)
  have H := windingNumber_comp_reparam
    (fun t _ => (hθ.differentiable (by norm_num) t).hasDerivAt)
    (hθ.continuous_deriv le_rfl).continuousOn
    (fun t _ => hc.differentiable (by norm_num) t)
    (hc.continuous_deriv le_rfl).continuousOn hav
  simpa only [circle, θ, Function.comp_def, Real.smoothTransition.zero,
    Real.smoothTransition.one, mul_zero, mul_one] using H

/-- The center has winding number one for a positively oriented smooth circle. -/
theorem windingNumber_circle_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    windingNumber (circle c r).curve 0 1 c = 1 := by
  rw [windingNumber_circle hr.le (by simpa using hr.ne)]
  exact windingNumber_circleMap_center_eq_one hr.ne'

/-- The smooth circle has winding number zero outside its closed disk. -/
theorem windingNumber_circle_exterior {c w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : r < dist w c) :
    windingNumber (circle c r).curve 0 1 w = 0 := by
  rw [windingNumber_circle hr (fun h => hw.ne (Metric.mem_sphere.mp h).symm)]
  exact windingNumber_circleMap_eq_zero_of_lt_dist hr hw

/-- Away from its trace, the winding number is the normalized ordinary Cauchy integral. -/
theorem windingNumber_eq_integral {p : SmoothContourSegment a b} {w : ℂ}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, p.curve t ≠ w) :
    windingNumber p.curve 0 1 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t : ℝ in 0..1, (p.curve t - w)⁻¹ * deriv p.curve t := by
  have ha : AbsolutelyContinuousOnInterval p.curve 0 1 :=
    p.smooth.contDiffOn.absolutelyContinuousOnInterval
  apply ha.windingNumber_eq_integral
  rintro ⟨t, ht, h⟩
  rw [uIcc_of_le zero_le_one] at ht
  exact hw t ht h

end SmoothContourSegment

end Complex
