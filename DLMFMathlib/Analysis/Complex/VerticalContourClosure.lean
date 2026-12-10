/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.AbsolutelyContinuousContour
public import DLMFMathlib.Analysis.Complex.SeparatingContour
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Closing vertical contours to the right

Appending three straight segments closes a finite vertical contour. Its winding is negative
one in the strip to the right of the original path and zero beyond the extreme real parts.
A compact path in the complement connects points with the same winding once the truncations
are high enough. Vertical affine tails make the original contour proper. The argument uses
Tau Ceti’s absolutely continuous winding reparametrization, straight-line homotopy
invariance and winding of a rectangle.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Contour
open scoped Topology Real Interval

namespace Complex.AbsolutelyContinuousContour

private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] private theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]

private theorem point_re_im (z : ℂ) : point z.re z.im = z := Complex.re_add_im z

/-- Extend a contour after the given time by a segment to the specified endpoint. -/
@[expose]
def appendSegment (γ : ℝ → ℂ) (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  if t ≤ b then γ t else AffineMap.lineMap (γ b) z (t - b)

/-- The appended segment reaches its target after one unit of parameter time. -/
@[simp]
theorem appendSegment_end (γ : ℝ → ℂ) (b : ℝ) (z : ℂ) :
    appendSegment γ b z (b + 1) = z := by
  simp [appendSegment, show ¬ b + 1 ≤ b by linarith]

private theorem appendSegment_eqOn_left (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    EqOn (appendSegment γ b z) γ (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact fun _ ht => ite_eq_left ht.2

private theorem appendSegment_eqOn_right (γ : ℝ → ℂ) (b : ℝ) (z : ℂ) :
    EqOn (appendSegment γ b z) (fun t => AffineMap.lineMap (γ b) z (t - b))
      (uIcc b (b + 1)) := by
  rw [uIcc_of_le (by linarith)]
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simp [appendSegment]
  · exact ite_eq_right (not_le_of_gt h)

/-- Appending a segment preserves absolute continuity. -/
theorem absolutelyContinuous_appendSegment {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (appendSegment γ b z) a (b + 1) := by
  have H : ContDiff ℝ 1 (fun t : ℝ => AffineMap.lineMap (γ b) z (t - b)) :=
    (AffineMap.contDiff_lineMap (γ b) z).comp
      (contDiff_id.sub (contDiff_const (c := b)))
  exact (hγ.congr (appendSegment_eqOn_left γ hab z).symm).trans
    (H.contDiffOn.absolutelyContinuousOnInterval.congr (appendSegment_eqOn_right γ b z).symm)

/-- The extended contour stays in the set containing the curve and segment. -/
theorem mapsTo_appendSegment {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} {S : Set ℂ}
    (hγ : MapsTo γ (Icc a b) S) (hz : segment ℝ (γ b) z ⊆ S) :
    MapsTo (appendSegment γ b z) (Icc a (b + 1)) S := by
  intro t ht
  by_cases h : t ≤ b
  · rw [appendSegment, ite_eq_left h]
    exact hγ ⟨ht.1, h⟩
  · rw [appendSegment, ite_eq_right h]
    apply hz
    rw [segment_eq_image_lineMap]
    exact ⟨t - b, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

/-- Close a finite contour by three segments through an abscissa to its right. -/
@[expose]
def returnFromRight (γ : ℝ → ℂ) (a b r : ℝ) : ℝ → ℂ :=
  appendSegment (appendSegment (appendSegment γ b (((r : ℂ) + ((γ b).im : ℂ) * I)))
    (b + 1) (((r : ℂ) + ((γ a).im : ℂ) * I))) (b + 1 + 1) (γ a)

/-- The three return segments preserve absolute continuity. -/
theorem absolutelyContinuous_returnFromRight {γ : ℝ → ℂ} {a b r : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (returnFromRight γ a b r) a (b + 1 + 1 + 1) :=
  absolutelyContinuous_appendSegment
    (absolutelyContinuous_appendSegment (absolutelyContinuous_appendSegment hγ hab) (by linarith))
    (by linarith)

/-- The three return segments end at the initial point. -/
theorem returnFromRight_closed {γ : ℝ → ℂ} {a b r : ℝ} (hab : a ≤ b) :
    returnFromRight γ a b r a = returnFromRight γ a b r (b + 1 + 1 + 1) := by
  simp only [returnFromRight, appendSegment_end]
  simp [appendSegment, hab, show a ≤ b + 1 by linarith, show a ≤ b + 1 + 1 by linarith]

/-- The closed trace lies in the set containing the contour and return segments. -/
theorem mapsTo_returnFromRight {γ : ℝ → ℂ} {a b r : ℝ} {S : Set ℂ}
    (hγ : MapsTo γ (Icc a b) S)
    (hTop : segment ℝ (γ b) (((r : ℂ) + ((γ b).im : ℂ) * I)) ⊆ S)
    (hRight : segment ℝ (((r : ℂ) + ((γ b).im : ℂ) * I)) (((r : ℂ) + ((γ a).im : ℂ) * I)) ⊆ S)
    (hBottom : segment ℝ (((r : ℂ) + ((γ a).im : ℂ) * I)) (γ a) ⊆ S) :
    MapsTo (returnFromRight γ a b r) (Icc a (b + 1 + 1 + 1)) S := by
  apply mapsTo_appendSegment
    (mapsTo_appendSegment (mapsTo_appendSegment hγ hTop) (by simpa using hRight))
  simpa using hBottom



/-- The integral of an extended contour adds the integral of the appended segment. -/
theorem integral_appendSegment {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} {S : Set ℂ}
    {f : ℂ → ℂ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hf : ContinuousOn f S) (hmap : MapsTo γ (Icc a b) S) (hz : segment ℝ (γ b) z ⊆ S) :
    (∫ t in a..(b + 1), deriv (appendSegment γ b z) t • f (appendSegment γ b z t)) =
      (∫ t in a..b, deriv γ t • f (γ t)) +
        (z - γ b) * ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap (γ b) z t) := by
  let δ : ℝ → ℂ := fun t => AffineMap.lineMap (γ b) z (t - b)
  have hc : ContDiff ℝ 1 δ :=
    (AffineMap.contDiff_lineMap (γ b) z).comp (contDiff_id.sub contDiff_const)
  have hδ : MapsTo δ (uIcc b (b + 1)) S := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    apply hz
    rw [segment_eq_image_lineMap]
    exact ⟨t - b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have he₁ : EqOn (appendSegment γ b z) γ (uIoo a b) := by
    rw [uIoo_of_le hab]
    exact fun t ht => ite_eq_left ht.2.le
  have he₂ : EqOn (appendSegment γ b z) δ (uIoo b (b + 1)) := by
    rw [uIoo_of_le (by linarith)]
    exact fun t ht => ite_eq_right ht.1.not_ge
  have hγi := hγ.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn
    (hf.comp hγ.continuousOn (uIcc_of_le hab ▸ hmap))
  have hδi := hc.contDiffOn.absolutelyContinuousOnInterval
    |>.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn
      (hf.comp hc.continuous.continuousOn hδ)
  rw [intervalIntegral_deriv_smul_eq_add_of_eqOn he₁ he₂ hγi hδi]
  have hDeriv (t : ℝ) : deriv δ t = z - γ b := by
    simpa only [δ, Function.comp_def, id_eq, real_smul, ofReal_one, one_mul] using
      ((AffineMap.hasDerivAt_lineMap (a := γ b) (b := z) (x := t - b)).scomp t
        ((hasDerivAt_id t).sub_const b)).deriv
  simp only [hDeriv, smul_eq_mul, δ]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t => f (AffineMap.lineMap (γ b) z t)) b,
    sub_self, add_sub_cancel_left]



private theorem returnFromRight_eq_initial (γ : ℝ → ℂ) (a b r t : ℝ) (ht : t ≤ b) :
    returnFromRight γ a b r t = γ t := by
  simp [returnFromRight, appendSegment, ht, show t ≤ b + 1 by linarith,
    show t ≤ b + 1 + 1 by linarith]

private theorem returnFromRight_eq_top (γ : ℝ → ℂ) (a b r t : ℝ)
    (ht₁ : b < t) (ht₂ : t ≤ b + 1) :
    returnFromRight γ a b r t = AffineMap.lineMap (γ b) (point r (γ b).im) (t - b) := by
  simp [returnFromRight, appendSegment, point, ht₂, not_le_of_gt ht₁,
    show t ≤ b + 1 + 1 by linarith]

private theorem returnFromRight_eq_right (γ : ℝ → ℂ) (a b r t : ℝ)
    (ht₁ : b + 1 < t) (ht₂ : t ≤ b + 1 + 1) :
    returnFromRight γ a b r t =
      AffineMap.lineMap (point r (γ b).im) (point r (γ a).im) (t - (b + 1)) := by
  unfold returnFromRight
  rw [appendSegment, ite_eq_left ht₂, appendSegment, ite_eq_right (not_le_of_gt ht₁),
    appendSegment_end]
  rfl

private theorem returnFromRight_eq_bottom (γ : ℝ → ℂ) (a b r t : ℝ)
    (ht₁ : b + 1 + 1 < t) :
    returnFromRight γ a b r t =
      AffineMap.lineMap (point r (γ a).im) (γ a) (t - (b + 1 + 1)) := by
  unfold returnFromRight
  rw [appendSegment, ite_eq_right (not_le_of_gt ht₁), appendSegment_end]
  rfl

/-- A segment between points of equal imaginary part stays at that height. -/
theorem im_lineMap_eq_of_same_im (u v : ℂ) (h : u.im = v.im) (t : ℝ) :
    (AffineMap.lineMap u v t).im = u.im := by
  simp [AffineMap.lineMap_apply_module', Complex.real_smul, mul_im, sub_im, h]

/-- A segment between points of equal real part stays on that vertical line. -/
theorem re_lineMap_eq_of_same_re (u v : ℂ) (h : u.re = v.re) (t : ℝ) :
    (AffineMap.lineMap u v t).re = u.re := by
  simp [AffineMap.lineMap_apply_module', Complex.real_smul, mul_re, sub_re, h]

private def reverseRectangleParam (T t : ℝ) : ℝ :=
  if t ≤ T then 3 + (T - t) / (2 * T) else 3 + T - t

private theorem absolutelyContinuous_reverseRectangleParam {T : ℝ} (hT : 0 < T) :
    AbsolutelyContinuousOnInterval (reverseRectangleParam T) (-T) (T + 1 + 1 + 1) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => 3 + (T - t) / (2 * T)) := by fun_prop
  have hd : ContDiff ℝ 1 (fun t : ℝ => 3 + T - t) := by fun_prop
  have hl : AbsolutelyContinuousOnInterval (reverseRectangleParam T) (-T) T :=
    hc.contDiffOn.absolutelyContinuousOnInterval.congr (by
      intro t ht
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact (ite_eq_left ht.2).symm)
  have hr : AbsolutelyContinuousOnInterval (reverseRectangleParam T) T (T + 1 + 1 + 1) :=
    hd.contDiffOn.absolutelyContinuousOnInterval.congr (by
      intro t ht
      rw [uIcc_of_le (by linarith : T ≤ T + 1 + 1 + 1)] at ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst t
        simp [reverseRectangleParam]
      · exact (ite_eq_right (not_le_of_gt h)).symm)
  exact hl.trans hr

private theorem antitone_reverseRectangleParam {T : ℝ} (hT : 0 < T) :
    Antitone (reverseRectangleParam T) := by
  intro t u htu
  by_cases ht : t ≤ T
  · by_cases hu : u ≤ T
    · simp only [reverseRectangleParam, ite_eq_left ht, ite_eq_left hu]
      gcongr
    · simp only [reverseRectangleParam, ite_eq_left ht, ite_eq_right hu]
      have hp : 0 ≤ (T - t) / (2 * T) := div_nonneg (sub_nonneg.mpr ht) (by positivity)
      linarith [le_of_not_ge hu]
  · have hu : ¬ u ≤ T := fun h => ht (htu.trans h)
    simp only [reverseRectangleParam, ite_eq_right ht, ite_eq_right hu]
    linarith

set_option maxHeartbeats 600000 in
private theorem eqOn_returnFromRight_line_rectBoundary {T : ℝ} (hT : 0 < T)
    (c r : ℝ) :
    EqOn (returnFromRight (point c) (-T) T r)
      (fun t => rectBoundary (point c (-T)) (point r T) (reverseRectangleParam T t))
      (uIcc (-T) (T + 1 + 1 + 1)) := by
  intro t ht
  change returnFromRight (point c) (-T) T r t =
    rectBoundary (point c (-T)) (point r T) (reverseRectangleParam T t)
  rw [uIcc_of_le (by linarith)] at ht
  by_cases h₁ : t ≤ T
  · have hθ : reverseRectangleParam T t ∈ Icc (3 : ℝ) 4 := by
      rw [reverseRectangleParam, ite_eq_left h₁]
      have hpos : 0 < 2 * T := by positivity
      have hlo : 0 ≤ (T - t) / (2 * T) := div_nonneg (sub_nonneg.mpr h₁) hpos.le
      have hhi : (T - t) / (2 * T) ≤ 1 := (div_le_one hpos).mpr (by linarith [ht.1])
      exact ⟨by linarith, by linarith⟩
    rw [returnFromRight_eq_initial _ _ _ _ _ h₁, rectBoundary_of_mem_Icc_three_four hθ,
      reverseRectangleParam, ite_eq_left h₁]
    simp only [point_re, point_im]
    change point c t = point c (T + (3 + (T - t) / (2 * T) - 3) * (-T - T))
    congr 1
    field_simp [hT.ne']
    ring
  · have h₁' : T < t := lt_of_not_ge h₁
    by_cases h₂ : t ≤ T + 1
    · have hθ : reverseRectangleParam T t ∈ Icc (2 : ℝ) 3 := by
        rw [reverseRectangleParam, ite_eq_right h₁]
        exact ⟨by linarith, by linarith⟩
      rw [returnFromRight_eq_top _ _ _ _ _ h₁' h₂, rectBoundary_of_mem_Icc_two_three hθ,
        reverseRectangleParam, ite_eq_right h₁, AffineMap.lineMap_apply_module']
      apply Complex.ext
      · simp [Complex.real_smul, mul_re]
        ring
      · simp [Complex.real_smul, mul_im]
    · have h₂' : T + 1 < t := lt_of_not_ge h₂
      by_cases h₃ : t ≤ T + 1 + 1
      · have hθ : reverseRectangleParam T t ∈ Icc (1 : ℝ) 2 := by
          rw [reverseRectangleParam, ite_eq_right h₁]
          exact ⟨by linarith, by linarith⟩
        rw [returnFromRight_eq_right _ _ _ _ _ h₂' h₃, rectBoundary_of_mem_Icc_one_two hθ,
          reverseRectangleParam, ite_eq_right h₁, AffineMap.lineMap_apply_module']
        apply Complex.ext
        · simp [Complex.real_smul, mul_re]
        · simp [Complex.real_smul, mul_im]
          ring
      · have hθ : reverseRectangleParam T t ∈ Icc (0 : ℝ) 1 := by
          rw [reverseRectangleParam, ite_eq_right h₁]
          exact ⟨by linarith [ht.2], by linarith [lt_of_not_ge h₃]⟩
        rw [returnFromRight_eq_bottom _ _ _ _ _ (lt_of_not_ge h₃),
          rectBoundary_of_mem_Icc_zero_one hθ, reverseRectangleParam, ite_eq_right h₁,
          AffineMap.lineMap_apply_module']
        apply Complex.ext
        · simp [Complex.real_smul, mul_re]
          ring
        · simp [Complex.real_smul, mul_im]

private theorem windingNumber_returnFromRight_line {T : ℝ} (hT : 0 < T)
    {c r : ℝ} {z : ℂ} (hcr : c < r) (hz : z.re ∈ Ioo c r) (hzi : z.im ∈ Ioo (-T) T) :
    windingNumber (returnFromRight (point c) (-T) T r) (-T) (T + 1 + 1 + 1) z = -1 := by
  let A := point c (-T)
  let B := point r T
  have hInside : z ∈ Ioo A.re B.re ×ℂ Ioo A.im B.im := by
    exact ⟨by simpa [A, B] using hz, by simpa [A, B] using hzi⟩
  have hOff : z ∉ rectBoundary A B '' uIcc (0 : ℝ) 4 := by
    have hz' : z ∈ interior (Rectangle A B) := by
      rw [interior_rectangle (by simpa [A, B] using hcr.le)
        (by simp [A, B]; linarith)]
      exact hInside
    rintro ⟨t, ht, rfl⟩
    exact disjoint_left.1 disjoint_interior_frontier hz' (rectBoundary_mem_frontier _)
  have hc := (isPiecewiseC1On_rectBoundary A B).absolutelyContinuousOnInterval
  have hEq := eqOn_returnFromRight_line_rectBoundary hT c r
  have h₀ : reverseRectangleParam T (T + 1 + 1 + 1) = 0 := by
    simp [reverseRectangleParam, show ¬ T + 1 + 1 + 1 ≤ T by linarith]
    ring
  have h₁ : reverseRectangleParam T (-T) = 4 := by
    simp [reverseRectangleParam, show -T ≤ T by linarith]
    field_simp [hT.ne']
    ring
  rw [windingNumber_congr_curve (hEq.mono uIoo_subset_uIcc_self)]
  change windingNumber (rectBoundary A B ∘ reverseRectangleParam T) (-T) (T + 1 + 1 + 1) z = _
  rw [hc.windingNumber_comp_of_antitoneOn (absolutelyContinuous_reverseRectangleParam hT)
      (by linarith) ((antitone_reverseRectangleParam hT).antitoneOn _) h₁ h₀ hOff,
    windingNumber_rectBoundary_eq_one hInside]

private theorem windingNumber_eq_zero_of_mapsTo_convex {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hS : Convex ℝ S) (hmap : MapsTo γ (uIcc a b) S) {z : ℂ} (hz : z ∉ S) :
    windingNumber γ a b z = 0 := by
  exact hγ.windingNumber_eq_zero_of_starConvex
    (hS.starConvex (hmap left_mem_uIcc)) hclosed hmap hz

/-- A right closure winds clockwise around points in the right strip. -/
theorem windingNumber_returnFromRight_eq_one_neg_of_re_lt {γ : ℝ → ℂ} {T c r : ℝ}
    (hT : 0 < T) (hγ : AbsolutelyContinuousOnInterval γ (-T) T)
    (hLo : (γ (-T)).im = -T) (hHi : (γ T).im = T) (hB : ∀ t, (γ t).re ≤ c)
    {z : ℂ} (hz : z.re ∈ Ioo c r) (hzi : z.im ∈ Ioo (-T) T) :
    windingNumber (returnFromRight γ (-T) T r) (-T) (T + 1 + 1 + 1) z = -1 := by
  have hab : -T ≤ T := by linarith
  have hp : ContDiff ℝ 1 (point c) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff (n := 1)).mul contDiff_const)
  have hLine : AbsolutelyContinuousOnInterval (point c) (-T) T :=
    hp.contDiffOn.absolutelyContinuousOnInterval
  have hAC := absolutelyContinuous_returnFromRight (r := r) hab hLine
  have h := hAC.windingNumber_eq_of_notMem_segment
    (absolutelyContinuous_returnFromRight (r := r) hab hγ)
    (returnFromRight_closed hab) (returnFromRight_closed hab) (z := z)
  rw [h ?_, windingNumber_returnFromRight_line hT (hz.1.trans hz.2) hz hzi]
  intro t ht
  by_cases h₁ : t ≤ T
  · rw [returnFromRight_eq_initial _ _ _ _ _ h₁, returnFromRight_eq_initial _ _ _ _ _ h₁]
    have hC : Convex ℝ {s : ℂ | s.re < z.re} := convex_halfSpace_lt reCLM.isLinear z.re
    exact fun h => lt_irrefl z.re (hC.segment_subset
      (by simpa using hz.1) ((hB t).trans_lt hz.1) h : z.re < z.re)
  · have h₁' : T < t := lt_of_not_ge h₁
    by_cases h₂ : t ≤ T + 1
    · rw [returnFromRight_eq_top _ _ _ _ _ h₁' h₂,
        returnFromRight_eq_top _ _ _ _ _ h₁' h₂,
        point_im, hHi]
      have hA := im_lineMap_eq_of_same_im (point c T) (point r T) (by simp) (t - T)
      have hB := im_lineMap_eq_of_same_im (γ T) (point r T) (by simpa using hHi) (t - T)
      have hC : Convex ℝ {s : ℂ | z.im < s.im} := convex_halfSpace_gt imCLM.isLinear z.im
      exact fun he => lt_irrefl z.im (hC.segment_subset
        (by simpa [hA] using hzi.2) (by simpa [hB, hHi] using hzi.2) he : z.im < z.im)
    · have h₂' : T + 1 < t := lt_of_not_ge h₂
      by_cases h₃ : t ≤ T + 1 + 1
      · rw [returnFromRight_eq_right _ _ _ _ _ h₂' h₃,
          returnFromRight_eq_right _ _ _ _ _ h₂' h₃, point_im, hHi, point_im, hLo,
          segment_same]
        simp only [mem_singleton_iff]
        intro he
        have hRe := re_lineMap_eq_of_same_re (point r T) (point r (-T)) (by simp) (t - (T + 1))
        rw [he, hRe, point_re] at hz
        exact lt_irrefl r hz.2
      · rw [returnFromRight_eq_bottom _ _ _ _ _ (lt_of_not_ge h₃),
          returnFromRight_eq_bottom _ _ _ _ _ (lt_of_not_ge h₃), point_im, hLo]
        have hA := im_lineMap_eq_of_same_im (point r (-T)) (point c (-T)) (by simp)
          (t - (T + 1 + 1))
        have hB := im_lineMap_eq_of_same_im (point r (-T)) (γ (-T)) (by simpa using hLo.symm)
          (t - (T + 1 + 1))
        have hC : Convex ℝ {s : ℂ | s.im < z.im} := convex_halfSpace_lt imCLM.isLinear z.im
        exact fun he => lt_irrefl z.im (hC.segment_subset
          (by simpa [hA] using hzi.1) (by simpa [hB] using hzi.1) he : z.im < z.im)

/-- The winding vanishes outside the horizontal extent of the closure. -/
theorem windingNumber_returnFromRight_eq_zero_of_outside {γ : ℝ → ℂ} {a b r : ℝ}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hside : ∀ t, (γ t).re ≤ r) {z : ℂ}
    (hz : r < z.re ∨ ∀ t, z.re < (γ t).re) :
    windingNumber (returnFromRight γ a b r) a (b + 1 + 1 + 1) z = 0 := by
  have hAC := absolutelyContinuous_returnFromRight (r := r) hab hγ
  have hclosed := returnFromRight_closed (γ := γ) (r := r) hab
  by_cases h : r < z.re
  · have hC : Convex ℝ {s : ℂ | s.re ≤ r} := convex_halfSpace_le reCLM.isLinear r
    refine windingNumber_eq_zero_of_mapsTo_convex hAC hclosed hC ?_ (not_le_of_gt h)
    rw [uIcc_of_le (by linarith)]
    exact mapsTo_returnFromRight (fun t _ => hside t)
      (hC.segment_subset (hside _) (by simp)) (hC.segment_subset (by simp) (by simp))
      (hC.segment_subset (by simp) (hside _))
  · have hC : Convex ℝ {s : ℂ | z.re < s.re} := convex_halfSpace_gt reCLM.isLinear z.re
    have hu := hz.resolve_left h
    have hr : z.re < r := (hu a).trans_le (hside a)
    refine windingNumber_eq_zero_of_mapsTo_convex hAC hclosed hC ?_
      (show ¬ z.re < z.re from lt_irrefl _)
    rw [uIcc_of_le (by linarith)]
    exact mapsTo_returnFromRight (fun t _ => hu t)
      (hC.segment_subset (hu _) (by simpa using hr))
      (hC.segment_subset (by simpa using hr) (by simpa using hr))
      (hC.segment_subset (by simpa using hr) (hu _))

private theorem exists_compact_preconnected_of_joinedIn {γ : ℝ → ℂ} {M r : ℝ}
    (hM : ∀ t, (γ t).re ≤ M) (hMr : M < r)
    {p q : ℂ} (hp : p.re < r) (hq : q.re < r) (h : JoinedIn (range γ)ᶜ p q) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ p ∈ K ∧ q ∈ K ∧
      K ⊆ {z | z.re < r ∧ z ∉ range γ} := by
  let R := (max M (max p.re q.re) + r) / 2
  have hmax : max M (max p.re q.re) < r := max_lt hMr (max_lt hp hq)
  have hR : R < r := by dsimp [R]; linarith
  have hMR : M < R := by
    dsimp [R]
    linarith [le_max_left M (max p.re q.re)]
  have hpR : p.re ≤ R := by
    dsimp [R]
    linarith [(le_max_left p.re q.re).trans (le_max_right M (max p.re q.re))]
  have hqR : q.re ≤ R := by
    dsimp [R]
    linarith [(le_max_right p.re q.re).trans (le_max_right M (max p.re q.re))]
  let f (z : ℂ) := point (min z.re R) z.im
  have hf : Continuous f := by unfold f point; fun_prop
  have he (z : ℂ) (hz : z.re ≤ R) : f z = z := by
    dsimp only [f]
    rw [min_eq_left hz, point_re_im]
  let α := h.somePath
  let K := range (f ∘ α)
  refine ⟨K, isCompact_range (hf.comp α.continuous),
    isPreconnected_range (hf.comp α.continuous), ⟨0, by simp [α, he p hpR]⟩,
    ⟨1, by simp [α, he q hqR]⟩, ?_⟩
  rintro z ⟨t, rfl⟩
  constructor
  · simpa only [Function.comp_apply, f, point_re] using
      (min_le_right (α t).re R).trans_lt hR
  · by_cases ht : (α t).re ≤ R
    · simpa only [Function.comp_apply, he _ ht, α, mem_compl_iff] using h.somePath_mem t
    · rintro ⟨x, hx⟩
      have hh := congrArg Complex.re hx
      simp only [f, Function.comp_apply, point_re, min_eq_right (le_of_not_ge ht)] at hh
      linarith [hM x]

/-- A path in the complement gives equal winding after sufficiently high truncation. -/
theorem eventually_windingNumber_returnFromRight_eq_of_joinedIn
    {γ : ℝ → ℂ} {r M : ℝ}
    (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval γ (-T) T)
    (hLo : ∀ᶠ T : ℝ in atTop, (γ (-T)).im = -T)
    (hHi : ∀ᶠ T : ℝ in atTop, (γ T).im = T)
    (hM : ∀ t, (γ t).re ≤ M) (hMr : M < r)
    {p q : ℂ} (hp : p.re < r) (hq : q.re < r) (h : JoinedIn (range γ)ᶜ p q) :
    ∀ᶠ T : ℝ in atTop,
      windingNumber (returnFromRight γ (-T) T r) (-T) (T + 1 + 1 + 1) p =
        windingNumber (returnFromRight γ (-T) T r) (-T) (T + 1 + 1 + 1) q := by
  obtain ⟨K, hK, hKon, hpK, hqK, hSub⟩ :=
    exists_compact_preconnected_of_joinedIn hM hMr hp hq h
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (continuous_im.continuousOn (s := K))
  filter_upwards [hLo, hHi, eventually_gt_atTop A, eventually_gt_atTop 0] with T hl hh hAT hT
  let δ := returnFromRight γ (-T) T r
  have hAvoid (z : ℂ) (hz : z ∈ K) : z ∉ δ '' uIcc (-T) (T + 1 + 1 + 1) := by
    rintro ⟨t, ht, he⟩
    have hz' := hSub hz
    have hzB : |z.im| < T := by simpa [Real.norm_eq_abs] using (hA z hz).trans_lt hAT
    have hz'': -T < z.im ∧ z.im < T := abs_lt.mp hzB
    by_cases h₁ : t ≤ T
    · exact hz'.2 ⟨t, (returnFromRight_eq_initial _ _ _ _ _ h₁).symm.trans he⟩
    · by_cases h₂ : t ≤ T + 1
      · dsimp only [δ] at he
        have he' := congrArg Complex.im he
        rw [returnFromRight_eq_top _ _ _ _ _ (lt_of_not_ge h₁) h₂,
          im_lineMap_eq_of_same_im _ _ (by simp), hh] at he'
        exact hz''.2.ne' he'
      · by_cases h₃ : t ≤ T + 1 + 1
        · dsimp only [δ] at he
          have he' := congrArg Complex.re he
          rw [returnFromRight_eq_right _ _ _ _ _ (lt_of_not_ge h₂) h₃,
            re_lineMap_eq_of_same_re _ _ (by simp), point_re] at he'
          exact hz'.1.ne' he'
        · dsimp only [δ] at he
          have he' := congrArg Complex.im he
          rw [returnFromRight_eq_bottom _ _ _ _ _ (lt_of_not_ge h₃),
            im_lineMap_eq_of_same_im _ _ (by simp), point_im, hl] at he'
          exact hz''.1.ne he'
  have hab : -T ≤ T := by linarith
  have hδ := absolutelyContinuous_returnFromRight (r := r) hab (hAC T hT)
  have hSub' : K ⊆ (δ '' uIcc (-T) (T + 1 + 1 + 1))ᶜ := fun x hx => hAvoid x hx
  exact hδ.windingNumber_eq_of_mem_connectedComponentIn (returnFromRight_closed hab)
    (hKon.subset_connectedComponentIn hqK hSub' hpK)

/-- A continuous contour with straight vertical tails has closed range. -/
theorem isClosed_range_of_vertical_tails {γ : ℝ → ℂ}
    (hγ : Continuous γ) (htails : HasVerticalTails γ) : IsClosed (range γ) := by
  obtain ⟨u, v, hu, hv⟩ := htails
  obtain ⟨A, hA⟩ := eventually_atBot.mp hu
  obtain ⟨B, hB⟩ := eventually_atTop.mp hv
  have H : Tendsto γ (cocompact ℝ) (cocompact ℂ) := by
    refine Filter.tendsto_cocompact_cocompact_of_norm (fun ε => ?_)
    refine ⟨max ε (max |A| |B|), fun t ht => ?_⟩
    rw [Real.norm_eq_abs] at ht
    have hu : ε < |t| := (le_max_left _ _).trans_lt ht
    have hIm : (γ t).im = t := by
      by_cases h : 0 ≤ t
      · have hb : B ≤ t := by
          have hB' : B ≤ max ε (max |A| |B|) :=
            (le_abs_self B).trans ((le_max_right _ _).trans (le_max_right ε _))
          rw [abs_of_nonneg h] at ht
          exact hB'.trans ht.le
        rw [hB t hb]
        simp
      · have ha : t ≤ A := by
          have hA' : -A ≤ max ε (max |A| |B|) :=
            (neg_le_abs A).trans ((le_max_left _ _).trans (le_max_right ε _))
          rw [abs_of_nonpos (le_of_not_ge h)] at ht
          linarith
        rw [hA t ha]
        simp
    rw [← hIm] at hu
    exact hu.trans_le (abs_im_le_norm _)
  exact (isProperMap_iff_tendsto_cocompact.mpr ⟨hγ, H⟩).isClosedMap.isClosed_range

/-- A continuous contour with straight vertical tails has bounded real part. -/
theorem exists_abs_re_le_of_vertical_tails {γ : ℝ → ℂ}
    (hγ : Continuous γ) (htails : HasVerticalTails γ) :
    ∃ B ≥ 0, ∀ t, |(γ t).re| ≤ B := by
  obtain ⟨u, v, hu, hv⟩ := htails
  obtain ⟨A, hA⟩ := eventually_atBot.mp hu
  obtain ⟨B, hB⟩ := eventually_atTop.mp hv
  let T := 1 + max |A| |B|
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_re.comp hγ).continuousOn (s := Icc (-T) T))
  refine ⟨max C (max |u| |v|), (abs_nonneg u).trans
    ((le_max_left _ _).trans (le_max_right _ _)), fun t => ?_⟩
  by_cases h : t ∈ Icc (-T) T
  · exact (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC t h :
      |(γ t).re| ≤ C).trans (le_max_left _ _)
  · have h' : t < -T ∨ T < t := by
      by_cases ht : t < -T
      · exact Or.inl ht
      · exact Or.inr (lt_of_not_ge fun ht' => h ⟨le_of_not_gt ht, ht'⟩)
    rcases h' with h | h
    · have ha : t ≤ A := by
        have h₁ := (neg_le_abs A).trans (le_max_left |A| |B|)
        dsimp only [T] at h
        linarith
      simp [hA t ha]
    · have hb : B ≤ t := by
        have h₁ := (le_abs_self B).trans (le_max_right |A| |B|)
        dsimp only [T] at h
        linarith
      simp [hB t hb]

/-- On the two vertical tails the imaginary part equals the parameter. -/
theorem eventually_im_eq_of_vertical_tails {γ : ℝ → ℂ} (htails : HasVerticalTails γ) :
    (∀ᶠ T : ℝ in atTop, (γ (-T)).im = -T) ∧ (∀ᶠ T : ℝ in atTop, (γ T).im = T) := by
  obtain ⟨u, v, hu, hv⟩ := htails
  exact ⟨(tendsto_neg_atTop_atBot.eventually hu).mono fun t ht => by rw [ht]; simp,
    hv.mono fun _ ht => by rw [ht]; simp⟩

end Complex.AbsolutelyContinuousContour
