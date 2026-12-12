/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import DLMFMathlib.Analysis.Complex.VerticalContourClosure
public import TauCeti.Analysis.Contour.Cycle.Winding

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Closed finite truncations of Meijer G contours

Append three straight segments to close a finite portion of the contour at a fixed real
coordinate. This includes a single vertical closing segment when both endpoints already
have that real part. The support and integral formulas permit direct use of homological
Cauchy's theorem.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti TauCeti.Contour
open scoped Topology

namespace DLMF.Hypergeometric.MeijerGContour

/-- Extension of a path beyond time `b` by a unit-time affine segment to `z`. -/
private def appendSegment (γ : ℝ → ℂ) (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  if t ≤ b then γ t else AffineMap.lineMap (γ b) z (t - b)

/-- The appended segment reaches its target after one unit of time. -/
@[simp] private theorem appendSegment_end (γ : ℝ → ℂ) (b : ℝ) (z : ℂ) :
    appendSegment γ b z (b + 1) = z := by
  simp [appendSegment, show ¬ b + 1 ≤ b by linarith]

/-- Appending a straight segment preserves piecewise continuous differentiability. -/
private theorem appendSegment_isPiecewiseC1 {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : IsPiecewiseC1On γ a b) (hab : a ≤ b) :
    IsPiecewiseC1On (appendSegment γ b z) a (b + 1) := by
  have H : ContDiff ℝ 1 (fun t : ℝ => AffineMap.lineMap (γ b) z (t - b)) :=
    (AffineMap.contDiff_lineMap (γ b) z).comp
      (contDiff_id.sub (contDiff_const (c := b)))
  exact hγ.if_le (.of_contDiffOn H.contDiffOn) hab (by linarith) (by simp)

/-- A path and its appended segment stay in a set containing both pieces. -/
private theorem mapsTo_appendSegment {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} {S : Set ℂ}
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

/-- Affine parametrization gives the segment integral as a unit-interval integral times the
displacement. -/
private theorem segmentIntegral_eq_lineMap (f : ℂ → ℂ) (u v : ℂ) :
    DLMF.Core.segmentIntegral f u v = (v - u) * ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap u v t) := by
  simp only [DLMF.Core.segmentIntegral_def, AffineMap.lineMap_apply_module', real_smul, add_comm u]

/-- The integral over an extended path splits into the original path integral and the segment
integral. -/
private theorem integral_appendSegment {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} {S : Set ℂ}
    {f : ℂ → ℂ} (hab : a ≤ b) (hγ : IsPiecewiseC1On γ a b)
    (hf : ContinuousOn f S) (hmap : MapsTo γ (Icc a b) S) (hz : segment ℝ (γ b) z ⊆ S) :
    (∫ t in a..(b + 1), deriv (appendSegment γ b z) t • f (appendSegment γ b z t)) =
      (∫ t in a..b, deriv γ t • f (γ t)) + DLMF.Core.segmentIntegral f (γ b) z := by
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
  have hγi := hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hf
    (uIcc_of_le hab ▸ hmap)
  have hδi := (IsPiecewiseC1On.of_contDiffOn hc.contDiffOn)
    |>.intervalIntegrable_deriv_smul_comp_of_mapsTo hf hδ
  rw [intervalIntegral_deriv_smul_eq_add_of_eqOn he₁ he₂ hγi hδi]
  have hDeriv (t : ℝ) : deriv δ t = z - γ b := by
    simpa only [δ, Function.comp_def, id_eq, real_smul, ofReal_one, one_mul] using
      ((AffineMap.hasDerivAt_lineMap (a := γ b) (b := z) (x := t - b)).scomp t
        ((hasDerivAt_id t).sub_const b)).deriv
  simp only [hDeriv, smul_eq_mul, δ]
  rw [segmentIntegral_eq_lineMap, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t => f (AffineMap.lineMap (γ b) z t)) b,
    sub_self, add_sub_cancel_left]

/-- The point with given real and imaginary coordinates. -/
@[expose]
def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

/-- The real part of a contour point is its horizontal coordinate. -/
@[simp] theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]

/-- The imaginary part of a contour point is its vertical coordinate. -/
@[simp] theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]

/-- The real and imaginary coordinates reconstruct the original contour point. -/
theorem point_re_im (z : ℂ) : point z.re z.im = z := Complex.re_add_im z

/-- The three straight segments returning from the last point to the first at abscissa `r`. -/
@[expose]
def returnIntegral (f : ℂ → ℂ) (u v : ℂ) (r : ℝ) : ℂ :=
  DLMF.Core.segmentIntegral f u (point r u.im) +
    DLMF.Core.segmentIntegral f (point r u.im) (point r v.im) +
    DLMF.Core.segmentIntegral f (point r v.im) v

/-- The parameter integral along a horizontal closing segment. -/
theorem segmentIntegral_point_horizontal (f : ℂ → ℂ) (x X y : ℝ) :
    DLMF.Core.segmentIntegral f (point x y) (point X y) =
      ∫ t in x..X, f (point t y) := by
  rw [segmentIntegral_eq_lineMap, ← smul_eq_mul]
  have H := smul_integral_lineMap_of_im_eq f (u := point x y) (v := point X y) (by simp)
  simp only [point_re, point_im] at H
  simpa only [point] using H

/-- The parameter integral along a vertical closing segment. -/
theorem segmentIntegral_point_vertical (f : ℂ → ℂ) (x y Y : ℝ) :
    DLMF.Core.segmentIntegral f (point x y) (point x Y) =
      ∫ t in y..Y, I * f (point x t) := by
  rw [segmentIntegral_eq_lineMap, ← smul_eq_mul, intervalIntegral.integral_const_mul,
    ← smul_eq_mul]
  have H := smul_integral_lineMap_of_re_eq f (u := point x y) (v := point x Y) (by simp)
  simp only [point_re, point_im] at H
  simpa only [point] using H

/-- The truncated path closed by horizontal connectors and a vertical segment at abscissa `r`. -/
private def closeCurve (L : MeijerGContour) (a b r : ℝ) : ℝ → ℂ :=
  appendSegment
    (appendSegment (appendSegment L.path b (point r (L.path b).im))
      (b + 1) (point r (L.path a).im))
    (b + 1 + 1) (L.path a)

/-- The contour with three closing segments is piecewise continuously differentiable. -/
private theorem closeCurve_isPiecewiseC1 (L : MeijerGContour) {a b : ℝ} (hab : a ≤ b)
    (r : ℝ) : IsPiecewiseC1On (closeCurve L a b r) a (b + 1 + 1 + 1) :=
  appendSegment_isPiecewiseC1
    (appendSegment_isPiecewiseC1
      (appendSegment_isPiecewiseC1 (.of_contDiffOn L.smooth.contDiffOn) hab)
      (by linarith))
    (by linarith)

/-- The final closing segment returns to the initial point of the truncation. -/
private theorem closeCurve_closed (L : MeijerGContour) {a b : ℝ} (hab : a ≤ b)
    (r : ℝ) : closeCurve L a b r a = closeCurve L a b r (b + 1 + 1 + 1) := by
  rw [closeCurve, appendSegment_end]
  simp [appendSegment, hab, show a ≤ b + 1 by linarith, show a ≤ b + 1 + 1 by linarith]

/-- A finite Meijer contour closed by three straight segments. -/
def closedCycle (L : MeijerGContour) {a b : ℝ} (hab : a ≤ b) (r : ℝ) : Cycle :=
  FreeAbelianGroup.of (PiecewiseC1ClosedCurve.of (closeCurve L a b r)
    (closeCurve_isPiecewiseC1 L hab r) (closeCurve_closed L hab r))

/-- The finite cycle is in any set containing the contour portion and each closing segment. -/
theorem isIn_closedCycle (L : MeijerGContour) {a b r : ℝ} (hab : a ≤ b) {S : Set ℂ}
    (hL : MapsTo L.path (Icc a b) S)
    (h₁ : segment ℝ (L.path b) (point r (L.path b).im) ⊆ S)
    (h₂ : segment ℝ (point r (L.path b).im) (point r (L.path a).im) ⊆ S)
    (h₃ : segment ℝ (point r (L.path a).im) (L.path a) ⊆ S) :
    (closedCycle L hab r).IsIn S := by
  rw [closedCycle, Cycle.isIn_of_raw_iff, uIcc_of_le (by linarith)]
  apply mapsTo_appendSegment (mapsTo_appendSegment (mapsTo_appendSegment hL h₁) (by simpa using h₂))
  simpa using h₃

/-- The integral over the cycle equals the finite contour integral plus the closing terms. -/
theorem integral_closedCycle (L : MeijerGContour) {a b r : ℝ} (hab : a ≤ b) {S : Set ℂ}
    {f : ℂ → ℂ} (hf : ContinuousOn f S) (hL : MapsTo L.path (Icc a b) S)
    (h₁ : segment ℝ (L.path b) (point r (L.path b).im) ⊆ S)
    (h₂ : segment ℝ (point r (L.path b).im) (point r (L.path a).im) ⊆ S)
    (h₃ : segment ℝ (point r (L.path a).im) (L.path a) ⊆ S) :
    (closedCycle L hab r).integral f =
      (∫ t in a..b, deriv L.path t * f (L.path t)) +
        returnIntegral f (L.path b) (L.path a) r := by
  have H₀ : IsPiecewiseC1On L.path a b := .of_contDiffOn L.smooth.contDiffOn
  have H₁ := appendSegment_isPiecewiseC1 (z := point r (L.path b).im) H₀ hab
  have H₂ := appendSegment_isPiecewiseC1 (z := point r (L.path a).im) H₁ (by linarith)
  have hm₁ := mapsTo_appendSegment hL h₁
  have hm₂ := mapsTo_appendSegment hm₁ (by simpa using h₂)
  rw [closedCycle, Cycle.integral_of_raw, closeCurve,
    integral_appendSegment (by linarith) H₂ hf hm₂ (by simpa),
    integral_appendSegment (by linarith) H₁ hf hm₁ (by simpa),
    integral_appendSegment hab H₀ hf hL h₁]
  simp only [appendSegment_end, returnIntegral, smul_eq_mul]
  abel

/-- The Cauchy kernel is continuous away from its pole. -/
private theorem continuousOn_cauchyKernel (q : ℂ) :
    ContinuousOn (fun s : ℂ => (s - q)⁻¹) {q}ᶜ :=
  (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hz => sub_ne_zero.mpr hz)

/-- Winding of a finite closure is its normalized ordinary Cauchy integral. -/
theorem windingNumber_closedCycle (L : MeijerGContour) {a b r : ℝ} (hab : a ≤ b) (q : ℂ)
    (hL : MapsTo L.path (Icc a b) {q}ᶜ)
    (h₁ : segment ℝ (L.path b) (point r (L.path b).im) ⊆ {q}ᶜ)
    (h₂ : segment ℝ (point r (L.path b).im) (point r (L.path a).im) ⊆ {q}ᶜ)
    (h₃ : segment ℝ (point r (L.path a).im) (L.path a) ⊆ {q}ᶜ) :
    Cycle.windingNumber q (closedCycle L hab r) =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ t in a..b, deriv L.path t * (L.path t - q)⁻¹) +
          returnIntegral (fun s => (s - q)⁻¹) (L.path b) (L.path a) r) := by
  have hoff : q ∉ Cycle.trace (closedCycle L hab r) := fun h =>
    (Cycle.isIn_iff.mp (isIn_closedCycle L hab hL h₁ h₂ h₃) h) rfl
  rw [Cycle.windingNumber_eq_integral_of_not_mem_trace _ hoff,
    integral_closedCycle L hab (continuousOn_cauchyKernel q) hL h₁ h₂ h₃]

/-- The open half-plane where `d(z-q)` has positive real part. -/
private def poleHalfPlane (d q : ℂ) : Set ℂ := {z | 0 < (d * (z - q)).re}

/-- The half-plane defined by the signed real part is convex. -/
private theorem convex_poleHalfPlane (d q : ℂ) : Convex ℝ (poleHalfPlane d q) := by
  intro u hu v hv α β hα hβ hsum
  change 0 < (d * (u - q)).re at hu
  change 0 < (d * (v - q)).re at hv
  change 0 < (d * (α • u + β • v - q)).re
  have he : d * (α • u + β • v - q) = α • (d * (u - q)) + β • (d * (v - q)) := by
    rw [real_smul, real_smul, real_smul, real_smul]
    have hC : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hsum
    linear_combination d * q * hC
  rw [he, add_re, smul_re, smul_re]
  rcases hα.eq_or_lt with h | h
  · have hm : β = 1 := by linarith
    simpa only [← h, hm, zero_smul, one_smul, zero_add] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hβ hv.le)

/-- The pole lies outside its open half-plane. -/
private theorem poleHalfPlane_subset_compl (d q : ℂ) : poleHalfPlane d q ⊆ {q}ᶜ := by
  intro w hw he
  have H : w = q := he
  subst w
  simp [poleHalfPlane] at hw

/-- Direction one selects the half-plane right of the pole. -/
@[simp] private theorem mem_poleHalfPlane_one {q z : ℂ} :
    z ∈ poleHalfPlane 1 q ↔ q.re < z.re := by
  simp [poleHalfPlane, sub_re]

/-- Direction minus one selects the half-plane left of the pole. -/
@[simp] private theorem mem_poleHalfPlane_neg_one {q z : ℂ} :
    z ∈ poleHalfPlane (-1) q ↔ z.re < q.re := by
  simp [poleHalfPlane, sub_re]

/-- Direction `i` selects the half-plane below the pole. -/
@[simp] private theorem mem_poleHalfPlane_I {q z : ℂ} :
    z ∈ poleHalfPlane I q ↔ z.im < q.im := by
  simp [poleHalfPlane, mul_re, sub_im]

/-- Direction `-i` selects the half-plane above the pole. -/
@[simp] private theorem mem_poleHalfPlane_neg_I {q z : ℂ} :
    z ∈ poleHalfPlane (-I) q ↔ q.im < z.im := by
  simp [poleHalfPlane, mul_re, sub_im]

/-- On the selected half-plane the logarithm of `d(z-q)` is a primitive of the Cauchy kernel. -/
private theorem cauchyKernel_primitive {d q z : ℂ} (hz : z ∈ poleHalfPlane d q) :
    HasDerivAt (fun s => log (d * (s - q))) (z - q)⁻¹ z := by
  change 0 < (d * (z - q)).re at hz
  have hs : d * (z - q) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have hd : d ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hs)
  have hzq : z - q ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero hs)
  have H := (((hasDerivAt_id z).sub_const q).const_mul d).clog hs
  simp only [id_eq, mul_one] at H
  convert H using 1
  field_simp

/-- On a path inside the half-plane the Cauchy integral is a difference of logarithms. -/
private theorem eq_cauchyIntegral_sub_log {d q : ℂ} {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ 1 γ) (hmap : MapsTo γ (uIcc a b) (poleHalfPlane d q)) :
    (∫ t in a..b, deriv γ t * (γ t - q)⁻¹) =
      log (d * (γ b - q)) - log (d * (γ a - q)) := by
  have hlog : ContinuousOn (fun w : ℂ => log (d * (w - q))) (poleHalfPlane d q) :=
    fun _ hw => (cauchyKernel_primitive hw).continuousAt.continuousWithinAt
  have H := integral_deriv_smul_comp_eq_sub_of_hasDerivAt
    (g := fun w : ℂ => (w - q)⁻¹) (hlog.comp hγ.continuous.continuousOn hmap)
    (fun t _ => hγ.differentiable (by norm_num) t)
    (fun t ht => cauchyKernel_primitive (hmap (Ioo_subset_Icc_self ht)))
    ((IsPiecewiseC1On.of_contDiffOn hγ.contDiffOn).intervalIntegrable_deriv_smul_comp_of_mapsTo
      (continuousOn_cauchyKernel q) (hmap.mono_right (poleHalfPlane_subset_compl d q)))
  simpa only [smul_eq_mul] using H

/-- The Cauchy integral along a segment in the half-plane is a difference of logarithms. -/
private theorem segmentIntegral_cauchyKernel_eq_sub_log {d q u v : ℂ}
    (hu : u ∈ poleHalfPlane d q) (hv : v ∈ poleHalfPlane d q) :
    DLMF.Core.segmentIntegral (fun s => (s - q)⁻¹) u v =
      log (d * (v - q)) - log (d * (u - q)) := by
  have hmap : MapsTo (AffineMap.lineMap u v) (uIcc (0 : ℝ) 1) (poleHalfPlane d q) := by
    intro t ht
    refine (convex_poleHalfPlane d q).segment_subset hu hv ?_
    rw [segment_eq_image_lineMap, ← uIcc_of_le zero_le_one]
    exact mem_image_of_mem _ ht
  have H := eq_cauchyIntegral_sub_log (d := d) (q := q)
    (AffineMap.contDiff_lineMap u v) hmap
  simpa only [segmentIntegral_eq_lineMap, ← intervalIntegral.integral_const_mul,
    AffineMap.hasDerivAt_lineMap.deriv, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using H

/-- A segment between points of the same open half-plane avoids its boundary pole. -/
private theorem segment_subset_compl_of_halfPlane {d q u v : ℂ}
    (hu : u ∈ poleHalfPlane d q) (hv : v ∈ poleHalfPlane d q) :
    segment ℝ u v ⊆ {q}ᶜ :=
  ((convex_poleHalfPlane d q).segment_subset hu hv).trans (poleHalfPlane_subset_compl d q)

/-- The Cauchy integral on a contour avoiding its pole is additive across adjacent intervals. -/
private theorem cauchyKernel_integral_add_adjacent {L : MeijerGContour} {q : ℂ}
    (hL : ∀ t : ℝ, L.path t ≠ q) (a b c : ℝ) :
    (∫ t in a..b, deriv L.path t * (L.path t - q)⁻¹) +
      (∫ t in b..c, deriv L.path t * (L.path t - q)⁻¹) =
      ∫ t in a..c, deriv L.path t * (L.path t - q)⁻¹ := by
  have hcont : Continuous fun t => deriv L.path t * (L.path t - q)⁻¹ :=
    (L.smooth.continuous_deriv le_rfl).mul
      ((L.smooth.continuous.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (hL t)))
  exact intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)

/-- Integrating along a segment from a point to itself gives zero. -/
private theorem segmentIntegral_self (f : ℂ → ℂ) (z : ℂ) :
    DLMF.Core.segmentIntegral f z z = 0 := by simp [DLMF.Core.segmentIntegral_def]

/-- At endpoints already on the closing line, the two horizontal segments are constant. -/
theorem returnIntegral_eq_segmentIntegral (f : ℂ → ℂ) {u v : ℂ} {r : ℝ}
    (hu : u.re = r) (hv : v.re = r) :
    returnIntegral f u v r = DLMF.Core.segmentIntegral f u v := by
  have hU : point r u.im = u := hu ▸ point_re_im u
  have hV : point r v.im = v := hv ▸ point_re_im v
  simp [returnIntegral, hU, hV, segmentIntegral_self]

/-- Extending both ends within one pole-free half-plane preserves the straight-closed Cauchy
integral. -/
private theorem extends_cauchyIntegral_horizontal {L : MeijerGContour} {q d : ℂ}
    (hL : ∀ t, L.path t ≠ q) {A a b B : ℝ}
    (hAa : A ≤ a) (hbB : b ≤ B)
    (hA : MapsTo L.path (Icc A a) (poleHalfPlane d q))
    (hB : MapsTo L.path (Icc b B) (poleHalfPlane d q)) :
    (∫ t in A..B, deriv L.path t * (L.path t - q)⁻¹) +
        DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) (L.path B) (L.path A) =
      (∫ t in a..b, deriv L.path t * (L.path t - q)⁻¹) +
        DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) (L.path b) (L.path a) := by
  have hA' := eq_cauchyIntegral_sub_log L.smooth (uIcc_of_le hAa ▸ hA)
  have hB' := eq_cauchyIntegral_sub_log L.smooth (uIcc_of_le hbB ▸ hB)
  have hAB := segmentIntegral_cauchyKernel_eq_sub_log
    (hB ⟨hbB, le_rfl⟩) (hA ⟨le_rfl, hAa⟩)
  have hab := segmentIntegral_cauchyKernel_eq_sub_log
    (hB ⟨le_rfl, hbB⟩) (hA ⟨hAa, le_rfl⟩)
  rw [← cauchyKernel_integral_add_adjacent hL A b B,
    ← cauchyKernel_integral_add_adjacent hL A a b, hA', hB', hAB, hab]
  ring

/-- A vertical line avoiding the pole lies wholly in a left or right half-plane. -/
private theorem left_or_right_halfPlane {q : ℂ} {r : ℝ} (hr : q.re ≠ r) :
    ∃ d : ℂ, ∀ z : ℂ, z.re = r → z ∈ poleHalfPlane d q := by
  rcases hr.lt_or_gt with h | h
  · exact ⟨1, fun z hz => mem_poleHalfPlane_one.mpr (hz ▸ h)⟩
  · exact ⟨-1, fun z hz => mem_poleHalfPlane_neg_one.mpr (hz ▸ h)⟩

/-- The two horizontal connectors and vertical return avoid the pole under coordinate separation.
-/
private theorem vertical_returnSegments_avoid {q u v : ℂ} {r : ℝ}
    (hr : q.re ≠ r) (hu : q.im < u.im) (hv : v.im < q.im) :
    segment ℝ u (point r u.im) ⊆ {q}ᶜ ∧
      segment ℝ (point r u.im) (point r v.im) ⊆ {q}ᶜ ∧
      segment ℝ (point r v.im) v ⊆ {q}ᶜ := by
  obtain ⟨d, hd⟩ := left_or_right_halfPlane hr
  exact ⟨segment_subset_compl_of_halfPlane (d := -I) (by simpa) (by simpa),
    segment_subset_compl_of_halfPlane (hd _ (point_re _ _)) (hd _ (point_re _ _)),
    segment_subset_compl_of_halfPlane (d := I) (by simpa) (by simpa)⟩

/-- The winding formula for horizontal loops, which close by one straight segment. -/
theorem winding_eq_rightLoop_integral {L : MeijerGContour} (hk : L.kind ≠ .vertical)
    (q : ℂ) (R : ℝ) :
    L.winding q R =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ t in -R..R, deriv L.path t * (L.path t - q)⁻¹) +
          DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) (L.path R) (L.path (-R))) := by
  rw [MeijerGContour.winding]
  rcases h : L.kind with _ | _ | _
  · exact (hk h).elim
  all_goals simp only [MeijerGContour.closingIntegral, h, div_eq_mul_inv]

/-- The winding formula for a vertical path, which closes along three segments. -/
theorem winding_eq_vertical_integral {L : MeijerGContour} (hk : L.kind = .vertical)
    (q : ℂ) (R : ℝ) :
    L.winding q R =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ t in -R..R, deriv L.path t * (L.path t - q)⁻¹) +
          returnIntegral (fun z => (z - q)⁻¹) (L.path R) (L.path (-R)) R) := by
  simp only [MeijerGContour.winding, MeijerGContour.closingIntegral, hk, div_eq_mul_inv,
    returnIntegral, point, mul_comm I]

/-- Closing a contour inside an open half-plane missing the pole gives winding zero. -/
private theorem windingNumber_closedCycle_eq_zero_of_halfPlane (L : MeijerGContour) {a b r : ℝ}
    (hab : a ≤ b) {d q : ℂ} (hL : MapsTo L.path (Icc a b) (poleHalfPlane d q))
    (hU : point r (L.path b).im ∈ poleHalfPlane d q)
    (hV : point r (L.path a).im ∈ poleHalfPlane d q) :
    Cycle.windingNumber q (closedCycle L hab r) = 0 := by
  have hB := hL (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have hA := hL (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  rw [windingNumber_closedCycle L hab q (hL.mono_right (poleHalfPlane_subset_compl d q))
    (segment_subset_compl_of_halfPlane hB hU)
    (segment_subset_compl_of_halfPlane hU hV)
    (segment_subset_compl_of_halfPlane hV hA),
    eq_cauchyIntegral_sub_log L.smooth (uIcc_of_le hab ▸ hL), returnIntegral,
    segmentIntegral_cauchyKernel_eq_sub_log hB hU, segmentIntegral_cauchyKernel_eq_sub_log hU hV,
    segmentIntegral_cauchyKernel_eq_sub_log hV hA]
  ring

/-- For a real direction the half-plane condition compares the signed real coordinates. -/
private theorem mem_poleHalfPlane_ofReal {d : ℝ} {q z : ℂ} :
    z ∈ poleHalfPlane (d : ℂ) q ↔ d * q.re < d * z.re := by
  simp [poleHalfPlane, mul_re, sub_re, mul_sub]

/-- At a pole beyond the entire finite trace and its closing line, the winding is zero. -/
theorem windingNumber_closedCycle_eq_zero_of_re {L : MeijerGContour} {a b r e : ℝ}
    (hab : a ≤ b) {q : ℂ} (hq : e * r < e * q.re)
    (hL : ∀ t ∈ Icc a b, e * (L.path t).re ≤ e * r) :
    Cycle.windingNumber q (closedCycle L hab r) = 0 := by
  refine windingNumber_closedCycle_eq_zero_of_halfPlane L hab (d := (-e : ℝ))
    (fun t ht => mem_poleHalfPlane_ofReal.mpr ?_) (mem_poleHalfPlane_ofReal.mpr ?_)
    (mem_poleHalfPlane_ofReal.mpr ?_)
  · simp only [neg_mul, neg_lt_neg_iff]
    exact (hL t ht).trans_lt hq
  · simpa only [point_re, neg_mul, neg_lt_neg_iff] using hq
  · simpa only [point_re, neg_mul, neg_lt_neg_iff] using hq

/-- For a horizontal loop, a finite closure beyond a pole has the limiting winding.
Both affine tails are truncated at the same real coordinate. -/
theorem windingNumber_closedCycle_eq_of_horizontalTails {L : MeijerGContour}
    (hk : L.kind ≠ .vertical) {d T : ℝ} (hd : d * d = 1) {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -T → L.path t = u - ((d * t : ℝ) : ℂ))
    (hhi : ∀ t : ℝ, T ≤ t → L.path t = v + ((d * t : ℝ) : ℂ))
    {a b r : ℝ} (hab : a ≤ b) (ha : a ≤ -T) (hb : T ≤ b)
    (har : (L.path a).re = r) (hbr : (L.path b).re = r)
    {q κ : ℂ} (hq : d * q.re < d * r) (hL : ∀ t, L.path t ≠ q)
    (hκ : Tendsto (fun R : ℝ => L.winding q R) atTop (𝓝 κ)) :
    Cycle.windingNumber q (closedCycle L hab r) = κ := by
  let D := poleHalfPlane (d : ℂ) q
  have hpoint (y : ℝ) : point r y ∈ D := mem_poleHalfPlane_ofReal.mpr (by simpa only [point_re])
  have haD : L.path a ∈ D := mem_poleHalfPlane_ofReal.mpr (by rwa [har])
  have hbD : L.path b ∈ D := mem_poleHalfPlane_ofReal.mpr (by rwa [hbr])
  rw [windingNumber_closedCycle L hab q (fun t _ => hL t)
    (segment_subset_compl_of_halfPlane hbD (hpoint _))
    (segment_subset_compl_of_halfPlane (hpoint _) (hpoint _))
    (segment_subset_compl_of_halfPlane (hpoint _) haD),
    returnIntegral_eq_segmentIntegral _ hbr har]
  apply tendsto_nhds_unique _ hκ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max (-a) b)] with R hR
  have hRa : -R ≤ a := by linarith [(le_max_left (-a) b).trans hR]
  have hbR : b ≤ R := (le_max_right (-a) b).trans hR
  have hLo : MapsTo L.path (Icc (-R) a) D := by
    intro t ht
    apply mem_poleHalfPlane_ofReal.mpr
    have H (s : ℝ) (hs : s ≤ -T) : d * (L.path s).re = d * u.re - s := by
      rw [hlo s hs, sub_re, ofReal_re, mul_sub, ← mul_assoc, hd, one_mul]
    rw [H t (ht.2.trans ha)]
    have hh := H a ha
    rw [har] at hh
    linarith [ht.2]
  have hHi : MapsTo L.path (Icc b R) D := by
    intro t ht
    apply mem_poleHalfPlane_ofReal.mpr
    have H (s : ℝ) (hs : T ≤ s) : d * (L.path s).re = d * v.re + s := by
      rw [hhi s hs, add_re, ofReal_re, mul_add, ← mul_assoc, hd, one_mul]
    rw [H t (hb.trans ht.1)]
    have hh := H b hb
    rw [hbr] at hh
    linarith [ht.1]
  rw [winding_eq_rightLoop_integral hk,
    extends_cauchyIntegral_horizontal hL hRa hbR hLo hHi]

/-- Extending the vertical tails with the same return line preserves the closed Cauchy integral
under half-plane separation. -/
private theorem extends_cauchyIntegral_vertical {L : MeijerGContour} {q : ℂ}
    (hL : ∀ t, L.path t ≠ q) {A a b B r : ℝ}
    (hAa : A ≤ a) (hbB : b ≤ B) (hr : q.re ≠ r)
    (hA : MapsTo L.path (Icc A a) (poleHalfPlane I q))
    (hB : MapsTo L.path (Icc b B) (poleHalfPlane (-I) q)) :
    (∫ t in A..B, deriv L.path t * (L.path t - q)⁻¹) +
        returnIntegral (fun z => (z - q)⁻¹) (L.path B) (L.path A) r =
      (∫ t in a..b, deriv L.path t * (L.path t - q)⁻¹) +
        returnIntegral (fun z => (z - q)⁻¹) (L.path b) (L.path a) r := by
  obtain ⟨d, hd⟩ := left_or_right_halfPlane hr
  let f (z : ℂ) := (z - q)⁻¹
  let p (z : ℂ) := point r z.im
  have hp (z : ℂ) : p z ∈ poleHalfPlane d q := hd _ (point_re _ _)
  have hlo (z : ℂ) (hz : z ∈ poleHalfPlane I q) : p z ∈ poleHalfPlane I q := by
    simpa only [mem_poleHalfPlane_I, p, point_im] using hz
  have hhi (z : ℂ) (hz : z ∈ poleHalfPlane (-I) q) : p z ∈ poleHalfPlane (-I) q := by
    simpa only [mem_poleHalfPlane_neg_I, p, point_im] using hz
  have hAl := hA (show A ∈ Icc A a from ⟨le_rfl, hAa⟩)
  have hal := hA (show a ∈ Icc A a from ⟨hAa, le_rfl⟩)
  have hBh := hB (show B ∈ Icc b B from ⟨hbB, le_rfl⟩)
  have hbh := hB (show b ∈ Icc b B from ⟨le_rfl, hbB⟩)
  have hA' := eq_cauchyIntegral_sub_log L.smooth (uIcc_of_le hAa ▸ hA)
  have hB' := eq_cauchyIntegral_sub_log L.smooth (uIcc_of_le hbB ▸ hB)
  have hmid :
      DLMF.Core.segmentIntegral f (p (L.path B)) (p (L.path A)) =
        DLMF.Core.segmentIntegral f (p (L.path B)) (p (L.path b)) +
        DLMF.Core.segmentIntegral f (p (L.path b)) (p (L.path a)) +
        DLMF.Core.segmentIntegral f (p (L.path a)) (p (L.path A)) := by
    dsimp only [f]
    rw [segmentIntegral_cauchyKernel_eq_sub_log (hp _) (hp _),
      segmentIntegral_cauchyKernel_eq_sub_log (hp (L.path B)) (hp (L.path b)),
      segmentIntegral_cauchyKernel_eq_sub_log (hp (L.path b)) (hp (L.path a)),
      segmentIntegral_cauchyKernel_eq_sub_log (hp (L.path a)) (hp (L.path A))]
    ring
  change _ + (DLMF.Core.segmentIntegral f (L.path B) (p (L.path B)) +
    DLMF.Core.segmentIntegral f (p (L.path B)) (p (L.path A)) +
    DLMF.Core.segmentIntegral f (p (L.path A)) (L.path A)) =
    _ + (DLMF.Core.segmentIntegral f (L.path b) (p (L.path b)) +
      DLMF.Core.segmentIntegral f (p (L.path b)) (p (L.path a)) +
      DLMF.Core.segmentIntegral f (p (L.path a)) (L.path a))
  rw [hmid, ← cauchyKernel_integral_add_adjacent hL A b B,
    ← cauchyKernel_integral_add_adjacent hL A a b, hA', hB']
  dsimp only [f]
  rw [segmentIntegral_cauchyKernel_eq_sub_log hBh (hhi _ hBh),
    segmentIntegral_cauchyKernel_eq_sub_log (hhi _ hBh) (hhi _ hbh),
    segmentIntegral_cauchyKernel_eq_sub_log (hlo _ hal) (hlo _ hAl),
    segmentIntegral_cauchyKernel_eq_sub_log (hlo _ hAl) hAl,
    segmentIntegral_cauchyKernel_eq_sub_log hbh (hhi _ hbh),
    segmentIntegral_cauchyKernel_eq_sub_log (hlo _ hal) hal]
  ring

/-- Moving a three-segment return to the right of a pole preserves its Cauchy integral. -/
theorem returnIntegral_eq_of_to_right {q u v : ℂ} {r R : ℝ}
    (hu : q.im < u.im) (hv : v.im < q.im) (hr : q.re < r) (hR : q.re < R) :
    returnIntegral (fun z => (z - q)⁻¹) u v R =
      returnIntegral (fun z => (z - q)⁻¹) u v r := by
  let f (z : ℂ) := (z - q)⁻¹
  have hU : u ∈ poleHalfPlane (-I) q := by simpa
  have hV : v ∈ poleHalfPlane I q := by simpa
  have hU' (x : ℝ) : point x u.im ∈ poleHalfPlane (-I) q := by simpa
  have hV' (x : ℝ) : point x v.im ∈ poleHalfPlane I q := by simpa
  have hr' (y : ℝ) : point r y ∈ poleHalfPlane 1 q := by simpa
  have hR' (y : ℝ) : point R y ∈ poleHalfPlane 1 q := by simpa
  have h₁ :
      DLMF.Core.segmentIntegral f u (point R u.im) =
      DLMF.Core.segmentIntegral f u (point r u.im) +
        DLMF.Core.segmentIntegral f (point r u.im) (point R u.im) := by
    dsimp only [f]
    rw [segmentIntegral_cauchyKernel_eq_sub_log hU (hU' R),
      segmentIntegral_cauchyKernel_eq_sub_log hU (hU' r),
      segmentIntegral_cauchyKernel_eq_sub_log (hU' r) (hU' R)]
    ring
  have h₃ :
      DLMF.Core.segmentIntegral f (point R v.im) v =
      DLMF.Core.segmentIntegral f (point R v.im) (point r v.im) +
        DLMF.Core.segmentIntegral f (point r v.im) v := by
    dsimp only [f]
    rw [segmentIntegral_cauchyKernel_eq_sub_log (hV' R) hV,
      segmentIntegral_cauchyKernel_eq_sub_log (hV' R) (hV' r),
      segmentIntegral_cauchyKernel_eq_sub_log (hV' r) hV]
    ring
  change returnIntegral f u v R = returnIntegral f u v r
  rw [returnIntegral, returnIntegral, h₁, h₃]
  dsimp only [f]
  rw [segmentIntegral_cauchyKernel_eq_sub_log (hr' u.im) (hR' u.im),
    segmentIntegral_cauchyKernel_eq_sub_log (hR' u.im) (hR' v.im),
    segmentIntegral_cauchyKernel_eq_sub_log (hR' v.im) (hr' v.im),
    segmentIntegral_cauchyKernel_eq_sub_log (hr' u.im) (hr' v.im)]
  ring

/-- A vertical path closed to the right of a pole has the limiting winding,
provided the two truncated heights are below and above the pole. -/
theorem windingNumber_closedCycle_eq_of_verticalTails {L : MeijerGContour}
    (hk : L.kind = .vertical) {T : ℝ} {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -T → L.path t = u + I * t)
    (hhi : ∀ t : ℝ, T ≤ t → L.path t = v + I * t)
    {a b r : ℝ} (hab : a ≤ b) (ha : a ≤ -T) (hb : T ≤ b) {q κ : ℂ}
    (hq : q.re < r) (hqa : (L.path a).im < q.im) (hqb : q.im < (L.path b).im)
    (hL : ∀ t, L.path t ≠ q) (hκ : Tendsto (fun R : ℝ => L.winding q R) atTop (𝓝 κ)) :
    Cycle.windingNumber q (closedCycle L hab r) = κ := by
  obtain ⟨h₁, h₂, h₃⟩ := vertical_returnSegments_avoid hq.ne hqb hqa
  rw [windingNumber_closedCycle L hab q (fun t _ => hL t) h₁ h₂ h₃]
  apply tendsto_nhds_unique _ hκ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max (-a) b), eventually_gt_atTop q.re] with R hR hqR
  have hRa : -R ≤ a := by linarith [(le_max_left (-a) b).trans hR]
  have hbR : b ≤ R := (le_max_right (-a) b).trans hR
  have hLo : MapsTo L.path (Icc (-R) a) (poleHalfPlane I q) := by
    intro t ht
    apply mem_poleHalfPlane_I.mpr
    rw [hlo t (ht.2.trans ha)]
    rw [hlo a ha] at hqa
    simp only [add_im, mul_im, I_re, I_im, ofReal_im, ofReal_re, zero_mul, one_mul,
      zero_add] at hqa ⊢
    linarith [ht.2]
  have hHi : MapsTo L.path (Icc b R) (poleHalfPlane (-I) q) := by
    intro t ht
    apply mem_poleHalfPlane_neg_I.mpr
    rw [hhi t (hb.trans ht.1)]
    rw [hhi b hb] at hqb
    simp only [add_im, mul_im, I_re, I_im, ofReal_im, ofReal_re, zero_mul, one_mul,
      zero_add] at hqb ⊢
    linarith [ht.1]
  rw [winding_eq_vertical_integral hk,
    returnIntegral_eq_of_to_right
      (mem_poleHalfPlane_neg_I.mp (hHi ⟨hbR, le_rfl⟩))
      (mem_poleHalfPlane_I.mp (hLo ⟨le_rfl, hRa⟩)) hq hqR,
    extends_cauchyIntegral_vertical hL hRa hbR hq.ne hLo hHi]

/-- The return integral splits into two horizontal integrals and one vertical integral. -/
theorem returnIntegral_eq_coordinates (f : ℂ → ℂ) (u v : ℂ) (r : ℝ) :
    returnIntegral f u v r =
      (∫ x in u.re..r, f (point x u.im)) +
        (∫ y in u.im..v.im, I * f (point r y)) +
        ∫ x in r..v.re, f (point x v.im) := by
  rw [returnIntegral]
  have hu := segmentIntegral_point_horizontal f u.re r u.im
  have hv := segmentIntegral_point_horizontal f r v.re v.im
  rw [point_re_im u] at hu
  rw [point_re_im v] at hv
  rw [hu, hv, segmentIntegral_point_vertical]

/-- Joining the left and right returns encloses any pole inside the resulting rectangle
with positive orientation. -/
theorem left_returnIntegral_sub_right {q u v : ℂ} {r R : ℝ}
    (hr : r < q.re) (hR : q.re < R) (hu : q.im < u.im) (hv : v.im < q.im) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (returnIntegral (fun z => (z - q)⁻¹) u v r -
        returnIntegral (fun z => (z - q)⁻¹) u v R) = 1 := by
  let A := point r v.im
  let B := point R u.im
  let Q := (rectPolygon A B).contourCycle
  let f (z : ℂ) := (z - q)⁻¹
  have hRe : A.re ≤ B.re := by simpa only [A, B, point_re] using (hr.trans hR).le
  have hIm : A.im ≤ B.im := by simpa only [A, B, point_im] using (hv.trans hu).le
  have hInterior : q ∈ Ioo A.re B.re ×ℂ Ioo A.im B.im := by
    exact ⟨⟨by simpa only [A, point_re], by simpa only [B, point_re]⟩,
      ⟨by simpa only [A, point_im], by simpa only [B, point_im]⟩⟩
  have hn : q ∉ frontier (Rectangle A B) := by
    rw [← interior_rectangle hRe hIm] at hInterior
    exact disjoint_left.1 disjoint_interior_frontier hInterior
  have hTrace : Cycle.trace Q = frontier (Rectangle A B) := by
    dsimp only [Q]
    rw [Polygon.trace_contourCycle, boundary_rectPolygon]
  have hW : Cycle.windingNumber q Q = 1 := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def]
    exact windingNumber_rectBoundary_eq_one hInterior
  have hN := Cycle.windingNumber_eq_integral_of_not_mem_trace Q (hTrace ▸ hn)
  have hc : ContinuousOn f (frontier (Rectangle A B)) :=
    (continuousOn_cauchyKernel q).mono fun z hz he => hn ((show z = q from he) ▸ hz)
  have hI : Cycle.integral f Q =
      (∫ x in r..R, f (point x v.im)) -
        (∫ x in r..R, f (point x u.im)) +
        (∫ y in v.im..u.im, I * f (point R y)) -
        ∫ y in v.im..u.im, I * f (point r y) := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.integral_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def, integral_rectBoundary hc]
    simp only [A, B, point_re, point_im, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    rfl
  have hcont (y : ℝ) (hy : y ≠ q.im) : Continuous fun x => f (point x y) := by
    refine ((ofRealCLM.continuous.add continuous_const).sub continuous_const).inv₀ fun x he => ?_
    have he' : point x y = q := sub_eq_zero.mp he
    exact hy (by simpa only [point_im] using congrArg im he')
  have hTop := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont u.im hu.ne').intervalIntegrable u.re r) ((hcont u.im hu.ne').intervalIntegrable r R)
  have hBot := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont v.im hv.ne).intervalIntegrable r R) ((hcont v.im hv.ne).intervalIntegrable R v.re)
  change Cycle.windingNumber q Q = _ * Cycle.integral f Q at hN
  rw [hW, hI] at hN
  rw [returnIntegral_eq_coordinates, returnIntegral_eq_coordinates]
  change (2 * (Real.pi : ℂ) * I)⁻¹ * (_ - _) = 1
  rw [intervalIntegral.integral_symm v.im u.im (f := fun y => I * f (point r y)),
    intervalIntegral.integral_symm v.im u.im (f := fun y => I * f (point R y))]
  dsimp only [f] at hTop hBot hN ⊢
  linear_combination -hN + (2 * (Real.pi : ℂ) * I)⁻¹ * (hTop - hBot)

/-- Closing the same vertical path on the left of the pole adds one positive turn. -/
theorem windingNumber_closedCycle_left_eq_add_one {L : MeijerGContour} {a b r R : ℝ}
    (hab : a ≤ b) {q : ℂ} (hr : r < q.re) (hR : q.re < R)
    (hqa : (L.path a).im < q.im) (hqb : q.im < (L.path b).im) (hL : ∀ t, L.path t ≠ q) :
    Cycle.windingNumber q (closedCycle L hab r) =
      Cycle.windingNumber q (closedCycle L hab R) + 1 := by
  obtain ⟨hl₁, hl₂, hl₃⟩ := vertical_returnSegments_avoid hr.ne' hqb hqa
  obtain ⟨hr₁, hr₂, hr₃⟩ := vertical_returnSegments_avoid hR.ne hqb hqa
  rw [windingNumber_closedCycle L hab q (fun t _ => hL t) hl₁ hl₂ hl₃,
    windingNumber_closedCycle L hab q (fun t _ => hL t) hr₁ hr₂ hr₃]
  linear_combination left_returnIntegral_sub_right hr hR hqb hqa


/-! ## Absolutely continuous right closures -/

open Complex.AbsolutelyContinuousContour (returnFromRight absolutelyContinuous_appendSegment)

/-- For an absolutely continuous path the appended segment contributes its own segment integral.
-/
private theorem integral_appendSegment_absolutelyContinuous {γ : ℝ → ℂ} {a b : ℝ}
    {z : ℂ} {S : Set ℂ} {f : ℂ → ℂ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hf : ContinuousOn f S) (hmap : MapsTo γ (Icc a b) S)
    (hz : segment ℝ (γ b) z ⊆ S) :
    (∫ t in a..b + 1, deriv (appendSegment γ b z) t • f (appendSegment γ b z t)) =
      (∫ t in a..b, deriv γ t • f (γ t)) + DLMF.Core.segmentIntegral f (γ b) z := by
  rw [segmentIntegral_eq_lineMap]
  exact Complex.AbsolutelyContinuousContour.integral_appendSegment hab hγ hf hmap hz

/-- The integral over an AC right closure adds the three return segments. -/
theorem integral_returnFromRight {γ : ℝ → ℂ} {a b r : ℝ}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {S : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f S) (hmap : MapsTo γ (Icc a b) S)
    (hTop : segment ℝ (γ b) (point r (γ b).im) ⊆ S)
    (hRight : segment ℝ (point r (γ b).im) (point r (γ a).im) ⊆ S)
    (hBottom : segment ℝ (point r (γ a).im) (γ a) ⊆ S) :
    (∫ t in a..b + 1 + 1 + 1, deriv (returnFromRight γ a b r) t • f (returnFromRight γ a b r t)) =
      (∫ t in a..b, deriv γ t • f (γ t)) + returnIntegral f (γ b) (γ a) r := by
  let δ₁ := appendSegment γ b (point r (γ b).im)
  let δ₂ := appendSegment δ₁ (b + 1) (point r (γ a).im)
  have he₁ : δ₁ (b + 1) = point r (γ b).im := appendSegment_end _ _ _
  have he₂ : δ₂ (b + 1 + 1) = point r (γ a).im := appendSegment_end _ _ _
  have hA₁ : AbsolutelyContinuousOnInterval δ₁ a (b + 1) :=
    absolutelyContinuous_appendSegment hγ hab
  have hA₂ : AbsolutelyContinuousOnInterval δ₂ a (b + 1 + 1) :=
    absolutelyContinuous_appendSegment hA₁ (by linarith)
  have H₁ : MapsTo δ₁ (Icc a (b + 1)) S := mapsTo_appendSegment hmap hTop
  have H₂ : MapsTo δ₂ (Icc a (b + 1 + 1)) S :=
    mapsTo_appendSegment H₁ (by simpa only [he₁] using hRight)
  change (∫ t in a..b + 1 + 1 + 1, deriv (appendSegment δ₂ (b + 1 + 1) (γ a)) t •
      f (appendSegment δ₂ (b + 1 + 1) (γ a) t)) = _
  rw [integral_appendSegment_absolutelyContinuous (by linarith) hA₂ hf H₂
      (by simpa [he₂] using hBottom), he₂,
    integral_appendSegment_absolutelyContinuous (by linarith) hA₁ hf H₁
      (by simpa [he₁] using hRight), he₁,
    integral_appendSegment_absolutelyContinuous hab hγ hf hmap hTop, returnIntegral]
  ring

end DLMF.Hypergeometric.MeijerGContour
