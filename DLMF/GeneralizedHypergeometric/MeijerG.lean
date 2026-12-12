/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import DLMF.GeneralizedHypergeometric.MeijerGIntegrability
public import DLMF.GeneralizedHypergeometric.MeijerGParameterContinuity
import DLMF.Gamma.VerticalBounds
import DLMF.GeneralizedHypergeometric.MeijerGContourAgreement
import DLMF.GeneralizedHypergeometric.MeijerGParameterBounds
import DLMFMathlib.Analysis.Complex.BarnesContour
import DLMFMathlib.Analysis.Complex.BarnesContourAgreement
import DLMFMathlib.Analysis.Integral.ExponentialParameter
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.List.OfFn
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Reparam

/-!
# Meijer G contours: existence, convergence and analyticity (DLMF §16.17)

The definitions (parameters, contours, the kernel, `meijerGLog` and `meijerG`) are in
`DLMF.GeneralizedHypergeometric.Basic.MeijerG`.

## Main results

* `meijerG_contour_exists`, `integrable_meijerG_contour`: admissible contours exist and the
  integrals converge in the regions stated by DLMF.
* `meijerG_contour_independent`: the value does not depend on the contour type.
* `meijerGLog_eq_of_value`, `analyticOnNhd_meijerGLog`,
  `tendsto_meijerGLog_of_continuous_parameters`: the
  value, its analyticity and parameter continuity.
-/

public noncomputable section
open Complex Filter Set MeasureTheory
open scoped Real Topology Nat
namespace DLMF.Hypergeometric

open TauCeti.Contour

/-- The point of the contour plane with real coordinates `x,y`. -/
private def contourPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

/-- The horizontal coordinate is the real part. -/
@[simp] private theorem contourPoint_re (x y : ℝ) : (contourPoint x y).re = x := by
  simp [contourPoint]

/-- The vertical coordinate is the imaginary part. -/
@[simp] private theorem contourPoint_im (x y : ℝ) : (contourPoint x y).im = y := by
  simp [contourPoint]

/-- The winding-number normalization `1/(2πi)`. -/
private def contourIndexFactor : ℂ := (2 * (π : ℂ) * I)⁻¹

/-- The winding-number normalization is nonzero. -/
private theorem contourIndexFactor_ne_zero : contourIndexFactor ≠ 0 := by
  simp [contourIndexFactor, Real.pi_ne_zero, I_ne_zero]

/-- The unnormalized Cauchy integral on a horizontal segment at height `y`. -/
private def horizontalIndexIntegral (q : ℂ) (x X y : ℝ) : ℂ :=
  ∫ t : ℝ in x..X, (contourPoint t y - q)⁻¹

/-- The unnormalized Cauchy integral on a vertical segment at abscissa `x`. -/
private def verticalIndexIntegral (q : ℂ) (x y Y : ℝ) : ℂ :=
  I * ∫ t : ℝ in y..Y, (contourPoint x t - q)⁻¹

/-- Reversing the horizontal segment negates its integral. -/
private theorem horizontalIndexIntegral_symm (q : ℂ) (x X y : ℝ) :
    horizontalIndexIntegral q X x y = -horizontalIndexIntegral q x X y :=
  intervalIntegral.integral_symm x X

/-- Reversing the vertical segment negates its integral. -/
private theorem verticalIndexIntegral_symm (q : ℂ) (x y Y : ℝ) :
    verticalIndexIntegral q x Y y = -verticalIndexIntegral q x y Y := by
  rw [verticalIndexIntegral, intervalIntegral.integral_symm y Y, mul_neg]
  rfl

/-- The integral of `dz/(z-q)` along the parametrized curve from time `a` to `b`. -/
private def curveIndexIntegral (γ : ℝ → ℂ) (q : ℂ) (a b : ℝ) : ℂ :=
  ∫ t : ℝ in a..b, deriv γ t / (γ t - q)

/-- The affine segment parametrization extracts the displacement as a scalar factor. -/
private theorem segmentIntegral_eq_lineMap (f : ℂ → ℂ) (a b : ℂ) :
    DLMF.Core.segmentIntegral f a b =
      (b - a) • ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap a b t) := by
  simp only [DLMF.Core.segmentIntegral_def, smul_eq_mul, AffineMap.lineMap_apply_module',
    real_smul, add_comm a]

/-- On a horizontal segment the Cauchy integral reduces to integration in the real coordinate. -/
private theorem segmentIntegral_eq_horizontal (q : ℂ) (x X y : ℝ) :
    DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) (contourPoint x y) (contourPoint X y) =
      horizontalIndexIntegral q x X y := by
  rw [segmentIntegral_eq_lineMap]
  have H := smul_integral_lineMap_of_im_eq (fun z : ℂ => (z - q)⁻¹)
    (u := contourPoint x y) (v := contourPoint X y) (by simp)
  simp only [contourPoint_re, contourPoint_im] at H
  exact H

/-- On a vertical segment the Cauchy integral reduces to integration in height times `i`. -/
private theorem segmentIntegral_eq_vertical (q : ℂ) (x y Y : ℝ) :
    DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) (contourPoint x y) (contourPoint x Y) =
      verticalIndexIntegral q x y Y := by
  rw [segmentIntegral_eq_lineMap]
  have H := smul_integral_lineMap_of_re_eq (fun z : ℂ => (z - q)⁻¹)
    (u := contourPoint x y) (v := contourPoint x Y) (by simp)
  simp only [contourPoint_re, contourPoint_im, smul_eq_mul] at H
  exact H

/-- Normalizing the curve integral gives the winding number about `q`. -/
private theorem windingNumber_eq_factor_mul_curveIndexIntegral {γ : ℝ → ℂ} {q : ℂ}
    (hγ : ContDiff ℝ 1 γ) (hq : ∀ t : ℝ, γ t ≠ q) (a b : ℝ) :
    windingNumber γ a b q = contourIndexFactor * curveIndexIntegral γ q a b := by
  have ha : AbsolutelyContinuousOnInterval γ a b :=
    hγ.contDiffOn.absolutelyContinuousOnInterval
  rw [ha.windingNumber_eq_integral (by rintro ⟨t, -, ht⟩; exact hq t ht)]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by rw [div_eq_mul_inv, mul_comm]

/-- A smooth change of parameter preserves the Cauchy integral with transformed endpoints. -/
private theorem curveIndexIntegral_eq_reparam {γ ξ : ℝ → ℂ} {reparam : ℝ → ℝ} {a b : ℝ}
    {q : ℂ} (hγ : ContDiff ℝ 1 γ) (hξ : ContDiff ℝ 1 ξ) (hreparam : ContDiff ℝ 1 reparam)
    (hγq : ∀ t, γ t ≠ q) (hξq : ∀ t, ξ t ≠ q)
    (hEq : EqOn γ (ξ ∘ reparam) (Ioo (min a b) (max a b))) :
    curveIndexIntegral γ q a b = curveIndexIntegral ξ q (reparam a) (reparam b) := by
  apply mul_left_cancel₀ contourIndexFactor_ne_zero
  rw [← windingNumber_eq_factor_mul_curveIndexIntegral hγ hγq,
    ← windingNumber_eq_factor_mul_curveIndexIntegral hξ hξq]
  refine (windingNumber_congr_curve hEq).trans ?_
  exact windingNumber_comp_reparam
    (fun t _ => (hreparam.differentiable (by norm_num) t).hasDerivAt)
    (hreparam.continuous_deriv le_rfl).continuousOn
    (fun t _ => hξ.differentiable (by norm_num) t)
    (hξ.continuous_deriv le_rfl).continuousOn (fun t _ => hξq t)

/-- The curve integral is additive on adjacent integrable pieces. -/
private theorem curveIndexIntegral_add_adjacent {γ : ℝ → ℂ} {q : ℂ}
    (hγ : ContDiff ℝ 1 γ) (hq : ∀ t : ℝ, γ t ≠ q) (a b c : ℝ) :
    curveIndexIntegral γ q a b + curveIndexIntegral γ q b c =
      curveIndexIntegral γ q a c := by
  have H := (hγ.continuous_deriv le_rfl).div (hγ.continuous.sub continuous_const)
    (fun t => sub_ne_zero.mpr (hq t))
  exact intervalIntegral.integral_add_adjacent_intervals
    (H.intervalIntegrable _ _) (H.intervalIntegrable _ _)

/-- For a pole between the horizontal sides and off the vertical lines the rectangle index detects
whether its abscissa lies inside. -/
private theorem rectangleIndex_eq (q : ℂ) {x X y Y : ℝ}
    (hx : x < X) (hy : y < Y) (hyq : y < q.im) (hqY : q.im < Y)
    (hqx : q.re ≠ x) (hqX : q.re ≠ X) :
    contourIndexFactor *
      (horizontalIndexIntegral q x X y - horizontalIndexIntegral q x X Y +
        verticalIndexIntegral q X y Y - verticalIndexIntegral q x y Y) =
      if x < q.re ∧ q.re < X then 1 else 0 := by
  classical
  let a := contourPoint x y
  let b := contourPoint X Y
  have hi : q ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im ↔ x < q.re ∧ q.re < X := by
    simp [a, b, mem_reProdIm, hyq, hqY]
  have ho : q ∈ Rectangle a b ↔ x < q.re ∧ q.re < X := by
    simp [Rectangle, a, b, mem_reProdIm, uIcc_of_le hx.le, uIcc_of_le hy.le, hyq.le, hqY.le,
      lt_iff_le_and_ne, hqx.symm, hqX]
  have hf : q ∉ frontier (Rectangle a b) := by
    by_cases h : x < q.re ∧ q.re < X
    · have hInt : q ∈ interior (Rectangle a b) := by
        rw [interior_rectangle (by simpa [a, b] using hx.le) (by simpa [a, b] using hy.le)]
        exact hi.mpr h
      exact disjoint_left.1 disjoint_interior_frontier hInt
    · exact fun hz => h (ho.mp ((isClosed_rectangle a b).frontier_subset hz))
  have hk : ContinuousOn (fun z : ℂ => (z - q)⁻¹) (frontier (Rectangle a b)) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h => ?_
    have he : z = q := sub_eq_zero.mp h
    exact hf (he ▸ hz)
  have hp := isPiecewiseC1On_rectBoundary a b
  have ha (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 4) : rectBoundary a b t ≠ q :=
    fun h => hf (h ▸ rectBoundary_mem_frontier t)
  have he := windingNumber_eq_integral_of_avoidance hp.continuousOn ha
    (intervalIntegrable_inv_sub_mul_deriv hp.continuousOn ha hp.intervalIntegrable_deriv)
  have hI : (∫ t in (0 : ℝ)..4, (rectBoundary a b t - q)⁻¹ * deriv (rectBoundary a b) t) =
       ∫ t in (0 : ℝ)..4, deriv (rectBoundary a b) t • (rectBoundary a b t - q)⁻¹ :=
    intervalIntegral.integral_congr fun t _ => by rw [smul_eq_mul, mul_comm]
  rw [hI, integral_rectBoundary hk] at he
  have hEq : windingNumber (rectBoundary a b) 0 4 q =
      contourIndexFactor * (horizontalIndexIntegral q x X y - horizontalIndexIntegral q x X Y +
        verticalIndexIntegral q X y Y - verticalIndexIntegral q x y Y) := by
    simp only [a, b, contourPoint_re, contourPoint_im, smul_eq_mul] at he
    exact he
  rw [← hEq]
  by_cases h : x < q.re ∧ q.re < X
  · rw [ite_eq_left h]
    exact windingNumber_rectBoundary_eq_one (hi.mpr h)
  · rw [ite_eq_right h]
    exact windingNumber_rectBoundary_eq_zero (fun hz => h (ho.mp hz))

/-- A horizontal line is continuously differentiable in the real coordinate. -/
private theorem contDiff_contourPoint_horizontal (y : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => contourPoint t y) :=
  ofRealCLM.contDiff.add contDiff_const

/-- A vertical line is continuously differentiable in height. -/
private theorem contDiff_contourPoint_vertical (x : ℝ) :
    ContDiff ℝ 1 (contourPoint x) :=
  contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)

/-- Horizontal parametrization gives the horizontal index integral. -/
private theorem curveIndexIntegral_horizontal (q : ℂ) (x X y : ℝ) :
    curveIndexIntegral (fun t : ℝ => contourPoint t y) q x X = horizontalIndexIntegral q x X y := by
  have hd (t : ℝ) : deriv (fun u : ℝ => contourPoint u y) t = 1 :=
    ((hasDerivAt_id t).ofReal_comp.add_const ((y : ℂ) * I)).deriv.trans ofReal_one
  simp only [curveIndexIntegral, horizontalIndexIntegral, hd, one_div]

/-- Vertical parametrization gives the vertical index integral. -/
private theorem curveIndexIntegral_vertical (q : ℂ) (x y Y : ℝ) :
    curveIndexIntegral (contourPoint x) q y Y = verticalIndexIntegral q x y Y := by
  have hd (t : ℝ) : deriv (contourPoint x) t = I := by
    exact (show HasDerivAt (contourPoint x) I t by
      change HasDerivAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * I) I t
      simpa only [id_eq, ofReal_one, one_mul] using
        (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (x : ℂ))).deriv
  simp only [curveIndexIntegral, verticalIndexIntegral, hd,
    ← intervalIntegral.integral_const_mul, div_eq_mul_inv]

/-- Adjacent vertical index integrals combine when the intervening segment avoids the pole. -/
private theorem verticalIndexIntegral_add_adjacent {q : ℂ} {x : ℝ} (hq : q.re ≠ x)
    (a b c : ℝ) : verticalIndexIntegral q x a b + verticalIndexIntegral q x b c =
      verticalIndexIntegral q x a c := by
  simp only [← curveIndexIntegral_vertical]
  exact curveIndexIntegral_add_adjacent (contDiff_contourPoint_vertical x)
    (fun t h => hq ((congrArg re h).symm.trans (contourPoint_re x t))) a b c

/-- A smooth transition from zero to the identity for attaching affine contour tails. -/
private def contourRamp (t : ℝ) : ℝ := t * Real.smoothTransition (t - 1)

/-- The transition function joining the core to the tails is continuously differentiable. -/
private theorem contDiff_contourRamp : ContDiff ℝ 1 contourRamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The transition function vanishes up to time one. -/
@[simp] private theorem contourRamp_eq_zero {t : ℝ} (ht : t ≤ 1) :
    contourRamp t = 0 := by
  simp [contourRamp, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]

/-- From time two onward the transition function is the identity. -/
@[simp] private theorem contourRamp_eq_self {t : ℝ} (ht : 2 ≤ t) :
    contourRamp t = t := by
  simp [contourRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)]

/-- The two outward unit directions of the vertical, right-loop or left-loop contour. -/
private def contourTailDirections : MeijerContourKind → ℂ × ℂ
  | .vertical => (-I, I)
  | .rightLoop => (1, 1)
  | .leftLoop => (-1, -1)

section BarnesExtension

variable {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}

/-- The Meijer contour obtained by attaching smooth tails to the compact Barnes curve. -/
private def contourFromBarnes (C : BarnesContour left right) (hC : ContDiff ℝ 1 C.curve)
    (kind : MeijerContourKind) : MeijerGContour where
  path t := C.curve t + (contourTailDirections kind).1 * (contourRamp (-t) : ℂ) +
    (contourTailDirections kind).2 * (contourRamp t : ℂ)
  smooth := by
    have hh := ofRealCLM.contDiff.comp contDiff_contourRamp
    have hl := ofRealCLM.contDiff.comp (contDiff_contourRamp.comp contDiff_id.neg)
    exact (hC.add (contDiff_const.mul hl)).add (contDiff_const.mul hh)
  kind := kind

/-- Before time zero the path extends from the lower endpoint in the first tail direction. -/
private theorem contourFromBarnes_path_left (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (kind : MeijerContourKind)
    {t : ℝ} (ht : t ≤ 0) :
    (contourFromBarnes C hC kind).path t =
      contourPoint C.baseline (-C.height) +
        (contourTailDirections kind).1 * (contourRamp (-t) : ℂ) := by
  simp only [contourFromBarnes, hcl t ht, contourRamp_eq_zero (ht.trans zero_le_one),
    ofReal_zero, mul_zero, add_zero, C.lower_endpoint]
  simp [contourPoint, sub_eq_add_neg, mul_comm]

/-- After time one the path extends from the upper endpoint in the second tail direction. -/
private theorem contourFromBarnes_path_right (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1)
    (kind : MeijerContourKind)
    {t : ℝ} (ht : 1 ≤ t) :
    (contourFromBarnes C hC kind).path t =
      contourPoint C.baseline C.height + (contourTailDirections kind).2 * (contourRamp t : ℂ) := by
  have hn : -t ≤ 1 := by linarith
  simp only [contourFromBarnes, hcr t ht, contourRamp_eq_zero hn, ofReal_zero, mul_zero, add_zero,
    C.upper_endpoint]
  simp [contourPoint, mul_comm]

/-- On the unit interval the augmented path agrees with the Barnes curve. -/
private theorem contourFromBarnes_path_center (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (kind : MeijerContourKind)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (contourFromBarnes C hC kind).path t = C.curve t := by
  have hn : -t ≤ 1 := by linarith [ht.1]
  simp only [contourFromBarnes, contourRamp_eq_zero ht.2, contourRamp_eq_zero hn, ofReal_zero,
    mul_zero, add_zero]

/-- Attaching the prescribed tails to a constant-ended Barnes curve gives the required geometry.
-/
private theorem contourFromBarnes_geometry (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    : (contourFromBarnes C hC kind).Geometry := by
  refine ⟨2, by norm_num, contourPoint C.baseline (-C.height),
    contourPoint C.baseline C.height, ?_⟩
  cases kind <;> constructor <;> intro t ht
  all_goals first
    | rw [contourFromBarnes_path_left C hC hcl _ (by linarith),
        contourRamp_eq_self (by linarith)]
      simp [contourTailDirections, mul_comm, sub_eq_add_neg]
    | rw [contourFromBarnes_path_right C hC hcr _ (by linarith), contourRamp_eq_self ht]
      simp [contourTailDirections, sub_eq_add_neg]

/-- A point avoided by the core and separated from the tails stays off the augmented contour. -/
private theorem contourFromBarnes_avoids (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    {q : ℂ} (hqRe : q.re ≠ C.baseline)
    (hqIm : |q.im| < C.height) (hqCore : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q) :
    ∀ t : ℝ, (contourFromBarnes C hC kind).path t ≠ q := by
  intro t
  by_cases hl : t ≤ 0
  · rw [contourFromBarnes_path_left C hC hcl kind hl]
    cases kind <;> intro h
    · exact hqRe (by simpa [contourTailDirections, mul_re] using (congrArg re h).symm)
    · exact (abs_lt.mp hqIm).1.ne (by simpa [contourTailDirections] using congrArg im h)
    · exact (abs_lt.mp hqIm).1.ne (by simpa [contourTailDirections] using congrArg im h)
  by_cases hr : 1 ≤ t
  · rw [contourFromBarnes_path_right C hC hcr kind hr]
    cases kind <;> intro h
    · exact hqRe (by simpa [contourTailDirections, mul_re] using (congrArg re h).symm)
    · exact (abs_lt.mp hqIm).2.ne (by simpa [contourTailDirections] using (congrArg im h).symm)
    · exact (abs_lt.mp hqIm).2.ne (by simpa [contourTailDirections] using (congrArg im h).symm)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_ge hl, le_of_not_ge hr⟩
  rw [contourFromBarnes_path_center C hC kind ht]
  exact hqCore t ht

/-- Avoidance on the compact Barnes core extends to the constant end pieces. -/
private theorem barnesCurve_avoids (C : BarnesContour left right)
    (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1)
    {q : ℂ} (hq : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q) :
    ∀ t : ℝ, C.curve t ≠ q := by
  intro t
  by_cases hl : t ≤ 0
  · rw [hcl t hl]
    exact hq 0 ⟨le_rfl, zero_le_one⟩
  by_cases hr : 1 ≤ t
  · rw [hcr t hr]
    exact hq 1 ⟨zero_le_one, le_rfl⟩
  exact hq t ⟨le_of_not_ge hl, le_of_not_ge hr⟩

/-- The index integral over the central interval equals the original Barnes integral of the Cauchy
kernel. -/
private theorem contourFromBarnes_centerIntegral (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    {q : ℂ}
    (hqCore : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q)
    (hqL : ∀ t : ℝ, (contourFromBarnes C hC kind).path t ≠ q) :
    curveIndexIntegral (contourFromBarnes C hC kind).path q 0 1 =
      curveIndexIntegral C.curve q 0 1 := by
  simpa only [id_eq] using curveIndexIntegral_eq_reparam
    (contourFromBarnes C hC kind).smooth hC (reparam := id) contDiff_id hqL
    (barnesCurve_avoids C hcl hcr hqCore) (a := 0) (b := 1) (by
      intro t ht
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact contourFromBarnes_path_center C hC kind (Ioo_subset_Icc_self ht))

/-- The vertical tails contribute ordinary vertical index integrals. -/
private theorem contourFromBarnes_verticalIntegrals (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1)
    {q : ℂ} {R : ℝ} (hR : 2 ≤ R)
    (hqRe : q.re ≠ C.baseline)
    (hq : ∀ t : ℝ, (contourFromBarnes C hC .vertical).path t ≠ q) :
    curveIndexIntegral (contourFromBarnes C hC .vertical).path q (-R) 0 =
      verticalIndexIntegral q C.baseline (-(C.height + R)) (-C.height) ∧
    curveIndexIntegral (contourFromBarnes C hC .vertical).path q 1 R =
      verticalIndexIntegral q C.baseline C.height (C.height + R) := by
  let V := contourPoint C.baseline
  have hV (y : ℝ) : V y ≠ q := fun h =>
    hqRe ((congrArg re h).symm.trans (contourPoint_re _ _))
  have hL := (contourFromBarnes C hC .vertical).smooth
  constructor
  · let reparam (t : ℝ) := -C.height - contourRamp (-t)
    have hreparam : ContDiff ℝ 1 reparam :=
      contDiff_const.sub (contDiff_contourRamp.comp contDiff_id.neg)
    have h := curveIndexIntegral_eq_reparam (a := -R) (b := 0)
      hL (contDiff_contourPoint_vertical _) hreparam hq hV (by
        intro t ht
        rw [max_eq_right (by linarith)] at ht
        rw [contourFromBarnes_path_left C hC hcl _ ht.2.le]
        simp [reparam, contourPoint, contourTailDirections]; ring)
    rw [curveIndexIntegral_vertical] at h
    simpa [reparam, contourRamp_eq_self hR, show -C.height - R = -(C.height + R) by ring] using h
  · let reparam (t : ℝ) := C.height + contourRamp t
    have hreparam : ContDiff ℝ 1 reparam := contDiff_const.add contDiff_contourRamp
    have h := curveIndexIntegral_eq_reparam (a := 1) (b := R)
      hL (contDiff_contourPoint_vertical _) hreparam hq hV (by
        intro t ht
        rw [min_eq_left (by linarith)] at ht
        rw [contourFromBarnes_path_right C hC hcr _ ht.1.le]
        simp [reparam, contourPoint, contourTailDirections]; ring)
    rw [curveIndexIntegral_vertical] at h
    simpa [reparam, contourRamp_eq_self hR] using h

/-- The loop tails contribute horizontal index integrals with signed displacement. -/
private theorem contourFromBarnes_horizontalIntegrals (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    {q : ℂ} {R : ℝ} (hR : 2 ≤ R)
    (hqIm : |q.im| < C.height) (e : ℝ)
    (he : contourTailDirections kind = ((e : ℂ), (e : ℂ)))
    (hq : ∀ t : ℝ, (contourFromBarnes C hC kind).path t ≠ q) :
    curveIndexIntegral (contourFromBarnes C hC kind).path q (-R) 0 =
      horizontalIndexIntegral q (C.baseline + e * R) C.baseline (-C.height) ∧
    curveIndexIntegral (contourFromBarnes C hC kind).path q 1 R =
      horizontalIndexIntegral q C.baseline (C.baseline + e * R) C.height := by
  have hL := (contourFromBarnes C hC kind).smooth
  constructor
  · let reparam (t : ℝ) := C.baseline + e * contourRamp (-t)
    have hreparam : ContDiff ℝ 1 reparam :=
      contDiff_const.add (contDiff_const.mul (contDiff_contourRamp.comp contDiff_id.neg))
    have hav (x : ℝ) : contourPoint x (-C.height) ≠ q := fun h =>
      (abs_lt.mp hqIm).1.ne ((contourPoint_im _ _).symm.trans (congrArg im h))
    have h := curveIndexIntegral_eq_reparam (a := -R) (b := 0)
      hL (contDiff_contourPoint_horizontal _) hreparam hq hav (by
        intro t ht
        rw [max_eq_right (by linarith)] at ht
        rw [contourFromBarnes_path_left C hC hcl _ ht.2.le, he]
        simp [reparam, contourPoint]; ring)
    rw [curveIndexIntegral_horizontal] at h
    simpa [reparam, contourRamp_eq_self hR] using h
  · let reparam (t : ℝ) := C.baseline + e * contourRamp t
    have hreparam : ContDiff ℝ 1 reparam :=
      contDiff_const.add (contDiff_const.mul contDiff_contourRamp)
    have hav (x : ℝ) : contourPoint x C.height ≠ q := fun h =>
      (abs_lt.mp hqIm).2.ne ((congrArg im h).symm.trans (contourPoint_im _ _))
    have h := curveIndexIntegral_eq_reparam (a := 1) (b := R)
      hL (contDiff_contourPoint_horizontal _) hreparam hq hav (by
        intro t ht
        rw [min_eq_left (by linarith)] at ht
        rw [contourFromBarnes_path_right C hC hcr _ ht.1.le, he]
        simp [reparam, contourPoint]; ring)
    rw [curveIndexIntegral_horizontal] at h
    simpa [reparam, contourRamp_eq_self hR] using h

/-- The vertical contour closes by two horizontal segments and a vertical return. -/
private theorem contourFromBarnes_verticalClosing (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1)
    (q : ℂ) {R : ℝ} (hR : 2 ≤ R) :
    (contourFromBarnes C hC .vertical).closingIntegral (fun z => (z - q)⁻¹) R =
      horizontalIndexIntegral q C.baseline R (C.height + R) +
        verticalIndexIntegral q R (C.height + R) (-(C.height + R)) +
        horizontalIndexIntegral q R C.baseline (-(C.height + R)) := by
  let L := contourFromBarnes C hC .vertical
  have hu : L.path R = contourPoint C.baseline (C.height + R) := by
    rw [contourFromBarnes_path_right C hC hcr _ (by linarith), contourRamp_eq_self hR]
    simp [contourPoint, contourTailDirections]; ring
  have hl : L.path (-R) = contourPoint C.baseline (-(C.height + R)) := by
    rw [contourFromBarnes_path_left C hC hcl _ (by linarith), neg_neg, contourRamp_eq_self hR]
    simp [contourPoint, contourTailDirections]; ring
  let f (z : ℂ) := (z - q)⁻¹
  change DLMF.Core.segmentIntegral f (L.path R) _ + DLMF.Core.segmentIntegral f _ _ +
    DLMF.Core.segmentIntegral f _ (L.path (-R)) = _
  rw [hu, hl, contourPoint_im, contourPoint_im]
  have hpt (y : ℝ) : (R : ℂ) + I * (y : ℂ) = contourPoint R y := by
    simp [contourPoint, mul_comm]
  rw [hpt, hpt, segmentIntegral_eq_horizontal, segmentIntegral_eq_vertical,
    segmentIntegral_eq_horizontal]

/-- The loop contour closes by a single vertical return segment. -/
private theorem contourFromBarnes_horizontalClosing (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    (q : ℂ) {R : ℝ} (hR : 2 ≤ R)
    (hk : kind ≠ .vertical) (e : ℝ)
    (he : contourTailDirections kind = ((e : ℂ), (e : ℂ))) :
    (contourFromBarnes C hC kind).closingIntegral (fun z => (z - q)⁻¹) R =
      verticalIndexIntegral q (C.baseline + e * R) C.height (-C.height) := by
  let L := contourFromBarnes C hC kind
  have hu : L.path R = contourPoint (C.baseline + e * R) C.height := by
    rw [contourFromBarnes_path_right C hC hcr _ (by linarith), contourRamp_eq_self hR, he]
    simp [contourPoint]; ring
  have hl : L.path (-R) = contourPoint (C.baseline + e * R) (-C.height) := by
    rw [contourFromBarnes_path_left C hC hcl _ (by linarith), neg_neg, contourRamp_eq_self hR, he]
    simp [contourPoint]; ring
  have hc : L.closingIntegral (fun z => (z - q)⁻¹) R =
      DLMF.Core.segmentIntegral (fun z => (z - q)⁻¹) (L.path R) (L.path (-R)) := by
    cases kind
    · exact (hk rfl).elim
    · rfl
    · rfl
  change L.closingIntegral _ R = _
  rw [hc, hu, hl, segmentIntegral_eq_vertical]

/-- The Barnes relative index subtracts the straight baseline contribution from the core integral.
-/
private theorem barnesRelativeIndex_eq (C : BarnesContour left right)
    (q : ℂ) :
    barnesRelativeIndex C.curve C.baseline C.height q = contourIndexFactor *
      (curveIndexIntegral C.curve q 0 1 -
        verticalIndexIntegral q C.baseline (-C.height) C.height) := by
  simp only [barnesRelativeIndex_def, curveIndexIntegral, verticalIndexIntegral,
    contourIndexFactor, div_eq_mul_inv, one_mul, ← intervalIntegral.integral_const_mul,
    contourPoint, mul_comm]

/-- The truncated index integral splits into a lower tail, the Barnes core and an upper tail. -/
private theorem contourFromBarnes_indexIntegral (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    {q : ℂ} {R : ℝ}
    (hqCore : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q)
    (hq : ∀ t : ℝ, (contourFromBarnes C hC kind).path t ≠ q) :
    curveIndexIntegral (contourFromBarnes C hC kind).path q (-R) R =
      curveIndexIntegral (contourFromBarnes C hC kind).path q (-R) 0 +
      curveIndexIntegral C.curve q 0 1 +
      curveIndexIntegral (contourFromBarnes C hC kind).path q 1 R := by
  let L := contourFromBarnes C hC kind
  rw [← contourFromBarnes_centerIntegral C hC hcl hcr kind hqCore hq,
    curveIndexIntegral_add_adjacent L.smooth hq (-R) 0 1,
    curveIndexIntegral_add_adjacent L.smooth hq (-R) 1 R]

/-- The vertical winding adds a clockwise turn to the relative index for points right of the
baseline. -/
private theorem contourFromBarnes_verticalWinding (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1)
    {q : ℂ} {R : ℝ} (hR : 2 ≤ R)
    (hσR : C.baseline < R) (hqR : q.re < R)
    (hqRe : q.re ≠ C.baseline) (hqIm : |q.im| < C.height)
    (hqCore : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q) :
    (contourFromBarnes C hC .vertical).winding q R =
      barnesRelativeIndex C.curve C.baseline C.height q +
        (if C.baseline < q.re then -1 else 0) := by
  let L := contourFromBarnes C hC .vertical
  have hq := contourFromBarnes_avoids C hC hcl hcr .vertical hqRe hqIm hqCore
  obtain ⟨hl, hu⟩ := contourFromBarnes_verticalIntegrals C hC hcl hcr hR hqRe hq
  have hMid := contourFromBarnes_indexIntegral C hC hcl hcr .vertical (R := R) hqCore hq
  have hclo := contourFromBarnes_verticalClosing C hC hcl hcr q hR
  let Y := C.height + R
  have hY : 0 < Y := by dsimp only [Y]; linarith [C.height_pos]
  have hRect := rectangleIndex_eq q (y := -Y) (Y := Y) hσR (by linarith)
    (by dsimp only [Y]; linarith [(abs_lt.mp hqIm).1])
    (by dsimp only [Y]; linarith [(abs_lt.mp hqIm).2]) hqRe hqR.ne
  have hsum : verticalIndexIntegral q C.baseline (-Y) (-C.height) +
        verticalIndexIntegral q C.baseline (-C.height) C.height +
        verticalIndexIntegral q C.baseline C.height Y =
      verticalIndexIntegral q C.baseline (-Y) Y := by
    rw [verticalIndexIntegral_add_adjacent hqRe, verticalIndexIntegral_add_adjacent hqRe]
  change contourIndexFactor * (curveIndexIntegral L.path q (-R) R +
    L.closingIntegral (fun z => (z - q)⁻¹) R) = _
  rw [hMid, hl, hu, hclo, barnesRelativeIndex_eq C,
    horizontalIndexIntegral_symm q C.baseline R (-Y), verticalIndexIntegral_symm q R (-Y) Y]
  by_cases h : C.baseline < q.re
  · simp only [h, hqR, and_self, ite_true] at hRect ⊢
    linear_combination contourIndexFactor * hsum - hRect
  · simp only [h, false_and, ite_false] at hRect ⊢
    linear_combination contourIndexFactor * hsum - hRect

/-- The loop winding is the relative index plus the rectangular tail contribution. -/
private theorem contourFromBarnes_horizontalWinding (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    {q : ℂ} {R : ℝ} (hR : 2 ≤ R)
    (hqRe : q.re ≠ C.baseline) (hqIm : |q.im| < C.height)
    (hqCore : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q)
    (hk : kind ≠ .vertical) (e : ℝ)
    (he : contourTailDirections kind = ((e : ℂ), (e : ℂ))) :
    (contourFromBarnes C hC kind).winding q R =
      barnesRelativeIndex C.curve C.baseline C.height q - contourIndexFactor *
        (horizontalIndexIntegral q C.baseline (C.baseline + e * R) (-C.height) -
          horizontalIndexIntegral q C.baseline (C.baseline + e * R) C.height +
          verticalIndexIntegral q (C.baseline + e * R) (-C.height) C.height -
          verticalIndexIntegral q C.baseline (-C.height) C.height) := by
  let L := contourFromBarnes C hC kind
  have hq := contourFromBarnes_avoids C hC hcl hcr kind hqRe hqIm hqCore
  obtain ⟨hl, hu⟩ := contourFromBarnes_horizontalIntegrals C hC hcl hcr kind hR hqIm e he hq
  have hMid := contourFromBarnes_indexIntegral C hC hcl hcr kind (R := R) hqCore hq
  have hclo := contourFromBarnes_horizontalClosing C hC hcl hcr kind q hR hk e he
  change contourIndexFactor * (curveIndexIntegral L.path q (-R) R +
    L.closingIntegral (fun z => (z - q)⁻¹) R) = _
  rw [hMid, hl, hu, hclo, barnesRelativeIndex_eq C,
    horizontalIndexIntegral_symm q C.baseline (C.baseline + e * R) (-C.height),
    verticalIndexIntegral_symm q (C.baseline + e * R) (-C.height) C.height]
  ring

/-- The limiting winding equals the Barnes relative index plus the signed contribution of the
chosen side. -/
private theorem contourFromBarnes_tendsto_winding (C : BarnesContour left right)
    (hC : ContDiff ℝ 1 C.curve) (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1) (kind : MeijerContourKind)
    {q : ℂ} (hqRe : q.re ≠ C.baseline)
    (hqIm : |q.im| < C.height) (hqCore : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q) :
    Tendsto (fun R : ℝ => (contourFromBarnes C hC kind).winding q R) atTop
      (𝓝 (barnesRelativeIndex C.curve C.baseline C.height q +
        if kind = .leftLoop then (if q.re < C.baseline then 1 else 0)
          else (if C.baseline < q.re then -1 else 0))) := by
  apply tendsto_const_nhds.congr'
  have hy : -C.height < C.height := by linarith [C.height_pos]
  cases kind
  · filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_gt_atTop C.baseline,
      eventually_gt_atTop q.re] with R hR hσR hqR
    symm
    simpa using contourFromBarnes_verticalWinding C hC hcl hcr hR hσR hqR hqRe hqIm hqCore
  · filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_gt_atTop (q.re - C.baseline)] with
      R hR hRq
    have H := contourFromBarnes_horizontalWinding C hC hcl hcr .rightLoop hR hqRe hqIm hqCore
      (by decide) 1 (by simp [contourTailDirections])
    have hqR : q.re < C.baseline + R := by linarith
    have hRect := rectangleIndex_eq q (x := C.baseline) (X := C.baseline + R)
      (by linarith) hy (abs_lt.mp hqIm).1 (abs_lt.mp hqIm).2 hqRe hqR.ne
    simp only [one_mul] at H
    rw [H, hRect]
    by_cases h : C.baseline < q.re <;> simp [h, hqR, sub_eq_add_neg]
  · filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_gt_atTop (C.baseline - q.re)] with
      R hR hRq
    have H := contourFromBarnes_horizontalWinding C hC hcl hcr .leftLoop hR hqRe hqIm hqCore
      (by decide) (-1) (by simp [contourTailDirections])
    have hqR : C.baseline - R < q.re := by linarith
    have hRect := rectangleIndex_eq q (x := C.baseline - R) (X := C.baseline)
      (by linarith) hy (abs_lt.mp hqIm).1 (abs_lt.mp hqIm).2 hqR.ne' hqRe
    simp only [neg_one_mul, ← sub_eq_add_neg] at H
    rw [H, horizontalIndexIntegral_symm q (C.baseline - R) C.baseline (-C.height),
      horizontalIndexIntegral_symm q (C.baseline - R) C.baseline C.height]
    by_cases h : q.re < C.baseline
    · simp only [hqR, h, eq_self, and_self, ite_true] at hRect ⊢
      linear_combination -hRect
    · simp only [hqR, h, eq_self, and_false, ite_true, ite_false] at hRect ⊢
      linear_combination -hRect

end BarnesExtension

/-- A separating Barnes curve with the required tail clearances yields an admissible Meijer
contour. -/
private theorem contourFromBarnes_admissible (P : MeijerGParameters) (hP : P.Valid)
    {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (hC : ContDiff ℝ 1 C.curve)
    (hcl : ∀ t : ℝ, t ≤ 0 → C.curve t = C.curve 0)
    (hcr : ∀ t : ℝ, 1 ≤ t → C.curve t = C.curve 1)
    (hLeft : ∀ a ∈ P.a.take P.n, ∃ i : Fin m, left i = 1 - a)
    (hRight : ∀ b ∈ P.b.take P.m, ∃ j : Fin n, right j = b)
    (kind : MeijerContourKind) : (contourFromBarnes C hC kind).Admissible P := by
  let L := contourFromBarnes C hC kind
  have hright (j : Fin n) (k : ℕ) : C.baseline < (right j + k).re := by
    simp only [add_re, natCast_re]
    linarith [C.baseline_lt_right j, Nat.cast_nonneg (α := ℝ) k]
  have hleftIm (i : Fin m) (k : ℕ) : |(-left i - k).im| < C.height := by
    simpa only [sub_im, natCast_im, sub_zero, neg_im, abs_neg] using C.left_height i
  have hrightIm (j : Fin n) (k : ℕ) : |(right j + k).im| < C.height := by
    simpa only [add_im, natCast_im, add_zero] using C.right_height j
  have hLA (i : Fin m) (k : ℕ) : ∀ t : ℝ, L.path t ≠ -left i - k :=
    contourFromBarnes_avoids C hC hcl hcr kind (C.baseline_ne_left i k).symm
      (hleftIm i k) (C.avoids_left i k)
  have hLB (j : Fin n) (k : ℕ) : ∀ t : ℝ, L.path t ≠ right j + k :=
    contourFromBarnes_avoids C hC hcl hcr kind (hright j k).ne' (hrightIm j k) (C.avoids_right j k)
  have hRA (i : Fin m) (k : ℕ) :
      Tendsto (fun R : ℝ => L.winding (-left i - k) R) atTop
        (𝓝 (if kind = .leftLoop then 1 else 0)) := by
    have hne := (C.baseline_ne_left i k).symm
    have H := contourFromBarnes_tendsto_winding C hC hcl hcr kind hne
      (hleftIm i k) (C.avoids_left i k)
    rw [C.separates_left i k] at H
    by_cases h : C.baseline < (-left i - k).re
    · have h' := not_lt_of_ge h.le
      simp only [h, h', ite_true, ite_false] at H
      cases kind <;> simpa [L] using H
    · have h' := lt_of_le_of_ne (le_of_not_gt h) hne
      simp only [h, h', ite_true, ite_false] at H
      cases kind <;> simpa [L] using H
  have hRB (j : Fin n) (k : ℕ) :
      Tendsto (fun R : ℝ => L.winding (right j + k) R) atTop
        (𝓝 (if kind = .leftLoop then 0 else -1)) := by
    have h := hright j k
    have h' := not_lt_of_ge h.le
    have H := contourFromBarnes_tendsto_winding C hC hcl hcr kind h.ne'
      (hrightIm j k) (C.avoids_right j k)
    rw [C.separates_right j k] at H
    simp only [h, h', ite_true, ite_false] at H
    cases kind <;> simpa [L] using H
  have hle (a : ℂ) (ha : a ∈ P.a.take P.n) (k : ℕ) :
      ∃ i : Fin m, -left i - k = a - 1 - k := by
    obtain ⟨i, hi⟩ := hLeft a ha
    refine ⟨i, ?_⟩
    rw [hi]
    ring
  refine ⟨hP, contourFromBarnes_geometry C hC hcl hcr kind, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro b hb k
    obtain ⟨j, rfl⟩ := hRight b hb
    exact hLB j k
  · intro a ha k
    obtain ⟨i, hi⟩ := hle a ha k
    exact hi ▸ hLA i k
  · intro b hb k
    obtain ⟨j, rfl⟩ := hRight b hb
    exact hRB j k
  · intro a ha k
    obtain ⟨i, hi⟩ := hle a ha k
    exact hi ▸ hRA i k

/-- For valid Meijer G parameters, DLMF §16.17, each of the three DLMF contour types has an
admissible contour: one separating the poles of `Γ(bⱼ - s)` (`j ≤ m`) from those of
`Γ(1 - aⱼ + s)` (`j ≤ n`) and avoiding every numerator pole. -/
@[dlmf 16.17]
theorem meijerG_contour_exists (P : MeijerGParameters) (hP : P.Valid) (kind : MeijerContourKind) :
    ∃ L : MeijerGContour,L.kind=kind ∧ L.Admissible P := by
  let A := P.a.take P.n
  let B := P.b.take P.m
  let left (i : Fin A.length) := 1 - A[i.val]
  let right (j : Fin B.length) := B[j]
  have hdisjoint (i : Fin A.length) (j : Fin B.length) (k l : ℕ) :
      -left i - k ≠ right j + l := by
    intro h
    apply hP.2.2 A[i] (List.getElem_mem _) B[j] (List.getElem_mem _) (k + l)
    dsimp only [left, right] at h
    push_cast
    linear_combination h
  obtain ⟨C, hC, hcl, hcr⟩ := Complex.exists_barnesContour_smooth left right hdisjoint
  refine ⟨contourFromBarnes C hC kind, rfl,
    contourFromBarnes_admissible P hP C hC hcl hcr ?_ ?_ kind⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i, hi⟩, rfl⟩
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨j, hj⟩, rfl⟩

/-- Whenever more than one contour class applies, the values agree. -/
@[dlmf 16.17]
theorem meijerG_contour_independent {P : MeijerGParameters} {w v v' : ℂ}
    (h : MeijerGHasValueLog P w v) (h' : MeijerGHasValueLog P w v') : v=v' := by
  obtain ⟨L, hL, hLw, _, rfl⟩ := h
  obtain ⟨M, hM, hMw, _, rfl⟩ := h'
  rw [meijerGContour_integral_eq hL hM hLw hMw]

/-- Convergence of the Meijer G integral, DLMF §16.17: for valid parameters and `w` in the
convergence region of a contour type, the contour integral at `z = e^w` converges. -/
@[dlmf 16.17]
theorem meijerG_converges_of_region {P : MeijerGParameters} (hP : P.Valid)
    (kind : MeijerContourKind)
    {w : ℂ} (hw : MeijerGContourRegion P kind w) : MeijerGConvergesLog P w := by
  obtain ⟨L, hkind, hL⟩ := meijerG_contour_exists P hP kind
  have hw' : MeijerGContourRegion P L.kind w := hkind.symm ▸ hw
  exact ⟨_, L, hL, hw', integrable_meijerG_contour hL hw', rfl⟩

/-- If an admissible convergent contour integral at `z = e^w` has value `v`, then
`meijerGLog P w = v` (independence of the contour, DLMF §16.17). -/
@[dlmf 16.17]
theorem meijerGLog_eq_of_value {P : MeijerGParameters} {w v : ℂ} (h : MeijerGHasValueLog P w v) :
    meijerGLog P w=v := by
  exact meijerG_contour_independent (meijerGLog_has_value ⟨v, h⟩) h

/-- Each kind of contour converges on an open region of the logarithmic plane. -/
theorem isOpen_meijerGContourRegion (P : MeijerGParameters) (kind : MeijerContourKind) :
    IsOpen {w : ℂ | MeijerGContourRegion P kind w} := by
  cases kind
  · by_cases h : P.p + P.q < 2 * (P.m + P.n)
    · simpa only [MeijerGContourRegion, h, true_and] using
        isOpen_lt continuous_im.abs (continuous_const
          (y := ((P.m : ℝ) + P.n - ((P.p : ℝ) + P.q) / 2) * π))
    · simp [MeijerGContourRegion, h]
  · by_cases h : P.p < P.q
    · simp [MeijerGContourRegion, h]
    by_cases h' : P.p = P.q ∧ 1 ≤ P.p
    · have hq : 1 ≤ P.q := h'.1 ▸ h'.2
      simpa only [MeijerGContourRegion, h'.1, h'.2, hq, lt_irrefl, true_and, false_or] using
        isOpen_lt continuous_re (continuous_const (y := (0 : ℝ)))
    · simp [MeijerGContourRegion, h, ← and_assoc, h']
  · by_cases h : P.q < P.p
    · simp [MeijerGContourRegion, h]
    by_cases h' : P.p = P.q ∧ 1 ≤ P.p
    · have hq : 1 ≤ P.q := h'.1 ▸ h'.2
      simpa only [MeijerGContourRegion, h'.1, h'.2, hq, lt_irrefl, true_and, false_or] using
        isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re
    · simp [MeijerGContourRegion, h, ← and_assoc, h']

/-- The parameter dependence of a weighted integrand is exponential. -/
private theorem meijer_integrand_eq_exp_mul (P : MeijerGParameters) (L : MeijerGContour)
    (a : ℂ → ℂ) (w : ℂ) (t : ℝ) :
    a (L.path t) * (deriv L.path t * meijerGKernelLog P w (L.path t)) =
      (a (L.path t) * (deriv L.path t * meijerGKernelLog P 0 (L.path t))) *
        exp (L.path t * w) := by
  simp only [meijerGKernelLog, mul_zero, exp_zero, mul_one, mul_assoc]

/-- Differentiating a weighted contour integral inserts the contour variable as an
additional factor. This new integrand is also integrable in the convergence region. -/
theorem integrable_and_hasDerivAt_integral_meijerContour {P : MeijerGParameters}
    {L : MeijerGContour} (a : ℂ → ℂ) (hI : ∀ z, MeijerGContourRegion P L.kind z →
      Integrable (fun t : ℝ => a (L.path t) * (deriv L.path t * meijerGKernelLog P z (L.path t))))
    {w : ℂ} (hw : MeijerGContourRegion P L.kind w) :
    Integrable (fun t : ℝ => L.path t *
      (a (L.path t) * (deriv L.path t * meijerGKernelLog P w (L.path t)))) ∧
    HasDerivAt (fun z => ∫ t : ℝ, a (L.path t) * (deriv L.path t * meijerGKernelLog P z (L.path t)))
      (∫ t : ℝ, L.path t *
        (a (L.path t) * (deriv L.path t * meijerGKernelLog P w (L.path t)))) w := by
  let U := {z : ℂ | MeijerGContourRegion P L.kind z}
  let c (t : ℝ) := a (L.path t) * (deriv L.path t * meijerGKernelLog P 0 (L.path t))
  have he (z : ℂ) (t : ℝ) : c t * exp (L.path t * z) =
      a (L.path t) * (deriv L.path t * meijerGKernelLog P z (L.path t)) :=
    (meijer_integrand_eq_exp_mul _ _ _ _ _).symm
  have hc (z : ℂ) (hz : z ∈ U) : Integrable (fun t => c t * exp (L.path t * z)) := by
    simpa only [he] using hI z hz
  simpa only [he] using
    MeasureTheory.integrable_and_hasDerivAt_integral_mul_exp (isOpen_meijerGContourRegion _ _)
      L.path c L.smooth.continuous.aestronglyMeasurable hc hw

/-- The logarithmic derivative on an admissible contour is its first contour moment. -/
theorem hasDerivAt_meijerGLog_of_contour {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) {w : ℂ} (hw : MeijerGContourRegion P L.kind w) :
    HasDerivAt (meijerGLog P)
      ((2 * π * I)⁻¹ *
        ∫ t : ℝ, L.path t * (deriv L.path t * meijerGKernelLog P w (L.path t))) w := by
  have H := (integrable_and_hasDerivAt_integral_meijerContour (fun _ => 1)
    (fun z hz => by simpa only [one_mul] using integrable_meijerG_contour hL hz) hw).2
  simp only [one_mul] at H
  refine (H.const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_meijerGContourRegion P L.kind).mem_nhds hw] with z hz
  exact meijerGLog_eq_of_value ⟨L, hL, hz, integrable_meijerG_contour hL hz, rfl⟩

/-- The Meijer G function `w ↦ G(e^w)` is analytic on the open set where its contour integral
converges, DLMF §16.17. -/
@[dlmf 16.17]
theorem analyticOnNhd_meijerGLog (P : MeijerGParameters) (hP : P.Valid) :
    AnalyticOnNhd ℂ (meijerGLog P) {w | MeijerGConvergesLog P w} := by
  intro w hw
  obtain ⟨_, L, hL, hreg, -, -⟩ := hw
  have hL' : L.Admissible P := ⟨hP, hL.2⟩
  let U := {w : ℂ | MeijerGContourRegion P L.kind w}
  have hU : IsOpen U := isOpen_meijerGContourRegion _ _
  refine (DifferentiableOn.analyticOnNhd ?_ hU) w hreg
  exact fun z hz =>
    (hasDerivAt_meijerGLog_of_contour hL' hz).differentiableAt.differentiableWithinAt

/-- The distance between points controls the change in absolute imaginary part. -/
private theorem abs_im_le_abs_im_add_dist' (z w : ℂ) : |z.im| ≤ |w.im| + dist z w := by
  have H := abs_im_le_norm (z - w)
  rw [sub_im, ← dist_eq_norm] at H
  have h := abs_abs_sub_abs_le z.im w.im
  linarith [(le_abs_self (|z.im| - |w.im|)).trans (h.trans H)]

/-- Identical Barnes curves give identical augmented contours of a fixed type. -/
private theorem contourFromBarnes_eq_of_curve_eq {m n : ℕ}
    {left left' : Fin m → ℂ} {right right' : Fin n → ℂ}
    {C : BarnesContour left right} {D : BarnesContour left' right'}
    (hC : ContDiff ℝ 1 C.curve) (hD : ContDiff ℝ 1 D.curve) (h : D.curve = C.curve)
    (k : MeijerContourKind) : contourFromBarnes D hD k = contourFromBarnes C hC k := by
  unfold contourFromBarnes
  congr 1
  rw [h]

/-- A Meijer G contour of type `k` that remains admissible under small independent perturbations
of the upper and lower parameters about `u` and `v`. -/
private structure StableContour (P : MeijerGParameters) (u : Fin P.p → ℂ) (v : Fin P.q → ℂ)
    (k : MeijerContourKind) where
  /-- The common integration contour for all nearby parameter vectors. -/
  L : MeijerGContour
  /-- The real coordinate from which the two affine tails are measured. -/
  baseline : ℝ
  /-- The positive vertical offset of the upper tail and its reflection. -/
  height : ℝ
  /-- The common radius for coordinatewise changes in the parameters. -/
  radius : ℝ
  /-- The contour has the prescribed type. -/
  kind_eq : L.kind = k
  /-- The upper and lower offsets have strictly positive separation. -/
  height_pos : 0 < height
  /-- The perturbation radius is strictly positive. -/
  radius_pos : 0 < radius
  /-- For `t ≤ -2` the path follows the lower affine tail. -/
  lower : ∀ t : ℝ, t ≤ -2 →
    L.path t = contourPoint baseline (-height) + (contourTailDirections k).1 * (-(t : ℂ))
  /-- For `t ≥ 2` the path follows the upper affine tail. -/
  upper : ∀ t : ℝ, 2 ≤ t →
    L.path t = contourPoint baseline height + (contourTailDirections k).2 * (t : ℂ)
  /-- Within the closed polydisk the contour stays admissible and the numerator parameters have
  imaginary parts bounded in absolute value by `height - radius`. -/
  stable : ∀ (a : Fin P.p → ℂ) (b : Fin P.q → ℂ),
    (∀ i, dist (a i) (u i) ≤ radius) → (∀ j, dist (b j) (v j) ≤ radius) →
    L.Admissible (withCoordinates P a b) ∧
      (∀ a' ∈ (List.ofFn a).take P.n, |a'.im| ≤ height - radius) ∧
      (∀ b' ∈ (List.ofFn b).take P.m, |b'.im| ≤ height - radius)

/-- Valid parameters admit a contour of the prescribed type stable under nearby parameter changes.
-/
private theorem exists_stable_contour_ofFn (P : MeijerGParameters) (hP : P.Valid)
    (u : Fin P.p → ℂ) (v : Fin P.q → ℂ) (hu : List.ofFn u = P.a) (hv : List.ofFn v = P.b)
    (kind : MeijerContourKind) : Nonempty (StableContour P u v kind) := by
  let left (a : Fin P.p → ℂ) (i : Fin P.n) := 1 - a (Fin.castLE hP.2.1 i)
  let right (b : Fin P.q → ℂ) (j : Fin P.m) := b (Fin.castLE hP.1 j)
  have hdisjoint (i : Fin P.n) (j : Fin P.m) (k l : ℕ) :
      -left u i - k ≠ right v j + l := by
    intro he
    have hu' : u (Fin.castLE hP.2.1 i) ∈ P.a.take P.n := by
      have H : u (Fin.castLE hP.2.1 i) ∈ (List.ofFn u).take P.n := by
        rw [take_ofFn_eq_castLE hP.2.1, List.mem_ofFn']
        exact ⟨i, rfl⟩
      exact (congrArg (fun l : List ℂ => u (Fin.castLE hP.2.1 i) ∈ l.take P.n) hu).mp H
    have hv' : v (Fin.castLE hP.1 j) ∈ P.b.take P.m := by
      have H : v (Fin.castLE hP.1 j) ∈ (List.ofFn v).take P.m := by
        rw [take_ofFn_eq_castLE hP.1, List.mem_ofFn']
        exact ⟨j, rfl⟩
      exact (congrArg (fun l : List ℂ => v (Fin.castLE hP.1 j) ∈ l.take P.m) hv).mp H
    apply hP.2.2 _ hu' _ hv' (k + l)
    dsimp only [left, right] at he
    push_cast
    linear_combination he
  obtain ⟨C, hC, hcl, hcr⟩ := Complex.exists_barnesContour_smooth _ _ hdisjoint
  obtain ⟨ε, hε, hL, hR, hstable⟩ := C.exists_stable_contour
  let L := contourFromBarnes C hC kind
  refine ⟨⟨L, C.baseline, C.height, ε / 2, rfl, C.height_pos, half_pos hε, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [contourFromBarnes_path_left C hC hcl kind (by linarith),
      contourRamp_eq_self (by linarith), ofReal_neg]
  · intro t ht
    rw [contourFromBarnes_path_right C hC hcr kind (by linarith), contourRamp_eq_self ht]
  · intro a b ha hb
    let P' := withCoordinates P a b
    have hε' : ε / 2 < ε := half_lt_self hε
    have hLa (i : Fin P.n) : dist (left a i) (left u i) < ε := by
      simpa only [left, dist_sub_left] using (ha (Fin.castLE hP.2.1 i)).trans_lt hε'
    have hRb (j : Fin P.m) : dist (right b j) (right v j) < ε :=
      (hb (Fin.castLE hP.1 j)).trans_lt hε'
    obtain ⟨D, _, _, hcurve⟩ := hstable hLa hRb
    have hD : ContDiff ℝ 1 D.curve := hcurve ▸ hC
    have hdl : ∀ t : ℝ, t ≤ 0 → D.curve t = D.curve 0 := by simpa only [hcurve] using hcl
    have hdr : ∀ t : ℝ, 1 ≤ t → D.curve t = D.curve 1 := by simpa only [hcurve] using hcr
    have hLeft (a' : ℂ) (ha' : a' ∈ P'.a.take P'.n) : ∃ i, left a i = 1 - a' := by
      simp only [P', withCoordinates, take_ofFn_eq_castLE hP.2.1, List.mem_ofFn'] at ha'
      obtain ⟨i, rfl⟩ := ha'
      exact ⟨i, rfl⟩
    have hRight (b' : ℂ) (hb' : b' ∈ P'.b.take P'.m) : ∃ j, right b j = b' := by
      simp only [P', withCoordinates, take_ofFn_eq_castLE hP.1, List.mem_ofFn'] at hb'
      exact hb'
    have hP' : P'.Valid := by
      refine ⟨?_, ?_, ?_⟩
      · change P.m ≤ (List.ofFn b).length
        rw [List.length_ofFn]
        exact hP.1
      · change P.n ≤ (List.ofFn a).length
        rw [List.length_ofFn]
        exact hP.2.1
      · intro a' ha' b' hb' k he
        obtain ⟨i, hi⟩ := hLeft a' ha'
        obtain ⟨j, hj⟩ := hRight b' hb'
        apply D.leftPole_ne_rightPole i j k 0
        rw [hi, hj]
        linear_combination he
    refine ⟨?_, ?_, ?_⟩
    · have H := contourFromBarnes_admissible P' hP' D hD hdl hdr hLeft hRight kind
      rwa [contourFromBarnes_eq_of_curve_eq hC hD hcurve] at H
    · intro a' ha'
      rw [take_ofFn_eq_castLE hP.2.1, List.mem_ofFn'] at ha'
      obtain ⟨i, rfl⟩ := ha'
      have hi := hL i
      simp only [left, sub_im, one_im, zero_sub, abs_neg] at hi
      linarith [ha (Fin.castLE hP.2.1 i),
        abs_im_le_abs_im_add_dist' (a (Fin.castLE hP.2.1 i)) (u (Fin.castLE hP.2.1 i))]
    · intro b' hb'
      rw [take_ofFn_eq_castLE hP.1, List.mem_ofFn'] at hb'
      obtain ⟨j, rfl⟩ := hb'
      linarith [hR j, hb (Fin.castLE hP.1 j),
        abs_im_le_abs_im_add_dist' (b (Fin.castLE hP.1 j)) (v (Fin.castLE hP.1 j))]

/-- The upper and lower parameter norms have a common bound in a coordinate neighborhood. -/
private theorem coordinateNeighborhood_norm_bounds (P : MeijerGParameters)
    (x : P.Coordinates) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M ≥ 0, ∀ y ∈ P.coordinateNeighborhood x ε,
      (∀ a ∈ (withCoordinates P y.1 y.2).a, ‖a‖ ≤ M) ∧
        ∀ b ∈ (withCoordinates P y.1 y.2).b, ‖b‖ ≤ M := by
  let A := ∑ i, ‖x.1 i‖
  let B := ∑ j, ‖x.2 j‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M := A + B + ε
  refine ⟨M, by dsimp only [M]; positivity, fun y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := MeijerGParameters.mem_coordinateNeighborhood.mp hy
  have H (z w : ℂ) : ‖z‖ ≤ ‖w‖ + dist z w := by
    calc
      _ = ‖w + (z - w)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ _ := by rw [dist_eq_norm]; exact norm_add_le _ _
  constructor
  · intro a ha
    change a ∈ List.ofFn y.1 at ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    have hu : ‖x.1 i‖ ≤ A :=
      Finset.single_le_sum (f := fun i => ‖x.1 i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    dsimp only [M]
    linarith [H (y.1 i) (x.1 i), h₁ i]
  · intro b hb
    change b ∈ List.ofFn y.2 at hb
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hb
    have hv : ‖x.2 j‖ ≤ B :=
      Finset.single_le_sum (f := fun j => ‖x.2 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    dsimp only [M]
    linarith [H (y.2 j) (x.2 j), h₂ j]

/-- The outward contour direction selected by the sign of the tail. -/
private def tailDirection (kind : MeijerContourKind) (d : ℝ) : ℂ :=
  match kind with
  | .vertical => I * (d : ℂ)
  | .rightLoop => 1
  | .leftLoop => -1

/-- Positive sign selects the upper tail direction. -/
private theorem tailDirection_one (kind : MeijerContourKind) :
    tailDirection kind 1 = (contourTailDirections kind).2 := by
  cases kind <;> simp [tailDirection, contourTailDirections]

/-- Negative sign selects the lower tail direction. -/
private theorem tailDirection_neg_one (kind : MeijerContourKind) :
    tailDirection kind (-1) = (contourTailDirections kind).1 := by
  cases kind <;> simp [tailDirection, contourTailDirections]

/-- Both affine contour directions have unit norm. -/
private theorem norm_tailDirections (kind : MeijerContourKind) :
    ‖(contourTailDirections kind).1‖ = 1 ∧ ‖(contourTailDirections kind).2‖ = 1 := by
  cases kind <;> simp [contourTailDirections]

/-- On a stable tail in the convergence region the kernel decays exponentially up to a polynomial
uniformly in nearby parameters. -/
private theorem StableContour.exists_uniform_kernel_tail {P : MeijerGParameters}
    {x : P.Coordinates} {kind : MeijerContourKind} (C : StableContour P x.1 x.2 kind)
    (hP : P.Valid) {w : ℂ} (hw : MeijerGContourRegion P kind w)
    (u : ℂ) (hu : |u.im| = C.height) {d : ℝ} (hd : |d| = 1) :
    ∃ A > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop,
      ∀ y ∈ P.coordinateNeighborhood x C.radius,
        ‖meijerGKernelLog (withCoordinates P y.1 y.2) w (u + tailDirection kind d * (t : ℂ))‖ ≤
          A * (1 + |t|) ^ K * Real.exp (-δ * |t|) := by
  obtain ⟨M, hM, hN⟩ := coordinateNeighborhood_norm_bounds P x C.radius_pos.le
  have hStable (y : P.Coordinates) (hy : y ∈ P.coordinateNeighborhood x C.radius) :
      C.L.Admissible (withCoordinates P y.1 y.2) ∧
      (∀ a' ∈ (List.ofFn y.1).take P.n, |a'.im| ≤ C.height - C.radius) ∧
        (∀ b' ∈ (List.ofFn y.2).take P.m, |b'.im| ≤ C.height - C.radius) :=
    C.stable y.1 y.2 (MeijerGParameters.mem_coordinateNeighborhood.mp hy).1
      (MeijerGParameters.mem_coordinateNeighborhood.mp hy).2
  have hGap (a : ℂ) (ha : |a.im| ≤ C.height - C.radius) : C.radius ≤ |a.im - u.im| := by
    have H := (neg_le_abs (|a.im| - |u.im|)).trans (abs_abs_sub_abs_le a.im u.im)
    linarith
  cases kind
  · obtain ⟨A, hA, K, h⟩ := exists_uniform_meijer_vertical_tail_bound P hP u w M hM hd
    have hδ : 0 < P.verticalGap w := sub_pos.mpr hw.2
    refine ⟨A, hA, K, P.verticalGap w, hδ, h.mono fun t ht y hy => ?_⟩
    simpa only [tailDirection, ofReal_mul, mul_assoc, neg_mul] using
      ht _ (hStable y hy).1.1 (counts_withCoordinates P y.1 y.2) (hN y hy).1 (hN y hy).2
  · obtain ⟨A, hA, K, δ, hδ, h⟩ := exists_uniform_meijer_right_tail_bound P hP u w M hM
      C.radius_pos (hw.imp_right fun h => ⟨h.1, h.2.2⟩)
    refine ⟨A, hA, K, δ, hδ, h.mono fun t ht y hy => ?_⟩
    simpa only [tailDirection, one_mul] using
      ht _ (hStable y hy).1.1 (counts_withCoordinates P y.1 y.2) (hN y hy).1 (hN y hy).2
        (fun b hb => hGap b ((hStable y hy).2.2 b hb))
  · obtain ⟨A, hA, K, δ, hδ, h⟩ := exists_uniform_meijer_left_tail_bound P hP u w M hM
      C.radius_pos (hw.imp_right fun h => ⟨h.1, h.2.2⟩)
    refine ⟨A, hA, K, δ, hδ, h.mono fun t ht y hy => ?_⟩
    simpa only [tailDirection, neg_one_mul, sub_eq_add_neg] using
      ht _ (hStable y hy).1.1 (counts_withCoordinates P y.1 y.2) (hN y hy).1 (hN y hy).2
        (fun a ha => hGap a ((hStable y hy).2.1 a ha))

/-- A locally affine unit-speed path has derivative of norm one. -/
private theorem norm_deriv_eq_one_of_affine {γ : ℝ → ℂ} {t : ℝ} {a d : ℂ}
    (hd : ‖d‖ = 1) (hγ : γ =ᶠ[𝓝 t] fun s : ℝ => a + d * (s : ℂ)) :
    ‖deriv γ t‖ = 1 := by
  have hD : HasDerivAt (fun s : ℝ => a + d * (s : ℂ)) d t := by
    simpa only [id_eq, ofReal_one, mul_one] using
      (((hasDerivAt_id t).ofReal_comp.const_mul d).const_add a)
  rw [(hD.congr_of_eventuallyEq hγ).deriv, hd]

/-- The two tails of a stable contour admit integrable majorants uniform in the parameter
neighborhood. -/
private theorem StableContour.exists_uniform_integrand_tails {P : MeijerGParameters}
    {x : P.Coordinates} {kind : MeijerContourKind} (C : StableContour P x.1 x.2 kind)
    (hP : P.Valid) {w : ℂ} (hw : MeijerGContourRegion P kind w) :
    ∃ g₁ g₂ : ℝ → ℝ, Integrable g₁ ∧ Integrable g₂ ∧
      (∀ᶠ t : ℝ in atTop, ∀ y ∈ P.coordinateNeighborhood x C.radius,
        ‖meijerGCoordinateIntegrand P C.L w y t‖ ≤ g₁ t) ∧
      ∀ᶠ t : ℝ in atBot, ∀ y ∈ P.coordinateNeighborhood x C.radius,
        ‖meijerGCoordinateIntegrand P C.L w y t‖ ≤ g₂ t := by
  let u := contourPoint C.baseline (-C.height)
  let v := contourPoint C.baseline C.height
  have hu : |u.im| = C.height := by
    simp only [u, contourPoint_im, abs_neg, abs_of_pos C.height_pos]
  have hv : |v.im| = C.height := by
    simp only [v, contourPoint_im, abs_of_pos C.height_pos]
  obtain ⟨A, _, K, δ, hδ, hA⟩ := C.exists_uniform_kernel_tail hP hw v hv (d := 1) (by simp)
  obtain ⟨B, _, N, ε, hε, hB⟩ := C.exists_uniform_kernel_tail hP hw u hu (d := -1) (by simp)
  let g (t : ℝ) := A * (1 + |t|) ^ K * Real.exp (-δ * |t|)
  let h (t : ℝ) := B * (1 + |t|) ^ N * Real.exp (-ε * |t|)
  have hg : Integrable g := by
    simpa only [g, mul_assoc, neg_mul] using
      (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ K).const_mul A
  have hh : Integrable h := by
    simpa only [h, mul_assoc, neg_mul] using
      (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hε N).const_mul B
  refine ⟨g, h, hg, hh, ?_, ?_⟩
  · filter_upwards [hA, eventually_gt_atTop (2 : ℝ)] with t ht ht₂
    intro y hy
    have he : C.L.path =ᶠ[𝓝 t] fun s : ℝ => v + (contourTailDirections kind).2 * (s : ℂ) :=
      mem_of_superset (Ioi_mem_nhds ht₂) fun s hs => C.upper s hs.le
    have hderiv := norm_deriv_eq_one_of_affine (norm_tailDirections kind).2 he
    rw [meijerGCoordinateIntegrand, norm_mul, hderiv, one_mul, C.upper t ht₂.le]
    simpa only [tailDirection_one, g] using ht y hy
  · filter_upwards [tendsto_neg_atBot_atTop.eventually hB, eventually_lt_atBot (-2 : ℝ)]
      with t ht ht₂
    intro y hy
    have he : C.L.path =ᶠ[𝓝 t] fun s : ℝ => u + (-(contourTailDirections kind).1) * (s : ℂ) := by
      filter_upwards [Iio_mem_nhds ht₂] with s hs
      rw [C.lower s hs.le, mul_neg, neg_mul]
    have hnorm : ‖-(contourTailDirections kind).1‖ = 1 := by
      rw [norm_neg, (norm_tailDirections kind).1]
    have hderiv := norm_deriv_eq_one_of_affine hnorm he
    rw [meijerGCoordinateIntegrand, norm_mul, hderiv, one_mul, C.lower t ht₂.le]
    simpa only [tailDirection_neg_one, ofReal_neg, abs_neg, h] using ht y hy

/-- A continuous variation of the parameter coordinates has a common admissible contour
and an integrable majorant in a neighborhood of its limiting parameters. -/
theorem exists_stable_meijerGContour_and_bound (P : MeijerGParameters) (hP : P.Valid)
    {kind : MeijerContourKind} {w : ℂ} (hw : MeijerGContourRegion P kind w)
    {X : Type*} [TopologicalSpace X] {x : X → P.Coordinates} {t₀ : X}
    (hx : ContinuousAt x t₀) (hA : List.ofFn (x t₀).1 = P.a) (hB : List.ofFn (x t₀).2 = P.b) :
    ∃ L : MeijerGContour, L.kind = kind ∧ L.Admissible P ∧ ∃ H : ℝ → ℝ, Integrable H ∧
      ∀ᶠ u in 𝓝 t₀, L.Admissible (withCoordinates P (x u).1 (x u).2) ∧
        ∀ t : ℝ, ‖meijerGCoordinateIntegrand P L w (x u) t‖ ≤ H t := by
  obtain ⟨C⟩ := exists_stable_contour_ofFn P hP (x t₀).1 (x t₀).2 hA hB kind
  have hAd (y : P.Coordinates) (hy : y ∈ P.coordinateNeighborhood (x t₀) C.radius) :
      C.L.Admissible (withCoordinates P y.1 y.2) := by
    obtain ⟨hy₁, hy₂⟩ := MeijerGParameters.mem_coordinateNeighborhood.mp hy
    exact (C.stable y.1 y.2 hy₁ hy₂).1
  have hCenter : x t₀ ∈ P.coordinateNeighborhood (x t₀) C.radius :=
    MeijerGParameters.mem_coordinateNeighborhood.mpr
      ⟨fun _ => by simpa only [dist_self] using C.radius_pos.le,
        fun _ => by simpa only [dist_self] using C.radius_pos.le⟩
  have he : withCoordinates P (x t₀).1 (x t₀).2 = P := by rw [withCoordinates, hA, hB]
  obtain ⟨g₁, g₂, hg₁, hg₂, hp, hm⟩ := C.exists_uniform_integrand_tails hP hw
  obtain ⟨H, hH, hBound⟩ := exists_integrable_bound_meijerGCoordinateIntegrand P hP C.L w hAd
    hg₁ hg₂ hp hm
  have hBase := hAd (x t₀) hCenter
  rw [he] at hBase
  refine ⟨C.L, C.kind_eq, hBase, H, hH, ?_⟩
  filter_upwards [P.eventually_mem_coordinateNeighborhood C.radius_pos hx] with t ht
  exact ⟨hAd (x t) ht, hBound (x t) ht⟩

/-- A continuous variation of the finite parameter coordinates preserves validity locally. -/
theorem eventually_valid_withCoordinates (P : MeijerGParameters) (hP : P.Valid)
    {X : Type*} [TopologicalSpace X] {x : X → P.Coordinates} {t₀ : X}
    (hx : ContinuousAt x t₀) (hA : List.ofFn (x t₀).1 = P.a) (hB : List.ofFn (x t₀).2 = P.b) :
    ∀ᶠ t in 𝓝 t₀, (withCoordinates P (x t).1 (x t).2).Valid := by
  obtain ⟨C⟩ := exists_stable_contour_ofFn P hP (x t₀).1 (x t₀).2 hA hB .vertical
  filter_upwards [P.eventually_mem_coordinateNeighborhood C.radius_pos hx] with t ht
  obtain ⟨hAt, hBt⟩ := MeijerGParameters.mem_coordinateNeighborhood.mp ht
  exact (C.stable (x t).1 (x t).2 hAt hBt).1.1

/-- Coordinatewise continuous parameter families preserve the limiting Meijer G value. -/
theorem tendsto_meijerGLog_withCoordinates (P : MeijerGParameters) (hP : P.Valid)
    {w : ℂ} (hw : MeijerGConvergesLog P w)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {x : X → P.Coordinates} {t₀ : X}
    (hx : ContinuousAt x t₀) (ha₀ : List.ofFn (x t₀).1 = P.a) (hb₀ : List.ofFn (x t₀).2 = P.b) :
    Tendsto (fun t => meijerGLog (withCoordinates P (x t).1 (x t).2) w)
      (𝓝 t₀) (𝓝 (meijerGLog P w)) := by
  obtain ⟨_, L, _, hLw, _, _⟩ := hw
  obtain ⟨C⟩ := exists_stable_contour_ofFn P hP (x t₀).1 (x t₀).2 ha₀ hb₀ L.kind
  have hCw : MeijerGContourRegion P C.L.kind w := C.kind_eq.symm ▸ hLw
  have hC (y : P.Coordinates) (hy : y ∈ P.coordinateNeighborhood (x t₀) C.radius) :
      C.L.Admissible (withCoordinates P y.1 y.2) :=
    (C.stable y.1 y.2 (MeijerGParameters.mem_coordinateNeighborhood.mp hy).1
      (MeijerGParameters.mem_coordinateNeighborhood.mp hy).2).1
  obtain ⟨g₁, g₂, hg₁, hg₂, hp, hm⟩ := C.exists_uniform_integrand_tails hP hLw
  have hI := tendsto_integral_meijerGCoordinateIntegrand P hP C.L w C.radius_pos hx
    hC hCw hg₁ hg₂ hp hm
  let κ : ℂ := (2 * (π : ℂ) * I)⁻¹
  have hVal (u : X) (hu : x u ∈ P.coordinateNeighborhood (x t₀) C.radius) :
      meijerGLog (withCoordinates P (x u).1 (x u).2) w =
        κ * ∫ t : ℝ, meijerGCoordinateIntegrand P C.L w (x u) t := by
    have hR := (meijerGContourRegion_withCoordinates_iff P (x u).1 (x u).2 C.L.kind w).mpr hCw
    exact meijerGLog_eq_of_value
      ⟨C.L, hC _ hu, hR, integrable_meijerG_contour (hC _ hu) hR, rfl⟩
  have h₀ : x t₀ ∈ P.coordinateNeighborhood (x t₀) C.radius :=
    MeijerGParameters.mem_coordinateNeighborhood.mpr
      ⟨fun _ => by simpa only [dist_self] using C.radius_pos.le,
        fun _ => by simpa only [dist_self] using C.radius_pos.le⟩
  have hP₀ : withCoordinates P (x t₀).1 (x t₀).2 = P := by
    rw [withCoordinates, ha₀, hb₀]
  have H := hI.const_mul κ
  rw [← hVal t₀ h₀, hP₀] at H
  exact H.congr' ((P.eventually_mem_coordinateNeighborhood C.radius_pos hx).mono
    fun u hu => (hVal u hu).symm)

/-- Bottom-pole collisions remain meaningful in the contour definition; finite multiplicity
collisions are not discarded. -/
@[dlmf 16.17]
theorem tendsto_meijerGLog_of_continuous_parameters {A B : ℝ→List ℂ} {P : MeijerGParameters} {w : ℂ}
    (hA : A 0=P.a) (hB : B 0=P.b)
    (hparam : ∃ r>0,∃ a b : ℝ→ℕ→ℂ,
      (∀ t : ℝ,|t|<r→A t=List.ofFn (fun i : Fin P.p => a t i)) ∧
      (∀ t : ℝ,|t|<r→B t=List.ofFn (fun i : Fin P.q => b t i)) ∧
      (∀ i : Fin P.p,ContinuousAt (fun t => a t i) 0) ∧
      (∀ i : Fin P.q,ContinuousAt (fun t => b t i) 0))
    (hP : P.Valid) (hw : MeijerGConvergesLog P w) :
    Tendsto (fun t : ℝ => meijerGLog {P with a:=A t,b:=B t} w) (𝓝 0) (𝓝 (meijerGLog P w)) := by
  obtain ⟨r, hr, a, b, hAeq, hBeq, ha, hb⟩ := hparam
  let x (t : ℝ) : P.Coordinates := (fun i : Fin P.p => a t i, fun j : Fin P.q => b t j)
  have hx : ContinuousAt x 0 := (continuousAt_pi.mpr ha).prodMk (continuousAt_pi.mpr hb)
  have ha₀ : List.ofFn (x 0).1 = P.a :=
    (hAeq 0 (by simpa only [abs_zero] using hr)).symm.trans hA
  have hb₀ : List.ofFn (x 0).2 = P.b :=
    (hBeq 0 (by simpa only [abs_zero] using hr)).symm.trans hB
  have H := tendsto_meijerGLog_withCoordinates P hP hw hx ha₀ hb₀
  refine H.congr' ?_
  have hSmall : ∀ᶠ u in 𝓝 0, |u| < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hu
  filter_upwards [hSmall] with u hu
  rw [withCoordinates]
  have huA : List.ofFn (x u).1 = A u := (hAeq u hu).symm
  have huB : List.ofFn (x u).2 = B u := (hBeq u hu).symm
  rw [huA, huB]

end DLMF.Hypergeometric
