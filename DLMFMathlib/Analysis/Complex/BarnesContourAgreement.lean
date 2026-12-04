/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContourCycle

import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Independence of separating Barnes contours

Each compact correction contributes its relative winding about the Gamma pole
families. The rectangle between two comparison baselines compensates for the
difference of these relative indices. For kernels whose horizontal edge integrals
vanish at large height, homological Cauchy's theorem identifies the completed
integrals on any two pole-separating contours.
-/

public noncomputable section

open Set Filter MeasureTheory TauCeti.Contour
open scoped Topology

namespace Complex.BarnesContour

variable {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}

/-- The complement of the two pole families of a Barnes kernel. -/
@[expose]
def poleDomain (left : Fin m → ℂ) (right : Fin n → ℂ) : Set ℂ :=
  {z | (∀ i : Fin m, ∀ k : ℕ, z ≠ -left i - k) ∧ (∀ j : Fin n, ∀ k : ℕ, z ≠ right j + k)}

/-- The two pole families exhaust the complement of the Barnes kernel domain. -/
theorem notMem_poleDomain {z : ℂ} (hz : z ∉ poleDomain left right) :
    (∃ (i : Fin m) (k : ℕ), z = -left i - k) ∨ ∃ (j : Fin n) (k : ℕ), z = right j + k := by
  classical
  by_contra h
  obtain ⟨hl, hr⟩ := not_or.mp h
  exact hz ⟨fun i k e => hl ⟨i, k, e⟩, fun j k e => hr ⟨j, k, e⟩⟩

/-- The complement of the finitely many discrete pole arrays is open. -/
theorem isOpen_poleDomain (left : Fin m → ℂ) (right : Fin n → ℂ) :
    IsOpen (poleDomain left right) := by
  have hr (j : Fin n) : IsOpen {z : ℂ | ∀ k : ℕ, z ≠ right j + k} := by
    convert (BarnesResidue.isOpen_ne_sub_nat (-right j)).preimage continuous_neg using 1
    ext z
    constructor <;> intro H k h
    · exact H k (by linear_combination -h)
    · exact H k (by linear_combination -h)
  convert (isOpen_iInter_of_finite (fun i : Fin m =>
    BarnesResidue.isOpen_ne_sub_nat (-left i))).inter (isOpen_iInter_of_finite hr) using 1
  ext z
  simp [poleDomain]

/-- Every point of the central deformation avoids both pole families. -/
theorem curve_mem_poleDomain (C : BarnesContour left right) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.curve t ∈ poleDomain left right :=
  ⟨fun i k => C.avoids_left i k t ht, fun j k => C.avoids_right j k t ht⟩

/-- The comparison baseline also avoids both pole families. -/
theorem baseline_mem_poleDomain (C : BarnesContour left right) (y : ℝ) :
    ((C.baseline : ℂ) + I * (y : ℂ)) ∈ poleDomain left right := by
  constructor
  · intro i k he
    exact C.baseline_ne_left i k (by simpa using congrArg re he)
  · intro j k he
    have H := congrArg re he
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, natCast_re] at H
    linarith [C.baseline_lt_right j, Nat.cast_nonneg (α := ℝ) k]

private theorem isIn_correctionCycle_poleDomain (C : BarnesContour left right) :
    C.correctionCycle.IsIn (poleDomain left right) :=
  C.isIn_correctionCycle (fun _ ht => C.curve_mem_poleDomain ht)
    (fun t _ => C.baseline_mem_poleDomain t)

private abbrev baselineIntegrand (C : BarnesContour left right) (f : ℂ → ℂ) (y : ℝ) : ℂ :=
  I * f ((C.baseline : ℂ) + I * (y : ℂ))

private theorem continuous_baselineIntegrand (C : BarnesContour left right) {f : ℂ → ℂ}
    (hf : ContinuousOn f (poleDomain left right)) : Continuous (baselineIntegrand C f) := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
  have ht : Continuous (fun t : ℝ => (C.baseline : ℂ) + I * (t : ℂ)) :=
    continuous_const.add (continuous_const.mul ofRealCLM.continuous)
  exact ContinuousAt.comp (f := fun t : ℝ => (C.baseline : ℂ) + I * (t : ℂ))
    ((hf _ (C.baseline_mem_poleDomain y)).continuousAt
      ((isOpen_poleDomain left right).mem_nhds (C.baseline_mem_poleDomain y))) ht.continuousAt

/-- Absolute integrability on the two tails and continuity across the middle give
absolute integrability along the entire comparison baseline. -/
theorem integrable_baseline (C : BarnesContour left right) {f : ℂ → ℂ}
    (hf : ContinuousOn f (poleDomain left right)) (hi : C.IsIntegrable f) :
    Integrable (fun y : ℝ => I * f ((C.baseline : ℂ) + I * (y : ℂ))) := by
  change Integrable (baselineIntegrand C f)
  have hc := (continuous_baselineIntegrand C hf).intervalIntegrable
    (μ := volume) (-C.height) C.height
  have hmid := hc.1
  have hlow : IntegrableOn (baselineIntegrand C f) (Iic (-C.height)) :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr hi.lower
  have hhi : IntegrableOn (baselineIntegrand C f) (Ioi C.height) := hi.upper
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := C.height), integrableOn_union]
  refine ⟨?_, hhi⟩
  rw [← Iic_union_Ioc_eq_Iic (neg_le_self C.height_pos.le), integrableOn_union]
  exact ⟨hlow, hmid⟩

/-- The completed contour integral equals the baseline integral plus the compact correction. -/
theorem integral_eq_baseline_add_correction (C : BarnesContour left right) {f : ℂ → ℂ}
    (hf : ContinuousOn f (poleDomain left right)) (hi : C.IsIntegrable f) :
    C.integral f = (∫ y : ℝ, I * f ((C.baseline : ℂ) + I * (y : ℂ))) +
      Cycle.integral f C.correctionCycle := by
  have hΓ := C.integrable_baseline hf hi
  have hsub := intervalIntegral.integral_Iio_sub_Iio'
    (hΓ.integrableOn (s := Iio C.height)) (hΓ.integrableOn (s := Iio (-C.height)))
  have hfull := intervalIntegral.integral_Iic_add_Ioi
    (hΓ.integrableOn (s := Iic C.height)) (hΓ.integrableOn (s := Ioi C.height))
  rw [integral_Iic_eq_integral_Iio] at hfull
  have hcor := C.integral_correctionCycle (f := f)
    (hf.mono (image_subset_iff.mpr fun _ ht => C.curve_mem_poleDomain ht))
    (hf.mono (image_subset_iff.mpr fun y _ => C.baseline_mem_poleDomain y))
  have hmid : (∫ t in (0 : ℝ)..1, deriv C.curve t * f (C.curve t)) =
      (∫ t in (0 : ℝ)..1, f (C.curve t) * deriv C.curve t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [hmid] at hcor
  rw [C.integral_def, hcor]
  linear_combination hfull - hsub

private theorem pole_re_ne_baseline (C : BarnesContour left right) {q : ℂ}
    (hq : q ∉ poleDomain left right) : q.re ≠ C.baseline := by
  rcases notMem_poleDomain hq with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · exact (C.baseline_ne_left i k).symm
  · have H := C.baseline_lt_right j
    simp only [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem pole_abs_im_lt_height (C : BarnesContour left right) {q : ℂ}
    (hq : q ∉ poleDomain left right) : |q.im| < C.height := by
  rcases notMem_poleDomain hq with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · simpa only [sub_im, natCast_im, sub_zero, neg_im, abs_neg] using C.left_height i
  · simpa only [add_im, natCast_im, add_zero] using C.right_height j

private theorem windingNumber_correctionCycle_left (C : BarnesContour left right)
    (i : Fin m) (k : ℕ) :
    Cycle.windingNumber (-left i - k) C.correctionCycle =
      if C.baseline < (-left i - k).re then 1 else 0 := by
  rw [C.windingNumber_correctionCycle (C.baseline_ne_left i k).symm (C.avoids_left i k),
    C.separates_left]

private theorem windingNumber_correctionCycle_right (C : BarnesContour left right)
    (j : Fin n) (k : ℕ) :
    Cycle.windingNumber (right j + k) C.correctionCycle = 0 := by
  have hq : right j + k ∉ poleDomain left right := fun hz => hz.2 j k rfl
  rw [C.windingNumber_correctionCycle (C.pole_re_ne_baseline hq) (C.avoids_right j k),
    C.separates_right]

/-- If the vertical baseline already separates the two pole families, the compact
deformation contributes zero to every kernel holomorphic off those poles. -/
theorem integral_eq_baseline_of_left_poles_lt (C : BarnesContour left right) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (poleDomain left right)) (hi : C.IsIntegrable f)
    (hL : ∀ i : Fin m, (-left i).re < C.baseline) :
    C.integral f = ∫ y : ℝ, I * f ((C.baseline : ℂ) + I * (y : ℂ)) := by
  have hW : C.correctionCycle.IsNullHomologous (poleDomain left right) := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
    rcases notMem_poleDomain hq with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
    · rw [windingNumber_correctionCycle_left]
      apply ite_eq_right
      simp only [sub_re, natCast_re, not_lt]
      linarith [hL i, Nat.cast_nonneg (α := ℝ) k]
    · exact C.windingNumber_correctionCycle_right j k
  rw [C.integral_eq_baseline_add_correction hf.continuousOn hi,
    Cycle.homologyCauchyTheorem (isOpen_poleDomain left right)
      C.isIn_correctionCycle_poleDomain hf hW, add_zero]

private theorem integral_eq_of_sameBaseline (C D : BarnesContour left right) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (poleDomain left right)) (hC : C.IsIntegrable f)
    (hD : D.IsIntegrable f) (hσ : C.baseline = D.baseline) : C.integral f = D.integral f := by
  let A := C.correctionCycle
  let B := D.correctionCycle
  have hIn : (A - B).IsIn (poleDomain left right) := by
    rw [sub_eq_add_neg]
    exact C.isIn_correctionCycle_poleDomain.add
      (Cycle.isIn_neg_iff.mpr D.isIn_correctionCycle_poleDomain)
  have hW : (A - B).IsNullHomologous (poleDomain left right) := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
    rw [map_sub]
    rcases notMem_poleDomain hq with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
    · simp only [A, B, windingNumber_correctionCycle_left, hσ, sub_self]
    · simp only [A, B, windingNumber_correctionCycle_right, sub_self]
  have hi := Cycle.homologyCauchyTheorem (isOpen_poleDomain left right) hIn hf hW
  rw [map_sub] at hi
  rw [C.integral_eq_baseline_add_correction hf.continuousOn hC,
    D.integral_eq_baseline_add_correction hf.continuousOn hD, hσ, sub_eq_zero.mp hi]

private def rectPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private theorem rectPoint_re (x y : ℝ) : (rectPoint x y).re = x := by simp [rectPoint]

@[simp] private theorem rectPoint_im (x y : ℝ) : (rectPoint x y).im = y := by simp [rectPoint]

private theorem rectangle_cycle_index {l r T : ℝ} (hlr : l < r) (hT : 0 < T)
    {q : ℂ} (hql : q.re ≠ l) (hqr : q.re ≠ r) (hqT : |q.im| < T) :
    let A := rectPoint l (-T)
    let B := rectPoint r T
    let Q := (rectPolygon A B).contourCycle
    q ∉ Cycle.trace Q ∧ Cycle.windingNumber q Q = if l < q.re ∧ q.re < r then 1 else 0 := by
  classical
  intro A B Q
  have hY : -T < T := by linarith
  have hInt : q ∈ Ioo A.re B.re ×ℂ Ioo A.im B.im ↔ l < q.re ∧ q.re < r := by
    simp [A, B, mem_reProdIm, (abs_lt.mp hqT).1, (abs_lt.mp hqT).2]
  have hClosed : q ∈ Rectangle A B ↔ l < q.re ∧ q.re < r := by
    simp [A, B, Rectangle, mem_reProdIm, uIcc_of_le hlr.le, uIcc_of_le hY.le,
      (abs_lt.mp hqT).1.le, (abs_lt.mp hqT).2.le, lt_iff_le_and_ne, hql.symm, hqr]
  have hTrace : Cycle.trace Q = frontier (Rectangle A B) := by
    dsimp only [Q]
    rw [Polygon.trace_contourCycle, boundary_rectPolygon]
  have hw : Cycle.windingNumber q Q = windingNumber (rectBoundary A B) 0 4 q := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def]
  rw [hTrace, hw]
  by_cases h : l < q.re ∧ q.re < r
  · have H : q ∈ interior (Rectangle A B) := by
      rw [interior_rectangle (by simpa only [A, B, rectPoint_re] using hlr.le)
        (by simpa only [A, B, rectPoint_im] using hY.le)]
      exact hInt.mpr h
    exact ⟨disjoint_left.1 disjoint_interior_frontier H,
      (windingNumber_rectBoundary_eq_one (hInt.mpr h)).trans (ite_eq_left h).symm⟩
  · have H : q ∉ Rectangle A B := fun hq => h (hClosed.mp hq)
    exact ⟨fun hq => H ((isClosed_rectangle A B).frontier_subset hq),
      (windingNumber_rectBoundary_eq_zero H).trans (ite_eq_right h).symm⟩

private theorem integral_correctionCycle_sub_eq_rectangle (C D : BarnesContour left right)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (poleDomain left right))
    (hσ : C.baseline < D.baseline) {T : ℝ} (hT : C.height < T) :
    Cycle.integral f C.correctionCycle - Cycle.integral f D.correctionCycle =
      (∫ x in C.baseline..D.baseline, f ((x : ℂ) + I * (-T : ℝ))) -
        (∫ x in C.baseline..D.baseline, f ((x : ℂ) + I * (T : ℂ))) +
        (∫ y in -T..T, baselineIntegrand D f y) -
        ∫ y in -T..T, baselineIntegrand C f y := by
  let Ω := poleDomain left right
  let A := rectPoint C.baseline (-T)
  let B := rectPoint D.baseline T
  let Q := (rectPolygon A B).contourCycle
  have hq (q : ℂ) (hq : q ∉ Ω) :
      q ∉ Cycle.trace Q ∧ Cycle.windingNumber q Q =
        if C.baseline < q.re ∧ q.re < D.baseline then 1 else 0 :=
    rectangle_cycle_index hσ (C.height_pos.trans hT) (C.pole_re_ne_baseline hq)
      (D.pole_re_ne_baseline hq) ((C.pole_abs_im_lt_height hq).trans hT)
  have hQ : Q.IsIn Ω := Cycle.isIn_iff.mpr fun q hq' => by
    by_contra hb
    exact (hq q hb).1 hq'
  have hIn : (C.correctionCycle - D.correctionCycle - Q).IsIn Ω := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact (C.isIn_correctionCycle_poleDomain.add
      (Cycle.isIn_neg_iff.mpr D.isIn_correctionCycle_poleDomain)).add (Cycle.isIn_neg_iff.mpr hQ)
  have hW : (C.correctionCycle - D.correctionCycle - Q).IsNullHomologous Ω := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq' => ?_
    have hQw := (hq q hq').2
    have hne := D.pole_re_ne_baseline hq'
    rw [map_sub, map_sub, hQw]
    rcases notMem_poleDomain hq' with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
    · rw [windingNumber_correctionCycle_left, windingNumber_correctionCycle_left]
      rcases hne.lt_or_gt with h | h
      · simp only [h, lt_asymm h, and_true, ite_false, sub_zero, sub_self]
      · simp only [h, lt_asymm h, hσ.trans h, ite_true, and_false, ite_false, sub_self]
    · have hp : D.baseline < (right j + k).re := by
        simp only [add_re, natCast_re]
        linarith [D.baseline_lt_right j, Nat.cast_nonneg (α := ℝ) k]
      simp only [windingNumber_correctionCycle_right, lt_asymm hp, and_false, ite_false, sub_self]
  have hi := Cycle.homologyCauchyTheorem (isOpen_poleDomain left right) hIn hf hW
  rw [map_sub, map_sub] at hi
  rw [sub_eq_zero.mp hi]
  have ht : Cycle.trace Q = frontier (Rectangle A B) := by
    dsimp only [Q]
    rw [Polygon.trace_contourCycle, boundary_rectPolygon]
  have hc : ContinuousOn f (frontier (Rectangle A B)) :=
    hf.continuousOn.mono (ht ▸ Cycle.isIn_iff.mp hQ)
  dsimp only [Q]
  rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.integral_of_raw,
    Nat.cast_ofNat, ← rectBoundary_def, integral_rectBoundary hc]
  simp only [A, B, rectPoint_re, rectPoint_im, smul_eq_mul, baselineIntegrand, mul_comm I,
    intervalIntegral.integral_mul_const]

private theorem integral_eq_of_baseline_lt (C D : BarnesContour left right) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (poleDomain left right)) (hC : C.IsIntegrable f)
    (hD : D.IsIntegrable f) (hσ : C.baseline < D.baseline)
    (hTop : Tendsto (fun T : ℝ => ∫ x in C.baseline..D.baseline, f ((x : ℂ) + I * (T : ℂ)))
      atTop (𝓝 0))
    (hBot : Tendsto (fun T : ℝ => ∫ x in C.baseline..D.baseline, f ((x : ℂ) + I * (-T : ℝ)))
      atTop (𝓝 0)) :
    C.integral f = D.integral f := by
  have hC' := intervalIntegral_tendsto_integral (C.integrable_baseline hf.continuousOn hC)
    tendsto_neg_atTop_atBot tendsto_id
  have hD' := intervalIntegral_tendsto_integral (D.integrable_baseline hf.continuousOn hD)
    tendsto_neg_atTop_atBot tendsto_id
  have H := ((hBot.sub hTop).add hD').sub hC'
  simp only [sub_self, zero_add] at H
  have he := tendsto_nhds_unique_of_eventuallyEq H tendsto_const_nhds
    ((eventually_gt_atTop C.height).mono fun _ hT =>
      (integral_correctionCycle_sub_eq_rectangle C D hf hσ hT).symm)
  rw [C.integral_eq_baseline_add_correction hf.continuousOn hC,
    D.integral_eq_baseline_add_correction hf.continuousOn hD]
  linear_combination -he

/-- Two separating contours with the same pole families have the same completed
integral when the kernel is holomorphic off the poles and the horizontal closing
segments vanish at both ends. -/
theorem integral_eq_of_horizontal_decay (C D : BarnesContour left right) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (poleDomain left right)) (hC : C.IsIntegrable f)
    (hD : D.IsIntegrable f)
    (hTop : Tendsto (fun T : ℝ => ∫ x in C.baseline..D.baseline, f ((x : ℂ) + I * (T : ℂ)))
      atTop (𝓝 0))
    (hBot : Tendsto (fun T : ℝ => ∫ x in C.baseline..D.baseline, f ((x : ℂ) + I * (-T : ℝ)))
      atTop (𝓝 0)) :
    C.integral f = D.integral f := by
  rcases lt_trichotomy C.baseline D.baseline with hσ | hσ | hσ
  · exact integral_eq_of_baseline_lt C D hf hC hD hσ hTop hBot
  · exact integral_eq_of_sameBaseline C D hf hC hD hσ
  · symm
    apply integral_eq_of_baseline_lt D C hf hD hC hσ
    · simpa only [intervalIntegral.integral_symm C.baseline D.baseline, neg_zero] using hTop.neg
    · simpa only [intervalIntegral.integral_symm C.baseline D.baseline, neg_zero] using hBot.neg

/-- A pole in the left array cannot coincide with a pole in the right array. -/
theorem leftPole_ne_rightPole (C : BarnesContour left right) (i : Fin m) (j : Fin n)
    (k l : ℕ) : -left i - k ≠ right j + l := by
  intro h
  have H := C.separates_left i k
  have hσ : C.baseline < (right j + l).re := by
    simp only [add_re, natCast_re]
    linarith [C.baseline_lt_right j, Nat.cast_nonneg (α := ℝ) l]
  rw [h, ite_eq_left hσ, C.separates_right] at H
  exact zero_ne_one H

/-- Extensional equality of the pole arrays preserves the Barnes contour. -/
def congrPoles (C : BarnesContour left right) {left' : Fin m → ℂ} {right' : Fin n → ℂ}
    (hl : left = left') (hr : right = right') : BarnesContour left' right' := by
  subst left'
  subst right'
  exact C

/-- Re-expressing equal pole arrays leaves the baseline unchanged. -/
@[simp]
theorem baseline_congrPoles (C : BarnesContour left right)
    {left' : Fin m → ℂ} {right' : Fin n → ℂ} (hl : left = left') (hr : right = right') :
    (C.congrPoles hl hr).baseline = C.baseline := by
  subst left'
  subst right'
  rfl

/-- Re-expressing equal pole arrays leaves the integral unchanged. -/
@[simp]
theorem integral_congrPoles (C : BarnesContour left right)
    {left' : Fin m → ℂ} {right' : Fin n → ℂ} (hl : left = left') (hr : right = right')
    (f : ℂ → ℂ) : (C.congrPoles hl hr).integral f = C.integral f := by
  subst left'
  subst right'
  rfl

/-- Re-expressing equal pole arrays leaves absolute integrability unchanged. -/
@[simp]
theorem isIntegrable_congrPoles_iff (C : BarnesContour left right)
    {left' : Fin m → ℂ} {right' : Fin n → ℂ} (hl : left = left') (hr : right = right')
    (f : ℂ → ℂ) : (C.congrPoles hl hr).IsIntegrable f ↔ C.IsIntegrable f := by
  subst left'
  subst right'
  rfl

/-- Reindex the pole arrays while keeping their separating contour. -/
def reindex (C : BarnesContour left right) {m' n' : ℕ} (a : Fin m' → Fin m) (b : Fin n' → Fin n) :
    BarnesContour (left ∘ a) (right ∘ b) where
  baseline := C.baseline
  height := C.height
  curve := C.curve
  height_pos := C.height_pos
  left_height := fun i => C.left_height (a i)
  right_height := fun j => C.right_height (b j)
  baseline_lt_right := fun j => C.baseline_lt_right (b j)
  baseline_ne_left := fun i => C.baseline_ne_left (a i)
  piecewiseC1 := C.piecewiseC1
  lower_endpoint := C.lower_endpoint
  upper_endpoint := C.upper_endpoint
  avoids_left := fun i => C.avoids_left (a i)
  avoids_right := fun j => C.avoids_right (b j)
  separates_left := fun i => C.separates_left (a i)
  separates_right := fun j => C.separates_right (b j)

/-- Reindexing the pole arrays keeps the same parametrized integral. -/
@[simp]
theorem integral_reindex (C : BarnesContour left right) {m' n' : ℕ}
    (a : Fin m' → Fin m) (b : Fin n' → Fin n) (f : ℂ → ℂ) :
    (C.reindex a b).integral f = C.integral f := by simp only [integral_def, reindex]

/-- Raising a Gamma parameter by a natural number discards an initial part of its pole
array and preserves the separating contour. -/
def shift (C : BarnesContour left right) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    BarnesContour (fun i => left i + a i) (fun j => right j + b j) := by
  have hl (i : Fin m) (k : ℕ) : -(left i + a i) - k = -left i - ((a i + k : ℕ) : ℂ) := by
    push_cast
    ring
  have hr (j : Fin n) (k : ℕ) : right j + b j + k = right j + ((b j + k : ℕ) : ℂ) := by
    push_cast
    ring
  exact
    { baseline := C.baseline
      height := C.height
      curve := C.curve
      height_pos := C.height_pos
      left_height := fun i => by simpa only [add_im, natCast_im, add_zero] using C.left_height i
      right_height := fun j => by simpa only [add_im, natCast_im, add_zero] using C.right_height j
      baseline_lt_right := fun j => by
        simp only [add_re, natCast_re]
        linarith [C.baseline_lt_right j, Nat.cast_nonneg (α := ℝ) (b j)]
      baseline_ne_left := fun i k => by simpa only [hl] using C.baseline_ne_left i (a i + k)
      piecewiseC1 := C.piecewiseC1
      lower_endpoint := C.lower_endpoint
      upper_endpoint := C.upper_endpoint
      avoids_left := fun i k => by simpa only [hl] using C.avoids_left i (a i + k)
      avoids_right := fun j k => by simpa only [hr] using C.avoids_right j (b j + k)
      separates_left := fun i k => by simpa only [hl] using C.separates_left i (a i + k)
      separates_right := fun j k => by simpa only [hr] using C.separates_right j (b j + k) }

/-- Discarding finitely many poles keeps the same parametrized integral. -/
theorem integral_shift (C : BarnesContour left right) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (f : ℂ → ℂ) : (C.shift a b).integral f = C.integral f := by simp only [integral_def, shift]

/-- Discarding finitely many poles keeps the same absolute integrability condition. -/
theorem isIntegrable_shift_iff (C : BarnesContour left right) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (f : ℂ → ℂ) : (C.shift a b).IsIntegrable f ↔ C.IsIntegrable f := by
  simp only [isIntegrable_iff, shift]

/-- Raising the Gamma parameters keeps the comparison baseline unchanged. -/
@[simp]
theorem baseline_shift (C : BarnesContour left right) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    (C.shift a b).baseline = C.baseline := by simp only [shift]

private theorem relativeIndex_translate (γ : ℝ → ℂ) (σ h : ℝ) (q : ℂ) (d : ℝ) :
    barnesRelativeIndex (fun t => γ t + (d : ℂ)) (σ + d) h (q + (d : ℂ)) =
      barnesRelativeIndex γ σ h q := by
  have he (t : ℝ) : ((σ + d : ℝ) : ℂ) + I * (t : ℂ) - (q + (d : ℂ)) =
      (σ : ℂ) + I * (t : ℂ) - q := by
    push_cast
    ring
  simp only [barnesRelativeIndex_def, deriv_add_const, add_sub_add_right_eq_sub, he]

/-- A real horizontal translation moves both pole arrays along with the contour. -/
def translate (C : BarnesContour left right) (d : ℝ) :
    BarnesContour (fun i => left i - (d : ℂ)) (fun j => right j + (d : ℂ)) := by
  have hl (i : Fin m) (k : ℕ) : -(left i - (d : ℂ)) - k = (-left i - k) + (d : ℂ) := by ring
  have hr (j : Fin n) (k : ℕ) : right j + (d : ℂ) + k = (right j + k) + (d : ℂ) := by ring
  exact
    { baseline := C.baseline + d
      height := C.height
      curve := fun t => C.curve t + (d : ℂ)
      height_pos := C.height_pos
      left_height := fun i => by simpa only [sub_im, ofReal_im, sub_zero] using C.left_height i
      right_height := fun j => by simpa only [add_im, ofReal_im, add_zero] using C.right_height j
      baseline_lt_right := fun j => by
        simpa only [add_re, ofReal_re] using add_lt_add_left (C.baseline_lt_right j) d
      baseline_ne_left := fun i k h => by
        apply C.baseline_ne_left i k
        simp only [hl, add_re, ofReal_re] at h
        exact add_right_cancel h
      piecewiseC1 := C.piecewiseC1.add (.of_contDiffOn contDiff_const.contDiffOn)
      lower_endpoint := by rw [C.lower_endpoint, ofReal_add]; ring
      upper_endpoint := by rw [C.upper_endpoint, ofReal_add]; ring
      avoids_left := fun i k t ht h => C.avoids_left i k t ht (add_right_cancel (hl i k ▸ h))
      avoids_right := fun j k t ht h => C.avoids_right j k t ht (add_right_cancel (hr j k ▸ h))
      separates_left := fun i k => by
        simpa only [hl, relativeIndex_translate, add_re, ofReal_re, add_lt_add_iff_right] using
          C.separates_left i k
      separates_right := fun j k => by
        simpa only [hr, relativeIndex_translate] using C.separates_right j k }

/-- Translating the contour composes the integrand with the same translation. -/
theorem integral_translate (C : BarnesContour left right) (d : ℝ) (f : ℂ → ℂ) :
    (C.translate d).integral f = C.integral (fun z => f (z + (d : ℂ))) := by
  have he (t : ℝ) : ((C.baseline + d : ℝ) : ℂ) + I * (t : ℂ) =
      (C.baseline : ℂ) + I * (t : ℂ) + (d : ℂ) := by
    push_cast
    ring
  simp only [integral_def, translate, he, deriv_add_const]

/-- Pointwise equality off the pole families is sufficient for equality of the integrals. -/
theorem integral_congr_poleDomain (C : BarnesContour left right) {f g : ℂ → ℂ}
    (h : EqOn f g (poleDomain left right)) : C.integral f = C.integral g := by
  rw [C.integral_def, C.integral_def]
  congr 1
  · congr 1
    · exact setIntegral_congr_fun measurableSet_Iio fun t _ => by
        rw [h (C.baseline_mem_poleDomain t)]
    · exact intervalIntegral.integral_congr fun t ht => by
        rw [h (C.curve_mem_poleDomain (by rwa [← uIcc_of_le zero_le_one]))]
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [h (C.baseline_mem_poleDomain t)]

/-- The absolutely integrable kernels on a Barnes contour are closed under addition. -/
theorem IsIntegrable.add {C : BarnesContour left right} {f g : ℂ → ℂ}
    (hf : C.IsIntegrable f) (hg : C.IsIntegrable g) :
    C.IsIntegrable (fun z => f z + g z) := by
  refine ⟨?_, ?_, ?_⟩
  · convert hf.lower.add hg.lower using 1
    funext t
    simp only [Pi.add_apply, mul_add]
  · simpa only [add_mul] using hf.2.1.add hg.2.1
  · convert hf.upper.add hg.upper using 1
    funext t
    simp only [Pi.add_apply, mul_add]

/-- The absolutely integrable kernels on a Barnes contour are closed under multiplication
by constants. -/
theorem IsIntegrable.const_mul {C : BarnesContour left right} {f : ℂ → ℂ}
    (hf : C.IsIntegrable f) (c : ℂ) : C.IsIntegrable (fun z => c * f z) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [IntegrableOn, ← mul_assoc, mul_comm c I] using hf.lower.const_mul c
  · simpa only [← mul_assoc] using hf.2.1.const_mul c
  · simpa only [IntegrableOn, ← mul_assoc, mul_comm c I] using hf.upper.const_mul c

/-- Additivity of a Barnes contour integral on absolute integrability. -/
theorem integral_add (C : BarnesContour left right) {f g : ℂ → ℂ}
    (hf : C.IsIntegrable f) (hg : C.IsIntegrable g) :
    C.integral (fun z => f z + g z) = C.integral f + C.integral g := by
  simp only [integral_def, mul_add, add_mul, MeasureTheory.integral_add hf.lower hg.lower,
    MeasureTheory.integral_add hf.upper hg.upper, intervalIntegral.integral_add hf.2.1 hg.2.1]
  abel

/-- Multiplication by a constant commutes with the completed Barnes integral. -/
theorem integral_const_mul (C : BarnesContour left right) (c : ℂ) (f : ℂ → ℂ) :
    C.integral (fun z => c * f z) = c * C.integral f := by
  simp only [integral_def, mul_assoc, MeasureTheory.integral_const_mul,
    intervalIntegral.integral_const_mul, mul_add]
  ring

private theorem exists_pos_le_finite {ι : Type*} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ η > 0, ∀ i, η ≤ f i := by
  have h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, η < f i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hf i))
  have ht : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hb⟩ := (ht.and h).exists
  exact ⟨η, hη, fun i => (hb i).le⟩

private theorem abs_im_le_abs_im_add_dist (z w : ℂ) : |z.im| ≤ |w.im| + dist z w := by
  have H := abs_im_le_norm (z - w)
  rw [sub_im, ← dist_eq_norm] at H
  have h := abs_abs_sub_abs_le z.im w.im
  linarith [(le_abs_self (|z.im| - |w.im|)).trans (h.trans H)]

private theorem abs_re_sub_le_dist (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  simpa only [sub_re, dist_eq_norm] using abs_re_le_norm (z - w)

/-- Sufficiently small perturbations of both pole arrays preserve a Barnes contour with the
same baseline, height and central path. The correction cycle remains in the same component
of the pole complement as each original pole is moved to its perturbed location. -/
theorem exists_stable_contour (C : BarnesContour left right) :
    ∃ ε > 0, (∀ i, |(left i).im| + ε ≤ C.height) ∧
      (∀ j, |(right j).im| + ε ≤ C.height) ∧
      ∀ {left' : Fin m → ℂ} {right' : Fin n → ℂ},
      (∀ i, dist (left' i) (left i) < ε) → (∀ j, dist (right' j) (right j) < ε) →
      ∃ D : BarnesContour left' right',
        D.baseline = C.baseline ∧ D.height = C.height ∧ D.curve = C.curve := by
  let V (y : ℝ) := (C.baseline : ℂ) + I * (y : ℂ)
  let K := C.curve '' Icc (0 : ℝ) 1 ∪ V '' Icc (-C.height) C.height
  have hV : Continuous V := continuous_const.add (continuous_const.mul ofRealCLM.continuous)
  have hc : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ C.piecewiseC1.continuousOn)).union
      (isCompact_Icc.image hV)
  have hk : K ⊆ poleDomain left right := union_subset
    (image_subset_iff.mpr fun _ ht => C.curve_mem_poleDomain ht)
    (image_subset_iff.mpr fun t _ => C.baseline_mem_poleDomain t)
  have htr : Cycle.trace C.correctionCycle ⊆ K := Cycle.isIn_iff.mp
    (C.isIn_correctionCycle (fun t ht => Or.inl (mem_image_of_mem _ ht))
      (fun t ht => Or.inr (mem_image_of_mem _ ht)))
  obtain ⟨δ, hδ, ht⟩ := hc.exists_thickening_subset_open (isOpen_poleDomain left right) hk
  have hdist {q x : ℂ} (hq : q ∉ poleDomain left right) (hx : x ∈ K) : δ ≤ dist q x :=
    le_of_not_gt fun h => hq (ht (Metric.mem_thickening_iff.mpr ⟨x, hx, h⟩))
  obtain ⟨η, hη, hL⟩ := exists_pos_le_finite (fun i => C.height - |(left i).im|)
    (fun i => sub_pos.mpr (C.left_height i))
  obtain ⟨θ, hθ, hR⟩ := exists_pos_le_finite
    (fun j => min (C.height - |(right j).im|) ((right j).re - C.baseline))
    (fun j => lt_min (sub_pos.mpr (C.right_height j)) (sub_pos.mpr (C.baseline_lt_right j)))
  let ε := min δ (min η θ)
  have hε : 0 < ε := lt_min hδ (lt_min hη hθ)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hεθ : ε ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, fun i => ?_, fun j => ?_, fun {left' right'} hl hr => ?_⟩
  · linarith [hεη.trans (hL i)]
  · linarith [hεθ.trans ((hR j).trans (min_le_left _ _))]
  · have hSafe {q q' : ℂ} (hq : q ∉ poleDomain left right) (hqq' : dist q' q < δ) :
        ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q' := by
      intro t ht' hEq
      have H := hdist hq (Or.inl (mem_image_of_mem C.curve ht'))
      rw [hEq, dist_comm] at H
      exact hqq'.not_ge H
    have hW {q q' : ℂ} (hq : q ∉ poleDomain left right) (hqq' : dist q' q < δ) :
        Cycle.windingNumber q' C.correctionCycle = Cycle.windingNumber q C.correctionCycle := by
      have hb : Metric.ball q δ ⊆ (Cycle.trace C.correctionCycle)ᶜ := by
        intro x hx h'
        exact (Metric.mem_ball.mp hx).not_ge (by simpa only [dist_comm] using hdist hq (htr h'))
      exact Cycle.windingNumber_eq_of_mem_connectedComponentIn
        ((convex_ball q δ).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hδ)
          hb (Metric.mem_ball.mpr hqq'))
    have hRight (j : Fin n) : C.baseline < (right' j).re := by
      have h := (abs_re_sub_le_dist (right' j) (right j)).trans_lt (hr j)
      have H := hεθ.trans ((hR j).trans (min_le_right _ _))
      linarith [(abs_lt.mp (h.trans_le H)).1]
    have hld (i : Fin m) (k : ℕ) :
        dist (-left' i - k) (-left i - k) < δ := by
      rw [dist_sub_right, dist_neg_neg]
      exact (hl i).trans_le hεδ
    have hrd (j : Fin n) (k : ℕ) :
        dist (right' j + k) (right j + k) < δ := by
      rw [dist_add_right]
      exact (hr j).trans_le hεδ
    have hlPole (i : Fin m) (k : ℕ) : -left i - k ∉ poleDomain left right :=
      fun hz => hz.1 i k rfl
    have hrPole (j : Fin n) (k : ℕ) : right j + k ∉ poleDomain left right :=
      fun hz => hz.2 j k rfl
    have hLeftSide (i : Fin m) (k : ℕ) :
        (-left' i - k).re ≠ C.baseline ∧
          (C.baseline < (-left' i - k).re ↔ C.baseline < (-left i - k).re) := by
      let q := -left i - (k : ℂ)
      let q' := -left' i - (k : ℂ)
      have hi : |q.im| < C.height := C.pole_abs_im_lt_height (hlPole i k)
      have hVq : V q.im ∈ K :=
        Or.inr (mem_image_of_mem _ ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2.le⟩)
      have hDist : δ ≤ |q.re - C.baseline| := by
        have he : q - V q.im = ((q.re - C.baseline : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [V, mul_re, mul_im]
        have H := hdist (hlPole i k) hVq
        rwa [dist_eq_norm, he, norm_real, Real.norm_eq_abs] at H
      have hp : |q'.re - q.re| < δ := (abs_re_sub_le_dist q' q).trans_lt (hld i k)
      rcases (C.baseline_ne_left i k).lt_or_gt with h | h
      · change C.baseline < q.re at h
        rw [abs_of_pos (sub_pos.mpr h)] at hDist
        have h' : C.baseline < q'.re := by linarith [(abs_lt.mp hp).1]
        exact ⟨h'.ne', iff_of_true h' h⟩
      · change q.re < C.baseline at h
        rw [abs_of_neg (sub_neg.mpr h)] at hDist
        have h' : q'.re < C.baseline := by linarith [(abs_lt.mp hp).2]
        exact ⟨h'.ne, iff_of_false h'.not_gt h.not_gt⟩
    have hlAvoid (i : Fin m) (k : ℕ) := hSafe (hlPole i k) (hld i k)
    have hrAvoid (j : Fin n) (k : ℕ) := hSafe (hrPole j k) (hrd j k)
    refine ⟨{ baseline := C.baseline
              height := C.height
              curve := C.curve
              height_pos := C.height_pos
              left_height := fun i => ?_
              right_height := fun j => ?_
              baseline_lt_right := hRight
              baseline_ne_left := fun i k => (hLeftSide i k).1.symm
              piecewiseC1 := C.piecewiseC1
              lower_endpoint := C.lower_endpoint
              upper_endpoint := C.upper_endpoint
              avoids_left := hlAvoid
              avoids_right := hrAvoid
              separates_left := fun i k => ?_
              separates_right := fun j k => ?_ }, rfl, rfl, rfl⟩
    · have H := (abs_im_le_abs_im_add_dist (left' i) (left i))
      have hh := (hl i).trans_le (hεη.trans (hL i))
      linarith
    · have H := (abs_im_le_abs_im_add_dist (right' j) (right j))
      have hh := (hr j).trans_le (hεθ.trans ((hR j).trans (min_le_left _ _)))
      linarith
    · rw [← C.windingNumber_correctionCycle (hLeftSide i k).1 (hlAvoid i k),
        hW (hlPole i k) (hld i k), C.windingNumber_correctionCycle_left]
      simp only [(hLeftSide i k).2]
    · have hq : (right' j + k).re ≠ C.baseline := by
        simp only [add_re, natCast_re]
        linarith [hRight j, Nat.cast_nonneg (α := ℝ) k]
      rw [← C.windingNumber_correctionCycle hq (hrAvoid j k),
        hW (hrPole j k) (hrd j k), C.windingNumber_correctionCycle_right]

end Complex.BarnesContour
