/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContourCycle

import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Closing a Barnes contour to the right

For one right pole family at the nonnegative integers, combine the finite contour
correction with a rectangle and positive circles around the right poles. The left
pole windings of the correction and rectangle agree, so the resulting cycle
is null homologous on the complement of the pole families. The right closure
formula includes the minus sign between the positive pole circles and the upward
Barnes integral.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti.Contour
open scoped Real Topology

namespace Complex.BarnesContour

variable {m : ℕ} {left : Fin m → ℂ}

/-- The domain excluding the left pole families and the nonnegative integers. -/
@[expose]
def poleAvoidanceDomain (left : Fin m → ℂ) : Set ℂ :=
  {s | (∀ i : Fin m, ∀ k : ℕ, s ≠ -left i - k) ∧ (∀ k : ℕ, s ≠ k)}

/-- With right poles at the nonnegative integers, the baseline is negative. -/
theorem baseline_lt_zero_of_right_zero (C : BarnesContour left ![(0 : ℂ)]) : C.baseline < 0 := by
  simpa only [Matrix.cons_val_zero, zero_re] using C.baseline_lt_right 0

/-- Opposite pole families of a Barnes contour with right poles at nonnegative
integers cannot intersect, by the winding constraints. -/
theorem leftPole_ne_natCast (C : BarnesContour left ![(0 : ℂ)]) (i : Fin m) (k n : ℕ) :
    -left i - k ≠ (n : ℂ) := by
  intro h
  have H := C.separates_left i k
  rw [h, natCast_re, ite_eq_left
    ((baseline_lt_zero_of_right_zero C).trans_le (Nat.cast_nonneg n))] at H
  have hR := C.separates_right 0 n
  simp only [Matrix.cons_val_zero, zero_add] at hR
  exact zero_ne_one (hR.symm.trans H)

/-- The domain off the two pole families is open. -/
theorem isOpen_poleAvoidanceDomain (left : Fin m → ℂ) : IsOpen (poleAvoidanceDomain left) := by
  have hL : IsOpen (⋂ i : Fin m, {s : ℂ | ∀ k : ℕ, s ≠ -left i - k}) :=
    isOpen_iInter_of_finite fun i => BarnesResidue.isOpen_ne_sub_nat (-left i)
  have hR := (BarnesResidue.isOpen_ne_sub_nat 0).preimage (continuous_neg (G := ℂ))
  convert hL.inter hR using 1
  ext s
  simp [poleAvoidanceDomain]

/-- Every point of the original vertical baseline avoids the pole families. -/
theorem baseline_mem_poleAvoidanceDomain (C : BarnesContour left ![(0 : ℂ)]) (y : ℝ) :
    ((C.baseline : ℂ) + I * (y : ℂ)) ∈ poleAvoidanceDomain left := by
  constructor
  · intro i k he
    exact C.baseline_ne_left i k (by simpa using congrArg re he)
  · intro k he
    have H := congrArg re he
    simp at H
    linarith [baseline_lt_zero_of_right_zero C, Nat.cast_nonneg (α := ℝ) k]

private theorem poleAvoidanceDomain_badPoint {q : ℂ} (hq : q ∉ poleAvoidanceDomain left) :
    (∃ (i : Fin m) (k : ℕ), q = -left i - k) ∨ ∃ k : ℕ, q = (k : ℂ) := by
  classical
  by_contra h
  obtain ⟨hl, hr⟩ := not_or.mp h
  exact hq ⟨fun i k e => hl ⟨i, k, e⟩, fun k e => hr ⟨k, e⟩⟩

private theorem halfInteger_ne_natCast (N k : ℕ) : (N : ℝ) + 1 / 2 ≠ (k : ℝ) := by
  intro h
  have h' : (2 * N + 1 : ℕ) = 2 * k := by exact_mod_cast (show 2 * (N : ℝ) + 1 = 2 * k by linarith)
  omega

/-- The right vertical line at a positive half-integer avoids all poles if its
real part is greater than those of the left families. -/
theorem rightLine_mem_poleAvoidanceDomain (N : ℕ)
    (hr : ∀ i, (-left i).re < (N : ℝ) + 1 / 2) (y : ℝ) :
    (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ)) ∈ poleAvoidanceDomain left := by
  constructor
  · intro i k he
    have H := congrArg re he
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul, sub_zero,
      add_zero, sub_re, natCast_re] at H
    linarith [hr i, Nat.cast_nonneg (α := ℝ) k]
  · intro k he
    exact halfInteger_ne_natCast N k (by simpa using congrArg re he)

private def rightClosurePoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private theorem rightClosurePoint_re (x y : ℝ) : (rightClosurePoint x y).re = x := by
  simp [rightClosurePoint]

@[simp] private theorem rightClosurePoint_im (x y : ℝ) : (rightClosurePoint x y).im = y := by
  simp [rightClosurePoint]

private theorem rightClosure_winding {l r T : ℝ} (hlr : l < r) (hT : 0 < T)
    {q : ℂ} (hqL : q.re ≠ l) (hqR : q.re ≠ r) (hqY : |q.im| < T) :
    let A := rightClosurePoint l (-T)
    let B := rightClosurePoint r T
    q ∉ frontier (Rectangle A B) ∧
      Cycle.windingNumber q ((rectPolygon A B).contourCycle) =
        if l < q.re ∧ q.re < r then 1 else 0 := by
  classical
  intro A B
  have hY : -T < T := by linarith
  have hInt : q ∈ Ioo A.re B.re ×ℂ Ioo A.im B.im ↔ l < q.re ∧ q.re < r := by
    simp [A, B, mem_reProdIm, (abs_lt.mp hqY).1, (abs_lt.mp hqY).2]
  have hClosed : q ∈ Rectangle A B ↔ l < q.re ∧ q.re < r := by
    simp [A, B, Rectangle, mem_reProdIm, uIcc_of_le hlr.le, uIcc_of_le hY.le,
      (abs_lt.mp hqY).1.le, (abs_lt.mp hqY).2.le, lt_iff_le_and_ne, hqL.symm, hqR]
  have hw : Cycle.windingNumber q ((rectPolygon A B).contourCycle) =
      windingNumber (rectBoundary A B) 0 4 q := by
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def]
  rw [hw]
  by_cases h : l < q.re ∧ q.re < r
  · have H : q ∈ interior (Rectangle A B) := by
      rw [interior_rectangle (by simpa only [A, B, rightClosurePoint_re] using hlr.le)
        (by simpa only [A, B, rightClosurePoint_im] using hY.le)]
      exact hInt.mpr h
    exact ⟨disjoint_left.1 disjoint_interior_frontier H,
      (windingNumber_rectBoundary_eq_one (hInt.mpr h)).trans (ite_eq_left h).symm⟩
  · have H : q ∉ Rectangle A B := fun hq => h (hClosed.mp hq)
    exact ⟨fun hq => H ((isClosed_rectangle A B).frontier_subset hq),
      (windingNumber_rectBoundary_eq_zero H).trans (ite_eq_right h).symm⟩

private theorem rightClosure_pole_geometry
    (C : BarnesContour left ![(0 : ℂ)]) (N : ℕ) {T : ℝ} (hT : C.height < T)
    (hr : ∀ i, (-left i).re < (N : ℝ) + 1 / 2)
    {q : ℂ} (hq : q ∉ poleAvoidanceDomain left) :
    q.re ≠ C.baseline ∧ q.re ≠ (N : ℝ) + 1 / 2 ∧ |q.im| < T := by
  rcases poleAvoidanceDomain_badPoint hq with ⟨i, k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨(C.baseline_ne_left i k).symm, ?_, ?_⟩
    · have hlt : (-left i - k).re < (N : ℝ) + 1 / 2 := by
        simp only [sub_re, natCast_re]
        linarith [hr i, Nat.cast_nonneg (α := ℝ) k]
      exact hlt.ne
    · exact (by simpa only [sub_im, natCast_im, sub_zero, neg_im, abs_neg] using
        C.left_height i : |(-left i - k).im| < C.height).trans hT
  · simp only [natCast_re, natCast_im, abs_zero]
    exact ⟨((baseline_lt_zero_of_right_zero C).trans_le (Nat.cast_nonneg k)).ne',
      (halfInteger_ne_natCast N k).symm, C.height_pos.trans hT⟩

private theorem natCast_lt_halfInteger_iff (k N : ℕ) :
    (k : ℝ) < (N : ℝ) + 1 / 2 ↔ k ≤ N := by
  constructor
  · intro h
    by_contra h'
    have H : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast not_le.mp h'
    linarith
  · intro h
    have H : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    linarith

private theorem finite_right_closure (C : BarnesContour left ![(0 : ℂ)])
    {H : ℂ → ℂ} {coeff : ℕ → ℂ}
    (hF : DifferentiableOn ℂ H (poleAvoidanceDomain left))
    (hI : Integrable (fun y : ℝ => I * H ((C.baseline : ℂ) + I * (y : ℂ))))
    (hK : ∀ k : ℕ, ∃ K : Cycle, K.IsIn (poleAvoidanceDomain left) ∧
      (∀ q ∉ poleAvoidanceDomain left, Cycle.windingNumber q K = if q = (k : ℂ) then 1 else 0) ∧
      Cycle.integral H K = -(2 * (π : ℂ) * I) * coeff k)
    (N : ℕ) (hr : ∀ i, (-left i).re < (N : ℝ) + 1 / 2) {T : ℝ} (hT : C.height < T) :
    let r := (N : ℝ) + 1 / 2
    C.partialIntegral H T + (∫ x in C.baseline..r, H ((x : ℂ) + I * (T : ℂ))) -
      (∫ x in C.baseline..r, H ((x : ℂ) + I * (-T : ℝ))) -
      (∫ y in -T..T, I * H ((r : ℂ) + I * (y : ℂ))) =
        (2 * (π : ℂ) * I) * ∑ k ∈ Finset.range (N + 1), coeff k := by
  classical
  intro r
  let Ω := poleAvoidanceDomain left
  let A := rightClosurePoint C.baseline (-T)
  let B := rightClosurePoint r T
  let Q := (rectPolygon A B).contourCycle
  have hT₀ := C.height_pos.trans hT
  have hr₀ : 0 < r := by dsimp only [r]; positivity
  have hlr := (baseline_lt_zero_of_right_zero C).trans hr₀
  have hQtrace : Cycle.trace Q = frontier (Rectangle A B) := by
    dsimp only [Q]
    rw [Polygon.trace_contourCycle, boundary_rectPolygon]
  have hpoles (q : ℂ) (hq : q ∉ Ω) :
      q ∉ Cycle.trace Q ∧ Cycle.windingNumber q Q =
        if C.baseline < q.re ∧ q.re < r then 1 else 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := rightClosure_pole_geometry C N hT hr hq
    simpa only [hQtrace, Q, A, B] using rightClosure_winding hlr hT₀ h₁ h₂ h₃
  have hQ : Q.IsIn Ω := Cycle.isIn_iff.mpr fun q hq => by
    by_contra hq'
    exact (hpoles q hq').1 hq
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : C.curve t ∈ Ω :=
    ⟨fun i k => C.avoids_left i k t ht, fun k => by simpa using C.avoids_right 0 k t ht⟩
  have hBase := baseline_mem_poleAvoidanceDomain C
  have hCorr := C.isIn_correctionCycle hC (fun t _ => hBase t)
  choose K hKin hKw hKi using hK
  let S := ∑ k ∈ Finset.range (N + 1), K k
  have hS : Cycle.IsIn S Ω := Cycle.isIn_iff.mpr ((Cycle.trace_sum_subset _ _).trans
    (iUnion₂_subset fun k _ => Cycle.isIn_iff.mp (hKin k)))
  have hIn : Cycle.IsIn (C.correctionCycle - Q + S) Ω := by
    rw [sub_eq_add_neg]
    exact (hCorr.add (Cycle.isIn_neg_iff.mpr hQ)).add hS
  have hW : Cycle.IsNullHomologous (C.correctionCycle - Q + S) Ω := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
    have hQw := (hpoles q hq).2
    have hqRe := (rightClosure_pole_geometry C N hT hr hq).1
    have hCw := C.windingNumber_correctionCycle hqRe (fun t ht h =>
      hq (h ▸ hC t ht))
    rw [map_add, map_sub, hCw, hQw]
    have hSw : Cycle.windingNumber q S =
        ∑ k ∈ Finset.range (N + 1), if q = (k : ℂ) then 1 else 0 := by
      simp only [S, map_sum, hKw _ q hq]
    rw [hSw]
    rcases poleAvoidanceDomain_badPoint hq with ⟨i, k, rfl⟩ | ⟨k, rfl⟩
    · have hqr : (-left i - k).re < r := by
        have h : (-left i).re < r := hr i
        simp only [sub_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [C.separates_left i k, hqr, and_true,
        leftPole_ne_natCast C i k, ite_false, Finset.sum_const_zero, add_zero,
        sub_self]
    · have hcl : C.baseline < (k : ℝ) := (baseline_lt_zero_of_right_zero C).trans_le
        (Nat.cast_nonneg _)
      have hR := C.separates_right 0 k
      simp only [Matrix.cons_val_zero, zero_add] at hR
      rw [hR]
      simp only [natCast_re, hcl, true_and, r, natCast_lt_halfInteger_iff, Nat.cast_inj]
      by_cases h : k ≤ N <;> simp [h, Finset.mem_range]
  have hInt := Cycle.homologyCauchyTheorem (isOpen_poleAvoidanceDomain left) hIn hF hW
  change Cycle.integral H (C.correctionCycle - Q + S) = 0 at hInt
  rw [map_add, map_sub] at hInt
  have hSi : Cycle.integral H S =
      ∑ k ∈ Finset.range (N + 1), -(2 * (π : ℂ) * I) * coeff k := by
    simp only [S, map_sum]
    exact Finset.sum_congr rfl fun k _ => hKi k
  have hQcont : ContinuousOn H (frontier (Rectangle A B)) :=
    hF.continuousOn.mono (hQtrace ▸ Cycle.isIn_iff.mp hQ)
  have hQi : Cycle.integral H Q =
      (∫ x in C.baseline..r, H ((x : ℂ) + I * (-T : ℝ))) -
        (∫ x in C.baseline..r, H ((x : ℂ) + I * (T : ℂ))) +
        (∫ y in -T..T, I * H ((r : ℂ) + I * (y : ℂ))) -
        (∫ y in -T..T, I * H ((C.baseline : ℂ) + I * (y : ℂ))) := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.integral_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def, integral_rectBoundary hQcont]
    have hcomm (y : ℝ) : (y : ℂ) * I = I * (y : ℂ) := mul_comm _ _
    simp only [A, B, rightClosurePoint_re, rightClosurePoint_im, smul_eq_mul, hcomm,
      ← intervalIntegral.integral_const_mul]
  have hcH : ContinuousOn H Ω := hF.continuousOn
  have hCi := C.integral_correctionCycle (f := H)
    (hcH.mono (mapsTo_iff_image_subset.mp hC))
    (hcH.mono (image_subset_iff.mpr fun y _ => hBase y))
  have hsum : (∫ y in -T..(-C.height), I * H ((C.baseline : ℂ) + I * (y : ℂ))) +
      (∫ y in -C.height..C.height, I * H ((C.baseline : ℂ) + I * (y : ℂ))) +
      (∫ y in C.height..T, I * H ((C.baseline : ℂ) + I * (y : ℂ))) =
      ∫ y in -T..T, I * H ((C.baseline : ℂ) + I * (y : ℂ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable
      hI.intervalIntegrable, intervalIntegral.integral_add_adjacent_intervals
      hI.intervalIntegrable hI.intervalIntegrable]
  have hmid : (∫ t in (0 : ℝ)..1, deriv C.curve t * H (C.curve t)) =
      (∫ t in (0 : ℝ)..1, H (C.curve t) * deriv C.curve t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [hCi, hmid, hQi, hSi, ← Finset.mul_sum] at hInt
  simp only [BarnesContour.partialIntegral_def]
  linear_combination hInt + hsum

/-- Close the contour at a positive half-integer real part beyond the left
pole families. The coefficients specify the negatives of the right residues. -/
theorem right_closure (C : BarnesContour left ![(0 : ℂ)])
    {H : ℂ → ℂ} {coeff : ℕ → ℂ}
    (hF : DifferentiableOn ℂ H (poleAvoidanceDomain left))
    (hI : Integrable (fun y : ℝ => I * H ((C.baseline : ℂ) + I * (y : ℂ))))
    (hK : ∀ k : ℕ, ∃ K : Cycle, K.IsIn (poleAvoidanceDomain left) ∧
      (∀ q ∉ poleAvoidanceDomain left, Cycle.windingNumber q K = if q = (k : ℂ) then 1 else 0) ∧
      Cycle.integral H K = -(2 * (π : ℂ) * I) * coeff k)
    (N : ℕ) (hRight : ∀ i, (-left i).re < (N : ℝ) + 1 / 2)
    (hi : Integrable (fun y : ℝ => I * H (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ))))
    (hTails : Tendsto (C.partialIntegral H) atTop (𝓝 (C.integral H)))
    (hTop : Tendsto (fun T : ℝ => ∫ x in C.baseline..((N : ℝ) + 1 / 2),
      H ((x : ℂ) + I * (T : ℂ))) atTop (𝓝 0))
    (hBot : Tendsto (fun T : ℝ => ∫ x in C.baseline..((N : ℝ) + 1 / 2),
      H ((x : ℂ) + I * (-T : ℝ))) atTop (𝓝 0)) :
    C.integral H - (∫ y : ℝ, I * H (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ))) =
      (2 * (π : ℂ) * I) * ∑ k ∈ Finset.range (N + 1), coeff k := by
  have hr := intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot) tendsto_id
  have hlim := ((hTails.add hTop).sub hBot).sub hr
  simp only [add_zero, sub_zero] at hlim
  have he := (eventually_gt_atTop C.height).mono fun T hT =>
    finite_right_closure C hF hI hK N hRight hT
  exact tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds

end Complex.BarnesContour
