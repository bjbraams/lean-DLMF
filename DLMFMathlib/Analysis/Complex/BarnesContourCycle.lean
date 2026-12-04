/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContour
public import TauCeti.Analysis.Contour.Cycle.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Contour.Curve.Concat

/-!
# The finite correction cycle of a Barnes contour

Close the compact deformation by returning down the original vertical baseline. The
ordinary contour integral over this cycle is the integral over the deformation minus
the integral over the upward baseline. Its winding number is the relative Barnes index.
-/

public noncomputable section

open Set MeasureTheory TauCeti TauCeti.Contour

namespace Complex.BarnesContour

variable {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}

private def verticalParam (C : BarnesContour left right) (y : ℝ) : ℂ :=
  (C.baseline : ℂ) + I * (y : ℂ)

private def returnParam (C : BarnesContour left right) (t : ℝ) : ℝ :=
  3 * C.height + (-2 * C.height) * t

private theorem returnParam_one (C : BarnesContour left right) : returnParam C 1 = C.height := by
  dsimp only [returnParam]
  ring

private theorem returnParam_two (C : BarnesContour left right) : returnParam C 2 = -C.height := by
  dsimp only [returnParam]
  ring

private theorem returnParam_mem (C : BarnesContour left right) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    returnParam C t ∈ Icc (-C.height) C.height := by
  constructor <;> dsimp only [returnParam] <;> nlinarith [C.height_pos, ht.1, ht.2]

private theorem contDiff_verticalParam (C : BarnesContour left right) :
    ContDiff ℝ 1 (verticalParam C) :=
  contDiff_const.add (contDiff_const.mul ofRealCLM.contDiff)

private theorem contDiff_returnParam (C : BarnesContour left right) :
    ContDiff ℝ 1 (returnParam C) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

private def correctionCurve (C : BarnesContour left right) (t : ℝ) : ℂ :=
  if t ≤ 1 then C.curve t else verticalParam C (returnParam C t)

private theorem correctionCurve_isPiecewiseC1 (C : BarnesContour left right) :
    IsPiecewiseC1On (correctionCurve C) 0 2 := by
  have hR : IsPiecewiseC1On (verticalParam C ∘ returnParam C) 1 2 :=
    IsPiecewiseC1On.of_contDiffOn
      ((contDiff_verticalParam C).comp (contDiff_returnParam C)).contDiffOn
  have hjoin : C.curve 1 = (verticalParam C ∘ returnParam C) 1 := by
    rw [Function.comp_apply, returnParam_one, C.upper_endpoint]
    rfl
  exact C.piecewiseC1.if_le hR zero_le_one (by norm_num) hjoin

private theorem correctionCurve_closed (C : BarnesContour left right) :
    correctionCurve C 0 = correctionCurve C 2 := by
  simp only [correctionCurve, zero_le_one, ite_true, show ¬ (2 : ℝ) ≤ 1 by norm_num,
    ite_false, returnParam_two, C.lower_endpoint, verticalParam, ofReal_neg, mul_neg,
    sub_eq_add_neg]

/-- The compact Barnes deformation followed by the downward vertical baseline. -/
def correctionCycle (C : BarnesContour left right) : Cycle :=
  FreeAbelianGroup.of
    (PiecewiseC1ClosedCurve.of (correctionCurve C) (correctionCurve_isPiecewiseC1 C)
      (correctionCurve_closed C))

/-- The correction cycle lies in every set containing the deformation and the baseline segment. -/
theorem isIn_correctionCycle (C : BarnesContour left right) {S : Set ℂ}
    (hC : MapsTo C.curve (Icc (0 : ℝ) 1) S)
    (hV : MapsTo (fun t : ℝ => (C.baseline : ℂ) + I * t) (Icc (-C.height) C.height) S) :
    Cycle.IsIn C.correctionCycle S := by
  rw [correctionCycle, Cycle.isIn_of_raw_iff, uIcc_of_le (by norm_num)]
  intro t ht
  by_cases h : t ≤ 1
  · rw [correctionCurve, ite_eq_left h]
    exact hC ⟨ht.1, h⟩
  · rw [correctionCurve, ite_eq_right h]
    exact hV (returnParam_mem C ⟨le_of_not_ge h, ht.2⟩)

private theorem integral_returnParam (C : BarnesContour left right) (f : ℂ → ℂ) :
    (∫ t in (1 : ℝ)..2, deriv (verticalParam C ∘ returnParam C) t •
      f ((verticalParam C ∘ returnParam C) t)) =
      -(∫ y in -C.height..C.height, I * f (verticalParam C y)) := by
  have hd (t : ℝ) : HasDerivAt (returnParam C) (-2 * C.height) t := by
    change HasDerivAt (fun u : ℝ => 3 * C.height + (-2 * C.height) * u) _ t
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).const_mul (-2 * C.height)).const_add (3 * C.height))
  have hv (t : ℝ) : HasDerivAt (verticalParam C) I t := by
    change HasDerivAt (fun u : ℝ => (C.baseline : ℂ) + I * (u : ℂ)) I t
    simpa only [id_eq, mul_one, ofReal_one] using
      (((hasDerivAt_id t).ofReal_comp.const_mul I).const_add (C.baseline : ℂ))
  have hs (t : ℝ) : deriv (verticalParam C ∘ returnParam C) t =
      ((-2 * C.height : ℝ) : ℂ) * I := by
    simpa only [real_smul] using ((hv (returnParam C t)).scomp t (hd t)).deriv
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := 1) (b := 2)
    (fun y => I * f (verticalParam C y)) (-2 * C.height) (3 * C.height)
  change (-2 * C.height) • (∫ t in (1 : ℝ)..2, I * f (verticalParam C (returnParam C t))) =
    (∫ y in returnParam C 1..returnParam C 2, I * f (verticalParam C y)) at hsub
  rw [returnParam_one, returnParam_two, intervalIntegral.integral_symm (-C.height) C.height] at hsub
  rw [← hsub, real_smul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => by
    rw [hs, smul_eq_mul, mul_assoc, Function.comp_apply]

/-- Integrating along the correction cycle subtracts the upward baseline integral. -/
theorem integral_correctionCycle (C : BarnesContour left right) {f : ℂ → ℂ}
    (hfC : ContinuousOn f (C.curve '' Icc (0 : ℝ) 1))
    (hfV : ContinuousOn f ((fun t : ℝ => (C.baseline : ℂ) + I * t) ''
      Icc (-C.height) C.height)) :
    Cycle.integral f C.correctionCycle =
      (∫ t in (0 : ℝ)..1, deriv C.curve t * f (C.curve t)) -
        ∫ t in -C.height..C.height, I * f ((C.baseline : ℂ) + I * t) := by
  rw [correctionCycle, Cycle.integral_of_raw]
  have hC : IntervalIntegrable (fun t => deriv C.curve t • f (C.curve t)) volume 0 1 := by
    have H := C.piecewiseC1.intervalIntegrable_deriv.continuousOn_mul
      (hfC.comp C.piecewiseC1.continuousOn (fun t ht =>
        mem_image_of_mem _ (by simpa only [uIcc_of_le zero_le_one] using ht)))
    simpa only [mul_comm, smul_eq_mul, Function.comp_apply] using H
  have hRcont := (contDiff_verticalParam C).comp (contDiff_returnParam C)
  have hR : IntervalIntegrable (fun t => deriv (verticalParam C ∘ returnParam C) t •
      f ((verticalParam C ∘ returnParam C) t)) volume 1 2 := by
    refine ((hRcont.continuous_deriv le_rfl).continuousOn.smul
      (hfV.comp hRcont.continuous.continuousOn (fun t ht => ?_))).intervalIntegrable
    exact mem_image_of_mem _ (returnParam_mem C (by
      simpa only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using ht))
  have H := intervalIntegral_deriv_smul_eq_add_of_eqOn
    (η := correctionCurve C) (γ := C.curve) (δ := verticalParam C ∘ returnParam C)
    (fun t ht => by
      rw [uIoo_of_le zero_le_one] at ht
      rw [correctionCurve, ite_eq_left ht.2.le])
    (fun t ht => by
      rw [uIoo_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      rw [correctionCurve, ite_eq_right ht.1.not_ge, Function.comp_apply]) hC hR
  rw [H, integral_returnParam]
  simp only [smul_eq_mul, sub_eq_add_neg, verticalParam]

/-- At every point avoided by both pieces, the cycle winds by the relative Barnes index. -/
theorem windingNumber_correctionCycle (C : BarnesContour left right) {q : ℂ}
    (hq : q.re ≠ C.baseline) (hC : ∀ t ∈ Icc (0 : ℝ) 1, C.curve t ≠ q) :
    Cycle.windingNumber q C.correctionCycle =
      barnesRelativeIndex C.curve C.baseline C.height q := by
  have hV (t : ℝ) : verticalParam C t ≠ q := fun H =>
    hq (by simpa [verticalParam] using (congrArg re H).symm)
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 2, correctionCurve C t ≠ q := by
    have H := C.isIn_correctionCycle (S := {q}ᶜ) hC (fun t _ => hV t)
    rw [correctionCycle, Cycle.isIn_of_raw_iff] at H
    exact H
  let f (z : ℂ) := (z - q)⁻¹
  have hf : ContinuousOn f {q}ᶜ :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr hz)
  have hp := correctionCurve_isPiecewiseC1 C
  have H : Cycle.windingNumber q C.correctionCycle =
      (2 * (Real.pi : ℂ) * I)⁻¹ * Cycle.integral f C.correctionCycle := by
    rw [correctionCycle, Cycle.windingNumber_of_raw, Cycle.integral_of_raw,
      windingNumber_eq_integral_of_avoidance hp.continuousOn hoff
        (intervalIntegrable_inv_sub_mul_deriv hp.continuousOn hoff hp.intervalIntegrable_deriv)]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by rw [smul_eq_mul, mul_comm]
  rw [H, C.integral_correctionCycle (hf.mono ?_) (hf.mono ?_), barnesRelativeIndex_def,
    one_div]
  · simp only [f, mul_comm]
  · rintro _ ⟨t, ht, rfl⟩
    exact hC t ht
  · rintro _ ⟨t, -, rfl⟩
    exact hV t

end Complex.BarnesContour
