/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness

/-!
# Laurent moments of finite measures on the unit circle

The monomials with integer exponents determine a finite measure on the circle. Via the
Pontryagin dual of the integers their integrals are the Fourier–Stieltjes transform.
-/

public noncomputable section

open Set

namespace MeasureTheory.Measure

/-- Finite measures on the unit circle agree if their Laurent moments agree. -/
theorem eq_of_forall_integral_circle_zpow_eq {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, (∫ z : Circle, (z : ℂ) ^ n ∂μ) = ∫ z : Circle, (z : ℂ) ^ n ∂ν) :
    μ = ν := by
  let U := PontryaginDual (Multiplicative ℤ)
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  let e := TauCeti.circleEquivPontryaginDualInt
  let μf : FiniteMeasure Circle := ⟨μ, inferInstance⟩
  let νf : FiniteMeasure Circle := ⟨ν, inferInstance⟩
  have hMap : μf.map e = νf.map e := by
    apply FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq
    intro n
    calc
      _ = (∫ z : Circle, (z : ℂ) ^ n ∂μ) :=
        FiniteMeasure.pontryaginMeasureTransform_map_circleEquivPontryaginDualInt μf n
      _ = (∫ z : Circle, (z : ℂ) ^ n ∂ν) := h n
      _ = _ := (FiniteMeasure.pontryaginMeasureTransform_map_circleEquivPontryaginDualInt νf n).symm
  have he : MeasurableEmbedding (e : Circle → U) := e.toHomeomorph.measurableEmbedding
  have hMeasure := congrArg (fun m : FiniteMeasure U => (m : Measure U)) hMap
  simp only [e, FiniteMeasure.toMeasure_map] at hMeasure
  exact he.map_injective hMeasure

end MeasureTheory.Measure
