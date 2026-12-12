/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# Radial measure on the unit interval

The cylinder expansion uses the measure `r dr` supported on `[0, 1]`.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace DLMF.WaveEquation

/-- The radial volume `r dr` on the unit cylinder, Temme (10.3)–(10.9). -/
@[expose]
def radialVolume : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun r => ENNReal.ofReal r)

/-- The defining radial measure, Temme §10.3.1. -/
theorem radialVolume_def : radialVolume =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun r => ENNReal.ofReal r) := rfl

/-- Radial volume is finite. -/
theorem radialVolume_isFiniteMeasure : IsFiniteMeasure radialVolume := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ))).ne
  apply isFiniteMeasure_of_le μ
  change μ.withDensity (fun r => ENNReal.ofReal r) ≤ μ
  calc
    μ.withDensity (fun r => ENNReal.ofReal r) ≤ μ.withDensity 1 := by
      apply withDensity_mono
      change ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), ENNReal.ofReal r ≤ 1
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun r hr => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hr.2
    _ = μ := withDensity_one

/-- The radial measure has the same null sets on the unit interval as length measure. -/
private theorem ae_radialVolume_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂radialVolume, p x) ↔ ∀ᵐ x ∂volume.restrict (Ioc 0 1), p x := by
  rw [radialVolume, ae_withDensity_iff_ae_restrict (by fun_prop),
    Measure.restrict_restrict (by measurability)]
  have he : {x : ℝ | ENNReal.ofReal x ≠ 0} ∩ Icc 0 1 = Ioc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, ENNReal.ofReal_ne_zero_iff, mem_Icc, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.le, h.2⟩⟩
  rw [he]

/-- Radial volume is supported on the closed unit interval. -/
private theorem ae_radialVolume_mem_Icc : ∀ᵐ x ∂radialVolume, x ∈ Icc (0 : ℝ) 1 :=
  ae_radialVolume_iff.mpr
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h)

/-- Restricting radial volume to a subinterval retains the radial density. -/
private theorem radialVolume_restrict_Ioc {r : ℝ} (hr : r ≤ 1) :
    radialVolume.restrict (Ioc 0 r) =
      (volume.restrict (Ioc 0 r)).withDensity (fun r => ENNReal.ofReal r) := by
  rw [radialVolume, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (0 : ℝ) r ⊆ Icc 0 1 from
      fun x hx => ⟨hx.1.le, hx.2.trans hr⟩)]

/-- Radial integrability implies ordinary integrability after multiplication by the radius. -/
private theorem integrableOn_mul_of_integrable_radialVolume {f : ℝ → ℂ}
    (hf : Integrable f radialVolume) : IntegrableOn (fun x : ℝ => (x : ℂ) * f x) (Icc 0 1) := by
  have h := (integrable_withDensity_iff_integrable_smul'
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (f := fun x => ENNReal.ofReal x) (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal hx.1, Complex.real_smul]

/-- Complex radial integrals are interval integrals with density equal to the radius. -/
private theorem integral_radialVolume_eq_interval (f : ℝ → ℂ) :
    (∫ x, f x ∂radialVolume) = ∫ x in (0 : ℝ)..1, (x : ℂ) * f x := by
  rw [radialVolume, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal hx.1, Complex.real_smul]

/-- The density formula also holds up to an intermediate radius. -/
private theorem integral_Ioc_radialVolume_eq_interval (f : ℝ → ℂ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (∫ x in Ioc 0 r, f x ∂radialVolume) = ∫ x in (0 : ℝ)..r, (x : ℂ) * f x := by
  rw [radialVolume_restrict_Ioc hr.2, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f, intervalIntegral.integral_of_le hr.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal hx.1.le, Complex.real_smul]

/-- The mass inside a radius is bounded by its square. -/
private theorem radialVolume_Ioc_le {r : ℝ} (hr : r ∈ Icc 0 1) :
    radialVolume (Ioc 0 r) ≤ (ENNReal.ofReal r) ^ 2 := by
  rw [← Measure.restrict_apply_univ, radialVolume_restrict_Ioc hr.2, withDensity_apply _
    MeasurableSet.univ, Measure.restrict_univ]
  calc
    (∫⁻ x in Ioc 0 r, ENNReal.ofReal x) ≤ ∫⁻ _ in Ioc 0 r, ENNReal.ofReal r :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
        ENNReal.ofReal_le_ofReal hx.2)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, pow_two]

end DLMF.WaveEquation
