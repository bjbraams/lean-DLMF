module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.WaveEquation.RadialHeat.Kernel
import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.Order

/-!
# Positivity and mass of the radial heat kernel

For positive time and an interior radius, the kernel built from the positive zeros of `J₀` is
nonnegative almost everywhere for `radialVolume`. Its integral against that measure is at most
one, as follows by applying the heat series to the constant function.
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel

namespace DLMF.WaveEquation

/-- Integrating real initial data against the heat kernel recovers the corresponding complex heat
series. -/
private theorem integral_ofReal_mul_radialHeatKernel (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {f : ℝ → ℝ}
    (hf : MemLp (fun s => (f s : ℂ)) 2 radialVolume) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    radialHeatSeries j (fun s => (f s : ℂ)) r t =
      ((∫ s, radialHeatKernel j r t s * f s ∂radialVolume : ℝ) : ℂ) := by
  rw [radialHeatSeries_eq_integral_kernel j hj _ hf r ht]
  simp_rw [← ofReal_mul]
  exact integral_complex_ofReal

/-- At positive time the radial heat kernel is integrable in the source radius. -/
private theorem integrable_radialHeatKernel (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (r : ℝ) {t : ℝ} (ht : 0 < t) : Integrable (radialHeatKernel j r t) radialVolume := by
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  exact (memLp_radialVolume_of_continuous (continuous_radialHeatKernel j hj r ht) 1).integrable
    le_rfl

/-- For interior radii and positive time the heat kernel is nonnegative almost everywhere. -/
private theorem radialHeatKernel_nonneg_ae (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    0 ≤ᵐ[radialVolume] radialHeatKernel j r t := by
  let K := radialHeatKernel j r t
  let N := {s | K s < 0}
  let f := N.indicator (fun _ => (1 : ℝ))
  have hN : MeasurableSet N := measurableSet_lt (continuous_radialHeatKernel j hj r ht).measurable
    measurable_const
  have hfc (s : ℝ) : (f s : ℂ) = N.indicator (fun _ => (1 : ℂ)) s := by
    by_cases hs : s ∈ N <;> simp [f, hs]
  have hf : MemLp (fun s => (f s : ℂ)) 2 radialVolume := by
    simp_rw [hfc]
    exact (memLp_radialVolume_of_continuous continuous_const 2).indicator hN.nullMeasurableSet
  have hf₀ : ∀ᵐ s ∂radialVolume, 0 ≤ (0 : ℝ) + 1 * ((f s : ℂ)).re :=
    Eventually.of_forall fun s => by
      by_cases hs : s ∈ N <;> simp [f, hs]
  have hpos := radialHeatSeries_affine_re_nonneg_at j hj _ hf 0 1 le_rfl hf₀ hr ht
  rw [integral_ofReal_mul_radialHeatKernel j hj hf r ht] at hpos
  simp only [ofReal_re, one_mul, zero_add] at hpos
  have hEq (s : ℝ) : K s * f s = N.indicator K s := by
    by_cases hs : s ∈ N <;> simp [f, hs]
  change 0 ≤ ∫ s, K s * f s ∂radialVolume at hpos
  simp_rw [hEq] at hpos
  have hneg (s : ℝ) : 0 ≤ -(N.indicator K s) := by
    by_cases hs : s ∈ N
    · rw [indicator_of_mem hs, neg_nonneg]
      exact (show K s < 0 from hs).le
    · simp [hs]
  have hi := ((integrable_radialHeatKernel j hj r ht).indicator hN).neg
  have hzero := (integral_eq_zero_iff_of_nonneg hneg hi).mp
    (le_antisymm (by rw [integral_neg]; exact neg_nonpos.mpr hpos) (integral_nonneg hneg))
  filter_upwards [hzero] with s hs
  by_contra! h
  have hmem : s ∈ N := h
  have hs' : -(N.indicator K s) = 0 := hs
  rw [indicator_of_mem hmem, neg_eq_zero] at hs'
  exact h.ne hs'

/-- At positive time and an interior radius the total mass of the heat kernel is at most one. -/
private theorem integral_radialHeatKernel_le_one (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    (∫ s, radialHeatKernel j r t s ∂radialVolume) ≤ 1 := by
  have h₁ : MemLp (fun _ : ℝ => ((1 : ℝ) : ℂ)) 2 radialVolume :=
    memLp_radialVolume_of_continuous continuous_const 2
  have h := radialHeatSeries_affine_re_nonneg_at j hj _ h₁ 1 (-1) zero_le_one
    (Eventually.of_forall fun _ => by norm_num) hr ht
  rw [integral_ofReal_mul_radialHeatKernel j hj (f := fun _ => 1) h₁ r ht] at h
  simpa only [one_mul, mul_one, ofReal_re, neg_one_mul, ← sub_eq_add_neg, sub_nonneg] using h

end DLMF.WaveEquation
