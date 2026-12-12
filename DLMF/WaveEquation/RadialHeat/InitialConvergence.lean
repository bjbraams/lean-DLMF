module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.WaveEquation.RadialHeat.Kernel
import all DLMF.WaveEquation.RadialHeat.KernelLocalization
import all DLMF.WaveEquation.RadialHeat.KernelOrder
import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.Order

/-!
# Pointwise convergence of the radial heat kernel

The mass bound controls the local oscillation of the datum. The cutoff estimate and
Cauchy–Schwarz control the contribution outside the local neighborhood.
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel
open scoped ENNReal Topology

namespace DLMF.WaveEquation

/-- Decomposition of the initial-value error into a kernel difference integral and a mass
correction. -/
private theorem radialHeatSeries_sub_eq_kernel (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {Φ : ℝ → ℂ} (hΦ : MemLp Φ 2 radialVolume)
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    radialHeatSeries j Φ r t - Φ r =
      (∫ s, (radialHeatKernel j r t s : ℂ) * (Φ s - Φ r) ∂radialVolume) +
        (((∫ s, radialHeatKernel j r t s ∂radialVolume : ℝ) : ℂ) - 1) * Φ r := by
  let K := radialHeatKernel j r t
  have hc : MemLp (fun _ : ℝ => Φ r) 2 radialVolume :=
    memLp_radialVolume_of_continuous continuous_const 2
  have hi := integrable_radialHeatKernel_mul j hj hΦ r ht
  have hi' := integrable_radialHeatKernel_mul j hj hc r ht
  have he : (∫ s, (K s : ℂ) * Φ r ∂radialVolume) =
      ((∫ s, K s ∂radialVolume : ℝ) : ℂ) * Φ r := by
    rw [integral_mul_const, integral_complex_ofReal]
  rw [radialHeatSeries_eq_integral_kernel j hj Φ hΦ r ht]
  simp_rw [mul_sub]
  rw [integral_sub hi hi', he]
  ring

/-- The initial-value error is bounded by the local oscillation and terms of order t^(1/4) and t².
-/
private theorem norm_radialHeatSeries_sub_le (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {Φ : ℝ → ℂ} (hΦ : MemLp Φ 2 radialVolume)
    {r δ η : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hδ₀ : δ < r) (hδ₁ : r + δ < 1)
    (hη : 0 ≤ η) (hnear : ∀ s ∈ Metric.ball r δ, ‖Φ s - Φ r‖ ≤ η) :
    ∃ C D : ℝ, ∀ t > 0, ‖radialHeatSeries j Φ r t - Φ r‖ ≤
      η + C * Real.sqrt (Real.sqrt t) + D * t ^ 2 := by
  let f (s : ℝ) := Φ s - Φ r
  have hf : MemLp f 2 radialVolume :=
    hΦ.sub (memLp_radialVolume_of_continuous continuous_const 2)
  obtain ⟨C, hC, hloc⟩ := radialHeatKernel_localization j hj hr hδ hδ₀ hδ₁
  obtain ⟨S, hS, hK⟩ := exists_radialHeatKernel_bound j hj
  refine ⟨Real.sqrt (S * C) * ‖hf.toLp f‖, C * ‖Φ r‖, fun t ht => ?_⟩
  let K := radialHeatKernel j r t
  let B := Metric.ball r δ
  let m := ∫ s, K s ∂radialVolume
  obtain ⟨hfar, hm₁, hm₂⟩ := hloc t ht
  have hM : ‖((m : ℝ) : ℂ) - 1‖ ≤ C * t ^ 2 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hI := integrable_radialHeatKernel_mul j hj hf r ht
  have hSplit := integral_add_compl (s := B) Metric.isOpen_ball.measurableSet hI
  have hN := norm_integral_radialHeatKernel_near_le j hj hf hr ht hη hnear
  have hF := norm_integral_radialHeatKernel_far_le j hj hf hr ht hC hS (fun s => hK r s t ht) hfar
  rw [radialHeatSeries_sub_eq_kernel j hj hΦ r ht, ← hSplit]
  calc
    _ ≤ ‖∫ s in B, (K s : ℂ) * f s ∂radialVolume‖ +
        ‖∫ s in Bᶜ, (K s : ℂ) * f s ∂radialVolume‖ + ‖((m : ℂ) - 1) * Φ r‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ η + Real.sqrt (S * C * Real.sqrt t) * ‖hf.toLp f‖ + (C * t ^ 2) * ‖Φ r‖ := by
      rw [norm_mul]
      exact add_le_add (add_le_add hN hF) (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hS hC)]
      ring

/-- The radial heat series approaches the initial profile at an interior continuity point. -/
private theorem radialHeatSeries_tendsto_initial (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {Φ : ℝ → ℂ} (hΦ : MemLp Φ 2 radialVolume)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hcont : ContinuousAt Φ r) :
    Tendsto (radialHeatSeries j Φ r) (𝓝[>] 0) (𝓝 (Φ r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hcont'⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ := min δ₀ (min (r / 2) ((1 - r) / 2))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (half_pos hr.1) (half_pos (sub_pos.mpr hr.2)))
  have hδr : δ < r := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [hr.1]))
  have hδ₁ : r + δ < 1 := by
    have hh : δ ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hr.2]
  have hnear (s : ℝ) (hs : s ∈ Metric.ball r δ) : ‖Φ s - Φ r‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (hcont' ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _))).le
  obtain ⟨C, D, hrate⟩ := norm_radialHeatSeries_sub_le j hj hΦ hr hδ hδr hδ₁ (half_pos hε).le hnear
  have hcts : Continuous (fun t : ℝ => C * Real.sqrt (Real.sqrt t) + D * t ^ 2) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => C * Real.sqrt (Real.sqrt t) + D * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_pow two_ne_zero, mul_zero, add_zero] using
      (hcts.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds (half_pos hε))] with t ht he
  rw [dist_eq_norm]
  have hh : C * Real.sqrt (Real.sqrt t) + D * t ^ 2 < ε / 2 := he
  exact (hrate t ht).trans_lt (by linarith only [hh])

end DLMF.WaveEquation
