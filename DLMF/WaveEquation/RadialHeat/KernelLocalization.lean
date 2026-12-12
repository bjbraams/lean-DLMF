module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.WaveEquation.RadialHeat.KernelOrder
import all DLMF.WaveEquation.RadialHeat.Kernel
import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.Order
import all DLMF.WaveEquation.RadialHeat.SmoothCutoff
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Localization estimates for the radial heat kernel

Testing with an interior cutoff gives a quadratic bound on the mass outside its support.
The uniform kernel bound converts this to an (L^2) bound on the same region.
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace DLMF.WaveEquation

/-- The mass outside a fixed neighborhood and the deficit of total kernel mass are bounded by a
constant times t². -/
private theorem radialHeatKernel_localization (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    {r δ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hδ₀ : δ < r) (hδ₁ : r + δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      (∫ s in (Metric.ball r δ)ᶜ, radialHeatKernel j r t s ∂radialVolume) ≤ C * t ^ 2 ∧
        0 ≤ 1 - (∫ s, radialHeatKernel j r t s ∂radialVolume) ∧
        1 - (∫ s, radialHeatKernel j r t s ∂radialVolume) ≤ C * t ^ 2 := by
  obtain ⟨ψ, hψ, hψ01, hsupp, C, hC, hrate⟩ := exists_radialHeat_cutoff j hj hr hδ hδ₀ hδ₁
  refine ⟨C, hC, fun t ht => ?_⟩
  let K := radialHeatKernel j r t
  let B := Metric.ball r δ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hK := radialHeatKernel_nonneg_ae j hj hr ht
  have hKi := integrable_radialHeatKernel j hj r ht
  have hmass := integral_radialHeatKernel_le_one j hj hr ht
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  have hcont : Continuous (fun s => K s * ψ s) := (continuous_radialHeatKernel j hj r ht).mul hψ
  have hI := (memLp_radialVolume_of_continuous hcont 1).integrable le_rfl
  have hm : (∫ s, K s * ψ s ∂radialVolume) ≤ ∫ s in B, K s ∂radialVolume := by
    have he (s : ℝ) : K s * ψ s = B.indicator (fun x => K x * ψ x) s := by
      by_cases h : s ∈ B
      · rw [indicator_of_mem h]
      · simp only [hsupp (show s ∈ Bᶜ from h), Pi.zero_apply, mul_zero, indicator_of_notMem h]
    rw [integral_congr_ae (Eventually.of_forall he), integral_indicator hB]
    apply integral_mono_ae hI.integrableOn hKi.integrableOn
    filter_upwards [ae_restrict_of_ae hK] with s h using
      mul_le_of_le_one_right h (hψ01 s).2
  have hsplit := integral_add_compl hB hKi
  have htail : 0 ≤ ∫ s in Bᶜ, K s ∂radialVolume :=
    integral_nonneg_of_ae (ae_restrict_of_ae hK)
  have he := (abs_le.mp (hrate t ht)).1
  change -(C * t ^ 2) ≤ (∫ s, K s * ψ s ∂radialVolume) - 1 at he
  change (∫ s, K s ∂radialVolume) ≤ 1 at hmass
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The heat kernel times a square-integrable radial profile is integrable. -/
private theorem integrable_radialHeatKernel_mul (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume)
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => (radialHeatKernel j r t s : ℂ) * f s) radialVolume := by
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  obtain ⟨C, -, hC⟩ := exists_radialHeatKernel_bound j hj
  have hi := (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
    (C / Real.sqrt t ^ 3)
  refine hi.mono' ((continuous_ofReal.comp
    (continuous_radialHeatKernel j hj r ht)).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun s => by
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (hC r s t ht) (norm_nonneg _)

/-- The local kernel integral is bounded by the local supremum bound for the profile. -/
private theorem norm_integral_radialHeatKernel_near_le (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume)
    {r δ t η : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) (hη : 0 ≤ η)
    (hnear : ∀ s ∈ Metric.ball r δ, ‖f s‖ ≤ η) :
    ‖∫ s in Metric.ball r δ, (radialHeatKernel j r t s : ℂ) * f s ∂radialVolume‖ ≤ η := by
  let K := radialHeatKernel j r t
  let B := Metric.ball r δ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hK := radialHeatKernel_nonneg_ae j hj hr ht
  have hKi := integrable_radialHeatKernel j hj r ht
  have hi := integrable_radialHeatKernel_mul j hj hf r ht
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ s in B, η * K s ∂radialVolume := by
      apply integral_mono_ae hi.norm.integrableOn (hKi.const_mul η).integrableOn
      filter_upwards [ae_restrict_of_ae hK, ae_restrict_mem hB] with s hks hs
      rw [norm_mul, norm_real, Real.norm_of_nonneg hks, mul_comm η]
      exact mul_le_mul_of_nonneg_left (hnear s hs) hks
    _ = η * ∫ s in B, K s ∂radialVolume := integral_const_mul _ _
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left
      ((integral_mono_measure Measure.restrict_le_self hK hKi).trans
        (integral_radialHeatKernel_le_one j hj hr ht)) hη
    _ = η := mul_one _

/-- Cauchy–Schwarz bound for the radial pairing of a real function with a complex one. -/
private theorem norm_integral_ofReal_mul_le_radialL2 {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume)
    {g : ℝ → ℝ} (hg : MemLp (fun s => (g s : ℂ)) 2 radialVolume) :
    ‖∫ s, (g s : ℂ) * f s ∂radialVolume‖ ≤ ‖hg.toLp _‖ * ‖hf.toLp f‖ := by
  have h : (∫ s, (g s : ℂ) * f s ∂radialVolume) = ⟪hg.toLp _, hf.toLp f⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with s h₁ h₂
    simp only [RCLike.inner_apply', h₁, h₂, conj_ofReal]
  rw [h]
  exact norm_inner_le_norm _ _

/-- An amplitude bound and a mass bound control the L² norm of a restricted kernel. -/
private theorem norm_radialL2_indicator_kernel_le {K : ℝ → ℝ} (hK : 0 ≤ᵐ[radialVolume] K)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hG : MemLp (fun s => ((B.indicator K s : ℝ) : ℂ)) 2 radialVolume)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hbound : ∀ s, ‖K s‖ ≤ A)
    (hmass : (∫ s in B, K s ∂radialVolume) ≤ M) :
    ‖hG.toLp _‖ ≤ Real.sqrt (A * M) := by
  have hgn : 0 ≤ᵐ[radialVolume] B.indicator K := by
    filter_upwards [hK] with s hs
    change 0 ≤ K s at hs
    change 0 ≤ B.indicator K s
    by_cases hm : s ∈ B <;> simp [hm, hs]
  have hI : Integrable (B.indicator K) radialVolume := by
    have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
    have hi := (hG.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).re
    change Integrable (fun s => ((B.indicator K s : ℝ) : ℂ).re) radialVolume at hi
    simpa only [ofReal_re] using hi
  have hsq : Integrable (fun s => ‖((B.indicator K s : ℝ) : ℂ)‖ ^ 2) radialVolume :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hbound' : ‖hG.toLp _‖ ^ 2 ≤ A * M := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have he : (∫ s, ‖hG.toLp _ s‖ ^ 2 ∂radialVolume) =
        ∫ s, ‖((B.indicator K s : ℝ) : ℂ)‖ ^ 2 ∂radialVolume :=
      integral_congr_ae (hG.coeFn_toLp.mono fun s hs => congrArg (fun z : ℂ => ‖z‖ ^ 2) hs)
    rw [he]
    calc
      _ ≤ ∫ s, A * B.indicator K s ∂radialVolume := by
        apply integral_mono_ae hsq (hI.const_mul A)
        filter_upwards [hgn] with s hgs
        rw [norm_real, Real.norm_of_nonneg hgs, sq]
        apply mul_le_mul_of_nonneg_right _ hgs
        by_cases hs : s ∈ B
        · rw [indicator_of_mem hs]
          exact (le_abs_self _).trans (hbound s)
        · simpa only [indicator_of_notMem hs] using hA
      _ = A * ∫ s in B, K s ∂radialVolume := by rw [integral_const_mul, integral_indicator hB]
      _ ≤ A * M := mul_le_mul_of_nonneg_left hmass hA
  have hsqrt := Real.sq_sqrt (mul_nonneg hA hM)
  nlinarith [norm_nonneg (hG.toLp _), Real.sqrt_nonneg (A * M),
    mul_nonneg (norm_nonneg (hG.toLp _)) (Real.sqrt_nonneg (A * M))]

/-- Estimate of the radial kernel integral outside a fixed neighborhood by the L² norm of the
profile. -/
private theorem norm_integral_radialHeatKernel_far_le (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume)
    {r δ t C S : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hbound : ∀ s, ‖radialHeatKernel j r t s‖ ≤ S / Real.sqrt t ^ 3)
    (hmass : (∫ s in (Metric.ball r δ)ᶜ, radialHeatKernel j r t s ∂radialVolume) ≤ C * t ^ 2) :
    ‖∫ s in (Metric.ball r δ)ᶜ, (radialHeatKernel j r t s : ℂ) * f s ∂radialVolume‖ ≤
      Real.sqrt (S * C * Real.sqrt t) * ‖hf.toLp f‖ := by
  let K := radialHeatKernel j r t
  let B := (Metric.ball r δ)ᶜ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet.compl
  have hG : MemLp (fun s => ((B.indicator K s : ℝ) : ℂ)) 2 radialVolume := by
    have he (s : ℝ) : ((B.indicator K s : ℝ) : ℂ) = B.indicator (fun s => (K s : ℂ)) s := by
      by_cases hs : s ∈ B <;> simp [hs]
    simp_rw [he]
    exact (memLp_radialVolume_of_continuous
      (continuous_ofReal.comp (continuous_radialHeatKernel j hj r ht)) 2).indicator
        hB.nullMeasurableSet
  have hGbound := norm_radialL2_indicator_kernel_le (radialHeatKernel_nonneg_ae j hj hr ht)
    hB hG (by positivity : 0 ≤ S / Real.sqrt t ^ 3) (mul_nonneg hC (sq_nonneg t)) hbound hmass
  have he : S / Real.sqrt t ^ 3 * (C * t ^ 2) = S * C * Real.sqrt t := by
    calc
      _ = S / Real.sqrt t ^ 3 * (C * (Real.sqrt t ^ 2) ^ 2) := by
        rw [Real.sq_sqrt ht.le]
      _ = _ := by
        field_simp [Real.sqrt_ne_zero'.mpr ht]
  rw [he] at hGbound
  have hInt := norm_integral_ofReal_mul_le_radialL2 hf hG
  have heK (s : ℝ) : ((B.indicator K s : ℝ) : ℂ) * f s =
      B.indicator (fun x => (K x : ℂ) * f x) s := by
    by_cases hs : s ∈ B <;> simp [hs]
  simp_rw [heK] at hInt
  rw [integral_indicator hB] at hInt
  exact hInt.trans (mul_le_mul_of_nonneg_right hGbound (norm_nonneg _))

end DLMF.WaveEquation
