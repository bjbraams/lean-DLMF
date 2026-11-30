/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of dominated Volterra integrals

An integral with moving upper cutoff is continuous when its integrand is continuous
in the parameter below that cutoff and admits a locally integrable majorant.
The measure restricted to the integration set needs no atom only at the cutoff
under consideration. Arbitrary real
parameter sets, measurable integration sets and normed vector targets are allowed;
neither openness of the parameter set nor completeness of the target is required.

## Main results

* `MeasureTheory.continuousWithinAt_integral_inter_Iic_of_dominated`: continuity at one cutoff.
* `MeasureTheory.continuousOn_integral_inter_Iic_of_dominated`: continuity on a parameter set.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
/-- A dominated integral with a moving upper cutoff is continuous at every cutoff that
carries no atom, provided the integrand is continuous in its parameter below that cutoff. -/
theorem continuousWithinAt_integral_inter_Iic_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    {A S : Set ℝ} (hS : MeasurableSet S) {F : ℝ → ℝ → E} {w ρ : ℝ → ℝ}
    {t₀ d : ℝ} (htd : t₀ < d) (hμ : (μ.restrict S) {t₀} = 0) (hw : ContinuousWithinAt w A t₀)
    (hρ : IntegrableOn ρ (S ∩ Iic d) μ)
    (hρ₀ : ∀ᵐ s ∂μ.restrict (S ∩ Iic d), 0 ≤ ρ s)
    (hm : ∀ᶠ t in 𝓝[A] t₀, AEStronglyMeasurable (F t) (μ.restrict (S ∩ Iic t)))
    (hb : ∀ᶠ t in 𝓝[A] t₀, ∀ s ∈ S, s ≤ t → ‖F t s‖ ≤ w t * ρ s)
    (hc : ∀ᵐ s ∂μ.restrict (S ∩ Iic d),
      s < t₀ → ContinuousWithinAt (fun t => F t s) A t₀) :
    ContinuousWithinAt (fun t => ∫ s in S ∩ Iic t, F t s ∂μ) A t₀ := by
  let ν := μ.restrict (S ∩ Iic d)
  let G := fun t : ℝ => (Iic t).indicator (F t)
  let M := ‖w t₀‖ + 1
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) zero_le_one
  have hweight : ∀ᶠ t in 𝓝[A] t₀, ‖w t‖ < M :=
    hw.norm.eventually (gt_mem_nhds (lt_add_one ‖w t₀‖))
  have hset (t : ℝ) (ht : t ≤ d) : S ∩ Iic t = Iic t ∩ (S ∩ Iic d) := by
    ext s
    simp only [mem_inter_iff, mem_Iic]
    exact ⟨fun hs => ⟨hs.2, hs.1, hs.2.trans ht⟩, fun hs => ⟨hs.2.1, hs.1⟩⟩
  have hGm : ∀ᶠ t in 𝓝[A] t₀, AEStronglyMeasurable (G t) ν := by
    filter_upwards [hm, (eventually_lt_nhds htd).filter_mono nhdsWithin_le_nhds] with t ht htd'
    dsimp only [G, ν]
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, ← hset t htd'.le]
    exact ht
  have hGb : ∀ᶠ t in 𝓝[A] t₀, ∀ᵐ s ∂ν, ‖G t s‖ ≤ M * ρ s := by
    filter_upwards [hb, hweight] with t ht hw'
    filter_upwards [hρ₀, ae_restrict_mem (hS.inter measurableSet_Iic)] with s hs hsS
    by_cases hst : s ≤ t
    · simp only [G, indicator_of_mem (show s ∈ Iic t from hst)]
      exact (ht s hsS.1 hst).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self (w t)).trans hw'.le) hs)
    · simp only [G, indicator_of_notMem (show s ∉ Iic t from hst), norm_zero]
      exact mul_nonneg hM hs
  have hνμ : ν ≤ μ.restrict S := Measure.restrict_mono inter_subset_left le_rfl
  have hν₀ : ν {t₀} = 0 := le_zero_iff.mp ((hνμ _).trans_eq hμ)
  have hne : ∀ᵐ s ∂ν, s ≠ t₀ := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hν₀
  have hGc : ∀ᵐ s ∂ν, ContinuousWithinAt (fun t => G t s) A t₀ := by
    filter_upwards [hc, hne] with s hs hsne
    rcases lt_or_gt_of_ne hsne with hst | hts
    · refine (hs hst).congr_of_eventuallyEq ?_ (indicator_of_mem hst.le _)
      filter_upwards [(eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds] with t ht
      exact indicator_of_mem ht.le _
    · refine (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq ?_
        (indicator_of_notMem (not_le.mpr hts) _)
      filter_upwards [(eventually_lt_nhds hts).filter_mono nhdsWithin_le_nhds] with t ht
      exact indicator_of_notMem (not_le.mpr ht) _
  have hGi : ContinuousWithinAt (fun t => ∫ s, G t s ∂ν) A t₀ :=
    continuousWithinAt_of_dominated hGm hGb (hρ.const_mul M) hGc
  have heq (t : ℝ) (ht : t ≤ d) :
      (∫ s in S ∩ Iic t, F t s ∂μ) = ∫ s, G t s ∂ν := by
    dsimp only [G, ν]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      ← hset t ht]
  refine hGi.congr_of_eventuallyEq ?_ (heq t₀ htd.le)
  filter_upwards [(eventually_lt_nhds htd).filter_mono nhdsWithin_le_nhds] with t ht
  exact heq t ht.le
/-- Locally dominated Volterra integrals are continuous on a parameter set when the
integration measure has no atom at any of its cutoffs. No openness or completeness is needed. -/
theorem continuousOn_integral_inter_Iic_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    {A S : Set ℝ} (hS : MeasurableSet S) {F : ℝ → ℝ → E} {w ρ : ℝ → ℝ}
    (hμ : ∀ t ∈ A, (μ.restrict S) {t} = 0) (hw : ContinuousOn w A)
    (hρ : ∀ t ∈ A, ∃ d, t < d ∧ IntegrableOn ρ (S ∩ Iic d) μ)
    (hρ₀ : ∀ᵐ s ∂μ.restrict S, 0 ≤ ρ s)
    (hm : ∀ t ∈ A, AEStronglyMeasurable (F t) (μ.restrict (S ∩ Iic t)))
    (hb : ∀ t ∈ A, ∀ s ∈ S, s ≤ t → ‖F t s‖ ≤ w t * ρ s)
    (hc : ∀ t ∈ A, ∀ s ∈ S, s < t → ContinuousWithinAt (fun u => F u s) A t) :
    ContinuousOn (fun t => ∫ s in S ∩ Iic t, F t s ∂μ) A := by
  intro t ht
  obtain ⟨d, htd, hρd⟩ := hρ t ht
  apply continuousWithinAt_integral_inter_Iic_of_dominated hS htd (hμ t ht)
    (hw t ht) hρd (ae_restrict_of_ae_restrict_of_subset inter_subset_left hρ₀)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact hm u hu
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact hb u hu
  · filter_upwards [ae_restrict_mem (hS.inter measurableSet_Iic)] with s hs hst
    exact hc t ht s hs.1 hst
end MeasureTheory
