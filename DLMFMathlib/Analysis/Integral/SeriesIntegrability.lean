/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Integrability of absolutely summable function series

An a.e. strongly measurable sum is integrable whenever it is the a.e. pointwise sum of
integrable functions whose integral norms are summable. The index may be any countable type,
the measure is arbitrary, and the normed additive target need not be complete.
The proof uses Mathlib's norm bound for infinite sums and Tonelli's theorem.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

/-- An a.e. measurable pointwise sum of integrable functions is integrable when the
integrals of their norms are summable. No completeness or sigma-finiteness is required. -/
theorem MeasureTheory.Integrable.of_ae_hasSum_of_summable_integral_norm
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [Countable ι]
    {μ : Measure α} {F : ι → α → E} {f : α → E}
    (hf : AEStronglyMeasurable f μ) (hF : ∀ i, Integrable (F i) μ)
    (hsum : Summable (fun i => ∫ x, ‖F i x‖ ∂μ))
    (hpoint : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (f x)) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ∑' i, ‖F i x‖ₑ := by
    filter_upwards [hpoint] with x hx
    rw [← hx.tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  have hfinite : (∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ) < ∞ := by
    have heq (i : ι) : ∫⁻ x, ‖F i x‖ₑ ∂μ = ‖∫ x, ‖F i x‖ ∂μ‖ₑ :=
      (enorm_integral_norm_eq_lintegral_enorm (hF i)).symm
    simp_rw [heq]
    exact (tsum_enorm_ne_top_iff_summable_norm.mpr hsum.abs).lt_top
  calc
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono_ae hbound
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum (fun i => (hF i).aestronglyMeasurable.enorm)
    _ < ∞ := hfinite
