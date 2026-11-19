/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Bounded images of initial extended-real intervals

A continuous curve on a real interval with extended-real endpoints has bounded image
on every initial segment if it converges at the lower endpoint. The target is an
arbitrary pseudometric space, and the lower endpoint can be finite or negative infinity.
No completeness or norm structure is required.

## Main result

* `ContinuousOn.isBounded_image_ereal_initialSegment_of_tendsto`: boundedness
  from a lower-end limit.
-/

public section

open Set Filter Bornology
open scoped Topology
/-- A continuous curve with a limit at the lower extended endpoint has bounded
image on every initial segment. The lower endpoint may be negative infinity. -/
theorem ContinuousOn.isBounded_image_ereal_initialSegment_of_tendsto
    {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {a b : EReal} {y : E}
    (hf : ContinuousOn f {s : ℝ | a < (s : EReal) ∧ (s : EReal) < b})
    (hl : Tendsto f (comap (fun s : ℝ => (s : EReal)) (𝓝 a) ⊓
      𝓟 {s : ℝ | a < (s : EReal) ∧ (s : EReal) < b}) (𝓝 y))
    {t : ℝ} (ht : a < (t : EReal) ∧ (t : EReal) < b) :
    IsBounded (f '' {s : ℝ | a < (s : EReal) ∧ s ≤ t}) := by
  obtain ⟨V, hV, hVb⟩ := Metric.exists_isBounded_image_of_tendsto hl
  have hV' := eventually_inf_principal.mp hV
  obtain ⟨W, hW, hWV⟩ := mem_comap.mp hV'
  have hW' : W ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds hW
  obtain ⟨u, hau, huW⟩ :=
    (nhdsGT_basis_of_exists_gt ⟨(t : EReal), ht.1⟩).mem_iff.mp hW'
  obtain ⟨c, hac, hcu⟩ := EReal.exists_between_coe_real hau
  have hI : Icc c t ⊆ {s : ℝ | a < (s : EReal) ∧ (s : EReal) < b} := by
    intro s hs
    exact ⟨hac.trans_le (EReal.coe_le_coe hs.1),
      (EReal.coe_le_coe hs.2).trans_lt ht.2⟩
  have hK : IsBounded (f '' Icc c t) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono hI)).isBounded
  apply (hVb.union hK).subset
  rintro z ⟨s, hs, rfl⟩
  rcases le_total s c with hsc | hcs
  · apply Or.inl
    refine ⟨s, ?_, rfl⟩
    apply hWV
    · exact huW ⟨hs.1, (EReal.coe_le_coe hsc).trans_lt hcu⟩
    · exact ⟨hs.1, (EReal.coe_le_coe hs.2).trans_lt ht.2⟩
  · exact Or.inr ⟨s, ⟨hcs, hs.2⟩, rfl⟩
