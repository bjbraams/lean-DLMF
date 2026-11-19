/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.IsBounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Bounds on an open half-line

A continuous function with a finite limit at the left endpoint and an eventually bounded
norm at infinity has a uniform bound on the entire open half-line.
-/

public noncomputable section
open Filter Set
open scoped Topology

/-- A continuous function on an open half-line, with finite left endpoint limit and
an eventually bounded norm at infinity, admits a positive uniform norm bound. -/
theorem ContinuousOn.exists_pos_norm_le_of_tendsto_nhdsGT_of_isBoundedUnder
    {E : Type*} [SeminormedAddGroup E]
    {f : ℝ → E} {a : ℝ} {L : E} (hf : ContinuousOn f (Ioi a))
    (hl : Tendsto f (𝓝[>] a) (𝓝 L))
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun x => ‖f x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioi a, ‖f x‖ ≤ C := by
  obtain ⟨r, hr, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hl.norm.eventually (eventually_le_nhds (lt_add_one ‖L‖)))
  obtain ⟨T, hT⟩ := hb.eventually_le
  obtain ⟨R, hR⟩ := eventually_atTop.mp hT
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r) (b := max r R)).exists_bound_of_continuousOn
    (hf.mono (fun x hx => hr.trans_le hx.1))
  let C : ℝ := ‖L‖ + |T| + |M| + 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx
  by_cases hxr : x ≤ r
  · have h : ‖f x‖ ≤ ‖L‖ + 1 := hnear ⟨hx, hxr⟩
    dsimp only [C]
    linarith [h, abs_nonneg T, abs_nonneg M]
  · by_cases hxR : x ≤ max r R
    · have h := hM x ⟨(lt_of_not_ge hxr).le, hxR⟩
      dsimp only [C]
      linarith [h, le_abs_self M, abs_nonneg T, norm_nonneg L]
    · have h := hR x ((le_max_right r R).trans (lt_of_not_ge hxR).le)
      dsimp only [C]
      linarith [h, le_abs_self T, abs_nonneg M, norm_nonneg L]
