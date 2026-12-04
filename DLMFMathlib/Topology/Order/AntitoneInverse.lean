/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Continuity of inverse decreasing bijections

A strictly decreasing bijection between order-connected sets is an order
isomorphism after reversing the target order. Its inverse is continuous on the
target with the subspace topology.
-/

public noncomputable section

open Set

/-- The inverse of a strictly antitone bijection between order-connected sets is continuous. -/
theorem continuousOn_strictAnti_inverse {α β : Type*}
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    {S : Set α} {T : Set β} [OrdConnected S] [OrdConnected T]
    {f : α → β} {g : β → α} (hf : StrictAntiOn f S) (hB : BijOn f S T)
    (hg : MapsTo g T S) (hInv : RightInvOn g f T) : ContinuousOn g T := by
  let F (x : S) : Tᵒᵈ := ⟨f x, hB.mapsTo x.2⟩
  have hFm : StrictMono F := fun x y hxy => hf x.2 y.2 hxy
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, hEq⟩ := hB.surjOn (Subtype.property y)
    exact ⟨⟨x, hx⟩, Subtype.ext hEq⟩
  let E := hFm.orderIsoOfSurjective F hFs
  apply continuousOn_iff_continuous_domRestrict.2
  have hc : Continuous (fun y : T => ((E.symm y : S) : α)) :=
    continuous_subtype_val.comp E.symm.continuous
  apply hc.congr
  intro y
  have hE := hFm.orderIsoOfSurjective_self_symm_apply F hFs (y : Tᵒᵈ)
  have hx : f (E.symm y : S) = (y : β) := congrArg Subtype.val hE
  exact hB.injOn (E.symm y).2 (hg y.2) (hx.trans (hInv y.2).symm)
