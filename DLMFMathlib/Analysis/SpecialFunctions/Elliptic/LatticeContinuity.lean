/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Continuous functions vanishing off a period lattice

The complement of a complex period lattice is dense. A continuous function into
any Hausdorff space with zero therefore vanishes everywhere if it vanishes off
the lattice; the target need not carry a norm or vector-space structure.
Mathlib supplies `PeriodPair.compl_lattice_sdiff_singleton_mem_nhds` and uniqueness
of limits in a Hausdorff space.

## Main results

* `PeriodPair.eq_zero_of_continuous_of_eq_zero_off_lattice`: the continuity principle.
-/

public section

open Filter Set
open scoped Topology

namespace PeriodPair

/-- A continuous function vanishing off the lattice vanishes everywhere. -/
theorem eq_zero_of_continuous_of_eq_zero_off_lattice (L : PeriodPair) {E : Type*}
    [TopologicalSpace E] [T2Space E] [Zero E]
    {g : ℂ → E}
    (hg : Continuous g)
    (h : ∀ x, x ∉ L.lattice → g x = 0) (x : ℂ) : g x = 0 := by
  have hev : ∀ᶠ y in 𝓝[≠] x, g y = 0 := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x),
      self_mem_nhdsWithin] with y h1 h2
    exact h y (fun hm => h1 ⟨hm, h2⟩)
  exact tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm))

end PeriodPair
