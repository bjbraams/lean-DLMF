/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Separation.Basic

/-!
# Avoiding a point in a punctured neighbourhood

In a `T1` space, every point `c` is eventually avoided in the punctured neighbourhood filter
`𝓝[≠] a`, whether or not `c = a`.

## Main results

* `eventually_ne_nhdsNE`: `∀ᶠ t in 𝓝[≠] a, t ≠ c`.
-/

public section

open Filter
open scoped Topology

/-- In a `T1` space, eventually in the punctured neighbourhood of `a` every point differs from
a given `c`; for `c = a` this is the definition of the punctured filter. -/
theorem eventually_ne_nhdsNE {X : Type*} [TopologicalSpace X] [T1Space X] (a c : X) :
    ∀ᶠ t in 𝓝[≠] a, t ≠ c := by
  by_cases h : a = c
  · subst h; exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
