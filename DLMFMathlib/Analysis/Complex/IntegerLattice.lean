/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Topology.DiscreteSubset

/-!
# Punctured neighborhoods of the complex integer lattice

Mathlib's complex integer lattice is closed and discrete. Consequently every punctured
neighborhood filter eventually avoids the integers, even when its center is itself an integer.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-- Every sufficiently close point different from `b` is a noninteger complex number. -/
theorem eventually_mem_integerComplement_nhdsNE (b : ℂ) :
    ∀ᶠ v : ℂ in 𝓝[≠] b, v ∈ integerComplement := by
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℂ)) :=
    Complex.isClosedEmbedding_intCast.isEmbedding.isInducing.isDiscrete_range
  simpa only [disjoint_principal_right] using!
    isClosed_and_discrete_iff.mp ⟨Complex.isClosed_range_intCast, hd⟩ b

end Complex
