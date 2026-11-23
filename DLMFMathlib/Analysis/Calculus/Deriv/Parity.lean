/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity

/-!
# Derivative of a function even near zero

The derivative at zero vanishes for a function even near zero when the target
has torsion-free addition. The proof uses TauCeti's local derivative parity.
-/

public section

open Filter
open scoped Topology

/-- The derivative at zero of a function even near zero vanishes. -/
theorem deriv_zero_of_eventually_even {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsAddTorsionFree E] {f : 𝕜 → E}
    (he : ∀ᶠ z in 𝓝 0, f (-z) = f z) : deriv f 0 = 0 := by
  have h := TauCeti.deriv_neg_eq_neg_of_eventually_even he
  rw [neg_zero] at h
  exact self_eq_neg.mp h
