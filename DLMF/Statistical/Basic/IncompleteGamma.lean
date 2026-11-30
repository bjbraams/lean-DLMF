/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Tricomi's incomplete Gamma function: definition (DLMF §8.2)

## Main definitions

* `tricomiIncompleteGamma`: Tricomi's entire incomplete Gamma function
  `γ*(a,z) = e^{-z} 𝐌(1, a+1, z)` (DLMF 8.2.6–8.2.7).

## Main results

* `tricomiIncompleteGamma_def`: the defining formula.

## Implementation notes

The normalized functions `P` and `Q` are the continuations `regularizedGamma` and
`regularizedIncompleteGammaQ` of `DLMF.IncompleteGamma.Basic`, built on `γ*`. Recurrences and
series of `γ*` are proved in `DLMF.Statistical.IncompleteGamma`.
-/

public noncomputable section

open Complex
open scoped Real Topology Nat

namespace DLMF.Statistical

/-- Tricomi's incomplete Gamma function `γ*(a,z) = e^{-z} 𝐌(1, a+1, z)` (DLMF 8.2.6–8.2.7),
with the regularized confluent function `𝐌(1, b, z) = M(1, b, z)/Γ(b)` (Mathlib's
`regularizedHGFun`). It is defined for all complex `a`, entire in `z`, and equals
`z^{-a} γ(a,z)/Γ(a)` for `z ≠ 0` away from the poles of `Γ(a)` (DLMF 8.2.6). -/
@[expose]
def tricomiIncompleteGamma (a z : ℂ) : ℂ := exp (-z) * regularizedHGFun {1} {a + 1} z

/-- The defining formula `γ*(a,z) = e^{-z} 𝐌(1, a+1, z)`. -/
theorem tricomiIncompleteGamma_def (a z : ℂ) :
    tricomiIncompleteGamma a z = exp (-z) * regularizedHGFun {1} {a + 1} z := rfl

end DLMF.Statistical
