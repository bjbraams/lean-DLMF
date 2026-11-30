/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Functions

/-!
# Chosen period pairs and Weierstrass functions from their invariants

The Weierstrass functions `℘(z; g₂, g₃)`, `ζ(z; g₂, g₃)` and `σ(z; g₂, g₃)` of given
invariants (DLMF §23.3(i)).

## Main definitions

* `periodPairOfInvariants`: a chosen period pair with invariants `g₂, g₃`.
* `weierstrassPInvariants`: `℘(z; g₂, g₃)` (DLMF 23.3.8).
* `weierstrassZetaInvariants`, `weierstrassSigmaInvariants`: `ζ(z; g₂, g₃)` and
  `σ(z; g₂, g₃)`.

## Implementation notes

The functions are defined through a chosen lattice with the given invariants (a junk
`PeriodPair` when none exists). They agree with the functions of every lattice with those
invariants, by the uniqueness of the lattice proved in
`DLMF.Weierstrass.EllipticFunctionsAndInvariants`.
-/

public noncomputable section

open Complex PeriodPair
open scoped Real

namespace DLMF.Weierstrass

/-- A chosen period pair with invariants `g₂, g₃` (junk `PeriodPair` when none exists, i.e.
when `g₂³ = 27g₃²`). Used to define the invariants form of the Weierstrass functions. -/
@[expose]
def periodPairOfInvariants (g₂ g₃ : ℂ) : PeriodPair :=
  Classical.epsilon fun L : PeriodPair ↦ L.g₂ = g₂ ∧ L.g₃ = g₃

/-- The defining equation of `periodPairOfInvariants`. -/
theorem periodPairOfInvariants_def (g₂ g₃ : ℂ) :
    periodPairOfInvariants g₂ g₃ =
      Classical.epsilon fun L : PeriodPair ↦ L.g₂ = g₂ ∧ L.g₃ = g₃ := rfl

/-- `℘(z; g₂, g₃)` (DLMF 23.3.8): `℘(z|𝕃)` for the lattice with invariants `g₂, g₃`; DLMF
assumes `g₂³ ≠ 27g₃²`. -/
@[expose,
  dlmf 23.3.E8]
def weierstrassPInvariants (g₂ g₃ z : ℂ) : ℂ := ℘[periodPairOfInvariants g₂ g₃] z

/-- `ζ(z; g₂, g₃)` (DLMF §23.3(i)). -/
@[expose,
  dlmf 23.3.i]
def weierstrassZetaInvariants (g₂ g₃ z : ℂ) : ℂ := weierstrassZeta (periodPairOfInvariants g₂ g₃) z

/-- The defining equation of `weierstrassZetaInvariants`. -/
theorem weierstrassZetaInvariants_def (g₂ g₃ z : ℂ) :
    weierstrassZetaInvariants g₂ g₃ z = weierstrassZeta (periodPairOfInvariants g₂ g₃) z := rfl

/-- `σ(z; g₂, g₃)` (DLMF §23.3(i)). -/
@[expose,
  dlmf 23.3.i]
def weierstrassSigmaInvariants (g₂ g₃ z : ℂ) : ℂ :=
  weierstrassSigma (periodPairOfInvariants g₂ g₃) z

/-- The defining equation of `weierstrassSigmaInvariants`. -/
theorem weierstrassSigmaInvariants_def (g₂ g₃ z : ℂ) :
    weierstrassSigmaInvariants g₂ g₃ z = weierstrassSigma (periodPairOfInvariants g₂ g₃) z := rfl

end DLMF.Weierstrass
