/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Periods
public import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta

/-!
# Weierstrass zeta, sigma and half-period function definitions

The Weierstrass `ζ` and `σ` functions of a lattice (DLMF 23.2.5–23.2.6) and the DLMF
names for `℘`, `ζ`, `σ`, the invariants, the lattice roots and the constants `η_j` of
half-period data.

## Main definitions

* `weierstrassSigma`: the Weierstrass `σ` function of a period pair (DLMF 23.2.6); the `ζ`
  function (DLMF 23.2.5) is TauCeti's `PeriodPair.weierstrassZeta`. Both have abbreviations for
  half-period data.
* `HalfPeriods.halfPeriod`: the half-periods `ω_j`, `j = 1, 2, 3`.
* `HalfPeriods.weierstrassP`, `HalfPeriods.derivWeierstrassP`: `℘(z|𝕃)` and `℘'(z|𝕃)`.
* `HalfPeriods.g₂`, `HalfPeriods.g₃`: the invariants (DLMF 23.3.1–23.3.2).
* `HalfPeriods.e`: the lattice roots `e_j = ℘(ω_j)` (DLMF 23.3.9).
* `HalfPeriods.eta`: the constants `η_j = ζ(ω_j)` (DLMF 23.2.12).
* `HalfPeriods.latticeDiscriminant`: the discriminant `Δ = g₂³ - 27g₃²` (DLMF 23.3.4).

## Implementation notes

The Weierstrass `℘` and `℘'` are Mathlib's `PeriodPair.weierstrassP` and
`PeriodPair.derivWeierstrassP`; the invariants `g₂ = 60 G₄`, `g₃ = 140 G₆` are Mathlib's
`PeriodPair.g₂`, `PeriodPair.g₃`. Mathlib sums over all lattice points; the `w = 0` term is
`1/z²` in `℘` and vanishes in `G n` (`n ≥ 1`) because `0⁻¹ = 0`, which reproduces DLMF's sums
over `𝕃 ∖ {0}`. The same convention defines TauCeti's `PeriodPair.weierstrassZeta` and
`weierstrassSigma` here:
the `w = 0` summand of `ζ` is `1/z`, and the `w = 0` factor of the product for `σ` is `1`.
At lattice points the totalized values are junk where DLMF has poles; the theorems state
their domains.
-/

public noncomputable section

open Complex PeriodPair
open scoped Real

namespace DLMF.Weierstrass

/-- The Weierstrass zeta function (DLMF 23.2.5) is TauCeti's `PeriodPair.weierstrassZeta`
`ζ(z) = 1/z + ∑_{w ∈ 𝕃∖{0}} (1/(z-w) + 1/w + z/w²)`, summed over all of `𝕃`: by Lean's
`1/0 = 0` the `w = 0` summand is `1/z`. At a lattice point `z = w₀` the summand `1/(z - w₀)`
is `0`, so the value there is the regular part of `ζ` at its pole. -/
@[deprecated PeriodPair.weierstrassZeta (since := "2026-12-12")]
abbrev weierstrassZeta (L : PeriodPair) (z : ℂ) : ℂ := L.weierstrassZeta z

/-- The lattice series of `PeriodPair.weierstrassZeta` (DLMF 23.2.5). -/
theorem weierstrassZeta_def (L : PeriodPair) (z : ℂ) :
    L.weierstrassZeta z = ∑' l : L.lattice, (1 / (z - l) + 1 / l + z / l ^ 2) :=
  (L.hasSum_weierstrassZeta z).tsum_eq.symm

/-- The Weierstrass sigma function (DLMF 23.2.6)
`σ(z) = z ∏_{w ∈ 𝕃∖{0}} (1 - z/w) exp(z/w + z²/(2w²))`. The product runs over all of `𝕃`:
by Lean's `z/0 = 0` the `w = 0` factor is `1`. -/
@[expose,
  dlmf 23.2.E6]
def weierstrassSigma (L : PeriodPair) (z : ℂ) : ℂ :=
  z * ∏' l : L.lattice, ((1 - z / l) * cexp (z / l + z ^ 2 / (2 * l ^ 2)))

/-- The defining equation of `weierstrassSigma`. -/
theorem weierstrassSigma_def (L : PeriodPair) (z : ℂ) :
    weierstrassSigma L z =
      z * ∏' l : L.lattice, ((1 - z / l) * cexp (z / l + z ^ 2 / (2 * l ^ 2))) := rfl

namespace HalfPeriods

variable (H : HalfPeriods)

/-- The half-periods indexed as in DLMF: `ω_j` for `j = 1, 2, 3` (junk `0` otherwise). -/
@[expose]
def halfPeriod : ℕ → ℂ
  | 1 => H.ω₁
  | 2 => H.ω₂
  | 3 => H.ω₃
  | _ => 0

/-- The first half-period `ω_1` of DLMF lattice data. -/
@[simp] theorem halfPeriod_one : H.halfPeriod 1 = H.ω₁ := rfl
/-- The second half-period `ω_2 = -ω_1 - ω_3` of DLMF lattice data (DLMF 23.2.1). -/
@[simp] theorem halfPeriod_two : H.halfPeriod 2 = H.ω₂ := rfl
/-- The third half-period `ω_3` of DLMF lattice data. -/
@[simp] theorem halfPeriod_three : H.halfPeriod 3 = H.ω₃ := rfl

/-- `℘(z|𝕃)` for DLMF lattice data. -/
abbrev weierstrassP (z : ℂ) : ℂ := ℘[H.periodPair] z
/-- `℘'(z|𝕃)` for DLMF lattice data. -/
abbrev derivWeierstrassP (z : ℂ) : ℂ := ℘'[H.periodPair] z

/-- The defining equation of `derivWeierstrassP`. -/
theorem derivWeierstrassP_def (z : ℂ) :
    H.derivWeierstrassP z = ℘'[H.periodPair] z := rfl
/-- `ζ(z|𝕃)` for DLMF lattice data. -/
abbrev weierstrassZeta (z : ℂ) : ℂ := H.periodPair.weierstrassZeta z

/-- The defining equation of `weierstrassZeta`. -/
theorem weierstrassZeta_def (z : ℂ) :
    H.weierstrassZeta z = H.periodPair.weierstrassZeta z := rfl
/-- `σ(z|𝕃)` for DLMF lattice data. -/
abbrev weierstrassSigma (z : ℂ) : ℂ := DLMF.Weierstrass.weierstrassSigma H.periodPair z

/-- The defining equation of `weierstrassSigma`. -/
theorem weierstrassSigma_def (z : ℂ) :
    H.weierstrassSigma z = DLMF.Weierstrass.weierstrassSigma H.periodPair z := rfl
/-- The invariant `g₂` (DLMF 23.3.1), Mathlib's `PeriodPair.g₂`. -/
abbrev g₂ : ℂ := H.periodPair.g₂

/-- The defining equation of `g₂`. -/
theorem g₂_def :
    H.g₂ = H.periodPair.g₂ := rfl
/-- The invariant `g₃` (DLMF 23.3.2), Mathlib's `PeriodPair.g₃`. -/
abbrev g₃ : ℂ := H.periodPair.g₃

/-- The lattice roots `e_j = ℘(ω_j)` (DLMF 23.3.9), `j = 1, 2, 3`. -/
@[expose,
  dlmf 23.3.E9]
def e (j : ℕ) : ℂ := H.weierstrassP (H.halfPeriod j)

/-- The constants `η_j = ζ(ω_j)` (DLMF 23.2.12), `j = 1, 2, 3`. -/
@[expose,
  dlmf 23.2.E12]
def eta (j : ℕ) : ℂ := H.weierstrassZeta (H.halfPeriod j)

/-- The defining equation of `eta`. -/
theorem eta_def (j : ℕ) :
    H.eta j = H.weierstrassZeta (H.halfPeriod j) := rfl

end HalfPeriods

/-- The discriminant `Δ = g₂³ - 27g₃²` of a lattice (DLMF 23.3.4). -/
@[expose,
  dlmf 23.3.E4]
def latticeDiscriminant (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

end DLMF.Weierstrass
