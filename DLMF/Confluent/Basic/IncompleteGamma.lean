/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi

/-!
# Incomplete gamma functions through confluent functions

## Main definitions

* `lowerIncompleteGamma`: the lower incomplete gamma function `γ(s,z) = z^s / s · M(s, s+1, -z)`
  (DLMF 13.6.5).
* `upperIncompleteGamma`: the upper incomplete gamma function `Γ(s,z) = e^{-z} U(1-s, 1-s, z)`
  (DLMF 13.6.6).
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric

namespace DLMF.Confluent

/-- The lower incomplete gamma function `γ(s,z) = ∫₀^z t^{s-1} e^{-t} dt`, defined through
Kummer's function (DLMF 13.6.5, AAR §4.4): `γ(s,z) = z^s / s · M(s, s+1, -z)`, with the principal
power `z^s`. At `s ∈ -ℕ` the factor `M(s, s+1, ·)` is the totalized value of
`kummerM_eq_sum_neg_nat_denom`, and at `s = 0` the division gives the junk value `0`.
TauCeti's `Complex.lowerIncompleteGamma` defines `γ(s,z) = Γ(s) z^s γ*(s,z)` through
Tricomi's `γ*`. -/
@[expose,
  dlmf 13.6.E5]
def lowerIncompleteGamma (s z : ℂ) : ℂ :=
  z ^ s / s * kummerM s (s + 1) (-z)

/-- The defining formula of `lowerIncompleteGamma`. -/
theorem lowerIncompleteGamma_def (s z : ℂ) :
    lowerIncompleteGamma s z = z ^ s / s * kummerM s (s + 1) (-z) := rfl

/-- The upper incomplete gamma function `Γ(s,z) = ∫_z^∞ t^{s-1} e^{-t} dt`, defined through
Tricomi's function (DLMF 13.6.6): `Γ(s,z) = e^{-z} U(1-s, 1-s, z)`, principal branch, for
`|ph z| < π`. TauCeti's `Complex.upperIncompleteGamma` defines it by the integral
`e^{-z} ∫₀^∞ (z + t)^{s-1} e^{-t} dt`. -/
@[expose]
def upperIncompleteGamma (s z : ℂ) : ℂ := exp (-z) * kummerU (1 - s) (1 - s) z

/-- The defining formula of `upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s z : ℂ) :
    upperIncompleteGamma s z = exp (-z) * kummerU (1 - s) (1 - s) z := rfl

end DLMF.Confluent
