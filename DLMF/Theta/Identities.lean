/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Theta.Identities.AdditionAndLanden
public import DLMF.Theta.Identities.Transformations

/-!
# Jacobi theta identities

Sums of squares, addition and duplication formulas, reduction formulas, Watson's identities,
the Landen transformations, the derivative of `θ₂/θ₄`, the transformations `τ ↦ τ + 1` and
`τ ↦ -1/τ` of the lattice parameter, and Watson's expansion 20.8.1.

## Main definitions

* `thetaLandenA`, `thetaLandenB`: the Landen constants of DLMF 20.7.15 and 20.7.20.

## Main results

* `jacobiTheta_sq_three_three`, `jacobiTheta_sq_three_four`, `jacobiTheta_sq_two_four`,
  `jacobiTheta_sq_two_three`: sums of squares, DLMF 20.7.1–20.7.4.
* `jacobiThetaNull_fourth_power`: Jacobi's identity `θ₃⁴(0) = θ₂⁴(0) + θ₄⁴(0)`, DLMF 20.7.5.
* `jacobiThetaOneTau_add_mul_sub`, …, `jacobiThetaFourTau_add_mul_sub`: addition formulas,
  DLMF 20.7.6–20.7.9.
* `jacobiThetaOneTau_two_mul`: the duplication formula, DLMF 20.7.10.
* `jacobiTheta_reduction_two_mul`, `jacobiTheta_reduction_two_tau`: DLMF 20.7.11–20.7.12.
* `jacobiThetaOneTau_mul_watson`, `jacobiThetaThreeTau_mul_watson`: Watson's identities,
  DLMF 20.7.13–20.7.14.
* `jacobiThetaOneTau_landen`, …, `jacobiThetaFourTau_landen_four`: Landen transformations,
  DLMF 20.7.16–20.7.24.
* `hasDerivAt_jacobiThetaTwoTau_div_four`: DLMF 20.7.25.
* `jacobiThetaOneTau_add_one`, …, `jacobiThetaFourTau_add_one`: DLMF 20.7.26–20.7.29.
* `jacobiThetaOneTau_neg_inv`, …, `jacobiThetaFourTau_neg_inv`: DLMF 20.7.30–20.7.33.
* `jacobiTheta_reduction_iq_sq`, `jacobiTheta_reduction_iq_rectangular`,
  `jacobiTheta_reduction_iq_eta`: corrected forms of DLMF 20.7.34.
* `jacobiTheta_watson_expansion`: DLMF 20.8.1.

## Implementation notes

DLMF writes most of these identities in the nome form `θⱼ(z, q)`, `θⱼ(z, q²)`, `θⱼ(z, iq)`.
Following DLMF's convention `q^α = e^{iαπτ}` they are stated in the lattice form: `q ↦ q²`
is `τ ↦ 2τ` and `q ↦ iq` is `τ ↦ τ + 1/2`. Quotients carry a nonvanishing hypothesis on
their denominator where it can vanish; theta constants `θ₂(0|τ), θ₃(0|τ), θ₄(0|τ)` never
vanish for `Im τ > 0` (`DLMF.Theta.jacobiThetaTau_eq_zero_iff`).

**Source correction (20.7.34).** With principal square roots the printed 20.7.34 holds only
up to sign: numerically (mpmath) it fails, e.g., for `τ = -2.19 + 1.29i` and
`τ = 2.03 + 0.90i`, where the left side equals minus the right side. We state the branch-free
squared identity for all `τ`, the printed form in the rectangular case `τ = it`, `t > 0`,
where it holds, and the full-domain corrected form `jacobiTheta_reduction_iq_eta`, in which
the square root is the explicit eta-quotient `e^{-iπ/8} η(τ)η(4τ)/η(2τ)` (checked with mpmath
at 200 random points).

The transformation `τ ↦ τ + 1` follows from the series, and `τ ↦ -1/τ` from Mathlib's
`jacobiTheta₂_functional_equation` and the half-period translations of §20.2(iii).
-/
