/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Weierstrass.Addition.AdditionAndDuplication
public import DLMF.Weierstrass.Addition.MultiplicationAndHomogeneity

/-!
# Addition, duplication, `n`-tuple formulas and homogeneity (DLMF §23.10)

Addition theorems, duplication and `n`-tuple formulas, and homogeneity of the Weierstrass
functions `℘`, `ζ` and `σ`.

## Main definitions

* `divisionPoint`: the `n²` shifts `2jω₁/n + 2ℓω₃/n`, `0 ≤ j, ℓ < n`.
* `sigmaMultiplicationConstant`: the constant `A_n` of DLMF 23.10.13, by the corrected
  DLMF 23.10.14.
* `nomeProductG`: `G = ∏_{n≥1} (1 - q^{2n})` (DLMF 23.10.16).

## Main results

* `weierstrassP_add`, `weierstrassZeta_add`: DLMF 23.10.1–23.10.2.
* `weierstrassSigma_add_mul_sub`, `weierstrassSigma_three_term`: DLMF 23.10.3–23.10.4.
* `weierstrassP_det_eq_zero`, `weierstrassZeta_sum_sq`: DLMF 23.10.5–23.10.6.
* `weierstrassP_two_mul`, `weierstrassP_two_mul_sub_e`, `weierstrassZeta_two_mul`,
  `weierstrassSigma_two_mul`: duplication formulas, DLMF 23.10.7–23.10.10.
* `weierstrassP_nsmul`, `weierstrassZeta_nsmul`, `weierstrassSigma_nsmul`: `n`-tuple
  formulas, DLMF 23.10.11–23.10.13, with the stronger primed forms for all `n ≥ 1` (and, for
  `ζ` and `σ`, all `n` and `z`).
* `sigmaMultiplicationConstant_eq`: the corrected DLMF 23.10.15.
* `weierstrassP_scale`, `weierstrassZeta_scale`, `weierstrassSigma_scale`: homogeneity,
  DLMF 23.10.17–23.10.19.

## Implementation notes

Derivatives of `ζ` and `℘'` are Lean derivatives. Each identity is stated where its
denominators are defined (points off the lattice, distinct values of `℘`).

**Source corrections in §23.10(iii).** DLMF 23.10.14 prints the product over `ℓ ≠ j`; the
correct index set (the nonzero `n`-division points) is `(j, ℓ) ≠ (0, 0)`. With the printed
index set 23.10.13 fails numerically (e.g. a relative error `0.71` for `n = 2`,
`ω₁ = 1.1 + 0.2i`, `ω₃ = 0.3 + 0.9i`), with the corrected one it holds to `10⁻⁹`. In 23.10.15
the factor `(π²G²/ω₁)^{n²-1}` must be `(πG²/ω₁)^{n²-1}`: the printed value differs from the
corrected 23.10.14 by exactly `π^{n²-1}` (checked for `n = 2, 3, 4` and three lattices).
Both corrected forms are the ones stated.

## Submodules

* `DLMF.Weierstrass.Addition.AdditionAndDuplication`.
* `DLMF.Weierstrass.Addition.MultiplicationAndHomogeneity`.
-/
