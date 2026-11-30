/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.BernoulliEuler.Properties.DifferenceAndMultiplication
public import DLMF.BernoulliEuler.Properties.SpecialValuesAndUmbral

/-!
# Bernoulli and Euler polynomials: basic properties

This file covers DLMF §24.4: difference equations, symmetry, sums of powers, finite expansions,
multiplication formulas, special values and symbolic (umbral) operations, for complex `x`
(DLMF §24.1: "`x` real or complex").

## Main definitions

* `umbralBernoulli`, `umbralEuler`: the umbral substitutions `(B(x))ⁿ = Bₙ(x)` and
  `(E(x))ⁿ = Eₙ(x)` of DLMF §24.4(viii).

## Main results

* `bernoulliPolyB_add_one_sub`, `eulerPolyE_add_one_add`, `bernoulliPolyB_one_sub`,
  `eulerPolyE_one_sub`, `bernoulliPolyB_neg`, `eulerPolyE_neg`: difference equations and
  symmetry (DLMF 24.4.1–24.4.6).
* `sum_Icc_pow_eq_bernoulli`, `sum_Icc_neg_one_pow_mul_pow_eq_euler`, `sum_range_add_mul_pow`,
  `sum_range_neg_one_pow_mul_add_mul_pow`, `sum_coprime_pow`: sums of powers
  (DLMF 24.4.7–24.4.11).
* `eulerPolyE_eq_sum_bernoulli`, `bernoulli_two_mul_eq_sum_euler`,
  `eulerNumber_two_mul_eq_sum_bernoulli`, `eulerNumber_two_mul_eq_one_sub_sum_bernoulli`:
  finite expansions (DLMF 24.4.14–24.4.17).
* `bernoulliPolyB_mul`, `eulerPolyE_mul_of_even`, `eulerPolyE_mul_of_odd`,
  `eulerPolyE_eq_two_div_mul_bernoulliPolyB_sub`, `bernoulliPolyB_eq_half`,
  `eulerPolyE_eq_bernoulliPolyB_sub`: multiplication formulas (DLMF 24.4.18–24.4.23).
* `bernoulliPolyB_mul_eq_roots_of_unity`: DLMF 24.4.24, corrected.
* `bernoulliPolyB_zero_one`, `eulerPolyE_zero_one`, `bernoulliPolyB_half`,
  `eulerPolyE_half_eq_inv_two_pow_mul`, `bernoulliPolyB_third`, `eulerPolyE_third`,
  `bernoulliPolyB_quarter`, `bernoulliPolyB_sixth`, `eulerPolyE_sixth`: special values
  (DLMF 24.4.25–24.4.33).
* `umbralBernoulli_comp_add_one_sub`, `umbralBernoulli_X_add_C_pow`,
  `umbralEuler_comp_add_one_add`, `umbralEuler_X_add_C_pow`: DLMF 24.4.36–24.4.39.

## Implementation notes

Polynomial identities in `ℚ[X]` from Mathlib (`Polynomial.bernoulli_comp_one_add_X`, …) and
from `DLMFMathlib.NumberTheory.EulerPolynomials` are evaluated at complex points with
`Polynomial.aeval_comp`. Identities that Mathlib proves only for real `x` (Raabe's theorem
`bernoulliFun_mul`) are extended to complex `x` by the identity theorem for polynomials
(`eq_zero_of_polynomial_of_real_eq_zero`). The finite expansions 24.4.12–24.4.13 and the
derivatives 24.4.34–24.4.35 are `bernoulliPolyB_add`, `eulerPolyE_add`,
`hasDerivAt_bernoulliPolyB` and `hasDerivAt_eulerPolyE` in `DLMF.BernoulliEuler.Basic`.

Corrections to DLMF:

* 24.4.7 and 24.4.8 fail for `n = 0` (the printed sums start at `k = 1`; for `n = 0`,
  `∑_{k=1}^m k⁰ = m` while the right side of 24.4.7 is `m + 1`, and 24.4.8 gives
  `(1 + (-1)^m)/2` against `∑_{k=1}^m (-1)^{m-k}`). They are stated for `n ≥ 1`.
* 24.4.11 fails for `m = 1` (left side `1`, right side `(Bₙ₊₁(1) - Bₙ₊₁)/(n+1) = 0` for
  `n ≥ 1`); it is stated for `m ≥ 2`.
* 24.4.24 is false as printed: for `n = 1` its right side is `mx - m + 1/2` instead of
  `mx - 1/2` (the inner sum is `∑_{r=1}^{m-1} e^{2πir/m}/(1 - e^{2πir/m}) = -(m-1)/2`);
  numerical checks also fail for `n = 2, …, 5`, `m = 2, 3, 4` and for every sign or exponent
  variant tried. The corrected form, derived from the generating function by the partial
  fractions `m/(w^m - 1) = ∑_r ζ^r/(w - ζ^r)` and expanding `1/(ζ^{-r}e^t - 1)` in powers of
  `eᵗ - 1`, is
  `Bₙ(mx) = mⁿ Bₙ(x) - n ∑_{k=1}^{n} ∑_{j=0}^{k-1} (-1)^j (k-1 choose j)
    (∑_{r=1}^{m-1} ζ^r/(1 - ζ^r)^k) (j + mx)^{n-1}` with `ζ = e^{2πi/m}`
  (verified numerically to working precision for `n ≤ 7`, `2 ≤ m ≤ 5`, complex `x`).

## Submodules

* `DLMF.BernoulliEuler.Properties.DifferenceAndMultiplication`.
* `DLMF.BernoulliEuler.Properties.SpecialValuesAndUmbral`.
-/
