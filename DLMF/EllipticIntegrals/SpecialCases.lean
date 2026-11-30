/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.EllipticIntegrals.SpecialCases.CompleteAndFirstKinds
public import DLMF.EllipticIntegrals.SpecialCases.ThirdKindAndPrincipalValues

/-!
# Special cases of Legendre's integrals and of `R_C` (DLMF §19.6)

Statements of DLMF 19.6.1–19.6.15: special values and limits of the complete and incomplete
Legendre integrals and of `R_C = symmetricEllipticRC` (DLMF 19.2.17, a principal value for `y < 0`).

## Main definitions

* `ellipticDelta`: `Δ(θ) = (1 - k² sin²θ)^{1/2}` for real `θ`.

## Main results

* `completeElliptic_eq_pi_div_two`, `completeElliptic_eq_one`,
  `tendsto_norm_completeEllipticK_one'`, `tendsto_norm_complementaryEllipticK_zero`: the values
  and infinities of DLMF 19.6.1.
* `completeEllipticPi_sq_self`, `completeEllipticPi_neg_self`: DLMF 19.6.2.
* `completeEllipticPi_special`, `tendsto_completeEllipticPi`: DLMF 19.6.3, 19.6.4.
* `completeEllipticPi_of_one_lt`, `completeEllipticPi_of_one_lt_special`: principal values for
  `α² > 1` (DLMF 19.6.5, 19.6.6).
* `incompleteEllipticF_special`, `incompleteEllipticF_limits`: DLMF 19.6.7.
* `incompleteEllipticF_one`, `incompleteEllipticF_one_eq_integral_sec`: `F(φ, 1) = gd⁻¹(φ)` (DLMF
  19.6.8).
* `incompleteEllipticE_special`, `incompleteEllipticE_one`, `incompleteEllipticE_one_complex`,
  `tendsto_incompleteEllipticE_div`: DLMF 19.6.9, 19.6.10.
* `incompleteEllipticPi_special`, `incompleteEllipticPi_one_zero`,
  `incompleteEllipticPi_special_RC`, `incompleteEllipticPi_special_k`, `incompleteEllipticPi_zero`:
  DLMF 19.6.11–19.6.13.
* `incompleteEllipticPi_pi_div_two`, `tendsto_incompleteEllipticPi_div`: DLMF 19.6.14.
* `symmetricEllipticRC_special`, `tendsto_symmetricEllipticRC_zero`: DLMF 19.6.15, including the
  homogeneity of the principal value `R_C(x, y)`, `y < 0`, for complex `x ∈ ℂ \ (-∞, 0]`.
* `tendsto_setIntegral_diff_Icc_nhdsGT`: excising a shrinking interval from an integrable
  function does not change the limit of its integral.
* `integral_inv_ellipticDelta_cube`: `∫₀^φ Δ⁻³ dθ` in terms of `E(φ, k)`.

## Implementation notes

DLMF's "`= ∞`" entries are stated as divergence of the norm (or of the real part, for the real
third-kind integrals) along the relevant one-sided limit; DLMF's `lim_{φ→0} F(φ, k)/φ = 1` etc.
are limits along `𝓝[≠] 0`. The third-kind integrals with real `α² > 1` are Cauchy principal
values (DLMF §19.6(i), §19.6(iv)); `c = csc²φ`.

The inverse Gudermannian of DLMF 19.6.8 is `gd⁻¹(φ) = ∫₀^φ sec t dt` (DLMF 4.23.41;
`DLMF.Elementary.inverseGudermannian`), written out here as that integral, and also as
`arsinh(tan φ)`.

## References

* NIST DLMF §19.6.

## Submodules

* `DLMF.EllipticIntegrals.SpecialCases.CompleteAndFirstKinds`.
* `DLMF.EllipticIntegrals.SpecialCases.ThirdKindAndPrincipalValues`.
-/
