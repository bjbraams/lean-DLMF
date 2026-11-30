/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.EllipticIntegrals.SymmetricRelations.LegendreAndBulirsch
public import DLMF.EllipticIntegrals.SymmetricRelations.SpecialFunctionConnections

/-!
# Symmetric elliptic integral relations

Legendre's and Bulirsch's integrals as symmetric integrals and conversely (§19.25(i)–(iii)),
and the symmetric integrals in terms of Jacobian elliptic functions (§19.25(v)), Weierstrass
elliptic functions (§19.25(vi)) and the Gauss hypergeometric function (§19.25(vii)).
§19.25(iv) is a pointer to §20.9(i) (19.25.iv.p1) with no formula.

## Main definitions

* `jacobiLetterNumerator`: the Glaisher numerator `p(u, k)` for `p ∈ {s, c, d, n}`.
* `jacobiSquareDifference`: `Δ(p, q) = ps²(u, k) - qs²(u, k)` (DLMF 19.25.28).
* `weierstrassSigmaAtIndex`: the functions `σ_j(z)` (DLMF 19.25.41).

## Main results

* `completeEllipticK_eq_symmetricEllipticRF`, `completeEllipticK_eq_symmetricEllipticRF'`,
  `completeEllipticK_ofReal_eq_symmetricEllipticRF`, `completeEllipticE_eq_symmetricElliptic`: the
  complete integrals `K`, `E` (DLMF 19.25.1).
* `completeEllipticPi_sub_completeEllipticK`, `completeEllipticPi_eq_symmetricEllipticR`,
  `completeEllipticPi_pv_eq`: `Π(α², k)` (DLMF 19.25.2–19.25.4).
* `incompleteEllipticF_eq_symmetricEllipticRF`, `incompleteEllipticF_eq_symmetricEllipticRF'`:
  `F(φ, k) = R_F(c - 1, c - k², c)`, `c = csc² φ` (DLMF 19.25.5, 19.25.17, 19.25.18).
* `incompleteEllipticE_eq_symmetricEllipticRG`, `incompleteEllipticE_eq_symmetricEllipticR`,
  `incompleteEllipticE_eq_symmetricEllipticRF_sub_symmetricEllipticRD`,
  `incompleteEllipticE_eq_symmetricEllipticRD_second`,
  `incompleteEllipticE_eq_symmetricEllipticRD_third`: `E(φ, k)` (DLMF 19.25.7–19.25.11).
* `hasDerivAt_incompleteEllipticF_symmetricEllipticRD`,
  `hasDerivAt_incompleteEllipticE_symmetricEllipticRD`: DLMF 19.25.6, 19.25.12.
* `incompleteEllipticD_eq_symmetricEllipticRD`, `incompleteEllipticD_eq_symmetricEllipticRD'`,
  `incompleteEllipticPi_sub_incompleteEllipticF`, `incompleteEllipticPi_eq_symmetricEllipticR`,
  `incompleteEllipticPi_pv_eq`: DLMF 19.25.13–19.25.16.
* `bulirschCel_eq_symmetricElliptic`, `bulirschEl1_eq_symmetricEllipticRF`,
  `bulirschEl2_eq_symmetricElliptic`, `bulirschEl3_eq_symmetricElliptic`: Bulirsch's integrals (DLMF
  19.25.19–19.25.22).
* `sqrt_mul_symmetricEllipticRF_eq_incompleteEllipticF`,
  `sqrt_mul_symmetricEllipticRF_eq_incompleteEllipticF'`,
  `symmetricEllipticRD_eq_incompleteElliptic`, `symmetricEllipticRJ_eq_incompleteElliptic`,
  `symmetricEllipticRG_eq_incompleteElliptic`: symmetric integrals as Legendre integrals
  (DLMF 19.25.23–19.25.27).
* `jacobiSquareDifference_swap`, `jacobiSquareDifference_values`,
  `jacobiAmOfParameter_eq_symmetricEllipticRC`,
  `jacobiAmOfParameter_eq_symmetricEllipticRC'`, `eq_symmetricEllipticRF_jacobi`: Jacobian elliptic
  functions (DLMF 19.25.28–19.25.31); the inverse functions (DLMF 19.25.32–19.25.34) are in
  `DLMF.EllipticIntegrals.SymmetricInverseJacobi`.
* `weierstrassP_symmetricEllipticRF`, `weierstrassZeta_symmetricEllipticRG`,
  `halfPeriod_eq_symmetricEllipticRF`, `eq_weierstrassSigma_mul_symmetricEllipticRF`: Weierstrass
  functions (DLMF 19.25.35–19.25.40).
* `ordinaryHypergeometric_eq_symmetricEllipticR`,
  `symmetricEllipticR_two_eq_ordinaryHypergeometric`: the Gauss hypergeometric function (DLMF
  19.25.42, 19.25.43).
* `symmetricEllipticRF_zero_one_two`, `integral_sq_div_sqrt_one_sub_pow_four`,
  `symmetricEllipticRF_mul_symmetricEllipticRD_lemniscate`: the lemniscate constants (DLMF 19.20.2,
  19.20.22) and their product (DLMF 19.21.1 at `z = 1`).

## Implementation notes

Legendre's integrals are the complex `DLMF.EllipticIntegrals.incompleteEllipticF` etc. of
`DLMF.EllipticIntegrals.Legendre` (segment path from `0` to `φ`, principal powers, a Cauchy
principal value for `Π`), and `K(k)` is `DLMF.EllipticIntegrals.completeEllipticK`. Jacobian
functions are the project's real `DLMF.Elliptic.Real.jacobiSnOfParameter` etc. (parameter `m = k²`)
and the inverse functions of `DLMF.JacobiElliptic.Inverse`; Weierstrass functions are those of
`DLMF.Weierstrass` on the lattice of `H : HalfPeriods`; `₂F₁` is Mathlib's
`ordinaryHypergeometric` (the Gauss series, `|z| < 1`). In §19.25(i) `c = csc² φ`; in
§19.25(ii) `r = 1/x²`.

**Domains and corrections** (numerical evidence with mpmath):
* §19.25(i) is stated for **real** `φ ∈ (0, π/2]` and complex `k` with `1 - k² sin² φ` off
  `(-∞, 0]`. DLMF allows `0 ≤ ℜ φ ≤ π/2`; with Legendre's integral along the segment `[0, φ]`
  and principal branches, (19.25.5) and (19.25.7) fail when both `φ` and `k` are nonreal
  (e.g. `φ = 0.771 + 0.492i`, `k = -1.32 + 0.604i`), although they hold for real `φ` and for
  real `k² < 1`.
* (19.25.30)–(19.25.31): DLMF's condition `cs²(u, k) ≥ 0` holds for all real `u` but the
  formulas fail for `K < u < 2K` (the right sides are symmetric under `u ↦ 2K - u`); they are
  stated for `0 < u ≤ K`.
* (19.25.32)–(19.25.34): DLMF's conditions on `x²` allow negative `x`, where the formulas fail
  for `arccs`, `arccd`, `arccn` (the right sides are even in `x`); they are stated for `x ≥ 0`.
* (19.25.25) divides by `k²`; we assume `y < z` (so `k ≠ 0`).
* (19.25.38)–(19.25.40) assume the arguments of `R_F`, `R_G` lie in `ℂ \ (-∞, 0]` (DLMF uses
  its conventions on the cut implicitly).

## References

* NIST DLMF §19.25.
* B. C. Carlson, *Special Functions of Applied Mathematics*, 1977, (9.2-11), (9.2-14), (9.3-2);
  formalized in `lean-codes` (`Carlson.Real.incEllIntFk_eq`, `Carlson.Real.compEllIntKk_eq`).
-/
