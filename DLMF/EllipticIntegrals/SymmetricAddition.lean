/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.EllipticIntegrals.SymmetricAddition.FirstAndSecondKinds
public import DLMF.EllipticIntegrals.SymmetricAddition.ThirdKindAndDuplication

/-!
# Addition theorems for the symmetric elliptic integrals (DLMF §19.26)

The addition theorems for `R_F`, `R_D`, `R_G`, `R_J` and `R_C` (§19.26(i)), the case `x = 0`
(§19.26(ii)) and the duplication formulas (§19.26(iii)). DLMF's standing assumption
(19.26.i.p1) is that `λ, x, y, z` are positive, except that at most one of `x, y, z` can be `0`
(`CarlsonNonnegDomain`).

## Main definitions

* `CarlsonNonnegDomain`: the standing assumption of §19.26.
* `duplicationLambda`: `λ = √x√y + √y√z + √z√x` (DLMF 19.26.19).

## Main results

* `symmetricEllipticRF_add_symmetricEllipticRF`, `symmetricEllipticRD_add_symmetricEllipticRD`,
  `symmetricEllipticRG_add_symmetricEllipticRG`, `symmetricEllipticRJ_add_symmetricEllipticRJ`: the
  addition theorems (DLMF 19.26.1, 19.26.7–19.26.10).
* `symmetricElliptic_addition_mu_perm`, `symmetricElliptic_addition_sqrt_z`,
  `symmetricElliptic_addition_note`, `symmetricElliptic_addition_mu_iff`,
  `symmetricElliptic_addition_quadratic`: Euler's algebraic relation between `λ` and `μ` (DLMF
  19.26.2–19.26.6).
* `symmetricEllipticRC_add_symmetricEllipticRC`, `symmetricEllipticRC_addition_mu`,
  `symmetricEllipticRC_addition_theta`, `symmetricEllipticRC_addition_pq`,
  `symmetricEllipticRC_addition_eta_sub_xi`: the addition theorem of `R_C` and its equivalent forms
  (DLMF 19.26.11–19.26.15).
* `symmetricEllipticRF_addition_zero`, `symmetricEllipticRC_addition_zero`: the case `x = 0`
  (DLMF 19.26.16, 19.26.17).
* `symmetricEllipticRF_duplication`, `symmetricEllipticRF_duplication_zero`,
  `symmetricEllipticRF_duplication_quarter`: duplication of `R_F` (DLMF 19.26.18).
* `symmetricEllipticRD_duplication`, `symmetricEllipticRG_duplication`,
  `symmetricEllipticRJ_duplication`, `symmetricEllipticRC_duplication`: duplication of `R_D`, `R_G`,
  `R_J`, `R_C` (DLMF 19.26.20–19.26.23, 19.26.25).
* `symmetricEllipticRJ_duplication_alpha_beta`, `symmetricElliptic_duplication_inverse`: DLMF
  19.26.23, 19.26.24.
* `symmetricEllipticRC_sq_eq`, `symmetricEllipticRC_duplication_theta`: DLMF 19.26.26, 19.26.27.

## Implementation notes

* The duplication theorem (19.26.18) holds on the whole slit plane (**stronger than DLMF**;
  `Carlson.carlsonRF_duplication`) and at one zero variable (`Carlson.carlsonRK_duplication`).
  The boundary case `x = 0` of (19.26.26) uses `Carlson.TwoVariable.pi_eq_four_mul_carlsonRC`,
  and the addition theorem with `x = 0` (19.26.16) comes from
  `Carlson.carlsonRF_add_carlsonRF_zero`.
* The `R_D` duplication formula (19.26.20) follows by differentiating `R_F` duplication,
  including the zero-variable boundary. The `R_G` duplication formula (19.26.21) then follows
  from the connection between `R_G`, `R_F` and `R_D` and real square-root identities. The same
  differentiation argument gives `R_D` addition (19.26.7); its `R_G` counterpart (19.26.8)
  follows from the connection formula and the algebraic addition relations.

**Corrections of DLMF's hypotheses** (numerical evidence with mpmath):
* (19.26.13) needs `α, β > 0`: DLMF's conditions `0 < γ² - θ < γ²` for `γ = α, β, σ` do not fix
  the signs, and e.g. `α = -2, β = 3, θ = 3/2` satisfies them while the identity fails (the left
  side depends on `α², β²` only).
* (19.26.27) needs `ℜ x > 0` (as in (19.26.26)); `θ ≠ x², s²` does not suffice: it fails for
  `x = -2, θ = -3`.
* (19.26.14) divides by `x`; we assume `x > 0` (DLMF writes `x ≥ 0`).
* (19.26.9) is stated for `p > 0` (DLMF's standing positivity assumption); it fails for `p < 0`
  with the principal value.

## References

* NIST DLMF §19.26.
* B. C. Carlson, *Special Functions of Applied Mathematics*, 1977, §§9.6–9.7; formalized in
  `lean-codes` (`Carlson.Elliptic.Addition`, `Carlson.Elliptic.ZeroVariable`).
* D. G. Zill and B. C. Carlson, *Symmetric elliptic integrals of the third kind*, Math. Comp. 24
  (1970), §8.

## Submodules

* `DLMF.EllipticIntegrals.SymmetricAddition.FirstAndSecondKinds`.
* `DLMF.EllipticIntegrals.SymmetricAddition.ThirdKindAndDuplication`.
-/
