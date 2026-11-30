/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Lame.Polynomials.DifferentialEquation.PolynomialOperator
public import DLMF.Lame.Polynomials.DifferentialEquation.GreenIdentities

/-!
# Lamé polynomials: differential equations and Green identities

The Chebyshev-series Lamé polynomials of the eight types in DLMF Table 29.12.1
solve Lamé's equation with the eigenvalue normalization of §29.15. The substitution
`s = sn(z, k)` reduces the equation to a polynomial operator and the common
three-term coefficient recurrence. For real modulus `0 < k < 1`, regularity on the
integration paths and reflection signs yield the Green identities of §29.14.

## Main results

* `lamePolynomialE_isLameSolutionOn`: the defining differential equation.
* `exists_lameSnOperator_eq_zero`: its polynomial form.
* `isJacobiRegular_ofReal`, `isJacobiRegular_K_add_I_mul`: regular integration paths.
* `lameInner_lameProduct_eq`: the separated inner product.
* `lamePolynomialE_wronskian_eq_zero_of_reflection`: the endpoint Wronskian identity.
-/
