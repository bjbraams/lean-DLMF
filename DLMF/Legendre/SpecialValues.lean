/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Legendre.SpecialValues.IntegerDegrees
public import DLMF.Legendre.SpecialValues.HalfOrders
public import DLMF.Legendre.SpecialValues.EllipticValues

/-!
# Special values of Ferrers and associated Legendre functions

This umbrella collects DLMF §14.5: values at zero, small integer degrees,
half-odd-integer orders, the case `μ = -ν`, and degrees `±1/2` in terms of complete
elliptic integrals. Ferrers arguments lie in `(-1, 1)`; associated functions use the
principal slit-plane branches. Real complete elliptic integrals take the parameter
`m = k²`.

## Main results

* `ferrersP_apply_zero`, `ferrersQ_apply_zero`: zero-argument values.
* `ferrersP_degree_2`, `olverQ_degree_2`: integer-degree formulas.
* `ferrersP_one_half_cos`, `associatedP_one_half_cosh`: half-order formulas.
* `ferrersP_negative_degree_order`: equal and opposite degree and order.
* `ferrersP_half_cos_eq_completeElliptic` through `olverQ_neg_half_cosh_eq_completeElliptic`:
  complete elliptic integral forms.
-/
