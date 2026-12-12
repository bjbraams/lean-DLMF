/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.IncompleteGamma.ExponentialIntegral.RepresentationsAndContinuation
public import DLMF.IncompleteGamma.ExponentialIntegral.RealBoundsAndIntegrals

/-!
# Generalized exponential integral, DLMF §8.19

The generalized exponential integral `E_p(z)`: integral representations, series, the value
at `z = 0`, derivatives, the continued fraction, analytic continuation on the logarithmic
plane, real inequalities and integrals (DLMF §8.19), and the relation to the
complementary error function (DLMF 7.11.3).

## Main definitions

* `genExpIntEOnLog`: `E_p` on the logarithmic plane.
* `genExpIntEExtended`: the extension of `E_p` to `z = 0` for `Re p > 1`.
* `genExpIntL`: the auxiliary integral `L(p)` of DLMF 8.19.27.

## Main results

* `expIntegralE_horizontal_integral`, `expIntegralE_laplace_complex`, `expIntegralE_stieltjes`:
  the integral representations DLMF 8.19.2–8.19.4.
* `genExpIntEExtended_zero`: the value at `z = 0`, DLMF 8.19.6.
* `expIntegralE_nat_finite`, `expIntegralE_nat_hasSum`, `expIntegralE_nat_digamma_series`: the
  integer-order formulas DLMF 8.19.7–8.19.9.
* `expIntegralE_hasSum_noninteger`, `expIntegralE_hasSum_exponential`,
  `expIntegralE_series_integer_limits`: the series DLMF 8.19.10 and 8.19.11 and their limits at
  positive integral `p`.
* `expIntegralE_scaled_derivative`, `expIntegralE_parameter_derivatives`: DLMF 8.19.14 and 8.19.15.
* `expIntegralE_continuedFraction`: the continued fraction DLMF 8.19.17.
* `genExpIntEOnLog_monodromy`, `genExpIntEOnLog_nat_monodromy`,
  `genExpIntEOnLog_nonpos_nat_monodromy`: the continuation formula DLMF 8.19.18;
  `differentiable_genExpIntEOnLog_parameter`, `genExpIntEOnLog_branch_point`: analytic properties.
* `expIntegralE_nat_order_bounds`, `expIntegralE_nat_logconvex`, `expIntegralE_nat_rational_bounds`,
  `expIntegralE_nat_ratio_derivative`: the inequalities DLMF 8.19.19–8.19.22.
* `expIntegralE_tail_integral`, `expIntegralE_nat_laplace`, `expIntegralE_mellin_laplace`,
  `expIntegralE_product_integral`, `genExpIntL_hypergeometric`: the integrals
  DLMF 8.19.23–8.19.27.
* `expIntE1_digamma_series`: the series DLMF 6.6.3.
* `erfc_genExpIntEOnLog_square`: the relation DLMF 7.11.3 with its square-argument
  continuation.

## Implementation notes

The plain function keeps its totalized value at `z = 0`; `genExpIntEExtended` carries the
continuous extension. The formula DLMF 8.19.25 also needs `Re b > 0` for convergence at
zero, which is assumed.

## Submodules

* `DLMF.IncompleteGamma.ExponentialIntegral.RepresentationsAndContinuation`.
* `DLMF.IncompleteGamma.ExponentialIntegral.RealBoundsAndIntegrals`.
-/
