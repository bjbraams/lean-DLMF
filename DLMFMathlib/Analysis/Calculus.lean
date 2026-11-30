/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMFMathlib.Analysis.Calculus.CanonicalOperators
public import DLMFMathlib.Analysis.Calculus.DSlope
public import DLMFMathlib.Analysis.Calculus.Deriv.Appell
public import DLMFMathlib.Analysis.Calculus.Deriv.CompCurve
public import DLMFMathlib.Analysis.Calculus.Deriv.InjOn
public import DLMFMathlib.Analysis.Calculus.Deriv.MulComp
public import DLMFMathlib.Analysis.Calculus.Deriv.Parity
public import DLMFMathlib.Analysis.Calculus.Deriv.Polar
public import DLMFMathlib.Analysis.Calculus.Deriv.Prod
public import DLMFMathlib.Analysis.Calculus.Deriv.Sign
public import DLMFMathlib.Analysis.Calculus.Deriv.SignPropagation
public import DLMFMathlib.Analysis.Calculus.DifferentialOperators
public import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
public import DLMFMathlib.Analysis.Calculus.IntegrableDerivatives
public import DLMFMathlib.Analysis.Calculus.InverseSeries
public import DLMFMathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import DLMFMathlib.Analysis.Calculus.IteratedDeriv.IdMul
public import DLMFMathlib.Analysis.Calculus.LHopitalInfinity
public import DLMFMathlib.Analysis.Calculus.MonotoneDerivativeChain
public import DLMFMathlib.Analysis.Calculus.Noether
public import DLMFMathlib.Analysis.Calculus.OrthogonalCoordinates
public import DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral
public import DLMFMathlib.Analysis.Calculus.PolynomialQuotient
public import DLMFMathlib.Analysis.Calculus.ProlateCoordinates
public import DLMFMathlib.Analysis.Calculus.SecondDerivative
public import DLMFMathlib.Analysis.Calculus.SecondDerivativeTest
public import DLMFMathlib.Analysis.Calculus.SeparationCoordinates
public import DLMFMathlib.Analysis.Calculus.TaylorRemainder
public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive

/-!
# Calculus: derivatives, primitives and inverse series

Umbrella module of `DLMFMathlib/Analysis/Calculus/`.

* `DLMFMathlib.Analysis.Calculus.SecondDerivative`: second derivatives of scalar-rescaled
  compositions, with normed-vector targets.
* `DLMFMathlib.Analysis.Calculus.MonotoneDerivativeChain`: signs, absolute integrability,
  and zero-jet uniqueness for decaying monotone derivative chains.
* `DLMFMathlib.Analysis.Calculus.DSlope`: all central derivatives of analytic divided
  differences over any nontrivially normed field, with complete normed vector-space values.
* `DLMFMathlib.Analysis.Calculus.PolynomialQuotient`: polynomial numerators for derivatives
  of quotients with polynomial power denominators over nontrivially normed fields.
* `DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive`:
  weighted ray primitives, differentiability and analytic regularity.
* `DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral`: the vector-valued FTC and
  real/complex chain rule along piecewise continuously differentiable curves.
* `DLMFMathlib.Analysis.Calculus.ProlateCoordinates`:
  prolate spheroidal charts and Laplacian.
* `DLMFMathlib.Analysis.Calculus.SeparationCoordinates`: explicit coordinate charts and their
  Laplacians.
* `DLMFMathlib.Analysis.Calculus.Noether`: the conserved first integral of a configuration symmetry.
* `DLMFMathlib.Analysis.Calculus.CanonicalOperators`: canonical differential-operator commutators.
* `DLMFMathlib.Analysis.Calculus.OrthogonalCoordinates`: Laplacians in orthogonal coordinates.
* `DLMFMathlib.Analysis.Calculus.DifferentialOperators`:
  weighted first-order differential operators.
* `DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt`:
  square roots at double zeros and Airy-type turning-point coordinates.
* `DLMFMathlib.Analysis.Calculus.InverseSeries`:
  truncated expansions of inverse and algebraic functions.
* `DLMFMathlib.Analysis.Calculus.LHopitalInfinity`:
  l'Hôpital's rule with an unbounded denominator.
* `DLMFMathlib.Analysis.Calculus.TaylorRemainder`: norm bounds for multivariable Taylor remainders.
* `DLMFMathlib.Analysis.Calculus.SecondDerivativeTest`: quadratic Peano remainders and
  minimum tests.
* `DLMFMathlib.Analysis.Calculus.Deriv.MulComp`: first and second derivatives of `P · F(u) · G(v)`.
* `DLMFMathlib.Analysis.Calculus.Deriv.Appell`: finite antiderivatives from Appell families.
* `DLMFMathlib.Analysis.Calculus.IntegrableDerivatives`: integrability of an intermediate
  derivative from the value and second derivative.
* `DLMFMathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno`: finite Taylor data and the
  multiplicity form of Faà di Bruno's formula over characteristic-zero normed fields.
* `DLMFMathlib.Analysis.Calculus.IteratedDeriv.IdMul`: Leibniz’s rule with the identity factor.
* `DLMFMathlib.Analysis.Calculus.Deriv.CompCurve`: derivatives of compositions with curves and
  of functions of three complex variables along a curve.
* `DLMFMathlib.Analysis.Calculus.Deriv.Prod`: coordinate derivatives on a product.
* `DLMFMathlib.Analysis.Calculus.Deriv.Polar`: second derivatives in polar coordinates.
* `DLMFMathlib.Analysis.Calculus.Deriv.InjOn`: injectivity of real functions with nonvanishing
  derivative (Rolle) and images of open intervals under continuous strictly monotone functions.
* `DLMFMathlib.Analysis.Calculus.Deriv.Parity`: a function even near zero has derivative zero there.
* `DLMFMathlib.Analysis.Calculus.Deriv.Sign`:
  signs of real functions near zeros, and two derivatives.
* `DLMFMathlib.Analysis.Calculus.Deriv.SignPropagation`: propagation of positivity on an interval.
-/
