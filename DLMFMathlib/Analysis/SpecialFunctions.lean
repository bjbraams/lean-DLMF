/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMFMathlib.Analysis.SpecialFunctions.ArithmeticGeometricMeanGap
public import DLMFMathlib.Analysis.SpecialFunctions.ChebyshevSeries
public import DLMFMathlib.Analysis.SpecialFunctions.ChebyshevSeriesDecay
public import DLMFMathlib.Analysis.SpecialFunctions.Complex.Arctan
public import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
public import DLMFMathlib.Analysis.SpecialFunctions.Complex.LogBoundary
public import DLMFMathlib.Analysis.SpecialFunctions.Elliptic.LatticeContinuity
public import DLMFMathlib.Analysis.SpecialFunctions.Exp.Characters
public import DLMFMathlib.Analysis.SpecialFunctions.Exp.RatioMonotonicity
public import DLMFMathlib.Analysis.SpecialFunctions.ExponentialSeries
public import DLMFMathlib.Analysis.SpecialFunctions.Gamma.BetaHalfLine
public import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Bounds
public import DLMFMathlib.Analysis.SpecialFunctions.Gamma.LipschitzSummation
public import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
public import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
public import DLMFMathlib.Analysis.SpecialFunctions.Integrals.ReciprocalExponential
public import DLMFMathlib.Analysis.SpecialFunctions.Log.Lipschitz
public import DLMFMathlib.Analysis.SpecialFunctions.Log.Ray
public import DLMFMathlib.Analysis.SpecialFunctions.Pow.ComplexReal
public import DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay
public import DLMFMathlib.Analysis.SpecialFunctions.Pow.Logarithmic
public import DLMFMathlib.Analysis.SpecialFunctions.Pow.QuadraticCoefficientPositivity
public import DLMFMathlib.Analysis.SpecialFunctions.Pow.RightHalfPlane
public import DLMFMathlib.Analysis.SpecialFunctions.RamanujanUniqueness
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.BoseEinstein
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.BoseEinsteinWeighted
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexKernels
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexValues
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.CosSqChainRule
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.HyperbolicRatio
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.IntegerSinePolynomial
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LandenAmplitude
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LatticeExpansions
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LinearBounds
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.OneSubCosIntegral
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.PartialFractions
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Turan
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Vietoris

/-!
# Special functions: elementary and Gamma-function supplements

Umbrella module of `DLMFMathlib/Analysis/SpecialFunctions/`.

* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexKernels`: continuity and positive norm
  bounds for complex sine kernels.
* `DLMFMathlib.Analysis.SpecialFunctions.Complex.Arctan`: analyticity of the principal
  complex arctangent on its logarithmic slit domain, including the real axis.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.CosSqChainRule`: first and second derivatives
  through the squared cosine.
* `DLMFMathlib.Analysis.SpecialFunctions.Elliptic.LatticeContinuity`: vanishing of continuous
  functions off a period lattice.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LatticeExpansions`:
  normal lattice expansions of sine and cotangent.
* `DLMFMathlib.Analysis.SpecialFunctions.ArithmeticGeometricMeanGap`:
  quadratic arithmetic–geometric mean gaps.
* `DLMFMathlib.Analysis.SpecialFunctions.Exp.RatioMonotonicity`: monotonicity of exponential divided
  differences.
* `DLMFMathlib.Analysis.SpecialFunctions.Gamma.LipschitzSummation`: Lipschitz summation for shifted
  complex powers.
* `DLMFMathlib.Analysis.SpecialFunctions.Exp.Characters`: classification of exponential and power
  characters.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Vietoris`: finite and infinite Vietoris
  inequalities.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.IntegerSinePolynomial`: integer sine
  polynomial expansion.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`:
  real analyticity and smoothness of sinc at its removable value.
* `DLMFMathlib.Analysis.SpecialFunctions.Log.Lipschitz`: logarithmic perturbation bounds.
* `DLMFMathlib.Analysis.SpecialFunctions.Log.Ray`: integrability and endpoint limits of
  logarithmic monomials along complex rays.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LinearBounds`: linear sine bounds.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LandenAmplitude`: elementary
  trigonometric identities for the descending Landen amplitude.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.BoseEinsteinWeighted`: exponentially
  weighted Bose–Einstein integrability.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.BoseEinstein`: the partial fractions
  and sine transform of the Bose–Einstein kernel.
* `DLMFMathlib.Analysis.SpecialFunctions.Pow.RightHalfPlane`: principal powers of `a ± ix`.
* `DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay`: norm and product bounds for decaying powers.
* `DLMFMathlib.Analysis.SpecialFunctions.ChebyshevSeries`:
  complex Chebyshev series of entire functions.
* `DLMFMathlib.Analysis.SpecialFunctions.ChebyshevSeriesDecay`: `O(1/n²)` decay and
  summability of Chebyshev coefficients of functions with bounded derivative.
* `DLMFMathlib.Analysis.SpecialFunctions.Complex.LogBoundary`:
  natural convergence of the complex logarithm series on its closed disk.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.PartialFractions`:
  partial fractions for tan, csc and sec.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.OneSubCosIntegral`: `∫ (1 - cos x)/x² = π`.
* `DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog`:
  arguments, logarithms and the slit plane.
* `DLMFMathlib.Analysis.SpecialFunctions.Gamma.BetaHalfLine`: the complex second beta integral.
* `DLMFMathlib.Analysis.SpecialFunctions.Gamma.Bounds`: bounds for `1/Γ(a + n)`.
* `DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values`:
  values and basic identities of the complex Gamma function.
* `DLMFMathlib.Analysis.SpecialFunctions.ExponentialSeries`: weighted exponential-series tails.
* `DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra`:
  elementary improper integrals on `(0, ∞)`.
* `DLMFMathlib.Analysis.SpecialFunctions.Pow.ComplexReal`:
  complex powers of positive reals.
* `DLMFMathlib.Analysis.SpecialFunctions.Pow.Logarithmic`: principal powers and half-power
  normalizations on the full principal logarithmic strip, including zero real factors.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`:
  elementary exponential bounds for trigonometric and hyperbolic functions.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.HyperbolicRatio`: strict
  hyperbolic-cosine ratio monotonicity below and above unit frequency.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexValues`:
  special values and identities of the complex trigonometric functions.
* `DLMFMathlib.Analysis.SpecialFunctions.Integrals.ReciprocalExponential`:
  A reciprocal-exponential half-line integral.
* `DLMFMathlib.Analysis.SpecialFunctions.Pow.QuadraticCoefficientPositivity`:
  Positive coefficients of a product of real binomial powers.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Turan`:
  Turán's strict sine-transform positivity criterion.
* `DLMFMathlib.Analysis.SpecialFunctions.RamanujanUniqueness`:
  Carlson uniqueness for Hardy's Ramanujan class.
-/
