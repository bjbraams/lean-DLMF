/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMFMathlib.Analysis.Asymptotics.AnalyticPairComposition
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
public import DLMFMathlib.Analysis.Asymptotics.BinomialPowerSeries
public import DLMFMathlib.Analysis.Asymptotics.CoefficientLimits
public import DLMFMathlib.Analysis.Asymptotics.CofinalRemainders
public import DLMFMathlib.Analysis.Asymptotics.CompatibleProductScale
public import DLMFMathlib.Analysis.Asymptotics.ComplexPowerSeries
public import DLMFMathlib.Analysis.Asymptotics.ConvergentInversePowerSeries
public import DLMFMathlib.Analysis.Asymptotics.ElementaryLaplaceRemainders
public import DLMFMathlib.Analysis.Asymptotics.ElementaryPowerSeries
public import DLMFMathlib.Analysis.Asymptotics.EndpointLaplaceSeries
public import DLMFMathlib.Analysis.Asymptotics.EulerConditional
public import DLMFMathlib.Analysis.Asymptotics.EulerTransformation
public import DLMFMathlib.Analysis.Asymptotics.ExactRemainders
public import DLMFMathlib.Analysis.Asymptotics.ExponentialGrowth
public import DLMFMathlib.Analysis.Asymptotics.ExponentialMajorant
public import DLMFMathlib.Analysis.Asymptotics.ExponentialPowerSeries
public import DLMFMathlib.Analysis.Asymptotics.FactorialPowerSum
public import DLMFMathlib.Analysis.Asymptotics.FourierEndpointIntegrableDerivative
public import DLMFMathlib.Analysis.Asymptotics.FractionalLogWatson
public import DLMFMathlib.Analysis.Asymptotics.GaussianErfcExpansion
public import DLMFMathlib.Analysis.Asymptotics.HalfLineBoundedness
public import DLMFMathlib.Analysis.Asymptotics.IntegralComparison
public import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
public import DLMFMathlib.Analysis.Asymptotics.IntegralPowerSeries
public import DLMFMathlib.Analysis.Asymptotics.Isometry
public import DLMFMathlib.Analysis.Asymptotics.LaplaceAbsoluteMajorants
public import DLMFMathlib.Analysis.Asymptotics.LaplaceAnalyticMinimum
public import DLMFMathlib.Analysis.Asymptotics.LaplaceCoefficients
public import DLMFMathlib.Analysis.Asymptotics.LaplaceMinimum
public import DLMFMathlib.Analysis.Asymptotics.LaplaceReversion
public import DLMFMathlib.Analysis.Asymptotics.LaplaceSaddle
public import DLMFMathlib.Analysis.Asymptotics.LiftedWatson
public import DLMFMathlib.Analysis.Asymptotics.LipschitzComposition
public import DLMFMathlib.Analysis.Asymptotics.LogSingularKernel
public import DLMFMathlib.Analysis.Asymptotics.McMahonCoefficients
public import DLMFMathlib.Analysis.Asymptotics.MonotoneDerivative
public import DLMFMathlib.Analysis.Asymptotics.MorseStationaryPhase
public import DLMFMathlib.Analysis.Asymptotics.NonDifferentiableExpansion
public import DLMFMathlib.Analysis.Asymptotics.NonstationaryPhaseEndpoints
public import DLMFMathlib.Analysis.Asymptotics.OscillatoryConvolution
public import DLMFMathlib.Analysis.Asymptotics.OscillatoryPowerSums
public import DLMFMathlib.Analysis.Asymptotics.PeriodicLogAverage
public import DLMFMathlib.Analysis.Asymptotics.PerturbedLaplace
public import DLMFMathlib.Analysis.Asymptotics.PowerGrowthCounterexamples
public import DLMFMathlib.Analysis.Asymptotics.PowerSums
public import DLMFMathlib.Analysis.Asymptotics.PowerTailRemainder
public import DLMFMathlib.Analysis.Asymptotics.PrescribedSeries
public import DLMFMathlib.Analysis.Asymptotics.PrimitiveExpansion
public import DLMFMathlib.Analysis.Asymptotics.QuadraticStationaryPhase
public import DLMFMathlib.Analysis.Asymptotics.RamifiedDensityWeights
public import DLMFMathlib.Analysis.Asymptotics.RamifiedPowerSeries
public import DLMFMathlib.Analysis.Asymptotics.RealInverseError
public import DLMFMathlib.Analysis.Asymptotics.SingularFourierRemainders
public import DLMFMathlib.Analysis.Asymptotics.SparsePowerSeries
public import DLMFMathlib.Analysis.Asymptotics.StationaryEndpointLeading
public import DLMFMathlib.Analysis.Asymptotics.StationaryPhase
public import DLMFMathlib.Analysis.Asymptotics.StieltjesPowerRemainders
public import DLMFMathlib.Analysis.Asymptotics.StieltjesRemainder
public import DLMFMathlib.Analysis.Asymptotics.UniformInversePowers
public import DLMFMathlib.Analysis.Asymptotics.Watson
public import DLMFMathlib.Analysis.Asymptotics.WatsonComplexKernel
public import DLMFMathlib.Analysis.Asymptotics.WatsonComplexLog
public import DLMFMathlib.Analysis.Asymptotics.WatsonConditional
public import DLMFMathlib.Analysis.Asymptotics.WatsonGaussian
public import DLMFMathlib.Analysis.Asymptotics.WatsonGaussianSector
public import DLMFMathlib.Analysis.Asymptotics.WatsonHankel
public import DLMFMathlib.Analysis.Asymptotics.WatsonKernel
public import DLMFMathlib.Analysis.Asymptotics.WatsonLog
public import DLMFMathlib.Analysis.Asymptotics.WatsonLogarithmicOrdinary
public import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector

/-!
# Asymptotic expansions: Watson, Laplace and stationary-phase methods

Umbrella module of `DLMFMathlib/Analysis/Asymptotics/`.

* `DLMFMathlib.Analysis.Asymptotics.NonDifferentiableExpansion`:
  an asymptotic expansion whose derivative has no termwise limit.
* `DLMFMathlib.Analysis.Asymptotics.LiftedWatson`:
  Watson expansions on logarithmic sector unions.
* `DLMFMathlib.Analysis.Asymptotics.FactorialPowerSum`: entire factorial-denominator power sums and
  their asymptotics.
* `DLMFMathlib.Analysis.Asymptotics.PerturbedLaplace`: uniform Laplace estimates with a perturbing
  phase.
* `DLMFMathlib.Analysis.Asymptotics.EulerTransformation`: Euler sequence transformations and
  acceleration.
* `DLMFMathlib.Analysis.Asymptotics.ConvergentInversePowerSeries`:
  asymptotic expansions from convergent, geometrically bounded inverse-power series.
* `DLMFMathlib.Analysis.Asymptotics.WatsonHankel`: Watson expansions on Hankel loops.
* `DLMFMathlib.Analysis.Asymptotics.WatsonConditional`: Watson expansions with conditional tails.
* `DLMFMathlib.Analysis.Asymptotics.MonotoneDerivative`: differentiation under monotonicity.
* `DLMFMathlib.Analysis.Asymptotics.QuadraticStationaryPhase`: book-sourced supporting mathematical
  statements.
* `DLMFMathlib.Analysis.Asymptotics.SparsePowerSeries`:
  tail bounds for power series with sparse exponents.
* `DLMFMathlib.Analysis.Asymptotics.PeriodicLogAverage`:
  logarithmic averages of integrable periodic functions with bounded error.
* `DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion`: Poincaré asymptotic expansions.
* `DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion`: formal-series algebra, analytic
  composition and inversion of asymptotic power series.
* `DLMFMathlib.Analysis.Asymptotics.CoefficientLimits`: normalized limits recovering vector
  asymptotic coefficients from adjacent scale comparisons.
* `DLMFMathlib.Analysis.Asymptotics.HalfLineBoundedness`:
  Global bounds from continuity, a finite left limit and eventual right boundedness.
* `DLMFMathlib.Analysis.Asymptotics.CofinalRemainders`: reconstruction of full asymptotic
  power series from bounds at arbitrarily large truncation orders.
* `DLMFMathlib.Analysis.Asymptotics.ExponentialPowerSeries`: exponentiation of asymptotic
  power series over complete normed fields with a positive analytic exponential radius.
* `DLMFMathlib.Analysis.Asymptotics.ComplexPowerSeries`: powers, logarithms and branches of
  asymptotic power series with complex coefficients.
* `DLMFMathlib.Analysis.Asymptotics.ElementaryPowerSeries`: elementary asymptotic series.
* `DLMFMathlib.Analysis.Asymptotics.ExponentialGrowth`: exponential bounds for primitives.
* `DLMFMathlib.Analysis.Asymptotics.IntegralComparison`:
  integral comparisons for asymptotics.
* `DLMFMathlib.Analysis.Asymptotics.Isometry`: equivalence under isometries and real casts.
* `DLMFMathlib.Analysis.Asymptotics.IntegralPowerSeries`: termwise tail integration of
  asymptotic inverse power series.
* `DLMFMathlib.Analysis.Asymptotics.LaplaceSaddle`: all-orders Laplace expansions at an interior
  quadratic saddle through an analytic substitution (two-sided Gaussian form).
* `DLMFMathlib.Analysis.Asymptotics.PowerSums`: integral-comparison bounds for real power sums.
* `DLMFMathlib.Analysis.Asymptotics.StationaryPhase`: oscillatory integrals with a cubic stationary
  point at an endpoint.
* `DLMFMathlib.Analysis.Asymptotics.StieltjesRemainder`:
  remainders of Stieltjes transforms.
* `DLMFMathlib.Analysis.Asymptotics.GaussianErfcExpansion`:
  Uniform Gaussian tail and whole-mass expansions.
* `DLMFMathlib.Analysis.Asymptotics.UniformInversePowers`:
  Division of uniform inverse-power expansions with variable coefficients.
* `DLMFMathlib.Analysis.Asymptotics.Watson`: Watson's lemma for Laplace transforms.
* `DLMFMathlib.Analysis.Asymptotics.WatsonKernel`: Watson estimates for rapidly decreasing kernels.
* `DLMFMathlib.Analysis.Asymptotics.WatsonLog`: logarithmic moments and Watson remainder bounds.
* `DLMFMathlib.Analysis.Asymptotics.WatsonComplexLog`: logarithmic Gamma moments for complex
  exponents in Watson's lemma.
* `DLMFMathlib.Analysis.Asymptotics.WatsonComplexKernel`: general-kernel Watson expansions with
  complex exponent sequences and Mellin-moment coefficients.
* `DLMFMathlib.Analysis.Asymptotics.WatsonGaussian`: complex-power Gaussian Watson expansions.
* `DLMFMathlib.Analysis.Asymptotics.WatsonGaussianSector`: symmetric Gaussian expansions
  with complex Banach-valued analytic amplitudes throughout closed right sectors.
* `DLMFMathlib.Analysis.Asymptotics.WatsonRotated`: rotation of Laplace rays, Watson's lemma along
  rotated rays, and gluing of asymptotic expansions on overlapping sectors.
* `DLMFMathlib.Analysis.Asymptotics.BinomialPowerSeries`:
  binomial powers of asymptotic power series.
* `DLMFMathlib.Analysis.Asymptotics.RamifiedPowerSeries`:
  normalization of asymptotic expansions with fractional leading powers.
* `DLMFMathlib.Analysis.Asymptotics.LaplaceCoefficients`:
  formal weighted coefficients for Laplace reversion.
* `DLMFMathlib.Analysis.Asymptotics.LaplaceReversion`:
  weighted asymptotic expansions in a ramified phase coordinate.
* `DLMFMathlib.Analysis.Asymptotics.RamifiedDensityWeights`:
  real-power cancellation in a positive ramified phase coordinate.
* `DLMFMathlib.Analysis.Asymptotics.FractionalLogWatson`:
  Fractional logarithmic Watson scales.
* `DLMFMathlib.Analysis.Asymptotics.OscillatoryPowerSums`:
  Complete asymptotic expansions of oscillatory power sums.
* `DLMFMathlib.Analysis.Asymptotics.OscillatoryConvolution`:
  Two boundary waves for Cauchy products with absolutely summable coefficient errors.
* `DLMFMathlib.Analysis.Asymptotics.WatsonLogarithmicOrdinary`:
  Ordinary logarithmically weighted Watson expansions.
* `DLMFMathlib.Analysis.Asymptotics.LogSingularKernel`:
  Watson kernels with a logarithmic singularity at zero.
* `DLMFMathlib.Analysis.Asymptotics.ElementaryLaplaceRemainders`:
  Exact elementary Laplace remainders.
* `DLMFMathlib.Analysis.Asymptotics.PowerGrowthCounterexamples`:
  Complex-power growth and an exponential counterexample.
* `DLMFMathlib.Analysis.Asymptotics.RealInverseError`:
  Quantitative error in an asymptotic real inverse.
* `DLMFMathlib.Analysis.Asymptotics.CompatibleProductScale`:
  Products on compatible asymptotic scales.
* `DLMFMathlib.Analysis.Asymptotics.IntegralMajorants`:
  Integral power majorants at infinity.
* `DLMFMathlib.Analysis.Asymptotics.McMahonCoefficients`:
  Fourth McMahon reversion coefficient.
* `DLMFMathlib.Analysis.Asymptotics.PrescribedSeries`:
  Prescribed asymptotic sums on arbitrary regions and logarithmic sectors.
* `DLMFMathlib.Analysis.Asymptotics.PrimitiveExpansion`:
  Integrated inverse-power expansions with their integration constant.
* `DLMFMathlib.Analysis.Asymptotics.EndpointLaplaceSeries`:
  Endpoint Laplace expansions with complex amplitude exponent.
* `DLMFMathlib.Analysis.Asymptotics.LaplaceAbsoluteMajorants`:
  Explicit Laplace remainder majorants.
* `DLMFMathlib.Analysis.Asymptotics.LaplaceMinimum`:
  Laplace asymptotics at finitely many separated quadratic minima.
* `DLMFMathlib.Analysis.Asymptotics.LaplaceAnalyticMinimum`: full Laplace expansions at
  isolated analytic minima, from quadratic charts and exponential phase-gap bounds.
* `DLMFMathlib.Analysis.Asymptotics.SingularFourierRemainders`:
  Singular Fourier remainders and weak endpoint expansions.
* `DLMFMathlib.Analysis.Asymptotics.EulerConditional`:
  Ordinary and Abel boundary forms of Euler transformation.
* `DLMFMathlib.Analysis.Asymptotics.ExactRemainders`:
  Exact converging factors and limits of finite-argument inference.
* `DLMFMathlib.Analysis.Asymptotics.FourierEndpointIntegrableDerivative`:
  Fourier endpoint expansions with an integrable highest derivative.
* `DLMFMathlib.Analysis.Asymptotics.MorseStationaryPhase`:
  All-order smooth stationary phase in a Morse coordinate.
* `DLMFMathlib.Analysis.Asymptotics.NonstationaryPhaseEndpoints`:
  Nonstationary nonlinear phase with piecewise smooth data.
* `DLMFMathlib.Analysis.Asymptotics.StationaryEndpointLeading`:
  Leading stationary-endpoint asymptotic with finite variation tails.
* `DLMFMathlib.Analysis.Asymptotics.ExponentialMajorant`:
  Uniform inverse-parameter and vanishing exponential majorants.
* `DLMFMathlib.Analysis.Asymptotics.WatsonSector`:
  Watson's lemma in a sector.
* `DLMFMathlib.Analysis.Asymptotics.LipschitzComposition`:
  Lipschitz transfer of asymptotic errors.
* `DLMFMathlib.Analysis.Asymptotics.PowerTailRemainder`:
  Strict first-omitted-term bounds for real power tails.
-/
