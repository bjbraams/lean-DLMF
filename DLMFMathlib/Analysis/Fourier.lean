/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMFMathlib.Analysis.Fourier.AbelAntiderivative
public import DLMFMathlib.Analysis.Fourier.AddCircle
public import DLMFMathlib.Analysis.Fourier.AlternatingGaussianPoisson
public import DLMFMathlib.Analysis.Fourier.BoundedVariationPeriodization
public import DLMFMathlib.Analysis.Fourier.CosineKernelConvergence
public import DLMFMathlib.Analysis.Fourier.CosinePartialSumKernel
public import DLMFMathlib.Analysis.Fourier.DirichletJordan
public import DLMFMathlib.Analysis.Fourier.DirichletKernel
public import DLMFMathlib.Analysis.Fourier.EntirePeriodic
public import DLMFMathlib.Analysis.Fourier.Even
public import DLMFMathlib.Analysis.Fourier.EvenPoisson
public import DLMFMathlib.Analysis.Fourier.FiniteParseval
public import DLMFMathlib.Analysis.Fourier.GaussianSeries
public import DLMFMathlib.Analysis.Fourier.HorizontalStrip
public import DLMFMathlib.Analysis.Fourier.HyperbolicSecant
public import DLMFMathlib.Analysis.Fourier.HyperbolicSecantLog
public import DLMFMathlib.Analysis.Fourier.HyperbolicSecantPoisson
public import DLMFMathlib.Analysis.Fourier.ImproperConvergence
public import DLMFMathlib.Analysis.Fourier.ImproperRiemannLebesgue
public import DLMFMathlib.Analysis.Fourier.IntegratedSeries
public import DLMFMathlib.Analysis.Fourier.L1Inversion
public import DLMFMathlib.Analysis.Fourier.L1Uniqueness
public import DLMFMathlib.Analysis.Fourier.L2Compatibility
public import DLMFMathlib.Analysis.Fourier.LebesgueConstants
public import DLMFMathlib.Analysis.Fourier.OscillatoryInversePowers
public import DLMFMathlib.Analysis.Fourier.Pairing
public import DLMFMathlib.Analysis.Fourier.PeriodicMean
public import DLMFMathlib.Analysis.Fourier.PoissonBoundedVariation
public import DLMFMathlib.Analysis.Fourier.PoissonKernel
public import DLMFMathlib.Analysis.Fourier.PoissonSummation
public import DLMFMathlib.Analysis.Fourier.PositiveDefiniteGaussian
public import DLMFMathlib.Analysis.Fourier.RadianInversion
public import DLMFMathlib.Analysis.Fourier.ShiftedPoisson
public import DLMFMathlib.Analysis.Fourier.Sign
public import DLMFMathlib.Analysis.Fourier.SineKernelBounds
public import DLMFMathlib.Analysis.Fourier.TrigonometricTails
public import DLMFMathlib.Analysis.Fourier.UniformImproperTransfer

/-!
# Fourier integrals, Fourier series and Poisson summation

Umbrella module of `DLMFMathlib/Analysis/Fourier/`.

* `DLMFMathlib.Analysis.Fourier.L1Uniqueness`:
  almost-everywhere uniqueness of the integrable Fourier transform.
* `DLMFMathlib.Analysis.Fourier.FiniteParseval`:
  finite Fourier-transform Parseval identities.
* `DLMFMathlib.Analysis.Fourier.ShiftedPoisson`:
  shifted ordered Poisson sums under bounded variation.
* `DLMFMathlib.Analysis.Fourier.PoissonBoundedVariation`: Poisson summation with jumps and an
  integrable domination envelope.
* `DLMFMathlib.Analysis.Fourier.EvenPoisson`:
  cosine transforms and Poisson summation on the positive half-line through even extension.
* `DLMFMathlib.Analysis.Fourier.BoundedVariationPeriodization`:
  normal convergence and bounded variation of integrable lattice periodizations.
* `DLMFMathlib.Analysis.Fourier.LebesgueConstants`:
  logarithmic asymptotics of Lebesgue constants.
* `DLMFMathlib.Analysis.Fourier.SineKernelBounds`: vector-valued sine-moment bounds
  and the uniformly controlled correction from the reciprocal sinc kernel.
* `DLMFMathlib.Analysis.Fourier.IntegratedSeries`:
  almost-everywhere Fourier integration by parts and integrated series.
* `DLMFMathlib.Analysis.Fourier.CosineKernelConvergence`:
  cosine-kernel convergence for absolutely continuous Fourier data.
* `DLMFMathlib.Analysis.Fourier.CosinePartialSumKernel`:
  the sine quotient and integration formulas for cosine partial-sum kernels.
* `DLMFMathlib.Analysis.Fourier.PeriodicMean`:
  complex translation invariance of entire periodic unit-cube means.
* `DLMFMathlib.Analysis.Fourier.HorizontalStrip`: holomorphic Fourier–Laplace integrals.
* `DLMFMathlib.Analysis.Fourier.Even`: symmetric-interval Fourier and cosine integrals.
* `DLMFMathlib.Analysis.Fourier.AbelAntiderivative`: Abel limits for bounded primitives.
* `DLMFMathlib.Analysis.Fourier.HyperbolicSecant`: Fourier transform of the hyperbolic secant.
* `DLMFMathlib.Analysis.Fourier.HyperbolicSecantPoisson`: secant Fourier series and decay.
* `DLMFMathlib.Analysis.Fourier.RadianInversion`: Fourier inversion with radian frequencies.
* `DLMFMathlib.Analysis.Fourier.HyperbolicSecantLog`: a logarithmic hyperbolic secant integral.
* `DLMFMathlib.Analysis.Fourier.AddCircle`: complex Parseval pairings on circles and intervals.
* `DLMFMathlib.Analysis.Fourier.DirichletKernel`: Dirichlet's pointwise theorem for the sine
  kernel `sin(η(t-u))/(π(t-u))`.
* `DLMFMathlib.Analysis.Fourier.ImproperConvergence`: uniform improper Fourier convergence.
* `DLMFMathlib.Analysis.Fourier.OscillatoryInversePowers`: conditional Fourier power tails.
* `DLMFMathlib.Analysis.Fourier.TrigonometricTails`: trigonometric conditional convergence.
* `DLMFMathlib.Analysis.Fourier.DirichletJordan`: the Dirichlet–Jordan theorem for the Fourier
  integral of a function of bounded variation.
* `DLMFMathlib.Analysis.Fourier.PoissonKernel`: the Poisson kernel of the half-plane and its
  jump limit `(g₊ + g₋)/2`.
* `DLMFMathlib.Analysis.Fourier.PositiveDefiniteGaussian`:
  Fourier transforms of real positive-definite quadratic Gaussians.
* `DLMFMathlib.Analysis.Fourier.GaussianSeries`: absolute convergence of complex Gaussian sums.
* `DLMFMathlib.Analysis.Fourier.L1Inversion`: almost-everywhere inversion and `L¹` Parseval.
* `DLMFMathlib.Analysis.Fourier.L2Compatibility`: agreement of integral and unitary `L²` transforms.
* `DLMFMathlib.Analysis.Fourier.EntirePeriodic`: an entire 2π-periodic function is the sum of
  its Fourier series on all of ℂ; cosine and sine series and Parseval for even and odd functions.
* `DLMFMathlib.Analysis.Fourier.Pairing`: bilinear pairings of forward and inverse transforms.
* `DLMFMathlib.Analysis.Fourier.Sign`: exponential damping and the Fourier principal-value
  pairing of the sign function.
* `DLMFMathlib.Analysis.Fourier.PoissonSummation`: normal convergence of translates and
  Poisson summation from integrable first and second derivatives.
* `DLMFMathlib.Analysis.Fourier.AlternatingGaussianPoisson`: alternating Gaussian convergence,
  half-integer Poisson summation and square-root majorants.
* `DLMFMathlib.Analysis.Fourier.UniformImproperTransfer`:
  Haar transfer from uniformly convergent improper Fourier tails.
* `DLMFMathlib.Analysis.Fourier.ImproperRiemannLebesgue`:
  Riemann–Lebesgue limits for uniformly convergent improper cutoffs.
-/
