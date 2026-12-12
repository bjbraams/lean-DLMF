/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMFMathlib.Analysis.Asymptotics
public import DLMFMathlib.Analysis.Asymptotics.AlgebraicDarboux
public import DLMFMathlib.Analysis.Asymptotics.FourierWatson
public import DLMFMathlib.Analysis.Asymptotics.GammaWeightedSeries
public import DLMFMathlib.Analysis.Asymptotics.RamifiedDerivativeBounds
public import DLMFMathlib.Analysis.Asymptotics.TruncatedLaplace
public import DLMFMathlib.Analysis.Asymptotics.ShiftedPowerLaplace
public import DLMFMathlib.Analysis.Fourier
public import DLMFMathlib.Analysis.SpecialFunctions
public import DLMFMathlib.Analysis.Calculus
public import DLMFMathlib.Analysis.Calculus.ApproximateZeros
public import DLMFMathlib.Analysis.Calculus.IteratedDeriv.Rolle
public import DLMFMathlib.Analysis.Calculus.Polynomial.StepInterpolation
public import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
public import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
public import DLMFMathlib.MeasureTheory.Integral.WeightedTail
public import DLMFMathlib.MeasureTheory.Measure.CircleMoments
public import DLMFMathlib.MeasureTheory.Measure.WeakConvergenceMoments
public import DLMFMathlib.MeasureTheory.Function.PolynomialMemLp
public import DLMFMathlib.Order.Set.NthLeast
public import DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration
public import DLMFMathlib.Analysis.Integral.PolynomialExponential
public import DLMFMathlib.Analysis.Integral.PolynomialQuadrature
public import DLMFMathlib.Analysis.Complex.LatticeMultipliers
public import DLMFMathlib.Combinatorics.SimpleGraph.MatchingInvolution
public import DLMFMathlib.Combinatorics.BinomialDifferences
public import DLMFMathlib.Analysis.Convex.RecurrenceUniqueness
public import DLMFMathlib.Analysis.InnerProductSpace.MomentCompleteness
public import DLMFMathlib.Analysis.InnerProductSpace.WeightedPolynomialDensity
public import DLMFMathlib.Analysis.ODE.ComplexDampedSystem
public import DLMFMathlib.Analysis.ODE.ComplexGreenEquation
public import DLMFMathlib.Analysis.ODE.ComparisonGreenIdentity
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenLogarithm
public import DLMFMathlib.Analysis.ODE.AffineLiouvilleGreen
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenUniform
public import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
public import DLMFMathlib.Analysis.EulerMaclaurin.IntegerInterval
public import DLMFMathlib.Analysis.InnerProductSpace.PolarLaplacian
public import DLMFMathlib.Analysis.Meromorphic.PartialFractionCoefficients
public import DLMFMathlib.Combinatorics.DysonMorris
public import DLMFMathlib.Analysis.ODE.IndicialRoots
public import DLMFMathlib.Analysis.ODE.InhomogeneousExpansion
public import DLMFMathlib.Algebra.Polynomial.FiniteDifferenceClassification
public import DLMFMathlib.Combinatorics.StirlingPositivity
public import DLMFMathlib.Analysis.Complex.SteepestDescent
public import DLMFMathlib.Analysis.PDE.CartesianSeparation
public import DLMFMathlib.Analysis.ContinuedFraction.PositiveBracketing
public import DLMFMathlib.Analysis.SpecialFunctions.WeightedPower
public import DLMFMathlib.NumberTheory.ArithmeticFunction.DirichletInverse
public import DLMFMathlib.NumberTheory.FiniteField.ResultantCharacter
public import DLMFMathlib.Analysis.Complex.ImproperParameterIntegral
public import DLMFMathlib.Analysis.Complex.BarnesContour
public import DLMFMathlib.Analysis.Complex.BarnesContourAgreement
public import DLMFMathlib.Analysis.Complex.BarnesContourCycle
public import DLMFMathlib.Analysis.Complex.BarnesRightClosure
public import DLMFMathlib.Analysis.Complex.AbsolutelyContinuousContour
public import DLMFMathlib.Analysis.Complex.VerticalContourClosure
public import DLMFMathlib.Analysis.Complex.IndentedContours
public import DLMFMathlib.Analysis.Complex.SmoothContourSegments
public import DLMFMathlib.Algebra.BigOperators.CreativeTelescoping
public import DLMFMathlib.Algebra.BigOperators.BinomialTransform
public import DLMFMathlib.RingTheory.MvPolynomial.EulerIdentity
public import DLMFMathlib.RingTheory.Polynomial.Gosper
public import DLMFMathlib.RingTheory.PowerSeries.LagrangeIdentities
public import DLMFMathlib.LinearAlgebra.Matrix.PowerSeriesResolvent
public import DLMFMathlib.LinearAlgebra.BiorthogonalDeterminant
public import DLMFMathlib.Analysis.Analytic.InfiniteProduct
public import DLMFMathlib.Analysis.Meromorphic.Wronskian
public import DLMFMathlib.LinearAlgebra.WeightedMoment
public import DLMFMathlib.Algebra.Polynomial.PartialFractionNumerator
public import DLMFMathlib.Algebra.Polynomial.StieltjesRoots
public import DLMFMathlib.Algebra.Polynomial.SymmetricMoments
public import DLMFMathlib.Analysis.Complex.EllipticDivisors
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenExpansion
public import DLMFMathlib.Analysis.ODE.ExponentialAsymptotics
public import DLMFMathlib.Analysis.ODE.FormalSeries
public import DLMFMathlib.Analysis.Integral.ContourLaplace
public import DLMFMathlib.Combinatorics.PartitionAnalysis
public import DLMFMathlib.Analysis.MellinUniqueness
public import DLMFMathlib.Analysis.Analytic.QuadraticInverse
public import DLMFMathlib.Analysis.Analytic.GaussianTransport
public import DLMFMathlib.Analysis.Analytic.RealQuadraticInverse
public import DLMFMathlib.Analysis.Analytic.RealSaddleMap
public import DLMFMathlib.Analysis.Analytic.PartialDerivatives
public import DLMFMathlib.Analysis.ODE.ParametricLinear
public import DLMFMathlib.Analysis.ODE.ParameterDependence
public import DLMFMathlib.Analysis.Complex.CoefficientAsymptotics
public import DLMFMathlib.Combinatorics.SimpleGraph.MatchingPolynomial
public import DLMFMathlib.NumberTheory.LcmGrowth
public import DLMFMathlib.NumberTheory.JacobiSum.Multiple
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen
public import DLMFMathlib.Analysis.ODE.EulerEquation
public import DLMFMathlib.Analysis.Complex.LogarithmicLift
public import DLMFMathlib.Analysis.Complex.IntegerValues
public import DLMFMathlib.Analysis.Integral.ConditionalLaplace
public import DLMFMathlib.Combinatorics.PermutationPlaceValue
public import DLMFMathlib.Combinatorics.MacMahon
public import DLMFMathlib.Analysis.Summability.Cesaro
public import DLMFMathlib.Analysis.PSeriesShifted
public import DLMFMathlib.Analysis.ODE.ReductionOfOrder
public import DLMFMathlib.Analysis.ODE.PicardSeries
public import DLMFMathlib.Analysis.Summation.PolynomialRemainders
public import DLMFMathlib.Analysis.Summation.PeriodicBernoulli
public import DLMFMathlib.Analysis.Integral.LaplaceDomain
public import DLMFMathlib.Analysis.ODE.FundamentalPair
public import DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness
public import DLMFMathlib.Analysis.ODE.WronskianZeros
public import DLMFMathlib.Analysis.ODE.SturmLiouvilleReality
public import DLMFMathlib.Analysis.ODE.MaximumPrinciple
public import DLMFMathlib.Analysis.Complex.GlobalLogSineBounds
public import DLMFMathlib.NumberTheory.Taxicab
public import DLMFMathlib.Algebra.Polynomial.NewtonExpansion
public import DLMFMathlib.Algebra.Polynomial.NewtonForwardDifference
public import DLMFMathlib.Algebra.Polynomial.Appell
public import DLMFMathlib.Analysis.Integral.BoundedExponentialSeries
public import DLMFMathlib.Analysis.Integral.BoundedPowerKernel
public import DLMFMathlib.Analysis.Integral.SeriesIntegrability
public import DLMFMathlib.Analysis.Integral.OscillatoryPhase
public import DLMFMathlib.Analysis.Integral.SymmetricSquares
public import DLMFMathlib.Analysis.Integral.LaplaceSeries
public import DLMFMathlib.Analysis.Integral.TrigonometricBeta
public import DLMFMathlib.Analysis.SpecificLimits.Sqrt
public import DLMFMathlib.Analysis.Integral.BorelPowerSeries
public import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
public import DLMFMathlib.Analysis.ODE.ResonantCoefficients
public import DLMFMathlib.Analysis.Complex.LogarithmicPair
public import DLMFMathlib.Analysis.ODE.RealAnalyticRegularity
public import DLMFMathlib.Analysis.Analytic.DerivativeCriterion
public import DLMFMathlib.Analysis.Complex.Joukowski
public import DLMFMathlib.Analysis.ODE.FuchsianClassification
public import DLMFMathlib.Analysis.ODE.FuchsianSingularities
public import DLMFMathlib.Analysis.SpecificLimits.SecondOrderRecurrence
public import DLMFMathlib.Analysis.SpecificLimits.RecurrenceContinuants
public import DLMFMathlib.Analysis.SpecificLimits.AffineRecurrence
public import DLMFMathlib.Analysis.BoundedVariation.Series
public import DLMFMathlib.Analysis.Analytic.ScalarSeries
public import DLMFMathlib.Analysis.Analytic.EulerPrimitive
public import DLMFMathlib.Analysis.Analytic.ParameterShift
public import DLMFMathlib.Analysis.Analytic.PowerSeriesCoefficients
public import DLMFMathlib.Analysis.Analytic.ScalarComplexification
public import DLMFMathlib.Analysis.BoundedVariation.Sampling
public import DLMFMathlib.Combinatorics.StirlingPowerSums
public import DLMFMathlib.NumberTheory.StirlingCongruences
public import DLMFMathlib.NumberTheory.BernoulliRegularization
public import DLMFMathlib.Data.ZMod.BigOperators
public import DLMFMathlib.NumberTheory.PadicPolynomial
public import DLMFMathlib.Algebra.Polynomial.Binomial
public import DLMFMathlib.Algebra.Polynomial.Antiderivative
public import DLMFMathlib.Analysis.Complex.RealDeriv
public import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
public import DLMFMathlib.Analysis.Complex.StripDerivatives
public import DLMFMathlib.Analysis.Complex.RealZeroCounting
public import DLMFMathlib.Analysis.Complex.ShiftedNorm
public import DLMFMathlib.Analysis.Complex.ExponentialParameter
public import DLMFMathlib.Analysis.Complex.ExponentialBounds
public import DLMFMathlib.Analysis.Complex.PowerTaylorBounds
public import DLMFMathlib.Analysis.Complex.LogLimits
public import DLMFMathlib.Analysis.Complex.LocallyUniformLogDeriv
public import DLMFMathlib.Analysis.Complex.ContinuousPhase
public import DLMFMathlib.NumberTheory.PowerSums
public import DLMFMathlib.Analysis.Complex.ArgumentFilledHull
public import DLMFMathlib.Analysis.Complex.AhlforsSchwarz
public import DLMFMathlib.Analysis.Complex.GreatPicard
public import DLMFMathlib.NumberTheory.BernoulliCongruences
public import DLMFMathlib.MeasureTheory.Integral.IntervalSymmetry
public import DLMFMathlib.Analysis.Integral.DirichletThreeNode
public import DLMFMathlib.NumberTheory.EulerCongruences
public import DLMFMathlib.NumberTheory.PadicNorm
public import DLMFMathlib.Algebra.Polynomial.FiniteDifference
public import DLMFMathlib.Algebra.Polynomial.CentralFactorial
public import DLMFMathlib.Algebra.Polynomial.CompositionCoefficients
public import DLMFMathlib.Algebra.Polynomial.CoefficientReversal
public import DLMFMathlib.Algebra.Order.Antidiag.Pi
public import DLMFMathlib.LinearAlgebra.Matrix.PolynomialMoments
public import DLMFMathlib.LinearAlgebra.Matrix.HilbertDeterminant
public import DLMFMathlib.Algebra.Polynomial.DescartesParity
public import DLMFMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum
public import DLMFMathlib.Topology.Algebra.InfiniteSum.Int
public import DLMFMathlib.Analysis.Normed.Group.TanneryRatio
public import DLMFMathlib.Analysis.ContinuedFraction.JacobiValueRegion
public import DLMFMathlib.Analysis.Complex.PuncturedHalfPlane
public import DLMFMathlib.Analysis.Complex.SlitPlane
public import DLMFMathlib.Analysis.Complex.RealSegmentComplement
public import DLMFMathlib.Analysis.Integral.LaplaceSine
public import DLMFMathlib.Analysis.Integral.ImproperDerivatives
public import DLMFMathlib.Analysis.Integral.VolterraKernel
public import DLMFMathlib.Analysis.Integral.CumulativeMoments
public import DLMFMathlib.Analysis.Integral.ReciprocalSquareRootProducts
public import DLMFMathlib.Analysis.Integral.HilbertRegularization
public import DLMFMathlib.Analysis.Integral.HilbertAbel
public import DLMFMathlib.Analysis.Fourier.HilbertRiesz
public import DLMFMathlib.Analysis.Fourier.Pichorides
public import DLMFMathlib.Analysis.Integral.WeightedSeries
public import DLMFMathlib.Analysis.Integral.HyperbolicCosineMoments
public import DLMFMathlib.Analysis.BooleSummation
public import DLMFMathlib.Analysis.Complex.BarnesResidue
public import DLMFMathlib.Analysis.Complex.BivariateCalculus
public import DLMFMathlib.Analysis.Complex.BivariateDerivatives
public import DLMFMathlib.Analysis.Complex.BivariateSeries
public import DLMFMathlib.Analysis.Complex.ImplicitCalculus
public import DLMFMathlib.Analysis.Complex.LocalGluing
public import DLMFMathlib.Topology.Order.AntitoneInverse
public import DLMFMathlib.Analysis.Complex.EntireFiniteZeros
public import DLMFMathlib.Analysis.Complex.FactorialSeries
public import DLMFMathlib.Analysis.Complex.GeometricNewtonSeries
public import DLMFMathlib.Analysis.Complex.KeyholeIntegral
public import DLMFMathlib.Analysis.Complex.LagrangeBurmann
public import DLMFMathlib.Analysis.Complex.LagrangeInversion
public import DLMFMathlib.Analysis.Complex.LagrangeBurmannQuotient
public import DLMFMathlib.Analysis.Complex.MittagLeffler
public import DLMFMathlib.Analysis.Complex.MellinBarnesSeries
public import DLMFMathlib.Analysis.Complex.ParameterContinuity
public import DLMFMathlib.Analysis.Complex.PolynomialPath
public import DLMFMathlib.Analysis.Complex.RectifiableBoundary
public import DLMFMathlib.Analysis.Complex.RoucheFilledHull
public import DLMFMathlib.Analysis.Complex.LaurentAnnulus
public import DLMFMathlib.Analysis.Complex.VerticalLineShift
public import DLMFMathlib.Analysis.Complex.IteratedDeriv
public import DLMFMathlib.Analysis.Complex.VerticalResidues
public import DLMFMathlib.Analysis.Complex.IntegerTranslateCircles
public import DLMFMathlib.Analysis.Complex.VerticalResidueExamples
public import DLMFMathlib.Analysis.Complex.MeromorphicUniqueness
public import DLMFMathlib.Analysis.Complex.LaplaceInversion
public import DLMFMathlib.Analysis.Integral.RayLaplace
public import DLMFMathlib.Analysis.Integral.LaplaceMoments
public import DLMFMathlib.Analysis.Integral.LaplaceConvergence
public import DLMFMathlib.Analysis.Complex.ParameterLimits
public import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
public import DLMFMathlib.Analysis.Complex.PowerSeriesOperations
public import DLMFMathlib.Analysis.Complex.ScalarSeries
public import DLMFMathlib.Analysis.Complex.Sector
public import DLMFMathlib.Analysis.Complex.SegmentPrimitive
public import DLMFMathlib.Analysis.Complex.SlitDisc
public import DLMFMathlib.Analysis.Complex.Sqrt
public import DLMFMathlib.Analysis.Complex.StarPrimitive
public import DLMFMathlib.Analysis.Complex.TaylorParameter
public import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
public import DLMFMathlib.Analysis.Complex.TrigonometricProducts
public import DLMFMathlib.Analysis.Complex.ZeroLocalization
public import DLMFMathlib.Analysis.ContinuedFraction.PositiveConvergence
public import DLMFMathlib.Analysis.ContinuedFraction.Convergence
public import DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria
public import DLMFMathlib.Analysis.Distribution.IteratedLineDeriv
public import DLMFMathlib.Analysis.Distribution.JumpDerivatives
public import DLMFMathlib.Analysis.Distribution.SchwartzBounds
public import DLMFMathlib.Analysis.Distribution.Stieltjes
public import DLMFMathlib.Analysis.Distribution.Barrelled
public import DLMFMathlib.Analysis.LocallyConvex.CompactConvergence
public import DLMFMathlib.Analysis.EulerMaclaurin
public import DLMFMathlib.LinearAlgebra.Matrix.Complexification
public import DLMFMathlib.LinearAlgebra.Matrix.PositiveDefiniteBound
public import DLMFMathlib.Analysis.InnerProductSpace.CauchySchwarz
public import DLMFMathlib.Analysis.Integral.Frullani
public import DLMFMathlib.Analysis.Integral.ExponentialSubstitution
public import DLMFMathlib.Analysis.Integral.Arctangent
public import DLMFMathlib.Analysis.Integral.Improper
public import DLMFMathlib.Analysis.Integral.TailIntegrability
public import DLMFMathlib.Analysis.Integral.ExponentialParameter
public import DLMFMathlib.Analysis.Integral.ImproperFourier
public import DLMFMathlib.Analysis.Integral.LocallyUniform
public import DLMFMathlib.Analysis.Integral.LaplaceRay
public import DLMFMathlib.Analysis.Integral.PrincipalValue
public import DLMFMathlib.Analysis.Integral.CauchyBoundary
public import DLMFMathlib.Analysis.Integral.HilbertKernel
public import DLMFMathlib.Analysis.Integral.GaussianPrincipalValue
public import DLMFMathlib.Analysis.Integral.QuadraticKernel
public import DLMFMathlib.Analysis.Integral.PrincipalValueLogarithm
public import DLMFMathlib.Analysis.Integral.PrincipalValueExcision
public import DLMFMathlib.Analysis.Integral.PrincipalValueLevelSets
public import DLMFMathlib.Analysis.Integral.SinePrincipalValue
public import DLMFMathlib.Analysis.Integral.SquareRootKernel
public import DLMFMathlib.Analysis.Integral.LogarithmicSquareRootKernel
public import DLMFMathlib.Analysis.Integral.SquareRootPairRegularization
public import DLMFMathlib.Analysis.Integral.QuadraticSquareRootSubstitution
public import DLMFMathlib.Analysis.Integral.RepeatedIntegrationByParts
public import DLMFMathlib.Analysis.MellinConvolution
public import DLMFMathlib.Analysis.MellinOscillation
public import DLMFMathlib.Analysis.MellinBounds
public import DLMFMathlib.Analysis.MellinParseval
public import DLMFMathlib.Analysis.MellinQuadraticKernel
public import DLMFMathlib.Analysis.MellinLogarithmicKernel
public import DLMFMathlib.Analysis.MellinCubicLaplace
public import DLMFMathlib.Analysis.ODE.LiouvilleGreen
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenComparison
public import DLMFMathlib.Analysis.ODE.RecessiveUniqueness
public import DLMFMathlib.Analysis.Integral.HyperbolicComparison
public import DLMFMathlib.Analysis.Integral.HyperbolicLaplace
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenExpansion
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenFinite
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenReal
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenVolterra
public import DLMFMathlib.Analysis.ODE.EntireLinear
public import DLMFMathlib.Analysis.ODE.LinearGlobal
public import DLMFMathlib.Analysis.ODE.ParamHolomorphic
public import DLMFMathlib.Analysis.ODE.PerturbedOscillator
public import DLMFMathlib.Analysis.ODE.BallLinear
public import DLMFMathlib.Analysis.ODE.BallInitialValue
public import DLMFMathlib.Analysis.ODE.FrobeniusExistence
public import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
public import DLMFMathlib.Analysis.ODE.SoninePolya
public import DLMFMathlib.Analysis.ODE.SturmComparison
public import DLMFMathlib.Analysis.ODE.SturmZeroGaps
public import DLMFMathlib.Analysis.ODE.SturmCount
public import DLMFMathlib.Analysis.ODE.SturmDeformationContinuity
public import DLMFMathlib.Analysis.ODE.SturmDeformation
public import DLMFMathlib.Analysis.ODE.SymmetricSquare
public import DLMFMathlib.Analysis.ODE.Volterra
public import DLMFMathlib.Analysis.ODE.IntegralGronwall
public import DLMFMathlib.Analysis.ODE.Wronskian
public import DLMFMathlib.Analysis.SpecificLimits.Oscillation
public import DLMFMathlib.Analysis.SpecificLimits.PowMulPowChoose
public import DLMFMathlib.Analysis.SpecificLimits.Pincherle
public import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
public import DLMFMathlib.Analysis.SpecificLimits.RecurrenceRatios
public import DLMFMathlib.Analysis.SpecificLimits.QuarterRecurrence
public import DLMFMathlib.MeasureTheory.Function.JacobianSqrt
public import DLMFMathlib.MeasureTheory.Function.L2Space
public import DLMFMathlib.MeasureTheory.Integral.ApproximateIdentity
public import DLMFMathlib.MeasureTheory.Integral.HalfLine
public import DLMFMathlib.MeasureTheory.Integral.PathParametric
public import DLMFMathlib.MeasureTheory.Integral.Trigonometric
public import DLMFMathlib.NumberTheory.BernoulliTaylor
public import DLMFMathlib.NumberTheory.BernoulliMoments
public import DLMFMathlib.NumberTheory.EulerNumbers
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import DLMFMathlib.NumberTheory.PrimeNumberTheorem
public import DLMFMathlib.RingTheory.Binomial
public import DLMFMathlib.RingTheory.PowerSeries.BinomialSubstitution
public import DLMFMathlib.Topology.Order.ZeroEnumeration
public import ToMathlib.Analysis.Complex.Carlson
public import ToMathlib.Analysis.Integral.Laplace
public import DLMFMathlib.Analysis.ODE.Singularities
public import DLMFMathlib.Algebra.BigOperators
public import DLMFMathlib.Algebra.Polynomial.OfReal
public import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMFMathlib.Analysis.Analytic.OfScalarsUnique
public import DLMFMathlib.Analysis.Analytic.HyperbolicSeries
public import DLMFMathlib.Analysis.Matrix.InfiniteDeterminant
public import DLMFMathlib.Analysis.Complex.IdentityTheoremStrip
public import DLMFMathlib.Analysis.Complex.NonInteger
public import DLMFMathlib.Analysis.Complex.StieltjesTransform
public import DLMFMathlib.Analysis.Complex.IntegerLattice
public import DLMFMathlib.Analysis.Complex.SeparatingContour
public import DLMFMathlib.Analysis.ODE.SturmLiouville
public import DLMFMathlib.Analysis.ODE.SturmGrowth
public import DLMFMathlib.Analysis.ODE.Oscillation
public import DLMFMathlib.Analysis.ODE.SturmOscillation
public import DLMFMathlib.Analysis.ODE.SturmZeroCount
public import DLMFMathlib.Analysis.ODE.SturmSpectrum
public import DLMFMathlib.MeasureTheory.Integral.FractionalSubstitution
public import DLMFMathlib.Combinatorics.Enumerative.PentagonalBounds
public import DLMFMathlib.Combinatorics.Surjections
public import DLMFMathlib.Combinatorics.Finpartition
public import DLMFMathlib.Combinatorics.QuadraticSeries
public import DLMFMathlib.Combinatorics.SeriesTransform
public import DLMFMathlib.NumberTheory.LSeries.ZetaValues
public import DLMFMathlib.NumberTheory.ModularForms.KleinJSurjective
public import DLMFMathlib.RingTheory.PowerSeriesEvaluation
public import DLMFMathlib.Topology.Order.Compact
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenIntervalVolterra
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenInterval
public import DLMFMathlib.Topology.Order.MonotoneUnbounded
public import DLMFMathlib.Topology.Order.ExtendedIntervalBounds
public import DLMFMathlib.Topology.Order.PositiveZero
public import DLMFMathlib.Analysis.Complex.CircleSingularities
public import DLMFMathlib.MeasureTheory.Integral.CompactParameterDomination
public import DLMFMathlib.Analysis.Complex.BoundarySingularities
public import DLMFMathlib.Analysis.Complex.BoundarySquareRoot
public import DLMFMathlib.RingTheory.PowerSeries.LagrangeBurmann
public import DLMFMathlib.RingTheory.PowerSeries.QuadraticReversionCoefficients
public import DLMFMathlib.Analysis.ODE.LinearInterval
public import DLMFMathlib.Analysis.ODE.ScalarLinear
public import DLMFMathlib.Analysis.ODE.PicardIteration
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenEndpoint
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenDominant
public import DLMFMathlib.Analysis.Complex.CircleIntegral
public import DLMFMathlib.Analysis.Complex.CircleLaurent
public import DLMFMathlib.Analysis.Complex.LaurentPowerSeries
public import DLMFMathlib.Analysis.Complex.FiniteAbelPlana
public import DLMFMathlib.Analysis.Integral.LaplaceBoundaryInversion
public import DLMFMathlib.Analysis.Complex.HigherSectorDerivatives
public import DLMFMathlib.Analysis.Complex.UniformPowerSeriesTail
public import DLMFMathlib.Analysis.ODE.ContinuousSecondOrder
public import DLMFMathlib.Analysis.ODE.LinearODEContinuation
public import DLMFMathlib.Analysis.ODE.RealChangeOfVariables
public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import DLMFMathlib.Analysis.ODE.TurningPointTailBounds
public import DLMFMathlib.Analysis.EulerMaclaurin.AbsolutelyContinuous
public import DLMFMathlib.Analysis.EulerMaclaurin.StrictRemainder
public import DLMFMathlib.Analysis.Complex.ClosedDiskAlgebra
public import DLMFMathlib.Analysis.Complex.AnalyticCubicCoordinates
public import DLMFMathlib.Analysis.Complex.ExteriorLaurentAsymptotics
public import DLMFMathlib.Analysis.Complex.PowerVariation
public import DLMFMathlib.Analysis.Complex.SectorInverse
public import DLMFMathlib.Analysis.ODE.GeneralWeightedVolterra
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Iteration
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Differentiation
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Existence
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.SelfForcing
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenPowerEndpoints
public import DLMFMathlib.Analysis.ODE.TurningPointCoefficientBounds
public import DLMFMathlib.RingTheory.PowerSeries.LogarithmicRecurrence
public import DLMFMathlib.RingTheory.PowerSeries.Exponential
public import DLMFMathlib.RingTheory.PowerSeries.Convolution
public import DLMFMathlib.RingTheory.PowerSeries.Multisection
public import DLMFMathlib.Analysis.Integral.LaplaceFiniteRemainder
public import DLMFMathlib.Analysis.Integral.TrigonometricReciprocal
public import DLMFMathlib.Analysis.ODE.EndpointBasis
public import DLMFMathlib.Analysis.ODE.TurningPointCoordinates
public import DLMFMathlib.Analysis.ODE.LiouvilleCoordinateMaps
public import DLMFMathlib.Algebra.Polynomial.DerivativeResolvent
public import DLMFMathlib.Analysis.Complex.CriticalPointNormalForm
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleTransformation
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenSingularCoefficients
public import DLMFMathlib.Analysis.ODE.SimplePoleCoefficientBounds
public import DLMFMathlib.Analysis.ODE.SimplePoleCoefficients
public import DLMFMathlib.Analysis.ODE.SymmetricSquareGeneral
public import DLMFMathlib.Analysis.ODE.CircuitMonodromy
public import DLMFMathlib.Analysis.ODE.ConfiningQuantization
public import DLMFMathlib.Analysis.Complex.ResonantPrimitive
public import DLMFMathlib.Analysis.ODE.ComplexGreenDerivativeCoupling
public import DLMFMathlib.Analysis.ODE.ForcedTurningPoint
public import DLMFMathlib.Analysis.ODE.InhomogeneousGreenBounds
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenContinuation
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Data
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Exponential
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.OscillatoryKernel
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Oscillatory
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenParameterBounds
public import DLMFMathlib.Analysis.ODE.SeparatedScaling
public import DLMFMathlib.Analysis.ODE.ShiftedTurningPoint
public import DLMFMathlib.Analysis.ODE.SineErrorZeros
public import DLMFMathlib.Analysis.ODE.SingularSinePotential
public import DLMFMathlib.Analysis.ODE.TransitionCoordinates
public import DLMFMathlib.Topology.Algebra.InfiniteSum.EvenInt
public import DLMFMathlib.Analysis.Complex.AmplitudePhaseError
public import DLMFMathlib.Analysis.Complex.ParabolicRecurrence
public import DLMFMathlib.Analysis.Complex.RotateRay
public import DLMFMathlib.Analysis.ODE.ArchDifferences
public import DLMFMathlib.Analysis.ODE.SimplePoleRealUniform
public import DLMFMathlib.Analysis.ODE.SimpleTurningTrajectories
public import DLMFMathlib.NumberTheory.JacobiSum.Norm
public import DLMFMathlib.Analysis.ODE.TwoTurningPoints
public import DLMFMathlib.Analysis.Normed.Field.RelativeErrorQuotient
public import DLMFMathlib.Analysis.Normed.Field.NormMulInvTendsto
public import DLMFMathlib.Analysis.ODE.SimplePoleScaling
public import DLMFMathlib.LinearAlgebra.Matrix.JordanTwo
public import DLMFMathlib.Analysis.ODE.PowerTransitionCoefficients
public import DLMFMathlib.Analysis.ODE.ThreeReferenceLiouvilleGreen
public import DLMFMathlib.Analysis.ODE.ThreeReferenceRealConnections
public import DLMFMathlib.Analysis.ODE.VanishingLiouvilleGreenError
public import DLMFMathlib.Analysis.ODE.ThreeReferenceScattering
public import DLMFMathlib.Analysis.ODE.SecondOrderClassification
public import DLMFMathlib.Analysis.Calculus.Deriv.LinearCombination
public import DLMFMathlib.Analysis.Complex.CpowLogDeriv
public import DLMFMathlib.Algebra.Order.QuadraticBound
public import DLMFMathlib.Algebra.Polynomial.RootCountIoo
public import DLMFMathlib.Analysis.Complex.EntireVanishingOnInterval
public import DLMFMathlib.Analysis.Calculus.PuncturedLimits
public import DLMFMathlib.Data.Nat.ChooseTwo
public import DLMFMathlib.Topology.Separation.PuncturedNhdsNe
public import DLMFMathlib.RingTheory.Polynomial.PochhammerEval
public import DLMFMathlib.Algebra.BigOperators.QPochhammerProd
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexNatMulPi
public import DLMFMathlib.Analysis.SpecialFunctions.Complex.SlitPlaneShift
public import DLMFMathlib.Analysis.InnerProductSpace.MvPolynomialEuclidean
public import DLMFMathlib.Algebra.Polynomial.AntiderivativeAtZero
public import DLMFMathlib.Analysis.SpecialFunctions.Pow.HalfPowersAndRays
public import DLMFMathlib.Analysis.Calculus.Deriv.EqOfSameDeriv
public import DLMFMathlib.Analysis.Calculus.ParametricIntervalIntegralContinuous

/-!
# Supporting results for Mathlib

* `DLMFMathlib.Analysis.SpecialFunctions.WeightedPower`
  Limits of weighted power sums.

* `DLMFMathlib.NumberTheory.ArithmeticFunction.DirichletInverse`
  Multiplicativity of Dirichlet inverses.

* `DLMFMathlib.Analysis.Complex.BarnesRightClosure` closes Barnes contours to the right.
* `DLMFMathlib.RingTheory.MvPolynomial.EulerIdentity` evaluates Euler’s homogeneous identity.

* `DLMFMathlib.Analysis.Asymptotics`:
  Asymptotic expansions, Watson, Laplace and stationary-phase methods;
  the sub-umbrella lists its modules.
* `DLMFMathlib.Analysis.Fourier`:
  Fourier integrals, Fourier series and Poisson summation;
  the sub-umbrella lists its modules.
* `DLMFMathlib.Analysis.SpecialFunctions`:
  elementary and Gamma-function supplements;
  the sub-umbrella lists its modules.
* `DLMFMathlib.Analysis.Calculus`:
  calculus: derivatives, primitives and inverse series;
  the sub-umbrella lists its modules.
* `DLMFMathlib.Analysis.Asymptotics.AlgebraicDarboux`: algebraic factor derivatives and
  binomial estimates for Darboux's method.
* `DLMFMathlib.Analysis.Asymptotics.FourierWatson`: asymptotics of half-line and finite Fourier
  integrals from endpoint power expansions.
* `DLMFMathlib.Analysis.Asymptotics.GammaWeightedSeries`: Abelian limits of Gamma-weighted series.
* `DLMFMathlib.Analysis.Asymptotics.TruncatedLaplace`: exponential endpoint moment bounds.
* `DLMFMathlib.Analysis.Asymptotics.ShiftedPowerLaplace`: Laplace moments of shifted powers.
* `DLMFMathlib.Analysis.Asymptotics.RamifiedDerivativeBounds`: power bounds for derivatives
  under increasing phase changes.
* `DLMFMathlib.Analysis.Calculus.ApproximateZeros`: approximation of simple zeros by zeros of
  continuous functions converging pointwise.
* `DLMFMathlib.Analysis.Calculus.IteratedDeriv.Rolle`: zero separation and counting under repeated
  differentiation on an interval.
* `DLMFMathlib.Analysis.Analytic.OfScalarsUnique`:
  scalar power series: uniqueness of coefficients and the exponential series.
* `DLMFMathlib.Analysis.Distribution.IteratedLineDeriv`:
  iterated directional derivatives of test functions and distributions.
* `DLMFMathlib.Analysis.InnerProductSpace.CauchySchwarz`:
  symmetric equality criterion for Cauchy–Schwarz.
* `DLMFMathlib.Analysis.MellinConvolution`:
  mellin convolution via logarithmic coordinates.
* `DLMFMathlib.Algebra.BigOperators`:
  pairing consecutive terms of finite sums.
* `DLMFMathlib.Algebra.Polynomial.OfReal`:
  real polynomials evaluated at real points of `ℂ`.
* `DLMFMathlib.Combinatorics.Enumerative.PentagonalBounds`:
  a bound for generalized pentagonal numbers.
* `DLMFMathlib.MeasureTheory.Function.L2Space`:
  squared norms of square-integrable representatives.
* `DLMFMathlib.MeasureTheory.Integral.Trigonometric`:
  trigonometric changes of variables on a quarter period.
* `DLMFMathlib.NumberTheory.BernoulliTaylor`:
  bernoulli numbers in the Taylor series of `cot`, `tan`, `z/sin z` and `z/(eᶻ-1)`.
* `DLMFMathlib.NumberTheory.EulerNumbers`:
  euler numbers: Bernoulli relation, generating functions and `β(2k+1)`.
* `DLMFMathlib.NumberTheory.LSeries.ZetaValues`:
  two facts about the Riemann zeta function.
* `DLMFMathlib.NumberTheory.ModularForms.KleinJSurjective`:
  surjectivity of the modular invariant.
* `DLMFMathlib.Topology.Order.Compact`:
  compact regions between continuous graphs.

* `DLMFMathlib.Analysis.Complex.LatticeMultipliers`:
  the multiplier ring of a complex lattice, integrality and imaginary quadratic equations.
* `DLMFMathlib.Analysis.ODE.ComplexDampedSystem`: progressive bounds and endpoint limits
  for a primitive and a damped component.
* `DLMFMathlib.Analysis.ODE.ComplexGreenEquation`:
  analytic Green residuals on finite and infinite paths.
* `DLMFMathlib.Analysis.ODE.ComparisonGreenIdentity`:
  endpoint-limit Green identities for supplied forced solutions.
* `DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenLogarithm`:
  logarithmic-derivative Liouville–Green expansions.
* `DLMFMathlib.Analysis.ODE.AffineLiouvilleGreen`:
  affine comparison expansions and quantitative errors.
* `DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenUniform`:
  uniform parameter-dependent complex Liouville–Green bounds.
* `DLMFMathlib.Analysis.EulerMaclaurin.IntegerInterval`:
  local integer-interval summation with a supremum remainder bound.
* `DLMFMathlib.Analysis.InnerProductSpace.PolarLaplacian`:
  polar-coordinate and isometry covariance of the canonical Laplacian.
* `DLMFMathlib.Analysis.Meromorphic.PartialFractionCoefficients`:
  derivative coefficients and unique partial fractions.
* `DLMFMathlib.Combinatorics.DysonMorris`:
  finite Laurent constant-term identities.
* `DLMFMathlib.Analysis.ODE.IndicialRoots`:
  maximal-real-part root selection and positive integral nonresonance.
* `DLMFMathlib.Analysis.ODE.InhomogeneousExpansion`:
  inhomogeneous coefficient recurrences and explicit error integrals.
* `DLMFMathlib.Algebra.Polynomial.FiniteDifferenceClassification`:
  Bernoulli primitives and periodic ambiguity.
* `DLMFMathlib.Combinatorics.StirlingPositivity`:
  strict positivity of Stirling numbers.
* `DLMFMathlib.Analysis.Complex.SteepestDescent`:
  saddle geometry and permissible contour deformation.
* `DLMFMathlib.Analysis.PDE.CartesianSeparation`:
  time-harmonic and Cartesian separation.
* `DLMFMathlib.Analysis.ContinuedFraction.PositiveBracketing`:
  positive continued-fraction subsequences and gaps.
* `DLMFMathlib.NumberTheory.FiniteField.ResultantCharacter`:
  finite-field resultant characters.
* `DLMFMathlib.Analysis.Complex.ImproperParameterIntegral`: holomorphic locally uniform improper
  integrals.
* `DLMFMathlib.Analysis.Complex.BarnesContour`: finite deformations and vertical tails of Barnes
  contours.
* `DLMFMathlib.Analysis.Complex.BarnesContourAgreement`: equality of integrals on
  separating Barnes contours for a fixed pair of pole families.
* `DLMFMathlib.Analysis.Complex.BarnesContourCycle`: winding and contour integrals of the compact
  correction viewed as a closed cycle.
* `DLMFMathlib.Analysis.Complex.AbsolutelyContinuousContour`: Cauchy and residue theorems
  for absolutely continuous contours, and closure by a line segment.
* `DLMFMathlib.Analysis.Complex.VerticalContourClosure`: winding and component separation
  for vertical contours closed to the right by three segments.
* `DLMFMathlib.Analysis.Complex.IndentedContours`: existence and winding of upward and right-loop
  contours separating two pole families.
* `DLMFMathlib.Analysis.Complex.SmoothContourSegments`: smooth parametrizations of lines and
  circles with stationary endpoints, and winding under concatenation.
* `DLMFMathlib.Analysis.Complex.StieltjesTransform`: holomorphy of Stieltjes transforms on the
  slit plane.

General results used by the special-function library but not specific to it, written in
the namespaces of the Mathlib APIs they extend. These modules do not import `DLMF`.

* `DLMFMathlib.Analysis.Complex.CoefficientAsymptotics`: coefficient estimates from continuous
  boundary remainders.
* `DLMFMathlib.Combinatorics.SimpleGraph.MatchingPolynomial`: matching polynomials and
  perfect-matching counts.
* `DLMFMathlib.NumberTheory.LcmGrowth`: exponential bounds for initial least common multiples.
* `DLMFMathlib.NumberTheory.JacobiSum.Multiple`: multiple Jacobi sums and their Gauss-sum
  evaluation.
* `DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen`: progressive-path Liouville–Green error bounds.
* `DLMFMathlib.Analysis.ODE.EulerEquation`: book-sourced general mathematical support.
* `DLMFMathlib.Analysis.Complex.LogarithmicLift`: book-sourced general mathematical support.
* `DLMFMathlib.Analysis.Complex.IntegerValues`: book-sourced general mathematical support.
* `DLMFMathlib.Analysis.Integral.ConditionalLaplace`: ordinary improper Laplace convergence.
* `DLMFMathlib.Combinatorics.PermutationPlaceValue`: palindromic differences of lexicographic
  permutations.
* `DLMFMathlib.Combinatorics.MacMahon`: the formal master theorem.
* `DLMFMathlib.Analysis.Summability.Cesaro`: Cesàro and Abel summability.
* `DLMFMathlib.Analysis.PSeriesShifted`: the shifted p-series `∑ 1/(n+1)^p`.
* `DLMFMathlib.Analysis.ODE.ReductionOfOrder`: reduction of order and Wronskian normalization.
* `DLMFMathlib.Analysis.ODE.PicardSeries`: Picard series with quantitative convergence bounds.
* `DLMFMathlib.Analysis.Summation.PeriodicBernoulli`: periodic Bernoulli and antiperiodic Euler
  functions, and the one-cell Euler–Maclaurin and Boole formulas.
* `DLMFMathlib.Analysis.Summation.PolynomialRemainders`: local Euler and Boole formulas and
  remainder bounds.
* `DLMFMathlib.Analysis.Integral.LaplaceDomain`: Laplace integrals and their convergence abscissa.
* `DLMFMathlib.Analysis.Integral.LaplaceSeries`: termwise integration of damped series.
* `DLMFMathlib.Analysis.ODE.FundamentalPair`: fundamental-pair decomposition for linear equations.
* `DLMFMathlib.Analysis.Complex.OfRealNhdsNE`: the real embedding on punctured neighbourhoods.
* `DLMFMathlib.Analysis.Complex.RealDeriv`: imaginary-part derivatives on the real axis
  and reality of derivatives of functions that are locally real-valued there.
* `DLMFMathlib.Analysis.Complex.StripDerivatives`: fixed-radius Cauchy bounds for
  derivatives of functions bounded on horizontal half-strips, without target completeness.
* `DLMFMathlib.Analysis.Complex.RealZeroCounting`: stability of finite positive real zero
  counts for locally uniform limits of even holomorphic functions.
* `DLMFMathlib.Analysis.PeriodicBernoulliCalculus`: continuity and one-sided derivatives
  of periodic Bernoulli functions, with global derivatives from degree three onward.
* `DLMFMathlib.Analysis.Convex.RecurrenceUniqueness`: uniqueness of convex unit-step
  recurrences with vanishing discrete second differences on the positive ray.
* `DLMFMathlib.Analysis.ODE.MaximumPrinciple`: a strict half-line maximum principle
  from endpoint limits and positive second derivative at critical points above a bound.
* `DLMFMathlib.Analysis.ODE.WronskianZeros`: zero separation and uniqueness between
  consecutive zeros of real differentiable functions with nonvanishing Wronskian.
* `DLMFMathlib.Analysis.ODE.SturmLiouvilleReality`: imaginary Lagrange flux and reality of
  weighted Sturm–Liouville spectral parameters from vanishing endpoint fluxes.
* `DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness`: zero-germ uniqueness and simple zeros
  for analytic second-order differential equations.
* `DLMFMathlib.Analysis.Complex.GlobalLogSineBounds`: global logarithm and sine estimates.
* `DLMFMathlib.NumberTheory.Taxicab`: positive cube representations and the first taxicab number.
* `DLMFMathlib.Algebra.Polynomial.NewtonExpansion`: finite Newton expansion.
* `DLMFMathlib.Algebra.Polynomial.NewtonForwardDifference`: Newton's forward-difference formula
  in falling factorials.
* `DLMFMathlib.Algebra.Polynomial.Appell`: the binomial property of Appell sequences.
* `DLMFMathlib.Analysis.Integral.BoundedExponentialSeries`: termwise exponential-series
  integration against integrable complex normed-space-valued weights with bounded exponents.
* `DLMFMathlib.Analysis.SpecificLimits.Sqrt`: constant-perturbation square-root limits
  for every real parameter and the principal complex quarter-root normalization at infinity.
* `DLMFMathlib.Analysis.Integral.TrigonometricBeta`: sine-squared substitution for integrable
  complex beta weights, with arbitrary complex normed targets and no completeness assumption.
* `DLMFMathlib.Analysis.Integral.SeriesIntegrability`: integrability of measurable sums
  of countable function series with summable integral norms, without completeness.
* `DLMFMathlib.Analysis.Integral.OscillatoryPhase`: positivity of sine integrals and
  bounds for oscillatory exponential integrals.
* `DLMFMathlib.Analysis.Integral.SymmetricSquares`: expressing the squared norm of an
  integral as an iterated integral in the half-sum and half-difference coordinates.
* `DLMFMathlib.Analysis.Integral.BoundedPowerKernel`: integrability of essentially bounded
  vector weights, decay and exact integrals of principal shifted power kernels on a half-line.
* `DLMFMathlib.Analysis.Integral.BorelPowerSeries`: Borel–Laplace recovery of power series.
* `DLMFMathlib.Analysis.ODE.FrobeniusMajorants`: quantitative Frobenius coefficient bounds.
* `DLMFMathlib.Analysis.ODE.RealAnalyticRegularity`: analytic regularity and derivative estimates.
* `DLMFMathlib.Analysis.Analytic.DerivativeCriterion`: analytic regularity and derivative estimates.
* `DLMFMathlib.Analysis.Complex.Joukowski`: book-sourced supporting mathematical statements.
* `DLMFMathlib.Analysis.ODE.FuchsianSingularities`: regular singular points of rational
  second-order Fuchsian equations, the coefficients at infinity and the Fuchs relation.
* `DLMFMathlib.Analysis.ODE.FuchsianClassification`: partial fractions, ordinary infinity and the
  Papperitz form of rational second-order Fuchsian equations.
* `DLMFMathlib.Analysis.SpecificLimits.AffineRecurrence`: convergence of affine recurrences
  with a vanishing scalar coefficient and convergent forcing in any seminormed target.
* `DLMFMathlib.Analysis.SpecificLimits.RecurrenceContinuants`: continuants, fundamental pairs and
  minimal solutions of variable-coefficient second-order recurrences.
* `DLMFMathlib.Analysis.SpecificLimits.SecondOrderRecurrence`: power and ratio asymptotics and
  Miller's algorithm for variable-coefficient second-order recurrences.
* `DLMFMathlib.Analysis.ODE.ParametricLinear`: jointly continuous affine linear Banach-space
  ODE families and Lipschitz uniqueness for initial times anywhere on a closed time interval.
* `DLMFMathlib.Analysis.ODE.ParameterDependence`: continuous, differentiable and holomorphic
  dependence of ODE solutions.
* `DLMFMathlib.Analysis.Analytic.RealQuadraticInverse`: real analytic quadratic coordinates
  and their normalized inverse germs.
* `DLMFMathlib.Analysis.Analytic.PartialDerivatives`: analyticity of partial derivatives and
  restriction of complex derivatives to the real axis.
* `DLMFMathlib.Analysis.Analytic.RealSaddleMap`: real analytic matching of two
  nondegenerate critical phases with either compatible derivative sign.
* `DLMFMathlib.Analysis.Analytic.QuadraticInverse`: normalized analytic inverses at a simple saddle.
* `DLMFMathlib.Analysis.Analytic.GaussianTransport`: analytic Gaussian transport with
  exact central derivatives canceling the next simple pole over complete characteristic-zero fields.
* `DLMFMathlib.Analysis.MellinUniqueness`: uniqueness of Mellin transforms.
* `DLMFMathlib.Combinatorics.PartitionAnalysis`: coefficientwise Omega extraction and elimination.
* `DLMFMathlib.Analysis.Integral.ContourLaplace`: contour Laplace solutions of affine-coefficient
  equations.
* `DLMFMathlib.Analysis.ODE.FormalSeries`: formal ordinary and Frobenius coefficient equations.
* `DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenExpansion`: complex Liouville–Green coefficient
  sequences and remainder bounds.
* `DLMFMathlib.Analysis.ODE.ExponentialAsymptotics`: normalized exponential solutions for an
  integrable perturbation of a constant-coefficient second-order equation.
* `DLMFMathlib.Analysis.Complex.EllipticDivisors`: elliptic residue sums and divisor multiplicities.
* `DLMFMathlib.Algebra.Polynomial.PartialFractionNumerator`: explicit partial-fraction numerators
  and their highest coefficients.
* `DLMFMathlib.Algebra.Polynomial.StieltjesRoots`: simple-root derivative balance and
  ordered-field comparisons under increasing endpoint weights.
* `DLMFMathlib.LinearAlgebra.WeightedMoment`: weighted moment maps and accessory-parameter
  dimensions.
* `DLMFMathlib.Analysis.Meromorphic.Wronskian`: Wronskian criteria for analytic functions and
  meromorphic germs.
* `DLMFMathlib.Analysis.Analytic.InfiniteProduct`: orders of locally uniform holomorphic infinite
  products.
* `DLMFMathlib.LinearAlgebra.BiorthogonalDeterminant`: Gram determinants and biorthogonal families.
* `DLMFMathlib.LinearAlgebra.Matrix.PowerSeriesResolvent`: formal matrix resolvents, graph walks
  and determinant minors.
* `DLMFMathlib.RingTheory.PowerSeries.Multisection`: multisection of power series and products
  in the pi topology.
* `DLMFMathlib.RingTheory.PowerSeries.Convolution`: coefficient convolution with vanishing
  lower coefficients.
* `DLMFMathlib.RingTheory.PowerSeries.Exponential`: formal exponentials characterized by
  their logarithmic derivatives and constant coefficients.
* `DLMFMathlib.RingTheory.PowerSeries.LagrangeIdentities`: formal Lagrange inversion and Lambert
  identities.
* `DLMFMathlib.RingTheory.Polynomial.Gosper`: polynomial certificates for rational hypergeometric
  antidifferences.
* `DLMFMathlib.Algebra.BigOperators.BinomialTransform`: weighted binomial transforms over
  semirings and centered falling-factorial recurrences over arbitrary commutative rings.
* `DLMFMathlib.Algebra.BigOperators.CreativeTelescoping`: finite and ordinary infinite creative
  telescoping with boundary terms.
* `DLMFMathlib.NumberTheory.BernoulliMoments`: Bernoulli umbral moments of rising and
  falling factorials over characteristic-zero fields.
* `DLMFMathlib.LinearAlgebra.Matrix.HilbertDeterminant`: the Hilbert determinant over
  characteristic-zero fields, using the theorem-layer Legendre norm API from lean-codes.
* `DLMFMathlib.LinearAlgebra.Matrix.PolynomialMoments`: triangular polynomial bases and
  Hankel determinants from orthogonality.
* `DLMFMathlib.Algebra.Order.Antidiag.Pi`: bounded indexing of finite antidiagonals.
* `DLMFMathlib.Algebra.Polynomial.CoefficientReversal`: reversed coefficients and prescribed
  monic degree of finite polynomial sums in decreasing powers.
* `DLMFMathlib.Algebra.Polynomial.CompositionCoefficients`: multinomial coefficients
  of compositions indexed by derivative multiplicities.
* `DLMFMathlib.Algebra.Polynomial.CentralFactorial`: central-factorial polynomial bases,
  finite-difference expansion and discrete primitives.
* `DLMFMathlib.Algebra.Polynomial.FiniteDifference`: polynomial discrete primitives and
  extrapolation from consecutive values.
* `DLMFMathlib.Analysis.MellinLogarithmicKernel`: Mellin transform of a logarithmic ratio.
* `DLMFMathlib.Analysis.Matrix.InfiniteDeterminant`: absolute principal-minor convergence.
* `DLMFMathlib.Analysis.Analytic.HyperbolicSeries`: weighted cosine and hyperbolic cosine
  moment series.
* `DLMFMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum`: openness and density of shifts.
* `DLMFMathlib.Algebra.Polynomial.DescartesParity`: parity in Descartes' rule of signs.
* `DLMFMathlib.Algebra.Polynomial.SymmetricMoments`:
  orthogonal polynomials and Hankel determinants for a symmetric moment functional.
* `DLMFMathlib.Analysis.MellinBounds`: uniform bounds for high-tail Mellin transforms.
* `DLMFMathlib.Analysis.MellinOscillation`: entire continuation of oscillatory Mellin tails.
* `DLMFMathlib.Analysis.Complex.MeromorphicUniqueness`: meromorphic continuation uniqueness.
* `DLMFMathlib.Analysis.Complex.VerticalResidueExamples`: a rational vertical contour example.
* `DLMFMathlib.Analysis.Complex.IteratedDeriv`: iterated derivatives on the real axis.
* `DLMFMathlib.Analysis.Complex.VerticalResidues`: vertical shifts with Tau Ceti residues.
* `DLMFMathlib.Analysis.Complex.IntegerTranslateCircles`: separation and sine bounds on circles
  centered at integer translates.
* `DLMFMathlib.Analysis.Complex.LaplaceInversion`: inverse Laplace contour shifts and bounds.
* `DLMFMathlib.Analysis.Integral.RayLaplace`: rotated Laplace transforms on logarithmic strips.
* `DLMFMathlib.Analysis.Integral.LaplaceConvergence`: absolute convergence and boundary continuity.
* `DLMFMathlib.Analysis.Integral.LaplaceMoments`: moment expansions at zero of Laplace integrals.
* `DLMFMathlib.Analysis.MellinQuadraticKernel`: Mellin transforms of quadratic Cauchy kernels.
* `DLMFMathlib.LinearAlgebra.Matrix.Complexification`: trace pairing on complexified real matrices.
* `DLMFMathlib.LinearAlgebra.Matrix.PositiveDefiniteBound`: uniform lower bound
  `c ∑ xᵢ² ≤ x ⬝ᵥ (Y *ᵥ x)` for a positive definite real quadratic form.
* `DLMFMathlib.Analysis.Integral.HyperbolicComparison`: the variation of a hyperbolic remainder.
* `DLMFMathlib.Analysis.Integral.HyperbolicLaplace`: moment differentiation and the Gaussian
  endpoint limit for the hyperbolic Laplace kernel.
* `DLMFMathlib.Analysis.ODE.RecessiveUniqueness`: uniqueness from normalized recessive behavior.
* `DLMFMathlib.Analysis.Complex.PuncturedHalfPlane`: connected punctured right half-planes.
* `DLMFMathlib.Analysis.Complex.RealSegmentComplement`: the complement of a real segment.
* `DLMFMathlib.Analysis.Normed.Group.TanneryRatio`: limits of series from uniform ratio bounds.
* `DLMFMathlib.Analysis.ContinuedFraction.PositiveConvergence`: positive continued fractions.
* `DLMFMathlib.Analysis.ContinuedFraction.JacobiValueRegion`: value regions of real
  Jacobi fractions.
* `DLMFMathlib.Topology.Algebra.InfiniteSum.Int`: splitting bilateral series into natural halves.
* `DLMFMathlib.Analysis.Distribution.Stieltjes`: Lebesgue–Stieltjes integration by parts.
* `DLMFMathlib.Analysis.Distribution.Barrelled`: barrelledness of native test-function spaces.
* `DLMFMathlib.Analysis.LocallyConvex.CompactConvergence`: sequential pointwise and compact
  convergence agree on barrelled domains.
* `DLMFMathlib.Analysis.Integral.SquareRootKernel`: square-root shift integrals and bounds.
* `DLMFMathlib.Analysis.Integral.LogarithmicSquareRootKernel`: logarithmic kernel cancellations.
* `DLMFMathlib.Analysis.Integral.SquareRootPairRegularization`: pair-root kernel regularization.
* `DLMFMathlib.Analysis.Integral.QuadraticSquareRootSubstitution`: quadratic-root substitutions.
* `DLMFMathlib.Analysis.Integral.LaplaceSine`: sine-modulated Gamma integrals.
* `DLMFMathlib.Analysis.Integral.TailIntegrability`: global integrability from local
  integrability and majorants on both tails.
* `DLMFMathlib.Analysis.Integral.ExponentialParameter`: differentiation of parameter
  integrals with exponential weights on open sets of absolute convergence.
* `DLMFMathlib.Analysis.Integral.ImproperFourier`: conditional Gamma Fourier integrals.
* `DLMFMathlib.Analysis.Integral.LocallyUniform`: locally uniform convergence of
  dominated half-line truncations for arbitrary parameter spaces and real measures.
* `DLMFMathlib.Analysis.Distribution.JumpDerivatives`: regular derivatives and endpoint jumps.
* `DLMFMathlib.Analysis.Distribution.SchwartzBounds`: uniform decay of finite Schwartz sums.
* `DLMFMathlib.Analysis.Integral.HyperbolicCosineMoments`: integrability of polynomial
  moments against a hyperbolic-secant weight.
* `DLMFMathlib.Analysis.Integral.WeightedSeries`: dominated termwise integration of a
  summable power series against an integrable weight.
* `DLMFMathlib.Analysis.Integral.HilbertRegularization`: symmetric principal values and
  conjugate-Poisson regularization at a differentiable point.
* `DLMFMathlib.Analysis.Integral.HilbertAbel`: Abel averaging for convergent truncated
  Hilbert integrals and conjugate-Poisson kernels on finite `L^p` spaces.
* `DLMFMathlib.Analysis.Fourier.HilbertRiesz`: Poisson-kernel representation of the
  real-line Riesz transform on `L²`.
* `DLMFMathlib.Analysis.Fourier.Pichorides`: the sharp conjugate Poisson bound.
* `DLMFMathlib.Analysis.Integral.ReciprocalSquareRootProducts`: reciprocal substitutions
  for products of square-root kernels.
* `DLMFMathlib.Analysis.Integral.CumulativeMoments`: power moments of accumulated real
  densities, with shifted compact intervals and arbitrary measurable initial sets.
* `DLMFMathlib.Analysis.Integral.VolterraKernel`: dominated continuity of moving-cutoff
  integrals on arbitrary parameter sets, without atoms at the selected cutoff.
* `DLMFMathlib.Analysis.Integral.ImproperDerivatives`: derivatives of variable integral tails.
* `DLMFMathlib.Analysis.Complex.Sector`: uniform discs inside sectors and Cauchy derivative bounds.
* `DLMFMathlib.Analysis.Complex.AhlforsSchwarz`: the disk-center derivative estimate.
* `DLMFMathlib.Analysis.Complex.GreatPicard`: meromorphic extension for two omitted values.
* `DLMFMathlib.Analysis.Complex.KeyholeIntegral`: keyhole contour integrals reduced to the negative
  real axis, and their holomorphy in the exponent.
* `DLMFMathlib.Analysis.MellinCubicLaplace`: cubic Laplace moments and Mellin transforms.
* `DLMFMathlib.Analysis.MellinParseval`: weighted `L¹` Mellin pairings in logarithmic coordinates.
* `DLMFMathlib.Analysis.Integral.Frullani`: exponential Frullani integrals with complex parameters.
* `DLMFMathlib.Analysis.Integral.Arctangent`: holomorphic arctangent transforms for
  arbitrary measures and complex densities with an integrable first moment.
* `DLMFMathlib.Analysis.Integral.ExponentialSubstitution`: translated exponential changes of
  variables for arbitrary real normed-space targets.
* `DLMFMathlib.Analysis.Integral.LaplaceRay`: Fubini identities for horizontal Laplace rays.
* `DLMFMathlib.Analysis.Integral.RepeatedIntegrationByParts`: finite boundary sums and
  exact remainders.
* `DLMFMathlib.Analysis.SpecificLimits.Oscillation`: a periodic phase excludes a nonzero limit.
* `DLMFMathlib.MeasureTheory.Integral.HalfLine`: reflection, even extensions and half-line
  integrals.
* `DLMFMathlib.Analysis.Complex.SegmentPrimitive`: straight-segment primitives and their
  derivatives.
* `DLMFMathlib.Analysis.Complex.SlitDisc`: path connectivity of centered and rotated slit discs.
* `DLMFMathlib.Analysis.Complex.StarPrimitive`: primitives of holomorphic functions on star-convex
  open sets.
* `DLMFMathlib.Analysis.Complex.BarnesResidue`: shifting a vertical-line integral across a simple
  pole (one-pole residue theorem on a strip).
* `DLMFMathlib.Analysis.Complex.ZeroLocalization`: existence and uniqueness of a zero near an
  approximate zero (contraction form of Newton–Kantorovich), with a filter version.
* `DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria`: continuant algebra of
  `GenContFract.ofFun` and Pincherle-type convergence criteria over normed fields and `ℝ`.
* `DLMFMathlib.Analysis.ContinuedFraction.Convergence`: convergence of generalized continued
  fractions through three-term recurrences (Pincherle, a ratio criterion, bracketing for positive
  elements).
* `DLMFMathlib.Analysis.SpecificLimits.Pincherle`: divergence of sums with ratio limit outside the
  unit disc, and convergence of a continued fraction from a backward solution with such a ratio
  limit.
* `DLMFMathlib.Analysis.SpecificLimits.QuarterRecurrence`: geometric decay of sequences with
  `aₙ₊₁ ≤ (aₙ + aₙ₊₂)/4`.
* `DLMFMathlib.Analysis.Complex.FactorialSeries`: convergence and entireness of sparse factorial
  series.
* `DLMFMathlib.Analysis.Complex.TrigSeriesExtension`: uniqueness of power-series coefficients on a
  ball, extension of a power-series identity to the full disc of holomorphy, and even/odd
  coefficient criteria.
* `DLMFMathlib.Analysis.Complex.ParametricHolomorphy`: holomorphy of dominated parametric series and
  integrals in finite-dimensional complex parameters, and the continuous Osgood lemma.
* `DLMFMathlib.Topology.Order.ZeroEnumeration`: unique zeros of strictly monotone functions and the
  enumeration of zeros separated by a sequence of points.
* `DLMFMathlib.NumberTheory.EulerPolynomials`: Euler polynomials and Euler numbers.
* `DLMFMathlib.Analysis.ODE.EntireLinear`, `LinearGlobal`, `ParamHolomorphic`: entire
  solutions of linear second-order ODEs with entire coefficients, global solutions on ℝ for
  continuous coefficients, and holomorphic dependence on a linear parameter.
* `DLMFMathlib.Analysis.ODE.SturmSpectrum`, `SturmGrowth`, `SturmOscillation`: spectra of real
  Sturm–Liouville problems through entire boundary functions, energy estimates, and infinitely
  many zeros when the coefficient tends to +∞.
* `DLMFMathlib.Analysis.ODE.SturmLiouville`: separated Sturm–Liouville theory for
  `w'' = (V - h) w` on `[0, L]` (spectrum, discreteness, parity, comparison, enumeration).
* `DLMFMathlib.Analysis.ODE.SturmZeroCount`: the Sturm comparison theorem and zero counts of the
  basic solution.
* `DLMFMathlib.Analysis.ODE.SturmOscillation`: the Sturm oscillation theorem, Dirichlet and Neumann
  eigenvalue counts and their interlacing, and the sign of eigenfunctions at the endpoint.
* `DLMFMathlib.NumberTheory.PrimeNumberTheorem`: the prime number theorem π(x) ~ x/log x,
  p_n ~ n log n, θ(x) ~ x, ψ(x) ~ x and primes in progressions, from TauCeti's prime ideal and
  Chebotarev theorems for ℚ.
* `DLMFMathlib.Analysis.EulerMaclaurin`: the Euler–Maclaurin summation formula with remainder.
* `DLMFMathlib.Analysis.BooleSummation`: Boole's alternating summation formula.
* `ToMathlib.Analysis.Integral.Laplace`: quantitative Laplace asymptotics with a quadratic
  phase (imported from the `lean-codes` dependency).
* `DLMFMathlib.Analysis.ODE.SturmComparison`: Sturm's comparison and separation theorems for
  `(p y')' + q y = 0`.
* `DLMFMathlib.Analysis.ODE.SturmZeroGaps`: strict successive-gap comparison for
  real normal-form equations with monotone coefficients.
* `DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness`: uniqueness for second-order linear ODEs
  (analytic, via the Taylor recurrence; real-variable, via Gronwall) and 2×2 linear systems.
* `DLMFMathlib.Analysis.ODE.SoninePolya`: the Sonine–Pólya theorem on relative maxima.
* `DLMFMathlib.Analysis.ODE.IntegralGronwall`: exponential integral bounds for merely
  integrable nonnegative densities on measurable real initial segments.
* `DLMFMathlib.Analysis.ODE.Volterra`: the Volterra integral equation and Gronwall-type
  perturbation estimate for `u'' + ω² u = g u`.
* `DLMFMathlib.Combinatorics.Surjections`: counting surjections `Fin n → Fin k` (k!·S(n, k)
  and the alternating sum), and quotients of maps by permutations, for the twelvefold way.
* `DLMFMathlib.Combinatorics.Finpartition`: finpartitions as fibres of surjections; surjections
  onto `Fin k` with a fibre-size condition number `k!` times the finpartitions with `k` parts.
* `DLMFMathlib.Combinatorics.QuadraticSeries`: the Catalan series and the solution of
  `F = 1 + aXF + X^eF²` with its coefficients (Touchard, large Schröder numbers), binomial
  inversion.
* `DLMFMathlib.Combinatorics.SeriesTransform`: summing `Σ c_k x^{ek} (1 - bx)^{-(2k+1)}` by
  diagonals; the central binomial series `Σ C(2k, k) y^k = 1/√(1 - 4y)`.
* `DLMFMathlib.RingTheory.PowerSeriesEvaluation`: absolutely convergent evaluation of integer power
  series at a complex point, with its algebra (products, powers, `1 - X^k`, geometric series).
* `DLMFMathlib.RingTheory.Binomial`: falling-factorial and shifted binomial coefficient identities.
* `DLMFMathlib.RingTheory.PowerSeries.BinomialSubstitution`: formal inverse square roots and
  coefficient extraction for substitutions by finite sums of monomials.
* `DLMFMathlib.Analysis.ODE.BallLinear`: solutions on a ball of linear second-order ODEs with
  holomorphic coefficients.
* `DLMFMathlib.Analysis.ODE.BallInitialValue`: arbitrary interior initial jets on discs and
  gluing on covers by discs through a common initial point.
* `DLMFMathlib.Analysis.ODE.FrobeniusExistence`: normalized analytic Frobenius factors and
  their differential residuals and Wronskians on the exponential cover.
* `DLMFMathlib.Analysis.Complex.RoucheFilledHull`: Rouché's theorem on the filled hull of a
  compact set.
* `DLMFMathlib.Analysis.Complex.LaurentAnnulus`: the Cauchy formula on an annulus and the
  expansion of the inner integral (Laurent's theorem).
* `DLMFMathlib.Analysis.Complex.VerticalLineShift`: shifting a vertical-line integral across
  finitely many isolated singularities, the difference being a sum of small circle integrals.
* `DLMFMathlib.Analysis.Analytic.OfScalarsDeriv`: derivatives of scalar power series and ODEs
  from coefficient recurrences.
* `DLMFMathlib.Analysis.Complex.PolynomialPath`: continuous square roots of polynomials on the
  real axis and constant-real-phase paths in quadratic two-variable phases.
* `DLMFMathlib.Analysis.Complex.ParameterContinuity`: continuity and analyticity in parameters of
  slopes and dominated series.
* `DLMFMathlib.Analysis.Complex.LagrangeInversion`: the Lagrange inversion series via residues.
* `DLMFMathlib.Analysis.Complex.RectifiableBoundary`: radial length bounds and chord sums
  for contour integrals.
* `DLMFMathlib.Analysis.Complex.MittagLeffler`: holomorphy of Mittag-Leffler sums of principal
  parts.
* `DLMFMathlib.Analysis.SpecificLimits.PowMulPowChoose`: summability of `xⁿ q^(n choose 2)`.
* `DLMFMathlib.Analysis.Complex.EntireFiniteZeros`: an entire function of order below one with
  finitely many zeros is a polynomial.
* `DLMFMathlib.Analysis.ODE.PerturbedOscillator`: energy comparison of `y'' = -(k² + Q) y` with
  the free oscillator.
* `DLMFMathlib.MeasureTheory.Integral.PathParametric`: differentiation under interval integrals
  along parametrized paths and swapping iterated integrals over `[0, 1]²`.
* `DLMFMathlib.MeasureTheory.Function.JacobianSqrt`: the change of variables
  `∫_{f(s)} du/√Q(u) = 2 · vol(s)` when `|f'| = 2√(Q ∘ f)`.
* `DLMFMathlib.Analysis.Complex.IdentityTheoremStrip`: the identity theorem on the strip
  `0 < Re z < 1` from agreement on `(0, 1)`.
* `DLMFMathlib.MeasureTheory.Integral.FractionalSubstitution`: the substitution `u/(1+u)`.
* `DLMFMathlib.Analysis.Integral.CauchyBoundary`: boundary limits of Cauchy integrals.
* `DLMFMathlib.Analysis.Integral.HilbertKernel`: weighted `Lᵖ` tails and symmetric cutoffs.
* `DLMFMathlib.Analysis.Integral.GaussianPrincipalValue`: integrability and vanishing of
  symmetric Gaussian pole cutoffs over real and complex scalars.
* `DLMFMathlib.Analysis.Integral.QuadraticKernel`: quadratic resolvents and logarithmic kernels.
* `DLMFMathlib.Analysis.Integral.PrincipalValueLogarithm`: regularized logarithmic kernels.
* `DLMFMathlib.Analysis.Integral.PrincipalValueExcision`: principal values under asymmetric
  excision; the change of variables `t ↦ K/t`.
* `DLMFMathlib.Analysis.Integral.SinePrincipalValue`: agreement of sine-denominator cutoff
  and regularized principal values.
* `DLMFMathlib.Analysis.Integral.PrincipalValueLevelSets`: level-set cutoffs and asymmetric
  interval excision at simple poles.
* `DLMFMathlib.Analysis.ODE.SturmDeformationContinuity`: continuity of the `k`-th zero of a family
  of functions with simple zeros.
* `DLMFMathlib.Analysis.SpecificLimits.RecurrenceRatios`: ratio corrections and Raabe’s test.
* `DLMFMathlib.Analysis.SpecificLimits.PoincarePerron`: Perron's theorem for three-term
  recurrences (ratio limit of the minimal solution) and Pincherle's theorem for nested fractions.
* `DLMFMathlib.MeasureTheory.Integral.ApproximateIdentity`: `L¹` convergence of approximate
  identities `∫ k(u) f(x - εu) du → f`.
* `DLMFMathlib.Analysis.Complex.SlitPlane`: nonnegative translations and sector norm bounds.
* `DLMFMathlib.Analysis.Complex.LagrangeBurmannQuotient`:
  the Lagrange–Bürmann quotient expansion with an arbitrary analytic numerator.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenIntervalVolterra`:
  Volterra equations with a singular finite endpoint.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenInterval`:
  Liouville–Green error bounds on bounded intervals.
* `DLMFMathlib.Topology.Order.PositiveZero`: attained first positive zeros from a
  continuous sign change, with strict negativity before the first root.
* `DLMFMathlib.Topology.Order.ExtendedIntervalBounds`: bounded images of initial
  extended-real intervals from lower-end limits, with arbitrary pseudometric targets.
* `DLMFMathlib.Topology.Order.MonotoneUnbounded`:
  signed endpoint divergence from unbounded absolute value of a monotone function.
* `DLMFMathlib.Analysis.Complex.CircleSingularities`:
  integrability and radial bounds at algebraic singularities on a circle.
* `DLMFMathlib.MeasureTheory.Integral.CompactParameterDomination`:
  compact parameter families with local integrable majorants.
* `DLMFMathlib.Analysis.Complex.BoundarySingularities`:
  radial boundary limits with finitely many integrable singularities.
* `DLMFMathlib.Analysis.Complex.BoundarySquareRoot`: analytic Taylor cancellation and
  integrable derivative bounds after subtracting a principal inverse-square-root singularity.
* `DLMFMathlib.RingTheory.PowerSeries.LagrangeBurmann`:
  formal coefficient extraction for Lagrange–Bürmann reversion.
* `DLMFMathlib.RingTheory.PowerSeries.QuadraticReversionCoefficients`:
  inverse quadratic-coordinate coefficients through degree five over characteristic-zero fields.
* `DLMFMathlib.Analysis.ODE.PicardIteration`: factorial error bounds and compact-uniform
  convergence of Picard iterates to a continuous fixed curve.
* `DLMFMathlib.Analysis.ODE.ScalarLinear`: integrating factors with coefficients in a
  commutative real Banach algebra and solutions in an arbitrary bounded module.
* `DLMFMathlib.Analysis.ODE.LinearInterval`:
  linear initial-value problems on open bounded intervals.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenEndpoint`:
  normalized recessive solutions at a singular endpoint.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenDominant`:
  dominant solutions normalized by the recessive Wronskian.
* `DLMFMathlib.Analysis.Complex.CircleIntegral`: circle scaling and half-period integration
  for inversion-invariant complex normed-space-valued functions.
* `DLMFMathlib.Analysis.Complex.CircleLaurent`:
  circle-integral coefficient identities for derivatives.
* `DLMFMathlib.Analysis.Complex.LaurentPowerSeries`:
  Laurent coefficients of convergent natural power series.
* `DLMFMathlib.NumberTheory.PadicNorm`:
  prime factorial norm estimates and rational numerator divisibility.
* `DLMFMathlib.NumberTheory.EulerCongruences`:
  2-adic Lipschitz congruences for Euler polynomial values.
* `DLMFMathlib.Analysis.Integral.DirichletThreeNode`:
  nested Euler integrals for three-node Dirichlet averages.
* `DLMFMathlib.MeasureTheory.Integral.IntervalSymmetry`:
  half-interval integration for midpoint reflection symmetries.
* `DLMFMathlib.NumberTheory.BernoulliCongruences`:
  prime-power Bernoulli numerator congruences from Faulhaber sums.
* `DLMFMathlib.Analysis.Complex.ArgumentFilledHull`:
  weighted argument principles on contour filled hulls.
* `DLMFMathlib.NumberTheory.PowerSums`:
  prime-power divisibility of power sums and integer power differences.
* `DLMFMathlib.Analysis.Complex.ContinuousPhase`:
  logarithmic-derivative integrals and continuous phase changes.
* `DLMFMathlib.Analysis.Complex.LocallyUniformLogDeriv`: local uniform convergence of
  logarithmic derivatives of holomorphic functions away from zeros of the limit.
* `DLMFMathlib.Analysis.Complex.LogLimits`: principal-logarithm norm divergence and
  continuity of its totalized reciprocal at zero.
* `DLMFMathlib.Analysis.Complex.PowerTaylorBounds`: uniform complex-power Taylor bounds
  for compact parameter sets whose interpolation segments avoid the principal cut.
* `DLMFMathlib.Analysis.Complex.ExponentialBounds`: endpoint real-part bounds for
  exponential differences and uniform bounds for their Frullani quotients.
* `DLMFMathlib.Analysis.Complex.ExponentialParameter`: polynomial dependence of iterated
  derivatives of `exp (σ L)` on the complex parameter.
* `DLMFMathlib.Analysis.Complex.ShiftedNorm`: real-part-gap comparisons for large positive
  translates and the sharp half-angle lower bound for all real translates.
* `DLMFMathlib.Algebra.Polynomial.Antiderivative`:
  normalized polynomial antiderivatives and their evaluations.
* `DLMFMathlib.Algebra.Polynomial.Binomial`:
  binomial polynomial bases over characteristic-zero fields.
* `DLMFMathlib.NumberTheory.PadicPolynomial`:
  p-adic bounds for integer-valued polynomial functionals.
* `DLMFMathlib.Data.ZMod.BigOperators`:
  finite sums of canonical residue representatives.
* `DLMFMathlib.NumberTheory.BernoulliRegularization`:
  regularized Bernoulli moments and p-adic Voronoi approximations.
* `DLMFMathlib.Combinatorics.StirlingPowerSums`:
  Newton identities relating shifted Stirling numbers and finite power sums.
* `DLMFMathlib.NumberTheory.StirlingCongruences`:
  prime divisibility and congruence estimates for shifted Stirling numbers.
* `DLMFMathlib.Analysis.BoundedVariation.Sampling`:
  summable integer samples and uniform unit-cell bounds from integrability and bounded variation.
* `DLMFMathlib.Analysis.Analytic.ScalarSeries`:
  scalar power-series representations on prescribed positive disks, and unit-disk analyticity.
* `DLMFMathlib.Analysis.Analytic.EulerPrimitive`:
  analytic Euler primitives with prescribed values and removable resonant Taylor coefficients.
* `DLMFMathlib.Analysis.Analytic.ParameterShift`:
  analytic uniqueness for a two-parameter `q`-difference equation in the unit disks.
* `DLMFMathlib.Analysis.Analytic.PowerSeriesCoefficients`:
  analytic formal-series coefficients and exact coefficientwise logarithmic differentiation.
* `DLMFMathlib.Analysis.BoundedVariation.Series`:
  total variation bounds for infinite sums and adjacent integer cells.
* `DLMFMathlib.Analysis.InnerProductSpace.MomentCompleteness`:
  moment completeness for nonzero multipliers with exponential tails.
* `DLMFMathlib.Analysis.InnerProductSpace.WeightedPolynomialDensity`:
  density in complex `L²` of polynomials multiplied by an exponential weight.
* `DLMFMathlib.Combinatorics.BinomialDifferences`:
  finite differences of generalized binomial coefficients.
* `DLMFMathlib.Combinatorics.SimpleGraph.MatchingInvolution`:
  the forbidden-edge toggle and signed matching cancellation.
* `DLMFMathlib.Analysis.Complex.FiniteAbelPlana`:
  The finite-strip Abel–Plana identity.
* `DLMFMathlib.Analysis.Integral.LaplaceBoundaryInversion`:
  Laplace inversion on the line of absolute convergence.
* `DLMFMathlib.Analysis.Complex.HigherSectorDerivatives`:
  Arbitrary-order derivative bounds inside sectors.
* `DLMFMathlib.Analysis.Complex.UniformPowerSeriesTail`:
  Uniform power-series tails inside the radius of convergence.
* `DLMFMathlib.Analysis.ODE.ContinuousSecondOrder`:
  Continuous second-order equations on arbitrary open real intervals.
* `DLMFMathlib.Analysis.ODE.LinearODEContinuation`:
  Continuation of linear ODE solution germs along paths.
* `DLMFMathlib.Analysis.ODE.RealChangeOfVariables`:
  Real Liouville changes of variable and coordinate sensitivity.
* `DLMFMathlib.Analysis.ODE.TurningPointCoefficients`:
  Turning-point compound expansion coefficients.
* `DLMFMathlib.Analysis.ODE.TurningPointTailBounds`:
  Derivative bounds and finite weighted variation on real turning-point rays.
* `DLMFMathlib.Analysis.EulerMaclaurin.AbsolutelyContinuous`:
  Euler–Maclaurin with absolutely continuous highest antiderivative.
* `DLMFMathlib.Analysis.EulerMaclaurin.StrictRemainder`:
  Strict periodic-Bernoulli kernel signs and first-omitted-term factors.
* `DLMFMathlib.Analysis.Complex.ClosedDiskAlgebra`:
  The Banach algebra of functions holomorphic inside a closed disk.
* `DLMFMathlib.Analysis.Complex.AnalyticCubicCoordinates`:
  Analytic coordinates for a coalescing saddle pair.
* `DLMFMathlib.Analysis.Complex.ExteriorLaurentAsymptotics`:
  Exterior Laurent expansions and divergent-series obstructions.
* `DLMFMathlib.Analysis.Complex.PowerVariation`:
  Variation of complex powers on straight lines and progressive paths.
* `DLMFMathlib.Analysis.Complex.SectorInverse`:
  Analytic inverses in nested exterior sectors.
* `DLMFMathlib.Analysis.ODE.GeneralWeightedVolterra`:
  Weighted derivative-coupled Volterra equations on oriented paths.
* `DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel`:
  Integrable weighted kernel jets, moving-cutoff continuity and feedback moments.
* `DLMFMathlib.Analysis.ODE.WeightedVolterra.Iteration`:
  Factorial iteration, normalized uniform convergence and the continuous fixed point.
* `DLMFMathlib.Analysis.ODE.WeightedVolterra.Differentiation`:
  Moving-prefix Leibniz differentiation with the actual kernel jet and weighted input.
* `DLMFMathlib.Analysis.ODE.WeightedVolterra.Existence`:
  Normalized solution jets for weighted derivative-coupled Volterra equations.
* `DLMFMathlib.Analysis.ODE.WeightedVolterra.SelfForcing`:
  Sharp exponential-minus-one bounds for derivative-free self-forcing kernels.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenPowerEndpoints`:
  Differentiated power conditions for finite Liouville–Green error variation.
* `DLMFMathlib.Analysis.ODE.TurningPointCoefficientBounds`:
  Global bounds for analytic turning-point coefficients.
* `DLMFMathlib.RingTheory.PowerSeries.LogarithmicRecurrence`:
  Coefficient recurrences for formal logarithms and reciprocals.
* `DLMFMathlib.Analysis.Integral.LaplaceFiniteRemainder`:
  Exact Laplace integration-by-parts remainders.
* `DLMFMathlib.Analysis.Integral.TrigonometricReciprocal`:
  A full-period affine trigonometric reciprocal integral.
* `DLMFMathlib.Analysis.ODE.EndpointBasis`:
  Filter-relative recessive solutions and satisfactory endpoint bases.
* `DLMFMathlib.Analysis.ODE.LiouvilleCoordinateMaps`: the real ratio, coordinate, scale,
  amplitude and perturbation maps at a simple turning point.
* `DLMFMathlib.Analysis.ODE.TurningPointCoordinates`:
  Liouville coordinates at simple zeros and poles.
* `DLMFMathlib.Algebra.Polynomial.DerivativeResolvent`:
  The finite polynomial resolvent of differentiation.
* `DLMFMathlib.Analysis.Complex.CriticalPointNormalForm`:
  Analytic normal coordinates and level arcs at critical points.
* `DLMFMathlib.Analysis.ODE.ComplexLiouvilleTransformation`:
  The complex Liouville normal transformation.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenSingularCoefficients`:
  Liouville–Green coefficients at meromorphic singularities.
* `DLMFMathlib.Analysis.ODE.SimplePoleCoefficientBounds`:
  Global bounds for analytic simple-pole coefficients.
* `DLMFMathlib.Analysis.ODE.SimplePoleCoefficients`:
  Coefficients of the Bessel comparison equation at a simple pole.
* `DLMFMathlib.Analysis.ODE.SymmetricSquareGeneral`:
  The symmetric-square equation with a first-derivative coefficient.
* `DLMFMathlib.Analysis.ODE.CircuitMonodromy`:
  Circuit monodromy of a scalar second-order differential equation.
* `DLMFMathlib.Analysis.ODE.ConfiningQuantization`:
  Confining bound states and differentiated power-tail potentials.
* `DLMFMathlib.Analysis.Complex.ResonantPrimitive`:
  The logarithmic coefficient of a resonant reduction-of-order primitive.
* `DLMFMathlib.Analysis.ODE.ComplexGreenDerivativeCoupling`:
  Complex Green errors with first-derivative coupling.
* `DLMFMathlib.Analysis.ODE.ForcedTurningPoint`:
  Formal forced Airy expansions with removable coefficient quotients.
* `DLMFMathlib.Analysis.ODE.InhomogeneousGreenBounds`:
  Uniform bounds for two-ended inhomogeneous errors.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenContinuation`:
  Progressive Liouville–Green estimates on continued branches.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval`:
  Liouville–Green estimates with minimal real regularity.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Data`:
  Positive real phase data, amplitude regularity and reflected error variation.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Exponential`:
  Endpoint-normalized exponential solutions with sharp error bounds.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.OscillatoryKernel`:
  Signed-frequency oscillatory Volterra kernels and endpoint error jets.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Oscillatory`:
  Oscillatory solutions at arbitrary references with conjugate choices for real data.
* `DLMFMathlib.Analysis.ODE.LiouvilleGreenParameterBounds`:
  Parameter derivatives and Dirichlet eigenvalues in Liouville coordinates.
* `DLMFMathlib.Analysis.ODE.SeparatedScaling`:
  Meromorphic equations admitting a separated scaling.
* `DLMFMathlib.Analysis.ODE.ShiftedTurningPoint`:
  Formal Airy expansions with a displaced argument.
* `DLMFMathlib.Analysis.ODE.SineErrorZeros`:
  Quantitative zeros of a sine with a controlled additive error.
* `DLMFMathlib.Analysis.ODE.SingularSinePotential`:
  Sine-kernel estimates at an integrably singular initial endpoint.
* `DLMFMathlib.Analysis.ODE.TransitionCoordinates`:
  Power-normalized Liouville coordinates.
* `DLMFMathlib.Topology.Algebra.InfiniteSum.EvenInt`:
  Pairing even bilateral series.
* `DLMFMathlib.Analysis.Complex.AmplitudePhaseError`:
  Amplitude and phase bounds from a relative complex error.
* `DLMFMathlib.Analysis.Complex.ParabolicRecurrence`:
  A zero-free parabola for a three-term recurrence.
* `DLMFMathlib.Analysis.Complex.RotateRay`:
  Rotating the ray of integration.
* `DLMFMathlib.Analysis.ODE.ArchDifferences`:
  Alternating differences of oscillation arches and zeros.
* `DLMFMathlib.Analysis.ODE.SimplePoleRealUniform`:
  Real simple-pole coefficient dependence and convergent tails.
* `DLMFMathlib.Analysis.ODE.SimpleTurningTrajectories`:
  Principal trajectories from a simple analytic turning point.
* `DLMFMathlib.NumberTheory.JacobiSum.Norm`:
  The absolute value of a nondegenerate complex Jacobi sum.
* `DLMFMathlib.Analysis.ODE.TwoTurningPoints`:
  Two-turning-point bound states and transmission.
* `DLMFMathlib.Analysis.Normed.Field.NormMulInvTendsto`: blow-up of `h/g` at an isolated zero of
  `g`.
* `DLMFMathlib.Analysis.Normed.Field.RelativeErrorQuotient`:
  Relative errors in a quotient.
* `DLMFMathlib.Analysis.ODE.SimplePoleScaling`:
  Parameter scaling and the intrinsic cut at a simple pole.
* `DLMFMathlib.LinearAlgebra.Matrix.JordanTwo`:
  Jordan alternatives for an invertible matrix of order two.
* `DLMFMathlib.Analysis.ODE.PowerTransitionCoefficients`:
  Formal coefficients for power comparison equations.
* `DLMFMathlib.Analysis.ODE.ThreeReferenceLiouvilleGreen`:
  The actual three-reference Liouville–Green connection network.
* `DLMFMathlib.Analysis.ODE.ThreeReferenceRealConnections`:
  Real connection formulas extracted from the canonical complex network.
* `DLMFMathlib.Analysis.ODE.VanishingLiouvilleGreenError`:
  Exact vanishing of adjacent complex Liouville–Green endpoint errors.


* `DLMFMathlib.Analysis.Complex.ImplicitCalculus`: joint inversion and divided differences of
  analytic maps with a parameter.
* `DLMFMathlib.Analysis.Asymptotics.GaussianErfcExpansion`:
  Uniform Gaussian masses and tails with real amplitudes.
* `DLMFMathlib.Analysis.Asymptotics.AnalyticPairComposition`:
  Analytic composition along a pair with an asymptotic power expansion.
* `DLMFMathlib.Analysis.Asymptotics.StieltjesPowerRemainders`:
  Signed first omitted term bounds for Stieltjes and complete Bernstein expansions.
* `DLMFMathlib.Analysis.Asymptotics.UniformInversePowers`:
  Uniform quotient expansions with variable coefficients.

* `DLMFMathlib.Analysis.Complex.LocalGluing`: analytic extensions from local agreement.
* `DLMFMathlib.Topology.Order.AntitoneInverse`: continuity of inverse decreasing bijections.

## Shared order and integration APIs

* `DLMFMathlib.MeasureTheory.Integral.WeightedTail`: integration against weighted tails.
* `DLMFMathlib.MeasureTheory.Measure.CircleMoments`: uniqueness from Laurent moments.
* `DLMFMathlib.MeasureTheory.Measure.WeakConvergenceMoments`: tightness and convergence of
  integrals under uniform second moment bounds.
* `DLMFMathlib.Analysis.Complex.IntegerLattice`: punctured neighborhoods avoid the complex
  integer lattice.

* `DLMFMathlib.Order.Set.NthLeast`: finite-rank order statistics and their uniqueness.
* `DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration`: continuous simple-zero branches.
* `DLMFMathlib.MeasureTheory.Integral.IntervalIntegral`: real embeddings of interval-integrable
  functions into arbitrary `RCLike` targets, and normalized shrinking-segment integral limits.
* `DLMFMathlib.MeasureTheory.Integral.IntervalVariation`: total variation of indefinite integrals
  on real intervals, including unbounded intervals.
* `DLMFMathlib.MeasureTheory.Function.PolynomialMemLp`: polynomial nondegeneracy, positive
  square integrals and injective finite-moment evaluation into `L²`.
* `DLMFMathlib.Analysis.ODE.ResonantCoefficients`: resonant logarithmic recursions,
  forced convolution majorants and the normalized inhomogeneous equation.
* `DLMFMathlib.Analysis.Complex.LogarithmicPair`: principal-power logarithmic-pair
  residuals, Wronskians and normalized linear independence.
* `DLMFMathlib.Data.Nat.ChooseTwo`: the identity `2 C(k, 2) + k = k²`.
* `DLMFMathlib.Topology.Separation.PuncturedNhdsNe`: every point is eventually avoided in a
  punctured neighbourhood of a `T1` space.
* `DLMFMathlib.RingTheory.Polynomial.PochhammerEval`: positivity and monotonicity of rising
  factorials, their Vandermonde theorem and reflection over a commutative ring.
* `DLMFMathlib.Algebra.BigOperators.QPochhammerProd`: base inversion and reversal of finite
  `q`-Pochhammer products over a field.
* `DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexNatMulPi`: complex sine and cosine
  at integer multiples of `π`.
* `DLMFMathlib.Analysis.SpecialFunctions.Complex.SlitPlaneShift`: the shifted slit plane
  `ℂ ∖ (-∞, 1]` and principal logarithms.
* `DLMFMathlib.Analysis.InnerProductSpace.MvPolynomialEuclidean`: smoothness, derivatives and
  Laplacian of polynomial functions on Euclidean space.
* `DLMFMathlib.Algebra.Polynomial.AntiderivativeAtZero`: the polynomial antiderivative vanishing
  at `0`, and equality of polynomials with equal derivatives and equal values at `0`.
* `DLMFMathlib.Analysis.SpecialFunctions.Pow.HalfPowersAndRays`: half powers of `2` and points
  `r e^{iy}` on rays of the complex plane.
* `DLMFMathlib.Analysis.Calculus.Deriv.EqOfSameDeriv`: functions with the same derivative, and
  continuous real functions without zeros.
* `DLMFMathlib.Analysis.Calculus.ParametricIntervalIntegralContinuous`: differentiation under
  an interval integral with a jointly continuous derivative.

-/

/-!
* `DLMFMathlib.Analysis.ODE.ThreeReferenceScattering`:
  Exact endpoint-error quotients for barrier scattering.
-/

/-!
* `DLMFMathlib.Analysis.Integral.PolynomialExponential`:
  Integrability of polynomially weighted decaying exponentials on the positive ray.
* `DLMFMathlib.Analysis.Integral.PolynomialQuadrature`:
  Positive polynomial-test rules converge on continuous tests and compact parameter families.
* `DLMFMathlib.Analysis.Calculus.Polynomial.StepInterpolation`:
  Polynomial majorants and minorants for step functions at an increasing sequence of nodes.
-/

/-!
* `DLMFMathlib.Analysis.Analytic.ScalarComplexification`:
  Holomorphic extension of complex-valued real-analytic scalar data.
* `DLMFMathlib.Analysis.ODE.SecondOrderClassification`:
  Ordinary and at most regular points of second-order
  linear differential equations.
* `DLMFMathlib.Analysis.Calculus.Deriv.LinearCombination`:
  Derivatives of linear combinations `c f ± d g` and
  of `k / (z - c)`.
* `DLMFMathlib.Analysis.Complex.CpowLogDeriv`:
  The derivative of a principal power `b(z)^s` in
  logarithmic-derivative form.
* `DLMFMathlib.Algebra.Order.QuadraticBound`:
  The bound `|a x² + b x + c| ≤ (|a| + |b| + |c|)(1 + x²)`.
* `DLMFMathlib.Algebra.Polynomial.RootCountIoo`:
  The number of real roots of a complex polynomial in
  an open interval.
* `DLMFMathlib.Analysis.Complex.EntireVanishingOnInterval`:
  Entire functions vanishing on a
  real interval vanish identically.
* `DLMFMathlib.Analysis.Calculus.PuncturedLimits`:
  Punctured-neighbourhood limits and the absence of
  analytic extensions.
-/
