/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Gamma.Simplex.GammaPochhammer

public import DLMF.Gamma.AlternatingDigamma

public import DLMF.Gamma.HankelAndPrymConvergence

public import DLMF.Gamma.SaddleCoordinates
public import DLMF.Gamma.SaddleCoefficients
public import DLMF.Gamma.SectorExpansions
public import DLMF.Gamma.StieltjesRemainder
public import DLMF.Gamma.BarnesContours
public import DLMF.Gamma.Integrals.BarnesDeformations
public import DLMF.Gamma.PolynomialSeries

public import DLMF.Gamma.RatioBounds
public import DLMF.Gamma.ScaledGammaEstimates
public import DLMF.Gamma.Basic
public import DLMF.Gamma.Characterizations
public import DLMF.Gamma.GlobalMagnitudeBounds
public import DLMF.Gamma.PadicGamma
public import DLMF.Gamma.Digamma
public import DLMF.Gamma.Dirichlet
public import DLMF.Gamma.GaussDigamma
public import DLMF.Gamma.IntegralRep
public import DLMF.Gamma.Kummer
public import DLMF.Gamma.KummerFourier
public import DLMF.Gamma.Multiplication
public import DLMF.Gamma.Stirling
public import DLMF.Gamma.Pochhammer
public import DLMF.Gamma.SpecialValues
public import DLMF.Gamma.Inequalities
public import DLMF.Gamma.SeriesExpansions
public import DLMF.Gamma.Products
public import DLMF.Gamma.ProductsUniform
public import DLMF.Gamma.IntegralRepresentations
public import DLMF.Gamma.ComplexBinet
public import DLMF.Gamma.ContinuedFractions
public import DLMF.Gamma.Asymptotics
public import DLMF.Gamma.Asymptotics.GammaRatioNormalization
public import DLMF.Gamma.BetaFunction
public import DLMF.Gamma.Integrals
public import DLMF.Gamma.Polygamma
public import DLMF.Gamma.RationalSeries
public import DLMF.Gamma.PolygammaHurwitz
public import DLMF.Gamma.Multidimensional
public import DLMF.Gamma.BarnesG
public import DLMF.Gamma.QGamma
public import DLMF.Gamma.QGammaExtensions
public import DLMF.Gamma.MathlibCoverage
public import DLMF.Gamma.VerticalBounds
public import DLMF.Gamma.VerticalStrips
public import DLMF.Gamma.MellinBarnes
public import DLMF.Gamma.RecipGammaDeriv
public import DLMF.Gamma.ShiftedLineBounds
public import DLMF.Gamma.Simplex.PochhammerIdentities

public import DLMF.Gamma.VerticalStripAsymptotics

public import DLMF.Gamma.Volterra

public import DLMF.Gamma.DigammaPoles

public import DLMF.Gamma.PeriodicStirlingRemainder

/-!
# The Gamma and Beta functions (DLMF Chapter 5; AAR Chapter 1)

Mathlib supplies Euler's integral, the recurrence, factorial values, reflection, Legendre
duplication, the Beta integral, Gauss's product and the complex digamma function. The modules
collected here contain the identities of AAR Chapter 1 and the statements of DLMF §§5.2 and
5.4–5.18 that are absent from Mathlib; each statement taken from DLMF records its equation number
in a `@[dlmf]` attribute. Graphics (§5.3), applications (§§5.19–5.20) and computation
(§§5.21–5.24) are not formalized.

`DLMF.Gamma.RecipGammaDeriv` defines the entire derivatives `(1/Γ)^{(n)}`. Statements in which
digamma occurs only through products with a reciprocal Gamma are given in that form, valid for
all parameters, because Mathlib's digamma takes the value `0` at its poles.
-/
