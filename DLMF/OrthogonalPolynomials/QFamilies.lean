/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.OrthogonalPolynomials.QFamilies.BasicIdentities
public import DLMF.OrthogonalPolynomials.QFamilies.QHahnAndLittleJacobi
public import DLMF.OrthogonalPolynomials.QFamilies.ClassicalLimits
public import DLMF.OrthogonalPolynomials.QFamilies.RogersAndHermite
public import DLMF.OrthogonalPolynomials.QFamilies.RogersOrthogonality
public import DLMF.OrthogonalPolynomials.QFamilies.RogersNorm
public import DLMF.OrthogonalPolynomials.QFamilies.ContinuousQHermitePoisson
public import DLMF.OrthogonalPolynomials.QFamilies.AskeyWilsonOrthogonality
public import DLMF.OrthogonalPolynomials.QFamilies.AskeyWilsonIntegral
public import DLMF.OrthogonalPolynomials.QFamilies.ContinuousBetaIntegrals
public import DLMF.OrthogonalPolynomials.QFamilies.WilsonIntegralLimit

/-!
# The q-Hahn and Askey–Wilson classes

The basic hypergeometric orthogonal polynomials of DLMF §§18.27–18.29: definitions of the
q-Hahn and Askey–Wilson class families, their orthogonality, duality, difference equations,
limits as `q → 1` to the classical families, and the Askey–Wilson asymptotics.
Rogers and Askey–Wilson orthogonality follow from symmetric contour forms of their finite
difference equations. The Askey–Wilson beta integral and the three-term recurrence
determine the full paired-product Rogers norm for complex bases. The continuous q-Hermite
Poisson kernel follows from its tensor recurrence and contraction by the complex base. The
normalized Askey–Wilson integral tends to Wilson's Gamma integral as `q → 1`.
-/
