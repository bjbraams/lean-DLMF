/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.OrthogonalPolynomials.Basic.Classical
public import DLMF.OrthogonalPolynomials.Basic.General
public import DLMF.OrthogonalPolynomials.Basic.Normalization
public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import DLMF.OrthogonalPolynomials.Basic.AskeyWilsonEquation
public import DLMF.OrthogonalPolynomials.Basic.RogersEquation
public import DLMF.OrthogonalPolynomials.Basic.Associated
public import DLMF.OrthogonalPolynomials.Basic.Multivariate
public import DLMF.OrthogonalPolynomials.Basic.UnitCircle

/-!
# Orthogonal polynomials: the foundational layer

The foundational entry point for orthogonal polynomials (DLMF Chapter 18).

* `OrthogonalPolynomials.Basic.Definitions`: the physicists' Hermite, Laguerre, Jacobi,
  Legendre, Gegenbauer and Chebyshev `V`, `W` polynomials.
* `OrthogonalPolynomials.Basic.Classical`: initial values, endpoint values, parity and the
  bridges to Mathlib's Hermite, shifted Legendre and Chebyshev polynomials.
* `OrthogonalPolynomials.Basic.General`: orthogonal polynomials with respect to a measure, the
  three-term recurrence and the Christoffel–Darboux formula (DLMF §18.2).
* `OrthogonalPolynomials.Basic.Normalization`: rescaling, proportionality and uniqueness by
  leading coefficients or squared norms and leading-coefficient signs (DLMF §18.2(iii)).
* `OrthogonalPolynomials.Basic.NormsAndKernels`: squared norms, kernels, moments and Hankel
  determinants (DLMF §18.2).
* `OrthogonalPolynomials.Basic.AskeyScheme`: the Hahn and Wilson classes (DLMF §§18.19–18.26).
* `OrthogonalPolynomials.Basic.QFamilies`: the `q`-families (DLMF §§18.27–18.28).
* `OrthogonalPolynomials.Basic.AskeyWilsonEquation`: the Askey–Wilson spectral equation,
  Laurent inversion and analyticity (DLMF §18.28(ii)).
* `OrthogonalPolynomials.Basic.RogersEquation`: the Rogers spectral equation, Laurent inversion
  and analyticity (DLMF §18.28(v)).
* `OrthogonalPolynomials.Basic.Associated`: associated, Bessel and Pollaczek polynomials, Freud
  weights, Morse functions and exceptional polynomials (DLMF §§18.30, 18.32, 18.34–18.36).
* `OrthogonalPolynomials.Basic.Multivariate`: disk and triangle polynomials (DLMF §18.37).
* `OrthogonalPolynomials.Basic.UnitCircle`: orthogonal polynomials on the unit circle, Verblunsky
  coefficients and the Szegő–Askey polynomials (DLMF §18.33).
-/
