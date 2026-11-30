/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Statistical.Basic
public import DLMF.Statistical.ContinuedFraction
public import DLMF.Statistical.IncompleteBeta
public import DLMF.Statistical.IncompleteGamma
public import DLMF.Statistical.MarcumContours
public import DLMF.Statistical.MarcumFixedOrder
public import DLMF.Statistical.MarcumProbability
public import DLMF.Statistical.MarcumQ
public import DLMF.Statistical.MarcumVariableOrder
public import DLMF.Statistical.VonMises

/-!
# Statistical distribution functions (Temme Chapter 11; DLMF §§8.2–8.17)

This area follows Temme, *Special Functions* (1996), Chapter 11, and the parts of DLMF
Chapter 8 that it uses. TauCeti provides the real error function, the real regularized
incomplete Gamma and Beta functions and the standard probability laws.

Foundational layer (`DLMF.Statistical.Basic`):

* `DLMF.Statistical.Basic.IncompleteGamma`: Tricomi's function `γ*(a,z)` (DLMF 8.2.6–8.2.7).
* `DLMF.Statistical.Basic.IncompleteBeta`: the incomplete Beta functions `B_x(a,b)`, `I_x(a,b)`
  with complex parameters (DLMF 8.17.1–8.17.5, 8.17.20–8.17.21), and the bridge to TauCeti.
* `DLMF.Statistical.Basic.VonMises`: the von Mises distribution function (Temme (11.85)–(11.86)).

Theorem layer:

* `DLMF.Statistical.IncompleteGamma`: recurrences and series of `γ(a,z)` and `γ*(a,z)`
  (DLMF 8.2.6, 8.4.12, 8.7.1, 8.8.1, 8.8.13; Temme §11.2).
* `DLMF.Statistical.ContinuedFraction`: convergence of Legendre's continued fraction for
  `Γ(a,x)` for real `a < 1`, `x > 0` (DLMF 8.9.2; Temme §11.2.2).
* `DLMF.Statistical.IncompleteBeta`: the hypergeometric form of `B_x(a,b)` (DLMF 8.17.7).
* `DLMF.Statistical.MarcumQ`: the noncentral chi-squared distribution `P_μ(x,y)` and the Marcum
  function `Q_μ(x,y)`, their recurrences and Bessel integral (Temme (11.61)–(11.65)).
* `DLMF.Statistical.MarcumProbability`: the bridge to TauCeti's noncentral chi-squared law and
  the lower Bessel integral (Temme (11.61)–(11.63)).
* `DLMF.Statistical.MarcumContours`: the vertical contour integrals (Temme (11.67)–(11.69)).
* `DLMF.Statistical.MarcumFixedOrder`: the expansion for large `xy` at fixed order
  (Temme (11.66)–(11.80)).
* `DLMF.Statistical.MarcumVariableOrder`: the expansion uniform in the order
  (Temme (11.81)–(11.83)).
* `DLMF.Statistical.VonMises`: the Fourier and Gaussian expansions of the von Mises distribution
  (Temme (11.87)–(11.89)).
-/
