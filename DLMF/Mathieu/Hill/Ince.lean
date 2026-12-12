/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.InceSeries
public import DLMF.Mathieu.Hill.IncePolynomials
public import DLMF.Mathieu.Hill.InceSpecPredicates
public import DLMF.Mathieu.Hill.ParaboloidalWave

/-!
# The equations of Whittaker–Hill and Ince (DLMF §28.31)

Statements of DLMF §28.31 for the definitions in `DLMF.Mathieu.Hill.Basic`, collected from:

* `DLMF.Mathieu.Hill.InceSeries`: the Fourier-series solutions of Ince's equation 28.31.3 and
  their coefficient recurrences (28.31.4–28.31.9);
* `DLMF.Mathieu.Hill.IncePolynomials`: the Ince polynomials `C_p^m`, `S_p^m` and their
  eigenvalues `a_p^m`, `b_p^m` (28.31.10–28.31.15);
* `DLMF.Mathieu.Hill.InceSpecPredicates`: the characterizing properties of the Ince
  polynomials as the structures `IsInceCosSpec`, `IsInceSinSpec`;
* `DLMF.Mathieu.Hill.ParaboloidalWave`: the paraboloidal wave functions `hc_p^m`, `hs_p^m`
  (28.31.19–28.31.24 and the asymptotic behaviour).

The reduction of the Whittaker–Hill equation 28.31.1 to Ince's equation 28.31.3 (28.31.2,
`isWhittakerHillSolution_iff_isInceSolution`) and the differential equation of the
paraboloidal wave functions (28.31.18, `paraboloidal_isWhittakerHillSolution`) are in
`DLMF.Mathieu.Basic.InceEquation`.
-/
