/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Airy.Asymptotics.OscillatoryRemainders.FunctionRemainders
public import DLMF.Airy.Asymptotics.OscillatoryRemainders.DerivativeRemainders

/-!
# Signed oscillatory Airy remainder bounds

Signed first-neglected-term bounds for the even and odd subseries of the real oscillatory
expansions of `Ai`, `Bi`, `Ai'` and `Bi'` on the negative axis (DLMF §9.7(iii)). The remainders
at `x e^{±iπ/3}` are written as Stieltjes integrals along rays, with nonnegative weights coming
from binomial remainders.

## Main definitions

* `DerivativeRemainders.d`, `DerivativeRemainders.g`: binomial coefficients of `(1+t)^{1/6}` and the
  weight of its remainder.
* `DerivativeRemainders.term`, `DerivativeRemainders.laplaceIntegral`: terms and ray Laplace
  integral of the `Ai'`
  expansion.

## Main results

* `DerivativeRemainders.ray_ratio`: a ray Stieltjes remainder is a damped multiple of the first
  neglected term.
* `DerivativeRemainders.ai_ratio`, `DerivativeRemainders.aiDeriv_ratio`: the `Ai` and `Ai'`
  remainders on `|arg z| ≤ π/3` are `(A + iB)` times the first neglected term with `0 ≤ A ≤ 1`.
* `DerivativeRemainders.airyAi_neg`, `DerivativeRemainders.airyBi_neg`,
  `DerivativeRemainders.airyAiDeriv_neg`, `DerivativeRemainders.airyBiDeriv_neg`: exact even/odd
  decompositions behind DLMF 9.7.9–9.7.12.
* `DerivativeRemainders.binom_remainder`: the `(1+t)^{1/6}` binomial remainder in Stieltjes form.
* `DerivativeRemainders.oscillatory_even`, `DerivativeRemainders.oscillatory_odd`,
  `DerivativeRemainders.oscillatory_even_deriv`, `DerivativeRemainders.oscillatory_odd_deriv`: the
  signed bounds for the even and odd subseries.
* `airy_oscillatory_real_error`: the signed first-neglected-term bound for each real
  oscillatory subseries (DLMF §9.7(iii)).

## Submodules

* `DLMF.Airy.Asymptotics.OscillatoryRemainders.FunctionRemainders`.
* `DLMF.Airy.Asymptotics.OscillatoryRemainders.DerivativeRemainders`.
-/
