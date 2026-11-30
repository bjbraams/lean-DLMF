/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Bridge from the real digamma function to TauCeti

TauCeti defines the real digamma function as `Real.digamma = logDeriv Gamma`
(`TauCeti.Analysis.SpecialFunctions.Gamma.Real`), which is the body `Γ'(x)/Γ(x)` of
`DLMF.Gamma.Real.digamma`. The two functions agree at every real `x`, including the poles
`0, -1, -2, …` where both are `0`. This bridge is kept in its own module so that importing the
real digamma function does not bring TauCeti's `Real.digamma` into scope next to it.

## Main results

* `DLMF.Gamma.Real.digamma_eq_realDigamma`
-/

public section

namespace DLMF.Gamma.Real

/-- The project's real digamma function is TauCeti's `Real.digamma = logDeriv Gamma`, at every
real `x` (including the poles, where both are `0`). -/
theorem digamma_eq_realDigamma : digamma = _root_.Real.digamma := by
  funext x
  rw [_root_.Real.digamma_def, logDeriv_apply, digamma]

end DLMF.Gamma.Real
