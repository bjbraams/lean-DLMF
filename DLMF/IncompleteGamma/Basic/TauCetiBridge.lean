/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower

/-!
# Bridges from the Chapter 8 definitions to TauCeti

TauCeti defines Tricomi's function `Complex.tricomiIncompleteGamma a z = e^{-z} 𝐌(1, a+1, z)`,
the regularized `Complex.regularizedGamma a z = z^a γ*(a, z)` and
`Complex.regularizedGammaQ a z = 1 - P(a, z)` with the same bodies as the project's
`DLMF.Statistical.tricomiIncompleteGamma`, `DLMF.Confluent.regularizedGamma` and
`DLMF.Confluent.regularizedIncompleteGammaQ` (DLMF 8.2.4–8.2.7). The functions agree everywhere,
including the junk values at the parameter poles.

## Main results

* `tricomiIncompleteGamma_eq_complexTricomiIncompleteGamma`
* `regularizedGamma_eq_complexRegularizedGamma`
* `regularizedIncompleteGammaQ_eq_complexRegularizedGammaQ`
-/

public section

namespace DLMF.Confluent

/-- The project's Tricomi function `γ*(a, z) = e^{-z} 𝐌(1, a+1, z)` (DLMF 8.2.7) is TauCeti's
`Complex.tricomiIncompleteGamma`, for all complex `a` and `z`. -/
theorem tricomiIncompleteGamma_eq_complexTricomiIncompleteGamma :
    DLMF.Statistical.tricomiIncompleteGamma = Complex.tricomiIncompleteGamma := by
  funext a z
  rw [Complex.tricomiIncompleteGamma_def]
  rfl

/-- The continued `P(a, z) = z^a γ*(a, z)` (DLMF 8.2.4, 8.2.6) is TauCeti's
`Complex.regularizedGamma`, for all complex `a` and `z`. -/
theorem regularizedGamma_eq_complexRegularizedGamma :
    regularizedGamma = Complex.regularizedGamma := by
  funext a z
  rw [Complex.regularizedGamma_def, ← tricomiIncompleteGamma_eq_complexTricomiIncompleteGamma]
  rfl

/-- The continued `Q(a, z) = 1 - P(a, z)` (DLMF 8.2.4) is TauCeti's `Complex.regularizedGammaQ`,
for all complex `a` and `z`. -/
theorem regularizedIncompleteGammaQ_eq_complexRegularizedGammaQ :
    regularizedIncompleteGammaQ = Complex.regularizedGammaQ := by
  funext a z
  rw [Complex.regularizedGammaQ_def, ← regularizedGamma_eq_complexRegularizedGamma]
  rfl

end DLMF.Confluent
