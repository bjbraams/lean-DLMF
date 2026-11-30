/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic

/-!
# Airy functions: bridge to TauCeti

TauCeti defines `TauCeti.airyAi` and `TauCeti.airyBi` through the same regularized `₀F̃₁`
series as `DLMF.Airy.airyAi` and `DLMF.Airy.airyBi` (DLMF 9.4.1, 9.4.3), with the constants
written as complex powers `3^{-2/3}`, `3^{-4/3}`, `3^{-1/6} = √3·3^{-2/3}` and
`3^{-5/6} = √3·3^{-4/3}`. The two pairs agree on all of `ℂ`.

## Main results

* `airyAi_eq_tauCeti_airyAi`: `airyAi z = TauCeti.airyAi z` for every complex `z`.
* `airyBi_eq_tauCeti_airyBi`: `airyBi z = TauCeti.airyBi z` for every complex `z`.
-/

public section

noncomputable section

open Complex

namespace DLMF.Airy

/-- The real power `3^a`, cast to `ℂ`, is the principal complex power `3^a`. -/
private theorem three_rpow_ofReal (a : ℝ) : (((3 : ℝ) ^ a : ℝ) : ℂ) = (3 : ℂ) ^ (a : ℂ) := by
  rw [ofReal_cpow (by norm_num)]
  push_cast
  rfl

/-- The DLMF Airy function `Ai` is TauCeti's `airyAi`, for every complex `z`. -/
theorem airyAi_eq_tauCeti_airyAi (z : ℂ) : airyAi z = TauCeti.airyAi z := by
  rw [airyAi, airyF, airyG, TauCeti.airyAi_def, three_rpow_ofReal, three_rpow_ofReal]
  simp only [Multiset.empty_eq_zero, ofReal_neg, ofReal_div, ofReal_ofNat, neg_div]
  ring

/-- The DLMF Airy function `Bi` is TauCeti's `airyBi`, for every complex `z`. -/
theorem airyBi_eq_tauCeti_airyBi (z : ℂ) : airyBi z = TauCeti.airyBi z := by
  have h₁ : (Real.sqrt 3 : ℂ) * (((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) = (3 : ℂ) ^ (-1 / 6 : ℂ) := by
    rw [← ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), three_rpow_ofReal]
    norm_num
  have h₂ : (Real.sqrt 3 : ℂ) * (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) = (3 : ℂ) ^ (-5 / 6 : ℂ) := by
    rw [← ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), three_rpow_ofReal]
    norm_num
  rw [airyBi, airyF, airyG, TauCeti.airyBi_def, mul_add, ← mul_assoc, ← mul_assoc, h₁, h₂]
  simp only [Multiset.empty_eq_zero]
  ring

end DLMF.Airy
