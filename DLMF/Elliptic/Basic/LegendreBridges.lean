/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elliptic.Basic.Integrals
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

/-!
# Bridges from the real Legendre integrals to TauCeti

The real Legendre integrals of `DLMF.Elliptic.Basic.Integrals` use the parameter `m = k²`
(DLMF 19.2.4–19.2.7 with `k² = m`), while TauCeti's `TauCeti.Real.legendreF`, `legendreE`,
`legendrePi`, `legendreK`, `legendreEc` and `legendrePic` use the modulus `k`. The integrands
agree after `m = k²`, so the bridges hold for every real `k` and amplitude `φ`, including the
totalized values where the integrals diverge.

## Main results

* `Real.incompleteEllipticFOfParameter_sq_eq_legendreF`,
  `Real.incompleteEllipticEOfParameter_sq_eq_legendreE`,
  `Real.incompleteEllipticPiOfParameter_sq_eq_legendrePi`: the incomplete integrals.
* `Real.completeEllipticKOfParameter_sq_eq_legendreK`,
  `Real.completeEllipticEOfParameter_sq_eq_legendreEc`,
  `Real.completeEllipticPiOfParameter_sq_eq_legendrePic`: the complete integrals.
* `Real.completeEllipticKOfParameter_eq_legendreK_sqrt`,
  `Real.completeEllipticEOfParameter_eq_legendreEc_sqrt`: the parameter form for `0 ≤ m`.
-/

public section

open Real

namespace DLMF.EllipticIntegrals

/-- `F(φ | k²) = F(φ, k)`: the parameter form of the first kind is TauCeti's modulus form. -/
theorem Real.incompleteEllipticFOfParameter_sq_eq_legendreF (φ k : ℝ) :
    Real.incompleteEllipticFOfParameter φ (k ^ 2) = TauCeti.Real.legendreF φ k := by
  rw [Real.incompleteEllipticFOfParameter, TauCeti.Real.legendreF_def]
  norm_num

/-- `E(φ | k²) = E(φ, k)`: the parameter form of the second kind is TauCeti's modulus form. -/
theorem Real.incompleteEllipticEOfParameter_sq_eq_legendreE (φ k : ℝ) :
    Real.incompleteEllipticEOfParameter φ (k ^ 2) = TauCeti.Real.legendreE φ k := by
  rw [Real.incompleteEllipticEOfParameter, TauCeti.Real.legendreE_def]

/-- `Π(φ, α², k²) = Π(φ, k, α²)`: DLMF's argument order (amplitude, characteristic, parameter)
against TauCeti's (amplitude, modulus, characteristic). -/
theorem Real.incompleteEllipticPiOfParameter_sq_eq_legendrePi (φ α2 k : ℝ) :
    Real.incompleteEllipticPiOfParameter φ α2 (k ^ 2) = TauCeti.Real.legendrePi φ k α2 := by
  rw [Real.incompleteEllipticPiOfParameter, TauCeti.Real.legendrePi_def]
  simp only [piIntegrand]
  norm_num

/-- `K(k²)` in parameter form is TauCeti's `legendreK k`. -/
theorem Real.completeEllipticKOfParameter_sq_eq_legendreK (k : ℝ) :
    Real.completeEllipticKOfParameter (k ^ 2) = TauCeti.Real.legendreK k := by
  rw [Real.completeEllipticKOfParameter, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  norm_num

/-- `E(k²)` in parameter form is TauCeti's `legendreEc k`. -/
theorem Real.completeEllipticEOfParameter_sq_eq_legendreEc (k : ℝ) :
    Real.completeEllipticEOfParameter (k ^ 2) = TauCeti.Real.legendreEc k := by
  rw [Real.completeEllipticEOfParameter, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]

/-- `Π(α², k²)` in parameter form is TauCeti's `legendrePic k α²`. -/
theorem Real.completeEllipticPiOfParameter_sq_eq_legendrePic (α2 k : ℝ) :
    Real.completeEllipticPiOfParameter α2 (k ^ 2) = TauCeti.Real.legendrePic k α2 := by
  rw [Real.completeEllipticPiOfParameter, TauCeti.Real.legendrePic_def,
    Real.incompleteEllipticPiOfParameter_sq_eq_legendrePi]

/-- For `0 ≤ m`, `K(m) = legendreK √m`. -/
theorem Real.completeEllipticKOfParameter_eq_legendreK_sqrt {m : ℝ} (hm : 0 ≤ m) :
    Real.completeEllipticKOfParameter m = TauCeti.Real.legendreK (√m) := by
  rw [← Real.completeEllipticKOfParameter_sq_eq_legendreK, Real.sq_sqrt hm]

/-- For `0 ≤ m`, `E(m) = legendreEc √m`. -/
theorem Real.completeEllipticEOfParameter_eq_legendreEc_sqrt {m : ℝ} (hm : 0 ≤ m) :
    Real.completeEllipticEOfParameter m = TauCeti.Real.legendreEc (√m) := by
  rw [← Real.completeEllipticEOfParameter_sq_eq_legendreEc, Real.sq_sqrt hm]

end DLMF.EllipticIntegrals
