/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.IncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import DLMF.Confluent.Basic.KummerProperties

/-!
# The lower incomplete gamma function and TauCeti's

## Main results

* `lowerIncompleteGamma_eq_complexLowerIncompleteGamma`: the lower incomplete gamma function
  `z^s/s · M(s, s+1, -z)` (DLMF 13.6.5) is TauCeti's `Complex.lowerIncompleteGamma` for `s`
  away from `0, -1, -2, …`.

## Implementation notes

TauCeti's module also declares `Complex.tricomiIncompleteGamma`, which clashes with
`DLMF.Statistical.tricomiIncompleteGamma` in files that open both namespaces; this bridge is
therefore kept in its own module.
-/

public section

open Complex
open DLMF.Hypergeometric

namespace DLMF.Confluent

/-- The lower incomplete Gamma function `z^s/s · M(s, s+1, -z)` (DLMF 13.6.5) is TauCeti's
`Complex.lowerIncompleteGamma s z = Γ(s) z^s γ*(s, z)` (DLMF 8.2.4, 8.2.6) for `s` away from
`0, -1, -2, …`, by Kummer's transformation `M(s, s+1, -z) = e^{-z} M(1, s+1, z)`. -/
theorem lowerIncompleteGamma_eq_complexLowerIncompleteGamma {s : ℂ} (hs : ∀ k : ℕ, s ≠ -k)
    (z : ℂ) : lowerIncompleteGamma s z = Complex.lowerIncompleteGamma s z := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : ∀ k : ℕ, s + 1 ≠ -k := fun k hk => hs (k + 1) (by push_cast; linear_combination hk)
  rw [lowerIncompleteGamma, Complex.lowerIncompleteGamma_def, Complex.regularizedGamma_def,
    Complex.tricomiIncompleteGamma_def, kummerM_kummer_transform hs1,
    show s + 1 - s = 1 by ring, neg_neg, kummerM_eq_mul_regularizedHGFun hs1,
    Complex.Gamma_add_one s hs0]
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  field_simp

end DLMF.Confluent
