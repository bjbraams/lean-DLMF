/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The derivative of a principal power in logarithmic-derivative form

## Main results

* `HasDerivAt.cpow_const_logDeriv`: `(b^s)' = (s b' / b) b^s` where `b` takes values in the
  slit plane.
-/

public section

open Complex

/-- The derivative of a principal power `b(z)^s`, with `b(z)` in the slit plane, written as
`(s b'(z) / b(z)) b(z)^s`. -/
theorem HasDerivAt.cpow_const_logDeriv {b : ℂ → ℂ} {b' s z : ℂ} (hb : HasDerivAt b b' z)
    (hs : b z ∈ slitPlane) :
    HasDerivAt (fun z => b z ^ s) (s * b' / b z * b z ^ s) z := by
  have h0 : b z ≠ 0 := slitPlane_ne_zero hs
  convert hb.cpow_const (c := s) hs using 1
  rw [cpow_sub _ _ h0, cpow_one]
  field_simp
