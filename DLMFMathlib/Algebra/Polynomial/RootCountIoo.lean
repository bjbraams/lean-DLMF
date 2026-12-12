/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic

/-!
# Counting the real roots of a complex polynomial in an open interval

## Main definitions

* `Polynomial.rootCountIoo`: the number of roots, counted with multiplicity, of a complex
  polynomial that lie on the real axis in the open interval `(x, y)`.
-/

public section

namespace Polynomial

/-- The number of zeros of `S` (with multiplicity) in the open real interval `(x, y)`. The zero
polynomial has no roots in Mathlib's convention, so `rootCountIoo 0 x y = 0`. -/
@[expose]
noncomputable def rootCountIoo (S : ℂ[X]) (x y : ℝ) : ℕ :=
  (S.roots.filter fun z => z.im = 0 ∧ x < z.re ∧ z.re < y).card

/-- The defining formula of `rootCountIoo`. -/
theorem rootCountIoo_def (S : ℂ[X]) (x y : ℝ) :
    rootCountIoo S x y = (S.roots.filter fun z => z.im = 0 ∧ x < z.re ∧ z.re < y).card := rfl

end Polynomial
