/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# The triangular-number identity `2 C(k, 2) + k = k²`

## Main results

* `Nat.choose_two_mul_two_add_self`: `C(k, 2) · 2 + k = k · k`.
* `Nat.choose_two_add_choose_two_add_self`: `C(k, 2) + C(k, 2) + k = k · k`.
-/

public section

namespace Nat

/-- Twice the triangular number `C(k, 2)` plus `k` is `k²`. -/
theorem choose_two_mul_two_add_self (k : ℕ) : k.choose 2 * 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    nlinarith

/-- `C(k, 2) + C(k, 2) + k = k²`. -/
theorem choose_two_add_choose_two_add_self (k : ℕ) : k.choose 2 + k.choose 2 + k = k * k := by
  linarith [choose_two_mul_two_add_self k]

end Nat
