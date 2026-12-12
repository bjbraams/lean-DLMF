/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.PSeries

/-!
# Shifted p-series

The shifted real p-series `∑ₙ 1 / (n + 1) ^ p` over `n : ℕ` converges if and only if `1 < p`.
This is `Real.summable_one_div_nat_pow` after the index shift `n ↦ n + 1`, which avoids the
term at `n = 0`.
-/

public section

namespace Real

/-- The shifted p-series `∑ₙ 1 / (n + 1) ^ p` converges if and only if `1 < p`. -/
theorem summable_one_div_nat_add_one_pow {p : ℕ} :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) ↔ 1 < p := by
  rw [← summable_one_div_nat_pow, ← summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ p) 1]
  simp only [Nat.cast_add, Nat.cast_one]

end Real
