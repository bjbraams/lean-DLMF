/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Bell
public import DLMF.Combinatorics.Bell.GeneratingFunctions

/-!
# The Bell saddle equation and coefficient normalization

The saddle `value n` satisfies `N log N = n` with `N ≥ 1`, and its logarithm tends to infinity.
The coefficient of degree `n` in `exp(exp z)` is normalized as `e Bₙ / n!`, where `Bₙ` is the
Bell number.
-/

public noncomputable section

open Filter Real
open scoped Topology

namespace DLMF.Combinatorics.BellSaddle

/-- The positive exact saddle `N log N=n`. Olver, Chapter 9, §3, pp. 329–331. -/
@[expose]
def value (n : ℕ) : ℝ := (existsUnique_mul_log_eq (Nat.cast_nonneg n)).choose

/-- The saddle is at least one and solves its exact equation. -/
theorem value_spec (n : ℕ) : 1 ≤ value n ∧ value n * Real.log (value n) = n :=
  (existsUnique_mul_log_eq (Nat.cast_nonneg n)).choose_spec.1

/-- The actual coefficient of `exp(exp z)` in terms of the canonical Bell number.
Olver, Chapter 9, §3, pp. 329–331. -/
@[expose]
def coefficient (n : ℕ) : ℝ := Real.exp 1 * Nat.bell n / n.factorial

/-- The defining Bell normalization of the entire-function coefficient. -/
theorem coefficient_def (n : ℕ) :
    coefficient n = Real.exp 1 * Nat.bell n / n.factorial := rfl

/-- The exact Bell saddle tends to infinity with the coefficient index. -/
private theorem tendsto_value_atTop : Tendsto value atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (B * log B))] with n hn
  by_contra! h
  have hv := value_spec n
  have hVB : value n ≤ B := h.le.trans (le_max_left _ _)
  have he := mul_le_mul hVB (Real.log_le_log (zero_lt_one.trans_le hv.1) hVB)
    (Real.log_nonneg hv.1) (zero_le_one.trans hB)
  rw [hv.2] at he
  exact hn.not_ge he

/-- The logarithm of the exact saddle tends to infinity with the coefficient index. -/
theorem tendsto_log_value_atTop : Tendsto (fun n => log (value n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_value_atTop

end DLMF.Combinatorics.BellSaddle
