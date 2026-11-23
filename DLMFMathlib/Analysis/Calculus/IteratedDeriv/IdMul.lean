/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated derivatives of multiplication by the argument

`iteratedDeriv_id_mul` reduces Mathlib's Leibniz sum to the zeroth and first
derivatives of the identity.
-/

public section

/-- The iterated derivative of `x ↦ x * f x` is the two-term Leibniz sum. -/
theorem iteratedDeriv_id_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜}
    {n : ℕ} {z : 𝕜} (hf : ContDiffAt 𝕜 n f z) :
    iteratedDeriv n (fun x => x * f x) z =
      n * iteratedDeriv (n - 1) f z + z * iteratedDeriv n f z := by
  change iteratedDeriv n (id * f) z = _
  rw [iteratedDeriv_mul contDiff_id.contDiffAt hf]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [iteratedDeriv_id, add_comm]
