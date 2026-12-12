/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Base inversion and reversal of finite `q`-Pochhammer products

For elements `a`, `q` of a field, the finite products `∏_{k<n} (1 - a qᵏ)` satisfy the base
inversion and reversal identities of DLMF 17.2.7 and 17.2.9.

## Main results

* `Finset.prod_range_one_sub_mul_inv_pow`:
  `∏_{k<n} (1 - a q⁻ᵏ) = ∏_{k<n} (1 - a⁻¹ qᵏ) · (-a)ⁿ · q^{-C(n,2)}`.
* `Finset.prod_range_one_sub_mul_pow_reverse`:
  `∏_{k<n} (1 - a qᵏ) = ∏_{k<n} (1 - (q^{1-n}/a) qᵏ) · (-a)ⁿ · q^{C(n,2)}`.
-/

public section

namespace Finset

variable {K : Type*} [Field K]

/-- Base inversion of a finite `q`-Pochhammer product:
`∏_{k<n} (1 - a q⁻ᵏ) = ∏_{k<n} (1 - a⁻¹ qᵏ) · (-a)ⁿ · q^{-C(n,2)}` for `a, q ≠ 0`. -/
theorem prod_range_one_sub_mul_inv_pow {a q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    ∏ k ∈ range n, (1 - a * q⁻¹ ^ k) =
      (∏ k ∈ range n, (1 - a⁻¹ * q ^ k)) * (-a) ^ n * q ^ (-(n.choose 2 : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      simpa [Nat.add_comm] using (Nat.choose_succ_succ' n 1)
    rw [prod_range_succ, prod_range_succ, ih, hc]
    simp only [Nat.cast_add, neg_add, zpow_add₀ hq, zpow_neg, zpow_natCast, pow_succ, inv_pow]
    field_simp
    ring

/-- Reversal of a finite `q`-Pochhammer product:
`∏_{k<n} (1 - a qᵏ) = ∏_{k<n} (1 - (q^{1-n}/a) qᵏ) · (-a)ⁿ · q^{C(n,2)}` for `a, q ≠ 0`. -/
theorem prod_range_one_sub_mul_pow_reverse {a q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    ∏ k ∈ range n, (1 - a * q ^ k) =
      (∏ k ∈ range n, (1 - q ^ (1 - (n : ℤ)) / a * q ^ k)) * (-a) ^ n * q ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      simpa [Nat.add_comm] using (Nat.choose_succ_succ' n 1)
    have harg : ∀ k : ℕ, q ^ (1 - ((n + 1 : ℕ) : ℤ)) / a * q ^ (k + 1) =
        q ^ (1 - (n : ℤ)) / a * q ^ k := fun k => by
      rw [show 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega, show 1 - (n : ℤ) = -(n : ℤ) + 1 by ring,
        zpow_add₀ hq, zpow_one, pow_succ]
      field_simp
    rw [prod_range_succ, ih,
      prod_range_succ' (fun k => 1 - q ^ (1 - ((n + 1 : ℕ) : ℤ)) / a * q ^ k), hc, pow_add,
      pow_succ]
    simp only [harg]
    rw [show 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega]
    simp only [zpow_neg, zpow_natCast, pow_zero, mul_one]
    field_simp
    ring

end Finset
