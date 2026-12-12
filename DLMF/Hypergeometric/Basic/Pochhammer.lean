/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import DLMFMathlib.RingTheory.Polynomial.PochhammerEval

/-!
# Pochhammer symbols and elementary finite-product identities

## Main definitions

* `pochhammer`: the Pochhammer symbol `(a)_n`.

## Main results

* `pochhammer_zero`, `pochhammer_succ`: `(a)_0 = 1` and `(a)_{n+1} = (a)_n (a + n)`, DLMF 5.2.4.
* `conj_pochhammer`: `conj((a)_n) = (conj a)_n`.
* `pochhammer_neg_nat_eq_zero`: vanishing at negative integers, DLMF 5.2.7.
* `pochhammer_add`, `pochhammer_add_eq_sum`: concatenation and the binomial theorem for rising
  factorials.
* `sum_pochhammer_neg_nat_div_factorial_mul_pow`: `∑ₖ (-n)ₖ yᵏ / k! = (1 - y)ⁿ`.
* `pochhammer_reflect`, `pochhammer_one_sub_sub_mul`: reflection identities.
* `pochhammer_ne_zero_of_not_neg_nat`, `pochhammer_ne_zero_of_le`: nonvanishing.
* `pochhammer_nat_succ_eq_choose_mul_factorial`, `pochhammer_half`,
  `pochhammer_three_halves_factorial`: values at `n + 1`, `1/2` and `3/2` in factorials.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval

namespace DLMF.Hypergeometric

/-- The `n`-th Pochhammer symbol `(a)_n`. -/
abbrev pochhammer (a : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval a

/-- The defining equation of `pochhammer`. -/
theorem pochhammer_def (a : ℂ) (n : ℕ) :
    pochhammer a n = ((ascPochhammer ℂ n).eval a : ℂ) := rfl

/-- `(a)₀ = 1`, DLMF 5.2.4. -/
@[dlmf 5.2.E4]
theorem pochhammer_zero (a : ℂ) : pochhammer a 0 = 1 := by simp [pochhammer]

/-- `(a)₁ = a`. -/
theorem pochhammer_one (a : ℂ) : pochhammer a 1 = a := by simp [pochhammer]

/-- The recurrence `(a)ₙ₊₁ = (a)ₙ (a + n)`, DLMF 5.2.4. -/
@[dlmf 5.2.E4]
theorem pochhammer_succ (a : ℂ) (n : ℕ) : pochhammer a (n + 1) = pochhammer a n * (a + n) :=
  ascPochhammer_succ_eval n a

open scoped ComplexConjugate in
/-- Complex conjugation commutes with the Pochhammer symbol: `conj((a)_n) = (conj a)_n`. -/
theorem conj_pochhammer (a : ℂ) (n : ℕ) : conj (pochhammer a n) = pochhammer (conj a) n := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih => rw [pochhammer_succ, pochhammer_succ, map_mul, ih, map_add, map_natCast]

/-- `(1)ₙ = n!`. -/
theorem pochhammer_nat_one (n : ℕ) : pochhammer (1 : ℂ) n = n ! := by
  simp [pochhammer, ascPochhammer_eval_one]

/-- `(2)ₙ = (n + 1)!`. -/
theorem pochhammer_nat_two (n : ℕ) : pochhammer (2 : ℂ) n = ((n + 1)! : ℂ) := by
  unfold pochhammer
  rw [show (2 : ℂ) = ↑(2 : ℕ) by simp, ascPochhammer_nat_eq_natCast_ascFactorial]
  simp [Nat.ascFactorial_eq_div (n := 1) n, Nat.factorial_one, add_comm]

/-- `(0)ₙ₊₁ = 0`. -/
theorem pochhammer_zero_succ (n : ℕ) : pochhammer (0 : ℂ) (n + 1) = 0 := by
  rw [pochhammer, (ascPochhammer_eval_eq_zero_iff _ _).2]
  exact ⟨0, Nat.succ_pos n, by simp⟩

/-- `(a)ₙ ≠ 0` when `a` is not a nonpositive integer. -/
theorem pochhammer_ne_zero_of_not_neg_nat {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) (n : ℕ) :
    pochhammer a n ≠ 0 := by
  intro h
  obtain ⟨k, hk, hk'⟩ := (ascPochhammer_eval_eq_zero_iff (R := ℂ) n a).1 h
  exact ha k (neg_eq_iff_eq_neg.mp hk'.symm)

/-- Pochhammer symbols at points of positive real part do not vanish. -/
theorem pochhammer_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (k : ℕ) : pochhammer z k ≠ 0 :=
  pochhammer_ne_zero_of_not_neg_nat (fun j h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) k

/-- `Γ(α + k) = (α)ₖ Γ(α)` whenever `α` is not a nonpositive integer. This is stronger than
`Gamma_add_nat_eq_pochhammer_mul_Gamma`, which assumes `Re α > 0`; some hypothesis is needed,
since for `α = -n` with `n < k` the left side is `Γ(k - n) ≠ 0` while `(α)ₖ = 0`. -/
theorem Gamma_add_nat_eq_pochhammer_mul_Gamma' {α : ℂ} (hα : ∀ m : ℕ, α ≠ -m) (k : ℕ) :
    Complex.Gamma (α + k) = pochhammer α k * Complex.Gamma α :=
  (div_eq_iff (Complex.Gamma_ne_zero hα)).mp (Complex.Gamma_add_nat_div_Gamma_eq α hα)

/-- `Γ(α + k) = (α)ₖ Γ(α)` for `Re α > 0`. -/
theorem Gamma_add_nat_eq_pochhammer_mul_Gamma {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    Complex.Gamma (α + k) = pochhammer α k * Complex.Gamma α :=
  Gamma_add_nat_eq_pochhammer_mul_Gamma' (fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) k

/-- Concatenation of Pochhammer symbols: `(a)_{n+m} = (a)_n (a+n)_m`. -/
theorem pochhammer_add (a : ℂ) (n m : ℕ) : pochhammer a (n + m) = pochhammer a n *
    pochhammer (a + n) m := by
  simp [pochhammer, ← ascPochhammer_mul, eval_comp]

/-- Binomial theorem for rising factorials: `(a + b)_N = ∑ C(N,m) (a)_m (b)_{N-m}`. -/
theorem pochhammer_add_eq_sum (a b : ℂ) (N : ℕ) :
    pochhammer (a + b) N = ∑ m ∈ Finset.range (N + 1), (N.choose m : ℂ) * pochhammer a m *
        pochhammer b (N - m) :=
  ascPochhammer_eval_add_eq_sum_range a b N

/-- Distributing a power over the factors of a Pochhammer symbol. -/
theorem pochhammer_mul_pow (c t : ℂ) (k : ℕ) :
    pochhammer c k * t ^ k = ∏ j ∈ Finset.range k, ((c + j) * t) := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih => rw [pochhammer_succ, Finset.prod_range_succ, ← ih]; ring

/-- `(-n)ₖ = (-1)^k n (n - 1) ⋯ (n - k + 1)`, the descending factorial with sign. -/
theorem pochhammer_neg_coe_nat (n k : ℕ) :
    pochhammer (-(n : ℂ)) k = (-1 : ℂ) ^ k * n.descFactorial k := by
  rw [pochhammer, ascPochhammer_eval_neg_eq_descPochhammer ℂ (n : ℂ) k,
    descPochhammer_eval_eq_descFactorial ℂ n k]

/-- Binomial theorem in Pochhammer form: `∑ₖ (-n)ₖ yᵏ / k! = (1 - y)ⁿ`. -/
theorem sum_pochhammer_neg_nat_div_factorial_mul_pow (n : ℕ) (y : ℂ) :
    ∑ k ∈ Finset.range (n + 1), pochhammer (-(n : ℂ)) k / k ! * y ^ k = (1 - y) ^ n := by
  rw [sub_eq_add_neg, add_comm (1 : ℂ), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [pochhammer_neg_coe_nat, Nat.descFactorial_eq_factorial_mul_choose, one_pow, neg_pow y]
  push_cast
  field_simp

/-- `(-n)ₖ = 0` for `k > n`, DLMF 5.2.7. -/
@[dlmf 5.2.E7]
theorem pochhammer_neg_nat_eq_zero {n k : ℕ} (h : n < k) : pochhammer (-(n : ℂ)) k = 0 :=
  ascPochhammer_eval_neg_natCast_of_lt h

/-- `(3/2)ₙ = (2n + 1) (1/2)ₙ`. -/
theorem pochhammer_three_halves_eq (n : ℕ) :
    pochhammer (3 / 2 : ℂ) n = (2 * n + 1 : ℂ) * pochhammer (1 / 2) n := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, pochhammer_succ, ih]
    push_cast
    ring

/-- Mathlib's left Pochhammer recurrence in the project's notation. -/
theorem pochhammer_succ_left (a : ℂ) (n : ℕ) : pochhammer a (n + 1) = a * pochhammer (a + 1) n := by
  simp [pochhammer, ascPochhammer_succ_left, Polynomial.eval_comp]

/-- Reflection of a Pochhammer symbol: `(1 - y - m)_m = (-1)^m (y)_m`. -/
theorem pochhammer_reflect (y : ℂ) (m : ℕ) : pochhammer (1 - y - m) m = (-1 : ℂ) ^ m *
    pochhammer y m :=
  ascPochhammer_eval_one_sub_sub y m

/-- `(1-x-m)_{m-j} = (-1)^{m-j} (x)_m / (x)_j` in multiplied-out form. -/
theorem pochhammer_one_sub_sub_mul {x : ℂ} {m j : ℕ} (hj : j ≤ m) :
    pochhammer x j * pochhammer (1 - x - m) (m - j) = (-1 : ℂ) ^ (m - j) * pochhammer x m := by
  have h := pochhammer_reflect (x + j) (m - j)
  rw [show 1 - (x + j) - ((m - j : ℕ) : ℂ) = 1 - x - m by push_cast [hj]; ring] at h
  rw [h, show pochhammer x m = pochhammer x (j + (m - j)) by rw [Nat.add_sub_cancel' hj],
                                                               pochhammer_add]
  ring

/-- If `(x)_N ≠ 0` then `(x)_k ≠ 0` for every `k ≤ N`. -/
theorem pochhammer_ne_zero_of_le {x : ℂ} {N k : ℕ} (hk : k ≤ N) (h : pochhammer x N ≠ 0) :
    pochhammer x k ≠ 0 := by
  intro h0
  apply h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pochhammer_add, h0, zero_mul]

/-- A nonnegative integer shift of a regular parameter gives a polynomial in the coefficient
index. -/
theorem pochhammer_add_nat_div_eq_polynomial_eval (b : ℂ)
    (hb : ∀ k : ℕ, b ≠ -k) (m n : ℕ) :
    pochhammer (b + m) n / pochhammer b n =
      ((ascPochhammer ℂ m).comp (X + C b) * C (pochhammer b m)⁻¹).eval (n : ℂ) := by
  have heval (a : ℂ) (k : ℕ) : (ascPochhammer ℂ k).eval a = pochhammer a k := rfl
  rw [eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_C, add_comm (n : ℂ), heval,
    ← div_eq_mul_inv, div_eq_div_iff (pochhammer_ne_zero_of_not_neg_nat hb n)
      (pochhammer_ne_zero_of_not_neg_nat hb m), mul_comm _ (pochhammer b m),
    ← pochhammer_add, add_comm m n, pochhammer_add, mul_comm]

/-- `(n + 1)_k = C(n + k, n) k!` for natural numbers `n` and `k`. -/
theorem pochhammer_nat_succ_eq_choose_mul_factorial (n k : ℕ) :
    pochhammer ((n : ℂ) + 1) k = (n + k).choose n * k ! := by
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpoch : (n ! : ℂ) * pochhammer ((n : ℂ) + 1) k = (n + k)! := by
    simpa [pochhammer] using factorial_mul_ascPochhammer ℂ n k
  have hch : ((n + k).choose n : ℂ) * n ! * k ! = (n + k)! := by
    have h := congrArg (Nat.cast : ℕ → ℂ)
      (Nat.choose_mul_factorial_mul_factorial (show n ≤ n + k by omega))
    simpa [Nat.add_sub_cancel_left] using h
  apply mul_left_cancel₀ hn
  calc
    (n ! : ℂ) * pochhammer ((n : ℂ) + 1) k = (n + k)! := hpoch
    _ = ((n + k).choose n : ℂ) * n ! * k ! := hch.symm
    _ = n ! * ((n + k).choose n * k !) := by ring

/-- `(1/2)_k = (2k)! / (4^k k!)`. -/
theorem pochhammer_half (k : ℕ) :
    pochhammer (1 / 2 : ℂ) k = (2 * k).factorial / (4 ^ k * k.factorial : ℂ) := by
  have hmul : pochhammer (1 / 2 : ℂ) k * (4 ^ k * (k.factorial : ℂ)) =
      ((2 * k).factorial : ℂ) := by
    induction k with
    | zero => simp [pochhammer]
    | succ k ih =>
      rw [pochhammer_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
      push_cast
      rw [← ih]
      ring
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero)), hmul]

/-- `(3/2)_k = (2k + 1)! / (4^k k!)`. -/
theorem pochhammer_three_halves_factorial (k : ℕ) :
    pochhammer (3 / 2 : ℂ) k = (2 * k + 1).factorial / (4 ^ k * k.factorial : ℂ) := by
  rw [pochhammer_three_halves_eq, pochhammer_half, Nat.factorial_succ]
  push_cast
  ring

end DLMF.Hypergeometric
