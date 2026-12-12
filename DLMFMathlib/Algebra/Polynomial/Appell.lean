/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Appell sequences of rational polynomials

A sequence of rational polynomials `Pₙ` with `P₀ = 1` and `Pₙ₊₁' = (n + 1) Pₙ` is an Appell
sequence; the Bernoulli and Euler polynomials are the basic examples. This file proves the
binomial (Appell) property `Pₙ(x + h) = ∑ₖ (n choose k) Pₖ(x) hⁿ⁻ᵏ` at points of any
`ℚ`-algebra, and the bridge between complex and real evaluation of a rational polynomial at a
real point.

## Main results

* `Polynomial.aeval_ofReal_eq_eval_map`: complex evaluation of a rational polynomial at a real
  point is real evaluation.
* `Polynomial.iterate_derivative_appell`, `Polynomial.hasseDeriv_appell`: iterated and Hasse
  derivatives of an Appell sequence.
* `Polynomial.hasseDeriv_appell_eq_zero_of_lt`: the Hasse derivatives of order above `n`
  of `Pₙ` vanish.
* `Polynomial.aeval_add_appell`: the binomial property of an Appell sequence.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

/-- Complex evaluation of a rational polynomial at a real point is the real evaluation. -/
theorem aeval_ofReal_eq_eval_map (p : ℚ[X]) (x : ℝ) :
    aeval (x : ℂ) p = ((p.map (algebraMap ℚ ℝ)).eval x : ℝ) := by
  have h := Polynomial.aeval_algebraMap_apply (R := ℚ) (A := ℝ) (B := ℂ) x p
  rw [show (algebraMap ℝ ℂ) x = (x : ℂ) from rfl] at h
  rw [h, aeval_def, eval₂_eq_eval_map]; rfl

/-- Iterated derivatives of an Appell sequence `Pₙ₊₁' = (n + 1) Pₙ`:
`Pₘ₊ₖ⁽ᵏ⁾ = (m + k)ₖ Pₘ` with the falling factorial `(m + k)ₖ`. -/
theorem iterate_derivative_appell (P : ℕ → ℚ[X])
    (hP : ∀ n, derivative (P (n + 1)) = ((n : ℚ[X]) + 1) * P n) (k m : ℕ) :
    derivative^[k] (P (m + k)) = ((m + k).descFactorial k : ℚ[X]) * P m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show m + (k + 1) = (m + k) + 1 by ring, hP,
      show ((m + k : ℕ) : ℚ[X]) + 1 = ((m + k + 1 : ℕ) : ℚ[X]) by push_cast; ring,
      iterate_derivative_natCast_mul, ih, Nat.succ_descFactorial_succ]
    push_cast; ring

/-- Hasse derivatives of an Appell sequence: `D⁽ᵏ⁾ Pₘ₊ₖ = (m + k choose k) Pₘ`. -/
theorem hasseDeriv_appell (P : ℕ → ℚ[X])
    (hP : ∀ n, derivative (P (n + 1)) = ((n : ℚ[X]) + 1) * P n) (k m : ℕ) :
    hasseDeriv k (P (m + k)) = ((m + k).choose k : ℚ[X]) * P m := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℚ) (k := k)) (P (m + k))
  rw [iterate_derivative_appell P hP, Nat.descFactorial_eq_factorial_mul_choose] at h
  simp only [LinearMap.smul_apply] at h
  have hk : (k ! : ℚ) ≠ 0 := by positivity
  apply smul_right_injective ℚ[X] hk
  simp only
  rw [Nat.cast_smul_eq_nsmul ℚ, h, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]
  push_cast; ring

/-- The Hasse derivatives of order `k > n` of the member `Pₙ` of an Appell sequence vanish. -/
theorem hasseDeriv_appell_eq_zero_of_lt (P : ℕ → ℚ[X]) (h0 : P 0 = 1)
    (hP : ∀ n, derivative (P (n + 1)) = ((n : ℚ[X]) + 1) * P n) {k n : ℕ} (hk : n < k) :
    hasseDeriv k (P n) = 0 := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℚ) (k := k)) (P n)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have : derivative^[n + j + 1] (P n) = 0 := by
    rw [show n + j + 1 = (j + 1) + n by ring, Function.iterate_add_apply,
      show P n = P (0 + n) by simp, iterate_derivative_appell P hP, h0]
    simp [Function.iterate_succ_apply]
  rw [this] at h
  simp only [LinearMap.smul_apply] at h
  have hk : ((n + j + 1)! : ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left hk

/-- The binomial (Appell) property `Pₙ(x + h) = ∑ₖ (n choose k) Pₖ(x) hⁿ⁻ᵏ` of an Appell
sequence of rational polynomials, at points of any commutative `ℚ`-algebra. -/
theorem aeval_add_appell {A : Type*} [CommRing A] [Algebra ℚ A] (P : ℕ → ℚ[X]) (h0 : P 0 = 1)
    (hP : ∀ n, derivative (P (n + 1)) = ((n : ℚ[X]) + 1) * P n) (n : ℕ) (x h : A) :
    aeval (x + h) (P n) =
      ∑ k ∈ range (n + 1), (n.choose k : A) * aeval x (P k) * h ^ (n - k) := by
  set Q := (P n).map (algebraMap ℚ A)
  have hdeg : Q.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hi' : n < i := by exact_mod_cast hi
    have := congrArg (fun p => p.coeff 0) (hasseDeriv_appell_eq_zero_of_lt P h0 hP hi')
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
      coeff_zero] at this
    simp [Q, coeff_map, this]
  rw [aeval_def, eval₂_eq_eval_map, add_comm, ← taylor_eval,
    eval_eq_sum_range' (by rwa [natDegree_taylor])]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [taylor_coeff, hasseDeriv_map]
  simp only [show n + 1 - 1 - k = n - k by omega]
  rw [show P n = P (k + (n - k)) by rw [Nat.add_sub_cancel' hk'], hasseDeriv_appell P hP,
    Nat.add_sub_cancel' hk', Nat.choose_symm hk', aeval_def, eval₂_eq_eval_map]
  simp [Polynomial.map_mul]

end Polynomial
