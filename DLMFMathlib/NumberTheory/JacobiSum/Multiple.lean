/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multiple Jacobi sums

The many-character Jacobi–Gauss identity of Andrews, Askey and Roy,
*Special Functions*, Theorem 1.10.11. The zero-extension convention is supplied
by Mathlib's `MulChar`, including for the trivial character.
-/

public section

open Finset
open scoped Classical

noncomputable section

/-- The multiple Jacobi sum over vectors whose coordinates sum to one.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.10.11.
-/
@[expose] def multipleJacobiSum {F R : Type*} [Field F] [Fintype F] [CommRing R]
    {n : ℕ} (χ : Fin n → MulChar F R) : R :=
  ∑ x : Fin n → F, if ∑ i, x i = 1 then ∏ i, χ i (x i) else 0

/-- The defining constrained character sum. -/
theorem multipleJacobiSum_def {F R : Type*} [Field F] [Fintype F] [CommRing R]
    {n : ℕ} (χ : Fin n → MulChar F R) :
    multipleJacobiSum χ =
      ∑ x : Fin n → F, if ∑ i, x i = 1 then ∏ i, χ i (x i) else 0 := rfl

/-- A multiple Jacobi sum is a quotient of Gauss sums when the product character is
nontrivial. Andrews–Askey–Roy, *Special Functions*, Theorem 1.10.11.
The individual characters may be trivial. -/
theorem multipleJacobiSum_eq_prod_gaussSum_div {F K : Type*} [Field F] [Fintype F]
    [Field K] [CharZero K] {n : ℕ} (χ : Fin n → MulChar F K)
    (hχ : (∏ i, χ i) ≠ 1) (ψ : AddChar F K) (hψ : ψ.IsPrimitive) :
    multipleJacobiSum χ = (∏ i, gaussSum (χ i) ψ) / gaussSum (∏ i, χ i) ψ := by
  set X := ∏ i, χ i with hX
  set S : F → K := fun t => ∑ x : Fin n → F, if ∑ i, x i = t then ∏ i, χ i (x i) else 0
  have hX_apply : ∀ (a : Fˣ) (s : Finset (Fin n)), (∏ i ∈ s, χ i) a = ∏ i ∈ s, χ i a := by
    intro a s
    induction s using Finset.cons_induction with
    | empty => simp [MulChar.one_apply_coe]
    | cons j s hj ih => rw [prod_cons, prod_cons, MulChar.mul_apply, ih]
  have hψ_sum : ∀ x : Fin n → F, ψ (∑ i, x i) = ∏ i, ψ (x i) := by
    intro x
    induction (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]
  have hscale : ∀ (a : Fˣ) (t : F), S (a * t) = X a * S t := by
    intro a t
    simp only [S]
    rw [← Equiv.sum_comp (MulAction.toPerm a : Equiv.Perm (Fin n → F)), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [MulAction.toPerm_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, ← mul_sum,
      mul_right_inj' a.ne_zero, map_mul, prod_mul_distrib, mul_ite, mul_zero, hX,
      hX_apply]
  have hS0 : S 0 = 0 := by
    obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
    have h := hscale a 0
    rw [mul_zero] at h
    have h' : (1 - X a) * S 0 = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm ha))
  have hS : ∀ t, S t = X t * S 1 := by
    intro t
    by_cases ht : t = 0
    · rw [ht, hS0, MulChar.map_zero, zero_mul]
    · simpa using hscale (Units.mk0 t ht) 1
  have hg : ∏ i, gaussSum (χ i) ψ = gaussSum X ψ * S 1 := by
    calc ∏ i, gaussSum (χ i) ψ = ∑ x : Fin n → F, (∏ i, χ i (x i)) * ψ (∑ i, x i) := by
          simp only [gaussSum]
          rw [Fintype.prod_sum]
          exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, hψ_sum]
      _ = ∑ t, ψ t * S t := by
          simp only [S, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
          ring
      _ = gaussSum X ψ * S 1 := by
          simp only [gaussSum, sum_mul]
          exact sum_congr rfl fun t _ => by rw [hS t]; ring
  have hne : gaussSum X ψ ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial (by exact_mod_cast Fintype.card_ne_zero) hχ hψ
  rw [multipleJacobiSum_def, hg, mul_div_cancel_left₀ _ hne]
