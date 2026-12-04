/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# MacMahon's Omega extraction and rational elimination

Andrews, Askey and Roy, *Special Functions*, §§11.2–11.3. Every coefficient in
the ordinary size variables is a Laurent polynomial in the auxiliary variable,
so extraction involves a finite sum. `invOfUnit` uses the known unit constant
coefficient of the displayed rational denominators.
-/

public section

open Finset
open scoped Classical

noncomputable section

namespace LaurentPolynomial

/-- Retain nonnegative Laurent exponents and evaluate the auxiliary variable at one.
Andrews–Askey–Roy, *Special Functions*, §11.2. -/
@[expose] def nonnegativeCoefficientSum {R : Type*} [Semiring R] (f : LaurentPolynomial R) : R :=
  f.coeff.sum fun k a => if 0 ≤ k then a else 0

/-- The finite nonnegative-exponent extraction formula. -/
theorem nonnegativeCoefficientSum_def {R : Type*} [Semiring R]
    (f : LaurentPolynomial R) :
    nonnegativeCoefficientSum f = f.coeff.sum (fun k a => if 0 ≤ k then a else 0) := rfl

end LaurentPolynomial

namespace MvPowerSeries

/-- Omega extraction in one auxiliary Laurent variable, coefficientwise in all size
variables. Andrews–Askey–Roy, *Special Functions*, §11.2.
Iteration handles several auxiliary variables. -/
@[expose] def omegaNonnegative {σ R : Type*} [Semiring R]
    (f : MvPowerSeries σ (LaurentPolynomial R)) : MvPowerSeries σ R :=
  fun n => LaurentPolynomial.nonnegativeCoefficientSum (coeff n f)

/-- Omega extraction acts on each size coefficient by the finite Laurent sum. -/
theorem coeff_omegaNonnegative {σ R : Type*} [Semiring R]
    (f : MvPowerSeries σ (LaurentPolynomial R)) (n : σ →₀ ℕ) :
    coeff n (omegaNonnegative f) = LaurentPolynomial.nonnegativeCoefficientSum (coeff n f) :=
  rfl

/-- The nonnegative-exponent sum of a Laurent monomial. -/
theorem nonnegativeCoefficientSum_T {R : Type*} [Semiring R] (k : ℤ) :
    LaurentPolynomial.nonnegativeCoefficientSum (LaurentPolynomial.T k : LaurentPolynomial R) =
      if 0 ≤ k then 1 else 0 := by
  rw [LaurentPolynomial.nonnegativeCoefficientSum, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- Multiplying by `1 - a X^m` differences coefficients along `m`. -/
theorem coeff_mul_one_sub_monomial {σ R : Type*} [CommRing R] (H : MvPowerSeries σ R)
    (m n : σ →₀ ℕ) (a : R) :
    coeff n (H * (1 - monomial m a)) = coeff n H - if m ≤ n then coeff (n - m) H * a else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_monomial]

/-- A scaled variable is a monomial. -/
theorem C_mul_X_eq_monomial {σ R : Type*} [CommRing R] (a : R) (i : σ) :
    C a * X i = monomial (Finsupp.single i 1) a := by
  rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]


/-- A power series is the inverse of `D` once its product with `D` is one. -/
theorem invOfUnit_eq_of_mul_eq_one {σ R : Type*} [CommRing R] {D G : MvPowerSeries σ R}
    (hD : constantCoeff D = ((1 : Rˣ) : R)) (h : G * D = 1) : invOfUnit D 1 = G := by
  calc invOfUnit D 1 = (G * D) * invOfUnit D 1 := by rw [h, one_mul]
    _ = G := by rw [mul_assoc, mul_invOfUnit D 1 hD, mul_one]

/-- Coefficients of the inverse of a product of diagonal geometric factors. -/
theorem coeff_invOfUnit_prod_one_sub_C_mul_X {σ A : Type*} [Fintype σ] [CommRing A]
    (a : σ → A) (n : σ →₀ ℕ) :
    coeff n (invOfUnit (∏ i, (1 - C (a i) * X i)) 1) = ∏ i, a i ^ n i := by
  set G : MvPowerSeries σ A := fun n => ∏ i, a i ^ n i
  have hG : ∀ n, coeff n G = ∏ i, a i ^ n i := fun n => rfl
  have claim : ∀ s : Finset σ, ∀ n, coeff n (G * ∏ i ∈ s, (1 - C (a i) * X i)) =
      if ∀ i ∈ s, n i = 0 then ∏ i, a i ^ n i else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro n; simp [hG]
    | insert k s hk ih =>
      intro n
      rw [prod_insert hk, mul_comm (1 - _), ← mul_assoc, C_mul_X_eq_monomial,
        coeff_mul_one_sub_monomial, ih, ih]
      have hsub : ∀ i ∈ s, (n - Finsupp.single k 1 : σ →₀ ℕ) i = n i := fun i hi => by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by rintro rfl; exact hk hi), Nat.sub_zero]
      by_cases hs : ∀ i ∈ s, n i = 0
      · by_cases hk0 : n k = 0
        · have hle : ¬ Finsupp.single k 1 ≤ n := fun hle => by
            have := hle k
            simp [hk0] at this
          rw [ite_eq_left hs, ite_eq_right hle, ite_eq_left (by simpa [hk0] using hs), sub_zero]
        · have hle : Finsupp.single k 1 ≤ n := by
            intro i
            rw [Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · exact Nat.zero_le _
          rw [ite_eq_left hs, ite_eq_left hle,
            ite_eq_left (fun i hi => (hsub i hi).trans (hs i hi)),
            ite_eq_right (by simp [hk0])]
          have hn : ∀ i, n i = (n - Finsupp.single k 1 : σ →₀ ℕ) i + (Finsupp.single k 1) i :=
            fun i =>
            (Nat.sub_add_cancel (hle i)).symm
          conv_lhs => enter [1, 2, i]; rw [hn i, pow_add]
          rw [prod_mul_distrib]
          simp [Finsupp.single_apply]
      · obtain ⟨i, hi, hne⟩ := not_forall₂.mp hs
        have hs' : ¬ ∀ j ∈ insert k s, n j = 0 := fun h => hne (h i (mem_insert_of_mem hi))
        rw [ite_eq_right hs, ite_eq_right hs', zero_sub]
        split_ifs with h1 h2
        · exact absurd ((hsub i hi).symm.trans (h2 i hi)) hne
        all_goals simp
  have hmul : G * ∏ i, (1 - C (a i) * X i) = 1 := by
    ext n
    rw [claim, coeff_one]
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right (fun h => hn (Finsupp.ext fun i => h i (mem_univ i))), ite_eq_right hn]
  rw [invOfUnit_eq_of_mul_eq_one (by simp) hmul, hG]

/-- One factor `1 - X₀ X_(k+1)` of the eliminated denominator of
`omegaNonnegative_geometric_many` kills the coefficients with `n (k+1) ≠ 0`. -/
theorem coeff_mul_one_sub_X_zero_mul_X_succ {R : Type*} [CommRing R] {r : ℕ}
    {H : MvPowerSeries (Fin (r + 1)) R} {s : Finset (Fin r)} {k : Fin r} (hk : k ∉ s)
    (hH : ∀ n : Fin (r + 1) →₀ ℕ, coeff n H =
      if (∀ j ∈ s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0 then 1 else 0)
    (n : Fin (r + 1) →₀ ℕ) :
    coeff n (H * (1 - X (0 : Fin (r + 1)) * X k.succ)) =
      if (∀ j ∈ insert k s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0 then 1 else 0 := by
  have hX : (X (0 : Fin (r + 1)) * X k.succ : MvPowerSeries (Fin (r + 1)) R) =
      monomial (Finsupp.single 0 1 + Finsupp.single k.succ 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  obtain ⟨m, hmdef⟩ : ∃ m : Fin (r + 1) →₀ ℕ,
      m = Finsupp.single 0 1 + Finsupp.single k.succ 1 := ⟨_, rfl⟩
  rw [hX, ← hmdef, coeff_mul_one_sub_monomial, hH, hH]
  have hm : ∀ i : Fin r, m i.succ = if i = k then 1 else 0 := fun i => by
    rw [hmdef, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_right (Fin.succ_ne_zero i).symm, zero_add]
    by_cases h : i = k
    · simp [h]
    · rw [ite_eq_right (fun h' => h (Fin.succ_inj.mp h').symm), ite_eq_right h]
  have hm0 : m 0 = 1 := by
    rw [hmdef, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero k).symm, add_zero]
  have hsub : ∀ j ∈ s, (n - m : Fin (r + 1) →₀ ℕ) j.succ = n j.succ := fun j hj => by
    rw [Finsupp.tsub_apply, hm, ite_eq_right (by rintro rfl; exact hk hj), Nat.sub_zero]
  have hmle : 1 ≤ n 0 → 1 ≤ n k.succ → m ≤ n := fun h0 hk1 i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hm0]; exact h0
    · rw [hm]; split_ifs with h
      · subst h; exact hk1
      · exact Nat.zero_le _
  by_cases hs : ∀ j ∈ s, n j.succ = 0
  · by_cases hle : m ≤ n
    · have hk1 : n k.succ ≠ 0 := by have := hle k.succ; rw [hm, ite_eq_left rfl] at this; omega
      have hn : n = (n - m) + m := (tsub_add_cancel_of_le hle).symm
      have hsum : ∑ j : Fin r, n j.succ =
          ∑ j : Fin r, (n - m : Fin (r + 1) →₀ ℕ) j.succ + 1 := by
        conv_lhs => rw [hn]
        simp only [Finsupp.add_apply, sum_add_distrib, hm, sum_ite_eq', mem_univ, ite_true]
      have h0 : n 0 = (n - m : Fin (r + 1) →₀ ℕ) 0 + 1 := by
        conv_lhs => rw [hn]
        rw [Finsupp.add_apply, hm0]
      have hiff : ((∀ j ∈ s, (n - m : Fin (r + 1) →₀ ℕ) j.succ = 0) ∧
          ∑ j : Fin r, (n - m : Fin (r + 1) →₀ ℕ) j.succ ≤ (n - m : Fin (r + 1) →₀ ℕ) 0) ↔
          ((∀ j ∈ s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0) := by
        rw [hsum, h0]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun j hj => (hsub j hj).symm.trans (h1 j hj), by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun j hj => (hsub j hj).trans (h1 j hj), by omega⟩
      have hnot : ¬ ((∀ j ∈ insert k s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0) :=
        fun h => hk1 (h.1 k (mem_insert_self k s))
      rw [ite_eq_left hle, ite_eq_right hnot, mul_one]
      simp only [hiff, sub_self]
    · rw [ite_eq_right hle, sub_zero]
      by_cases hk0 : n k.succ = 0
      · congr 1
        apply propext
        simp only [mem_insert, forall_eq_or_imp, hk0, true_and]
      · have h00 : n 0 = 0 := by
          by_contra h
          exact hle (hmle (by omega) (by omega))
        have hbig : ¬ ∑ j : Fin r, n j.succ ≤ n 0 := by
          rw [h00]
          have := single_le_sum (f := fun j : Fin r => n j.succ) (fun _ _ => Nat.zero_le _)
            (mem_univ k)
          omega
        rw [ite_eq_right (fun h => hbig h.2), ite_eq_right (fun h => hbig h.2)]
  · have hn1 : ¬ ((∀ j ∈ s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0) := fun h => hs h.1
    have hn2 : ¬ ((∀ j ∈ insert k s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0) :=
      fun h => hs fun j hj => h.1 j (mem_insert_of_mem hj)
    rw [ite_eq_right hn1, ite_eq_right hn2, zero_sub, neg_eq_zero]
    split_ifs with h1 h2
    · exact absurd (fun j hj => (hsub j hj).symm.trans (h2.1 j hj)) hs
    all_goals simp

/-- Coefficients of the inverse of the eliminated denominator of
`omegaNonnegative_geometric_many`. -/
theorem coeff_invOfUnit_one_sub_X_zero_mul_prod {R : Type*} [CommRing R] (r : ℕ)
    (n : Fin (r + 1) →₀ ℕ) :
    coeff n (invOfUnit ((1 - X (0 : Fin (r + 1))) *
        ∏ j : Fin r, (1 - X (0 : Fin (r + 1)) * X j.succ) : MvPowerSeries (Fin (r + 1)) R) 1) =
      if ∑ j : Fin r, n j.succ ≤ n 0 then 1 else 0 := by
  set G : MvPowerSeries (Fin (r + 1)) R :=
    fun n => if ∑ j : Fin r, n j.succ ≤ n 0 then 1 else 0
  have hG : ∀ n, coeff n G = if ∑ j : Fin r, n j.succ ≤ n 0 then 1 else 0 := fun n => rfl
  have claim : ∀ s : Finset (Fin r), ∀ n : Fin (r + 1) →₀ ℕ,
      coeff n (G * ∏ j ∈ s, (1 - X (0 : Fin (r + 1)) * X j.succ)) =
        if (∀ j ∈ s, n j.succ = 0) ∧ ∑ j : Fin r, n j.succ ≤ n 0 then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro n; simp [hG]
    | insert k s hk ih =>
      intro n
      rw [prod_insert hk, mul_comm (1 - _), ← mul_assoc]
      exact coeff_mul_one_sub_X_zero_mul_X_succ hk ih n
  have hmul : G * ((1 - X (0 : Fin (r + 1))) * ∏ j : Fin r, (1 - X (0 : Fin (r + 1)) * X j.succ)) =
      1 := by
    ext n
    have h1X : (1 - X (0 : Fin (r + 1)) : MvPowerSeries (Fin (r + 1)) R) =
        1 - monomial (Finsupp.single 0 1) 1 := by rw [X_def]
    rw [mul_comm (1 - _), ← mul_assoc, h1X, coeff_mul_one_sub_monomial, claim, claim, coeff_one]
    by_cases hz : ∀ j ∈ (univ : Finset (Fin r)), n j.succ = 0
    · have hs0 : ∑ j : Fin r, n j.succ = 0 := sum_eq_zero hz
      by_cases h0 : n 0 = 0
      · have hn : n = 0 := Finsupp.ext fun i => Fin.cases h0 (fun j => hz j (mem_univ j)) i
        have hle : ¬ Finsupp.single (0 : Fin (r + 1)) 1 ≤ n := fun h => by
          have := h 0; simp [h0] at this
        rw [ite_eq_left ⟨hz, by omega⟩, ite_eq_right hle, ite_eq_left hn, sub_zero]
      · have hle : Finsupp.single (0 : Fin (r + 1)) 1 ≤ n := fun i => by
          rw [Finsupp.single_apply]; split_ifs with h
          · subst h; omega
          · exact Nat.zero_le _
        have hsub0 : ∀ j ∈ (univ : Finset (Fin r)),
            (n - Finsupp.single 0 1 : Fin (r + 1) →₀ ℕ) j.succ = 0 := fun j _ => by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
            Nat.sub_zero, hz j (mem_univ j)]
        have hsum0 : ∑ j : Fin r, (n - Finsupp.single 0 1 : Fin (r + 1) →₀ ℕ) j.succ = 0 :=
          sum_eq_zero hsub0
        rw [ite_eq_left ⟨hz, by omega⟩, ite_eq_left hle, ite_eq_left ⟨hsub0, by omega⟩,
          ite_eq_right (fun h => h0 (by rw [h]; rfl)), mul_one, sub_self]
    · have hn1 : ¬ ((∀ j ∈ (univ : Finset (Fin r)), n j.succ = 0) ∧
          ∑ j : Fin r, n j.succ ≤ n 0) := fun h => hz h.1
      have hn2 : ¬ n = 0 := fun h => hz (fun j _ => by rw [h]; rfl)
      rw [ite_eq_right hn1, ite_eq_right hn2, zero_sub, neg_eq_zero]
      split_ifs with h1 h2
      · refine absurd (fun j hj => ?_) hz
        have := h2.1 j hj
        rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
          Nat.sub_zero] at this
      all_goals simp
  rw [invOfUnit_eq_of_mul_eq_one (by simp) hmul, hG]

/-- A finite product of Laurent monomials is the monomial of the summed exponent. -/
theorem prod_T {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → ℤ) :
    ∏ j ∈ s, (LaurentPolynomial.T (f j) : LaurentPolynomial R) =
      LaurentPolynomial.T (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp [LaurentPolynomial.T_zero]
  | insert k s hk ih => rw [prod_insert hk, sum_insert hk, ih, LaurentPolynomial.T_add]

/-- Coefficients of the Laurent side of `omegaNonnegative_geometric_many`. -/
theorem coeff_invOfUnit_geometric_many {R : Type*} [CommRing R] (r : ℕ)
    (n : Fin (r + 1) →₀ ℕ) :
    coeff n (invOfUnit ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin (r + 1))) *
        ∏ j : Fin r, (1 - C (LaurentPolynomial.T (-1)) * X j.succ) :
          MvPowerSeries (Fin (r + 1)) (LaurentPolynomial R)) 1) =
      LaurentPolynomial.T ((n 0 : ℤ) - ∑ j : Fin r, (n j.succ : ℤ)) := by
  have hD : ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin (r + 1))) *
      ∏ j : Fin r, (1 - C (LaurentPolynomial.T (-1)) * X j.succ) :
        MvPowerSeries (Fin (r + 1)) (LaurentPolynomial R)) =
      ∏ i : Fin (r + 1), (1 - C ((Fin.cons (LaurentPolynomial.T 1)
        (fun _ => LaurentPolynomial.T (-1)) : Fin (r + 1) → LaurentPolynomial R) i) * X i) := by
    rw [Fin.prod_univ_succ]
    simp
  rw [hD, coeff_invOfUnit_prod_one_sub_C_mul_X, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, LaurentPolynomial.T_pow, prod_T,
    ← LaurentPolynomial.T_add]
  congr 1
  simp [sub_eq_add_neg, sum_neg_distrib]

/-- The elementary two-factor Omega elimination. Andrews–Askey–Roy,
*Special Functions*, Lemma 11.2.1. -/
theorem omegaNonnegative_geometric_two {R : Type*} [CommRing R] :
    omegaNonnegative
      (invOfUnit ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin 2)) *
        (1 - C (LaurentPolynomial.T (-1)) * X (1 : Fin 2))) 1) =
      invOfUnit ((1 - X (0 : Fin 2)) * (1 - X (0 : Fin 2) * X (1 : Fin 2)) :
        MvPowerSeries (Fin 2) R) 1 := by
  have hL := coeff_invOfUnit_geometric_many (R := R) 1
  have hR := coeff_invOfUnit_one_sub_X_zero_mul_prod (R := R) 1
  simp only [Fin.succ_zero_eq_one, Finset.univ_unique, sum_singleton, prod_singleton,
    Fin.default_eq_zero] at hL hR
  ext n
  rw [coeff_omegaNonnegative, hL, nonnegativeCoefficientSum_T, hR]
  congr 1
  apply propext
  omega

/-- Omega extraction after a nonnegative negative Laurent shift.
Andrews–Askey–Roy, *Special Functions*, Lemmas 11.2.1–11.2.3.
-/
theorem omegaNonnegative_geometric_two_shift {R : Type*} [CommRing R] (a : ℕ) :
    omegaNonnegative
      (C (LaurentPolynomial.T (-(a : ℤ))) *
        invOfUnit ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin 2)) *
          (1 - C (LaurentPolynomial.T (-1)) * X (1 : Fin 2))) 1) =
      X (0 : Fin 2) ^ a *
        invOfUnit ((1 - X (0 : Fin 2)) * (1 - X (0 : Fin 2) * X (1 : Fin 2)) :
          MvPowerSeries (Fin 2) R) 1 := by
  have hL := coeff_invOfUnit_geometric_many (R := R) 1
  have hR := coeff_invOfUnit_one_sub_X_zero_mul_prod (R := R) 1
  simp only [Fin.succ_zero_eq_one, Finset.univ_unique, sum_singleton, prod_singleton,
    Fin.default_eq_zero] at hL hR
  ext n
  rw [coeff_omegaNonnegative, coeff_C_mul, hL, ← LaurentPolynomial.T_add,
    nonnegativeCoefficientSum_T, X_pow_eq,
    coeff_monomial_mul]
  have hsub : ∀ h : Finsupp.single (0 : Fin 2) a ≤ n,
      (n - Finsupp.single 0 a : Fin 2 →₀ ℕ) 0 = n 0 - a ∧
        (n - Finsupp.single 0 a : Fin 2 →₀ ℕ) 1 = n 1 := fun _ => by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), Nat.sub_zero, and_true]
  by_cases h2 : Finsupp.single (0 : Fin 2) a ≤ n
  · rw [ite_eq_left h2, hR, one_mul, (hsub h2).1, (hsub h2).2]
    have := h2 0
    rw [Finsupp.single_eq_same] at this
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right h2, ite_eq_right]
    intro h1
    apply h2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Finsupp.single_eq_same]; omega
    · simp

/-- One positive geometric factor and arbitrarily many negative geometric factors.
Andrews–Askey–Roy, *Special Functions*, Proposition 11.3.1.
-/
theorem omegaNonnegative_geometric_many {R : Type*} [CommRing R] (r : ℕ) :
    omegaNonnegative
      (invOfUnit ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin (r + 1))) *
        ∏ j : Fin r, (1 - C (LaurentPolynomial.T (-1)) * X j.succ)) 1) =
      invOfUnit ((1 - X (0 : Fin (r + 1))) *
        ∏ j : Fin r, (1 - X (0 : Fin (r + 1)) * X j.succ) :
          MvPowerSeries (Fin (r + 1)) R) 1 := by
  ext n
  rw [coeff_omegaNonnegative, coeff_invOfUnit_geometric_many, nonnegativeCoefficientSum_T,
    coeff_invOfUnit_one_sub_X_zero_mul_prod]
  congr 1
  apply propext
  rw [← Nat.cast_sum]
  omega

/-- Componentwise order on exponents in three variables. -/
theorem le_iff_fin_three (m n : Fin 3 →₀ ℕ) : m ≤ n ↔ m 0 ≤ n 0 ∧ m 1 ≤ n 1 ∧ m 2 ≤ n 2 := by
  rw [Finsupp.le_def]
  exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2]⟩

/-- One differencing step for indicator-type series in three variables. -/
theorem coeff_mul_one_sub_monomial_of_ite {R : Type*} [CommRing R] {H : MvPowerSeries (Fin 3) R}
    {A B : (Fin 3 →₀ ℕ) → Prop} (A' B' : (Fin 3 →₀ ℕ) → Prop) [DecidablePred A]
    [DecidablePred B] [DecidablePred A'] [DecidablePred B'] (m : Fin 3 →₀ ℕ)
    (hH : ∀ n, coeff n H = (if A n then (1 : R) else 0) - if B n then 1 else 0)
    (h : ∀ n, ((if A n then (1 : R) else 0) - if B n then 1 else 0) -
      (if m ≤ n then ((if A (n - m) then 1 else 0) - if B (n - m) then 1 else 0) else 0) =
        (if A' n then 1 else 0) - if B' n then 1 else 0) :
    ∀ n, coeff n (H * (1 - monomial m 1)) =
      (if A' n then (1 : R) else 0) - if B' n then 1 else 0 := by
  intro n
  rw [coeff_mul_one_sub_monomial, mul_one, hH, hH]
  exact h n

/-- Componentwise equality of exponents in three variables. -/
theorem eq_iff_fin_three (m n : Fin 3 →₀ ℕ) : m = n ↔ m 0 = n 0 ∧ m 1 = n 1 ∧ m 2 = n 2 := by
  refine ⟨fun h => by simp [h], fun h => Finsupp.ext fun i => ?_⟩
  fin_cases i <;> simp [h.1, h.2.1, h.2.2]


/-- One differencing step for a series with prescribed coefficients. -/
theorem coeff_mul_one_sub_monomial_of_eq {σ R : Type*} [CommRing R] {H : MvPowerSeries σ R}
    {f : (σ →₀ ℕ) → R} (f' : (σ →₀ ℕ) → R) (m : σ →₀ ℕ) (hH : ∀ n, coeff n H = f n)
    (h : ∀ n, f n - (if m ≤ n then f (n - m) else 0) = f' n) :
    ∀ n, coeff n (H * (1 - monomial m 1)) = f' n := by
  intro n
  rw [coeff_mul_one_sub_monomial, mul_one, hH, hH]
  exact h n

/-- The coefficients of `[2 n₂ ≤ n₀ + n₁]`, the start of the square elimination. -/
def omegaSquareCoeff0 (R : Type*) [CommRing R] (n : Fin 3 →₀ ℕ) : R :=
  if 2 * n 2 ≤ n 0 + n 1 then 1 else 0

/-- The coefficients after the factor `1 - X₀` in the square elimination. -/
def omegaSquareCoeff1 (R : Type*) [CommRing R] (n : Fin 3 →₀ ℕ) : R :=
  if n 0 = 0 ∧ 2 * n 2 ≤ n 1 ∨ n 0 ≠ 0 ∧ 2 * n 2 = n 0 + n 1 then 1 else 0

/-- The coefficients after the factor `1 - X₁` in the square elimination. -/
def omegaSquareCoeff2 (R : Type*) [CommRing R] (n : Fin 3 →₀ ℕ) : R :=
  (if 2 * n 2 = n 0 + n 1 then 1 else 0) -
    (if 1 ≤ n 0 ∧ 1 ≤ n 1 ∧ 2 * n 2 + 1 = n 0 + n 1 then 1 else 0)

/-- The coefficients after the factor `1 - X₀² X₂` in the square elimination. -/
def omegaSquareCoeff3 (R : Type*) [CommRing R] (n : Fin 3 →₀ ℕ) : R :=
  (if n 0 ≤ 1 ∧ 2 * n 2 = n 0 + n 1 then 1 else 0) -
    (if n 0 = 1 ∧ 1 ≤ n 1 ∧ 2 * n 2 = n 1 then 1 else 0) -
    (if n 0 = 2 ∧ 1 ≤ n 1 ∧ 2 * n 2 = n 1 + 1 then 1 else 0)

/-- The coefficients of the numerator of the square elimination. -/
def omegaSquareCoeff4 (R : Type*) [CommRing R] (n : Fin 3 →₀ ℕ) : R :=
  (if n = 0 then 1 else 0) +
    (if n = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 then 1 else 0) -
    (if n = Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1 then 1 else 0) -
    (if n = Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1 then 1 else 0)

/-- Differencing step 1 for `omegaNonnegative_geometric_three_square`. -/
theorem omegaSquareCoeff0_sub {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ) :
    omegaSquareCoeff0 R n -
      (if Finsupp.single 0 1 ≤ n then omegaSquareCoeff0 R (n - (Finsupp.single 0 1)) else 0) =
      omegaSquareCoeff1 R n := by
  simp only [omegaSquareCoeff0, omegaSquareCoeff1, le_iff_fin_three, Finsupp.tsub_apply,
    Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Differencing step 2 for `omegaNonnegative_geometric_three_square`. -/
theorem omegaSquareCoeff1_sub {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ) :
    omegaSquareCoeff1 R n -
      (if Finsupp.single 1 1 ≤ n then omegaSquareCoeff1 R (n - (Finsupp.single 1 1)) else 0) =
      omegaSquareCoeff2 R n := by
  simp only [omegaSquareCoeff1, omegaSquareCoeff2, le_iff_fin_three, Finsupp.tsub_apply,
    Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Differencing step 3 for `omegaNonnegative_geometric_three_square`. -/
theorem omegaSquareCoeff2_sub {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ) :
    omegaSquareCoeff2 R n -
      (if Finsupp.single 0 2 + Finsupp.single 2 1 ≤ n then
        omegaSquareCoeff2 R (n - (Finsupp.single 0 2 + Finsupp.single 2 1)) else 0) =
      omegaSquareCoeff3 R n := by
  simp only [omegaSquareCoeff2, omegaSquareCoeff3, le_iff_fin_three, Finsupp.tsub_apply,
    Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Step 4 for `omegaNonnegative_geometric_three_square`, case `n 0 = 0`. -/
theorem omegaSquareCoeff3_sub_of_zero {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ)
    (h0 : n 0 = 0) :
    omegaSquareCoeff3 R n -
      (if Finsupp.single 1 2 + Finsupp.single 2 1 ≤ n then
        omegaSquareCoeff3 R (n - (Finsupp.single 1 2 + Finsupp.single 2 1)) else 0) =
      omegaSquareCoeff4 R n := by
  simp only [omegaSquareCoeff3, omegaSquareCoeff4, le_iff_fin_three, eq_iff_fin_three,
    Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
    Fin.reduceEq, ↓reduceIte]
  have h2 : n 2 = 0 ∨ 1 ≤ n 2 := by omega
  rcases h2 with h2 | h2 <;>
    simp only [h0, h2, Nat.zero_le, true_and, and_true, false_and, and_false, Nat.reduceEqDiff,
      Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte] <;>
  split_ifs <;> first | ring1 | (exfalso; omega) | simp_all

/-- Step 4 for `omegaNonnegative_geometric_three_square`, case `n 0 = 1`. -/
theorem omegaSquareCoeff3_sub_of_one {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ)
    (h0 : n 0 = 1) :
    omegaSquareCoeff3 R n -
      (if Finsupp.single 1 2 + Finsupp.single 2 1 ≤ n then
        omegaSquareCoeff3 R (n - (Finsupp.single 1 2 + Finsupp.single 2 1)) else 0) =
      omegaSquareCoeff4 R n := by
  simp only [omegaSquareCoeff3, omegaSquareCoeff4, le_iff_fin_three, eq_iff_fin_three,
    Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
    Fin.reduceEq, ↓reduceIte]
  have h2 : n 2 = 0 ∨ 1 ≤ n 2 := by omega
  rcases h2 with h2 | h2 <;>
    simp only [h0, h2, Nat.zero_le, true_and, and_true, false_and, and_false, Nat.reduceEqDiff,
      Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte] <;>
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- Step 4 for `omegaNonnegative_geometric_three_square`, case `n 0 = 2`. -/
theorem omegaSquareCoeff3_sub_of_two {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ)
    (h0 : n 0 = 2) :
    omegaSquareCoeff3 R n -
      (if Finsupp.single 1 2 + Finsupp.single 2 1 ≤ n then
        omegaSquareCoeff3 R (n - (Finsupp.single 1 2 + Finsupp.single 2 1)) else 0) =
      omegaSquareCoeff4 R n := by
  simp only [omegaSquareCoeff3, omegaSquareCoeff4, le_iff_fin_three, eq_iff_fin_three,
    Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
    Fin.reduceEq, ↓reduceIte]
  have h2 : n 2 = 0 ∨ 1 ≤ n 2 := by omega
  rcases h2 with h2 | h2 <;>
    simp only [h0, h2, Nat.zero_le, true_and, and_true, false_and, and_false, Nat.reduceEqDiff,
      Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte] <;>
  (try split_ifs) <;> first | ring1 | (exfalso; omega)

/-- Step 4 for `omegaNonnegative_geometric_three_square`, case `3 ≤ n 0`. -/
theorem omegaSquareCoeff3_sub_of_three {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ)
    (h0 : 3 ≤ n 0) :
    omegaSquareCoeff3 R n -
      (if Finsupp.single 1 2 + Finsupp.single 2 1 ≤ n then
        omegaSquareCoeff3 R (n - (Finsupp.single 1 2 + Finsupp.single 2 1)) else 0) =
      omegaSquareCoeff4 R n := by
  simp only [omegaSquareCoeff3, omegaSquareCoeff4, le_iff_fin_three, eq_iff_fin_three,
    Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
    Fin.reduceEq, ↓reduceIte]
  have h2 : n 2 = 0 ∨ 1 ≤ n 2 := by omega
  rcases h2 with h2 | h2 <;>
    simp only [h2, Nat.sub_zero, show n 0 ≠ 0 by omega, show n 0 ≠ 1 by omega,
      show n 0 ≠ 2 by omega, show ¬ n 0 ≤ 1 by omega, Nat.zero_le, true_and, and_true,
      false_and, and_false, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceMul,
      ↓reduceIte] <;>
  (try split_ifs) <;> ring1

/-- Differencing step 4 for `omegaNonnegative_geometric_three_square`. -/
theorem omegaSquareCoeff3_sub {R : Type*} [CommRing R] (n : Fin 3 →₀ ℕ) :
    omegaSquareCoeff3 R n -
      (if Finsupp.single 1 2 + Finsupp.single 2 1 ≤ n then
        omegaSquareCoeff3 R (n - (Finsupp.single 1 2 + Finsupp.single 2 1)) else 0) =
      omegaSquareCoeff4 R n := by
  rcases (show n 0 = 0 ∨ n 0 = 1 ∨ n 0 = 2 ∨ 3 ≤ n 0 by omega) with h0 | h0 | h0 | h0
  · exact omegaSquareCoeff3_sub_of_zero n h0
  · exact omegaSquareCoeff3_sub_of_one n h0
  · exact omegaSquareCoeff3_sub_of_two n h0
  · exact omegaSquareCoeff3_sub_of_three n h0

/-- The three-factor Omega elimination with two positive auxiliary powers.
Andrews–Askey–Roy, *Special Functions*, Proposition 11.3.1.
-/
theorem omegaNonnegative_geometric_three {R : Type*} [CommRing R] :
    omegaNonnegative
      (invOfUnit ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin 3)) *
        (1 - C (LaurentPolynomial.T 1) * X (1 : Fin 3)) *
        (1 - C (LaurentPolynomial.T (-1)) * X (2 : Fin 3))) 1) =
      (1 - X (0 : Fin 3) * X (1 : Fin 3) * X (2 : Fin 3)) *
        invOfUnit ((1 - X (0 : Fin 3)) * (1 - X (1 : Fin 3)) *
          (1 - X (0 : Fin 3) * X (2 : Fin 3)) *
          (1 - X (1 : Fin 3) * X (2 : Fin 3)) : MvPowerSeries (Fin 3) R) 1 := by
  set G : MvPowerSeries (Fin 3) R :=
    fun n => (if n 2 ≤ n 0 + n 1 then (1 : R) else 0) - if False then 1 else 0
  have hG : ∀ n, coeff n G = (if n 2 ≤ n 0 + n 1 then (1 : R) else 0) - if False then 1 else 0 :=
    fun n => rfl
  have hX : ∀ i j : Fin 3, (X i * X j : MvPowerSeries (Fin 3) R) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := fun i j => by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  have hX3 : (X 0 * X 1 * X 2 : MvPowerSeries (Fin 3) R) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [hX, X_def (R := R) 2, monomial_mul_monomial, mul_one]
  have hGD : G * ((1 - X 0) * (1 - X 1) * (1 - X 0 * X 2) * (1 - X 1 * X 2)) =
      1 - X 0 * X 1 * X 2 := by
    ext n
    simp only [← mul_assoc]
    rw [hX, hX, hX3, X_def (R := R) 0, X_def (R := R) 1]
    rw [map_sub (coeff n), coeff_one, coeff_monomial]
    refine coeff_mul_one_sub_monomial_of_ite (fun n => n = 0)
      (fun n => n = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) _
      (coeff_mul_one_sub_monomial_of_ite (fun n => n 0 = 0 ∧ n 2 = n 1)
        (fun n => n 0 = 1 ∧ 1 ≤ n 1 ∧ n 2 = n 1) _
        (coeff_mul_one_sub_monomial_of_ite (fun n => n 2 = n 0 + n 1)
          (fun n => 1 ≤ n 0 ∧ 1 ≤ n 1 ∧ n 2 + 1 = n 0 + n 1) _
          (coeff_mul_one_sub_monomial_of_ite
            (fun n => n 0 = 0 ∧ n 2 ≤ n 1 ∨ n 0 ≠ 0 ∧ n 2 = n 0 + n 1) (fun _ => False) _ hG
            ?_) ?_) ?_) ?_ n
    all_goals
      intro n
      simp only [le_iff_fin_three, eq_iff_fin_three, Finsupp.tsub_apply, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply, Fin.reduceEq, ↓reduceIte]
      split_ifs <;> first | (exfalso; omega) | ring1
  have hRHS : (1 - X 0 * X 1 * X 2) * invOfUnit ((1 - X 0) * (1 - X 1) * (1 - X 0 * X 2) *
      (1 - X 1 * X 2) : MvPowerSeries (Fin 3) R) 1 = G := by
    rw [← hGD, mul_assoc, mul_invOfUnit _ _ (by simp), mul_one]
  have hD : ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin 3)) *
      (1 - C (LaurentPolynomial.T 1) * X (1 : Fin 3)) *
      (1 - C (LaurentPolynomial.T (-1)) * X (2 : Fin 3)) :
        MvPowerSeries (Fin 3) (LaurentPolynomial R)) =
      ∏ i : Fin 3, (1 - C ((![LaurentPolynomial.T 1, LaurentPolynomial.T 1,
        LaurentPolynomial.T (-1)] : Fin 3 → LaurentPolynomial R) i) * X i) := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hRHS, hD]
  ext n
  rw [coeff_omegaNonnegative, coeff_invOfUnit_prod_one_sub_C_mul_X, Fin.prod_univ_three, hG]
  change LaurentPolynomial.nonnegativeCoefficientSum (LaurentPolynomial.T 1 ^ n 0 *
    LaurentPolynomial.T 1 ^ n 1 * LaurentPolynomial.T (-1) ^ n 2) = _
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, nonnegativeCoefficientSum_T, ite_false,
    sub_zero]
  congr 1
  apply propext
  omega

/-- The quadratic-negative-power Omega elimination. Andrews–Askey–Roy,
*Special Functions*, Proposition 11.3.1. -/
theorem omegaNonnegative_geometric_three_square {R : Type*} [CommRing R] :
    omegaNonnegative
      (invOfUnit ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin 3)) *
        (1 - C (LaurentPolynomial.T 1) * X (1 : Fin 3)) *
        (1 - C (LaurentPolynomial.T (-2)) * X (2 : Fin 3))) 1) =
      (1 + X (0 : Fin 3) * X (1 : Fin 3) * X (2 : Fin 3) -
        X (0 : Fin 3) ^ 2 * X (1 : Fin 3) * X (2 : Fin 3) -
        X (0 : Fin 3) * X (1 : Fin 3) ^ 2 * X (2 : Fin 3)) *
        invOfUnit ((1 - X (0 : Fin 3)) * (1 - X (1 : Fin 3)) *
          (1 - X (0 : Fin 3) ^ 2 * X (2 : Fin 3)) *
          (1 - X (1 : Fin 3) ^ 2 * X (2 : Fin 3)) : MvPowerSeries (Fin 3) R) 1 := by
  set G : MvPowerSeries (Fin 3) R := fun n => omegaSquareCoeff0 R n
  have hG : ∀ n, coeff n G = omegaSquareCoeff0 R n := fun n => rfl
  have hGD : G * ((1 - X 0) * (1 - X 1) * (1 - X 0 ^ 2 * X 2) * (1 - X 1 ^ 2 * X 2)) =
      1 + X 0 * X 1 * X 2 - X 0 ^ 2 * X 1 * X 2 - X 0 * X 1 ^ 2 * X 2 := by
    ext n
    simp only [← mul_assoc, X_pow_eq]
    simp only [X_def (R := R), monomial_mul_monomial, mul_one]
    rw [map_sub (coeff n), map_sub (coeff n), map_add (coeff n), coeff_one, coeff_monomial,
      coeff_monomial, coeff_monomial]
    exact coeff_mul_one_sub_monomial_of_eq _ _ (coeff_mul_one_sub_monomial_of_eq _ _
      (coeff_mul_one_sub_monomial_of_eq _ _ (coeff_mul_one_sub_monomial_of_eq _ _ hG
        omegaSquareCoeff0_sub) omegaSquareCoeff1_sub) omegaSquareCoeff2_sub) omegaSquareCoeff3_sub n
  have hRHS : (1 + X 0 * X 1 * X 2 - X 0 ^ 2 * X 1 * X 2 - X 0 * X 1 ^ 2 * X 2) *
      invOfUnit ((1 - X 0) * (1 - X 1) * (1 - X 0 ^ 2 * X 2) * (1 - X 1 ^ 2 * X 2) :
        MvPowerSeries (Fin 3) R) 1 = G := by
    rw [← hGD, mul_assoc, mul_invOfUnit _ _ (by simp), mul_one]
  have hD : ((1 - C (LaurentPolynomial.T 1) * X (0 : Fin 3)) *
      (1 - C (LaurentPolynomial.T 1) * X (1 : Fin 3)) *
      (1 - C (LaurentPolynomial.T (-2)) * X (2 : Fin 3)) :
        MvPowerSeries (Fin 3) (LaurentPolynomial R)) =
      ∏ i : Fin 3, (1 - C ((![LaurentPolynomial.T 1, LaurentPolynomial.T 1,
        LaurentPolynomial.T (-2)] : Fin 3 → LaurentPolynomial R) i) * X i) := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hRHS, hD]
  ext n
  rw [coeff_omegaNonnegative, coeff_invOfUnit_prod_one_sub_C_mul_X, Fin.prod_univ_three, hG]
  change LaurentPolynomial.nonnegativeCoefficientSum (LaurentPolynomial.T 1 ^ n 0 *
    LaurentPolynomial.T 1 ^ n 1 * LaurentPolynomial.T (-2) ^ n 2) = _
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, nonnegativeCoefficientSum_T]
  congr 1
  apply propext
  omega

end MvPowerSeries
