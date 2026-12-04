/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Interlacing roots and simplex residue coordinates

Andrews, Askey and Roy, *Special Functions*, Lemmas 8.4.1–8.4.3,
pp. 411–414. For strictly decreasing `a₀ > ⋯ > a_n` and interlacing `t`
(`a_{i+1} < tᵢ < aᵢ`), the residues `uⱼ = ∏ᵢ (aⱼ - tᵢ) / ∏_{k ≠ j} (aⱼ - a_k)` of
`∏ᵢ (x - tᵢ) / ∏_k (x - a_k)` are coordinates on the open probability simplex. The last simplex
coordinate is omitted when taking the Jacobian determinant.

## Main definitions

* `interlacingResidue`: the residue `uⱼ` at `aⱼ`.

## Main results

* `interlacingResidue_pos_sum`: the residues are positive and sum to one (AAR Lemma 8.4.1).
* `existsUnique_interlacing_roots_of_residues`: every point of the open simplex comes from
  exactly one interlacing `t` (AAR Lemmas 8.4.1–8.4.2).
* `interlacingResidue_jacobian`: the derivative and the absolute Jacobian determinant of
  `t ↦ (u₀, …, u_{n-1})` (AAR Lemma 8.4.3).

The first two are proved by Lagrange interpolation and the intermediate value theorem, the
third by Cauchy's determinant (`abs_det_cauchy_mul`, in absolute value form).
-/

public noncomputable section

open Finset Polynomial

namespace DLMF.Selberg

/-- The residue at `a_j` of the monic root quotient associated to interlacing roots.
Andrews–Askey–Roy, *Special Functions*, Lemmas 8.4.1–8.4.3, pp. 411–414. -/
@[expose]
def interlacingResidue {n : ℕ} (a : Fin (n + 1) → ℝ) (t : Fin n → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  (∏ i : Fin n, (a j - t i)) / ∏ k : Fin (n + 1) with k ≠ j, (a j - a k)

/-- The explicit product defining the interlacing residue. -/
theorem interlacingResidue_def {n : ℕ} (a : Fin (n + 1) → ℝ) (t : Fin n → ℝ)
    (j : Fin (n + 1)) :
    interlacingResidue a t j =
      (∏ i : Fin n, (a j - t i)) / ∏ k : Fin (n + 1) with k ≠ j, (a j - a k) := rfl

/-! ### Sign and interpolation lemmas for the residues -/

/-- A product over the indices `k ≠ j` of `Fin (n + 1)` is a product over `Fin n` through
`j.succAbove`. -/
theorem prod_ne_eq_prod_succAbove {n : ℕ} (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∏ k : Fin (n + 1) with k ≠ j, f k = ∏ i : Fin n, f (j.succAbove i) := by
  rw [← Finset.prod_image (fun x _ y _ h => Fin.succAbove_right_injective h),
    Fin.image_succAbove_univ]
  congr 1
  ext k
  simp

/-- The residue as a product of `n` quotients, pairing `tᵢ` with `a_{j.succAbove i}`. -/
theorem interlacingResidue_eq_prod {n : ℕ} (a : Fin (n + 1) → ℝ) (t : Fin n → ℝ)
    (j : Fin (n + 1)) :
    interlacingResidue a t j = ∏ i, (a j - t i) / (a j - a (j.succAbove i)) := by
  rw [interlacingResidue_def, prod_ne_eq_prod_succAbove (fun k => a j - a k), prod_div_distrib]

/-- For interlacing roots, each quotient `(aⱼ - tᵢ) / (aⱼ - a_{j.succAbove i})` is positive:
`tᵢ` and `a_{j.succAbove i}` lie on the same side of `aⱼ`. -/
theorem interlacingResidue_factor_pos {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictAnti a) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) (j : Fin (n + 1)) (i : Fin n) :
    0 < (a j - t i) / (a j - a (j.succAbove i)) := by
  rcases lt_or_ge i.castSucc j with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have h1 : a j ≤ a i.succ := ha.antitone (Fin.castSucc_lt_iff_succ_le.mp h)
    exact div_pos_of_neg_of_neg (by linarith [(ht i).1]) (by linarith [ha h])
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    have h1 : a i.castSucc ≤ a j := ha.antitone h
    have h2 : a i.succ < a j := ha (lt_of_le_of_lt h Fin.castSucc_lt_succ)
    exact div_pos (by linarith [(ht i).2]) (by linarith)

/-- For distinct nodes, the residues of any `t` sum to one: the sum is the leading coefficient
of the monic polynomial `∏ᵢ (X - tᵢ)` (Lagrange interpolation). -/
theorem sum_interlacingResidue {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : Function.Injective a)
    (t : Fin n → ℝ) : ∑ j, interlacingResidue a t j = 1 := by
  set P : ℝ[X] := ∏ i : Fin n, (X - C (t i)) with hPdef
  have hmon : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (t i)
  have hdeg : P.degree = n := by
    rw [hPdef, degree_prod]; simp
  have h := Lagrange.leadingCoeff_eq_sum (s := univ) (v := a) (P := P)
    (fun x _ y _ hxy => ha hxy) (by rw [hdeg, card_univ, Fintype.card_fin]; norm_cast)
  rw [hmon.leadingCoeff] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [interlacingResidue_def, hPdef, eval_prod, filter_ne']
  simp

/-- The node denominators at two adjacent nodes have opposite signs. -/
theorem interlacing_denominator_mul_neg {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictAnti a)
    (i : Fin n) :
    (∏ k : Fin (n + 1) with k ≠ i.castSucc, (a i.castSucc - a k)) *
      (∏ k : Fin (n + 1) with k ≠ i.succ, (a i.succ - a k)) < 0 := by
  rw [prod_ne_eq_prod_succAbove (fun k => a i.castSucc - a k),
    prod_ne_eq_prod_succAbove (fun k => a i.succ - a k), ← prod_mul_distrib,
    ← mul_prod_erase univ _ (mem_univ i)]
  refine mul_neg_of_neg_of_pos ?_ (prod_pos fun l hl => ?_)
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    have := ha (Fin.castSucc_lt_succ (i := i))
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rcases lt_or_gt_of_ne (ne_of_mem_erase hl) with h | h
    · have h1 : l.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
      rw [Fin.succAbove_of_castSucc_lt _ _ h1,
        Fin.succAbove_of_castSucc_lt _ _ (h1.trans Fin.castSucc_lt_succ)]
      exact mul_pos_of_neg_of_neg (by linarith [ha h1])
        (by linarith [ha (h1.trans Fin.castSucc_lt_succ)])
    · have h1 : i.castSucc < l.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
      have h2 : i.succ ≤ l.castSucc := Fin.castSucc_lt_iff_succ_le.mp h1
      rw [Fin.succAbove_of_le_castSucc _ _ h1.le, Fin.succAbove_of_le_castSucc _ _ h2]
      exact mul_pos (by linarith [ha (h1.trans Fin.castSucc_lt_succ)])
        (by linarith [ha (lt_of_le_of_lt h2 Fin.castSucc_lt_succ)])

/-- For distinct nodes, the node denominator `∏_{k ≠ j} (aⱼ - a_k)` is nonzero. -/
theorem interlacing_denominator_ne_zero {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : Function.Injective a) (j : Fin (n + 1)) :
    ∏ k : Fin (n + 1) with k ≠ j, (a j - a k) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hk =>
    sub_ne_zero.mpr fun h => (mem_filter.mp hk).2 (ha h).symm

/-- Two interlacing root vectors occupy the same disjoint intervals, so a common value forces
equal indices. -/
theorem interlacing_index_eq {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictAnti a)
    {t s : Fin n → ℝ} (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc)
    (hs : ∀ i : Fin n, a i.succ < s i ∧ s i < a i.castSucc) {i k : Fin n}
    (h : s i = t k) : i = k := by
  by_contra hik
  rcases lt_or_gt_of_ne hik with hlt | hlt
  · have : a k.castSucc ≤ a i.succ :=
      ha.antitone (Fin.castSucc_lt_iff_succ_le.mp (Fin.castSucc_lt_castSucc_iff.mpr hlt))
    linarith [(hs i).1, (ht k).2]
  · have : a i.castSucc ≤ a k.succ :=
      ha.antitone (Fin.castSucc_lt_iff_succ_le.mp (Fin.castSucc_lt_castSucc_iff.mpr hlt))
    linarith [(hs i).2, (ht k).1]

/-- The monic polynomial with roots `t₀, …, t_{n-1}` has degree `n`. -/
theorem degree_prod_X_sub_C_fin {n : ℕ} (t : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (t i))).degree = (n : WithBot ℕ) := by
  rw [degree_prod]; simp

/-- Interlacing roots are strictly decreasing. -/
theorem interlacing_strictAnti {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictAnti a)
    {t : Fin n → ℝ} (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) : StrictAnti t := by
  intro i k hik
  have : a k.castSucc ≤ a i.succ :=
    ha.antitone (Fin.castSucc_lt_iff_succ_le.mp (Fin.castSucc_lt_castSucc_iff.mpr hik))
  linarith [(ht i).1, (ht k).2]

/-- Two interlacing root vectors whose monic polynomials agree at all nodes are equal. -/
theorem interlacing_eq_of_prod_eq {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictAnti a)
    {t s : Fin n → ℝ} (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc)
    (hs : ∀ i : Fin n, a i.succ < s i ∧ s i < a i.castSucc)
    (h : ∀ j, ∏ i, (a j - t i) = ∏ i, (a j - s i)) : t = s := by
  have hP : ∏ i : Fin n, (X - C (t i)) = ∏ i : Fin n, (X - C (s i)) := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := univ) (v := a)
      (fun x _ y _ hxy => ha.injective hxy) ?_ ?_ fun j _ => ?_
    · rw [degree_prod_X_sub_C_fin, card_univ, Fintype.card_fin]; exact_mod_cast n.lt_succ_self
    · rw [degree_prod_X_sub_C_fin, card_univ, Fintype.card_fin]; exact_mod_cast n.lt_succ_self
    · simpa [eval_prod] using h j
  funext i
  have h0 := congrArg (eval (s i)) hP
  simp only [eval_prod, eval_sub, eval_X, eval_C] at h0
  rw [prod_eq_zero (f := fun k => s i - s k) (mem_univ i) (sub_self _)] at h0
  obtain ⟨k, -, hk⟩ := prod_eq_zero_iff.mp h0
  have hk' := sub_eq_zero.mp hk
  obtain rfl := interlacing_index_eq ha ht hs hk'
  exact hk'.symm

/-- For distinct nodes and weights summing to one, there is a monic polynomial of degree `n`
with value `uⱼ ∏_{k ≠ j} (aⱼ - a_k)` at each node `aⱼ` (Lagrange interpolation). -/
theorem exists_monic_eval_eq_mul_denominator {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : Function.Injective a) {u : Fin (n + 1) → ℝ} (hsum : ∑ j, u j = 1) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree = n ∧
      ∀ j, Q.eval (a j) = u j * ∏ k : Fin (n + 1) with k ≠ j, (a j - a k) := by
  have hinj : Set.InjOn a (univ : Finset (Fin (n + 1))) := fun x _ y _ h => ha h
  set D : Fin (n + 1) → ℝ := fun j => ∏ k : Fin (n + 1) with k ≠ j, (a j - a k)
  set Q : ℝ[X] := Lagrange.interpolate univ a (fun j => u j * D j)
  have hQeval : ∀ j, Q.eval (a j) = u j * D j := fun j =>
    Lagrange.eval_interpolate_at_node _ hinj (mem_univ j)
  have hQdeg : Q.degree < (n + 1 : ℕ) := by
    have h := Lagrange.degree_interpolate_lt (fun j => u j * D j) hinj
    rw [card_univ, Fintype.card_fin] at h
    exact h
  have hcoeff : Q.coeff n = 1 := by
    have h := Lagrange.coeff_eq_sum hinj (P := Q) (by simpa using hQdeg)
    simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right] at h
    rw [h, ← hsum]
    refine sum_congr rfl fun j _ => ?_
    rw [hQeval, ← filter_ne', mul_div_assoc, div_self (interlacing_denominator_ne_zero ha j),
      mul_one]
  have hQ0 : Q ≠ 0 := fun h => by simp [h] at hcoeff
  have hQnat : Q.natDegree ≤ n := Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hQ0).mpr hQdeg)
  exact ⟨Q, monic_of_natDegree_le_of_coeff_eq_one n hQnat hcoeff,
    natDegree_eq_of_le_of_coeff_ne_zero hQnat (by rw [hcoeff]; exact one_ne_zero), hQeval⟩

/-- A monic polynomial of degree `n` vanishing at `n` distinct points `tᵢ` is `∏ᵢ (X - tᵢ)`. -/
theorem eq_prod_X_sub_C_of_monic_of_eval_eq_zero {n : ℕ} {Q : ℝ[X]} (hQ : Q.Monic)
    (hdeg : Q.natDegree = n) {t : Fin n → ℝ} (ht : Function.Injective t)
    (hroot : ∀ i, Q.eval (t i) = 0) : Q = ∏ i : Fin n, (X - C (t i)) := by
  have hmon' : (∏ i : Fin n, (X - C (t i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (t i)
  have hdQ : Q.degree = n := by rw [degree_eq_natDegree hQ.ne_zero, hdeg]
  have hdeg' : (Q - ∏ i : Fin n, (X - C (t i))).degree < n := by
    rw [← hdQ]
    exact degree_sub_lt_left (by rw [hdQ, degree_prod_X_sub_C_fin]) hQ.ne_zero
      (by rw [hQ.leadingCoeff, hmon'.leadingCoeff])
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ)
    (v := t) (fun x _ y _ h => ht h) (by simpa using hdeg') fun i _ => ?_)
  rw [eval_sub, hroot, eval_prod, prod_eq_zero (mem_univ i) (by simp), sub_self]

/-- Every point of the open simplex comes from some interlacing root vector. -/
theorem exists_interlacing_roots_of_residues {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictAnti a) {u : Fin (n + 1) → ℝ} (hu : ∀ j, 0 < u j) (hsum : ∑ j, u j = 1) :
    ∃ t : Fin n → ℝ, (∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) ∧
      ∀ j, interlacingResidue a t j = u j := by
  obtain ⟨Q, hQmon, hQnat, hQeval⟩ := exists_monic_eval_eq_mul_denominator ha.injective hsum
  have hroot : ∀ i : Fin n, ∃ x ∈ Set.Ioo (a i.succ) (a i.castSucc), Q.eval x = 0 := by
    intro i
    have hlt : a i.succ ≤ a i.castSucc := (ha Fin.castSucc_lt_succ).le
    have hneg : Q.eval (a i.castSucc) * Q.eval (a i.succ) < 0 := by
      rw [hQeval, hQeval]
      have := interlacing_denominator_mul_neg ha i
      have := mul_pos (hu i.castSucc) (hu i.succ)
      nlinarith
    have hc := (Polynomial.continuous Q).continuousOn (s := Set.Icc (a i.succ) (a i.castSucc))
    rcases lt_or_gt_of_ne (show Q.eval (a i.succ) ≠ 0 by rintro h; simp [h] at hneg) with h | h
    · exact intermediate_value_Ioo hlt hc ⟨h, by nlinarith⟩
    · exact intermediate_value_Ioo' hlt hc ⟨by nlinarith, h⟩
  choose t ht hQt using hroot
  refine ⟨t, ht, fun j => ?_⟩
  have hP := eq_prod_X_sub_C_of_monic_of_eval_eq_zero hQmon hQnat
    (interlacing_strictAnti ha ht).injective hQt
  have h1 : ∏ i, (a j - t i) = Q.eval (a j) := by rw [hP, eval_prod]; simp
  rw [interlacingResidue_def, h1, hQeval, mul_div_assoc,
    div_self (interlacing_denominator_ne_zero ha.injective j), mul_one]

/-- Interlacing residues are positive and sum to one. Andrews–Askey–Roy,
*Special Functions*, Lemma 8.4.1, pp. 411–412. -/
theorem interlacingResidue_pos_sum {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : StrictAnti a) (t : Fin n → ℝ)
    (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) :
    (∀ j, 0 < interlacingResidue a t j) ∧ (∑ j, interlacingResidue a t j) = 1 :=
  ⟨fun j => by
    rw [interlacingResidue_eq_prod]
    exact prod_pos fun i _ => interlacingResidue_factor_pos ha ht j i,
    sum_interlacingResidue ha.injective t⟩

/-- Every point of the open probability simplex determines exactly one interlacing
root vector. Andrews–Askey–Roy, *Special Functions*, Lemmas 8.4.1–8.4.2,
pp. 411–413. -/
theorem existsUnique_interlacing_roots_of_residues {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : StrictAnti a) (u : Fin (n + 1) → ℝ) (hu : ∀ j, 0 < u j)
    (hsum : ∑ j, u j = 1) :
    ∃! t : Fin n → ℝ,
      (∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) ∧
        ∀ j, interlacingResidue a t j = u j := by
  obtain ⟨t, ht, htu⟩ := exists_interlacing_roots_of_residues ha hu hsum
  refine ⟨t, ⟨ht, htu⟩, fun s ⟨hs, hsu⟩ => (interlacing_eq_of_prod_eq ha ht hs fun j => ?_).symm⟩
  have h := (htu j).trans (hsu j).symm
  rw [interlacingResidue_def, interlacingResidue_def] at h
  exact (div_left_inj₀ (interlacing_denominator_ne_zero ha.injective j)).mp h

/-! ### Cauchy's determinant and the Jacobian of the residue coordinates -/

/-- The product `∏_{k ≠ i} (X - y_k)` as a polynomial of degree less than `n`. -/
theorem natDegree_prod_erase_X_sub_C_lt {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    (∏ k ∈ univ.erase i, (X - C (y k))).natDegree < n := by
  rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C (y k)]
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin]
  have := i.pos
  omega

/-- The absolute Vandermonde determinant as a product over pairs `i < j`. -/
theorem abs_det_vandermonde_eq_prod {n : ℕ} (f : Fin n → ℝ) :
    |(Matrix.vandermonde f).det| = ∏ i, ∏ j, if i < j then |f i - f j| else 1 := by
  rw [Matrix.det_vandermonde, abs_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [abs_prod, ← prod_filter]
  exact prod_congr (by ext j; simp) fun j _ => abs_sub_comm _ _

/-- The product over ordered pairs `i ≠ k` of `|fᵢ - f_k|` is the square of the product over
pairs `i < k`. -/
theorem prod_abs_prod_erase_sub {n : ℕ} (f : Fin n → ℝ) :
    ∏ i, |∏ k ∈ univ.erase i, (f i - f k)| =
      (∏ i, ∏ j, if i < j then |f i - f j| else 1) ^ 2 := by
  have h : ∀ i, |∏ k ∈ univ.erase i, (f i - f k)| =
      (∏ k, if i < k then |f i - f k| else 1) * ∏ k, if k < i then |f k - f i| else 1 := by
    intro i
    rw [abs_prod, ← prod_mul_distrib, ← filter_ne', prod_filter]
    refine prod_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · simp
    · simp [h, h.ne, not_lt.mpr h.le, abs_sub_comm]
  rw [prod_congr rfl fun i _ => h i, prod_mul_distrib, prod_comm (s := univ) (t := univ)
    (f := fun i k => if k < i then |f k - f i| else 1), sq]

/-- Absolute value form of Cauchy's determinant:
`|det (1/(xⱼ - yᵢ))| ∏ⱼ |∏ᵢ (xⱼ - yᵢ)| = |det V(x)| |det V(y)|`. -/
theorem abs_det_cauchy_mul {n : ℕ} (x y : Fin n → ℝ) (hxy : ∀ j i, x j ≠ y i)
    (hy : Function.Injective y) :
    |(Matrix.of fun j i => 1 / (x j - y i)).det| * ∏ j, |∏ i, (x j - y i)| =
      |(Matrix.vandermonde x).det| * |(Matrix.vandermonde y).det| := by
  set L : Fin n → ℝ[X] := fun i => ∏ k ∈ univ.erase i, (X - C (y k))
  set c : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m => (L i).coeff m
  have hL : ∀ i z, (L i).eval z = ∑ m : Fin n, z ^ (m : ℕ) * c i m := fun i z => by
    rw [eval_eq_sum_range' (natDegree_prod_erase_X_sub_C_lt y i), ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun m _ => ?_
    simp only [c, Matrix.of_apply]
    ring
  have h1 : Matrix.diagonal (fun j => ∏ i, (x j - y i)) * Matrix.of (fun j i => 1 / (x j - y i))
      = Matrix.vandermonde x * c.transpose := by
    ext j i
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.transpose_apply]
    rw [← hL, ← mul_prod_erase univ _ (mem_univ i)]
    have hne : x j - y i ≠ 0 := sub_ne_zero.mpr (hxy j i)
    simp only [L, eval_prod, eval_sub, eval_X, eval_C, one_div]
    field_simp
  have h2 : Matrix.vandermonde y * c.transpose =
      Matrix.diagonal (fun i => (L i).eval (y i)) := by
    ext i' i
    rw [Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply, Matrix.transpose_apply]
    rw [← hL]
    by_cases h : i' = i
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h]
      simp only [L, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ i'⟩) (sub_self _)
  have d1 := congrArg Matrix.det h1
  have d2 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul] at d1
  rw [Matrix.det_mul, Matrix.det_diagonal] at d2
  have hVy : (Matrix.vandermonde y).det ≠ 0 := by
    rw [Ne, Matrix.det_vandermonde_eq_zero_iff]
    rintro ⟨i, j, h, hij⟩
    exact hij (hy h)
  have e2 : |∏ i, (L i).eval (y i)| = |(Matrix.vandermonde y).det| ^ 2 := by
    rw [abs_det_vandermonde_eq_prod, ← prod_abs_prod_erase_sub, abs_prod]
    simp [L, eval_prod]
  have e1 := congrArg abs d1
  have e3 := congrArg abs d2
  rw [abs_mul, abs_mul, abs_prod] at e1
  rw [abs_mul] at e3
  refine mul_right_cancel₀ (abs_ne_zero.mpr hVy) ?_
  linear_combination |(Matrix.vandermonde y).det| * e1 +
    |(Matrix.vandermonde x).det| * (e3 + e2)

/-- Splitting off the last point in the product over pairs `i < j`. -/
theorem prod_pairs_abs_sub_castSucc {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (∏ i, ∏ j, if i < j then |a i - a j| else 1) =
      (∏ i : Fin n, ∏ j : Fin n, if i < j then |a i.castSucc - a j.castSucc| else 1) *
        ∏ i : Fin n, |a i.castSucc - a (Fin.last n)| := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.prod_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last,
    ite_true, not_lt.mpr (Fin.le_last _), ite_false, prod_const_one, mul_one, prod_mul_distrib]

/-- The node denominators at the first `n` of `n + 1` points multiply (in absolute value) to the
product of the two pair products. -/
theorem prod_abs_denominator_castSucc {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∏ j : Fin n, |∏ k : Fin (n + 1) with k ≠ j.castSucc, (a j.castSucc - a k)| =
      (∏ i : Fin n, ∏ j : Fin n, if i < j then |a i.castSucc - a j.castSucc| else 1) *
        ∏ i, ∏ j, if i < j then |a i - a j| else 1 := by
  have h : ∀ j : Fin n, |∏ k : Fin (n + 1) with k ≠ j.castSucc, (a j.castSucc - a k)| =
      |∏ k ∈ univ.erase j, (a j.castSucc - a k.castSucc)| * |a j.castSucc - a (Fin.last n)| := by
    intro j
    rw [← abs_mul, prod_filter, Fin.prod_univ_castSucc, ← filter_ne', prod_filter]
    simp [Fin.castSucc_inj, (Fin.castSucc_lt_last j).ne', abs_mul]
  rw [prod_congr rfl fun j _ => h j, prod_mul_distrib,
    prod_abs_prod_erase_sub (fun k => a k.castSucc), prod_pairs_abs_sub_castSucc, sq]
  ring

/-- For a strictly decreasing family, the product of the differences over pairs `i < j` is the
product of their absolute values. -/
theorem prod_pairs_sub_eq_abs {m : ℕ} {f : Fin m → ℝ} (hf : StrictAnti f) :
    (∏ i, ∏ j, if i < j then f i - f j else 1) =
      ∏ i, ∏ j, if i < j then |f i - f j| else 1 :=
  prod_congr rfl fun i _ => prod_congr rfl fun j _ => by
    split_ifs with h
    · exact (abs_of_pos (sub_pos.mpr (hf h))).symm
    · rfl

/-- The partial derivatives of a residue: `∂uⱼ/∂tᵢ = -uⱼ/(aⱼ - tᵢ)`. -/
theorem hasFDerivAt_interlacingResidue {n : ℕ} {a : Fin (n + 1) → ℝ} {t : Fin n → ℝ}
    (j : Fin (n + 1)) (hD : ∏ k : Fin (n + 1) with k ≠ j, (a j - a k) ≠ 0)
    (ht : ∀ i, a j - t i ≠ 0) :
    HasFDerivAt (fun v : Fin n → ℝ => interlacingResidue a v j)
      (∑ i : Fin n, (-interlacingResidue a t j / (a j - t i)) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) t := by
  set D := ∏ k : Fin (n + 1) with k ≠ j, (a j - a k)
  have h := (HasFDerivAt.finsetProd (u := univ) fun i _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i t).const_sub (a j)).mul_const D⁻¹
  have hf : (fun v : Fin n → ℝ => interlacingResidue a v j) =
      fun v => (∏ i, (a j - v i)) * D⁻¹ :=
    funext fun v => by rw [interlacingResidue_def, div_eq_mul_inv]
  rw [hf]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [interlacingResidue_def, ← mul_prod_erase univ (fun l => a j - t l) (mem_univ i),
    show ∏ k : Fin (n + 1) with k ≠ j, (a j - a k) = D from rfl]
  field_simp [ht i]

/-- The derivative and absolute Jacobian determinant of the residue coordinates.
Andrews–Askey–Roy, *Special Functions*, Lemma 8.4.3, pp. 413–414. The determinant uses the first
`n` residues;
the omitted last coordinate is fixed by their sum being one. -/
theorem interlacingResidue_jacobian {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : StrictAnti a) (t : Fin n → ℝ)
    (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) :
    (∀ j : Fin n, HasFDerivAt (fun v : Fin n → ℝ => interlacingResidue a v j.castSucc)
      (∑ i : Fin n, (-interlacingResidue a t j.castSucc / (a j.castSucc - t i)) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) t) ∧
    |Matrix.det (fun j i : Fin n => -interlacingResidue a t j.castSucc /
      (a j.castSucc - t i))| =
      (∏ i : Fin n, ∏ j : Fin n, if i < j then t i - t j else 1) /
        ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), if i < j then a i - a j else 1 := by
  have hne : ∀ j i, a j - t i ≠ 0 := fun j i h => by
    have := interlacingResidue_factor_pos ha ht j i
    rw [h, zero_div] at this
    exact lt_irrefl _ this
  refine ⟨fun j => hasFDerivAt_interlacingResidue j.castSucc
    (interlacing_denominator_ne_zero ha.injective _) (hne _), ?_⟩
  set x : Fin n → ℝ := fun j => a j.castSucc
  have hM : (Matrix.det fun j i : Fin n => -interlacingResidue a t j.castSucc /
      (a j.castSucc - t i)) =
      (∏ j : Fin n, -interlacingResidue a t j.castSucc) *
        (Matrix.of fun j i => 1 / (x j - t i)).det := by
    rw [← Matrix.det_mul_column]; congr 1; ext j i; simp only [Matrix.of_apply, x]; ring
  have hC := abs_det_cauchy_mul x t (fun j i => sub_ne_zero.mp (hne _ i))
    (interlacing_strictAnti ha ht).injective
  have hD := prod_abs_denominator_castSucc a
  have hQx : (∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| else 1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by
      split_ifs with h
      · exact abs_ne_zero.mpr (sub_ne_zero.mpr (ha.injective.ne (Fin.castSucc_lt_castSucc_iff.mpr
          h).ne))
      · exact one_ne_zero
  rw [hM, abs_mul, abs_prod, prod_pairs_sub_eq_abs
    (interlacing_strictAnti ha ht), prod_pairs_sub_eq_abs ha, ← abs_det_vandermonde_eq_prod,
    ← abs_det_vandermonde_eq_prod]
  rw [abs_det_vandermonde_eq_prod, abs_det_vandermonde_eq_prod] at hC
  rw [abs_det_vandermonde_eq_prod, abs_det_vandermonde_eq_prod]
  simp_rw [abs_neg, interlacingResidue_def, abs_div]
  simp only [x] at hC hQx
  rw [prod_div_distrib, hD, div_mul_eq_mul_div, mul_comm, hC, mul_div_mul_left _ _ hQx]

end DLMF.Selberg
