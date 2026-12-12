/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.QSeries.BaileyIdentities
import DLMF.QSeries.Identities
import DLMF.QSeries.RamanujanPsi
import Mathlib.Data.Fin.Tuple.Finset

/-!
# Finite Rogers sums and the Andrews–Gordon multisum

Andrews, Askey and Roy, *Special Functions*, §§12.1 and 12.4. The finite
bilateral sums use integer indices and nonnegative pentagonal exponents. The
multisum is an ordinary summable family of decreasing finite tuples. Its sum follows from
the iterated limiting Bailey lemma and the Jacobi triple product.
-/

public section

open Finset
open scoped Classical

noncomputable section

namespace DLMF.QSeries

/-- The even finite Rogers sum `S₂ₗ` of Andrews–Askey–Roy, *Special Functions*,
§12.1. -/
@[expose]
def finiteRogersEven (q : ℂ) (l : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
    (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
      (qPochhammer q q ((l : ℤ) + k).toNat *
        qPochhammer q q ((l : ℤ) - k).toNat)

/-- The defining finite bilateral sum. -/
theorem finiteRogersEven_def (q : ℂ) (l : ℕ) :
    finiteRogersEven q l =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
          (qPochhammer q q ((l : ℤ) + k).toNat *
            qPochhammer q q ((l : ℤ) - k).toNat) := rfl

/-- The odd finite Rogers sum `S₂ₗ₊₁` of Andrews–Askey–Roy, *Special Functions*,
§12.1. -/
@[expose]
def finiteRogersOdd (q : ℂ) (l : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) ((l : ℤ) + 1),
    (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
      (qPochhammer q q ((l : ℤ) + 1 - k).toNat *
        qPochhammer q q ((l : ℤ) + k).toNat)

/-- The defining finite bilateral sum. -/
theorem finiteRogersOdd_def (q : ℂ) (l : ℕ) :
    finiteRogersOdd q l =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) ((l : ℤ) + 1),
        (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
          (qPochhammer q q ((l : ℤ) + 1 - k).toNat *
            qPochhammer q q ((l : ℤ) + k).toNat) := rfl

namespace FiniteRogers

/-- The pentagonal exponent `k(3k - 1)/2` is a nonnegative integer: `2 ⌊k(3k-1)/2⌋₊ = k(3k-1)`. -/
theorem two_mul_toNat_pentagonal (k : ℤ) :
    2 * (((k * (3 * k - 1) / 2).toNat : ℕ) : ℤ) = k * (3 * k - 1) := by
  have heven : (2 : ℤ) ∣ k * (3 * k - 1) := by
    have : k * (3 * k - 1) = k * (k - 1) + 2 * (k * k) := by ring
    rw [this]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
  have hnn : 0 ≤ k * (3 * k - 1) := by
    rcases le_or_gt 0 k with h | h
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [← h']; simp
      · exact mul_nonneg h (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by linarith)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num)), Int.mul_ediv_cancel' heven]

/-- `(q;q)_m ≠ 0` when `(q;q)_n ≠ 0` and `m ≤ n`. -/
theorem qPochhammer_self_ne_zero_of_le {q : ℂ} {m n : ℕ} (h : m ≤ n)
    (hn : qPochhammer q q n ≠ 0) : qPochhammer q q m ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [qPochhammer_add] at hn
  exact left_ne_zero_of_mul hn

/-- `(-1)^(1 - k) = -(-1)^k` for integer `k`. -/
theorem neg_one_zpow_one_sub (k : ℤ) : (-1 : ℂ) ^ (1 - k) = -(-1 : ℂ) ^ k := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg_one, zpow_one,
    neg_one_mul]

/-- `(-1)^(-k) = (-1)^k` for integer `k`. -/
theorem neg_one_zpow_neg' (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg_one]

/-- Removing one factor: `x/(q;q)_n = x(1 - q^{n+1})/(q;q)_{n+1}` when `(q;q)_{n+1} ≠ 0`. -/
theorem div_qPochhammer_eq {q : ℂ} {n : ℕ} (hn : qPochhammer q q (n + 1) ≠ 0) (x y : ℂ) :
    x / (qPochhammer q q n * y) = x * (1 - q ^ (n + 1)) / (qPochhammer q q (n + 1) * y) := by
  rw [qPochhammer_succ, ← pow_succ'] at hn ⊢
  have h1 : 1 - q ^ (n + 1) ≠ 0 := right_ne_zero_of_mul hn
  rw [mul_right_comm, mul_div_mul_right _ _ h1]

/-- The finite Rogers sums satisfy `S₂ₗ = S₂ₗ₊₁` when `(q;q)_{2l+1} ≠ 0`: the difference is a
bilateral sum that changes sign under `k ↦ 1 - k`. -/
theorem even_eq_odd {q : ℂ} {l : ℕ} (hq : qPochhammer q q (2 * l + 1) ≠ 0) :
    finiteRogersEven q l = finiteRogersOdd q l := by
  set e : ℤ → ℕ := fun k => (k * (3 * k - 1) / 2).toNat with he
  have hP (n : ℕ) (hn : n ≤ 2 * l + 1) := qPochhammer_self_ne_zero_of_le hn hq
  have hext : finiteRogersEven q l = ∑ k ∈ Icc (-(l : ℤ)) ((l : ℤ) + 1),
      (-1 : ℂ) ^ k * q ^ e k * (1 - q ^ ((l : ℤ) + 1 - k).toNat) /
        (qPochhammer q q ((l : ℤ) + 1 - k).toNat * qPochhammer q q ((l : ℤ) + k).toNat) := by
    rw [finiteRogersEven_def]
    refine Finset.sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl (by omega)) ?_ ?_
    · intro k hk
      simp only [mem_sdiff, mem_Icc] at hk
      have : (l : ℤ) + 1 - k = 0 := by omega
      simp [this]
    · intro k hk
      simp only [mem_Icc] at hk
      have h1 : ((l : ℤ) + 1 - k).toNat = ((l : ℤ) - k).toNat + 1 := by omega
      rw [mul_comm (qPochhammer q q ((l : ℤ) + k).toNat), h1,
        div_qPochhammer_eq (hP _ (by omega))]
  rw [hext, finiteRogersOdd_def, ← sub_eq_zero, ← sum_sub_distrib]
  rw [sum_congr rfl (g := fun k => -((-1 : ℂ) ^ k * q ^ (e k + ((l : ℤ) + 1 - k).toNat) /
      (qPochhammer q q ((l : ℤ) + 1 - k).toNat * qPochhammer q q ((l : ℤ) + k).toNat)))
      fun k _ => by rw [pow_add]; ring, sum_neg_distrib, neg_eq_zero]
  refine sum_involution (fun k _ => 1 - k) (fun k hk => ?_) (fun k _ _ => by omega)
    (fun k hk => by simp only [mem_Icc] at hk ⊢; omega) (fun k _ => by ring)
  simp only [mem_Icc] at hk
  have hexp : e (1 - k) + ((l : ℤ) + 1 - (1 - k)).toNat = e k + ((l : ℤ) + 1 - k).toNat := by
    have h1 := two_mul_toNat_pentagonal k
    have h2 := two_mul_toNat_pentagonal (1 - k)
    have h3 : ((((l : ℤ) + 1 - (1 - k)).toNat : ℕ) : ℤ) = (l : ℤ) + 1 - (1 - k) :=
      Int.toNat_of_nonneg (by omega)
    have h4 : ((((l : ℤ) + 1 - k).toNat : ℕ) : ℤ) = (l : ℤ) + 1 - k :=
      Int.toNat_of_nonneg (by omega)
    apply Nat.cast_injective (R := ℤ)
    push_cast
    simp only [he]
    linarith
  rw [hexp, show (l : ℤ) + 1 - (1 - k) = (l : ℤ) + k by ring,
    show (l : ℤ) + (1 - k) = (l : ℤ) + 1 - k by ring, neg_one_zpow_one_sub]
  ring

/-- For an even weight `D`, `∑_{|k| ≤ m} (-1)^k q^{k(3k-1)/2 + m + k}/D(k)` equals
`∑_{|k| ≤ m} (-1)^k q^{k(3k-1)/2 + m}/D(k)`, by the substitution `k ↦ -k`. -/
theorem sum_shift_of_even (q : ℂ) (m : ℕ) (D : ℤ → ℂ) (hD : ∀ k, D (-k) = D k) :
    ∑ k ∈ Icc (-(m : ℤ)) m,
        (-1 : ℂ) ^ k * q ^ ((k * (3 * k - 1) / 2).toNat + ((m : ℤ) + k).toNat) / D k =
      ∑ k ∈ Icc (-(m : ℤ)) m, (-1 : ℂ) ^ k * q ^ ((k * (3 * k - 1) / 2).toNat + m) / D k := by
  refine (Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun k hk => ?_)).symm
  · simp only [mem_Icc] at hk ⊢; omega
  · simp only [mem_Icc] at hk ⊢; omega
  simp only [mem_Icc] at hk
  have hexp : ((-k) * (3 * (-k) - 1) / 2).toNat + ((m : ℤ) + -k).toNat =
      (k * (3 * k - 1) / 2).toNat + m := by
    have h1 := two_mul_toNat_pentagonal k
    have h2 := two_mul_toNat_pentagonal (-k)
    have h3 : ((((m : ℤ) + -k).toNat : ℕ) : ℤ) = (m : ℤ) + -k := Int.toNat_of_nonneg (by omega)
    apply Nat.cast_injective (R := ℤ)
    push_cast
    linarith
  rw [hexp, hD, neg_one_zpow_neg']

/-- The finite Rogers sums satisfy `S₂ₗ₊₁ = (1 - q^{l+1}) S₂ₗ₊₂` when `(q;q)_{2l+2} ≠ 0`: the
correction term is invariant under `k ↦ -k`. -/
theorem odd_eq_mul_even {q : ℂ} {l : ℕ} (hq : qPochhammer q q (2 * l + 2) ≠ 0) :
    finiteRogersOdd q l = (1 - q ^ (l + 1)) * finiteRogersEven q (l + 1) := by
  set e : ℤ → ℕ := fun k => (k * (3 * k - 1) / 2).toNat
  have hP (n : ℕ) (hn : n ≤ 2 * l + 2) := qPochhammer_self_ne_zero_of_le hn hq
  set D : ℤ → ℂ := fun k =>
    qPochhammer q q ((l : ℤ) + 1 + k).toNat * qPochhammer q q ((l : ℤ) + 1 - k).toNat with hD
  have hDneg (k : ℤ) : D (-k) = D k := by
    simp only [hD, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  rw [finiteRogersEven_def, finiteRogersOdd_def]
  push_cast
  have hext : ∑ k ∈ Icc (-(l : ℤ)) ((l : ℤ) + 1), (-1 : ℂ) ^ k * q ^ e k /
        (qPochhammer q q ((l : ℤ) + 1 - k).toNat * qPochhammer q q ((l : ℤ) + k).toNat) =
      ∑ k ∈ Icc (-((l : ℤ) + 1)) ((l : ℤ) + 1),
        (-1 : ℂ) ^ k * q ^ e k * (1 - q ^ ((l : ℤ) + 1 + k).toNat) / D k := by
    refine Finset.sum_subset_zero_on_sdiff (Icc_subset_Icc (by omega) le_rfl) ?_ ?_
    · intro k hk
      simp only [mem_sdiff, mem_Icc] at hk
      have : (l : ℤ) + 1 + k = 0 := by omega
      simp [this]
    · intro k hk
      simp only [mem_Icc] at hk
      have h1 : ((l : ℤ) + 1 + k).toNat = ((l : ℤ) + k).toNat + 1 := by omega
      simp only [hD, h1]
      rw [mul_comm (qPochhammer q q ((l : ℤ) + 1 - k).toNat),
        div_qPochhammer_eq (hP _ (by omega))]
  have hshift : ∑ k ∈ Icc (-((l : ℤ) + 1)) ((l : ℤ) + 1),
        (-1 : ℂ) ^ k * q ^ (e k + ((l : ℤ) + 1 + k).toNat) / D k =
      ∑ k ∈ Icc (-((l : ℤ) + 1)) ((l : ℤ) + 1), (-1 : ℂ) ^ k * q ^ (e k + (l + 1)) / D k := by
    have h := sum_shift_of_even q (l + 1) D hDneg
    push_cast at h
    exact h
  have hdiff : (∑ k ∈ Icc (-((l : ℤ) + 1)) ((l : ℤ) + 1), (-1 : ℂ) ^ k * q ^ e k / D k) -
      ∑ k ∈ Icc (-((l : ℤ) + 1)) ((l : ℤ) + 1),
        (-1 : ℂ) ^ k * q ^ e k * (1 - q ^ ((l : ℤ) + 1 + k).toNat) / D k =
      q ^ (l + 1) * ∑ k ∈ Icc (-((l : ℤ) + 1)) ((l : ℤ) + 1), (-1 : ℂ) ^ k * q ^ e k / D k := by
    rw [← sum_sub_distrib, mul_sum]
    rw [sum_congr rfl fun k _ => (by rw [pow_add]; ring :
      (-1 : ℂ) ^ k * q ^ e k / D k - (-1 : ℂ) ^ k * q ^ e k * (1 - q ^ ((l : ℤ) + 1 + k).toNat) /
        D k = (-1 : ℂ) ^ k * q ^ (e k + ((l : ℤ) + 1 + k).toNat) / D k), hshift]
    exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  rw [hext]
  simp only [hD] at hdiff ⊢
  linear_combination -hdiff

end FiniteRogers

/-- Both finite Rogers sums equal `1/(q;q)_l`:
`S₂ₗ(q) = S₂ₗ₊₁(q) = 1/(q;q)_l` (Andrews–Askey–Roy, *Special Functions*, Lemma 12.1.1). The
identity is one of rational functions of `q`; it holds wherever the denominators
`(q;q)_j`, `j ≤ 2l + 1`, are nonzero, which the hypothesis `(q;q)_{2l+1} ≠ 0` ensures. -/
theorem finiteRogers_eq_inv_qPochhammer {q : ℂ} {l : ℕ} (hq : qPochhammer q q (2 * l + 1) ≠ 0) :
    finiteRogersEven q l = (qPochhammer q q l)⁻¹ ∧
      finiteRogersOdd q l = (qPochhammer q q l)⁻¹ := by
  suffices h : finiteRogersEven q l = (qPochhammer q q l)⁻¹ from
    ⟨h, (FiniteRogers.even_eq_odd hq) ▸ h⟩
  induction l with
  | zero => simp [finiteRogersEven_def]
  | succ l ih =>
    have h2 : qPochhammer q q (2 * l + 2) ≠ 0 :=
      FiniteRogers.qPochhammer_self_ne_zero_of_le (by omega) hq
    have h1 : qPochhammer q q (2 * l + 1) ≠ 0 :=
      FiniteRogers.qPochhammer_self_ne_zero_of_le (by omega) hq
    have hl : qPochhammer q q (l + 1) ≠ 0 :=
      FiniteRogers.qPochhammer_self_ne_zero_of_le (by omega) hq
    have hrec := FiniteRogers.odd_eq_mul_even h2
    rw [← FiniteRogers.even_eq_odd h1, ih h1] at hrec
    rw [qPochhammer_succ, ← pow_succ'] at hl ⊢
    have h0 : 1 - q ^ (l + 1) ≠ 0 := right_ne_zero_of_mul hl
    rw [mul_inv, hrec, mul_comm, inv_mul_cancel_left₀ h0]

/-- The paired first-order recurrences of the finite Rogers sums,
`S₂ₗ = S₂ₗ₊₁` and `S₂ₗ₊₁ = (1 - q^{l+1}) S₂ₗ₊₂` (Andrews–Askey–Roy, *Special Functions*, §12.1),
for `(q;q)_{2l+3} ≠ 0`. -/
theorem finiteRogers_recurrences {q : ℂ} {l : ℕ} (hq : qPochhammer q q (2 * l + 3) ≠ 0) :
    finiteRogersEven q l = finiteRogersOdd q l ∧
      finiteRogersOdd q l = (1 - q ^ (l + 1)) * finiteRogersEven q (l + 1) := by
  have h1 : qPochhammer q q (2 * l + 1) ≠ 0 := by
    rw [show 2 * l + 3 = 2 * l + 1 + 2 by ring, qPochhammer_add] at hq
    exact left_ne_zero_of_mul hq
  have hl : qPochhammer q q (l + 1) ≠ 0 := by
    rw [show 2 * l + 1 = l + 1 + l by ring, qPochhammer_add] at h1
    exact left_ne_zero_of_mul h1
  obtain ⟨he, ho⟩ := finiteRogers_eq_inv_qPochhammer h1
  obtain ⟨he', -⟩ := finiteRogers_eq_inv_qPochhammer (l := l + 1) (by
    rwa [show 2 * (l + 1) + 1 = 2 * l + 3 by ring])
  refine ⟨he.trans ho.symm, ?_⟩
  have h0 : 1 - q ^ (l + 1) ≠ 0 := by
    rw [qPochhammer_succ, ← pow_succ'] at hl; exact right_ne_zero_of_mul hl
  rw [ho, he', qPochhammer_succ, ← pow_succ', mul_inv, mul_comm, mul_assoc,
    inv_mul_cancel₀ h0, mul_one]

/-- The decreasing-tuple summand in the Andrews–Gordon identity, with a final zero
coordinate. Andrews–Askey–Roy, *Special Functions*, §12.4. -/
@[expose]
def andrewsGordonTerm (k : ℕ) (q : ℂ) (v : Fin (k + 1) → ℕ) : ℂ :=
  if Antitone v ∧ v (Fin.last k) = 0 then
    q ^ (∑ i : Fin k, v i.castSucc ^ 2) /
      (∏ i : Fin k, qPochhammer q q (v i.castSucc - v i.succ))
  else 0

/-- The explicit tuple summand, including its monotonicity and final-zero restriction. -/
theorem andrewsGordonTerm_def (k : ℕ) (q : ℂ) (v : Fin (k + 1) → ℕ) :
    andrewsGordonTerm k q v =
      if Antitone v ∧ v (Fin.last k) = 0 then
        q ^ (∑ i : Fin k, v i.castSucc ^ 2) /
          (∏ i : Fin k, qPochhammer q q (v i.castSucc - v i.succ))
      else 0 := rfl

namespace AndrewsGordon

/-- Prepending n preserves antitonicity exactly when n bounds the first entry of the tail. -/
private theorem antitone_cons_iff {k : ℕ} (n : ℕ) (v : Fin (k + 1) → ℕ) :
    Antitone (Fin.cons n v) ↔ v 0 ≤ n ∧ Antitone v := by
  constructor
  · intro h
    exact ⟨h (Fin.zero_le (0 : Fin (k + 1)).succ), fun i j hij =>
      h (Fin.succ_le_succ_iff.mpr hij)⟩
  · rintro ⟨hzero, hv⟩ i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro _
        simpa using (hv (Fin.zero_le j)).trans hzero
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro hij
        exact hv (Fin.succ_le_succ_iff.mp hij)

/-- Andrews–Gordon summand truncated at n with the extra q-Pochhammer denominator. -/
private def boundedTerm (q : ℂ) (k n : ℕ) (v : Fin (k + 1) → ℕ) : ℂ :=
  if v 0 ≤ n then andrewsGordonTerm k q v / qPochhammer q q (n - v 0) else 0

/-- Separate the leading quadratic factor from an Andrews–Gordon term. -/
private theorem term_cons {q : ℂ} {k : ℕ} (n : ℕ) (v : Fin (k + 1) → ℕ) :
    andrewsGordonTerm (k + 1) q (Fin.cons n v) = q ^ (n * n) * boundedTerm q k n v := by
  classical
  by_cases hn : v 0 ≤ n <;> by_cases hv : Antitone v <;> by_cases hz : v (Fin.last k) = 0 <;>
    simp [andrewsGordonTerm_def, boundedTerm, antitone_cons_iff, Fin.cons_last, hn, hv, hz]
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  have hcast (i : Fin k) : i.succ.castSucc = i.castSucc.succ := rfl
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hcast, pow_add, pow_two]
  ring

/-- Finite Bailey recursion starting from the unit sequence. -/
private def beta (q : ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ j ∈ range (n + 1), q ^ (j * j) * beta q k j / qPochhammer q q (n - j)

/-- The extra constraint on the first coordinate bounds every coordinate. -/
private theorem summable_boundedTerm (q : ℂ) (k n : ℕ) :
    Summable (boundedTerm q k n) := by
  classical
  refine (hasSum_sum_of_ne_finset_zero (s := Fintype.piFinset (fun _ => range (n + 1)))
    (f := boundedTerm q k n) fun v hv => ?_).summable
  unfold boundedTerm andrewsGordonTerm
  split_ifs with h h'
  · exfalso
    apply hv
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      (Nat.lt_succ_of_le ((h'.1 (Fin.zero_le i)).trans h))
  · simp
  · rfl

/-- The bounded sum is the next iterate of the Bailey recursion. -/
private theorem tsum_boundedTerm (q : ℂ) (k : ℕ) (n : ℕ) :
    (∑' v, boundedTerm q k n v) = beta q (k + 1) n := by
  induction k generalizing n with
  | zero =>
    rw [tsum_eq_single (0 : Fin 1 → ℕ)]
    · rw [beta, sum_eq_single 0]
      · simp [boundedTerm, andrewsGordonTerm, beta, show Antitone (0 : Fin 1 → ℕ) from
          fun _ _ _ => le_rfl]
      · exact fun j _ hj => by simp [beta, hj]
      · simp
    · intro v hv
      have hv' : v 0 ≠ 0 := by
        intro he
        exact hv (funext fun i => by rw [Subsingleton.elim i 0]; exact he)
      simp [boundedTerm, andrewsGordonTerm, hv']
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 2) => ℕ)
    have hsum : Summable (fun p => boundedTerm q (k + 1) n (e p)) :=
      e.summable_iff.mpr (summable_boundedTerm q (k + 1) n)
    rw [← e.tsum_eq (boundedTerm q _ n), hsum.tsum_prod]
    have hf (j : ℕ) : (∑' v : Fin (k + 1) → ℕ,
          boundedTerm q (k + 1) n (e (j, v))) =
        if j ≤ n then q ^ (j * j) * beta q (k + 1) j / qPochhammer q q (n - j) else 0 := by
      by_cases hj : j ≤ n
      · have he (v : Fin (k + 1) → ℕ) :
            boundedTerm q (k + 1) n (e (j, v)) =
              q ^ (j * j) * boundedTerm q k j v / qPochhammer q q (n - j) := by
          change boundedTerm q (k + 1) n (Fin.cons j v) = _
          rw [boundedTerm, ite_eq_left (by simpa using hj), term_cons]
          simp
        simp_rw [he, div_eq_mul_inv]
        rw [tsum_mul_right, tsum_mul_left, ih, ite_eq_left hj]
      · simp [e, boundedTerm, hj]
    simp_rw [hf]
    rw [tsum_eq_sum (s := range (n + 1)), beta]
    · exact sum_congr rfl fun j hj => by simp [Nat.le_of_lt_succ (mem_range.mp hj)]
    · exact fun j hj => by simp [show ¬j ≤ n by simpa [Nat.lt_succ_iff] using hj]

set_option maxHeartbeats 800000 in
/-- The Andrews–Gordon summand is absolutely summable on natural tuples. -/
private theorem summable_term {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (andrewsGordonTerm k q) := by
  have hgeo := summable_geometric_of_lt_one (norm_nonneg q) hq
  have htuple (l : ℕ) : Summable (fun v : Fin l → ℕ => ‖q‖ ^ (∑ i, v i)) := by
    induction l with
    | zero => exact (hasSum_fintype _).summable
    | succ l ih =>
      let e := Fin.consEquiv (fun _ : Fin (l + 1) => ℕ)
      have hm : Summable (fun p : ℕ × (Fin l → ℕ) => ‖q‖ ^ p.1 * ‖q‖ ^ (∑ i, p.2 i)) :=
        @Summable.mul_of_nonneg ℕ (Fin l → ℕ) (fun n => ‖q‖ ^ n)
          (fun v => ‖q‖ ^ (∑ i, v i)) hgeo ih
          (fun n => pow_nonneg (norm_nonneg q) n)
          (fun v => pow_nonneg (norm_nonneg q) (∑ i, v i))
      apply e.summable_iff.mp
      convert hm using 1
      funext p
      simp only [Function.comp_def, e, Fin.consEquiv_apply, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, pow_add]
  obtain ⟨C, hC⟩ := RamanujanPsi.exists_norm_inv_qPochhammer_le hq
    (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hC0 := (norm_nonneg _).trans (hC 0)
  refine Summable.of_norm_bounded ((htuple (k + 1)).mul_left (C ^ k)) fun v => ?_
  rw [andrewsGordonTerm_def]
  split_ifs with hv
  · have hs : ∑ i : Fin (k + 1), v i ≤ ∑ i : Fin k, v i.castSucc ^ 2 := by
      rw [Fin.sum_univ_castSucc, hv.2, add_zero]
      exact sum_le_sum fun i _ => by simpa [pow_two] using Nat.le_mul_self (v i.castSucc)
    rw [div_eq_mul_inv, norm_mul, norm_pow, ← prod_inv_distrib, norm_prod]
    have hprod : ∏ i : Fin k, ‖(qPochhammer q q (v i.castSucc - v i.succ))⁻¹‖ ≤ C ^ k := by
      calc
        _ ≤ ∏ _i : Fin k, C :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hC (v i.castSucc - v i.succ))
        _ = _ := by simp
    rw [mul_comm (C ^ k)]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hs) hprod
      (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · simp only [norm_zero]
    positivity

/-- Sum the quadratic weighting of the Bailey iterates. -/
private theorem hasSum_weightedBeta {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n => q ^ (n * n) * beta q (k + 1) n)
      (∑' v, andrewsGordonTerm (k + 1) q v) := by
  let e := Fin.consEquiv (fun _ : Fin (k + 2) => ℕ)
  have hs : Summable (fun p => andrewsGordonTerm (k + 1) q (e p)) :=
    e.summable_iff.mpr (summable_term hq _)
  rw [← e.tsum_eq (andrewsGordonTerm (k + 1) q), hs.tsum_prod]
  have he (n : ℕ) :
      (∑' v : Fin (k + 1) → ℕ, andrewsGordonTerm (k + 1) q (e (n, v))) =
        q ^ (n * n) * beta q (k + 1) n := by
    simp only [e, Fin.consEquiv_apply, term_cons, tsum_mul_left, tsum_boundedTerm]
  simpa only [he] using hs.prod.hasSum

/-- Iterating the finite limiting Bailey step from the unit pair produces the nested sums. -/
private theorem beta_pair {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    DLMF.QSeries.Bailey.IsBaileyPair 1 q
      (fun n => q ^ (k * (n * n)) * DLMF.QSeries.Bailey.unitAlpha 1 q n) (beta q k) := by
  have hQ (n : ℕ) := qPochhammer_self_ne_zero hq n
  induction k with
  | zero =>
    intro n
    simpa [beta] using (DLMF.QSeries.Bailey.unit_pair 1 q n (fun m _ => hQ m)
      (by simpa using hQ (n + n)))
  | succ k ih =>
    intro n
    have H := DLMF.QSeries.Bailey.bailey_limit_relation (n := n) (α := fun j =>
        q ^ (k * (j * j)) * DLMF.QSeries.Bailey.unitAlpha 1 q j) (β := beta q k)
      (fun j _ => ih j) (fun m _ => hQ m) (by simpa using hQ (n + n))
    rw [beta]
    simp only [one_pow, one_mul] at H
    rw [H]
    congr 1
    ext j
    simp only [Nat.add_mul, one_mul, pow_add]
    ring

/-- The degree-zero Andrews–Gordon sum is one. -/
private theorem term_zero_degree (q : ℂ) :
    HasSum (andrewsGordonTerm 0 q) 1 := by
  have hanti : Antitone (0 : Fin 1 → ℕ) := fun _ _ _ => le_rfl
  suffices he : andrewsGordonTerm 0 q = fun v => if v = 0 then 1 else 0 by
    rw [he]
    exact hasSum_ite_eq 0 1
  funext v
  by_cases hv : v = 0
  · subst v
    simp [andrewsGordonTerm_def, hanti]
  · have hv' : v 0 ≠ 0 := by
      intro h
      exact hv (funext fun i => by rw [show i = 0 by ext; omega]; exact h)
    simp [andrewsGordonTerm_def, hv, hv']

/-- Quadratic weighting of the initial Bailey sequence gives a sum of one. -/
private theorem hasSum_weightedBeta_zero_degree (q : ℂ) :
    HasSum (fun n => q ^ (n * n) * beta q 0 n) (∑' v, andrewsGordonTerm 0 q v) := by
  rw [(term_zero_degree q).tsum_eq]
  refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst n; simp [beta]
  · simp [beta, hn]

/-- At base zero only the zero tuple contributes to the Andrews–Gordon sum. -/
private theorem term_zero_base (k : ℕ) :
    HasSum (andrewsGordonTerm k 0) 1 := by
  have hanti : Antitone (0 : Fin (k + 1) → ℕ) := fun _ _ _ => le_rfl
  have he : andrewsGordonTerm k 0 = fun v => if v = 0 then 1 else 0 := by
    funext v
    by_cases hv : v = 0
    · subst v
      simp [andrewsGordonTerm_def, hanti, qPochhammer_eq_prod]
    · rw [andrewsGordonTerm_def, ite_eq_right hv]
      split_ifs with h
      · have hsum : ∑ i : Fin k, v i.castSucc ^ 2 ≠ 0 := by
          intro hsum
          apply hv
          funext i
          refine Fin.lastCases h.2 (fun j => ?_) i
          have hpow : v j.castSucc ^ 2 = 0 := Finset.sum_eq_zero_iff_of_nonneg
            (fun i (_ : i ∈ (univ : Finset (Fin k))) => Nat.zero_le _) |>.mp hsum j (mem_univ _)
          by_contra hne
          exact pow_ne_zero 2 hne hpow
        simp [zero_pow hsum]
      · rfl
  rw [he]
  exact hasSum_ite_eq 0 1

end AndrewsGordon

open AndrewsGordon in
/-- The Andrews–Gordon identity: for `|q| < 1`, the multisum
`∑_{n₁ ≥ ⋯ ≥ nₖ ≥ 0} q^{n₁² + ⋯ + nₖ²} / ((q;q)_{n₁-n₂} ⋯ (q;q)_{nₖ})` equals
`(q^{k+1}, q^{k+2}, q^{2k+3}; q^{2k+3})_∞ / (q;q)_∞`, the product over the positive residues
other than `0, ±(k+1)` modulo `2k+3` (Andrews–Askey–Roy, *Special Functions*, §12.4, p. 590,
for `k ≥ 1`). At `k = 0` both sides equal `1`. -/
theorem hasSum_andrewsGordon (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (andrewsGordonTerm k q)
      (qPochhammerInf (q ^ (k + 1)) (q ^ (2 * k + 3)) *
        qPochhammerInf (q ^ (k + 2)) (q ^ (2 * k + 3)) *
        qPochhammerInf (q ^ (2 * k + 3)) (q ^ (2 * k + 3)) /
        qPochhammerInf q q) := by
  obtain rfl | hq0 := eq_or_ne q 0
  · have h₁ : k + 1 ≠ 0 := by omega
    have h₂ : k + 2 ≠ 0 := by omega
    have h₃ : 2 * k + 3 ≠ 0 := by omega
    simpa [zero_pow h₁, zero_pow h₂, zero_pow h₃, TripleProduct.qPochhammerInf_zero_right]
      using term_zero_base k
  have hβ : HasSum (fun n => q ^ (n * n) * beta q k n) (∑' v, andrewsGordonTerm k q v) := by
    cases k with
    | zero => exact hasSum_weightedBeta_zero_degree q
    | succ k => exact hasSum_weightedBeta hq k
  have hα := DLMF.QSeries.Bailey.hasSum_unitAlpha_pow hq hq0 k
  have ha := hα.congr_fun (g := fun n => q ^ (n * n) *
        (q ^ (k * (n * n)) * DLMF.QSeries.Bailey.unitAlpha 1 q n)) fun n => by
    rw [Nat.add_mul, one_mul, pow_add]
    ring
  have hB := DLMF.QHypergeometric.limiting_bailey_transform hq (beta_pair hq k)
    (by simpa using qPochhammer_self_ne_zero hq)
    (by simpa using ha.summable) (by simpa using hβ.summable)
  simp only [one_pow, mul_one, one_mul] at hB
  rw [hβ.tsum_eq, ha.tsum_eq] at hB
  convert (summable_term hq k).hasSum using 1
  rw [hB]
  ring

end DLMF.QSeries
