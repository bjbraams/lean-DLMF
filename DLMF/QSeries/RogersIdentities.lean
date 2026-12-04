/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Finite Rogers sums and the Andrews–Gordon multisum

Andrews, Askey and Roy, *Special Functions*, §§12.1 and 12.4. The finite
bilateral sums use integer indices and nonnegative pentagonal exponents. The
multisum is an ordinary summable family of decreasing finite tuples.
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
  sorry

end DLMF.QSeries
