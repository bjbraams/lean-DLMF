/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.Partitions
public import DLMF.NumberTheory.Basic.Partitions
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import DLMF.QSeries.Basic.Calculus
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Basic

/-!
# Partitions into at most `m` parts and in a box

Partitions into at most `k` parts and partitions in a box (DLMF §26.9(i)): special values,
conjugation, the lattice-path interpretation by area, the product form of the Gaussian
polynomial and the generating functions 26.9.5–26.9.6.

## Main definitions

* `latticePathArea`: the area statistic of a north-east lattice path.

## Main results

* `partitionCountAtMostParts_of_le`, `partitionCountAtMostParts_two`,
  `partitionCountAtMostParts_three`: special values (DLMF 26.9.1, 26.9.3).
* `partitionCountAtMostParts_eq_card_parts_le`, `card_parts_conjugate`: conjugation
  (DLMF §26.9(i)).
* `partitionCountBoxed_eq_card_latticePaths`: `p_k(≤ m, n)` counts lattice paths by area
  (DLMF §26.9(i)).
* `qBinom_eq_prod`: the product form of the Gaussian polynomial (DLMF 26.9.4).
* `hasSum_partitionCountAtMostParts`, `hasSum_qBinom_mul_pow`: DLMF 26.9.5.
* `hasSum_partitionCountBoxed`: `∑ₙ p_k(≤ m, n) qⁿ = [m+k, k]_q` (DLMF 26.9.6).

## References

* NIST DLMF §26.9.

-/

public section

noncomputable section

open Finset Filter Asymptotics
open DLMF.QSeries DLMF.NumberTheory

namespace DLMF.Combinatorics

/-- (26.9.1): `p_k(n) = p(n)` for `k ≥ n`. -/
@[dlmf 26.9.E1]
theorem partitionCountAtMostParts_of_le {k n : ℕ} (h : n ≤ k) :
    partitionCountAtMostParts k n = partitionFunction n := by
  unfold partitionCountAtMostParts partitionFunction
  rw [Finset.filter_true_of_mem fun p _ => p.card_parts_le.trans h, card_univ]

/-- The largest row length of a Young diagram is the first one. -/
private lemma sup_rowLens (μ : YoungDiagram) : (μ.rowLens : Multiset ℕ).sup = μ.rowLen 0 := by
  apply le_antisymm
  · rw [Multiset.sup_le]
    intro x hx
    rw [Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact μ.rowLen_anti 0 i (Nat.zero_le i)
  · rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h | h
    · rw [h]; exact Nat.zero_le _
    · apply Multiset.le_sup
      rw [Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map]
      refine ⟨0, ?_, rfl⟩
      rw [List.mem_range, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      exact h

/-- The number of parts of the conjugate is the largest part. -/
private lemma card_parts_conjugate_eq_sup {n : ℕ} (p : n.Partition) :
    p.conjugate.parts.card = p.parts.sup := by
  rw [Nat.Partition.conjugate_parts, Multiset.coe_card, YoungDiagram.length_rowLens,
    YoungDiagram.colLen_transpose]
  have h := YoungDiagram.rowLens_ofPartition_eq_sort_parts p
  have hp : p.parts = ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) := by
    rw [h, Multiset.sort_eq]
  rw [hp, sup_rowLens]

/-- §26.9(i) by conjugation (used for (26.9.8)). -/
private lemma partitionCountAtMostParts_eq_card_forall_parts_le (k n : ℕ) :
    partitionCountAtMostParts k n = #{p : n.Partition | ∀ i ∈ p.parts, i ≤ k} := by
  unfold partitionCountAtMostParts
  refine Finset.card_bij (fun p _ => p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← Multiset.sup_le]
    have := card_parts_conjugate_eq_sup p.conjugate
    rw [Nat.Partition.conjugate_conjugate] at this
    rw [← this]; exact hp
  · intro p _ p' _ h
    rw [← Nat.Partition.conjugate_conjugate p, h, Nat.Partition.conjugate_conjugate]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨p.conjugate, ?_, Nat.Partition.conjugate_conjugate p⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [card_parts_conjugate_eq_sup]
    exact Multiset.sup_le.mpr hp

/-- (26.9.8), used for (26.9.3). -/
lemma partitionCountAtMostParts_succ_eq (k n : ℕ) :
    partitionCountAtMostParts (k + 1) n =
      (if k + 1 ≤ n then partitionCountAtMostParts (k + 1) (n - (k + 1)) else 0) +
        partitionCountAtMostParts k n := by
  classical
  simp only [partitionCountAtMostParts_eq_card_forall_parts_le]
  rw [← Finset.card_filter_add_card_filter_not (p := fun p : n.Partition => k + 1 ∈ p.parts)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  · split_ifs with hkn
    · refine Finset.card_bij (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hkn
        ⟨p, (mem_filter.mp hp).2.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro p _ p' _ h
        have := (Nat.Partition.partitionWithPartEquiv (by omega) hkn).injective h
        exact congrArg Subtype.val this
      · intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        set x := (Nat.Partition.partitionWithPartEquiv (n := n) (a := k + 1) (by omega) hkn).symm q
        refine ⟨x.1, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun i hi => ?_, x.2⟩
          rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
          rcases hi with rfl | hi
          · exact le_rfl
          · exact hq i hi
        · change Nat.Partition.partitionWithPartEquiv _ hkn ⟨x.1, x.2⟩ = q
          rw [Subtype.coe_eta, Equiv.apply_symm_apply]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := Nat.Partition.le_of_mem_parts hp.2
      omega
  · congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      have := h1 i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · omega
      · exact absurd (show i = k + 1 by omega ▸ hi) h2
    · intro h
      exact ⟨fun i hi => (h i hi).trans (Nat.le_succ k), fun hk => by have := h _ hk; omega⟩

/-- (26.9.3), second line: `p_2(n) = 1 + ⌊n/2⌋`. -/
@[dlmf 26.9.E3]
theorem partitionCountAtMostParts_two (n : ℕ) : partitionCountAtMostParts 2 n = 1 + n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [partitionCountAtMostParts_succ_eq 1 n, partitionCountAtMostParts_one]
    split_ifs with h
    · rw [ih (n - 2) (by omega)]; omega
    · omega

/-- (26.9.3), third line: `p_3(n) = 1 + ⌊(n² + 6n)/12⌋`. -/
@[dlmf 26.9.E3]
theorem partitionCountAtMostParts_three (n : ℕ) :
    partitionCountAtMostParts 3 n = 1 + (n ^ 2 + 6 * n) / 12 := by
  have h2 : ∀ n, partitionCountAtMostParts 2 n = 1 + n / 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [partitionCountAtMostParts_succ_eq 1 n, partitionCountAtMostParts_one]
      split_ifs with h
      · rw [ih (n - 2) (by omega)]; omega
      · omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [partitionCountAtMostParts_succ_eq 2 n, h2]
    split_ifs with h
    · rw [ih (n - 3) (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp only [Nat.add_sub_cancel]
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ m = 12 * q + r :=
        ⟨m / 12, m % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 12).symm⟩
      interval_cases r <;> ring_nf <;> generalize q ^ 2 = Q <;> omega
    · interval_cases n <;> rfl

/-- §26.9(i), conjugation: `p_k(n)` also equals the number of partitions of `n` into parts that
are at most `k` (conjugation of Ferrers graphs, `Nat.Partition.conjugate`). -/
@[dlmf 26.9.i]
theorem partitionCountAtMostParts_eq_card_parts_le (k n : ℕ) :
    partitionCountAtMostParts k n = #{p : n.Partition | ∀ i ∈ p.parts, i ≤ k} := by
  exact partitionCountAtMostParts_eq_card_forall_parts_le k n

/-- §26.9(i), conjugation is a bijection: it exchanges the number of parts and the largest
part (Mathlib's `Nat.Partition.conjugate`, the transpose of the Young diagram). -/
@[dlmf 26.9.i]
theorem card_parts_conjugate {n : ℕ} (p : n.Partition) :
    p.conjugate.parts.card = p.parts.sup ∧ p.conjugate.parts.sup = p.parts.card := by
  refine ⟨card_parts_conjugate_eq_sup p, ?_⟩
  have := card_parts_conjugate_eq_sup p.conjugate
  rw [Nat.Partition.conjugate_conjugate] at this
  exact this.symm

/-- The number of lattice points `(h, j)`, `1 ≤ h ≤ m`, `1 ≤ j ≤ k`, above and to the left of
the north-east lattice path from `(0, 0)` to `(m, k)` coded by `w`: `w i = true` means that the
`i`-th step is a north step. For the `h`-th east step at height `y_h` (the number of earlier
north steps) the points `(h, j)` with `y_h < j ≤ k` lie above the path. -/
@[expose]
def latticePathArea {m k : ℕ} (w : Fin (m + k) → Bool) : ℕ :=
  ∑ i : Fin (m + k), if w i then 0 else k - #{i' : Fin (m + k) | i' < i ∧ w i'}

/-- `p_0(n) = δ_{n,0}`. -/
lemma partitionCountAtMostParts_zero_left (n : ℕ) :
    partitionCountAtMostParts 0 n = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [partitionCountAtMostParts_of_le le_rfl, DLMF.NumberTheory.partitionFunction_zero]
  · exact partitionCountAtMostParts_zero (Nat.pos_of_ne_zero h)

/-- Boxed partitions by conjugation: `p_k(≤ m, n)` counts the partitions with parts `≤ k` and at
most `m` parts. -/
lemma partitionCountBoxed_eq_card_conj (k m n : ℕ) :
    partitionCountBoxed k m n =
      #{p : n.Partition | (∀ i ∈ p.parts, i ≤ k) ∧ Multiset.card p.parts ≤ m} := by
  unfold partitionCountBoxed
  have hc : ∀ p : n.Partition, p.conjugate.parts.sup = Multiset.card p.parts := fun p =>
    ((card_parts_conjugate p).2)
  have hc' : ∀ p : n.Partition, Multiset.card p.conjugate.parts = p.parts.sup := fun p =>
    ((card_parts_conjugate p).1)
  refine Finset.card_bij (fun p _ => p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← Multiset.sup_le, hc, hc']
    exact ⟨hp.1, Multiset.sup_le.mpr hp.2⟩
  · intro p _ p' _ h
    rw [← Nat.Partition.conjugate_conjugate p, h, Nat.Partition.conjugate_conjugate]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨p.conjugate, ?_, Nat.Partition.conjugate_conjugate p⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [hc', ← Multiset.sup_le, hc]
    exact ⟨Multiset.sup_le.mpr hp.1, hp.2⟩

/-- The recurrence `p_{k+1}(≤ m+1, n) = p_k(≤ m+1, n) + p_{k+1}(≤ m, n-k-1)`. -/
private lemma partitionCountBoxed_succ_succ (k m n : ℕ) :
    partitionCountBoxed (k + 1) (m + 1) n = partitionCountBoxed k (m + 1) n +
      (if k + 1 ≤ n then partitionCountBoxed (k + 1) m (n - (k + 1)) else 0) := by
  classical
  simp only [partitionCountBoxed_eq_card_conj]
  rw [← Finset.card_filter_add_card_filter_not (p := fun p : n.Partition => k + 1 ∈ p.parts)]
  rw [Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨fun i hi => ?_, h3⟩
      have := h1 i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · omega
      · exact absurd (show i = k + 1 by omega ▸ hi) h2
    · rintro ⟨h, h3⟩
      exact ⟨⟨fun i hi => (h i hi).trans (Nat.le_succ k), h3⟩, fun hk => by have := h _ hk; omega⟩
  · split_ifs with hkn
    · refine Finset.card_bij (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hkn
        ⟨p, (mem_filter.mp hp).2.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
        refine ⟨fun i hi => hp.1.1 i (Multiset.mem_of_mem_erase hi), ?_⟩
        rw [Multiset.card_erase_of_mem hp.2, Nat.pred_eq_sub_one]
        omega
      · intro p _ p' _ h
        have := (Nat.Partition.partitionWithPartEquiv (by omega) hkn).injective h
        exact congrArg Subtype.val this
      · intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        set x := (Nat.Partition.partitionWithPartEquiv (n := n) (a := k + 1) (by omega) hkn).symm q
        refine ⟨x.1, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          have hx : x.1.parts = (k + 1) ::ₘ q.parts :=
            Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ hkn q
          refine ⟨⟨fun i hi => ?_, ?_⟩, x.2⟩
          · rw [hx, Multiset.mem_cons] at hi
            rcases hi with rfl | hi
            · exact le_rfl
            · exact hq.1 i hi
          · rw [hx, Multiset.card_cons]; omega
        · change Nat.Partition.partitionWithPartEquiv _ hkn ⟨x.1, x.2⟩ = q
          rw [Subtype.coe_eta, Equiv.apply_symm_apply]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := Nat.Partition.le_of_mem_parts hp.2
      omega

/-- `p_0(≤ m, n) = δ_{n,0}`. -/
private lemma partitionCountBoxed_zero_left (m n : ℕ) :
    partitionCountBoxed 0 m n = if n = 0 then 1 else 0 := by
  have : partitionCountBoxed 0 m n = partitionCountAtMostParts 0 n := by
    unfold partitionCountBoxed partitionCountAtMostParts
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp, Nat.le_zero,
      Multiset.card_eq_zero]
    intro h i hi; rw [h] at hi; simp at hi
  rw [this, partitionCountAtMostParts_zero_left]

/-- `p_k(≤ 0, n) = δ_{n,0}`. -/
private lemma partitionCountBoxed_zero_right (k n : ℕ) :
    partitionCountBoxed k 0 n = if n = 0 then 1 else 0 := by
  rw [partitionCountBoxed_eq_card_conj]
  have : #{p : n.Partition | (∀ i ∈ p.parts, i ≤ k) ∧ Multiset.card p.parts ≤ 0} =
      partitionCountAtMostParts 0 n := by
    unfold partitionCountAtMostParts
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp, Nat.le_zero,
      Multiset.card_eq_zero]
    intro h i hi; rw [h] at hi; simp at hi
  rw [this, partitionCountAtMostParts_zero_left]

/-- The area statistic of a Boolean word of any length, with `k` the target height. -/
@[expose]
def wordArea {N : ℕ} (k : ℕ) (w : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if w i then 0 else k - #{i' : Fin N | i' < i ∧ w i'}

/-- Lattice paths of length `N` with `k` north steps and area `n`. -/
@[expose]
def areaPathCount (N k n : ℕ) : ℕ := #{w : Fin N → Bool | #{i | w i} = k ∧ wordArea k w = n}

/-- North steps of a word with a first letter. -/
private lemma card_filter_cons_eq_true {N : ℕ} (b : Bool) (w : Fin N → Bool) :
    #{i | (Fin.cons b w : Fin (N + 1) → Bool) i} = (if b then 1 else 0) + #{i | w i} := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp

/-- Earlier north steps of a word with a first letter. -/
private lemma card_filter_lt_succ_cons_eq_true {N : ℕ} (b : Bool) (w : Fin N → Bool) (i : Fin N) :
    #{i' : Fin (N + 1) | i' < i.succ ∧ (Fin.cons b w : Fin (N + 1) → Bool) i'} =
      (if b then 1 else 0) + #{i' : Fin N | i' < i ∧ w i'} := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos, Fin.succ_lt_succ_iff]

/-- Area after a first north step. -/
private lemma wordArea_cons_true {N : ℕ} (k : ℕ) (w : Fin N → Bool) :
    wordArea (k + 1) (Fin.cons true w : Fin (N + 1) → Bool) = wordArea k w := by
  unfold wordArea
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ite_true, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter_lt_succ_cons_eq_true]
  simp only [ite_true]
  split_ifs <;> omega

/-- Area after a first east step. -/
private lemma wordArea_cons_false {N : ℕ} (k : ℕ) (w : Fin N → Bool) :
    wordArea k (Fin.cons false w : Fin (N + 1) → Bool) = k + wordArea k w := by
  unfold wordArea
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ite_false]
  congr 1
  · have : #{i' : Fin (N + 1) | i' < 0 ∧ (Fin.cons false w : Fin (N + 1) → Bool) i'} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro x _ h; exact Fin.not_lt_zero _ h.1
    rw [this]; rfl
  · refine sum_congr rfl fun i _ => ?_
    rw [card_filter_lt_succ_cons_eq_true]
    simp

/-- The lattice-path counts satisfy the recurrence of `p_k(≤ m, n)`. -/
private lemma areaPathCount_succ_succ (N k n : ℕ) :
    areaPathCount (N + 1) (k + 1) n =
      areaPathCount N k n + (if k + 1 ≤ n then areaPathCount N (k + 1) (n - (k + 1)) else 0) := by
  unfold areaPathCount
  rw [card_filter]
  set G : (Fin (N + 1) → Bool) → ℕ := fun w =>
    if #{i | w i} = k + 1 ∧ wordArea (k + 1) w = n then 1 else 0 with hG
  have hsum : ∑ w : Fin (N + 1) → Bool, G w =
      ∑ p : Bool × (Fin N → Bool), G (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).symm _ _
      (fun w => by simp [Fin.consEquiv])
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hG, card_filter_cons_eq_true, wordArea_cons_true, wordArea_cons_false, ite_true,
    Bool.false_eq_true, ite_false, zero_add]
  rw [card_filter]
  congr 1
  · exact sum_congr rfl fun w _ => by
      congr 1; exact propext ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  split_ifs with hkn
  · rw [card_filter]
    exact sum_congr rfl fun w _ => by
      congr 1; exact propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  · exact sum_eq_zero fun w _ => ite_eq_right fun h => by omega

/-- Lattice paths without north steps. -/
private lemma areaPathCount_zero (N n : ℕ) : areaPathCount N 0 n = if n = 0 then 1 else 0 := by
  unfold areaPathCount
  have harea : ∀ w : Fin N → Bool, wordArea 0 w = 0 := fun w => by simp [wordArea]
  have hc : ∀ w : Fin N → Bool, #{i | w i} = 0 ↔ w = fun _ => false := by
    intro w
    rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h; funext i; simpa using h (mem_univ i)
    · rintro rfl; simp
  simp only [harea, hc]
  split_ifs with hn
  · subst hn; rw [card_eq_one]; exact ⟨fun _ => false, by ext w; simp⟩
  · rw [card_eq_zero, filter_eq_empty_iff]; intro w _ h; exact hn h.2.symm

/-- Lattice paths without east steps. -/
private lemma areaPathCount_self (N n : ℕ) : areaPathCount N N n = if n = 0 then 1 else 0 := by
  unfold areaPathCount
  have hc : ∀ w : Fin N → Bool, #{i | w i} = N ↔ w = fun _ => true := by
    intro w
    have := card_filter_eq_iff (s := (univ : Finset (Fin N))) (p := fun i => w i = true)
    rw [card_univ, Fintype.card_fin] at this
    rw [this]
    constructor
    · intro h; funext i; exact h i (mem_univ i)
    · rintro rfl; simp
  have harea : wordArea N (fun _ : Fin N => true) = 0 := by simp [wordArea]
  simp only [hc]
  split_ifs with hn
  · subst hn
    rw [card_eq_one]
    refine ⟨fun _ => true, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, harea⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro w _ ⟨rfl, h⟩
    exact hn (h.symm.trans harea)

/-- Boxed partitions and lattice paths satisfy the same recurrence. -/
private lemma partitionCountBoxed_eq_areaPathCount (k m n : ℕ) :
    partitionCountBoxed k m n = areaPathCount (m + k) k n := by
  induction k generalizing m n with
  | zero => rw [partitionCountBoxed_zero_left, areaPathCount_zero]
  | succ k ihk =>
    induction m generalizing n with
    | zero => rw [partitionCountBoxed_zero_right, zero_add, areaPathCount_self]
    | succ m ihm =>
      rw [partitionCountBoxed_succ_succ, show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega,
        areaPathCount_succ_succ, ihk, ihm, show m + (k + 1) = m + 1 + k by omega]

/-- §26.9(i): `p_k(≤ m, n)` equals the number of lattice paths from `(0, 0)` to `(m, k)` (unit
east and north steps) with exactly `n` lattice points `(h, j)`, `1 ≤ h ≤ m`, `1 ≤ j ≤ k`, above
and to the left of the path. -/
@[dlmf 26.9.i]
theorem partitionCountBoxed_eq_card_latticePaths (k m n : ℕ) :
    partitionCountBoxed k m n =
      #{w : Fin (m + k) → Bool | #{i | w i} = k ∧ latticePathArea w = n} :=
  partitionCountBoxed_eq_areaPathCount k m n

/-- The polynomial identity `[m n]_q (q;q)_n = ∏_{i<n} (1 - q^{m-i})` for `n ≤ m`. -/
private lemma qBinom_mul_qPochhammer_eq_prod (q : ℂ) :
    ∀ m n : ℕ, n ≤ m → qBinom q m n * qPochhammer q q n = ∏ i ∈ range n, (1 - q ^ (m - i)) := by
  intro m
  induction m with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  | succ m ih =>
    intro n hn
    rcases n with _ | n
    · simp
    rw [qBinom_succ_succ, qPochhammer_succ, Finset.prod_range_succ']
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    have h1 := ih n (by omega)
    rcases Nat.lt_or_ge n m with hnm | hnm
    · have h2 := ih (n + 1) (by omega)
      rw [qPochhammer_succ, Finset.prod_range_succ] at h2
      have hpow : q ^ (n + 1) * q ^ (m - n) = q ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (1 - q * q ^ n) * h1 + q ^ (n + 1) * h2 -
        (∏ i ∈ range n, (1 - q ^ (m - i))) * hpow
    · obtain rfl : n = m := by omega
      rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
      linear_combination (1 - q * q ^ n) * h1

/-- (26.9.4): the Gaussian polynomial `[m n]_q = ∏_{j=1}^n (1 - q^{m-n+j})/(1 - q^j)` for
`m ≥ n ≥ 0`, when no denominator vanishes (`q^j ≠ 1` for `1 ≤ j ≤ n`; in particular for
`|q| < 1`). `qBinom` is the project's Gaussian coefficient, defined by the `q`-Pascal rule. -/
@[dlmf 26.9.E4]
theorem qBinom_eq_prod {q : ℂ} {m n : ℕ} (hnm : n ≤ m) (hq : ∀ j ∈ Icc 1 n, q ^ j ≠ 1) :
    qBinom q m n = ∏ j ∈ Icc 1 n, (1 - q ^ (m - n + j)) / (1 - q ^ j) := by
  have hI : ∀ f : ℕ → ℂ, ∏ j ∈ Icc 1 n, f j = ∏ i ∈ range n, f (i + 1) := by
    intro f
    have : Icc 1 n = (range n).image (· + 1) := by
      ext t; simp only [mem_Icc, mem_image, mem_range]
      constructor
      · intro h; exact ⟨t - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [this, Finset.prod_image (fun a _ b _ h => by simpa using h)]
  have hP : qPochhammer q q n = ∏ j ∈ Icc 1 n, (1 - q ^ j) := by
    rw [qPochhammer_eq_prod, hI]
    exact prod_congr rfl fun i _ => by ring
  have hne : qPochhammer q q n ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    exact fun j hj => sub_ne_zero.mpr (hq j hj).symm
  have hnum : ∏ j ∈ Icc 1 n, (1 - q ^ (m - n + j)) = ∏ i ∈ range n, (1 - q ^ (m - i)) := by
    rw [hI, ← Finset.prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    congr 2; omega
  rw [Finset.prod_div_distrib, hnum, ← hP, ← qBinom_mul_qPochhammer_eq_prod q m n hnm,
    mul_div_cancel_right₀ _ hne]

/-- Polynomial growth: `p_k(n) ≤ (n+1)^k`. -/
private lemma partitionCountAtMostParts_le_pow (k n : ℕ) :
    partitionCountAtMostParts k n ≤ (n + 1) ^ k := by
  induction k generalizing n with
  | zero => rw [partitionCountAtMostParts_zero_left]; split_ifs <;> simp
  | succ k ihk =>
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rw [partitionCountAtMostParts_succ_eq]
      have h1 := ihk n
      split_ifs with h
      · have h2 := ihn (n - (k + 1)) (by omega)
        have h3 : (n - (k + 1) + 1) ^ (k + 1) ≤ n ^ (k + 1) :=
          Nat.pow_le_pow_left (by omega) _
        have h4 : n ^ (k + 1) + (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := by
          rw [pow_succ (n + 1), pow_succ n]
          have : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) _
          nlinarith
        omega
      · simp only [zero_add]
        exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- The generating series of `p_k(n)` converges for `|q| < 1`. -/
private lemma summable_partitionCountAtMostParts_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n => (partitionCountAtMostParts k n : ℂ) * q ^ n) := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [norm_norm]
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ k * ((n : ℝ) ^ k * ‖q‖ ^ n + ‖q‖ ^ n)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k hr).add
      (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left _
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hb : (partitionCountAtMostParts k n : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
    exact_mod_cast partitionCountAtMostParts_le_pow k n
  have hb2 : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) ≤ (0 : ℝ) ^ k := pow_nonneg le_rfl k
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have : (n : ℝ) + 1 ≤ 2 * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc ((n : ℝ) + 1) ^ k ≤ (2 * n) ^ k := pow_le_pow_left₀ (by positivity) this k
        _ = 2 ^ k * n ^ k := by rw [mul_pow]
        _ ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) k]
  have hq0 : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
  calc (partitionCountAtMostParts k n : ℝ) * ‖q‖ ^ n ≤ 2 ^ k * ((n : ℝ) ^ k + 1) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (hb.trans hb2) hq0
    _ = 2 ^ k * ((n : ℝ) ^ k * ‖q‖ ^ n + ‖q‖ ^ n) := by ring

/-- (26.9.5), first equality: `∑ p_k(n) qⁿ = ∏_{j=1}^k (1 - q^j)⁻¹` for `|q| < 1`. -/
@[dlmf 26.9.E5]
theorem hasSum_partitionCountAtMostParts {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n => (partitionCountAtMostParts k n : ℂ) * q ^ n)
      (∏ j ∈ Icc 1 k, (1 - q ^ j)⁻¹) := by
  induction k with
  | zero =>
    simp only [show Icc 1 0 = (∅ : Finset ℕ) from rfl, prod_empty]
    convert hasSum_single (f := fun n => (partitionCountAtMostParts 0 n : ℂ) * q ^ n) 0 ?_ using 1
    · simp [partitionCountAtMostParts_zero_left]
    · intro n hn; simp [partitionCountAtMostParts_zero_left, hn]
  | succ k ih =>
    set S := ∑' n, (partitionCountAtMostParts (k + 1) n : ℂ) * q ^ n
    have hS := (summable_partitionCountAtMostParts_mul_pow hq (k + 1)).hasSum
    have hb : HasSum (fun n => if k + 1 ≤ n then
        (partitionCountAtMostParts (k + 1) (n - (k + 1)) : ℂ) * q ^ n else 0)
        (q ^ (k + 1) * S) := by
      rw [← hasSum_nat_add_iff' (k + 1)]
      have hz : ∑ i ∈ range (k + 1), (if k + 1 ≤ i then
          (partitionCountAtMostParts (k + 1) (i - (k + 1)) : ℂ) * q ^ i else 0) = 0 :=
        sum_eq_zero fun i hi => by simp only [mem_range] at hi; simp [show ¬ k + 1 ≤ i by omega]
      rw [hz, sub_zero]
      convert hS.mul_left (q ^ (k + 1)) using 1
      funext n
      simp only [show k + 1 ≤ n + (k + 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
      ring
    have hsum := hb.add ih
    have heq : S = q ^ (k + 1) * S + ∏ j ∈ Icc 1 k, (1 - q ^ j)⁻¹ := by
      refine hS.unique ?_
      convert hsum using 1
      funext n
      rw [partitionCountAtMostParts_succ_eq]
      split_ifs <;> push_cast <;> ring
    have hne : (1 : ℂ) - q ^ (k + 1) ≠ 0 := by
      have h1 : ‖q ^ (k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      intro h
      rw [sub_eq_zero] at h
      rw [← h] at h1
      simp at h1
    rw [Finset.prod_Icc_succ_top (by omega)]
    convert hS using 1
    rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hne]
    linear_combination heq

/-- `[m+1+k, k]_q = ∑_{i ≤ k} q^i [m+i, i]_q` (iterated `q`-Pascal rule). -/
private lemma qBinom_add_succ_eq_sum (q : ℂ) (m k : ℕ) :
    qBinom q (m + 1 + k) k = ∑ i ∈ range (k + 1), q ^ i * qBinom q (m + i) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, qBinom_succ_succ, ih,
      sum_range_succ (n := k + 1), show m + 1 + k = m + (k + 1) by omega]

/-- The `q`-binomial series `∑_k [m+k, k]_q x^k = ∏_{j=0}^m (1 - x q^j)⁻¹`, with absolute
convergence. -/
lemma summable_and_hasSum_qBinom_add_mul_pow (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    ∀ x : ℂ, ‖x‖ < 1 → (Summable fun k => ‖qBinom q (m + k) k * x ^ k‖) ∧
      HasSum (fun k => qBinom q (m + k) k * x ^ k) (∏ j ∈ range (m + 1), (1 - x * q ^ j)⁻¹) := by
  induction m with
  | zero =>
    intro x hx
    simp only [zero_add, qBinom_self, one_mul, range_one, prod_singleton, pow_zero, mul_one]
    refine ⟨?_, hasSum_geometric_of_norm_lt_one hx⟩
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
  | succ m ih =>
    intro x hx
    have hy : ‖q * x‖ < 1 := by
      rw [norm_mul]
      calc ‖q‖ * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hx
    obtain ⟨hn, hs⟩ := ih (q * x) hy
    have hg : Summable fun k => ‖x ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
    have hc : ∀ k, ∑ i ∈ range (k + 1), qBinom q (m + i) i * (q * x) ^ i * x ^ (k - i) =
        qBinom q (m + 1 + k) k * x ^ k := by
      intro k
      rw [qBinom_add_succ_eq_sum, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := by simp only [mem_range] at hi; omega
      rw [mul_pow, show x ^ k = x ^ i * x ^ (k - i) by rw [← pow_add]; congr 1; omega]
      ring
    have hS := hasSum_sum_range_mul_of_summable_norm hn hg
    rw [hs.tsum_eq, tsum_geometric_of_norm_lt_one hx] at hS
    have hN := summable_norm_sum_mul_range_of_summable_norm hn hg
    simp_rw [hc] at hS hN
    refine ⟨hN, ?_⟩
    convert hS using 1
    rw [Finset.prod_range_succ' (fun j => (1 - x * q ^ j)⁻¹), pow_zero, mul_one]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [pow_succ]; ring_nf

/-- (26.9.5), second equality: `∏_{j=1}^k (1 - q^j)⁻¹ = 1 + ∑_{m ≥ 1} [k+m-1, m]_q q^m`
for `|q| < 1` (the `m = 0` term of the series is `1`). -/
@[dlmf 26.9.E5]
theorem hasSum_qBinom_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun m => qBinom q (k + m - 1) m * q ^ m) (∏ j ∈ Icc 1 k, (1 - q ^ j)⁻¹) := by
  rcases k with _ | k
  · simp only [show Icc 1 0 = (∅ : Finset ℕ) from rfl, prod_empty]
    convert hasSum_single (f := fun m => qBinom q (0 + m - 1) m * q ^ m) 0 ?_ using 1
    · simp
    · intro m hm
      rw [qBinom_eq_zero_of_lt q (by omega), zero_mul]
  · have h := (summable_and_hasSum_qBinom_add_mul_pow q hq k q hq).2
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp only [show k + 1 + 1 - 1 = k + 1 by omega]
    convert h using 1
    · funext m; congr 2; omega
    · refine prod_congr rfl fun j _ => ?_
      rw [pow_add, pow_one, mul_comm]

/-- (26.9.6): `∑ₙ p_k(≤ m, n) qⁿ = [m+k, k]_q`; a finite sum, valid for every `q ∈ ℂ` (stronger
than DLMF's `|q| < 1`). -/
@[dlmf 26.9.E6]
theorem hasSum_partitionCountBoxed (q : ℂ) (k m : ℕ) :
    HasSum (fun n => (partitionCountBoxed k m n : ℂ) * q ^ n) (qBinom q (m + k) k) := by
  have hδ : HasSum (fun n : ℕ => ((if n = 0 then 1 else 0 : ℕ) : ℂ) * q ^ n) 1 := by
    convert hasSum_single (f := fun n : ℕ => ((if n = 0 then 1 else 0 : ℕ) : ℂ) * q ^ n) 0
      (fun n hn => by simp [hn]) using 1
    simp
  induction k generalizing m with
  | zero =>
    simp only [qBinom_zero_right, add_zero]
    simpa [partitionCountBoxed_zero_left] using hδ
  | succ k ihk =>
    induction m with
    | zero =>
      simp only [zero_add, qBinom_self]
      simpa [partitionCountBoxed_zero_right] using hδ
    | succ m ihm =>
      have hb : HasSum (fun n => ((if k + 1 ≤ n then partitionCountBoxed (k + 1) m (n - (k + 1))
          else 0 : ℕ) : ℂ) * q ^ n) (q ^ (k + 1) * qBinom q (m + (k + 1)) (k + 1)) := by
        rw [← hasSum_nat_add_iff' (k + 1)]
        have hz : ∑ i ∈ range (k + 1), ((if k + 1 ≤ i then
            partitionCountBoxed (k + 1) m (i - (k + 1)) else 0 : ℕ) : ℂ) * q ^ i = 0 :=
          sum_eq_zero fun i hi => by simp only [mem_range] at hi; simp [show ¬ k + 1 ≤ i by omega]
        rw [hz, sub_zero]
        convert ihm.mul_left (q ^ (k + 1)) using 1
        funext n
        simp only [show k + 1 ≤ n + (k + 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
        ring
      have h := (ihk (m + 1)).add hb
      convert h using 1
      · funext n
        rw [partitionCountBoxed_succ_succ]
        push_cast; ring
      · rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, qBinom_succ_succ,
          show m + 1 + k = m + (k + 1) by omega]

end DLMF.Combinatorics
