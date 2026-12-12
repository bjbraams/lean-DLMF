/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Restricted partition and composition counts (DLMF §§26.9–26.11)

The counting functions of restricted integer partitions (DLMF §26.9(i), §26.10(i)) and of
compositions (DLMF §26.11), on Mathlib's `Nat.Partition` and `Composition`.

## Main definitions

* `partitionCountAtMostParts`: `p_k(n)`, partitions of `n` into at most `k` parts.
* `partitionCountBoxed`: `p_k(≤ m, n)`, those with every part at most `m`.
* `partitionCountDistinct`, `partitionCountOdd`: `p(𝒟, n)` and `p(𝒪, n)`.
* `partitionCountAtMostDistinct`, `partitionCountAtMostDistinctBoxed`: `p_m(𝒟, n)` and
  `p_m(≤ k, 𝒟, n)`.
* `partitionCountDiff`: `p(𝒟k, n)`, any two parts differ by at least `k`
  (`PartsDifferAtLeast`).
* `partitionCountSchur`: `p(𝒟'3, n)` (`SchurCondition`).
* `partitionCountIn`: `p(∈ S, n)`; `plusMinusResidueSet j k` is `A_{j,k}` and `atLeastTwoSet` is
  `T = {2, 3, …}`.
* `partitionCountDiffTwoNoOne`: `p(𝒟2, ∈ T, n)`.
* `compositionCount`, `compositionCountLength`, `compositionCountNoOne`: `c(n)`, `c_m(n)` and
  `c(∈ T, n)`.

## Main results

* `partitionCountAtMostParts_zero`, `partitionCountAtMostParts_one`: DLMF 26.9.2, 26.9.3
  (first line).
* `partitionCount_zero`: `p(𝒟, 0) = p(𝒟k, 0) = p(∈ S, 0) = 1` (DLMF 26.10.1).
* `compositionCount_zero`, `compositionCountLength_zero`: DLMF 26.11.1, 26.11.2.
* `compositionCountLength_eq_choose`: `c_m(n) = C(n-1, m-1)` (DLMF 26.11.3).

## Implementation notes

The partition function `p(n)` is `DLMF.NumberTheory.partitionFunction`. The generating functions
and further identities are in `DLMF.Combinatorics.RestrictedPartitions`,
`DLMF.Combinatorics.PartitionIdentities.RestrictedProducts` and
`DLMF.Combinatorics.Compositions`.

## Upstream results

The bound `p.parts.card ≤ n` for a partition of `n` is TauCeti's `Nat.Partition.card_parts_le`
(`TauCeti.Combinatorics.Enumerative.Partition.Basic`).

-/

public section

noncomputable section

open Finset

namespace DLMF.Combinatorics

/-- `p_k(n)`: the number of partitions of `n` into at most `k` parts (DLMF §26.9(i), §27.14(i)). -/
@[expose,
  dlmf 26.9.i, dlmf 27.14.i]
def partitionCountAtMostParts (k n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card ≤ k}

/-- Unfolds `partitionCountAtMostParts` to its defining expression. -/
theorem partitionCountAtMostParts_def (k n : ℕ) :
    partitionCountAtMostParts k n =
      #{p : n.Partition | p.parts.card ≤ k} := rfl

/-- `p_k(≤ m, n)`: the number of partitions of `n` into at most `k` parts, each at most `m`
(DLMF §26.9(i)). -/
@[expose,
  dlmf 26.9.i]
def partitionCountBoxed (k m n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card ≤ k ∧ ∀ i ∈ p.parts, i ≤ m}

/-- Unfolds `partitionCountBoxed` to its defining expression. -/
theorem partitionCountBoxed_def (k m n : ℕ) :
    partitionCountBoxed k m n =
      #{p : n.Partition | p.parts.card ≤ k ∧ ∀ i ∈ p.parts, i ≤ m} := rfl

/-- (26.9.2): `p_0(n) = 0` for `n > 0`. -/
@[dlmf 26.9.E2]
theorem partitionCountAtMostParts_zero {n : ℕ} (hn : 0 < n) :
    partitionCountAtMostParts 0 n = 0 := by
  unfold partitionCountAtMostParts
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have h0 : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hp)
  have := p.parts_sum
  rw [h0, Multiset.sum_zero] at this
  omega

/-- (26.9.3), first line: `p_1(n) = 1`. -/
@[dlmf 26.9.E3]
theorem partitionCountAtMostParts_one (n : ℕ) : partitionCountAtMostParts 1 n = 1 := by
  unfold partitionCountAtMostParts
  rw [Finset.card_eq_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · rintro rfl; simp
  · refine ⟨Nat.Partition.indiscrete n, ?_⟩
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hp
      ext1
      have hsum := p.parts_sum
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h
      · rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero] at hsum; omega
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h
        rw [ha, Multiset.sum_singleton] at hsum
        rw [ha, hsum]
        simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, Multiset.filter_singleton, hn.ne']
    · rintro rfl
      simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, Multiset.filter_singleton, hn.ne']

/-- `p(𝒟, n)`: partitions of `n` into distinct parts (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def partitionCountDistinct (n : ℕ) : ℕ := #(Nat.Partition.distincts n)

/-- Unfolds `partitionCountDistinct` to its defining expression. -/
theorem partitionCountDistinct_def (n : ℕ) :
    partitionCountDistinct n =
      #(Nat.Partition.distincts n) := rfl

/-- `p(𝒪, n)`: partitions of `n` into odd parts (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def partitionCountOdd (n : ℕ) : ℕ := #(Nat.Partition.odds n)

/-- Unfolds `partitionCountOdd` to its defining expression. -/
theorem partitionCountOdd_def (n : ℕ) :
    partitionCountOdd n =
      #(Nat.Partition.odds n) := rfl

/-- `p_m(𝒟, n)`: partitions of `n` into at most `m` distinct parts (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def partitionCountAtMostDistinct (m n : ℕ) : ℕ :=
  #{p ∈ Nat.Partition.distincts n | p.parts.card ≤ m}

/-- Unfolds `partitionCountAtMostDistinct` to its defining expression. -/
theorem partitionCountAtMostDistinct_def (m n : ℕ) :
    partitionCountAtMostDistinct m n =
      #{p ∈ Nat.Partition.distincts n | p.parts.card ≤ m} := rfl

/-- `p_m(≤ k, 𝒟, n)`: partitions of `n` into at most `m` distinct parts, each at most `k`
(DLMF (26.10.3)). -/
@[expose,
  dlmf 26.10.E3]
def partitionCountAtMostDistinctBoxed (m k n : ℕ) : ℕ :=
  #{p ∈ Nat.Partition.distincts n | p.parts.card ≤ m ∧ ∀ i ∈ p.parts, i ≤ k}

/-- Unfolds `partitionCountAtMostDistinctBoxed` to its defining expression. -/
theorem partitionCountAtMostDistinctBoxed_def (m k n : ℕ) :
    partitionCountAtMostDistinctBoxed m k n =
      #{p ∈ Nat.Partition.distincts n | p.parts.card ≤ m ∧ ∀ i ∈ p.parts, i ≤ k} := rfl

/-- Any two parts of `p` (two different occurrences) differ by at least `k`. -/
@[expose]
def PartsDifferAtLeast {n : ℕ} (k : ℕ) (p : n.Partition) : Prop :=
  ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a

/-- Unfolds `PartsDifferAtLeast` to its defining condition. -/
theorem partsDifferAtLeast_iff {n : ℕ} (k : ℕ) (p : n.Partition) :
    PartsDifferAtLeast k p ↔
      ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a := Iff.rfl

/-- The minimum-gap condition on the finitely many parts of a partition is decidable. -/
instance {n : ℕ} (k : ℕ) (p : n.Partition) : Decidable (PartsDifferAtLeast k p) := by
  unfold PartsDifferAtLeast; infer_instance

/-- `p(𝒟k, n)`: partitions of `n` into parts with difference at least `k` (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def partitionCountDiff (k n : ℕ) : ℕ := #{p : n.Partition | PartsDifferAtLeast k p}

/-- Unfolds `partitionCountDiff` to its defining expression. -/
theorem partitionCountDiff_def (k n : ℕ) :
    partitionCountDiff k n =
      #{p : n.Partition | PartsDifferAtLeast k p} := rfl

/-- Schur's condition: parts differ by at least 3, and multiples of 3 by at least 6. -/
@[expose]
def SchurCondition {n : ℕ} (p : n.Partition) : Prop :=
  PartsDifferAtLeast 3 p ∧
    ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, 3 ∣ a → 3 ∣ b → a + 6 ≤ b ∨ b + 6 ≤ a

/-- Unfolds `SchurCondition` to its defining condition. -/
theorem schurCondition_iff {n : ℕ} (p : n.Partition) :
    SchurCondition p ↔
      PartsDifferAtLeast 3 p ∧
          ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, 3 ∣ a → 3 ∣ b → a + 6 ≤ b ∨ b + 6 ≤ a := Iff.rfl

/-- Schur condition on the finitely many parts of a partition is decidable. -/
instance {n : ℕ} (p : n.Partition) : Decidable (SchurCondition p) := by
  unfold SchurCondition; infer_instance

/-- `p(𝒟'3, n)`: partitions of `n` into parts with difference at least 3, except that
multiples of 3 must differ by at least 6 (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def partitionCountSchur (n : ℕ) : ℕ := #{p : n.Partition | SchurCondition p}

/-- Unfolds `partitionCountSchur` to its defining expression. -/
theorem partitionCountSchur_def (n : ℕ) :
    partitionCountSchur n =
      #{p : n.Partition | SchurCondition p} := rfl

/-- `p(∈ S, n)`: partitions of `n` into parts taken from `S` (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def partitionCountIn (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (· ∈ S))

/-- Unfolds `partitionCountIn` to its defining expression. -/
theorem partitionCountIn_def (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) :
    partitionCountIn S n =
      #(Nat.Partition.restricted n (· ∈ S)) := rfl

/-- `A_{j,k} = {n ≥ 1 | n ≡ ±j (mod k)}` (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def plusMinusResidueSet (j k : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ ((n : ℤ) ≡ j [ZMOD k] ∨ (n : ℤ) ≡ -j [ZMOD k])}

/-- Membership in `A_{j,k}`: `n ∈ plusMinusResidueSet j k` iff `n ≥ 1` and `n ≡ ±j (mod k)`. -/
theorem mem_plusMinusResidueSet {j k n : ℕ} :
    n ∈ plusMinusResidueSet j k ↔ 1 ≤ n ∧ ((n : ℤ) ≡ j [ZMOD k] ∨ (n : ℤ) ≡ -j [ZMOD k]) := Iff.rfl

/-- Membership in the two prescribed residue classes is decidable. -/
instance (j k : ℕ) : DecidablePred (· ∈ plusMinusResidueSet j k) := fun n => by
  unfold plusMinusResidueSet; simp only [Set.mem_ofPred_eq]; infer_instance

/-- `T = {2, 3, 4, …}` (DLMF §26.10(i)). -/
@[expose,
  dlmf 26.10.i]
def atLeastTwoSet : Set ℕ := {n | 2 ≤ n}

/-- Membership in `T = {2, 3, …}`. -/
theorem mem_atLeastTwoSet {n : ℕ} : n ∈ atLeastTwoSet ↔ 2 ≤ n := Iff.rfl

/-- Membership in the set of natural parts at least two is decidable. -/
instance : DecidablePred (· ∈ atLeastTwoSet) := fun n => by
  unfold atLeastTwoSet; simp only [Set.mem_ofPred_eq]; infer_instance

/-- `p(𝒟2, ∈ T, n)`: difference at least 2 and no part 1. -/
@[expose,
  dlmf 26.10.i]
def partitionCountDiffTwoNoOne (n : ℕ) : ℕ :=
  #{p : n.Partition | PartsDifferAtLeast 2 p ∧ ∀ i ∈ p.parts, i ∈ atLeastTwoSet}

/-- Unfolds `partitionCountDiffTwoNoOne` to its defining expression. -/
theorem partitionCountDiffTwoNoOne_def (n : ℕ) :
    partitionCountDiffTwoNoOne n =
      #{p : n.Partition | PartsDifferAtLeast 2 p ∧ ∀ i ∈ p.parts, i ∈ atLeastTwoSet} := rfl

/-- A predicate that holds at the empty partition holds at exactly one partition of `0`. -/
private lemma card_filter_partition_zero (P : (0 : ℕ).Partition → Prop) [DecidablePred P]
    (h : ∀ p, p.parts = 0 → P p) : #{p : (0 : ℕ).Partition | P p} = 1 := by
  rw [Finset.filter_true_of_mem fun p _ => h p (Nat.Partition.partition_zero_parts p), card_univ]
  exact Fintype.card_unique

/-- (26.10.1): `p(𝒟, 0) = p(𝒟k, 0) = p(∈ S, 0) = 1`. -/
@[dlmf 26.10.E1]
theorem partitionCount_zero (k : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    partitionCountDistinct 0 = 1 ∧ partitionCountDiff k 0 = 1 ∧ partitionCountIn S 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold partitionCountDistinct Nat.Partition.distincts
    exact card_filter_partition_zero _ fun p hp => by rw [hp]; simp
  · unfold partitionCountDiff
    exact card_filter_partition_zero _ fun p hp => by
      unfold PartsDifferAtLeast; rw [hp]; simp
  · unfold partitionCountIn Nat.Partition.restricted
    exact card_filter_partition_zero _ fun p hp => by rw [hp]; simp

/-- `c(n)`: the number of compositions of `n` (DLMF §26.11). -/
@[expose,
  dlmf 26.11]
def compositionCount (n : ℕ) : ℕ := Fintype.card (Composition n)

/-- Unfolds `compositionCount` to its defining expression. -/
theorem compositionCount_def (n : ℕ) :
    compositionCount n =
      Fintype.card (Composition n) := rfl

/-- `c_m(n)`: the number of compositions of `n` into exactly `m` parts (DLMF §26.11). -/
@[expose,
  dlmf 26.11]
def compositionCountLength (m n : ℕ) : ℕ := #{c : Composition n | c.length = m}

/-- Unfolds `compositionCountLength` to its defining expression. -/
theorem compositionCountLength_def (m n : ℕ) :
    compositionCountLength m n =
      #{c : Composition n | c.length = m} := rfl

/-- `c(∈ T, n)`: the number of compositions of `n` with no part `1`, `T = {2, 3, …}`
(DLMF §26.11). -/
@[expose,
  dlmf 26.11]
def compositionCountNoOne (n : ℕ) : ℕ := #{c : Composition n | ∀ i ∈ c.blocks, 2 ≤ i}

/-- Unfolds `compositionCountNoOne` to its defining expression. -/
theorem compositionCountNoOne_def (n : ℕ) :
    compositionCountNoOne n =
      #{c : Composition n | ∀ i ∈ c.blocks, 2 ≤ i} := rfl

/-- (26.11.1): `c(0) = c(∈ T, 0) = 1`. -/
@[dlmf 26.11.E1]
theorem compositionCount_zero : compositionCount 0 = 1 ∧ compositionCountNoOne 0 = 1 := by
  refine ⟨by simp [compositionCount, composition_card], ?_⟩
  unfold compositionCountNoOne
  rw [Finset.filter_true_of_mem, card_univ]
  · simp [composition_card]
  · intro c _ i hi
    have h0 : c.blocks = [] := by
      have := c.blocks_sum; rcases h : c.blocks with _ | ⟨a, l⟩
      · rfl
      · have ha := c.blocks_pos (show a ∈ c.blocks by simp [h]); simp [h] at this; omega
    simp [h0] at hi

/-- (26.11.2): `c_m(0) = δ_{0,m}`. -/
@[dlmf 26.11.E2]
theorem compositionCountLength_zero (m : ℕ) :
    compositionCountLength m 0 = if m = 0 then 1 else 0 := by
  unfold compositionCountLength
  have hlen : ∀ c : Composition 0, c.length = 0 := fun c => (Composition.length_eq_zero c).mpr rfl
  split_ifs with hm
  · subst hm
    rw [Finset.filter_true_of_mem fun c _ => hlen c, card_univ]
    simp [composition_card]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    exact hm (hc ▸ hlen c)

/-- For `n ≥ 1`, the boundary-set model of a composition has one element fewer than its
number of blocks. -/
private lemma card_compositionAsSetEquiv_add_one {n : ℕ} (hn : 1 ≤ n)
    (d : CompositionAsSet n) :
    ((compositionAsSetEquiv n) d).card + 1 = d.length := by
  classical
  set T := (compositionAsSetEquiv n) d
  have hT : ∀ i : Fin (n - 1), i ∈ T ↔ (⟨1 + (i : ℕ), by omega⟩ : Fin n.succ) ∈ d.boundaries := by
    intro i
    simp [T, compositionAsSetEquiv]
  let emb : Fin (n - 1) ↪ Fin (n + 1) :=
    ⟨fun i => ⟨1 + (i : ℕ), by omega⟩, fun a b h => by
      simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  have hemb : ∀ i, ((emb i : Fin (n + 1)) : ℕ) = 1 + i := fun i => rfl
  have hB : d.boundaries = insert 0 (insert (Fin.last n) (T.map emb)) := by
    ext x
    simp only [mem_insert, mem_map]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · exact Or.inl h0
      by_cases hl : x = Fin.last n
      · exact Or.inr (Or.inl hl)
      right; right
      have h0' : (x : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have hl' : (x : ℕ) ≠ n := fun h => hl (Fin.ext h)
      have hx' := x.isLt
      refine ⟨⟨(x : ℕ) - 1, by omega⟩, ?_, Fin.ext (by rw [hemb]; simp only; omega)⟩
      rw [hT]
      convert hx using 1
      exact Fin.ext (show 1 + ((x : ℕ) - 1) = x by omega)
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact d.zero_mem
      · exact d.getLast_mem
      · exact (hT i).1 hi
  have hlen : d.length = d.boundaries.card - 1 := rfl
  rw [hlen, hB, card_insert_of_notMem, card_insert_of_notMem, card_map]
  · omega
  · simp only [mem_map, not_exists, not_and]
    intro i _ h
    have := congrArg Fin.val h
    rw [hemb, Fin.val_last] at this
    omega
  · simp only [mem_insert, mem_map, not_or, not_exists, not_and]
    refine ⟨fun h => ?_, fun i _ h => ?_⟩
    · have := congrArg Fin.val h; simp at this; omega
    · have := congrArg Fin.val h; rw [hemb] at this; simp at this

/-- (26.11.3): `c_m(n) = C(n-1, m-1)` for `n ≥ 1`, with DLMF's convention `C(n-1, -1) = 0`
for `m = 0` made explicit. -/
@[dlmf 26.11.E3]
theorem compositionCountLength_eq_choose {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    compositionCountLength m n = if m = 0 then 0 else (n - 1).choose (m - 1) := by
  classical
  unfold compositionCountLength
  have h := Finset.card_equiv ((compositionEquiv n).trans (compositionAsSetEquiv n))
    (s := univ.filter fun c : Composition n => c.length = m)
    (t := univ.filter fun s : Finset (Fin (n - 1)) => s.card + 1 = m) (by
      intro c
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply]
      rw [card_compositionAsSetEquiv_add_one hn]
      simp [compositionEquiv])
  rw [h]
  split_ifs with hm
  · subst hm
    simp
  · rw [show (univ.filter fun s : Finset (Fin (n - 1)) => s.card + 1 = m) =
        powersetCard (m - 1) univ by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]; omega]
    simp

end DLMF.Combinatorics

end

end
