/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.Partitions
public import Mathlib.Basic.Rel
import TauCeti.Combinatorics.Enumerative.Partition.Basic
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Data.Multiset.Lattice
import Mathlib.Order.SuccPred.Nat
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Order.Ring.Int

/-!
# The staircase bijection for partitions with parts differing by at least `k`

A partition of `n` into exactly `m` parts, any two of which differ by at least `k` and all of
which are at least `s ≥ 1`, is a decreasing list `λ₁ > ⋯ > λ_m`; subtracting the staircase
`k (m - i) + s` from `λ_i` gives a partition of `n - (k C(m,2) + s m)` into at most `m` parts,
and conversely.

## Main definitions

* `staircaseSub`, `staircaseAdd`: subtracting and adding the staircase to a list of parts.

## Main results

* `card_partsDiffer_ge_eq_sum`: the number of such partitions of `n` is
  `∑_m p_m(n - k C(m,2) - s m)`. For `s = 1` this is DLMF (26.10.10), and it is the counting
  behind the Rogers–Ramanujan identities.
-/

public section

open Finset

namespace DLMF.Combinatorics

/-- Subtracting the staircase `k (len - 1 - i) + s` from a list. -/
@[expose]
def staircaseSub (k s : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => (a - (k * t.length + s)) :: staircaseSub k s t

/-- Adding the staircase `k (len - 1 - i) + s` to a list. -/
@[expose]
def staircaseAdd (k s : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + (k * t.length + s)) :: staircaseAdd k s t

/-- Every entry dominates the staircase. -/
@[expose]
def DominatesStaircase (k s : ℕ) : List ℕ → Prop
  | [] => True
  | a :: t => k * t.length + s ≤ a ∧ DominatesStaircase k s t

/-- Subtracting the staircase preserves the length of the list. -/
@[simp] lemma length_staircaseSub (k s : ℕ) (l : List ℕ) : (staircaseSub k s l).length
    = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [staircaseSub, ih]

/-- Adding the staircase preserves the length of the list. -/
@[simp] lemma length_staircaseAdd (k s : ℕ) (l : List ℕ) : (staircaseAdd k s l).length
    = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [staircaseAdd, ih]

/-- Subtracting the staircase undoes adding it. -/
private lemma staircaseSub_staircaseAdd (k s : ℕ) (l : List ℕ) : staircaseSub k s
    (staircaseAdd k s l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [staircaseSub, staircaseAdd, ih]

/-- On a list that dominates the staircase, adding the staircase undoes subtracting it. -/
private lemma staircaseAdd_staircaseSub (k s : ℕ) {l : List ℕ} (h : DominatesStaircase k s l) :
    staircaseAdd k s (staircaseSub k s l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [DominatesStaircase] at h
    simp only [staircaseSub, staircaseAdd, length_staircaseSub, ih h.2, List.cons.injEq, and_true]
    omega

/-- Adding the staircase to a list of length `m` raises its sum by `k C(m, 2) + s m`. -/
private lemma sum_staircaseAdd (k s : ℕ) (l : List ℕ) :
    (staircaseAdd k s l).sum = l.sum + (k * l.length.choose 2 + s * l.length) := by
  induction l with
  | nil => simp [staircaseAdd]
  | cons a t ih =>
    simp only [staircaseAdd, List.sum_cons, ih, List.length_cons, Nat.choose_succ_succ',
      Nat.choose_one_right]
    ring

/-- Subtracting the staircase from a dominating list of length `m` lowers its sum by
`k C(m, 2) + s m`. -/
private lemma sum_staircaseSub_add (k s : ℕ) {l : List ℕ} (h : DominatesStaircase k s l) :
    (staircaseSub k s l).sum + (k * l.length.choose 2 + s * l.length) = l.sum := by
  have := sum_staircaseAdd k s (staircaseSub k s l)
  rw [staircaseAdd_staircaseSub k s h, length_staircaseSub] at this
  exact this.symm

/-- A list with the staircase added dominates the staircase. -/
private lemma dominatesStaircase_staircaseAdd (k s : ℕ) (l : List ℕ) : DominatesStaircase k s
    (staircaseAdd k s l) := by
  induction l with
  | nil => trivial
  | cons a t ih => exact ⟨by simp, ih⟩

/-- A list whose consecutive entries drop by at least `k` and whose entries are at least `s`
dominates the staircase. -/
private lemma dominatesStaircase_of_isChain (k s : ℕ) {l : List ℕ}
    (hc : l.IsChain (fun a b => b + k ≤ a))
    (hs : ∀ x ∈ l, s ≤ x) : DominatesStaircase k s l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    refine ⟨?_, ih hc.tail fun x hx => hs x (List.mem_cons_of_mem a hx)⟩
    rcases t with _ | ⟨b, t'⟩
    · simpa using hs a (by simp)
    · have h1 := (ih hc.tail fun x hx => hs x (List.mem_cons_of_mem a hx)).1
      have h2 : b + k ≤ a := (List.isChain_cons_cons.mp hc).1
      simp only [List.length_cons]
      nlinarith

/-- The selected subsets form a chain under reverse inclusion. -/
private lemma isChain_staircaseSub (k s : ℕ) {l : List ℕ} (hc : l.IsChain (fun a b => b + k ≤ a)) :
    (staircaseSub k s l).IsChain (fun a b => b ≤ a) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp [staircaseSub]
    · have h2 : b + k ≤ a := (List.isChain_cons_cons.mp hc).1
      simp only [staircaseSub, List.length_cons] at ih ⊢
      refine List.IsChain.cons_cons ?_ (ih hc.tail)
      have : k * (t'.length + 1) = k * t'.length + k := by ring
      omega

/-- Adding the staircase to a weakly decreasing list gives a list whose consecutive entries drop by
at least `k`. -/
private lemma isChain_staircaseAdd (k s : ℕ) {l : List ℕ} (hc : l.IsChain (fun a b => b ≤ a)) :
    (staircaseAdd k s l).IsChain (fun a b => b + k ≤ a) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp [staircaseAdd]
    · have h2 : b ≤ a := (List.isChain_cons_cons.mp hc).1
      simp only [staircaseAdd, List.length_cons] at ih ⊢
      refine List.IsChain.cons_cons ?_ (ih hc.tail)
      have : k * (t'.length + 1) = k * t'.length + k := by ring
      omega

/-- A weakly decreasing list whose distinct-position entries differ by at least `k` has every later
entry at least `k` below every earlier one. -/
private lemma pairwise_add_le_of_parts_differ (k : ℕ) {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (h : ∀ a ∈ l, ∀ b ∈ l.erase a, a + k ≤ b ∨ b + k ≤ a) :
    l.Pairwise (fun a b => b + k ≤ a) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons c t ih =>
    rw [List.pairwise_cons] at hsort ⊢
    refine ⟨fun b hb => ?_, ih hsort.2 fun a ha b hb => ?_⟩
    · have h1 := h c (by simp) b (by simpa using hb)
      have h2 := hsort.1 b hb
      omega
    · exact h a (List.mem_cons_of_mem c ha) b
        (((List.sublist_cons_self c t).erase a).subset hb)

/-- If every later entry is at least `k` below every earlier one, entries at distinct positions
differ by at least `k`. -/
private lemma parts_differ_of_pairwise_add_le (k : ℕ) {l : List ℕ}
    (h : l.Pairwise (fun a b => b + k ≤ a)) :
    ∀ a ∈ l, ∀ b ∈ l.erase a, a + k ≤ b ∨ b + k ≤ a := by
  induction l with
  | nil => simp
  | cons c t ih =>
    rw [List.pairwise_cons] at h
    intro a ha b hb
    by_cases hac : c = a
    · subst hac
      rw [List.erase_cons_head] at hb
      exact Or.inr (h.1 b hb)
    · rw [List.erase_cons_tail (by simpa using hac)] at hb
      have ha' : a ∈ t := by
        rcases List.mem_cons.mp ha with h' | h'
        · exact absurd h'.symm hac
        · exact h'
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (h.1 a ha')
      · exact ih h.2 a ha' b hb

/-- A weakly decreasing list of naturals is its positive entries followed by zeros. -/
private lemma filter_pos_append_replicate_zero {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) :
    L.filter (fun x => 0 < x) ++
      List.replicate (L.length - (L.filter (fun x => 0 < x)).length) 0 = L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hL
    by_cases ha : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append, ih hL.2]
    · have h0 : ∀ b ∈ a :: t, b = 0 := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := hL.1 b hb; omega
      have hf : (a :: t).filter (fun x => 0 < x) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simp [h0 b hb]
      rw [hf, List.nil_append, List.length_nil, Nat.sub_zero]
      exact (List.eq_replicate_iff.mpr ⟨rfl, h0⟩).symm

/-- Removing zeros does not change the sum of a list of naturals. -/
private lemma sum_filter_pos (L : List ℕ) : (L.filter (fun x => 0 < x)).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using ha)]; simp [ih]
    · rw [List.filter_cons_of_neg (by simpa using ha)]; simp [ih]; omega

/-- The list of parts of a partition in decreasing order. -/
@[expose]
def partsSortDesc {n : ℕ} (p : n.Partition) : List ℕ := p.parts.sort (· ≥ ·)

/-- The parts of a partition sorted in decreasing order form a weakly decreasing list. -/
private lemma pairwise_partsSortDesc {n : ℕ} (p : n.Partition) :
    (partsSortDesc p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- The parts of a partition sorted in decreasing order give back the multiset of parts. -/
private lemma coe_partsSortDesc {n : ℕ} (p : n.Partition) :
    (↑(partsSortDesc p) : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

/-- Sorting a weakly decreasing list in decreasing order gives the list back. -/
private lemma sort_coe_of_pairwise_ge {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) :
    (↑L : Multiset ℕ).sort (· ≥ ·) = L := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hL

/-- For the relation "at least `k` below", a chain is pairwise. -/
private lemma pairwise_add_le_of_isChain (k : ℕ) {l : List ℕ}
    (h : l.IsChain (fun a b => b + k ≤ a)) : l.Pairwise (fun a b => b + k ≤ a) := by
  have : Trans (fun a b : ℕ => b + k ≤ a) (fun a b : ℕ => b + k ≤ a)
      (fun a b : ℕ => b + k ≤ a) := ⟨fun h1 h2 => by omega⟩
  exact h.pairwise

/-- Every entry of a list with the staircase added is at least `s`. -/
private lemma le_of_mem_staircaseAdd (k s : ℕ) {L : List ℕ} {x : ℕ}
    (hx : x ∈ staircaseAdd k s L) : s ≤ x := by
  induction L with
  | nil => simp [staircaseAdd] at hx
  | cons a t ih =>
    simp only [staircaseAdd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih hx

/-- The decreasing list of parts of a partition with parts differing by at least `k`, all
at least `s`, and `m` parts. -/
private lemma dominatesStaircase_partsSortDesc (k s : ℕ) {m n : ℕ} (p : n.Partition)
    (hd : ∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a)
    (hmin : ∀ i ∈ p.parts, s ≤ i) (hc : p.parts.card = m) :
    DominatesStaircase k s (partsSortDesc p) ∧ (partsSortDesc p).length = m ∧
      (staircaseSub k s (partsSortDesc p)).sum + (k * m.choose 2 + s * m) = n ∧
      (staircaseSub k s (partsSortDesc p)).Pairwise (· ≥ ·) := by
  set l := partsSortDesc p
  have hcoe := coe_partsSortDesc p
  have hP : l.Pairwise (fun a b => b + k ≤ a) := by
    refine pairwise_add_le_of_parts_differ k (pairwise_partsSortDesc p) fun a ha b hb => ?_
    have ha' : a ∈ p.parts := by rw [← hcoe]; exact Multiset.mem_coe.mpr ha
    have hb' : b ∈ p.parts.erase a := by rw [← hcoe, Multiset.coe_erase]; exact hb
    exact hd a ha' b hb'
  have hG : DominatesStaircase k s l :=
      dominatesStaircase_of_isChain k s hP.isChain fun x hx => hmin x (by
    rw [← hcoe]; exact Multiset.mem_coe.mpr hx)
  have hlen : l.length = m := by rw [← hc, ← hcoe, Multiset.coe_card]
  have hsum := sum_staircaseSub_add k s hG
  have hps : l.sum = n := by
    rw [← p.parts_sum, ← hcoe, Multiset.sum_coe]
  refine ⟨hG, hlen, by rw [hlen] at hsum; omega, ?_⟩
  exact (isChain_staircaseSub k s hP.isChain).pairwise

/-- The staircase bijection, with zeros padding the shorter partition. -/
private noncomputable def staircaseEquiv (k s m : ℕ) (hs : 1 ≤ s) {n N : ℕ}
    (hN : N + (k * m.choose 2 + s * m) = n) :
    (↑({p : n.Partition | PartsDifferAtLeast k p ∧ (∀ i ∈ p.parts, s ≤ i) ∧
        p.parts.card = m} : Finset n.Partition) : Type) ≃
      (↑({q : N.Partition | q.parts.card ≤ m} : Finset N.Partition) : Type) := by
  let S : Finset n.Partition :=
    {p : n.Partition | PartsDifferAtLeast k p ∧ (∀ i ∈ p.parts, s ≤ i) ∧ p.parts.card = m}
  let T : Finset N.Partition := {q : N.Partition | q.parts.card ≤ m}
  change S ≃ T
  have hsrc : ∀ p : n.Partition, (∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a) →
      (∀ i ∈ p.parts, s ≤ i) → p.parts.card = m →
      DominatesStaircase k s (partsSortDesc p) ∧ (partsSortDesc p).length = m ∧
        (staircaseSub k s (partsSortDesc p)).sum = N ∧
        (staircaseSub k s (partsSortDesc p)).Pairwise (· ≥ ·) := by
    intro p hd hmin hc
    obtain ⟨hG, hlen, hsum, hpw⟩ := dominatesStaircase_partsSortDesc k s p hd hmin hc
    exact ⟨hG, hlen, by omega, hpw⟩
  -- facts about the padded list of a target partition
  have htgt : ∀ q : N.Partition, q.parts.card ≤ m →
      (partsSortDesc q ++ List.replicate (m - q.parts.card) 0).length = m ∧
      (partsSortDesc q ++ List.replicate (m - q.parts.card) 0).sum = N ∧
      (partsSortDesc q ++ List.replicate (m - q.parts.card) 0).Pairwise (· ≥ ·) := by
    intro q hq
    have hcoe := coe_partsSortDesc q
    refine ⟨?_, ?_, ?_⟩
    · have hl : (partsSortDesc q).length = q.parts.card := by rw [← Multiset.coe_card, hcoe]
      rw [List.length_append, List.length_replicate, hl]; omega
    · rw [List.sum_append, List.sum_replicate, smul_zero, add_zero, ← Multiset.sum_coe, hcoe,
        q.parts_sum]
    · rw [List.pairwise_append]
      refine ⟨pairwise_partsSortDesc q, ?_, fun a _ b hb => ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · rw [(List.mem_replicate.mp hb).2]; exact Nat.zero_le a
  have hpad_add : ∀ L : List ℕ, L.Pairwise (· ≥ ·) →
      (staircaseAdd k s L).Pairwise (fun a b => b + k ≤ a) := fun L hL =>
    pairwise_add_le_of_isChain k (isChain_staircaseAdd k s hL.isChain)
  let toPartition (p : S) : N.Partition :=
    ⟨↑((staircaseSub k s (partsSortDesc p.val)).filter (0 < ·)),
      fun {i} hi => by simpa using (List.mem_filter.mp (Multiset.mem_coe.mp hi)).2, by
        have hp := p.property
        simp only [S, mem_filter, mem_univ, true_and] at hp
        obtain ⟨-, -, hsum, -⟩ := hsrc p.val hp.1 hp.2.1 hp.2.2
        rw [Multiset.sum_coe, sum_filter_pos, hsum]⟩
  let fromPartition (q : T) : n.Partition :=
    ⟨↑(staircaseAdd k s (partsSortDesc q.val ++ List.replicate (m - q.val.parts.card) 0)),
      fun {i} hi => by have := le_of_mem_staircaseAdd k s (Multiset.mem_coe.mp hi); omega, by
        have hq := q.property
        simp only [T, mem_filter, mem_univ, true_and] at hq
        obtain ⟨hlen, hsum, -⟩ := htgt q.val hq
        rw [Multiset.sum_coe, sum_staircaseAdd, hlen, hsum, hN]⟩
  refine
    { toFun := fun p => ⟨toPartition p, ?_⟩
      invFun := fun q => ⟨fromPartition q, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨p, hp⟩ := p
    simp only [S, T, mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨-, hlen, -, -⟩ := hsrc p hp.1 hp.2.1 hp.2.2
    dsimp only [toPartition]
    rw [Multiset.coe_card]
    exact (List.length_filter_le _ _).trans (by rw [length_staircaseSub, hlen])
  · obtain ⟨q, hq⟩ := q
    simp only [S, T, mem_filter, mem_univ, true_and] at hq ⊢
    dsimp only [fromPartition]
    obtain ⟨hlen, -, hpw⟩ := htgt q hq
    refine ⟨fun a ha b hb => ?_, fun i hi =>
        le_of_mem_staircaseAdd k s (Multiset.mem_coe.mp hi), ?_⟩
    · rw [Multiset.coe_erase] at hb
      exact parts_differ_of_pairwise_add_le k (hpad_add _ hpw) a (Multiset.mem_coe.mp ha) b
        (Multiset.mem_coe.mp hb)
    · rw [Multiset.coe_card, length_staircaseAdd, hlen]
  · rintro ⟨p, hp⟩
    simp only [S, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hG, hlen, -, hpw⟩ := hsrc p hp.1 hp.2.1 hp.2.2
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only [fromPartition, toPartition]
    rw [show partsSortDesc (⟨↑((staircaseSub k s (partsSortDesc p)).filter (0 < ·)), _, _⟩ :
        N.Partition) = (staircaseSub k s (partsSortDesc p)).filter (0 < ·) from
      sort_coe_of_pairwise_ge (hpw.filter _), Multiset.coe_card]
    rw [show m = (staircaseSub k s (partsSortDesc p)).length by rw [length_staircaseSub, hlen]]
    rw [filter_pos_append_replicate_zero hpw, staircaseAdd_staircaseSub k s hG, coe_partsSortDesc]
  · rintro ⟨q, hq⟩
    simp only [T, mem_filter, mem_univ, true_and] at hq
    obtain ⟨-, -, hpw⟩ := htgt q hq
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only [fromPartition, toPartition]
    rw [show partsSortDesc (⟨↑(staircaseAdd k s (partsSortDesc q ++
        List.replicate (m - q.parts.card) 0)), _, _⟩ : n.Partition) =
        staircaseAdd k s (partsSortDesc q ++ List.replicate (m - q.parts.card) 0) from
      sort_coe_of_pairwise_ge ((hpad_add _ hpw).imp fun h => by omega),
      staircaseSub_staircaseAdd, List.filter_append]
    rw [List.filter_eq_self.mpr fun a ha => by
        have := q.parts_pos (by rw [← coe_partsSortDesc q]; exact Multiset.mem_coe.mpr ha)
        simpa using this,
      List.filter_eq_nil_iff.mpr fun a ha => by simp [(List.mem_replicate.mp ha).2],
      List.append_nil, coe_partsSortDesc]

/-- The staircase bijection: partitions of `n` into exactly `m` parts, any two differing by at
least `k`, all parts at least `s ≥ 1`, correspond to partitions of `n - (k C(m,2) + s m)` into at
most `m` parts. -/
private lemma card_partsDiffer_eq_card_card_parts_le (k s m : ℕ) (hs : 1 ≤ s) {n N : ℕ}
    (hN : N + (k * m.choose 2 + s * m) = n) :
    #{p : n.Partition | (∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a) ∧
        (∀ i ∈ p.parts, s ≤ i) ∧ p.parts.card = m} =
      #{q : N.Partition | q.parts.card ≤ m} := by
  have H := Fintype.card_congr (staircaseEquiv k s m hs hN)
  simp only [Fintype.card_coe] at H
  simpa only [partsDifferAtLeast_iff] using H

/-- If `n < k C(m,2) + s m` there is no such partition. -/
private lemma card_partsDiffer_eq_zero (k s m : ℕ) {n : ℕ} (h : n < k * m.choose 2 + s * m) :
    #{p : n.Partition | (∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a) ∧
        (∀ i ∈ p.parts, s ≤ i) ∧ p.parts.card = m} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨hd, hmin, hc⟩
  have := (dominatesStaircase_partsSortDesc k s p hd hmin hc).2.2.1
  omega

/-- Partitions of `n` with parts differing by at least `k`, all at least `s ≥ 1`:
`∑_m p_m(n - k C(m,2) - s m)`. -/
theorem card_partsDiffer_ge_eq_sum (k s n : ℕ) (hs : 1 ≤ s) :
    #{p : n.Partition | (∀ a ∈ p.parts, ∀ b ∈ p.parts.erase a, a + k ≤ b ∨ b + k ≤ a) ∧
        (∀ i ∈ p.parts, s ≤ i)} =
      ∑ m ∈ range (n + 1) with k * m.choose 2 + s * m ≤ n,
        partitionCountAtMostParts m (n - (k * m.choose 2 + s * m)) := by
  rw [card_eq_sum_card_fiberwise (f := fun p : n.Partition => p.parts.card) (t := range (n + 1))
    (fun p _ => by simpa [Nat.lt_succ_iff] using p.card_parts_le), sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [filter_filter]
  split_ifs with h
  · simp only [and_assoc]
    rw [card_partsDiffer_eq_card_card_parts_le k s m hs
        (N := n - (k * m.choose 2 + s * m)) (by omega)]
    rfl
  · simp only [and_assoc]
    exact card_partsDiffer_eq_zero k s m (by omega)

/-- The fixed-length count after subtracting the minimum-part and gap staircase. -/
theorem card_partsDiffer_exactLength (k s m n : ℕ) (hs : 1 ≤ s) :
    #{p : n.Partition | PartsDifferAtLeast k p ∧ (∀ i ∈ p.parts, s ≤ i) ∧ p.parts.card = m} =
      if k * m.choose 2 + s * m ≤ n then
        partitionCountAtMostParts m (n - (k * m.choose 2 + s * m)) else 0 := by
  split_ifs with h
  · exact card_partsDiffer_eq_card_card_parts_le k s m hs (by omega)
  · exact card_partsDiffer_eq_zero k s m (by omega)


/-- The largest entry of a decreasing list is its head, with default zero. -/
private lemma sup_coe_list_eq_headD (L : List ℕ) (hL : L.Pairwise (· ≥ ·)) :
    Multiset.sup (L : Multiset ℕ) = L.headD 0 := by
  cases L with
  | nil => rfl
  | cons a t =>
    change Multiset.sup (↑(a :: t) : Multiset ℕ) = a
    apply le_antisymm
    · refine Multiset.sup_le.mpr fun b hb => ?_
      rcases List.mem_cons.mp (Multiset.mem_coe.mp hb) with rfl | hb
      · exact le_rfl
      · exact (List.pairwise_cons.mp hL).1 b hb
    · exact Multiset.le_sup (Multiset.mem_coe.mpr (List.mem_cons_self ..))

/-- Adding the staircase increases the largest part by its first step. -/
private lemma sup_staircaseAdd (k s : ℕ) (L : List ℕ) (hL : L.Pairwise (· ≥ ·)) :
    Multiset.sup (staircaseAdd k s L : Multiset ℕ) = Multiset.sup (L : Multiset ℕ) +
      (if L.length = 0 then 0 else k * (L.length - 1) + s) := by
  have hA : (staircaseAdd k s L).Pairwise (· ≥ ·) :=
    (pairwise_add_le_of_isChain k (isChain_staircaseAdd k s hL.isChain)).imp (by omega)
  rw [sup_coe_list_eq_headD _ hA, sup_coe_list_eq_headD _ hL]
  cases L <;> simp [staircaseAdd, List.headD]

/-- The inverse staircase bijection shifts the largest part by the staircase height. -/
private lemma partition_largest_staircaseEquiv_symm (k s m : ℕ) (hs : 1 ≤ s) {n N : ℕ}
    (hN : N + (k * m.choose 2 + s * m) = n)
    (q : ↥({q : N.Partition | q.parts.card ≤ m} : Finset N.Partition)) :
    ((staircaseEquiv k s m hs hN).symm q).val.parts.sup =
      q.val.parts.sup + (if m = 0 then 0 else k * (m - 1) + s) := by
  let L := partsSortDesc q.val ++ List.replicate (m - q.val.parts.card) 0
  have hq : q.val.parts.card ≤ m := (mem_filter.mp q.property).2
  have hLC : L.length = m := by
    have hl : (partsSortDesc q.val).length = q.val.parts.card := by
      rw [← Multiset.coe_card, coe_partsSortDesc]
    simp only [L, List.length_append, List.length_replicate, hl]
    omega
  have hL : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨pairwise_partsSortDesc q.val, List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun a _ b hb => ?_⟩
    rw [(List.mem_replicate.mp hb).2]
    exact Nat.zero_le a
  change Multiset.sup (staircaseAdd k s L : Multiset ℕ) = _
  rw [sup_staircaseAdd k s L hL, hLC]
  have hzeros : Multiset.sup (List.replicate (m - q.val.parts.card) 0 : Multiset ℕ) = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    refine Multiset.sup_le.mpr fun b hb => ?_
    exact (List.mem_replicate.mp (Multiset.mem_coe.mp hb)).2.le
  dsimp only [L]
  rw [← Multiset.coe_add, Multiset.sup_add, coe_partsSortDesc, hzeros,
    show (0 : ℕ) = ⊥ from rfl, sup_bot_eq]

/-- The staircase bijection shifts the largest part by the height of its first step. -/
theorem card_partsDiffer_exactLength_largest (k s m j n : ℕ) (hs : 1 ≤ s) :
    #{p : n.Partition | PartsDifferAtLeast k p ∧ (∀ i ∈ p.parts, s ≤ i) ∧
        p.parts.card = m ∧ p.parts.sup = j} =
      if k * m.choose 2 + s * m ≤ n then
        #{q : (n - (k * m.choose 2 + s * m)).Partition |
          q.parts.card ≤ m ∧ q.parts.sup + (if m = 0 then 0 else k * (m - 1) + s) = j}
      else 0 := by
  by_cases h : k * m.choose 2 + s * m ≤ n
  · rw [ite_eq_left h]
    let N := n - (k * m.choose 2 + s * m)
    have hN : N + (k * m.choose 2 + s * m) = n := by omega
    let e := staircaseEquiv k s m hs hN
    let t := if m = 0 then 0 else k * (m - 1) + s
    have hmax (q : ↥({q : N.Partition | q.parts.card ≤ m} : Finset N.Partition)) :
        (e.symm q).val.parts.sup = q.val.parts.sup + t :=
      partition_largest_staircaseEquiv_symm k s m hs hN q
    have hmax' (p : ↥({p : n.Partition | PartsDifferAtLeast k p ∧
        (∀ i ∈ p.parts, s ≤ i) ∧ p.parts.card = m} : Finset n.Partition)) :
        p.val.parts.sup = (e p).val.parts.sup + t := by
      simpa only [e.symm_apply_apply] using hmax (e p)
    refine Finset.card_bij'
      (fun p hp => (e ⟨p, by
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩).val)
      (fun q hq => (e.symm ⟨q, by
        simp only [mem_filter, mem_univ, true_and] at hq ⊢
        exact hq.1⟩).val) ?_ ?_ ?_ ?_
    · intro p hp
      let p₀ : ↥({p : n.Partition |
          PartsDifferAtLeast k p ∧ (∀ i ∈ p.parts, s ≤ i) ∧ p.parts.card = m} :
          Finset n.Partition) :=
        ⟨p, by simp only [mem_filter, mem_univ, true_and] at hp ⊢
               exact ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩
      change (e p₀).val ∈ _
      have hcard := (mem_filter.mp (e p₀).property).2
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨hcard, (hmax' p₀).symm.trans hp.2.2.2⟩
    · intro q hq
      let q₀ : ↥({q : N.Partition | q.parts.card ≤ m} : Finset N.Partition) :=
        ⟨q, by simp only [mem_filter, mem_univ, true_and] at hq ⊢
               exact hq.1⟩
      change (e.symm q₀).val ∈ _
      have H := (mem_filter.mp (e.symm q₀).property).2
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨H.1, H.2.1, H.2.2, (hmax q₀).trans hq.2⟩
    · intro p hp
      exact congrArg Subtype.val (e.symm_apply_apply _)
    · intro q hq
      exact congrArg Subtype.val (e.apply_symm_apply _)
  · rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨hd, hmin, hcard, _⟩
    have H := (dominatesStaircase_partsSortDesc k s p hd hmin hcard).2.2.1
    omega

end DLMF.Combinatorics
