/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.LatticeNumbers
public import DLMF.Combinatorics.Basic.Partitions
public import DLMF.Combinatorics.Basic.Permutations
public import DLMF.Combinatorics.Basic.PlanePartitions
public import DLMF.Combinatorics.Basic.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Notation and basic definitions for combinatorial analysis

The notation and basic notions of DLMF §§26.1–26.2: rising and falling factorials,
permutations, set and integer partitions, and lattice paths. This module also imports the
foundational modules of Chapter 26 below `DLMF/Combinatorics/Basic/`: the Delannoy, Motzkin and
Narayana numbers (`LatticeNumbers`), the restricted partition and composition counts
(`Partitions`), permutation statistics, rook polynomials and `q`-multinomials (`Permutations`),
plane partitions (`PlanePartitions`) and the signed Stirling numbers (`Stirling`).

## Main definitions

* `latticePaths`: the lattice paths from `(0, 0)` to `(m, n)` with steps in a finite set
  (DLMF §26.2).
* `StaysWeaklyAboveDiagonal`: a path stays on or above the line `y = x` (DLMF §26.2).
* `latticePathsFin`: `k`-dimensional lattice paths with unit steps (DLMF §26.2).
* `stepLists`, `unitSteps`, `StaysAbove`, `ballotCount`: auxiliary step lists, the unit steps,
  paths staying in `x ≤ y + d`, and their count.

## Main results

* `ascPochhammer_eval_eq_prod_range`: the rising factorial `x(x+1)⋯(x+n-1)` is `ascPochhammer`
  at `x` (DLMF 26.1.1).
* `mem_latticePaths`: membership in `latticePaths`.
* `ballotCount_eq_choose_sub`: the ballot (reflection) count of paths staying in `x ≤ y + d`.

## Implementation notes

DLMF 26.1.1 introduces the rising and falling factorials `x^{(n)} = x(x+1)⋯(x+n-1)` and
`x_{(n)} = x(x-1)⋯(x-n+1)`; these are Mathlib's `ascPochhammer` and `descPochhammer`
(evaluated at `x`). The other §26.2 notions are Mathlib's: a permutation of a finite set is an
`Equiv.Perm`, its cycles are `Equiv.Perm.cycleFactorsFinset` (with the cycle type, fixed points
included, in `Equiv.Perm.partition`), a partition of a finite set `S` is a `Finpartition S`,
and a partition of an integer `n` is a `Nat.Partition n` (the partition function `p(n)` is
`DLMF.NumberTheory.partitionFunction`).

Lattice paths have no Mathlib counterpart. A lattice path from `(0, 0)` to `(m, n)` with steps
in a finite set `steps ⊆ ℕ × ℕ` is the list of its steps, a list of elements of `steps` whose sum
is `(m, n)`. Every step used in DLMF (`(1,0)`, `(0,1)`, `(1,1)`, `(2,0)`, `(0,2)`) is nonzero, so
such a path has at most `m + n` steps and `latticePaths steps m n` is a finite set. A path
"stays on or above the line `y = x`" when every vertex (every partial sum) does; since the
segments are straight, this is the same as the whole path staying there. A `k`-dimensional
lattice path from the origin to `(n₁, …, n_k)` with unit steps is the word of its step
directions, a list over `Fin k` containing `i` exactly `nᵢ` times.
-/

public section

open Finset

noncomputable section

namespace DLMF.Combinatorics

/-! ### Rising and falling factorials (§26.1) -/

/-- DLMF 26.1.1 (rising factorial): `x(x+1)⋯(x+n-1)` is `ascPochhammer` at `x`. -/
@[dlmf 26.1.E1]
theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ j ∈ range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_right, ih, Finset.prod_range_succ]


/-! ### Lattice paths (§26.2) -/

/-- The lists of length `L` with entries in `steps`. -/
@[expose]
def stepLists (steps : Finset (ℕ × ℕ)) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | L + 1 => (steps ×ˢ stepLists steps L).image fun p => p.1 :: p.2

/-- Membership in `stepLists steps L`: the lists of length `L` with every step in `steps`. -/
theorem mem_stepLists {steps : Finset (ℕ × ℕ)} {L : ℕ} {l : List (ℕ × ℕ)} :
    l ∈ stepLists steps L ↔ l.length = L ∧ ∀ s ∈ l, s ∈ steps := by
  induction L generalizing l with
  | zero =>
    simp [stepLists, List.length_eq_zero_iff]
    rintro rfl; simp
  | succ L ih =>
    rcases l with _ | ⟨a, l⟩
    · simp [stepLists]
    · simp [stepLists, ih]; tauto

/-- DLMF §26.2: the lattice paths from `(0, 0)` to `(m, n)` whose steps lie in `steps`, each
path recorded as the list of its steps. Meaningful when every step is nonzero (as in all of
DLMF's uses); see `mem_latticePaths`. -/
@[expose,
  dlmf 26.2]
def latticePaths (steps : Finset (ℕ × ℕ)) (m n : ℕ) : Finset (List (ℕ × ℕ)) :=
  ((range (m + n + 1)).biUnion (stepLists steps)).filter fun l => l.sum = (m, n)

/-- A list of nonzero steps has at most as many entries as the sum of the coordinates of its
endpoint. -/
private lemma length_le_sum_fst_add_sum_snd {l : List (ℕ × ℕ)} (h : ∀ s ∈ l, s ≠ (0, 0)) :
    l.length ≤ l.sum.1 + l.sum.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ha : 1 ≤ a.1 + a.2 := by
      rcases a with ⟨a1, a2⟩
      by_contra hc
      exact h.1 (by simp only [Prod.mk.injEq]; omega)
    have := ih h.2
    simp only [List.length_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
    omega

/-- Membership in `latticePaths`: a list of steps from `steps` with endpoint `(m, n)`, when
`(0, 0)` is not a step. -/
theorem mem_latticePaths {steps : Finset (ℕ × ℕ)} (h0 : (0, 0) ∉ steps) {m n : ℕ}
    {l : List (ℕ × ℕ)} :
    l ∈ latticePaths steps m n ↔ (∀ s ∈ l, s ∈ steps) ∧ l.sum = (m, n) := by
  simp only [latticePaths, mem_filter, mem_biUnion, mem_range, mem_stepLists]
  constructor
  · rintro ⟨⟨L, _, _, hs⟩, hsum⟩; exact ⟨hs, hsum⟩
  · rintro ⟨hs, hsum⟩
    refine ⟨⟨l.length, ?_, rfl, hs⟩, hsum⟩
    have := length_le_sum_fst_add_sum_snd fun s hs' => fun he => h0 (he ▸ hs s hs')
    rw [hsum] at this
    omega

/-- DLMF §26.2: the path (list of steps) stays on or above the line `y = x`: every vertex
`(x, y)` (partial sum of the steps) has `x ≤ y`. -/
@[expose,
  dlmf 26.2]
def StaysWeaklyAboveDiagonal (l : List (ℕ × ℕ)) : Prop :=
  ∀ i ∈ range (l.length + 1), ((l.take i).sum).1 ≤ ((l.take i).sum).2

/-- Unfolds `StaysWeaklyAboveDiagonal` to its defining condition. -/
theorem staysWeaklyAboveDiagonal_iff (l : List (ℕ × ℕ)) :
    StaysWeaklyAboveDiagonal l ↔
      ∀ i ∈ range (l.length + 1), ((l.take i).sum).1 ≤ ((l.take i).sum).2 := Iff.rfl

/-- The weak diagonal condition on a finite lattice path is decidable. -/
instance (l : List (ℕ × ℕ)) : Decidable (StaysWeaklyAboveDiagonal l) := by
  unfold StaysWeaklyAboveDiagonal; infer_instance

/-- The horizontal and vertical unit steps `(1, 0)`, `(0, 1)` of an ordinary lattice path
(DLMF §26.2). -/
@[expose]
def unitSteps : Finset (ℕ × ℕ) := {(1, 0), (0, 1)}

/-- Unfolds `unitSteps` to its defining expression. -/
theorem unitSteps_def :
    unitSteps =
      {(1, 0), (0, 1)} := rfl

/-- DLMF §26.2: the `k`-dimensional lattice paths with unit steps from the origin to
`(n₀, …, n_{k-1})`, each recorded as the word of its step directions (a list over `Fin k`
containing `i` exactly `nᵢ` times). -/
@[expose,
  dlmf 26.2]
def latticePathsFin {k : ℕ} (n : Fin k → ℕ) : Finset (List (Fin k)) :=
  ((univ : Finset (Fin (∑ i, n i) → Fin k)).image List.ofFn).filter fun l =>
    ∀ i, l.count i = n i

/-- Unfolds `latticePathsFin` to its defining expression. -/
theorem latticePathsFin_def {k : ℕ} (n : Fin k → ℕ) :
    latticePathsFin n =
      ((univ : Finset (Fin (∑ i, n i) → Fin k)).image List.ofFn).filter fun l =>
          ∀ i, l.count i = n i := rfl

/-! ### Lattice path counting by the first step -/

/-- Decomposition of the lattice paths to `(m, n) ≠ (0, 0)` by their first step. -/
private lemma latticePaths_eq_biUnion {steps : Finset (ℕ × ℕ)} (h0 : (0, 0) ∉ steps) {m n : ℕ}
    (hmn : (m, n) ≠ (0, 0)) :
    latticePaths steps m n = (steps.filter fun s => s.1 ≤ m ∧ s.2 ≤ n).biUnion fun s =>
      (latticePaths steps (m - s.1) (n - s.2)).map ⟨List.cons s, List.cons_injective⟩ := by
  ext l
  simp only [mem_latticePaths h0, mem_biUnion, mem_filter, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  rcases l with _ | ⟨s, l⟩
  · simp only [List.not_mem_nil, false_imp_iff, implies_true, List.sum_nil, true_and,
      reduceCtorEq, and_false, exists_false, iff_false]
    exact fun h => hmn h.symm
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, List.cons.injEq]
    constructor
    · rintro ⟨⟨hs, hl⟩, hsum⟩
      refine ⟨s, ⟨hs, ?_, ?_⟩, l, ⟨hl, ?_⟩, rfl, rfl⟩
      · have := congrArg Prod.fst hsum; simp at this; omega
      · have := congrArg Prod.snd hsum; simp at this; omega
      · have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
        simp at h1 h2; ext <;> simp <;> omega
    · rintro ⟨t, ⟨ht, h1, h2⟩, l', ⟨hl', hsum⟩, rfl, rfl⟩
      refine ⟨⟨ht, hl'⟩, ?_⟩
      ext <;> simp [hsum] <;> omega

/-- Counting lattice paths with a property by their first step. -/
theorem card_filter_latticePaths {steps : Finset (ℕ × ℕ)} (h0 : (0, 0) ∉ steps) {m n : ℕ}
    (hmn : (m, n) ≠ (0, 0)) (Q : List (ℕ × ℕ) → Prop) [DecidablePred Q] :
    #{l ∈ latticePaths steps m n | Q l} = ∑ s ∈ steps.filter (fun s => s.1 ≤ m ∧ s.2 ≤ n),
      #{l ∈ latticePaths steps (m - s.1) (n - s.2) | Q (s :: l)} := by
  rw [latticePaths_eq_biUnion h0 hmn, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [filter_map, card_map]
    rfl
  · intro s _ t _ hst
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨⟨a, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨b, _, hb⟩, _⟩ := h2
    exact hst (List.cons.inj hb).1.symm

/-- The only lattice path to the origin is the empty path. -/
theorem latticePaths_zero_zero {steps : Finset (ℕ × ℕ)} (h0 : (0, 0) ∉ steps) :
    latticePaths steps 0 0 = {[]} := by
  ext l
  rw [mem_latticePaths h0, mem_singleton]
  constructor
  · rintro ⟨hs, hsum⟩
    have := length_le_sum_fst_add_sum_snd fun s hs' => fun he => h0 (he ▸ hs s hs')
    rw [hsum] at this
    exact List.eq_nil_of_length_eq_zero (by simpa using this)
  · rintro rfl; simp; rfl

/-- Every vertex `(x, y)` of the path satisfies `x ≤ y + d`. -/
@[expose]
def StaysAbove (d : ℤ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ i ∈ range (l.length + 1), (((l.take i).sum).1 : ℤ) ≤ ((l.take i).sum).2 + d

/-- Unfolds `StaysAbove` to its defining condition. -/
theorem staysAbove_iff (d : ℤ) (l : List (ℕ × ℕ)) :
    StaysAbove d l ↔
      ∀ i ∈ range (l.length + 1), (((l.take i).sum).1 : ℤ) ≤ ((l.take i).sum).2 + d := Iff.rfl

/-- Decidability of `StaysAbove`. -/
instance (d : ℤ) (l : List (ℕ × ℕ)) : Decidable (StaysAbove d l) := by
  unfold StaysAbove; infer_instance

/-- With offset `0`, `StaysAbove` is `StaysWeaklyAboveDiagonal`. -/
theorem staysAbove_zero_iff (l : List (ℕ × ℕ)) :
    StaysAbove 0 l ↔ StaysWeaklyAboveDiagonal l := by
  simp only [StaysAbove, StaysWeaklyAboveDiagonal, add_zero, Nat.cast_le]

/-- The empty path stays in `x ≤ y + d` iff `0 ≤ d`. -/
private lemma staysAbove_nil (d : ℤ) : StaysAbove d [] ↔ 0 ≤ d := by
  simp [StaysAbove]

/-- A path stays in `x ≤ y + d` iff the origin does and the rest stays in the shifted
half-plane. -/
lemma staysAbove_cons (d : ℤ) (s : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    StaysAbove d (s :: l) ↔ 0 ≤ d ∧ StaysAbove (d + s.2 - s.1) l := by
  simp only [StaysAbove, mem_range, List.length_cons]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    simp only [List.take_succ_cons, List.sum_cons, Prod.fst_add, Prod.snd_add] at this
    push_cast at this
    linarith
  · rintro ⟨hd, h⟩ i hi
    rcases i with _ | i
    · simpa using hd
    · have := h i (by omega)
      simp only [List.take_succ_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
      push_cast
      linarith

/-- The count of unit-step paths to `(m, n)` staying in `x ≤ y + d`. -/
@[expose]
def ballotCount (d : ℤ) (m n : ℕ) : ℕ := #{l ∈ latticePaths unitSteps m n | StaysAbove d l}

/-- Unfolds `ballotCount` to its defining expression. -/
theorem ballotCount_def (d : ℤ) (m n : ℕ) :
    ballotCount d m n =
      #{l ∈ latticePaths unitSteps m n | StaysAbove d l} := rfl

/-- No path stays in `x ≤ y + d` for `d < 0` (the origin fails). -/
private lemma ballotCount_of_neg {d : ℤ} (hd : d < 0) (m n : ℕ) : ballotCount d m n = 0 := by
  rw [ballotCount, card_eq_zero, filter_eq_empty_iff]
  intro l _ h
  have := h 0 (by simp)
  simp at this; omega

/-- `(0, 0)` is not a unit step. -/
private lemma zero_not_mem_unitSteps : (0, 0) ∉ unitSteps := by decide

/-- The empty path is counted when `0 ≤ d`. -/
private lemma ballotCount_zero_zero {d : ℤ} (hd : 0 ≤ d) : ballotCount d 0 0 = 1 := by
  rw [ballotCount, latticePaths_zero_zero zero_not_mem_unitSteps]
  rw [filter_singleton]
  simp [(staysAbove_nil d).2 hd]

/-- First-step recurrence for `ballotCount`. -/
private lemma ballotCount_eq_sum_unitSteps {d : ℤ} (hd : 0 ≤ d) {m n : ℕ} (hmn : (m, n) ≠ (0, 0)) :
    ballotCount d m n = ∑ s ∈ unitSteps.filter (fun s => s.1 ≤ m ∧ s.2 ≤ n),
      ballotCount (d + s.2 - s.1) (m - s.1) (n - s.2) := by
  rw [ballotCount, card_filter_latticePaths zero_not_mem_unitSteps hmn]
  refine sum_congr rfl fun s _ => ?_
  rw [ballotCount]
  congr 1
  refine filter_congr fun l _ => ?_
  rw [staysAbove_cons]
  simp [hd]

/-- `ballotCount` recurrence at `(m+1, n+1)`. -/
private lemma ballotCount_succ_succ {d : ℤ} (hd : 0 ≤ d) (m n : ℕ) :
    ballotCount d (m + 1) (n + 1) =
      ballotCount (d - 1) m (n + 1) + ballotCount (d + 1) (m + 1) n := by
  rw [ballotCount_eq_sum_unitSteps hd (by simp),
      show unitSteps.filter (fun s => s.1 ≤ m + 1 ∧ s.2 ≤ n + 1)
      = unitSteps by
    ext ⟨a, b⟩; simp only [unitSteps, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    omega]
  have hp : ∀ f : ℕ × ℕ → ℕ, ∑ s ∈ unitSteps, f s = f (1, 0) + f (0, 1) :=
    fun f => sum_pair (by decide)
  rw [hp]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, Nat.add_sub_cancel, Nat.sub_zero,
    sub_zero]

/-- `ballotCount` recurrence at `(0, n+1)`. -/
private lemma ballotCount_zero_succ {d : ℤ} (hd : 0 ≤ d) (n : ℕ) :
    ballotCount d 0 (n + 1) = ballotCount (d + 1) 0 n := by
  rw [ballotCount_eq_sum_unitSteps hd (by simp),
      show unitSteps.filter (fun s => s.1 ≤ 0 ∧ s.2 ≤ n + 1)
      = {(0, 1)} by
    ext ⟨a, b⟩; simp only [unitSteps, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    omega]
  simp

/-- `ballotCount` recurrence at `(m+1, 0)`. -/
private lemma ballotCount_succ_zero {d : ℤ} (hd : 0 ≤ d) (m : ℕ) :
    ballotCount d (m + 1) 0 = ballotCount (d - 1) m 0 := by
  rw [ballotCount_eq_sum_unitSteps hd (by simp),
      show unitSteps.filter (fun s => s.1 ≤ m + 1 ∧ s.2 ≤ 0)
      = {(1, 0)} by
    ext ⟨a, b⟩; simp only [unitSteps, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    omega]
  simp

/-- The ballot (reflection) count: paths to `(m, n)` staying in `x ≤ y + d`, `m ≤ n + d`. -/
theorem ballotCount_eq_choose_sub (N : ℕ) : ∀ (d m n : ℕ), m + n = N → m ≤ n + d →
    (ballotCount d m n : ℤ) =
      (m + n).choose n - if d < m then ((m + n).choose (m - d - 1) : ℤ) else 0 := by
  induction N with
  | zero =>
    intro d m n h _
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [ballotCount_zero_zero (Int.natCast_nonneg d)]
  | succ N ih =>
    intro d m n h hle
    rcases m with _ | m
    · rcases n with _ | n
      · omega
      rw [ballotCount_zero_succ (Int.natCast_nonneg d),
        show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring,
        ih (d + 1) 0 n (by omega) (by omega)]
      simp
    rcases n with _ | n
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [ballotCount_succ_zero (Int.natCast_nonneg _),
        show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by push_cast; ring,
        ih d m 0 (by omega) (by omega)]
      simp [show ¬ d + 1 < m + 1 by omega, show ¬ d < m by omega]
    rw [ballotCount_succ_succ (Int.natCast_nonneg _)]
    push_cast
    rcases d with _ | d
    · rw [ballotCount_of_neg (by norm_num), show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num,
        ih 1 (m + 1) n (by omega) (by omega)]
      rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by ring]
      rcases m with _ | m
      · simp only [Nat.cast_zero, zero_add, lt_self_iff_false, ite_false, sub_zero,
          show 0 < 0 + 1 by omega, ite_true, Nat.sub_self, Nat.choose_zero_right]
        rw [show 0 + 1 + n = n + 1 by ring, Nat.choose_succ_self_right,
          Nat.choose_succ_self_right]
        push_cast; ring
      · simp only [Nat.cast_zero, zero_add, show 1 < m + 1 + 1 by omega,
          show 0 < m + 1 + 1 by omega, ite_true, Nat.add_sub_cancel, Nat.sub_zero]
        have s1 : (m + 1 + 1 + n).choose (n + 1) = (m + 1 + 1 + n).choose (m + 1) := by
          rw [← Nat.choose_symm (by omega)]; congr 1; omega
        rw [Nat.choose_succ_succ' (m + 1 + 1 + n) n, Nat.choose_succ_succ' (m + 1 + 1 + n) m, s1]
        push_cast; ring
    · rw [show ((d + 1 : ℕ) : ℤ) - 1 = ((d : ℕ) : ℤ) by push_cast; ring,
        show ((d + 1 : ℕ) : ℤ) + 1 = ((d + 2 : ℕ) : ℤ) by push_cast; ring,
        ih d m (n + 1) (by omega) (by omega), ih (d + 2) (m + 1) n (by omega) (by omega)]
      rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by ring, show m + (n + 1) = m + n + 1 by ring,
        show m + 1 + n = m + n + 1 by ring, Nat.choose_succ_succ' (m + n + 1) n]
      by_cases hdm : d < m
      · obtain ⟨e, rfl⟩ : ∃ e, m = d + 1 + e := ⟨m - d - 1, by omega⟩
        simp only [hdm, show d + 1 < d + 1 + e + 1 by omega, ite_true]
        rw [show d + 1 + e - d - 1 = e by omega, show d + 1 + e + 1 - (d + 1) - 1 = e by omega]
        rcases e with _ | e
        · simp only [show ¬ d + 2 < d + 1 + 0 + 1 by omega, ite_false, Nat.choose_zero_right]
          push_cast; ring
        · simp only [show d + 2 < d + 1 + (e + 1) + 1 by omega, ite_true,
            show d + 1 + (e + 1) + 1 - (d + 2) - 1 = e by omega, Nat.choose_succ_succ']
          push_cast; ring
      · simp only [hdm, show ¬ d + 1 < m + 1 by omega, show ¬ d + 2 < m + 1 by omega, ite_false]
        push_cast; ring

end DLMF.Combinatorics
