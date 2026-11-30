/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Partitions and Ramanujan's congruences (AAR Chapter 11; DLMF §27.14)

This file defines the partition function `p(n)` through Mathlib's `Nat.Partition` and points to
Ramanujan's congruences (AAR §11.7, DLMF §27.14(v)).

## Main definitions

* `partitionFunction`: the partition function `p(n)`.

## Main results

* `partitionFunction_zero`: `p(0) = 1` (DLMF 27.14.3).

## Implementation notes

Mathlib already has `Nat.Partition`, the generating-function formalism
`Nat.Partition.genFun`, Euler's theorem `Nat.Partition.card_odds_eq_card_distincts`,
Glaisher's theorem and the pentagonal number theorem. Ramanujan's congruences
`p(5n + 4) ≡ 0 (mod 5)`, `p(7n + 5) ≡ 0 (mod 7)` and `p(11n + 6) ≡ 0 (mod 11)` are
`DLMF.NumberTheory.ramanujan_mod_five`, `DLMF.NumberTheory.ramanujan_mod_seven` and
`DLMF.NumberTheory.ramanujan_mod_eleven` in `DLMF.NumberTheory.PartitionCongruences`.
MacMahon's partition analysis (AAR §§11.2–11.3) and Ferrers-diagram methods (AAR §11.6) are
outside the scope of this module.
-/

public section

open Nat

namespace DLMF.Partitions

/-- The partition function `p(n)`, the number of partitions of `n` (DLMF 27.14.1), as the
cardinality of Mathlib's `Nat.Partition n`; `p(0) = 1`. -/
abbrev partitionFunction (n : ℕ) : ℕ :=
  Fintype.card (Partition n)

/-- `p(0) = 1`: the empty partition is the only partition of `0` (DLMF 27.14.3). -/
@[dlmf 27.14.E3]
theorem partitionFunction_zero : partitionFunction 0 = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨(∅ : Multiset ℕ), ?_, ?_⟩, fun p => ?_⟩
  · intro i hi
    cases hi
  · simp
  · ext : 1
    refine Multiset.eq_zero_of_forall_notMem fun i hi => ?_
    have := p.parts_pos hi
    have := Partition.le_of_mem_parts hi
    omega

end DLMF.Partitions
