/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# The partition function (DLMF §§26.9, 27.14)

This file defines the unrestricted partition function `p(n)` through Mathlib's `Nat.Partition`.

## Main definitions

* `partitionFunction`: the partition function `p(n)` (DLMF 26.9.1, 27.14.1).

## Main results

* `partitionFunction_zero`: `p(0) = 1` (DLMF 27.14.3).

## Implementation notes

Mathlib already has `Nat.Partition`, the generating-function formalism
`Nat.Partition.genFun`, Euler's theorem `Nat.Partition.card_odds_eq_card_distincts`,
Glaisher's theorem and the pentagonal number theorem. Ramanujan's congruences for `p(n)` are in
`DLMF.NumberTheory.PartitionCongruences`; restricted partition counts are in
`DLMF.Combinatorics.Basic.Partitions`.
-/

public section

namespace DLMF.NumberTheory

/-- The partition function `p(n)`, the number of partitions of `n` (DLMF 26.9.1, 27.14.1), as the
cardinality of Mathlib's `Nat.Partition n`; `p(0) = 1`. -/
abbrev partitionFunction (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- `p(0) = 1`: the empty partition is the only partition of `0` (DLMF 27.14.3). -/
@[dlmf 27.14.E3]
theorem partitionFunction_zero : partitionFunction 0 = 1 :=
  Fintype.card_unique

end DLMF.NumberTheory
