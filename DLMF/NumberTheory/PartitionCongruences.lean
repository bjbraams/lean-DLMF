/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.Basic.Partitions
import DLMF.NumberTheory.RamanujanEleven

/-!
# Ramanujan's partition congruences (DLMF §27.14(v); AAR §11.7)

## Main results

* `ramanujan_mod_five`, `ramanujan_mod_seven`, `ramanujan_mod_eleven`: the congruences
  `p(5n + 4) ≡ 0 (mod 5)`, `p(7n + 5) ≡ 0 (mod 7)` and `p(11n + 6) ≡ 0 (mod 11)` for the
  partition function `DLMF.NumberTheory.partitionFunction`.

## Implementation notes

The congruences modulo 5 and 7 follow from `DLMF.NumberTheory.RamanujanCongruences`, which
derives them from Jacobi's identity for `∏ (1 - xᵐ)³`.
The congruence modulo 11 uses the theta expansion of `∏ (1 - xᵐ)¹⁰` in
`DLMF.NumberTheory.RamanujanEleven`.
-/

public section

namespace DLMF.NumberTheory

open DLMF.NumberTheory

/-- Ramanujan's congruence `p(5n + 4) ≡ 0 (mod 5)` for every `n` (DLMF §27.14(v),
AAR §11.7). -/
@[dlmf 27.14.v]
theorem ramanujan_mod_five (n : ℕ) : 5 ∣ partitionFunction (5 * n + 4) :=
  DLMF.NumberTheory.RamanujanCongruences.five_dvd_card_partition n

/-- Ramanujan's congruence `p(7n + 5) ≡ 0 (mod 7)` for every `n` (DLMF §27.14(v),
AAR §11.7). -/
@[dlmf 27.14.v]
theorem ramanujan_mod_seven (n : ℕ) : 7 ∣ partitionFunction (7 * n + 5) :=
  DLMF.NumberTheory.RamanujanCongruences.seven_dvd_card_partition n

/-- Ramanujan's congruence `p(11n + 6) ≡ 0 (mod 11)` for every `n` (DLMF §27.14(v),
AAR §11.7). -/
@[dlmf 27.14.v]
theorem ramanujan_mod_eleven (n : ℕ) : 11 ∣ partitionFunction (11 * n + 6) :=
  DLMF.NumberTheory.RamanujanCongruences.eleven_dvd_card_partition n

end DLMF.NumberTheory
