/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Partitions
import DLMF.NumberTheory.PartitionCongruences
public import Mathlib.RingTheory.PowerSeries.Expand
public import DLMF.NumberTheory.Basic.GeneratingFunctions

/-!
# Ramanujan's dissections and the congruence modulo eleven

Ramanujan's five- and seven-dissections of the partition generating function and the
partition congruence modulo eleven (Andrews, Askey and Roy, *Special Functions*, §11.7). Here
`p(n)` is `DLMF.Partitions.partitionFunction n`, Euler's function `f(q) = ∏_{m ≥ 1} (1 - qᵐ)` is
`eulerReciprocal q`, and its formal counterpart in `ℤ⟦X⟧` is `pentagonalSeries ℤ`.

The analytic five-dissection is DLMF 27.14.15, `hasSum_partitionFunction_five` in
`DLMF.NumberTheory.Partitions`; the congruences modulo five and seven are
`DLMF.NumberTheory.RamanujanCongruences.five_dvd_card_partition` and
`DLMF.NumberTheory.RamanujanCongruences.seven_dvd_card_partition`.

## Main results

* `partitionPowerSeries_five_dissection`: the formal five-dissection
  `(∑ p(5n + 4) Xⁿ) f(X)⁶ = 5 f(X⁵)⁵` in `ℤ⟦X⟧`.
* `hasSum_partitionFunction_seven`, `partitionPowerSeries_seven_dissection`: the analytic and the
  formal seven-dissection.
* `eleven_dvd_card_partition`: `p(11n + 6) ≡ 0 (mod 11)`, derived from
  `DLMF.NumberTheory.ramanujan_mod_eleven`.
-/

public section

namespace DLMF.NumberTheory

open DLMF.Partitions PowerSeries

/-- Ramanujan's seven-dissection: for `|q| < 1`,
`∑_{n ≥ 0} p(7n + 5) qⁿ = 7 f(q⁷)³ / f(q)⁴ + 49 q f(q⁷)⁷ / f(q)⁸`, where `f` is Euler's function
`eulerReciprocal` (Andrews–Askey–Roy, §11.7). -/
theorem hasSum_partitionFunction_seven {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (partitionFunction (7 * n + 5) : ℂ) * q ^ n)
      (7 * eulerReciprocal (q ^ 7) ^ 3 / eulerReciprocal q ^ 4 +
        49 * q * eulerReciprocal (q ^ 7) ^ 7 / eulerReciprocal q ^ 8) := by
  sorry

/-- The formal seven-dissection in `ℤ⟦X⟧`, with the denominators cleared:
`(∑ p(7n + 5) Xⁿ) f(X)⁸ = 7 f(X⁷)³ f(X)⁴ + 49 X f(X⁷)⁷`, where `f(X) = pentagonalSeries ℤ`
(Andrews–Askey–Roy, §11.7). -/
theorem partitionPowerSeries_seven_dissection :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (7 * n + 5) : ℤ))) *
        pentagonalSeries ℤ ^ 8 =
      7 * (PowerSeries.expand 7 (by decide) (pentagonalSeries ℤ)) ^ 3 * pentagonalSeries ℤ ^ 4 +
        49 * PowerSeries.X * (PowerSeries.expand 7 (by decide) (pentagonalSeries ℤ)) ^ 7 := by
  sorry

/-- Ramanujan's partition congruence `p(11n + 6) ≡ 0 (mod 11)` (Andrews–Askey–Roy, §11.7;
DLMF §27.14(v)). -/
theorem eleven_dvd_card_partition (n : ℕ) : 11 ∣ partitionFunction (11 * n + 6) :=
  ramanujan_mod_eleven n

/-- The formal five-dissection in `ℤ⟦X⟧`, with the denominators cleared:
`(∑ p(5n + 4) Xⁿ) f(X)⁶ = 5 f(X⁵)⁵`, where `f(X) = pentagonalSeries ℤ` (Andrews–Askey–Roy,
§11.7). Evaluated at `|x| < 1` it gives DLMF 27.14.15 (`hasSum_partitionFunction_five`). -/
theorem partitionPowerSeries_five_dissection :
    (PowerSeries.mk (fun n : ℕ => (partitionFunction (5 * n + 4) : ℤ))) *
      pentagonalSeries ℤ ^ 6 =
        5 * (PowerSeries.expand 5 (by decide) (pentagonalSeries ℤ)) ^ 5 := by
  sorry

end DLMF.NumberTheory
