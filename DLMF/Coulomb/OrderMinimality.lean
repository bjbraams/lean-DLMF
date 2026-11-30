/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.Functions

/-!
# Coulomb waves as minimal solutions of the order recurrence

Temme, *Special Functions* (1996), Chapter 13, §13.3, Example 4, pp. 339–340: for fixed `η` and
`ρ > 0`, the ratios of consecutive orders of the regular and irregular Coulomb functions of
DLMF §33.2, as the order `n → ∞`. They show that `F_n` is the minimal solution of the
three-term recurrence in the order, so backward recursion is the stable direction for `F_n`.

## Main results

* `tendsto_order_mul_coulombF_ratio`: `n F_{n+1}/F_n → ρ/2`.
* `tendsto_coulombG_order_ratio_div`: `G_{n+1}/(n G_n) → 2/ρ`.
* `tendsto_coulombF_div_coulombG_order`: `F_n/G_n → 0`.
-/

public noncomputable section
open Filter Asymptotics
open scoped Topology Nat Real
namespace DLMF.Coulomb

open DLMF.Confluent

/-- For `ρ > 0`, `n F_{n+1}(η, ρ)/F_n(η, ρ) → ρ/2` as `n → ∞` (Temme §13.3, Example 4,
pp. 339–340). -/
theorem tendsto_order_mul_coulombF_ratio (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => (n : ℝ) * coulombF (n + 1) η ρ / coulombF n η ρ)
      atTop (𝓝 (ρ / 2)) := by
  sorry

/-- For `ρ > 0`, `G_{n+1}(η, ρ)/(n G_n(η, ρ)) → 2/ρ` as `n → ∞` (Temme §13.3, Example 4,
pp. 339–340). -/
theorem tendsto_coulombG_order_ratio_div (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => coulombG (n + 1) η ρ / coulombG n η ρ / n)
      atTop (𝓝 (2 / ρ)) := by
  sorry

/-- For `ρ > 0`, `F_n(η, ρ)/G_n(η, ρ) → 0` as `n → ∞`: the regular functions are the minimal
solution of the recurrence in the order (Temme §13.3, Example 4, pp. 339–340). -/
theorem tendsto_coulombF_div_coulombG_order (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => coulombF n η ρ / coulombG n η ρ) atTop (𝓝 0) := by
  sorry

end DLMF.Coulomb
