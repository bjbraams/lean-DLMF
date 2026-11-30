/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated

/-!
# Minimal solutions in Legendre degree and order recurrences

For real `z > 1` this file states the limits of the ratios of consecutive associated Legendre
functions in the order and in the degree, which identify `P^m_ν` as the minimal solution of the
order recurrence (non-integer `ν`) and `Q^μ_ν` as the minimal solution of the degree recurrence.
Source: Temme, *Special Functions* (1996), §13.3, Examples 2–3, pp. 338–339.
Positive integral order is distinguished from a terminating integral degree.
-/

public noncomputable section
open Filter Complex
open scoped Topology
namespace DLMF.Legendre

/-- For a non-integer degree `ν` and real `z > 1`,
`P^{m+1}_ν(z) / (m P^m_ν(z)) → -(z - 1)/√(z² - 1)` as the integer order `m → ∞` (Temme,
§13.3, Example 2). Integer degrees are excluded because `P^m_n = 0` for `m > n`. -/
theorem tendsto_associatedP_order_ratio_div (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedP ν (m + 1) z / associatedP ν m z / m)
      atTop (𝓝 (-(z - 1) / Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  sorry

/-- For a non-integer degree `ν` and real `z > 1`,
`Q^{m+1}_ν(z) / (m Q^m_ν(z)) → -(z + 1)/√(z² - 1)` as the integer order `m → ∞` (Temme,
§13.3, Example 2). -/
theorem tendsto_associatedQ_order_ratio_div (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedQ ν (m + 1) z / associatedQ ν m z / m)
      atTop (𝓝 (-(z + 1) / Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  sorry

/-- For a non-integer degree `ν` and real `z > 1`, `P^m_ν(z) / Q^m_ν(z) → 0` as the integer
order `m → ∞`: the first kind is the minimal solution of the order recurrence (Temme, §13.3,
Example 2). -/
theorem tendsto_associatedP_div_associatedQ_order (ν : ℂ)
    (hν : ∀ n : ℤ, ν ≠ n) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedP ν m z / associatedQ ν m z) atTop (𝓝 0) := by
  sorry

/-- For complex `ν`, `μ` and real `z > 1`, `P^μ_{n+ν+1}(z) / P^μ_{n+ν}(z) → z + √(z² - 1)` as
`n → ∞` (Temme, §13.3, Example 3). -/
theorem tendsto_associatedP_degree_ratio (ν μ : ℂ) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun n : ℕ => associatedP (n + ν + 1) μ z / associatedP (n + ν) μ z)
      atTop (𝓝 (z + Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  sorry

/-- For complex `ν`, `μ` and real `z > 1`, `Q^μ_{n+ν+1}(z) / Q^μ_{n+ν}(z) → z - √(z² - 1)` as
`n → ∞` (Temme, §13.3, Example 3). Finitely many exceptional degrees, where `Q^μ_{n+ν}` uses
Lean's value `Γ = 0`, do not affect the limit. -/
theorem tendsto_associatedQ_degree_ratio (ν μ : ℂ) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun n : ℕ => associatedQ (n + ν + 1) μ z / associatedQ (n + ν) μ z)
      atTop (𝓝 (z - Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  sorry

/-- For complex `ν`, `μ` and real `z > 1`, `Q^μ_{n+ν}(z) / P^μ_{n+ν}(z) → 0` as `n → ∞`: the
second kind is the minimal solution of the degree recurrence (Temme, §13.3, Example 3). -/
theorem tendsto_associatedQ_div_associatedP_degree (ν μ : ℂ)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun n : ℕ => associatedQ (n + ν) μ z / associatedP (n + ν) μ z)
      atTop (𝓝 0) := by
  sorry

end DLMF.Legendre
