/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# BBP series with polynomial numerators

The general integral algorithm and root-of-unity evaluation in Duverney,
*An Introduction to Hypergeometric Functions*, Chapter 8, equations
(8.79) and (8.92)–(8.95). Coefficients may be complex; the real-coefficient formulas in the
source follow by inclusion. The polylogarithm evaluation (8.98)–(8.99) is
`DLMF.Zeta.bbpSeries_eq_sum_polylog` in `DLMF.Zeta.Polylog.BBP`.
-/

public noncomputable section

open Complex Finset MeasureTheory
open scoped Real

namespace DLMF.Constants

/-- The BBP series `Σ_{k ≥ 0} a^{-k} Σ_{l=1}^{h-1} b_l / (hk + l)^n` with radix `a`, length `h`,
order `n` and complex numerator coefficients `b_l`. It converges absolutely for `|a| ≥ 2`,
`h ≥ 2`, `n ≥ 1` (`summable_bbpSeries`); outside that domain the value is Lean's totalized
`tsum` (`0` when the series does not converge). Duverney (8.79). -/
@[expose]
def bbpSeries (a : ℤ) (h n : ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, (a : ℂ) ^ (-(k : ℤ)) *
    ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n

/-- The BBP series as a `tsum` of grouped arithmetic-progression blocks. Duverney (8.79). -/
theorem bbpSeries_def (a : ℤ) (h n : ℕ) (b : ℕ → ℂ) :
    bbpSeries a h n b = ∑' k : ℕ, (a : ℂ) ^ (-(k : ℤ)) *
      ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n := rfl

/-- For `|a| ≥ 2`, `h ≥ 2` and `n ≥ 1` the grouped terms of the BBP series are summable: the
`k`-th block is `O(|a|^{-k})`. Duverney (8.79). -/
theorem summable_bbpSeries {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (hn : 1 ≤ n) (b : ℕ → ℂ) :
    Summable (fun k : ℕ => (a : ℂ) ^ (-(k : ℤ)) *
      ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n) := by
  sorry

/-- The integral representation of a BBP series: for `|a| ≥ 2`, `h ≥ 2`, `n ≥ 1`,
`S = (-1)^{n-1}/(n-1)! ∫₀¹ a (Σ_l b_l x^{l-1}) (log x)^{n-1} / (a - x^h) dx`, from
`∫₀¹ x^{m-1} (log x)^{n-1} dx = (-1)^{n-1} (n-1)!/m^n` and the geometric series in `x^h/a`.
Duverney (8.92)–(8.95). -/
theorem bbpSeries_eq_integral {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (hn : 1 ≤ n) (b : ℕ → ℂ) :
    bbpSeries a h n b = (-1 : ℂ) ^ (n - 1) / (n - 1).factorial *
      ∫ x in (0 : ℝ)..1, (a : ℂ) *
        (∑ l ∈ Icc 1 (h - 1), b l * (x : ℂ) ^ (l - 1)) *
          (Real.log x : ℂ) ^ (n - 1) / ((a : ℂ) - (x : ℂ) ^ h) := by
  sorry

end DLMF.Constants
