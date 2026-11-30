/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Constants.BBPFamily
public import DLMF.Zeta.Basic.Polylog

/-!
# BBP series as sums of polylogarithms

The root-of-unity evaluation of the BBP series `DLMF.Constants.bbpSeries` by polylogarithms in
Duverney, *An Introduction to Hypergeometric Functions*, Chapter 8, equations (8.98)–(8.99).
-/

public noncomputable section

open Complex Finset DLMF.Constants
open scoped Real

namespace DLMF.Zeta

/-- The polylogarithm evaluation of a BBP series: for `|a| ≥ 2`, `h ≥ 2`, `n ≥ 1` and any `ω`
with `ωʰ = a`, `S = h⁻¹ Σ_{j<h} (Σ_l b_l ω_j^l) Li_n(ω_j⁻¹)` with `ω_j = ω e^{2πij/h}`. Every
argument `ω_j⁻¹` has modulus `|a|^{-1/h} < 1`. Duverney (8.98)–(8.99). -/
theorem bbpSeries_eq_sum_polylog {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (hn : 1 ≤ n) (b : ℕ → ℂ) {ω : ℂ} (hω : ω ^ h = a) :
    bbpSeries a h n b = (h : ℂ)⁻¹ * ∑ j ∈ range h,
      (∑ l ∈ Icc 1 (h - 1), b l * (ω * exp (2 * π * I * j / h)) ^ l) *
        polylog n ((ω * exp (2 * π * I * j / h))⁻¹) := by
  sorry

end DLMF.Zeta
