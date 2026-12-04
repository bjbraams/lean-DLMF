/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import DLMF.WignerSymbols.SixJOrthogonality
public import DLMF.WignerSymbols.SixJValues

/-!
# Properties of the `6j` symbol

The special values, symmetries and orthogonality are reexported from the corresponding
modules. This file gives the remaining sum formulas of DLMF §34.5(vi) and the trivial
zeros of §34.10. Summations run over the indicated finite sets of half-integers and
projections, with inadmissible summands equal to zero.
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-! ## §34.5(vi) Sums -/

/-- DLMF 34.5.15: the sum rule
`∑_j (-1)^{j+j'+j''} (2j+1) {j₁ j₂ j; j₃ j₄ j'}{j₁ j₂ j; j₄ j₃ j''} = {j₁ j₄ j'; j₂ j₃ j''}`. -/
@[dlmf 34.5.E15]
theorem wigner6j_sum_rule (j₁ j₂ j₃ j₄ j' j'' : ℚ) :
    ∑ j ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (j + j' + j'') * (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₃ j₄ j' *
          wigner6j j₁ j₂ j j₄ j₃ j'' =
      wigner6j j₁ j₄ j' j₂ j₃ j'' := by
  sorry

/-- DLMF 34.5.16: the Biedenharn–Elliott sum rule
`(-1)^{j₁+j₂+j₃+j₁'+j₂'+l₁+l₂} {j₁ j₂ j₃; l₁ l₂ l₃}{j₁' j₂' j₃; l₁ l₂ l₃'}`
`= ∑_j (-1)^{l₃+l₃'+j} (2j+1) {j₁ j₁' j; j₂' j₂ j₃}{l₃ l₃' j; j₁' j₁ l₂}{l₃ l₃' j; j₂' j₂ l₁}`. -/
@[dlmf 34.5.E16]
theorem wigner6j_biedenharn_elliott (j₁ j₂ j₃ l₁ l₂ l₃ j₁' j₂' l₃' : ℚ) :
    signPow (j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ *
        wigner6j j₁' j₂' j₃ l₁ l₂ l₃' =
      ∑ j ∈ halfIntegersUpTo (j₁ + j₁'),
        signPow (l₃ + l₃' + j) * (2 * (j : ℝ) + 1) * wigner6j j₁ j₁' j j₂' j₂ j₃ *
          wigner6j l₃ l₃' j j₁' j₁ l₂ * wigner6j l₃ l₃' j j₂' j₂ l₁ := by
  sorry

/-- DLMF 34.5.17: `∑_j (2j+1) {j₁ j₂ j; j₁ j₂ j'} = (-1)^{2(j₁+j₂)}`, for `(j₁ j₂ j')` a
triad. -/
@[dlmf 34.5.E17]
theorem wigner6j_sum_17 {j₁ j₂ j' : ℚ} (h : IsTriad j₁ j₂ j') :
    ∑ j ∈ halfIntegersUpTo (j₁ + j₂), (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₁ j₂ j' =
      signPow (2 * (j₁ + j₂)) := by
  sorry

/-- DLMF 34.5.19: `∑_l {j₁ j₂ l; j₂ j₁ j} = 0` when `2μ - j` is odd, `μ = min(j₁, j₂)`. -/
@[dlmf 34.5.E19]
theorem wigner6j_sum_19 {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j) (k : ℕ)
    (hodd : 2 * min j₁ j₂ - j = 2 * k + 1) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), wigner6j j₁ j₂ l j₂ j₁ j = 0 := by
  sorry

/-- DLMF 34.5.20: `∑_l (-1)^{l+j} {j₁ j₂ l; j₁ j₂ j} = (-1)^{2μ} / (2j+1)`,
`μ = min(j₁, j₂)`, for `(j₁ j₂ j)` a triad. -/
@[dlmf 34.5.E20]
theorem wigner6j_sum_20 {j₁ j₂ j : ℚ} (h : IsTriad j₁ j₂ j) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), signPow (l + j) * wigner6j j₁ j₂ l j₁ j₂ j =
      signPow (2 * min j₁ j₂) / (2 * (j : ℝ) + 1) := by
  sorry

/-- DLMF 34.5.21: for `j₂ ≤ j₁`, `∑_l (-1)^{l+j+j₁+j₂} {j₁ j₂ l; j₂ j₁ j}`
`= (2j+1)⁻¹ ((2j₁-j)!(2j₂+j+1)! / ((2j₂-j)!(2j₁+j+1)!))^{1/2}`. -/
@[dlmf 34.5.E21]
theorem wigner6j_sum_21 {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j)
    (h : j₂ ≤ j₁) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), signPow (l + j + j₁ + j₂) * wigner6j j₁ j₂ l j₂ j₁ j =
      Real.sqrt (ratFactorial (2 * j₁ - j) * ratFactorial (2 * j₂ + j + 1) /
        (ratFactorial (2 * j₂ - j) * ratFactorial (2 * j₁ + j + 1))) / (2 * (j : ℝ) + 1) := by
  sorry

/-- DLMF 34.5.22: for `j₂ < j₁`, `∑_l (-1)^{l+j+j₁+j₂} (l(l+1))⁻¹ {j₁ j₂ l; j₂ j₁ j}`
`= (j₁(j₁+1) - j₂(j₂+1))⁻¹ ((2j₁-j)!(2j₂+j+1)! / ((2j₂-j)!(2j₁+j+1)!))^{1/2}`
(the summands have `l ≥ j₁ - j₂ > 0`). -/
@[dlmf 34.5.E22]
theorem wigner6j_sum_22 {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j)
    (h : j₂ < j₁) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (l + j + j₁ + j₂) / ((l : ℝ) * (l + 1)) * wigner6j j₁ j₂ l j₂ j₁ j =
      Real.sqrt (ratFactorial (2 * j₁ - j) * ratFactorial (2 * j₂ + j + 1) /
        (ratFactorial (2 * j₂ - j) * ratFactorial (2 * j₁ + j + 1))) /
        ((j₁ : ℝ) * (j₁ + 1) - j₂ * (j₂ + 1)) := by
  sorry

/-- DLMF 34.5.23: `(j₁ j₂ j₃; m₁ m₂ m₃){j₁ j₂ j₃; l₁ l₂ l₃}`
`= ∑_{m'} (-1)^{l₁+l₂+l₃+m₁'+m₂'+m₃'} (j₁ l₂ l₃; m₁ m₂' -m₃')(l₁ j₂ l₃; -m₁' m₂ m₃')`
`(l₁ l₂ j₃; m₁' -m₂' m₃)`, an alternative definition of the `6j` symbol. -/
@[dlmf 34.5.E23]
theorem wigner3j_mul_wigner6j (j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ =
      ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
        signPow (l₁ + l₂ + l₃ + m₁' + m₂' + m₃') * wigner3j j₁ l₂ l₃ m₁ m₂' (-m₃') *
          wigner3j l₁ j₂ l₃ (-m₁') m₂ m₃' * wigner3j l₁ l₂ j₃ m₁' (-m₂') m₃ := by
  sorry

/-! ## §34.10 Zeros -/

/-- DLMF §34.10: the `6j` symbol vanishes when one of the four triads violates the triangle
conditions (trivial zeros). -/
@[dlmf 34.10]
theorem wigner6j_eq_zero_of_not {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    (h : ¬ (IsTriad j₁ j₂ j₃ ∧ IsTriad j₁ l₂ l₃ ∧ IsTriad l₁ j₂ l₃ ∧ IsTriad l₁ l₂ j₃)) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = 0 :=
  wigner6j_of_not h

end DLMF.WignerSymbols
