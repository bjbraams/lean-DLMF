/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Bernoulli

/-!
# Continued fraction for Binet's function (DLMF §5.10)

Stieltjes's continued fraction for Binet's function
`J(z) = ln Γ(z) - ((z - 1/2) ln z - z + (1/2) ln 2π)` (DLMF 5.10.1):
`J(z) = a₀/(z + a₁/(z + a₂/(z + ⋯)))` for `Re z > 0`.

The asymptotic series `J(z) ∼ ∑_{k ≥ 0} (-1)^k μ_k z^{-2k-1}` has the Stieltjes moments
`μ_k = |B_{2k+2}| / ((2k+2)(2k+1))`. With `x = z⁻²` the continued fraction is the S-fraction
`a₀/(1 + a₁x/(1 + a₂x/(1 + ⋯)))` of `∑ (-1)^k μ_k x^k`, so its partial numerators are the
classical ratios of Hankel determinants `H_n^{(k)} = det (μ_{i+j+k})_{0 ≤ i,j < n}`:
`a₀ = μ₀`, `a_{2m-1} = H_m^{(1)} H_{m-1}^{(0)} / (H_m^{(0)} H_{m-1}^{(1)})` and
`a_{2m} = H_{m+1}^{(0)} H_{m-1}^{(1)} / (H_m^{(0)} H_m^{(1)})`. DLMF prints `a₀, …, a₆`:
`1/12, 1/30, 53/210, 195/371, 22999/22737, 29944523/19733142, 109535241009/48264275462`.

## Main definitions

* `binetMoment`: the Stieltjes moments `μ_k`.
* `binetHankelDet`: the Hankel determinants `H_n^{(k)}` of the moments.
* `logGammaContFractCoeff`: the partial numerators `a_k` of DLMF 5.10.1.
* `logGammaContinuedFraction`: the continued fraction `a₀/(z + a₁/(z + ⋯))` of DLMF 5.10.1.
* `logGammaBinet`: Binet's function on the positive real axis, the left side of DLMF 5.10.1.

## Main results

* `logGammaContFractCoeff_zero`, `logGammaContFractCoeff_one`: `a₀ = 1/12`, `a₁ = 1/30`.
* `logGammaContFractCoeff_printed`: the printed values `a₂, …, a₆`.
* `tendsto_convs_logGammaContinuedFraction`: convergence to Binet's function for `x > 0`.
-/

public section

open Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Gamma

/-- The Stieltjes moments `μ_k = |B_{2k+2}| / ((2k+2)(2k+1))` of Binet's function: its
asymptotic expansion is `∑_{k ≥ 0} (-1)^k μ_k z^{-2k-1}` (DLMF 5.11.1). -/
@[expose]
def binetMoment (k : ℕ) : ℚ :=
  |bernoulli (2 * k + 2)| / ((2 * k + 2) * (2 * k + 1))

/-- The Hankel determinant `H_n^{(k)} = det (μ_{i+j+k})_{0 ≤ i,j < n}` of the moments
`binetMoment`; `H_0^{(k)} = 1`. -/
@[expose]
def binetHankelDet (n k : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin n => binetMoment (i + j + k)).det

/-- The partial numerators `a_j` of Stieltjes's continued fraction DLMF 5.10.1 for Binet's
function: `a₀ = μ₀`, `a_{2m-1} = H_m^{(1)} H_{m-1}^{(0)} / (H_m^{(0)} H_{m-1}^{(1)})` and
`a_{2m} = H_{m+1}^{(0)} H_{m-1}^{(1)} / (H_m^{(0)} H_m^{(1)})` for `m ≥ 1`, where `μ_k` are the
moments `binetMoment` and `H_n^{(k)}` the Hankel determinants `binetHankelDet`. -/
@[expose,
  dlmf 5.10.E1]
def logGammaContFractCoeff (j : ℕ) : ℂ :=
  if j = 0 then (binetMoment 0 : ℂ)
  else if Odd j then
    ((binetHankelDet ((j + 1) / 2) 1 * binetHankelDet ((j + 1) / 2 - 1) 0 /
      (binetHankelDet ((j + 1) / 2) 0 * binetHankelDet ((j + 1) / 2 - 1) 1) : ℚ) : ℂ)
  else
    ((binetHankelDet (j / 2 + 1) 0 * binetHankelDet (j / 2 - 1) 1 /
      (binetHankelDet (j / 2) 0 * binetHankelDet (j / 2) 1) : ℚ) : ℂ)

/-- The generalized continued fraction `0 + a₀/(z + a₁/(z + ⋯))` with the coefficients
`logGammaContFractCoeff` of DLMF 5.10.1 (Stieltjes's continued fraction for Binet's function). -/
@[expose,
  dlmf 5.10.E1]
def logGammaContinuedFraction (z : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.ofStream fun k => ⟨logGammaContFractCoeff k, z⟩

/-- Binet's function `ln Γ(x) - ((x - 1/2) ln x - x + (1/2) ln 2π)` on the real axis, the left
side of DLMF 5.10.1; it is meaningful for `x > 0`. -/
@[expose,
  dlmf 5.10.E1]
def logGammaBinet (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x) + x - (x - 1 / 2) * Real.log x - (1 / 2) * Real.log (2 * π)

/-- Unfolding lemma for `binetMoment`. -/
theorem binetMoment_def (k : ℕ) :
    binetMoment k = |bernoulli (2 * k + 2)| / ((2 * k + 2) * (2 * k + 1)) :=
  rfl

/-- Unfolding lemma for `binetHankelDet`. -/
theorem binetHankelDet_def (n k : ℕ) :
    binetHankelDet n k = (Matrix.of fun i j : Fin n => binetMoment (i + j + k)).det :=
  rfl

/-- The empty Hankel determinant is `1`. -/
@[simp]
theorem binetHankelDet_zero (k : ℕ) : binetHankelDet 0 k = 1 := by
  simp [binetHankelDet]

/-- The `1 × 1` Hankel determinant `H_1^{(k)}` is the moment `μ_k`. -/
@[simp]
theorem binetHankelDet_one (k : ℕ) : binetHankelDet 1 k = binetMoment k := by
  simp [binetHankelDet]

/-- The first moment: `μ₀ = |B₂|/2 = 1/12`. -/
theorem binetMoment_zero : binetMoment 0 = 1 / 12 := by
  rw [binetMoment, bernoulli_two]
  norm_num

/-- The second moment: `μ₁ = |B₄|/12 = 1/360`. -/
theorem binetMoment_one : binetMoment 1 = 1 / 360 := by
  rw [binetMoment, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  norm_num

/-- Unfolding lemma for `logGammaContFractCoeff`. -/
theorem logGammaContFractCoeff_def (j : ℕ) :
    logGammaContFractCoeff j =
      if j = 0 then (binetMoment 0 : ℂ)
      else if Odd j then
        ((binetHankelDet ((j + 1) / 2) 1 * binetHankelDet ((j + 1) / 2 - 1) 0 /
          (binetHankelDet ((j + 1) / 2) 0 * binetHankelDet ((j + 1) / 2 - 1) 1) : ℚ) : ℂ)
      else
        ((binetHankelDet (j / 2 + 1) 0 * binetHankelDet (j / 2 - 1) 1 /
          (binetHankelDet (j / 2) 0 * binetHankelDet (j / 2) 1) : ℚ) : ℂ) :=
  rfl

/-- `a₀ = 1/12` in DLMF 5.10.1. -/
@[dlmf 5.10.E1]
theorem logGammaContFractCoeff_zero : logGammaContFractCoeff 0 = 1 / 12 := by
  simp [logGammaContFractCoeff, binetMoment_zero]

/-- `a₁ = μ₁/μ₀ = 1/30` in DLMF 5.10.1. -/
@[dlmf 5.10.E1]
theorem logGammaContFractCoeff_one : logGammaContFractCoeff 1 = 1 / 30 := by
  simp only [logGammaContFractCoeff, one_ne_zero, ite_false, odd_one, ite_true]
  norm_num [binetMoment_zero, binetMoment_one]

set_option maxHeartbeats 1500000 in
/-- The partial numerators `a₂, …, a₆` of DLMF 5.10.1 as printed there:
`53/210, 195/371, 22999/22737, 29944523/19733142, 109535241009/48264275462`. -/
@[dlmf 5.10.E1]
theorem logGammaContFractCoeff_printed :
    logGammaContFractCoeff 2 = 53 / 210 ∧ logGammaContFractCoeff 3 = 195 / 371 ∧
      logGammaContFractCoeff 4 = 22999 / 22737 ∧
      logGammaContFractCoeff 5 = 29944523 / 19733142 ∧
      logGammaContFractCoeff 6 = 109535241009 / 48264275462 := by
  have μ₂ : binetMoment 2 = 1 / 1260 := by decide +kernel
  have μ₃ : binetMoment 3 = 1 / 1680 := by decide +kernel
  have μ₄ : binetMoment 4 = 1 / 1188 := by decide +kernel
  have μ₅ : binetMoment 5 = 691 / 360360 := by decide +kernel
  have μ₆ : binetMoment 6 = 1 / 156 := by decide +kernel
  have H₂₀ : binetHankelDet 2 0 = 53 / 907200 := by
    norm_num [binetHankelDet, Matrix.det_fin_two, binetMoment_zero, binetMoment_one, μ₂]
  have H₂₁ : binetHankelDet 2 1 = 13 / 12700800 := by
    norm_num [binetHankelDet, Matrix.det_fin_two, binetMoment_one, μ₂, μ₃]
  have H₃₀ : binetHankelDet 3 0 = 22999 / 1056198528000 := by
    norm_num [binetHankelDet, Matrix.det_fin_three, binetMoment_zero, binetMoment_one, μ₂, μ₃, μ₄]
  have H₃₁ : binetHankelDet 3 1 = 80713 / 139418205696000 := by
    norm_num [binetHankelDet, Matrix.det_fin_three, binetMoment_one, μ₂, μ₃, μ₄, μ₅]
  have H₄₀ : binetHankelDet 4 0 = 36511747003 / 1306259359719874560000 := by
    unfold binetHankelDet
    rw [Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.val_succ,
      show (1 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
      show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
      show (3 : Fin 4).succAbove (2 : Fin 3) = 2 by decide,
      binetMoment_zero, binetMoment_one, μ₂, μ₃, μ₄, μ₅, μ₆]
  norm_num [logGammaContFractCoeff, Nat.odd_iff, binetMoment_zero, binetMoment_one, μ₂,
    H₂₀, H₂₁, H₃₀, H₃₁, H₄₀]

/-- Stieltjes's continued fraction DLMF 5.10.1 on the positive real axis: for `x > 0` the
convergents of `a₀/(x + a₁/(x + ⋯))` tend to Binet's function `logGammaBinet x`. Weaker than
DLMF, which states the expansion for complex `z` with `Re z > 0`. -/
@[dlmf 5.10.E1 "weaker than DLMF: real x > 0 only"]
theorem tendsto_convs_logGammaContinuedFraction {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (logGammaContinuedFraction x).convs n) atTop
      (𝓝 (logGammaBinet x : ℂ)) := by
  sorry

end DLMF.Gamma
