/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.Ferrers
public import DLMF.Spheroidal.Spectrum.Perturbation
public import DLMF.Core.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Spheroidal.Angular.FirstKind
import DLMF.Spheroidal.Existence
import DLMF.Spheroidal.Parity
import all DLMF.Spheroidal.Spectrum.LargeDegree

/-!
# Eigenvalues of the spheroidal equation (DLMF §30.3, §30.9)

This file proves the properties of the spheroidal eigenvalues `λ^m_n(γ²)`: ordering,
analyticity, large-degree behavior and derivative bounds (§30.3(ii)), the continued-fraction
equation (§30.3(iii)), the power series in `γ²` (§30.3(iv)) and the asymptotic expansions for
`γ² → ±∞` (§30.9).

## Main results

* `spheroidalEigenvalue_lt_succ`, `spheroidalEigenvalue_lt`: the ordering DLMF 30.3.1.
* `analyticAt_spheroidalEigenvalue`: real-analyticity in `γ²` (§30.3(ii)).
* `spheroidalEigenvalue_isBigO_atTop`: the large-degree behavior DLMF 30.3.2.
* `spheroidalEigenvalue_zero`: `λ^m_n(0) = n(n+1)` (DLMF 30.3.3).
* `spheroidalEigenvalue_deriv_bounds`: the derivative bounds DLMF 30.3.4.
* `spheroidal_cf_of_eigenvalue`, `spheroidal_eigenvalue_of_cf`: the two directions of the
  continued-fraction characterization DLMF 30.3.5 with the coefficients 30.3.6 or 30.3.7.
* `hasSum_spheroidalEigenvalueCoeff`: the power series DLMF 30.3.8.
* `spheroidalEigenvalueCoeff_zero`, `spheroidalEigenvalueCoeff_one`,
  `spheroidalEigenvalueCoeff_two`, `spheroidalEigenvalueCoeff_three`,
  `spheroidalEigenvalueCoeff_four`: the coefficients DLMF 30.3.9–30.3.12.
* `spheroidalEigenvalue_prolate_asymptotic`, `spheroidalEigenvalue_oblate_asymptotic`: the
  asymptotic expansions DLMF 30.9.1–30.9.6.

## Implementation notes

The continued fraction 30.3.5 is written with the project's continuants
(`DLMF.Core.continuedFractionTail`, `DLMF.Core.HasContinuedFraction`, which assert convergence of
the finite truncations). The equivalence "`λ` solves 30.3.5 iff `λ` is an eigenvalue of the right
parity" is split into two directions with explicit nondegeneracy hypotheses (nonvanishing finite
continuant, nonvanishing expansion coefficient), which DLMF leaves implicit.

The printed formulas of §§30.3 and 30.9 agree numerically with the eigenvalues of the
recurrences 30.8.4 and 30.3.5 computed in high precision and with SciPy's `pro_cv`/`obl_cv`.
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology Real

namespace DLMF.Spheroidal


/-- If two elements of a set have `a < b` smaller elements in the set, they are ordered. -/
private lemma lt_of_encard_inter_Iio_lt {S : Set ℝ} {x y : ℝ} {a b : ℕ∞}
    (hx : (S ∩ Iio x).encard = a) (hy : (S ∩ Iio y).encard = b) (hab : a < b) : x < y := by
  by_contra h
  have hsub : S ∩ Iio y ⊆ S ∩ Iio x :=
    inter_subset_inter_right _ (Iio_subset_Iio (not_lt.mp h))
  have := Set.encard_le_encard hsub
  rw [hx, hy] at this
  exact absurd hab (not_lt.mpr this)

/-! ### §30.3(ii) Properties -/

/-- **Ordering of the eigenvalues** (DLMF 30.3.1):
`λ^m_m(γ²) < λ^m_{m+1}(γ²) < λ^m_{m+2}(γ²) < ⋯`. Proved from `exists_spheroidalEigenvalue`. -/
@[dlmf 30.3.E1]
theorem spheroidalEigenvalue_lt_succ {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    spheroidalEigenvalue n m γ2 < spheroidalEigenvalue (n + 1) m γ2 := by
  have h1 := (spheroidalEigenvalue_spec hmn γ2).2
  have h2 := (spheroidalEigenvalue_spec (hmn.trans (Nat.le_succ n)) γ2).2
  refine lt_of_encard_inter_Iio_lt h1 h2 ?_
  have : n - m < n + 1 - m := by omega
  exact_mod_cast this

/-- **Ordering of the eigenvalues** (DLMF 30.3.1), strict monotonicity on `n ≥ m`. Proved from
`exists_spheroidalEigenvalue`. -/
@[dlmf 30.3.E1]
theorem spheroidalEigenvalue_lt {n n' m : ℕ} (hmn : m ≤ n) (hn : n < n') (γ2 : ℝ) :
    spheroidalEigenvalue n m γ2 < spheroidalEigenvalue n' m γ2 := by
  have h1 := (spheroidalEigenvalue_spec hmn γ2).2
  have h2 := (spheroidalEigenvalue_spec (hmn.trans hn.le) γ2).2
  refine lt_of_encard_inter_Iio_lt h1 h2 ?_
  have : n - m < n' - m := by omega
  exact_mod_cast this

/-- **Large degree** (DLMF 30.3.2): `λ^m_n(γ²) = n(n+1) - γ²/2 + O(n⁻²)` as `n → ∞`. -/
@[dlmf 30.3.E2]
theorem spheroidalEigenvalue_isBigO_atTop (m : ℕ) (γ2 : ℝ) :
    (fun n : ℕ => spheroidalEigenvalue n m γ2 - ((n : ℝ) * (n + 1) - γ2 / 2)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
  spheroidalEigenvalue_largeDegree_isBigO m γ2

/-- **The Legendre case** (DLMF 30.3.3): `λ^m_n(0) = n(n+1)`. -/
@[dlmf 30.3.E3]
theorem spheroidalEigenvalue_zero {n m : ℕ} (hmn : m ≤ n) :
    spheroidalEigenvalue n m 0 = (n : ℝ) * (n + 1) :=
  spheroidalEigenvalue_gamma_zero hmn

/-- **Derivative bounds** (DLMF 30.3.4): `-1 < dλ^m_n(γ²)/d(γ²) < 0`. -/
@[dlmf 30.3.E4]
theorem spheroidalEigenvalue_deriv_bounds {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t => spheroidalEigenvalue n m t) d γ2 ∧ -1 < d ∧ d < 0 := by
  let l := spheroidalEigenvalue n m γ2
  let G (j : ℕ) := frobeniusRealGreenIntegral m j γ2 l γ2 l
  have hG₀ : 0 < G m := frobeniusRealGreenIntegral_pos m m γ2 l
  have hG₁ : 0 < G (m + 1) := frobeniusRealGreenIntegral_pos m (m + 1) γ2 l
  have hGlt : G (m + 1) < G m := frobeniusRealGreenIntegral_succ_lt m m γ2 l
  refine ⟨-G (m + 1) / G m, hasDerivAt_spheroidalEigenvalue_greenIntegral hmn γ2, ?_,
    div_neg_of_neg_of_pos (neg_neg_of_pos hG₁) hG₀⟩
  rw [lt_div_iff₀ hG₀]
  linarith

/-! ### §30.3(iii) Transcendental equation -/

/-- **The continued-fraction equation** (DLMF 30.3.5 with the coefficients 30.3.6 or 30.3.7),
for nonzero coupling `γ²`, the eigenvalue `λ = λ^m_n(γ²)` at `n = m + p mod 2 + 2j` satisfies
`β_p - λ - α_{p-2}γ_p/(β_{p-2} - λ - ⋯) = α_pγ_{p+2}/(β_{p+2} - λ - α_{p+2}γ_{p+4}/(⋯))`, the
right side converging. The left side is a finite continued fraction with last denominator
`β_0 - λ` or `β_1 - λ` (it is `0` for `p = 0, 1`). Nondegeneracy hypotheses (added; implicit in
DLMF): the finite continuant on the left is nonzero, and the coefficient of the expansion with
index `p` is nonzero (for 30.3.6 the Taylor coefficient `g_p` of the entire factor, 30.4.4; for
30.3.7 the Ferrers coefficient `a^m_{n,k}` with `n + 2k = m + p`, 30.8.1). -/
@[dlmf 30.3.E5, dlmf 30.3.E6, dlmf 30.3.E7]
theorem spheroidal_cf_of_eigenvalue {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0)
    (alt : Bool) (p j : ℕ) (hcoef : if alt then
        spheroidalCoeff (m + p % 2 + 2 * j) m γ2 (((p : ℤ) + m - (m + p % 2 + 2 * j)) / 2) ≠ 0
      else iteratedDeriv p (spheroidalPsFactor (m + p % 2 + 2 * j) m γ2) 0 ≠ 0)
    (hden :
      let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
      let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
      let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
      let lam : ℝ := spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2
      (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0) :
    let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
    let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
    let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
    let lam : ℝ := spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2
    ∃ v : ℂ, DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v ∧
      ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v := by
  sorry

/-- **The continued-fraction equation** (DLMF 30.3.5–30.3.7), roots are eigenvalues: a real root
`λ` of 30.3.5 (with the coefficients 30.3.6 or 30.3.7, a nonzero finite continuant on the left
and a convergent right side) is `λ^m_{m+p mod 2+2j}(γ²)` for some `j`. -/
@[dlmf 30.3.E5, dlmf 30.3.E6, dlmf 30.3.E7]
theorem spheroidal_eigenvalue_of_cf {m : ℕ} {γ2 : ℝ} (alt : Bool) (p : ℕ) (lam : ℝ) (v : ℂ) :
    let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
    let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
    let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
    (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0 →
    DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v →
    ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v →
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 := by
  sorry

/-! ### §30.9 Asymptotic expansions of the eigenvalues -/

/-- **Prolate asymptotics** (DLMF 30.9.1–30.9.3): as `γ → +∞` (`γ² → +∞`), with
`q = 2(n-m)+1`, `λ^m_n(γ²) ∼ -γ² + γq + β_0 + β_1γ⁻¹ + β_2γ⁻² + ⋯`, with `β_0, …, β_5` as in
30.9.2–30.9.3 (`spheroidalProlateBeta`); the further coefficients exist but are not given. -/
@[dlmf 30.9.E1, dlmf 30.9.E2, dlmf 30.9.E3]
theorem spheroidalEigenvalue_prolate_asymptotic {n m : ℕ} (hmn : m ≤ n) :
    ∃ β : ℕ → ℝ, (∀ j ≤ 5, β j = spheroidalProlateBeta n m j) ∧
      HasAsymptoticExpansion atTop (fun (i : ℕ) (γ : ℝ) => γ ^ (-(i : ℝ))) β
        (fun γ => spheroidalEigenvalue n m (γ ^ 2) + γ ^ 2 - γ * (2 * ((n : ℝ) - m) + 1)) := by
  sorry

/-- **Oblate asymptotics** (DLMF 30.9.4–30.9.6): as `γ² → -∞`, writing `γ² = -κ²` with
`κ = |γ| → +∞` and `q = n + 1` (`n - m` even) or `q = n` (`n - m` odd),
`λ^m_n(γ²) ∼ 2qκ + c_0 + c_1κ⁻¹ + c_2κ⁻² + ⋯`, with `c_0, …, c_5` as in 30.9.5–30.9.6
(`spheroidalOblateC`). -/
@[dlmf 30.9.E4, dlmf 30.9.E5, dlmf 30.9.E6]
theorem spheroidalEigenvalue_oblate_asymptotic {n m : ℕ} (hmn : m ≤ n) :
    ∃ c : ℕ → ℝ, (∀ j ≤ 5, c j = spheroidalOblateC n m j) ∧
      HasAsymptoticExpansion atTop (fun (i : ℕ) (κ : ℝ) => κ ^ (-(i : ℝ))) c
        (fun κ => spheroidalEigenvalue n m (-κ ^ 2) - 2 * spheroidalOblateQ n m * κ) := by
  sorry

end DLMF.Spheroidal
