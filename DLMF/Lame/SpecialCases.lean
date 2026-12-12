/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import DLMF.Lame.Basic.SpectralData
public import DLMF.Lame.Basic.Properties
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import all DLMF.Lame.AsMathieu.MathieuIdentification
import DLMF.Elliptic.Complete
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMF.Elliptic.Basic.Jacobi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lamé functions: special cases and limiting forms (DLMF §29.5)

The limits of the eigenvalues and Lamé functions as `k → 1⁻`, and the Mathieu limits as `k → 0⁺`,
`ν → ∞` with `k²ν(ν+1) = 4θ` (DLMF §29.5). The values at `k = 0` (DLMF 29.5.1–29.5.3) are in
`DLMF.Lame.Basic.Properties`.

## Main results

* `Real.tendsto_lameA_one`, `Real.tendsto_lameB_one`: the eigenvalue limits DLMF 29.5.4.
* `Real.tendsto_lameEc_div_one`, `Real.tendsto_lameEs_div_one`,
  `Real.tendsto_lameEc_div_deriv_one`, `Real.tendsto_lameEs_div_deriv_one`: the limits
  DLMF 29.5.5–29.5.6 of normalized Lamé functions.
* `Real.tendsto_lameEc_mathieuCe`, `Real.tendsto_lameEs_mathieuSe`: the Mathieu limits
  DLMF 29.5.7.

## Implementation notes

In 29.5.5–29.5.6 the Gauss function `F` is Mathlib's `ordinaryHypergeometric`; the series
converges since `tanh² x < 1`. The Mathieu functions `ce_m`, `se_m` are those of
`DLMF.Mathieu.Basic`.
-/

public section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set
open scoped Real Topology

noncomputable section

namespace DLMF.Lame

/-- 29.5.4: `lim_{k→1⁻} a^m_ν(k²) = ν(ν+1) - μ²` with `μ = max(ν - m, 0)`. Admitted. -/
@[dlmf 29.5.E4]
theorem Real.tendsto_lameA_one {ν : ℝ} (hν : -1 / 2 ≤ ν) (m : ℕ) :
    Tendsto (fun k => Real.lameA ν m k) (𝓝[<] 1) (𝓝 (ν * (ν + 1) - max (ν - m) 0 ^ 2)) := by
  sorry

/-- 29.5.4: `lim_{k→1⁻} b^{m+1}_ν(k²) = ν(ν+1) - μ²` with `μ = max(ν - m, 0)`. Admitted. -/
@[dlmf 29.5.E4]
theorem Real.tendsto_lameB_one {ν : ℝ} (hν : -1 / 2 ≤ ν) (m : ℕ) :
    Tendsto (fun k => Real.lameB ν (m + 1) k) (𝓝[<] 1)
      (𝓝 (ν * (ν + 1) - max (ν - m) 0 ^ 2)) := by
  sorry

/-- 29.5.5, `Ec`: for even `m`,
`lim_{k→1⁻} Ec^m_ν(x, k²)/Ec^m_ν(0, k²) = (cosh x)^{-μ} F(½μ - ½ν, ½μ + ½ν + ½; ½; tanh² x)`,
`μ = max(ν - m, 0)`, real `x`. Admitted. -/
@[dlmf 29.5.E5]
theorem Real.tendsto_lameEc_div_one {ν : ℝ} (hν : -1 / 2 ≤ ν) {m : ℕ} (hm : Even m) (x : ℝ) :
    Tendsto (fun k => Real.lameEc ν m x k / Real.lameEc ν m 0 k) (𝓝[<] 1)
      (𝓝 (Real.cosh x ^ (-max (ν - m) 0) *
        ordinaryHypergeometric (max (ν - m) 0 / 2 - ν / 2) (max (ν - m) 0 / 2 + ν / 2 + 1 / 2)
          (1 / 2 : ℝ) (Real.tanh x ^ 2))) := by
  sorry

/-- 29.5.5, `Es`: for even `m`, `lim_{k→1⁻} Es^{m+1}_ν(x, k²)/Es^{m+1}_ν(0, k²)` is the same
limit as in `Real.tendsto_lameEc_div_one`. Admitted. -/
@[dlmf 29.5.E5]
theorem Real.tendsto_lameEs_div_one {ν : ℝ} (hν : -1 / 2 ≤ ν) {m : ℕ} (hm : Even m) (x : ℝ) :
    Tendsto (fun k => Real.lameEs ν (m + 1) x k / Real.lameEs ν (m + 1) 0 k) (𝓝[<] 1)
      (𝓝 (Real.cosh x ^ (-max (ν - m) 0) *
        ordinaryHypergeometric (max (ν - m) 0 / 2 - ν / 2) (max (ν - m) 0 / 2 + ν / 2 + 1 / 2)
          (1 / 2 : ℝ) (Real.tanh x ^ 2))) := by
  sorry

/-- 29.5.6, `Ec`: for odd `m`, `lim_{k→1⁻} Ec^m_ν(x, k²)/(dEc^m_ν/dz)(0, k²) =
tanh x (cosh x)^{-μ} F(½μ - ½ν + ½, ½μ + ½ν + 1; 3/2; tanh² x)`, `μ = max(ν - m, 0)`.
Admitted. -/
@[dlmf 29.5.E6]
theorem Real.tendsto_lameEc_div_deriv_one {ν : ℝ} (hν : -1 / 2 ≤ ν) {m : ℕ} (hm : Odd m)
    (x : ℝ) :
    Tendsto (fun k => Real.lameEc ν m x k / deriv (fun z => Real.lameEc ν m z k) 0) (𝓝[<] 1)
      (𝓝 (Real.tanh x * Real.cosh x ^ (-max (ν - m) 0) *
        ordinaryHypergeometric (max (ν - m) 0 / 2 - ν / 2 + 1 / 2) (max (ν - m) 0 / 2 + ν / 2 + 1)
          (3 / 2 : ℝ) (Real.tanh x ^ 2))) := by
  sorry

/-- 29.5.6, `Es`: for odd `m`, `lim_{k→1⁻} Es^{m+1}_ν(x, k²)/(dEs^{m+1}_ν/dz)(0, k²)` is the
same limit as in `Real.tendsto_lameEc_div_deriv_one`. Admitted. -/
@[dlmf 29.5.E6]
theorem Real.tendsto_lameEs_div_deriv_one {ν : ℝ} (hν : -1 / 2 ≤ ν) {m : ℕ} (hm : Odd m)
    (x : ℝ) :
    Tendsto (fun k => Real.lameEs ν (m + 1) x k / deriv (fun z => Real.lameEs ν (m + 1) z k) 0)
      (𝓝[<] 1)
      (𝓝 (Real.tanh x * Real.cosh x ^ (-max (ν - m) 0) *
        ordinaryHypergeometric (max (ν - m) 0 / 2 - ν / 2 + 1 / 2) (max (ν - m) 0 / 2 + ν / 2 + 1)
          (3 / 2 : ℝ) (Real.tanh x ^ 2))) := by
  sorry

/-- 29.5.7, `Ec`: if `k → 0⁺` and `ν → ∞` with `k²ν(ν+1) = 4θ` (`θ > 0`), then
`Ec^m_ν(x, k²) → ce_m(π/2 - x, θ)` (Mathieu function, §28.2(vi)), real `x`. Stated along
sequences `(νⱼ, kⱼ)`. -/
@[dlmf 29.5.E7]
theorem Real.tendsto_lameEc_mathieuCe {θ : ℝ} (_hθ : 0 < θ) (m : ℕ) (x : ℝ) {ν k : ℕ → ℝ}
    (_hν : Tendsto ν atTop atTop) (hk : Tendsto k atTop (𝓝[>] 0))
    (hνk : ∀ j, k j ^ 2 * (ν j * (ν j + 1)) = 4 * θ) :
    Tendsto (fun j => (Real.lameEc (ν j) m x (k j) : ℂ)) atTop
      (𝓝 (DLMF.Mathieu.mathieuCe m (π / 2 - x) θ)) := by
  exact tendsto_lameEc_mathieuCe_of_scaling m x hk hνk

/-- 29.5.7, `Es`: under the same limit, `Es^m_ν(x, k²) → se_m(π/2 - x, θ)`, `m ≥ 1`. -/
@[dlmf 29.5.E7]
theorem Real.tendsto_lameEs_mathieuSe {θ : ℝ} (_hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ)
    {ν k : ℕ → ℝ} (_hν : Tendsto ν atTop atTop) (hk : Tendsto k atTop (𝓝[>] 0))
    (hνk : ∀ j, k j ^ 2 * (ν j * (ν j + 1)) = 4 * θ) :
    Tendsto (fun j => (Real.lameEs (ν j) m x (k j) : ℂ)) atTop
      (𝓝 (DLMF.Mathieu.mathieuSe m (π / 2 - x) θ)) := by
  exact tendsto_lameEs_mathieuSe_of_scaling hm x hk hνk

end DLMF.Lame
