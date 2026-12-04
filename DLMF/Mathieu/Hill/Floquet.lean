/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Floquet.EigenvalueData

import all DLMF.Mathieu.Hill.Interlacing.Homotopy

/-!
# Interlacing and asymptotics of the Hill eigenvalues (DLMF §28.29(iii))

The periodic and antiperiodic eigenvalues interlace in pairs. Their large-index asymptotics
describe the lengths of the instability intervals.
-/

public noncomputable section

open Set Filter Asymptotics
open scoped Topology

namespace DLMF.Mathieu

/-- **Interlacing** of the periodic and antiperiodic eigenvalues (DLMF 28.29.18):
`λ₀ < μ₁ ≤ μ₂ < λ₁ ≤ λ₂ < μ₃ ≤ μ₄ < λ₃ ≤ λ₄ < ⋯`. -/
@[dlmf 28.29.E18]
theorem hill_eigenvalue_interlacing {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (k : ℕ) :
    hillPeriodicEigenvalue Q (2 * k) < hillAntiperiodicEigenvalue Q (2 * k + 1) ∧
      hillAntiperiodicEigenvalue Q (2 * k + 1) ≤ hillAntiperiodicEigenvalue Q (2 * k + 2) ∧
      hillAntiperiodicEigenvalue Q (2 * k + 2) < hillPeriodicEigenvalue Q (2 * k + 1) ∧
      hillPeriodicEigenvalue Q (2 * k + 1) ≤ hillPeriodicEigenvalue Q (2 * k + 2) :=
  hill_interlacing_of_comparison hQ k

/-- **Asymptotics of the antiperiodic eigenvalues** (DLMF 28.29.19–28.29.20): if `Q` has a
continuous second derivative, then with `N = π⁻¹ ∫₀^π Q²`, as `m → ∞`,
`μ_{2m-1} - (2m-1)² - N/(4m)² = o(m⁻²)` and `μ_{2m} - (2m-1)² - N/(4m)² = o(m⁻²)`. -/
@[dlmf 28.29.E19, dlmf 28.29.E20]
theorem hillAntiperiodicEigenvalue_asymptotic {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hQ2 : ContDiff ℝ 2 Q) :
    (fun m : ℕ => hillAntiperiodicEigenvalue Q (2 * m - 1) - (2 * m - 1 : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) ∧
      (fun m : ℕ => hillAntiperiodicEigenvalue Q (2 * m) - (2 * m - 1 : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) := by
  sorry

/-- **Asymptotics of the periodic eigenvalues** (DLMF 28.29.21): if `Q` has a continuous
second derivative, then as `m → ∞`, `λ_{2m-1} - (2m)² - N/(4m)² = o(m⁻²)` and
`λ_{2m} - (2m)² - N/(4m)² = o(m⁻²)`. -/
@[dlmf 28.29.E21]
theorem hillPeriodicEigenvalue_asymptotic {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hQ2 : ContDiff ℝ 2 Q) :
    (fun m : ℕ => hillPeriodicEigenvalue Q (2 * m - 1) - (2 * m : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) ∧
      (fun m : ℕ => hillPeriodicEigenvalue Q (2 * m) - (2 * m : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) := by
  sorry

/-- **Instability intervals** (DLMF 28.29.22, Hochstadt): if `Q` has `k` continuous
derivatives, then `λ_{2m} - λ_{2m-1} = o(m^{-k})` and `μ_{2m} - μ_{2m-1} = o(m^{-k})` as
`m → ∞`. -/
@[dlmf 28.29.E22]
theorem hill_gap_asymptotic {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ))) {k : ℕ}
    (hQk : ContDiff ℝ k Q) :
    (fun m : ℕ => hillPeriodicEigenvalue Q (2 * m) - hillPeriodicEigenvalue Q (2 * m - 1))
        =o[atTop] (fun m : ℕ => ((m : ℝ) ^ k)⁻¹) ∧
      (fun m : ℕ => hillAntiperiodicEigenvalue Q (2 * m) -
        hillAntiperiodicEigenvalue Q (2 * m - 1)) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ k)⁻¹) := by
  sorry

end DLMF.Mathieu
