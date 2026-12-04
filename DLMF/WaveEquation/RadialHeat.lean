/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WaveEquation.RadialHeat.Solutions
import all DLMF.WaveEquation.RadialHeat.InitialConvergence

/-!
# Pointwise recovery for the radial heat equation

At an interior continuity point, the radial Fourier–Bessel heat sum approaches the initial
temperature as time decreases to zero.
-/

public noncomputable section

open Set Filter Complex MeasureTheory DLMF.Bessel
open scoped Topology

namespace DLMF.WaveEquation

/-- Recovery at an interior continuity point of the initial temperature,
Temme §10.3.1. -/
theorem tendsto_radialHeatSeries_initial (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt Φ r) :
    Tendsto (radialHeatSeries j Φ r) (𝓝[>] 0) (𝓝 (Φ r)) := by
  exact radialHeatSeries_tendsto_initial j hj hΦ hr hcont

end DLMF.WaveEquation
