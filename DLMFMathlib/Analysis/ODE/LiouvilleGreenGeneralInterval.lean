/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Data
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Exponential
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.OscillatoryKernel
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Oscillatory

/-!
# Liouville–Green estimates with minimal real regularity

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorems 2.1–3.1
and §5, pp. 193–206. Endpoints are extended real, the positive coefficient is only twice
continuously differentiable, and the perturbation may be complex. The control primitive is
fixed by its density.

## Main results

* `LiouvilleGreen.RealInterval.Data.tendsto_exponential_error_opposite`: the error of a
  dominant Liouville–Green solution has a limit at the opposite endpoint (Theorem 3.1).
-/

public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff

namespace LiouvilleGreen.RealInterval.Data

variable {a b : EReal}

/-- Let `w` solve `w'' = (u² f + g) w` on the interval and write it in the dominant
Liouville–Green form `w = f^{-1/4} exp(± u ξ) (1 + ε)`, where the sign is `+` when `left`
holds. If the error density is integrable and the phase `± ξ` tends to `+∞` at the
opposite endpoint, then `ε` has a finite limit there and `ε' / f^{1/2}` tends to zero.
No normalization of `w` is assumed: the hypothesis `hnorm` only defines `ε`, and the
recessive component of `w` is negligible at the dominant end.
Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 3.1. -/
theorem tendsto_exponential_error_opposite (D : Data a b) {u : ℝ} (hu : 0 < u)
    (left : Bool) (hF : IntegrableOn D.density (ODE.WeightedVolterra.interval a b))
    (hphase : Tendsto (fun x => if left then D.phase x else -D.phase x)
      (D.approach (if left then b else a)) atTop)
    {w ε : ℝ → ℂ} (hw : ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b))
    (hε : ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b))
    (hode : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      iteratedDeriv 2 w x = ((u ^ 2 * D.coefficient x : ℝ) + D.perturbation x) * w x)
    (hnorm : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      w x = (D.amplitude x : ℂ) *
        exp ((if left then (1 : ℂ) else -1) * u * D.phase x) * (1 + ε x)) :
    ∃ L : ℂ, Tendsto ε (D.approach (if left then b else a)) (𝓝 L) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x))
        (D.approach (if left then b else a)) (𝓝 0) := by
  sorry

end LiouvilleGreen.RealInterval.Data
