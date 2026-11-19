/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.GeneralWeightedVolterra
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Data
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Exponential
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.OscillatoryKernel
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Oscillatory
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Liouville–Green estimates with minimal real regularity

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorems 2.1–3.1
and §5, pp. 193–206, synopsis O-6.02–O-6.07. Endpoints are extended real,
the positive coefficient is only twice continuously differentiable, and the
perturbation may be complex. The control primitive is fixed by its actual density.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff

namespace LiouvilleGreen.RealInterval.Data

variable {a b : EReal}

/-- Finite total error variation gives the opposite-end dominant error limit and the
vanishing normalized derivative. The solution need only satisfy the displayed exact
normal form and its original endpoint normalization.
Olver, Theorem 3.1, synopsis O-6.05. -/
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
