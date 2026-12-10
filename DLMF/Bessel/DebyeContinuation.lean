/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Debye
public import DLMF.Bessel.Debye.Lift
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import all DLMF.Bessel.Debye.FirstKindContinuation
import all DLMF.Bessel.Debye.SecondKindContinuation

/-!
# Debye errors on progressive paths

The normalized modified Bessel functions have finite-truncation errors on the logarithmic cover.
Variation of the Debye coefficients along a progressive path controls the errors, using the
regular endpoint as the reference for the first kind and infinity for the second kind. See
Olver, *Asymptotics and Special Functions*, Chapter 10, §§7–8, pp. 377–382.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Real Topology

namespace DLMF.Bessel.Debye

/-- The full `I` variation bound on any lifted progressive path from the origin.
The real part of `nu*eta` is the actual complex-order progressivity predicate.
Olver, Chapter 10, (7.14), §8.1 and §8.4, pp. 377–382. -/
theorem norm_remainder_I_le {ν : ℂ} (hν : 0 < ν.re) {n : ℕ} (hn : 0 < n)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : γ '' Ioc 0 1 ⊆ liftDomain)
    (horigin : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atBot)
    (hargument : ∃ b : ℝ, Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 b))
    (hprogressive : MonotoneOn (fun t => (ν * phaseOnLog (γ t)).re) (Ioc 0 1))
    (hvariation : ∀ s ∈ ({1, n} : Set ℕ), BoundedVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)) :
    let V := fun s => (eVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)).toReal
    ‖remainder 0 ν n (γ 1)‖ ≤ 2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n := by
  exact ComplexExpansion.norm_remainder_I_le hν hn hγ hregular himage horigin
    hargument hprogressive hvariation

/-- The full `K` variation bound on lifted paths from its canonical infinity
reference. Changing the reference sheet selects a different recessive solution;
the chosen tail here approaches the positive real argument sheet.
Olver, Chapter 10, (7.15), §8.2–§8.4, pp. 377–382. -/
theorem norm_remainder_K_le {ν : ℂ} (hν : 0 < ν.re) {n : ℕ} (hn : 0 < n)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : γ '' Ioc 0 1 ⊆ liftDomain)
    (hinfinity : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atTop)
    (hargument : Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 0))
    (hprogressive : AntitoneOn (fun t => (ν * phaseOnLog (γ t)).re) (Ioc 0 1))
    (hvariation : ∀ s ∈ ({1, n} : Set ℕ), BoundedVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)) :
    let V := fun s => (eVariationOn
      (fun t => coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)).toReal
    ‖remainder 1 ν n (γ 1)‖ ≤ 2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n := by
  exact ComplexExpansion.norm_remainder_K_le hν hn hγ hregular himage hinfinity hargument
    hprogressive hvariation

end DLMF.Bessel.Debye
