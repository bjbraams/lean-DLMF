module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import DLMF.Heun.Basic.Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Wronskian differentiation for Heun’s equation

We use the convention `W = u′v - uv′`. If the two Heun equations have the same first-derivative
coefficient `P` and respective zeroth-order coefficients `R₁, R₂`, then `W′ = (R₂ - R₁)uv - PW`.
-/

noncomputable section

open Set

namespace DLMF.Heun

/-- The Heun Wronskian in the convention `u′v - uv′`. -/
private def heunWronskian (u v : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv u z * v z - u z * deriv v z

/-- For two Heun solutions sharing `P`, the Wronskian satisfies `W′ = (R₂ - R₁)uv - PW`. -/
private theorem hasDerivAt_heunWronskian {a q₁ q₂ α₁ β₁ α₂ β₂ γ δ ε : ℂ} {u v : ℂ → ℂ}
    {U : Set ℂ} {z : ℂ} (hz : z ∈ U)
    (hu : IsHeunSolutionOn a q₁ α₁ β₁ γ δ ε u U)
    (hv : IsHeunSolutionOn a q₂ α₂ β₂ γ δ ε v U) :
    HasDerivAt (heunWronskian u v)
      ((heunCoeffR a q₂ α₂ β₂ z - heunCoeffR a q₁ α₁ β₁ z) * (u z * v z) -
        heunCoeffP a γ δ ε z * heunWronskian u v z) z := by
  refine (((hu.hasDerivAt_deriv z hz).mul (hv.differentiableAt z hz).hasDerivAt).sub
    ((hu.differentiableAt z hz).hasDerivAt.mul (hv.hasDerivAt_deriv z hz))).congr_deriv ?_
  unfold heunWronskian
  ring

end DLMF.Heun
