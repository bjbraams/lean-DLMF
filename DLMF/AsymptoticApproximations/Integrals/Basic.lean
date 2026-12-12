/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Asymptotics of integrals: definitions (DLMF §§2.3–2.4)

## Main definitions

* `variationalOperator a b f` (2.3.6): `𝒱_{a,b}(f) = ∫ₐᵇ |f'(t)| dt`.
* `bromwichPartialIntegral Q σ t η` (2.4.3, 2.4.6): the truncated inversion integral
  `(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz`.

The expansion coefficients of Laplace's method, of stationary phase and of Bleistein's method
are in `DLMF.AsymptoticApproximations.Integrals.ExpansionCoefficients`.
-/

public noncomputable section

open MeasureTheory

namespace DLMF.AsymptoticApproximations

/-- DLMF 2.3.6: the variational operator `𝒱_{a,b}(f) = ∫ₐᵇ |f'(t)| dt` (for `f` of class `C¹`
on `[a, b]` this is the total variation of §1.4(v)). For `b = ∞` the statements use
`∫_{(a,∞)} |f'(t)| dt` directly. -/
@[expose,
  dlmf 2.3.E6]
def variationalOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ)
    (f : ℝ → E) : ℝ :=
  ∫ t in a..b, ‖deriv f t‖

/-- The defining formula of `variationalOperator`. -/
theorem variationalOperator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ)
    (f : ℝ → E) :
    variationalOperator a b f = ∫ t in a..b, ‖deriv f t‖ := rfl

/-- DLMF 2.4.3, 2.4.6: the truncated inversion integral
`(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz = (2π)⁻¹ ∫_{-η}^{η} e^{t(σ+iτ)} Q(σ+iτ) dτ`
(path `z = σ + iτ`, `dz = i dτ`). -/
@[expose]
def bromwichPartialIntegral (Q : ℂ → ℂ) (σ t η : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ τ in -η..η, Complex.exp (t * (σ + τ * Complex.I)) * Q (σ + τ * Complex.I)

/-- The defining formula of `bromwichPartialIntegral`. -/
theorem bromwichPartialIntegral_def (Q : ℂ → ℂ) (σ t η : ℝ) :
    bromwichPartialIntegral Q σ t η = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ in -η..η, Complex.exp (t * (σ + τ * Complex.I)) * Q (σ + τ * Complex.I) := rfl

end DLMF.AsymptoticApproximations
