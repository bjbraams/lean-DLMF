/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Coulomb waves for nonnegative real angular momentum

Temme, *Special Functions* (1996), Chapter 7, equation (7.19), pages 178–179. The angular
momentum `ℓ ≥ 0` is real, not only a natural number. The regular function is built on the
complex-order unnormalized wave `DLMF.Coulomb.coulombWaveComplex`; all powers at positive radius
are taken on the principal branch, which is the positive real power there.

The declarations live in `DLMF.Coulomb.RealOrder`, so that they do not clash with the
natural-order functions `DLMF.Confluent.coulombF` etc. of DLMF §33.2.

## Main definitions

* `coulombNormalization ℓ η = 2^ℓ e^{-πη/2} |Γ(ℓ+1+iη)| / Γ(2ℓ+2)`, the constant `C_ℓ(η)`.
* `coulombSigma`, `coulombTheta`: the phase shift `ph Γ(ℓ+1+iη)` and the phase
  `ρ - η ln(2ρ) - ℓπ/2 + σ_ℓ(η)`.
* `coulombF`: the regular wave `F_ℓ(η, ρ) = Re (C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ))`.
* `coulombIncoming`: the incoming solution `i e^{πη/2 + iℓπ - iσ - iρ} (2ρ)^{ℓ+1}
  U(ℓ+1-iη, 2ℓ+2, 2iρ)`, and `coulombG`, its real part.

## Main results

* `coulombNormalization_pos`: `C_ℓ(η) > 0` for `ℓ ≥ 0`.
* `coulombSigma_natCast`, `coulombNormalization_natCast`, `coulombWaveComplex_natCast`,
  `coulombF_natCast`: at natural `ℓ` the phase shift, the normalization, the unnormalized wave
  and the regular wave are those of DLMF §33.2.
-/

public noncomputable section

open Complex
open scoped Real Nat

namespace DLMF.Coulomb.RealOrder

/-- The normalizing constant `C_ℓ(η) = 2^ℓ e^{-πη/2} |Γ(ℓ+1+iη)| / Γ(2ℓ+2)` for real `ℓ` and `η`
(Temme (7.19), p. 179); positive for `ℓ ≥ 0` (`coulombNormalization_pos`). -/
@[expose]
def coulombNormalization (ℓ η : ℝ) : ℝ :=
  (2 : ℝ) ^ ℓ * _root_.Real.exp (-π * η / 2) *
    ‖Gamma (ℓ + 1 + I * η)‖ / _root_.Real.Gamma (2 * ℓ + 2)

/-- The phase shift `σ_ℓ(η) = ph Γ(ℓ+1+iη)` for real `ℓ`, on the principal branch of `arg`. -/
@[expose]
def coulombSigma (ℓ η : ℝ) : ℝ := arg (Gamma (ℓ + 1 + I * η))

/-- The Coulomb phase `θ_ℓ(η, ρ) = ρ - η ln(2ρ) - ℓπ/2 + σ_ℓ(η)` for real `ℓ`; meaningful for
`ρ > 0` (for `ρ ≤ 0` Lean's `Real.log` gives `log |2ρ|`, and `0` at `ρ = 0`). -/
@[expose]
def coulombTheta (ℓ η ρ : ℝ) : ℝ :=
  ρ - η * _root_.Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ η

/-- The regular Coulomb wave for real angular momentum,
`F_ℓ(η, ρ) = Re (C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ))` (Temme (7.19)), with the
principal power `ρ^{ℓ+1}`. For `ρ > 0` the complex expression is real, so the real part loses
nothing there. -/
@[expose]
def coulombF (ℓ η ρ : ℝ) : ℝ :=
  (coulombNormalization ℓ η * DLMF.Coulomb.coulombWaveComplex ℓ η ρ).re

/-- The incoming Coulomb solution
`i e^{πη/2 + iℓπ - iσ_ℓ(η) - iρ} (2ρ)^{ℓ+1} U(ℓ+1-iη, 2ℓ+2, 2iρ)` for real `ℓ`, with Tricomi's
function `U` on its principal branch; for `ρ > 0` and natural `ℓ` it is `H^-_ℓ(η, ρ)` of
DLMF 33.2.8. -/
@[expose]
def coulombIncoming (ℓ η ρ : ℝ) : ℂ :=
  I * exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η - I * ρ) *
    (2 * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1) *
      DLMF.Confluent.kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)

/-- The irregular Coulomb wave for real angular momentum, `G_ℓ(η, ρ)`, the real part of
`coulombIncoming ℓ η ρ`; meaningful for `ρ > 0`. -/
@[expose]
def coulombG (ℓ η ρ : ℝ) : ℝ := (coulombIncoming ℓ η ρ).re

/-- The defining formula of `coulombNormalization`. -/
theorem coulombNormalization_def (ℓ η : ℝ) :
    coulombNormalization ℓ η = (2 : ℝ) ^ ℓ * _root_.Real.exp (-π * η / 2) *
      ‖Gamma (ℓ + 1 + I * η)‖ / _root_.Real.Gamma (2 * ℓ + 2) := rfl

/-- The defining formula of `coulombSigma`. -/
theorem coulombSigma_def (ℓ η : ℝ) :
    coulombSigma ℓ η = arg (Gamma (ℓ + 1 + I * η)) := rfl

/-- The defining formula of `coulombTheta`. -/
theorem coulombTheta_def (ℓ η ρ : ℝ) :
    coulombTheta ℓ η ρ =
      ρ - η * _root_.Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ η := rfl

/-- The defining formula of `coulombF`. -/
theorem coulombF_def (ℓ η ρ : ℝ) :
    coulombF ℓ η ρ =
      (coulombNormalization ℓ η * DLMF.Coulomb.coulombWaveComplex ℓ η ρ).re := rfl

/-- The defining formula of `coulombIncoming`. -/
theorem coulombIncoming_def (ℓ η ρ : ℝ) :
    coulombIncoming ℓ η ρ =
      I * exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η - I * ρ) *
        (2 * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1) *
          DLMF.Confluent.kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) := rfl

/-- The defining formula of `coulombG`. -/
theorem coulombG_def (ℓ η ρ : ℝ) : coulombG ℓ η ρ = (coulombIncoming ℓ η ρ).re := rfl

/-- The normalization `C_ℓ(η)` is positive for `ℓ ≥ 0` and real `η`. -/
theorem coulombNormalization_pos {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) :
    0 < coulombNormalization ℓ η := by
  have hΓ : 0 < _root_.Real.Gamma (2 * ℓ + 2) :=
    _root_.Real.Gamma_pos_of_pos (by linarith)
  have hn : 0 < ‖Gamma (ℓ + 1 + I * η)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [add_re, ofReal_re, one_re, mul_re, I_re, I_im, ofReal_im]
    linarith
  unfold coulombNormalization
  positivity

/-- At natural `ℓ = n` the phase shift is the phase shift `σ_n(η)` of DLMF 33.2.10. -/
theorem coulombSigma_natCast (n : ℕ) (η : ℝ) :
    coulombSigma n η = DLMF.Confluent.coulombSigma n η := by
  simp only [coulombSigma, DLMF.Confluent.coulombSigma, ofReal_natCast]

/-- At natural `ℓ = n` the normalization is the constant `C_n(η)` of DLMF 33.2.5, since
`Γ(2n + 2) = (2n + 1)!`. -/
theorem coulombNormalization_natCast (n : ℕ) (η : ℝ) :
    coulombNormalization n η = DLMF.Confluent.coulombC n η := by
  rw [coulombNormalization, DLMF.Confluent.coulombC, Real.rpow_natCast,
    show (2 : ℝ) * n + 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, ofReal_natCast]

/-- At natural `ℓ = n` the complex-order wave is the natural-order wave `coulombWave`; the
principal power `ρ^{(n : ℂ) + 1}` is the ordinary power `ρ^{n+1}` for every `ρ`. -/
theorem coulombWaveComplex_natCast (n : ℕ) (η : ℝ) (ρ : ℂ) :
    DLMF.Coulomb.coulombWaveComplex n η ρ = DLMF.Confluent.coulombWave n η ρ := by
  rw [DLMF.Coulomb.coulombWaveComplex, DLMF.Confluent.coulombWave,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]

/-- At natural `ℓ = n` the real-order regular wave is the regular Coulomb function `F_n(η, ρ)`
of DLMF 33.2.4, for every real `ρ`. -/
theorem coulombF_natCast (n : ℕ) (η ρ : ℝ) :
    coulombF n η ρ = DLMF.Confluent.coulombF n η ρ := by
  rw [coulombF, DLMF.Confluent.coulombF, coulombNormalization_natCast, ofReal_natCast,
    coulombWaveComplex_natCast]

end DLMF.Coulomb.RealOrder
