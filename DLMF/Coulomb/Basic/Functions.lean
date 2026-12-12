/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi

/-!
# Coulomb functions: definitions

This file defines the Coulomb wave functions of DLMF §33.2 (Temme §7.3.2) through Kummer's and
Tricomi's functions.

## Main definitions

* `coulombWave`, `coulombWaveDeriv`: the unnormalized regular solution
  `ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)`, entire in `ρ`, and its derivative.
* `coulombC`: the normalizing constant `C_ℓ(η)` (DLMF 33.2.5).
* `coulombF`: the regular Coulomb function `F_ℓ(η,ρ)` (DLMF 33.2.4).
* `coulombSigma`, `coulombTheta`: the principal argument of `Γ(ℓ+1+iη)`, a variant of the
  phase shift `σ_ℓ(η)` of DLMF 33.2.10, and the phase `θ_ℓ(η,ρ)` (DLMF 33.2.9).
* `coulombHPlus`, `coulombHMinus`: the irregular functions `H^±_ℓ(η,ρ)` (DLMF 33.2.8).
* `coulombAPlus`: the constant in `H^+_ℓ = A^+ ρ^{ℓ+1} e^{iρ} U(ℓ+1+iη, 2ℓ+2, -2iρ)`.
* `coulombG`: the irregular function `G_ℓ(η,ρ) = Re H^+_ℓ(η,ρ)` (DLMF 33.2.11).
* `DLMF.Coulomb.turningPoint`: the outer turning point `ρ_tp(η,ℓ)` (DLMF 33.2.2).

## Implementation notes

The phase shift with the continuous branch of DLMF 33.2.10 is `DLMF.Coulomb.phaseShift`
(`DLMF.Coulomb.Basic.AuxiliaryData`); `coulombSigma` is its principal-argument variant, and
both give the same `e^{iσ_ℓ(η)}`.
-/

public section

open Complex
open scoped Real Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-- The unnormalized regular Coulomb wave function
`ρ^{ℓ+1} e^{-iρ} M(ℓ + 1 - iη, 2ℓ + 2, 2iρ)` (DLMF 33.2.4 without `C_ℓ(η)`), entire in `ρ`. -/
@[expose]
def coulombWave (ℓ : ℕ) (η z : ℂ) : ℂ :=
  z ^ (ℓ + 1) * exp (-I * z) * kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z)

/-- The defining formula of `coulombWave`. -/
theorem coulombWave_def (ℓ : ℕ) (η z : ℂ) :
    coulombWave ℓ η z =
      z ^ (ℓ + 1) * exp (-I * z) * kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z) := rfl

/-- The derivative of `coulombWave`. -/
@[expose]
def coulombWaveDeriv (ℓ : ℕ) (η z : ℂ) : ℂ :=
  exp (-I * z) * (((ℓ + 1 : ℕ) : ℂ) * z ^ ℓ *
      kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z) -
    I * z ^ (ℓ + 1) * kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z) +
    2 * I * ((ℓ + 1 - I * η) / (2 * ℓ + 2)) * z ^ (ℓ + 1) *
      kummerM (ℓ + 1 - I * η + 1) (2 * ℓ + 2 + 1) (2 * I * z))

/-- The defining formula of `coulombWaveDeriv`. -/
theorem coulombWaveDeriv_def (ℓ : ℕ) (η z : ℂ) :
    coulombWaveDeriv ℓ η z = exp (-I * z) * (((ℓ + 1 : ℕ) : ℂ) * z ^ ℓ *
        kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z) -
      I * z ^ (ℓ + 1) * kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z) +
      2 * I * ((ℓ + 1 - I * η) / (2 * ℓ + 2)) * z ^ (ℓ + 1) *
        kummerM (ℓ + 1 - I * η + 1) (2 * ℓ + 2 + 1) (2 * I * z)) := rfl

/-- The Coulomb normalizing constant `C_ℓ(η) = 2^ℓ e^{-πη/2} |Γ(ℓ+1+iη)| / (2ℓ+1)!`
(DLMF 33.2.5). -/
@[expose,
  dlmf 33.2.E5]
def coulombC (ℓ : ℕ) (η : ℝ) : ℝ :=
  2 ^ ℓ * Real.exp (-π * η / 2) * ‖Gamma (ℓ + 1 + I * η)‖ / (2 * ℓ + 1)!

/-- The defining formula of `coulombC`. -/
theorem coulombC_def (ℓ : ℕ) (η : ℝ) :
    coulombC ℓ η = 2 ^ ℓ * Real.exp (-π * η / 2) * ‖Gamma (ℓ + 1 + I * η)‖ / (2 * ℓ + 1)! := rfl

/-- **The regular Coulomb wave function** `F_ℓ(η,ρ) = C_ℓ(η) ρ^{ℓ+1} e^{-iρ}
M(ℓ+1-iη, 2ℓ+2, 2iρ)` (DLMF 33.2.4, Temme §7.3.2), for real `η` and `ρ`. -/
@[expose,
  dlmf 33.2.E4]
def coulombF (ℓ : ℕ) (η ρ : ℝ) : ℝ :=
  (coulombC ℓ η * coulombWave ℓ η ρ).re

/-- The defining formula of `coulombF`. -/
theorem coulombF_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ = (coulombC ℓ η * coulombWave ℓ η ρ).re := rfl

/-- The principal argument `arg Γ(ℓ+1+iη) ∈ (-π, π]`, the principal-argument variant of the
Coulomb phase shift `σ_ℓ(η) = ph Γ(ℓ+1+iη)` of DLMF 33.2.10. It differs from DLMF's continuous
branch `DLMF.Coulomb.phaseShift` by a multiple of `2π`, so `e^{iσ_ℓ(η)}`, `H^±_ℓ`, `F_ℓ` and
`G_ℓ` do not depend on the choice. -/
@[expose]
def coulombSigma (ℓ : ℕ) (η : ℝ) : ℝ := arg (Gamma (ℓ + 1 + I * η))

/-- The defining formula of `coulombSigma`. -/
theorem coulombSigma_def (ℓ : ℕ) (η : ℝ) :
    coulombSigma ℓ η = arg (Gamma (ℓ + 1 + I * η)) := rfl

/-- The Coulomb phase `θ_ℓ(η,ρ) = ρ - η ln(2ρ) - ℓπ/2 + σ_ℓ(η)` (DLMF 33.2.9). -/
@[expose,
  dlmf 33.2.E9]
def coulombTheta (ℓ : ℕ) (η ρ : ℝ) : ℝ := ρ - η * Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ η

/-- The defining formula of `coulombTheta`. -/
theorem coulombTheta_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombTheta ℓ η ρ = ρ - η * Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ η := rfl

/-- The outgoing Coulomb function
`H^+_ℓ(η,ρ) = e^{iθ_ℓ} (-2iρ)^{ℓ+1+iη} U(ℓ+1+iη, 2ℓ+2, -2iρ)` (DLMF 33.2.8, upper signs). -/
@[expose,
  dlmf 33.2.E8]
def coulombHPlus (ℓ : ℕ) (η ρ : ℝ) : ℂ :=
  exp (I * coulombTheta ℓ η ρ) * (-2 * I * ρ) ^ ((ℓ : ℂ) + 1 + I * η) *
    kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ)

/-- The defining formula of `coulombHPlus`. -/
theorem coulombHPlus_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombHPlus ℓ η ρ = exp (I * coulombTheta ℓ η ρ) * (-2 * I * ρ) ^ ((ℓ : ℂ) + 1 + I * η) *
      kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ) := rfl

/-- The incoming Coulomb function
`H^-_ℓ(η,ρ) = e^{-iθ_ℓ} (2iρ)^{ℓ+1-iη} U(ℓ+1-iη, 2ℓ+2, 2iρ)` (DLMF 33.2.8, lower signs). -/
@[expose,
  dlmf 33.2.E8]
def coulombHMinus (ℓ : ℕ) (η ρ : ℝ) : ℂ :=
  exp (-I * coulombTheta ℓ η ρ) * (2 * I * ρ) ^ ((ℓ : ℂ) + 1 - I * η) *
    kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)

/-- The defining formula of `coulombHMinus`. -/
theorem coulombHMinus_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombHMinus ℓ η ρ = exp (-I * coulombTheta ℓ η ρ) * (2 * I * ρ) ^ ((ℓ : ℂ) + 1 - I * η) *
      kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) := rfl

/-- The constant in `H^+_ℓ = A^+ ρ^{ℓ+1} e^{iρ} U(ℓ+1+iη, 2ℓ+2, -2iρ)`. -/
@[expose]
def coulombAPlus (ℓ : ℕ) (η : ℝ) : ℂ :=
  exp (coulombSigma ℓ η * I) * Real.exp (π * η / 2) * 2 ^ (ℓ + 1) * (-1) ^ ℓ * (-I)

/-- The defining formula of `coulombAPlus`. -/
theorem coulombAPlus_def (ℓ : ℕ) (η : ℝ) :
    coulombAPlus ℓ η =
      exp (coulombSigma ℓ η * I) * Real.exp (π * η / 2) * 2 ^ (ℓ + 1) * (-1) ^ ℓ * (-I) := rfl

/-- **The irregular Coulomb function** `G_ℓ(η,ρ) = Re H^+_ℓ(η,ρ)`, defined by DLMF 33.2.11. -/
@[expose,
  dlmf 33.2.E11]
def coulombG (ℓ : ℕ) (η ρ : ℝ) : ℝ := (coulombHPlus ℓ η ρ).re

/-- The defining formula of `coulombG`. -/
theorem coulombG_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombG ℓ η ρ = (coulombHPlus ℓ η ρ).re := rfl

/-- The outer turning point `ρ_tp(η,ℓ) = η + (η² + ℓ(ℓ+1))^{1/2}` of the Coulomb wave equation
(DLMF 33.2.2). -/
@[expose,
  dlmf 33.2.E2]
def turningPoint (η : ℝ) (ℓ : ℕ) : ℝ := η + Real.sqrt (η ^ 2 + ℓ * (ℓ + 1))

/-- The defining formula of `turningPoint`. -/
theorem turningPoint_def (η : ℝ) (ℓ : ℕ) :
    turningPoint η ℓ = η + Real.sqrt (η ^ 2 + ℓ * (ℓ + 1)) := rfl

end DLMF.Coulomb
