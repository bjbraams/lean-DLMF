/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.Functions
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Coulomb functions in `ρ, η`: auxiliary definitions

The recurrence coefficients, the phase shift with DLMF's branch and the complex-order regular
solution used by the statements of DLMF §§33.2–33.13, on top of the functions `F_ℓ`, `G_ℓ`,
`H^±_ℓ`, `C_ℓ`, `σ_ℓ`, `θ_ℓ` of `DLMF.Coulomb.Basic.Functions`.

## Main definitions

* `recurrenceR`, `recurrenceS`, `recurrenceT`: the coefficients `R_ℓ`, `S_ℓ`, `T_ℓ` of the
  recurrences (DLMF 33.4.1).
* `phaseShift`: the Coulomb phase shift `σ_ℓ(η)` with DLMF's branch, zero at `η = 0` and
  continuous in `η` (DLMF 33.2.10).
* `coulombWaveComplex`: the unnormalized regular solution
  `ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)` for complex `ℓ`, `η`, `ρ` (DLMF §33.13).

## Implementation notes

`phaseShift` is given as `-γη + ∑_{n ≥ 1} (η/n - arctan(η/n)) + ∑_{k=1}^{ℓ} arctan(η/k)`. The
principal-branch `DLMF.Coulomb.coulombSigma` differs from it by a multiple of `2π`.
-/

public section

open Complex
open scoped Real Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-- The recurrence coefficient `R_ℓ = (1 + η²/ℓ²)^{1/2}` (DLMF 33.4.1), for `ℓ ≥ 1`. -/
@[expose,
  dlmf 33.4.E1]
def recurrenceR (ℓ : ℕ) (η : ℝ) : ℝ := Real.sqrt (1 + η ^ 2 / (ℓ : ℝ) ^ 2)

/-- The defining formula of `recurrenceR`. -/
theorem recurrenceR_def (ℓ : ℕ) (η : ℝ) :
    recurrenceR ℓ η = Real.sqrt (1 + η ^ 2 / (ℓ : ℝ) ^ 2) := rfl

/-- The recurrence coefficient `S_ℓ = ℓ/ρ + η/ℓ` (DLMF 33.4.1), for `ℓ ≥ 1`. -/
@[expose,
  dlmf 33.4.E1]
def recurrenceS (ℓ : ℕ) (η ρ : ℝ) : ℝ := ℓ / ρ + η / ℓ

/-- The defining formula of `recurrenceS`. -/
theorem recurrenceS_def (ℓ : ℕ) (η ρ : ℝ) :
    recurrenceS ℓ η ρ = ℓ / ρ + η / ℓ := rfl

/-- The recurrence coefficient `T_ℓ = S_ℓ + S_{ℓ+1}` (DLMF 33.4.1), for `ℓ ≥ 1`. -/
@[expose,
  dlmf 33.4.E1]
def recurrenceT (ℓ : ℕ) (η ρ : ℝ) : ℝ := recurrenceS ℓ η ρ + recurrenceS (ℓ + 1) η ρ

/-- The defining formula of `recurrenceT`. -/
theorem recurrenceT_def (ℓ : ℕ) (η ρ : ℝ) :
    recurrenceT ℓ η ρ = recurrenceS ℓ η ρ + recurrenceS (ℓ + 1) η ρ := rfl

/-- The Coulomb phase shift `σ_ℓ(η) = ph Γ(ℓ+1+iη)` with the branch of DLMF 33.2.10: zero at
`η = 0` and continuous in `η`. It is given by the Weierstrass product of `Γ`:
`σ_ℓ(η) = -γη + ∑_{n ≥ 1} (η/n - arctan(η/n)) + ∑_{k=1}^{ℓ} arctan(η/k)`. -/
@[expose,
  dlmf 33.2.E10]
def phaseShift (ℓ : ℕ) (η : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant * η +
    ∑' n : ℕ, (η / (n + 1) - Real.arctan (η / (n + 1))) +
    ∑ k ∈ Finset.range ℓ, Real.arctan (η / (k + 1))

/-- The defining formula of `phaseShift`. -/
theorem phaseShift_def (ℓ : ℕ) (η : ℝ) :
    phaseShift ℓ η = -Real.eulerMascheroniConstant * η +
      ∑' n : ℕ, (η / (n + 1) - Real.arctan (η / (n + 1))) +
      ∑ k ∈ Finset.range ℓ, Real.arctan (η / (k + 1)) := rfl

/-- The unnormalized regular Coulomb function `ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)` for complex
`ℓ`, `η`, `ρ` (DLMF §33.13), with the principal power `ρ^{ℓ+1}`. For `ℓ ∈ ℕ` it agrees with
`DLMF.Coulomb.coulombWave`. -/
@[expose]
def coulombWaveComplex (ℓ η ρ : ℂ) : ℂ :=
  ρ ^ (ℓ + 1) * exp (-I * ρ) * kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)

/-- The defining formula of `coulombWaveComplex`. -/
theorem coulombWaveComplex_def (ℓ η ρ : ℂ) :
    coulombWaveComplex ℓ η ρ =
      ρ ^ (ℓ + 1) * exp (-I * ρ) * kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) := rfl

end DLMF.Coulomb
