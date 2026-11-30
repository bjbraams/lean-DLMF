/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Riemann matrices, theta series and characteristics (DLMF §§21.1–21.2)

For a finite index type `ι` (DLMF's genus `g = card ι`), a Riemann matrix is a complex
symmetric `ι × ι` matrix whose imaginary part is positive definite (DLMF §21.1); these form
the Siegel upper half-space. The Riemann theta function and the theta functions with real
characteristics are defined as `tsum`s over the lattice `ι → ℤ`.

## Main definitions

* `siegelUpperHalfSpace`: the Riemann matrices (DLMF §21.1).
* `riemannThetaTerm`, `riemannTheta`: the Riemann theta function
  `θ(z|Ω) = ∑_{n ∈ ℤ^g} exp(2πi(½ n·Ω·n + n·z))` (DLMF 21.2.1).
* `riemannThetaCharTerm`, `riemannThetaChar`: the theta function with characteristics
  `[α; β]` (DLMF 21.2.5).
* `riemannThetaScaled`: the scaled theta function `θ̂(z|Ω)` (DLMF 21.2.2).
* `riemannThetaBig`: the alternative notation `Θ(φ|B) = θ(φ/(2πi)|B/(2πi))` (DLMF §21.1).
* `IsPosDefIm`: positivity of the quadratic form of `Im Ω` on nonzero real vectors.
* `riemannMatrixExample`, `riemannMatrixOmegaTwo`: the Riemann matrices of DLMF 21.2.3 and
  21.4.3.
* `halfPeriodCharacteristics`: the set of half-period characteristics (DLMF §21.2(ii)).

## Implementation notes

`tsum` is totalized: outside the convergence region the defined value is `0`, and identities
state the hypothesis `Ω ∈ siegelUpperHalfSpace ι` where it is needed.
-/

public noncomputable section

open Complex Matrix Finset Filter Topology
open scoped Real

variable {ι : Type*} [Fintype ι]

namespace DLMF.RiemannTheta

/-- The Siegel upper half-space: complex symmetric matrices with positive definite imaginary
part, i.e. DLMF's *Riemann matrices* `Ω` (DLMF §21.1, Notation). -/
@[expose,
  dlmf 21.1 "Riemann matrix: complex symmetric with strictly positive definite imaginary part"]
def siegelUpperHalfSpace (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {Ω | Ωᵀ = Ω ∧ (Ω.map Complex.im).PosDef}

/-- The defining formula of `siegelUpperHalfSpace`. -/
theorem siegelUpperHalfSpace_def (ι : Type*) [Fintype ι] :
    siegelUpperHalfSpace ι = {Ω | Ωᵀ = Ω ∧ (Ω.map Complex.im).PosDef} := rfl

/-- The `n`-th term `exp(2πi(½ n·Ω·n + n·z))` of the Riemann theta series (DLMF 21.2.1). -/
@[expose]
def riemannThetaTerm (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) : ℂ :=
  cexp (2 * π * I * ((1 / 2 : ℂ) * ((fun i => (n i : ℂ)) ⬝ᵥ (Ω *ᵥ fun i => (n i : ℂ))) +
    (fun i => (n i : ℂ)) ⬝ᵥ z))

/-- The defining formula of `riemannThetaTerm`. -/
theorem riemannThetaTerm_def (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    riemannThetaTerm z Ω n =
      cexp (2 * π * I * ((1 / 2 : ℂ) * ((fun i => (n i : ℂ)) ⬝ᵥ (Ω *ᵥ fun i => (n i : ℂ))) +
          (fun i => (n i : ℂ)) ⬝ᵥ z)) := rfl

/-- The Riemann theta function `θ(z|Ω) = ∑_{n ∈ ℤ^g} exp(2πi(½ n·Ω·n + n·z))` (DLMF 21.2.1).
The `tsum` is the genuine sum for `Ω ∈ siegelUpperHalfSpace ι` (`hasSum_riemannTheta`). -/
@[expose,
  dlmf 21.2.E1]
def riemannTheta (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ :=
  ∑' n : ι → ℤ, riemannThetaTerm z Ω n

/-- The defining formula of `riemannTheta`. -/
theorem riemannTheta_def (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta z Ω = ∑' n : ι → ℤ, riemannThetaTerm z Ω n := rfl

/-- The term of the theta series with characteristics (DLMF 21.2.5):
`exp(2πi(½ [n+α]·Ω·[n+α] + [n+α]·[z+β]))`. -/
@[expose]
def riemannThetaCharTerm (α β : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) : ℂ :=
  cexp (2 * π * I * ((1 / 2 : ℂ) * ((fun i => (n i : ℂ) + α i) ⬝ᵥ
      (Ω *ᵥ fun i => (n i : ℂ) + α i)) +
    (fun i => (n i : ℂ) + α i) ⬝ᵥ (fun i => z i + β i)))

/-- The defining formula of `riemannThetaCharTerm`. -/
theorem riemannThetaCharTerm_def (α β : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    riemannThetaCharTerm α β z Ω n = cexp (2 * π * I * ((1 / 2 : ℂ) * ((fun i => (n i : ℂ) + α i) ⬝ᵥ
          (Ω *ᵥ fun i => (n i : ℂ) + α i)) +
        (fun i => (n i : ℂ) + α i) ⬝ᵥ (fun i => z i + β i))) := rfl

/-- The Riemann theta function with characteristics `[α; β]`, `α, β ∈ ℝ^g` (DLMF 21.2.5). -/
@[expose,
  dlmf 21.2.E5]
def riemannThetaChar (α β : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ :=
  ∑' n : ι → ℤ, riemannThetaCharTerm α β z Ω n

/-- The defining formula of `riemannThetaChar`. -/
theorem riemannThetaChar_def (α β : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar α β z Ω = ∑' n : ι → ℤ, riemannThetaCharTerm α β z Ω n := rfl

/-- The scaled Riemann theta function
`θ̂(z|Ω) = exp(-π [Im z]·[Im Ω]⁻¹·[Im z]) θ(z|Ω)` (DLMF 21.2.2). -/
@[expose,
  dlmf 21.2.E2]
def riemannThetaScaled [DecidableEq ι] (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ :=
  (Real.exp (-π * ((fun i => (z i).im) ⬝ᵥ ((Ω.map Complex.im)⁻¹ *ᵥ fun i => (z i).im))) : ℂ) *
    riemannTheta z Ω

/-- The defining formula of `riemannThetaScaled`. -/
theorem riemannThetaScaled_def [DecidableEq ι] (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaScaled z Ω =
      (Real.exp (-π * ((fun i => (z i).im) ⬝ᵥ ((Ω.map Complex.im)⁻¹ *ᵥ fun i => (z i).im))) : ℂ) *
          riemannTheta z Ω := rfl

/-- The alternative normalization `Θ(φ|B) = θ(φ/(2πi) | B/(2πi))` (DLMF §21.1). -/
@[expose,
  dlmf 21.1 "Θ(φ|B) = θ(φ/(2πi)|B/(2πi)); the series form is riemannThetaBig_eq_tsum"]
def riemannThetaBig (φ : ι → ℂ) (B : Matrix ι ι ℂ) : ℂ :=
  riemannTheta (fun i => φ i / (2 * π * I)) ((2 * π * I)⁻¹ • B)

/-- The defining formula of `riemannThetaBig`. -/
theorem riemannThetaBig_def (φ : ι → ℂ) (B : Matrix ι ι ℂ) :
    riemannThetaBig φ B = riemannTheta (fun i => φ i / (2 * π * I)) ((2 * π * I)⁻¹ • B) := rfl

/-- Positivity of the quadratic form of `Im Ω` on nonzero real vectors. This open condition
holds on the Siegel upper half-space and does not require `Ω` to be symmetric. -/
@[expose]
def IsPosDefIm (Ω : Matrix ι ι ℂ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)

/-- The defining condition of `IsPosDefIm`. -/
theorem isPosDefIm_iff (Ω : Matrix ι ι ℂ) :
    IsPosDefIm Ω ↔ ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x) := Iff.rfl

/-- The Riemann matrix `[[i, -1/2], [-1/2, i]]` of DLMF 21.2.3 (also `Ω₁` of 21.4.2). -/
@[expose,
  dlmf 21.2.E3 "the example Riemann matrix"]
def riemannMatrixExample : Matrix (Fin 2) (Fin 2) ℂ := !![I, -1 / 2; -1 / 2, I]

/-- The defining formula of `riemannMatrixExample`. -/
theorem riemannMatrixExample_def :
    riemannMatrixExample = !![I, -1 / 2; -1 / 2, I] := rfl

/-- The `3 × 3` Riemann matrix `Ω₂` of DLMF 21.4.3 (graphics section; exact matrix retained). -/
@[expose,
  dlmf 21.4.E3]
def riemannMatrixOmegaTwo : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1 / 2 + I, 1 / 2 - 1 / 2 * I, -1 / 2 - 1 / 2 * I;
     1 / 2 - 1 / 2 * I, I, 0;
     -1 / 2 - 1 / 2 * I, 0, I]

/-- The defining formula of `riemannMatrixOmegaTwo`. -/
theorem riemannMatrixOmegaTwo_def :
    riemannMatrixOmegaTwo = !![-1 / 2 + I, 1 / 2 - 1 / 2 * I, -1 / 2 - 1 / 2 * I;
         1 / 2 - 1 / 2 * I, I, 0;
         -1 / 2 - 1 / 2 * I, 0, I] := rfl

/-- The set of half-period characteristics `[α; β]`, `αᵢ, βᵢ ∈ {0, ½}` (DLMF §21.2(ii)). -/
@[expose,
  dlmf 21.2.ii "half-period characteristics"]
def halfPeriodCharacteristics (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {c | ∀ i, (c.1 i = 0 ∨ c.1 i = 1 / 2) ∧ (c.2 i = 0 ∨ c.2 i = 1 / 2)}

/-- The defining formula of `halfPeriodCharacteristics`. -/
theorem halfPeriodCharacteristics_def (ι : Type*) :
    halfPeriodCharacteristics ι =
      {c | ∀ i, (c.1 i = 0 ∨ c.1 i = 1 / 2) ∧ (c.2 i = 0 ∨ c.2 i = 1 / 2)} := rfl

end DLMF.RiemannTheta
