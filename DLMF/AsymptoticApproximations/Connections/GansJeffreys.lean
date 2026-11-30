/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.AiryEnvelopes

/-!
# The real one-turning-point connection with explicit control

Olver, *Asymptotics and Special Functions*, Chapter 13, §7,
pp. 491–494. This is the canonical Airy-coordinate equation;
the original f,g form follows by the exact real turning-point substitution.
The cosine boundary condition fixes its solution, while a growing equivalent
at the other end does not determine an added recessive component.
-/

public noncomputable section
open Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace DLMF.AsymptoticApproximations.Real.GansJeffreys

/-- A conservative explicit connection constant in terms of the canonical Airy
M/N envelope values and its Volterra constant. Olver, Chapter 13, §7. -/
@[expose]
def errorConstant : ℝ :=
  16 * (1 + Real.pi * AiryEnvelope.modulus 0 * AiryEnvelope.derivativeModulus 0) *
    (1 + AiryEnvelope.errorConstant + AiryEnvelope.errorConstant⁻¹)

/-- The defining explicit Airy connection constant. -/
theorem errorConstant_def : errorConstant =
    16 * (1 + Real.pi * AiryEnvelope.modulus 0 * AiryEnvelope.derivativeModulus 0) *
      (1 + AiryEnvelope.errorConstant + AiryEnvelope.errorConstant⁻¹) := rfl

/-- The Gans–Jeffreys connection formulas for `w'' = (u²x + ψ(x)) w` with continuous `ψ` and
`∫ |ψ(x)| |x|^{-1/2} dx < ∞`: for every `u > 0` there are solutions `R_u` (recessive as
`x → +∞`, `R_u(x) ~ x^{-1/4} e^{-2ux^{3/2}/3}`) and `C_u` (with
`C_u(x) ~ |x|^{-1/4} cos(2u|x|^{3/2}/3 + π/4)` as `x → -∞`), such that as `x → -∞`,
`|x|^{1/4} R_u(x) - 2(A_u sin(…) + B_u cos(…)) → 0` and as `x → +∞`
`C_u(x) x^{1/4} e^{-2ux^{3/2}/3} → A_u`, with `|A_u - 1 + i B_u| ≤ c (e^{cV/u} - 1)`, where
`c = errorConstant` and `V = ∫ |ψ(x)| |x|^{-1/2} dx`; hence `A_u - 1` and `B_u` are `O(1/u)` as
`u → ∞`.
Olver, Chapter 13, §7, pp. 491–494. -/
theorem exists_recessive_cosine_connection {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hi : Integrable (fun x : ℝ => |ψ x| / Real.sqrt |x|)) :
    let V := ∫ x : ℝ, |ψ x| / Real.sqrt |x|
    ∃ R C : ℝ → ℝ → ℝ, ∃ A B : ℝ → ℝ,
      (∀ u : ℝ, 0 < u →
        ContDiff ℝ 2 (R u) ∧ ContDiff ℝ 2 (C u) ∧
        (∀ x : ℝ, iteratedDeriv 2 (R u) x = (u ^ 2 * x + ψ x) * R u x ∧
          iteratedDeriv 2 (C u) x = (u ^ 2 * x + ψ x) * C u x) ∧
        Tendsto (fun x : ℝ => R u x * x ^ (1 / 4 : ℝ) *
          Real.exp (2 * u / 3 * x ^ (3 / 2 : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun x : ℝ => |x| ^ (1 / 4 : ℝ) * R u x -
          2 * (A u * Real.sin (2 * u / 3 * (-x) ^ (3 / 2 : ℝ) + Real.pi / 4) +
            B u * Real.cos (2 * u / 3 * (-x) ^ (3 / 2 : ℝ) + Real.pi / 4)))
          atBot (𝓝 0) ∧
        Tendsto (fun x : ℝ => |x| ^ (1 / 4 : ℝ) * C u x -
          Real.cos (2 * u / 3 * (-x) ^ (3 / 2 : ℝ) + Real.pi / 4)) atBot (𝓝 0) ∧
        Tendsto (fun x : ℝ => C u x * x ^ (1 / 4 : ℝ) *
          Real.exp (-2 * u / 3 * x ^ (3 / 2 : ℝ))) atTop (𝓝 (A u)) ∧
        ‖((A u - 1 : ℝ) : ℂ) + Complex.I * B u‖ ≤
          errorConstant * (Real.exp (errorConstant * V / u) - 1)) ∧
      (fun u : ℝ => A u - 1) =O[atTop] (fun u : ℝ => u⁻¹) ∧
      B =O[atTop] (fun u : ℝ => u⁻¹) := by
  sorry

end DLMF.AsymptoticApproximations.Real.GansJeffreys
