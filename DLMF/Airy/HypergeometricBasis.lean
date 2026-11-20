/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMF.Airy.Basic.Maclaurin
import DLMFMathlib.Analysis.ODE.FundamentalPair

/-!
# The hypergeometric basis for Airy's equation

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 3, Exercise 3.15,
gives a basis of real solutions of Airy's equation using the entire `₀F₁` functions
with lower parameters `2/3` and `4/3`. Their initial data are `(1, 0)` and `(0, 1)`.
-/

public noncomputable section

open Complex DLMF.Hypergeometric

namespace DLMF.Airy.Real

/-- A twice continuously differentiable real function solves Airy's equation precisely
when it has unique coordinates in Duverney's `₀F₁` basis.
Duverney Chapter 3, Exercise 3.15, page 89, synopsis DU-3.18. -/
theorem airy_equation_iff_existsUnique_hypergeometric_coordinates {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) :
    (∀ x : ℝ, iteratedDeriv 2 y x - x * y x = 0) ↔
      ∃! c : ℝ × ℝ, ∀ x : ℝ,
        y x = c.1 *
          (DLMF.Hypergeometric.generalizedHypergeometric 0 {(2 / 3 : ℂ)}
            ((x : ℂ) ^ 3 / 9)).re + c.2 * x *
          (DLMF.Hypergeometric.generalizedHypergeometric 0 {(4 / 3 : ℂ)}
            ((x : ℂ) ^ 3 / 9)).re := by
  have hmul (x : ℝ) (z : ℂ) : ((x : ℂ) * z).re = x * z.re := by simp [mul_re]
  let F (x : ℝ) := (Gamma (2 / 3) * airyF x).re
  let F' (x : ℝ) := (Gamma (2 / 3) * airyFDeriv x).re
  let G (x : ℝ) := (Gamma (4 / 3) * airyG x).re
  let G' (x : ℝ) := (Gamma (4 / 3) * airyGDeriv x).re
  have hF (x : ℝ) : HasDerivAt F (F' x) x ∧ HasDerivAt F' (0 * F' x + x * F x) x :=
    ⟨((hasDerivAt_airyF x).const_mul _).real_of_complex,
      by
        have h := ((hasDerivAt_airyFDeriv x).const_mul (Gamma (2 / 3))).real_of_complex
        simpa only [F, F', zero_mul, zero_add, ← mul_left_comm (x : ℂ), hmul] using h⟩
  have hG (x : ℝ) : HasDerivAt G (G' x) x ∧ HasDerivAt G' (0 * G' x + x * G x) x :=
    ⟨((hasDerivAt_airyG x).const_mul _).real_of_complex,
      by
        have h := ((hasDerivAt_airyGDeriv x).const_mul (Gamma (4 / 3))).real_of_complex
        simpa only [G, G', zero_mul, zero_add, ← mul_left_comm (x : ℂ), hmul] using h⟩
  have h23 : Gamma (2 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h43 : Gamma (4 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hW : F 0 * G' 0 - G 0 * F' 0 ≠ 0 := by
    simpa only [F, F', G, G', ofReal_zero, airyF_zero, airyGDeriv_zero', airyG_zero,
      airyFDeriv_zero, mul_inv_cancel₀ h23, mul_inv_cancel₀ h43, one_re, mul_zero,
      zero_re, one_mul, sub_zero] using (one_ne_zero : (1 : ℝ) ≠ 0)
  have h := ODE.linear_ode_iff_existsUnique_linearCombination_of_wronskian_ne_zero
    (p := fun _ => 0) (q := id) continuous_const continuous_id hy hF hG hW
  have hnormalize (c z : ℂ) :
      generalizedHypergeometric 0 {c} z = Gamma c * regularizedHGFun (∅ : Multiset ℂ) {c} z := by
    simp [generalizedHypergeometric, regularizedGeneralizedHypergeometric, gammaProduct]
  have hF_eq (x : ℝ) : F x =
      (generalizedHypergeometric 0 {(2 / 3 : ℂ)} ((x : ℂ) ^ 3 / 9)).re := by
    rw [hnormalize]
    rfl
  have hG_eq (x : ℝ) : G x =
      x * (generalizedHypergeometric 0 {(4 / 3 : ℂ)} ((x : ℂ) ^ 3 / 9)).re := by
    rw [hnormalize]
    simp only [G, airyG, ← mul_left_comm (x : ℂ), hmul]
  simpa only [id_eq, zero_mul, zero_add, hF_eq, hG_eq, mul_assoc, sub_eq_zero] using h

end DLMF.Airy.Real
