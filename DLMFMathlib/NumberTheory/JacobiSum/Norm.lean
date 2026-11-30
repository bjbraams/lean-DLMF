/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# The absolute value of a nondegenerate complex Jacobi sum

For nontrivial multiplicative characters `χ`, `φ` of a finite field `F` with `χ φ` nontrivial,
`‖J(χ, φ)‖ = √|F|` (Andrews, Askey and Roy, *Special Functions*, §1.10, pp. 39–42). The proof
uses Mathlib's expression of a Jacobi sum through Gauss sums and the TauCeti Gauss-sum absolute
value.

## Main results

* `norm_jacobiSum`: `‖jacobiSum χ φ‖ = √(card F)`.
-/

public section

/-- For nontrivial complex multiplicative characters `χ`, `φ` of a finite field `F` with `χ φ`
nontrivial, the Jacobi sum has absolute value `√|F|`. Andrews–Askey–Roy, §1.10, pp. 39–42.
The proof writes the Jacobi sum as a quotient of Gauss sums for the primitive additive
character `AddChar.FiniteField.primitiveChar_to_Complex`. -/
theorem norm_jacobiSum {F : Type*} [Field F] [Fintype F] {χ φ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    ‖jacobiSum χ φ‖ = Real.sqrt (Fintype.card F) := by
  have hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hc : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hc hχφ hψ, norm_div, norm_mul,
    TauCeti.norm_gaussSum hχ hψ, TauCeti.norm_gaussSum hφ hψ,
    TauCeti.norm_gaussSum hχφ hψ]
  have hs : Real.sqrt (Fintype.card F) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  exact mul_div_cancel_right₀ _ hs
