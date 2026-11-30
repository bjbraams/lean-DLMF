/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Airy functions: definitions

The Airy functions `Ai` and `Bi` and their derivatives, defined through regularized
hypergeometric series `₀F̃₁` (DLMF §9.4; Beals–Wong (9.9.4)), and the predicate for solutions
of Airy's equation `w'' = z w`. Differential, initial-value and connection properties are
proved in `DLMF.Airy.Properties`.

## Main definitions

* `airyF`, `airyG`, `airyFDeriv`, `airyGDeriv`: the two basic Maclaurin series and their
  derivatives.
* `airyAi`, `airyAiDeriv`: `Ai` and `Ai'` (DLMF 9.4.1, 9.4.2).
* `airyBi`, `airyBiDeriv`: `Bi` and `Bi'` (DLMF 9.4.3, 9.4.4).
* `IsAirySolution`: `w, w'` solve Airy's equation on all of `ℂ`.

Each definition has a defining lemma (`airyAi_def`, …, `isAirySolution_iff`).
-/

public noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace DLMF.Airy

/-- The series `f(z) = ₀F̃₁(;2/3;z³/9)` (DLMF 9.4, Beals–Wong (9.9.4)). -/
@[expose]
def airyF (z : ℂ) : ℂ := regularizedHGFun (∅ : Multiset ℂ) {2 / 3} (z ^ 3 / 9)

/-- The series `g(z) = z ₀F̃₁(;4/3;z³/9)`. -/
@[expose]
def airyG (z : ℂ) : ℂ := z * regularizedHGFun (∅ : Multiset ℂ) {4 / 3} (z ^ 3 / 9)

/-- The derivative of `airyF`. -/
@[expose]
def airyFDeriv (z : ℂ) : ℂ := z ^ 2 / 3 * regularizedHGFun (∅ : Multiset ℂ) {5 / 3} (z ^ 3 / 9)

/-- The derivative of `airyG`. -/
@[expose]
def airyGDeriv (z : ℂ) : ℂ :=
  regularizedHGFun (∅ : Multiset ℂ) {4 / 3} (z ^ 3 / 9) +
    z ^ 3 / 3 * regularizedHGFun (∅ : Multiset ℂ) {7 / 3} (z ^ 3 / 9)


/-- The Airy function `Ai` (DLMF 9.4.1), the entire function
`Ai(z) = 3^{-2/3} ₀F̃₁(;2/3;z³/9) - 3^{-4/3} z ₀F̃₁(;4/3;z³/9)`, i.e. the Maclaurin series of
DLMF 9.4.1 with its Gamma factors absorbed into the regularized series. It is the solution of
`w'' = z w` with `Ai(0) = 3^{-2/3}/Γ(2/3)` and `Ai'(0) = -3^{-1/3}/Γ(1/3)`. -/
@[expose,
  dlmf 9.4.E1]
def airyAi (z : ℂ) : ℂ :=
  (((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyF z - (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyG z

/-- The derivative `Ai'` (DLMF 9.4.2). -/
@[expose,
  dlmf 9.4.E2]
def airyAiDeriv (z : ℂ) : ℂ :=
  (((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyFDeriv z -
    (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyGDeriv z

/-- The Airy function `Bi` (DLMF 9.4.3), the entire function
`Bi(z) = √3 (3^{-2/3} ₀F̃₁(;2/3;z³/9) + 3^{-4/3} z ₀F̃₁(;4/3;z³/9))`. It is the solution of
`w'' = z w` with `Bi(0) = 3^{-1/6}/Γ(2/3)` and `Bi'(0) = 3^{1/6}/Γ(1/3)`. -/
@[expose,
  dlmf 9.4.E3]
def airyBi (z : ℂ) : ℂ :=
  (Real.sqrt 3 : ℂ) *
    ((((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyF z +
      (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyG z)

/-- The derivative `Bi'` (DLMF 9.4.4). -/
@[expose,
  dlmf 9.4.E4]
def airyBiDeriv (z : ℂ) : ℂ :=
  (Real.sqrt 3 : ℂ) *
    ((((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyFDeriv z +
      (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyGDeriv z)


/-- `w, w'` solve Airy's equation `w'' = z w` on all of `ℂ`. -/
@[expose]
def IsAirySolution (w w' : ℂ → ℂ) : Prop := ∀ z, HasDerivAt w (w' z) z ∧ HasDerivAt w' (z * w z) z

/-! ### Defining lemmas -/

/-- The defining series of `airyF`: `f(z) = ₀F̃₁(;2/3;z³/9)`. -/
theorem airyF_def (z : ℂ) : airyF z = regularizedHGFun (∅ : Multiset ℂ) {2 / 3} (z ^ 3 / 9) := rfl

/-- The defining series of `airyG`: `g(z) = z ₀F̃₁(;4/3;z³/9)`. -/
theorem airyG_def (z : ℂ) :
    airyG z = z * regularizedHGFun (∅ : Multiset ℂ) {4 / 3} (z ^ 3 / 9) := rfl

/-- The defining series of `airyFDeriv`: `f'(z) = (z²/3) ₀F̃₁(;5/3;z³/9)`. -/
theorem airyFDeriv_def (z : ℂ) :
    airyFDeriv z = z ^ 2 / 3 * regularizedHGFun (∅ : Multiset ℂ) {5 / 3} (z ^ 3 / 9) := rfl

/-- The defining series of `airyGDeriv`: `g'(z) = ₀F̃₁(;4/3;z³/9) + (z³/3) ₀F̃₁(;7/3;z³/9)`. -/
theorem airyGDeriv_def (z : ℂ) :
    airyGDeriv z = regularizedHGFun (∅ : Multiset ℂ) {4 / 3} (z ^ 3 / 9) +
      z ^ 3 / 3 * regularizedHGFun (∅ : Multiset ℂ) {7 / 3} (z ^ 3 / 9) := rfl

/-- `Ai(z) = 3^{-2/3} f(z) - 3^{-4/3} g(z)` (DLMF 9.4.1), with real powers of `3`. -/
theorem airyAi_def (z : ℂ) :
    airyAi z = (((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyF z -
      (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyG z := rfl

/-- `Ai'(z) = 3^{-2/3} f'(z) - 3^{-4/3} g'(z)` (DLMF 9.4.2). -/
theorem airyAiDeriv_def (z : ℂ) :
    airyAiDeriv z = (((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyFDeriv z -
      (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyGDeriv z := rfl

/-- `Bi(z) = √3 (3^{-2/3} f(z) + 3^{-4/3} g(z))` (DLMF 9.4.3). -/
theorem airyBi_def (z : ℂ) :
    airyBi z = (Real.sqrt 3 : ℂ) * ((((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyF z +
      (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyG z) := rfl

/-- `Bi'(z) = √3 (3^{-2/3} f'(z) + 3^{-4/3} g'(z))` (DLMF 9.4.4). -/
theorem airyBiDeriv_def (z : ℂ) :
    airyBiDeriv z = (Real.sqrt 3 : ℂ) * ((((3 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyFDeriv z +
      (((3 : ℝ) ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyGDeriv z) := rfl

/-- `IsAirySolution w w'` holds iff `w' = dw/dz` and `w'' = z w` at every point of `ℂ`. -/
theorem isAirySolution_iff (w w' : ℂ → ℂ) :
    IsAirySolution w w' ↔ ∀ z, HasDerivAt w (w' z) z ∧ HasDerivAt w' (z * w z) z := Iff.rfl

/-- A solution of Airy's equation has derivative `w'`. -/
theorem IsAirySolution.hasDerivAt {w w' : ℂ → ℂ} (h : IsAirySolution w w') (z : ℂ) :
    HasDerivAt w (w' z) z := (h z).1

/-- A solution of Airy's equation satisfies `w'' = z w`. -/
theorem IsAirySolution.hasDerivAt_deriv {w w' : ℂ → ℂ} (h : IsAirySolution w w') (z : ℂ) :
    HasDerivAt w' (z * w z) z := (h z).2

end DLMF.Airy
