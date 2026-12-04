/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Degree perturbation at the lower end of the Ferrers recurrence

For integer `μ + ν`, an upper coefficient of the Legendre recurrence vanishes at the
lower end of the second-kind series. Perturbing the degree gives the coupling coefficient
in Falloon–Abbott–Wang, §2.2, equations (12)–(13), p. 5480. This limit is a local result
about the recurrence coefficient, independent of the convergence of the Legendre series.
-/

public noncomputable section

open Filter
open scoped Topology

namespace DLMF.Spheroidal

/-- The upper coefficient of the Legendre recurrence at complex degree `s = ν + 2k`
and order `μ`, with parameter `γ2 = γ²` (Falloon–Abbott–Wang (5), p. 5479,
and DLMF 30.8.3). The expression uses totalized division at the poles. -/
@[expose]
def spheroidalComplexRecurrenceC (μ γ2 s : ℂ) : ℂ :=
  -γ2 * ((s + μ + 1) * (s + μ + 2)) / ((2 * s + 3) * (2 * s + 5))

/-- The defining formula for the upper recurrence coefficient at complex degree. -/
theorem spheroidalComplexRecurrenceC_def (μ γ2 s : ℂ) :
    spheroidalComplexRecurrenceC μ γ2 s =
      -γ2 * ((s + μ + 1) * (s + μ + 2)) / ((2 * s + 3) * (2 * s + 5)) := rfl

/-- At integer order and degree the complex upper coefficient is the cast of the
real DLMF coefficient. -/
theorem spheroidalComplexRecurrenceC_eq (n m : ℕ) (γ2 : ℝ) (k : ℤ) :
    spheroidalComplexRecurrenceC m γ2 ((n : ℂ) + 2 * k) =
      (spheroidalRecurrenceC n m γ2 k : ℂ) := by
  rw [spheroidalComplexRecurrenceC_def, spheroidalRecurrenceC_def]
  push_cast
  congr 1 <;> ring

/-- The upper recurrence coefficient vanishes at the degree of the last row below
the second-kind expansion, `s = δ - μ - 2` with `δ = 0` or `1`. -/
theorem spheroidalComplexRecurrenceC_boundary (μ γ2 : ℂ) {δ : ℕ} (hδ : δ ≤ 1) :
    spheroidalComplexRecurrenceC μ γ2 ((δ : ℂ) - μ - 2) = 0 := by
  have h : δ = 0 ∨ δ = 1 := by omega
  rw [spheroidalComplexRecurrenceC_def]
  rcases h with rfl | rfl
  · rw [show (↑(0 : ℕ) : ℂ) - μ - 2 + μ + 2 = 0 by push_cast; ring]
    simp
  · rw [show (↑(1 : ℕ) : ℂ) - μ - 2 + μ + 1 = 0 by push_cast; ring]
    simp

/-- In the integer-indexed recurrence, the coefficient coupling the last row below
the second-kind series to its first row vanishes. -/
theorem spheroidalRecurrenceC_below_secondKind (n m : ℕ) (γ2 : ℝ) :
    spheroidalRecurrenceC n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) = 0 := by
  have hdegree : (n : ℤ) + 2 * (-(((n + m) / 2 : ℕ) : ℤ) - 1) =
      (((n + m) % 2 : ℕ) : ℤ) - m - 2 := by omega
  have hdegree' : (n : ℂ) + 2 * ((-(((n + m) / 2 : ℕ) : ℤ) - 1 : ℤ) : ℂ) =
      (((n + m) % 2 : ℕ) : ℂ) - m - 2 := by exact_mod_cast hdegree
  have hz := spheroidalComplexRecurrenceC_eq n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1)
  rw [hdegree', spheroidalComplexRecurrenceC_boundary _ _ (by omega)] at hz
  exact_mod_cast hz.symm

/-- The first variation of the vanished upper coefficient is the coupling in
Falloon–Abbott–Wang (13), p. 5480, provided the two denominator factors are nonzero. -/
theorem hasDerivAt_spheroidalComplexRecurrenceC_boundary (μ γ2 : ℂ) {δ : ℕ} (hδ : δ ≤ 1)
    (h₁ : 2 * μ - 2 * δ - 1 ≠ 0) (h₂ : 2 * μ - 2 * δ + 1 ≠ 0) :
    HasDerivAt (fun ε : ℂ => spheroidalComplexRecurrenceC μ γ2 ((δ : ℂ) - μ - 2 + ε))
      ((-1 : ℂ) ^ δ * γ2 / ((2 * μ - 2 * δ - 1) * (2 * μ - 2 * δ + 1))) 0 := by
  let s : ℂ := (δ : ℂ) - μ - 2
  have hdegree : HasDerivAt (fun ε : ℂ => s + ε) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add s
  have hnum := (((hdegree.add_const μ).add_const 1).mul
    ((hdegree.add_const μ).add_const 2)).const_mul (-γ2)
  have hscaled := hdegree.const_mul 2
  have hden := (hscaled.add_const 3).mul (hscaled.add_const 5)
  have hprod : (2 * (s + 0) + 3) * (2 * (s + 0) + 5) =
      (2 * μ - 2 * δ - 1) * (2 * μ - 2 * δ + 1) := by dsimp [s]; ring
  have hzero : (s + 0 + μ + 1) * (s + 0 + μ + 2) = 0 := by
    have h : δ = 0 ∨ δ = 1 := by omega
    rcases h with rfl | rfl <;> dsimp [s] <;> ring
  have hsign : -γ2 * (1 * (s + 0 + μ + 2) + (s + 0 + μ + 1) * 1) =
      (-1 : ℂ) ^ δ * γ2 := by
    have h : δ = 0 ∨ δ = 1 := by omega
    rcases h with rfl | rfl <;> norm_num [s] <;> ring
  have hnonzero : (2 * (s + 0) + 3) * (2 * (s + 0) + 5) ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero h₁ h₂
  refine (hnum.div hden hnonzero).congr_deriv ?_
  simp only [Pi.mul_apply, hzero, hsign, hprod, mul_zero, zero_mul, sub_zero]
  field_simp

/-- The quotient of the upper coefficient by the degree perturbation tends to the
coupling coefficient in Falloon–Abbott–Wang (13), p. 5480. -/
theorem tendsto_spheroidalComplexRecurrenceC_boundary (μ γ2 : ℂ) {δ : ℕ} (hδ : δ ≤ 1)
    (h₁ : 2 * μ - 2 * δ - 1 ≠ 0) (h₂ : 2 * μ - 2 * δ + 1 ≠ 0) :
    Tendsto (fun ε : ℂ => spheroidalComplexRecurrenceC μ γ2 ((δ : ℂ) - μ - 2 + ε) / ε)
      (𝓝[≠] 0) (𝓝 ((-1 : ℂ) ^ δ * γ2 / ((2 * μ - 2 * δ - 1) * (2 * μ - 2 * δ + 1)))) := by
  simpa only [zero_add, add_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
    spheroidalComplexRecurrenceC_boundary μ γ2 hδ] using
      (hasDerivAt_spheroidalComplexRecurrenceC_boundary μ γ2 hδ h₁ h₂).tendsto_slope_zero

end DLMF.Spheroidal
