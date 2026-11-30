/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Fourth McMahon reversion coefficient

Olver, *Asymptotics and Special Functions*, Chapter 1, §8.4, p. 21.
The source uses `ζ = z + a₀ + a₁/z + ⋯` and
`z = ζ - b₀ - b₁/ζ - ⋯`; `mcMahonSeries` stores the negative coefficients. The fourth
coefficient follows from the proved McMahon functional equation by coefficient extraction
and the degree-four truncation of formal substitution, using Mathlib power-series APIs.
-/

public noncomputable section

open PowerSeries

namespace Asymptotics

/-- The fourth coefficient for inversion of `ζ = z + a₀ + a₁/z + ⋯`.
Olver, Chapter 1, §8.4, p. 21.14, with the source's forward sign. -/
theorem mcMahonSeries_coeff_three {K : Type*} [NormedField K] [CharZero K] (P : K⟦X⟧) :
    coeff 3 (mcMahonSeries P) = -(coeff 0 P ^ 2 * coeff 1 P + coeff 1 P ^ 2 +
      2 * coeff 0 P * coeff 2 P + coeff 3 P) := by
  set D := mcMahonSeries P
  have hD0 : coeff 0 D = -coeff 0 P := (mcMahonSeries_coeff_le_two P).1
  have hD1 : coeff 1 D = -coeff 1 P := (mcMahonSeries_coeff_le_two P).2.1
  have hspec := (mcMahonSeries_spec P).2
  set V : K⟦X⟧ := (1 + X * D)⁻¹
  set Q : K⟦X⟧ := X * V
  have hQ0 : constantCoeff Q = 0 := by simp [Q]
  have hV0 : coeff 0 V = 1 := by simp [V]
  have hV1 : coeff 1 V = coeff 0 P := by
    have h1 : V * (1 + X * D) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
    have he := congrArg (coeff 1) h1
    simp [mul_add, coeff_mul, Finset.Nat.antidiagonal_succ, hV0, coeff_X] at he
    rw [← coeff_zero_eq_constantCoeff_apply, hD0] at he
    linear_combination he
  have hV2 : coeff 2 V = coeff 0 P ^ 2 + coeff 1 P := by
    have h2 : V * (1 + X * D) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
    have he := congrArg (coeff 2) h2
    simp [mul_add, coeff_mul, Finset.Nat.antidiagonal_succ, hV0, hV1, coeff_X] at he
    simp only [← coeff_zero_eq_constantCoeff_apply] at he
    rw [hD0, hD1] at he
    linear_combination he
  have hsub : ∀ n < 4, coeff n (P.subst Q) =
      coeff n (PowerSeries.C (coeff 0 P) + PowerSeries.C (coeff 1 P) * Q +
        PowerSeries.C (coeff 2 P) * Q ^ 2 + PowerSeries.C (coeff 3 P) * Q ^ 3) := by
    intro n hn
    have h := congrArg (fun q : Polynomial K => q.coeff n)
      (AsymptoticInversion.trunc_subst (P := P) hQ0 4)
    simp only [coeff_trunc, hn, ite_true] at h
    rw [h]
    simp [trunc_succ, Polynomial.aeval_monomial]
  have hc := congrArg (coeff 3) hspec
  rw [hc, map_neg, hsub 3 (by norm_num)]
  simp [Q, coeff_mul, Finset.Nat.antidiagonal_succ, hV0, hV1, hV2, pow_succ, coeff_X]
  simp only [← coeff_zero_eq_constantCoeff_apply]
  ring

end Asymptotics
