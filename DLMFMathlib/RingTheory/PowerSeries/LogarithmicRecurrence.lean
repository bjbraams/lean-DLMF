/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficient recurrences for formal logarithms and reciprocals

Olver, *Asymptotics and Special Functions*, Chapter 1, §8, pp. 19–22,
synopsis O-1.13. The logarithm is Mathlib's canonical `PowerSeries.logOf`.
The coefficient formulas follow from `(logOf P)' P = P'` and `P P⁻¹ = 1`.
The proofs use Mathlib's formal logarithm, chain rule, substitution homomorphism,
and reciprocal identity.
-/

@[expose] public noncomputable section

open Finset

namespace PowerSeries

/-- For a formal unit normalized to one, the derivative of its formal logarithm
multiplied by the unit is its formal derivative. -/
theorem derivative_logOf_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : R⟦X⟧) (hP : constantCoeff P = 1) :
    derivative (logOf P) * P = derivative P := by
  have hs : HasSubst (P - 1) := HasSubst.of_constantCoeff_zero' (by
    simp only [map_sub, map_one, hP, sub_self])
  have he := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := R))
  simp only [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at he
  rw [show (1 : R⟦X⟧) + (P - 1) = P by ring_nf] at he
  rw [logOf_eq, derivative_subst hs]
  calc
    _ = derivative (P - 1) * ((derivative (log R)).subst (P - 1) * P) := by ring_nf
    _ = derivative P := by rw [he, mul_one, map_sub, derivative_one, sub_zero]

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The coefficient recurrence obtained from `P (log P)' = P'`.
Olver, Chapter 1, §8, synopsis O-1.13. -/
theorem natCast_mul_coeff_logOf (P : K⟦X⟧) (hP : constantCoeff P = 1) (n : ℕ) :
    (n : K) * coeff n (logOf P) = (n : K) * coeff n P -
      ∑ j ∈ Icc 1 (n - 1), (j : K) * coeff j (logOf P) * coeff (n - j) P := by
  cases n with
  | zero => simp
  | succ m =>
    have he := congrArg (coeff m) (derivative_logOf_mul P hP)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_derivative] at he
    simp only [coeff_derivative, Nat.sub_self, coeff_zero_eq_constantCoeff, hP,
      mul_one] at he
    have hs : (∑ j ∈ Icc 1 m, (j : K) * coeff j (logOf P) * coeff (m + 1 - j) P) =
        ∑ k ∈ range m, coeff (k + 1) (logOf P) * (k + 1 : K) * coeff (m - k) P := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      apply sum_congr rfl
      intro k hk
      have hk' : k < m := mem_range.mp hk
      rw [show m + 1 - (1 + k) = m - k by omega]
      push_cast
      ring_nf
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [hs]
    linear_combination (norm := ring_nf) he

set_option linter.unusedSectionVars false in
/-- The reciprocal recurrence, indexed by positive first-factor degree.
Olver, Chapter 1, §8, synopsis O-1.13; equivalent to Mathlib `coeff_inv`.
The nonzero constant coefficient is precisely the formal unit condition. -/
theorem coeff_inv_eq_sum_Icc (P : K⟦X⟧) (hP : constantCoeff P ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    coeff n P⁻¹ = -(constantCoeff P)⁻¹ *
      ∑ j ∈ Icc 1 n, coeff j P * coeff (n - j) P⁻¹ := by
  have he := congrArg (coeff n) (PowerSeries.mul_inv_cancel P hP)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', coeff_one, ite_eq_right hn.ne'] at he
  simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff] at he
  have hs : (∑ j ∈ Icc 1 n, coeff j P * coeff (n - j) P⁻¹) =
      ∑ k ∈ range n, coeff (k + 1) P * coeff (n - (k + 1)) P⁻¹ := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    apply sum_congr rfl
    intro k hk
    simp only [add_comm]
  rw [hs]
  field_simp
  linear_combination (norm := ring_nf) he

end PowerSeries
