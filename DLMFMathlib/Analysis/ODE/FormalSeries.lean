/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.BigOperators.Fin


import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
# Coefficient equations for ordinary and Frobenius solutions

Andrews, Askey and Roy, *Special Functions*, Appendix F, equations (F.1.4) and
(F.2.3). The formal identities are independent of analytic convergence. The
convergent majorant estimates are in `FrobeniusMajorants`.
-/

@[expose] public section

namespace PowerSeries

/-- Taylor coefficients of a second-order ordinary differential equation obey the
convolution recurrence. Andrews–Askey–Roy, *Special Functions*, Appendix F,
equation (F.1.4) (synopsis AAR-F.1–F.3). -/
theorem coeff_ordinary_second_order {K : Type*} [Field K] [CharZero K]
    (B C Y : PowerSeries K)
    (hY : derivative (derivative Y) = B * derivative Y + C * Y) (n : ℕ) :
    (n + 2 : K) * (n + 1) * coeff (n + 2) Y =
      ∑ j ∈ Finset.range (n + 1),
        (((n - j + 1 : ℕ) : K) * coeff j B * coeff (n - j + 1) Y +
          coeff j C * coeff (n - j) Y) := by
  have h := congrArg (coeff n) hY
  simp only [map_add, coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  push_cast at h
  calc
    (n + 2 : K) * (n + 1) * coeff (n + 2) Y =
        (coeff (n + 1 + 1) Y * (n + 1 + 1)) * (n + 1) := by ring
    _ = _ := h
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring

/-- The constant coefficient of the Frobenius-transformed equation forces the indicial
polynomial to vanish. Andrews–Askey–Roy, *Special Functions*, Appendix F,
§F.2 (synopsis AAR-F.1–F.3). -/
theorem indicial_eq_zero_of_formal_frobenius {K : Type*} [Field K] [CharZero K]
    (P Q Y : PowerSeries K) (r : K) (hY₀ : coeff 0 Y ≠ 0)
    (hY : X ^ 2 * derivative (derivative Y) +
      X * (C (2 * r) + P) * derivative Y +
        (C (r * (r - 1)) + C r * P + Q) * Y = 0) :
    r * (r - 1) + coeff 0 P * r + coeff 0 Q = 0 := by
  have h := congrArg (constantCoeff (R := K)) hY
  have hc : (r * (r - 1) + r * coeff 0 P + coeff 0 Q) * coeff 0 Y = 0 := by
    simpa only [map_add, map_mul, map_pow, constantCoeff_X, constantCoeff_C,
      constantCoeff_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add,
      coeff_zero_eq_constantCoeff_apply] using h
  have hp := (mul_eq_zero.mp hc).resolve_right hY₀
  simpa only [mul_comm (coeff 0 P) r] using hp

/-- Higher Frobenius coefficients satisfy the exact shifted-indicial recurrence.
Andrews–Askey–Roy, *Special Functions*, Appendix F, equation (F.2.3)
(synopsis AAR-F.1–F.3). No nonresonance hypothesis is needed for this identity. -/
theorem coeff_formal_frobenius {K : Type*} [Field K] [CharZero K]
    (P Q Y : PowerSeries K) (r : K)
    (hY : X ^ 2 * derivative (derivative Y) +
      X * (C (2 * r) + P) * derivative Y +
        (C (r * (r - 1)) + C r * P + Q) * Y = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ((r + n) * (r + n - 1) + coeff 0 P * (r + n) + coeff 0 Q) * coeff n Y =
      -(∑ j ∈ Finset.Icc 1 n,
        (coeff j P * (r + n - j) + coeff j Q) * coeff (n - j) Y) := by
  have hX1 (k : ℕ) : coeff k (X * derivative Y) = (k : K) * coeff k Y := by
    cases k with
    | zero => simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X,
        zero_mul, Nat.cast_zero]
    | succ k =>
      rw [← pow_one (X : PowerSeries K), coeff_X_pow_mul, coeff_derivative]
      push_cast
      ring
  have hX2 (k : ℕ) : coeff k (X ^ 2 * derivative (derivative Y)) =
      (k : K) * ((k : K) - 1) * coeff k Y := by
    rcases k with _ | _ | k
    · norm_num [coeff_X_pow_mul']
    · norm_num [coeff_X_pow_mul']
    · rw [show k + 1 + 1 = k + 2 by omega, coeff_X_pow_mul, coeff_derivative,
        coeff_derivative]
      push_cast
      ring
  have hZ (k : ℕ) : coeff k (X * derivative Y + C r * Y) = (r + k) * coeff k Y := by
    rw [map_add, hX1, coeff_C_mul]
    ring
  have heq : X ^ 2 * derivative (derivative Y) + C (2 * r) * (X * derivative Y) +
      C (r * (r - 1)) * Y + P * (X * derivative Y + C r * Y) + Q * Y = 0 := by
    calc
      _ = X ^ 2 * derivative (derivative Y) + X * (C (2 * r) + P) * derivative Y +
          (C (r * (r - 1)) + C r * P + Q) * Y := by ring
      _ = 0 := hY
  have hc := congrArg (coeff n) heq
  simp only [map_add] at hc
  rw [hX2, coeff_C_mul, hX1, coeff_C_mul] at hc
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hZ, map_zero] at hc
  let f := fun j : ℕ => (coeff j P * (r + n - j) + coeff j Q) * coeff (n - j) Y
  have hsum : (∑ j ∈ Finset.range (n + 1), coeff j P * ((r + (n - j : ℕ)) *
      coeff (n - j) Y)) + (∑ j ∈ Finset.range (n + 1), coeff j Q * coeff (n - j) Y) =
      ∑ j ∈ Finset.range (n + 1), f j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Nat.cast_sub hjn]
    dsimp only [f]
    ring
  have hc' : (r + n) * (r + n - 1) * coeff n Y +
      (∑ j ∈ Finset.range (n + 1), f j) = 0 := by
    calc
      _ = (n : K) * ((n : K) - 1) * coeff n Y + (2 * r) * ((n : K) * coeff n Y) +
          r * (r - 1) * coeff n Y +
          (∑ j ∈ Finset.range (n + 1), coeff j P * ((r + (n - j : ℕ)) * coeff (n - j) Y)) +
          (∑ j ∈ Finset.range (n + 1), coeff j Q * coeff (n - j) Y) := by
        rw [← hsum]
        ring
      _ = 0 := hc
  have hpos : 0 < n + 1 := lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_succ_of_le hn)
  have hsplit : (∑ j ∈ Finset.range (n + 1), f j) =
      f 0 + ∑ j ∈ Finset.Icc 1 n, f j := by
    rw [Finset.sum_range_eq_add_Ico f hpos, Finset.Ico_add_one_right_eq_Icc]
  rw [hsplit] at hc'
  have hf0 : f 0 = (coeff 0 P * (r + n) + coeff 0 Q) * coeff n Y := by
    simp only [f, Nat.cast_zero, sub_zero, Nat.sub_zero]
  rw [hf0] at hc'
  linear_combination hc'

end PowerSeries
