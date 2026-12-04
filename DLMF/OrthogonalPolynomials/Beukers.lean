/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Beukers integrals and integer linear forms in zeta of three

The supporting lemmas of Andrews, Askey and Roy, *Special Functions*, §7.7.
The final irrationality statement is already `irrational_riemannZeta_three`.
-/

public section

open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The monomial double integral on the diagonal. Andrews–Askey–Roy,
*Special Functions*, Lemma 7.7.3. -/
theorem integral_beukers_kernel_diagonal (r : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ r) =
      2 * ((riemannZeta 3).re - ∑ k ∈ Finset.Icc 1 r, (k : ℝ)⁻¹ ^ 3) := by
  sorry

/-- The off-diagonal monomial integral and its exact rational value.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.7.3. -/
theorem integral_beukers_kernel_off_diagonal {r s : ℕ} (hrs : s < r) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) * x ^ r * y ^ s) =
      (r - s : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (s + 1) r, (j : ℝ)⁻¹ ^ 2 := by
  sorry

/-- Integration by parts turns the shifted Legendre double integral into a positive
triple integral. Andrews–Askey–Roy, *Special Functions*, Lemmas 7.7.4–7.7.5. -/
theorem integral_beukers_eq_triple (n : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
      -Real.log (x * y) / (1 - x * y) *
        (legendrePolynomialP n (1 - 2 * x)).re *
        (legendrePolynomialP n (1 - 2 * y)).re) =
      ∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1, ∫ z : ℝ in Set.Ioo 0 1,
        (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n /
          (1 - (1 - x * y) * z) ^ (n + 1) := by
  sorry

/-- The sharp elementary bound on the quotient in Beukers's triple integral.
Andrews–Askey–Roy, *Special Functions*, proof of Lemma 7.7.5. -/
theorem beukers_quotient_le {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    x * (1 - x) * y * (1 - y) * z * (1 - z) /
      (1 - (1 - x * y) * z) ≤ (Real.sqrt 2 - 1) ^ 4 := by
  let u := Real.sqrt (x * y)
  let d := 1 - (1 - x * y) * z
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hz0 : 0 ≤ z := hz.1
  have hx1 : x ≤ 1 := hx.2
  have hy1 : y ≤ 1 := hy.2
  have hz1 : z ≤ 1 := hz.2
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
  have hu1 : u ≤ 1 := by
    have H : x * y ≤ 1 := mul_le_one₀ hx1 hy0 hy1
    dsimp [u]
    simpa using Real.sqrt_le_sqrt H
  have hxy : 2 * u ≤ x + y := by
    have hs : (2 * u) ^ 2 ≤ (x + y) ^ 2 := by nlinarith only [hu2, sq_nonneg (x - y)]
    have H := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (add_nonneg hx0 hy0)] at H
  have hD : 0 ≤ d := by
    dsimp [d]
    nlinarith only [sub_nonneg.mpr hz1, mul_nonneg (mul_nonneg hx0 hy0) hz0]
  have hc : 0 ≤ Real.sqrt 2 - 1 := by
    have H := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    simpa using sub_nonneg.mpr H
  have hc2 : (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) = 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases hD.eq_or_lt with hD | hD
  · rw [show (1 - (1 - x * y) * z) = 0 from hD.symm, div_zero]
    positivity
  have hZ : (1 + u) ^ 2 * (z * (1 - z)) ≤ d := by
    unfold d
    rw [← hu2]
    nlinarith only [sq_nonneg ((1 + u) * z - 1)]
  have hXY : (1 - x) * (1 - y) ≤ (1 - u) ^ 2 := by
    nlinarith only [hu2, hxy]
  have hS : u * (1 - u) ≤ (Real.sqrt 2 - 1) ^ 2 * (1 + u) := by
    nlinarith only [hc2, congrArg (fun t : ℝ => t * u) hc2,
      sq_nonneg (u - (Real.sqrt 2 - 1))]
  have hSq : (u * (1 - u)) ^ 2 ≤ ((Real.sqrt 2 - 1) ^ 2 * (1 + u)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu0 (sub_nonneg.mpr hu1)) hS 2
  have hT : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
  have hBound : (u * (1 - u)) ^ 2 * (z * (1 - z)) ≤ (Real.sqrt 2 - 1) ^ 4 * d := by
    calc
      _ ≤ ((Real.sqrt 2 - 1) ^ 2 * (1 + u)) ^ 2 * (z * (1 - z)) :=
        mul_le_mul_of_nonneg_right hSq hT
      _ = (Real.sqrt 2 - 1) ^ 4 * ((1 + u) ^ 2 * (z * (1 - z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  apply (div_le_iff₀ hD).mpr
  calc x * (1 - x) * y * (1 - y) * z * (1 - z) =
      (x * y * ((1 - x) * (1 - y))) * (z * (1 - z)) := by ring
    _ ≤ (x * y * (1 - u) ^ 2) * (z * (1 - z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY (mul_nonneg hx0 hy0)) hT
    _ = (u * (1 - u)) ^ 2 * (z * (1 - z)) := by rw [← hu2, mul_pow]
    _ ≤ _ := hBound

/-- Beukers's integrals are nonzero integer linear forms divided by `lcm(1,...,n)^3`,
with a geometric bound. Andrews–Askey–Roy, *Special Functions*, Lemmas 7.7.4–7.7.5. -/
theorem exists_integer_linear_form_beukers {n : ℕ} (hn : 0 < n) :
    ∃ A B : ℤ,
      (∫ x : ℝ in Set.Ioo 0 1, ∫ y : ℝ in Set.Ioo 0 1,
        -Real.log (x * y) / (1 - x * y) *
          (legendrePolynomialP n (1 - 2 * x)).re *
          (legendrePolynomialP n (1 - 2 * y)).re) =
        ((A : ℝ) + B * (riemannZeta 3).re) / (Nat.lcmUpto n : ℝ) ^ 3 ∧
      0 < |(A : ℝ) + B * (riemannZeta 3).re| ∧
      |(A : ℝ) + B * (riemannZeta 3).re| / (Nat.lcmUpto n : ℝ) ^ 3 <
        2 * (Real.sqrt 2 - 1) ^ (4 * n) * (riemannZeta 3).re := by
  sorry

/-- Arbitrarily small nonzero integer linear forms with an explicit geometric bound.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.7.1. -/
theorem exists_integer_linear_form_zeta_three_geometric (n : ℕ) :
    ∃ A B : ℤ, 0 < |(A : ℝ) + B * (riemannZeta 3).re| ∧
      |(A : ℝ) + B * (riemannZeta 3).re| ≤ 3 * (9 / 10 : ℝ) ^ n := by
  sorry

end DLMF.OrthogonalPolynomials
