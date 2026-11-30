/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.LegendreAddition
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Explicit
import DLMF.Confluent.ProductsAddition
import DLMF.OrthogonalPolynomials.Mehler
import DLMF.OrthogonalPolynomials.ScalarSeries
import DLMF.OrthogonalPolynomials.Classical
import DLMFMathlib.Analysis.Complex.ScalarSeries
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.OrthogonalPolynomials.Series.Connection
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer linearization and convolution formulas

Linearization of Gegenbauer products (DLMF 18.18.22), the convolution and finite-sum identities
DLMF 18.18.29–18.18.40, and the regularized Jacobi generating function (DLMF 18.12.2). The
connection formulas, monomial expansions, Hermite linearization, Mehler's formula and the
Legendre addition theorem live in `DLMF.OrthogonalPolynomials.Series.Connection`.

## Main definitions

* `gegenbauerLinearizationSum`: the finite product expansion of two Gegenbauer polynomials.

## Main results

* `ultrasphericalPolynomial_linearization`: DLMF 18.18.22.

* `ultrasphericalPolynomial_convolution`, `ultrasphericalPolynomial_geometric_convolution`: DLMF
  18.18.29 and 18.18.30.
* `chebyshev_geometric_sum`, `chebyshevT_even_sum`, `chebyshevT_odd_sum`,
  `chebyshevU_even_sum`, `chebyshevU_odd_sum`: DLMF 18.18.31–18.18.35.
* `legendre_convolution`, `laguerrePolynomialL_sum`, `hermitePolynomialH_even_convolution`:
  DLMF 18.18.36, 18.18.37 and 18.18.40.
* `jacobi_regularized_generating_function`: DLMF 18.12.2.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Bessel

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials


/-- Multiplication by `2x` in the Gegenbauer basis, for positive degree. -/
theorem two_mul_x_ultrasphericalPolynomial {lam : ℂ} (hlam : 0 < lam.re) {d : ℕ}
    (hd : 0 < d) (x : ℂ) :
    2 * x * ultrasphericalPolynomial lam d x =
      (d + 1 : ℂ) / (lam + d) * ultrasphericalPolynomial lam (d + 1) x +
      (d + 2 * lam - 1) / (lam + d) * ultrasphericalPolynomial lam (d - 1) x := by
  have hn : lam + d ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hh := ultrasphericalPolynomial_recurrence (by linarith : -1 / 2 < lam.re) (d - 1) x
  rw [show d - 1 + 2 = d + 1 by omega, show d - 1 + 1 = d by omega,
    Nat.cast_sub (by omega : 1 ≤ d)] at hh
  push_cast at hh
  field_simp [hn]
  linear_combination -hh

/-- The finite product expansion with the second degree bounded by the first. -/
@[expose]
noncomputable def gegenbauerLinearizationSum (lam : ℂ) (m n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), gegenbauerProductCoeff lam (m - k) (n - k) k *
    ultrasphericalPolynomial lam (m + n - 2 * k) x

/-- `gegenbauerLinearizationSum` unfolds to its defining formula. -/
theorem gegenbauerLinearizationSum_def (lam : ℂ) (m n : ℕ) (x : ℂ) :
    gegenbauerLinearizationSum lam m n x =
      ∑ k ∈ Finset.range (n + 1), gegenbauerProductCoeff lam (m - k) (n - k) k *
          ultrasphericalPolynomial lam (m + n - 2 * k) x := rfl

/-- The finite coefficient sum obeys the Gegenbauer recurrence in its second degree. -/
theorem gegenbauerLinearizationSum_recurrence {lam : ℂ} (hlam : 0 < lam.re)
    {m n : ℕ} (hnm : n + 2 ≤ m) (x : ℂ) :
    (n + 2 : ℂ) * gegenbauerLinearizationSum lam m (n + 2) x =
      2 * (n + lam + 1) * x * gegenbauerLinearizationSum lam m (n + 1) x -
        (n + 2 * lam) * gegenbauerLinearizationSum lam m n x := by
  let T : ℕ → ℂ := fun k => gegenbauerProductCoeff lam (m - k) (n + 2 - k) k *
    ultrasphericalPolynomial lam (m + (n + 2) - 2 * k) x
  let U : ℕ → ℂ := fun k => gegenbauerProductCoeff lam (m - k) (n + 1 - k) k *
    ultrasphericalPolynomial lam (m + (n + 1) - 2 * k) x
  let V : ℕ → ℂ := fun k => gegenbauerProductCoeff lam (m - k) (n - k) k *
    ultrasphericalPolynomial lam (m + n - 2 * k) x
  let A : ℕ → ℂ := fun k => (n + lam + 1) * ((m + (n + 1) - 2 * k : ℕ) + 1) /
    (lam + (m + (n + 1) - 2 * k : ℕ)) * gegenbauerProductCoeff lam (m - k) (n + 1 - k) k *
      ultrasphericalPolynomial lam ((m + (n + 1) - 2 * k) + 1) x
  let B : ℕ → ℂ := fun k => (n + lam + 1) * ((m + (n + 1) - 2 * k : ℕ) + 2 * lam - 1) /
    (lam + (m + (n + 1) - 2 * k : ℕ)) * gegenbauerProductCoeff lam (m - k) (n + 1 - k) k *
      ultrasphericalPolynomial lam ((m + (n + 1) - 2 * k) - 1) x
  have hU (k : ℕ) (hk : k ∈ Finset.range (n + 2)) :
      2 * (n + lam + 1) * x * U k = A k + B k := by
    have hd : 0 < m + (n + 1) - 2 * k := by have := Finset.mem_range.mp hk; omega
    dsimp [U, A, B]
    have he := congrArg (fun v : ℂ => (n + lam + 1) *
      gegenbauerProductCoeff lam (m - k) (n + 1 - k) k *
          v) (two_mul_x_ultrasphericalPolynomial hlam hd x)
    linear_combination he
  have hhead : (n + 2 : ℂ) * T 0 = A 0 := by
    dsimp [T, A]
    have he := congrArg (fun v : ℂ => v * ultrasphericalPolynomial lam (m + (n + 2)) x)
      (gegenbauerProductCoeff_top hlam m (n + 1))
    rw [show m + (n + 1) + 1 = m + (n + 2) by omega]
    push_cast at he ⊢
    linear_combination he
  have htail : (n + 2 : ℂ) * T (n + 2) = B (n + 1) := by
    have hm : m - (n + 2) + 1 = m - (n + 1) := by omega
    dsimp [T, B]
    rw [Nat.sub_self, Nat.sub_self]
    have he := congrArg (fun v : ℂ => v * ultrasphericalPolynomial lam (m - (n + 2)) x)
      (gegenbauerProductCoeff_bottom hlam (m - (n + 2)) (n + 1))
    rw [hm] at he
    rw [show m + (n + 2) - 2 * (n + 2) = m - (n + 2) by omega,
      show m + (n + 1) - 2 * (n + 1) = m - (n + 1) by omega,
      show m - (n + 1) - 1 = m - (n + 2) by omega]
    push_cast [Nat.cast_sub (show n + 1 ≤ m by omega), Nat.cast_sub hnm] at he ⊢
    linear_combination he
  have hinner (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (n + 2 : ℂ) * T (j + 1) = A (j + 1) + B j - (n + 2 * lam) * V j := by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hM : m - (j + 1) = m - j - 1 := by omega
    have hN : n + 2 - (j + 1) = (n - j) + 1 := by omega
    have hN0 : n + 1 - (j + 1) = n - j := by omega
    have hM1 : m - j - 1 + 1 = m - j := by omega
    have hN1 : n - j + 1 = n + 1 - j := by omega
    have hd0 : m + (n + 1) - 2 * (j + 1) = (m - j - 1) + (n - j) := by omega
    have hd1 : m + (n + 1) - 2 * j = (m - j - 1) + (n - j) + 2 := by omega
    have hd2 : m + (n + 2) - 2 * (j + 1) = (m - j - 1) + (n - j) + 1 := by omega
    have hd3 : m + n - 2 * j = (m - j - 1) + (n - j) + 1 := by omega
    dsimp [T, A, B, V]
    rw [hM, hN, hN0, hd0, hd1, hd2, hd3,
      show ((m - j - 1) + (n - j) + 2) - 1 = (m - j - 1) + (n - j) + 1 by omega]
    rw [hN1]
    have he := congrArg (fun v : ℂ => v *
        ultrasphericalPolynomial lam ((m - j - 1) + (n - j) + 1) x)
      (gegenbauerProductCoeff_recurrence hlam (m - j - 1) (n - j) j)
    rw [hM1, hN1] at he
    push_cast [Nat.cast_sub hjn] at he ⊢
    linear_combination he
  change (n + 2 : ℂ) * (∑ k ∈ Finset.range (n + 2 + 1), T k) =
    2 * (n + lam + 1) * x * (∑ k ∈ Finset.range (n + 1 + 1), U k) -
      (n + 2 * lam) * ∑ k ∈ Finset.range (n + 1), V k
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hU]
  simp only [Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
  conv_rhs => lhs; lhs; rw [Finset.sum_range_succ']
  conv_rhs => lhs; rhs; rw [Finset.sum_range_succ]
  rw [hhead, htail]
  have hi := Finset.sum_congr rfl hinner
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hi
  linear_combination hi

/-- Gegenbauer products are the finite coefficient sums when the second degree is smaller. -/
theorem ultrasphericalPolynomial_product_eq_sum_of_le {lam : ℂ} (hlam : 0 < lam.re) (m n : ℕ)
    (hnm : n ≤ m) (x : ℂ) :
    ultrasphericalPolynomial lam m x * ultrasphericalPolynomial lam n x =
        gegenbauerLinearizationSum lam m n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gegenbauerLinearizationSum, gegenbauerProductCoeff_zero hlam]
  | one =>
    have hm : 0 < m := by omega
    have ht : gegenbauerProductCoeff lam m 1 0 = lam * (m + 1) / (lam + m) := by
      have he := gegenbauerProductCoeff_top hlam m 0
      rw [gegenbauerProductCoeff_zero hlam] at he
      norm_num at he
      linear_combination he
    have hb : gegenbauerProductCoeff lam (m - 1) 0 1 =
        lam * (m + 2 * lam - 1) / (lam + m) := by
      have he := gegenbauerProductCoeff_bottom hlam (m - 1) 0
      rw [gegenbauerProductCoeff_zero hlam] at he
      norm_num at he
      push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at he
      convert he using 1; ring
    have he := two_mul_x_ultrasphericalPolynomial hlam hm x
    rw [ultrasphericalPolynomial_one_eq (by linarith : -1 / 2 < lam.re)]
    unfold gegenbauerLinearizationSum
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Nat.mul_zero, Nat.mul_one, Nat.cast_zero, Nat.cast_one]
    rw [ht, hb, show m + 1 - 2 = m - 1 by omega]
    linear_combination lam * he
  | more n ih0 ih1 =>
    have h0 := ih0 (by omega : n ≤ m)
    have h1 := ih1 (by omega : n + 1 ≤ m)
    have hS := gegenbauerLinearizationSum_recurrence hlam hnm x
    rw [← h0, ← h1] at hS
    have hC := ultrasphericalPolynomial_recurrence (by linarith : -1 / 2 < lam.re) n x
    have hn : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    apply mul_left_cancel₀ hn
    linear_combination ultrasphericalPolynomial lam m x * hC - hS

/-- Symmetry of the coefficient in the two gap indices. -/
theorem gegenbauerProductCoeff_swap (lam : ℂ) (a b k : ℕ) :
    gegenbauerProductCoeff lam a b k = gegenbauerProductCoeff lam b a k := by
  unfold gegenbauerProductCoeff
  rw [Nat.add_comm b a]
  ring

/-- Match the gap-index coefficient to the DLMF normalization. -/
theorem gegenbauerProductCoeff_eq (lam : ℂ) {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    gegenbauerProductCoeff lam (m - k) (n - k) k =
      (m + n + lam - 2 * k) * (m + n - 2 * k).factorial /
        ((m + n + lam - k) * k.factorial * (m - k).factorial * (n - k).factorial) *
        (pochhammer lam k * pochhammer lam (m - k) * pochhammer lam (n - k) *
            pochhammer (2 * lam) (m + n - k) /
          (pochhammer lam (m + n - k) * pochhammer (2 * lam) (m + n - 2 * k))) := by
  unfold gegenbauerProductCoeff
  rw [show (m - k) + (n - k) = m + n - 2 * k by omega,
    show m + n - 2 * k + k = m + n - k by omega]
  push_cast [Nat.cast_sub hkm, Nat.cast_sub hkn]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The linearization formula for products of ultraspherical polynomials, for `0 < lam` (DLMF
18.18.22): `ultrasphericalPolynomial lam m x * ultrasphericalPolynomial lam n x = ∑ k ∈
Finset.range (min m n + 1), (m + n + (lam : ℂ) - 2 * k) * (m + n - 2 * k).factorial / ((m + n +
lam - k) * k.factorial * (m - k).factorial * (n - k).factorial) * (pochhammer lam k * pochhammer
lam (m - k) * pochhammer lam (n - k) * pochhammer (2 * lam) (m + n - k) / (pochhammer lam (m + n
- k) * pochhammer (2 * lam) (m + n - 2 * k))) * ultrasphericalPolynomial lam (m + n - 2 * k) x`. -/
@[dlmf 18.18.E22]
theorem ultrasphericalPolynomial_linearization {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) (x : ℂ) :
    ultrasphericalPolynomial lam m x * ultrasphericalPolynomial lam n x = ∑ k ∈
        Finset.range (min m n + 1),
      (m + n + (lam : ℂ) - 2 * k) * (m + n - 2 * k).factorial /
      ((m + n + lam - k) * k.factorial * (m - k).factorial * (n - k).factorial) *
      (pochhammer lam k * pochhammer lam (m - k) * pochhammer lam (n - k) *
          pochhammer (2 * lam) (m + n - k) /
       (pochhammer lam (m + n - k) * pochhammer (2 * lam) (m + n - 2 * k)))
           * ultrasphericalPolynomial lam (m + n - 2 * k) x := by
  have hl : 0 < (lam : ℂ).re := by simpa using hlam
  have he : ultrasphericalPolynomial lam m x * ultrasphericalPolynomial lam n x =
      ∑ k ∈ Finset.range (min m n + 1), gegenbauerProductCoeff lam (m - k) (n - k) k *
        ultrasphericalPolynomial lam (m + n - 2 * k) x := by
    rcases le_total n m with hnm | hmn
    · rw [min_eq_right hnm]
      exact ultrasphericalPolynomial_product_eq_sum_of_le hl m n hnm x
    · rw [min_eq_left hmn, mul_comm]
      have hh := ultrasphericalPolynomial_product_eq_sum_of_le hl n m hmn x
      simpa only [gegenbauerLinearizationSum, gegenbauerProductCoeff_swap (lam : ℂ),
          Nat.add_comm n m] using hh
  rw [he]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [gegenbauerProductCoeff_eq (lam : ℂ) hkm hkn]

/-- A convolution sum of ultraspherical polynomials, for `0 < lam.re` and `0 < μ.re` (DLMF
18.18.29): `∑ k ∈ Finset.range (n + 1), ultrasphericalPolynomial lam k x *
ultrasphericalPolynomial μ (n - k) x = ultrasphericalPolynomial (lam + μ) n x`. -/
@[dlmf 18.18.E29]
theorem ultrasphericalPolynomial_convolution {lam μ : ℂ} (hlam : 0 < lam.re) (hμ : 0 < μ.re)
    (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        ultrasphericalPolynomial lam k x * ultrasphericalPolynomial μ (n - k) x =
            ultrasphericalPolynomial (lam + μ) n x := by
  obtain ⟨w, hw, rfl⟩ := exists_eq_half_add_recip x
  have h1 : -1 / 2 < lam.re := by linarith
  have h2 : -1 / 2 < μ.re := by linarith
  have h3 : -1 / 2 < (lam + μ).re := by rw [Complex.add_re]; linarith
  simp_rw [ultrasphericalPolynomial_eq_coeff_gegenbauerSeries h1 hw,
      ultrasphericalPolynomial_eq_coeff_gegenbauerSeries h2 hw,
    ultrasphericalPolynomial_eq_coeff_gegenbauerSeries h3 hw]
  exact sum_coeff_mul_coeff_gegenbauerSeries lam μ w n

/-- A weighted geometric convolution sum of ultraspherical polynomials, for `0 < lam.re` (DLMF
18.18.30): `∑ k ∈ Finset.range (n + 1), (k + 2 * lam) / (2 * lam) * ultrasphericalPolynomial lam
k x * x ^ (n - k) = ultrasphericalPolynomial (lam + 1) n x`. -/
@[dlmf 18.18.E30]
theorem ultrasphericalPolynomial_geometric_convolution {lam : ℂ} (hlam : 0 < lam.re)
    (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (k + 2 * lam) / (2 * lam) *
        ultrasphericalPolynomial lam k x * x ^ (n - k) =
      ultrasphericalPolynomial (lam + 1) n x := by
  obtain ⟨w, hw, rfl⟩ := exists_eq_half_add_recip x
  have h1 : -1 / 2 < lam.re := by linarith
  have h2 : -1 / 2 < (lam + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hlam0 : lam ≠ 0 := fun h => by rw [h, Complex.zero_re] at hlam; exact lt_irrefl _ hlam
  simp_rw [ultrasphericalPolynomial_eq_coeff_gegenbauerSeries h1 hw,
      ultrasphericalPolynomial_eq_coeff_gegenbauerSeries h2 hw]
  exact sum_weighted_coeff_gegenbauerSeries hlam0 hw n

/-- `U_{n+2} = 2 T_{n+2} + U_n`. -/
theorem chebyshevU_eq_two_T_add_U (n : ℕ) (x : ℂ) :
    (Chebyshev.U ℂ (n + 2)).eval x =
      2 * (Chebyshev.T ℂ (n + 2)).eval x + (Chebyshev.U ℂ n).eval x := by
  have hT := congrArg (fun p : ℂ[X] => p.eval x)
    (Chebyshev.T_eq_X_mul_U_sub_U (R := ℂ) n)
  have hU := congrArg (fun p : ℂ[X] => p.eval x)
    (Chebyshev.U_add_two (R := ℂ) n)
  simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at hT hU
  linear_combination hU - 2 * hT

/-- A geometric convolution sum of Chebyshev polynomials (DLMF 18.18.31): `∑ k ∈ Finset.range (n +
1), (Chebyshev.T ℂ k).eval x * x ^ (n - k) = (Chebyshev.U ℂ n).eval x`. -/
@[dlmf 18.18.E31]
theorem chebyshev_geometric_sum (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℂ k).eval x * x ^ (n - k) =
      (Chebyshev.U ℂ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℂ k).eval x * x ^ (n + 1 - k) =
        x * ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℂ k).eval x * x ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      ring
    rw [hsum, ih]
    have h := congrArg (Polynomial.eval x) (Chebyshev.U_eq_X_mul_U_add_T ℂ n)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at h
    push_cast
    linear_combination -h

/-- The sum of even-degree Chebyshev polynomials `T_{2k}` (DLMF 18.18.32): `2 * ∑ k ∈ Finset.range
(n + 1), (Chebyshev.T ℂ (2 * k)).eval x = 1 + (Chebyshev.U ℂ (2 * n)).eval x`. -/
@[dlmf 18.18.E32]
theorem chebyshevT_even_sum (n : ℕ) (x : ℂ) :
    2 * ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℂ (2 * k)).eval x =
      1 + (Chebyshev.U ℂ (2 * n)).eval x := by
  induction n with
  | zero =>
    simp [Chebyshev.T_zero, Chebyshev.U_zero]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hU := chebyshevU_eq_two_T_add_U (2 * n) x
    have hU' : (Chebyshev.U ℂ (2 * (n + 1))).eval x =
        2 * (Chebyshev.T ℂ (2 * (n + 1))).eval x + (Chebyshev.U ℂ (2 * n)).eval x := by
      convert hU <;> (push_cast; ring)
    simp only [Nat.cast_succ] at hU' ⊢
    rw [hU']
    ring

/-- The sum of odd-degree Chebyshev polynomials `T_{2k+1}` (DLMF 18.18.33): `2 * ∑ k ∈ Finset.range
(n + 1), (Chebyshev.T ℂ (2 * k + 1)).eval x = (Chebyshev.U ℂ (2 * n + 1)).eval x`. -/
@[dlmf 18.18.E33]
theorem chebyshevT_odd_sum (n : ℕ) (x : ℂ) :
    2 * ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℂ (2 * k + 1)).eval x =
      (Chebyshev.U ℂ (2 * n + 1)).eval x := by
  induction n with
  | zero => simp [Chebyshev.T_one, Chebyshev.U_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := congrArg (Polynomial.eval x) (Chebyshev.two_mul_T_eq_U_sub_U ℂ (2 * n + 1))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat] at h
    rw [show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) + 1 + 2 by push_cast; ring]
    linear_combination h

/-- The sum of even-degree Chebyshev polynomials `U_{2k}` (DLMF 18.18.34): `2 * (1 - x ^ 2) * ∑ k ∈
Finset.range (n + 1), (Chebyshev.U ℂ (2 * k)).eval x = 1 - (Chebyshev.T ℂ (2 * n + 2)).eval x`. -/
@[dlmf 18.18.E34]
theorem chebyshevU_even_sum (n : ℕ) (x : ℂ) :
    2 * (1 - x ^ 2) * ∑ k ∈ Finset.range (n + 1), (Chebyshev.U ℂ (2 * k)).eval x =
      1 - (Chebyshev.T ℂ (2 * n + 2)).eval x := by
  induction n with
  | zero =>
    simp [Chebyshev.T_two]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := congrArg (Polynomial.eval x)
      (Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℂ (2 * n + 2))
    have h2 := congrArg (Polynomial.eval x) (Chebyshev.T_add_two ℂ (2 * n + 2))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at h1 h2
    rw [show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring]
    linear_combination 2 * h1 - h2

/-- The sum of odd-degree Chebyshev polynomials `U_{2k+1}` (DLMF 18.18.35): `2 * (1 - x ^ 2) * ∑ k ∈
Finset.range (n + 1), (Chebyshev.U ℂ (2 * k + 1)).eval x = x - (Chebyshev.T ℂ (2 * n + 3)).eval
x`. -/
@[dlmf 18.18.E35]
theorem chebyshevU_odd_sum (n : ℕ) (x : ℂ) :
    2 * (1 - x ^ 2) * ∑ k ∈ Finset.range (n + 1), (Chebyshev.U ℂ (2 * k + 1)).eval x =
      x - (Chebyshev.T ℂ (2 * n + 3)).eval x := by
  induction n with
  | zero =>
    have h := congrArg (Polynomial.eval x) (Chebyshev.T_add_two ℂ 1)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_ofNat] at h
    norm_num [Chebyshev.T_two, Chebyshev.T_one] at h
    simp [Chebyshev.U_one]
    rw [h]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := congrArg (Polynomial.eval x)
      (Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℂ (2 * n + 3))
    have h2 := congrArg (Polynomial.eval x) (Chebyshev.T_add_two ℂ (2 * n + 3))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at h1 h2
    rw [show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) + 3 by push_cast; ring,
      show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) + 3 = 2 * (n : ℤ) + 3 + 2 by push_cast; ring]
    linear_combination 2 * h1 - h2

/-- The convolution sum of Legendre polynomials (DLMF 18.18.36): `∑ k ∈ Finset.range (n + 1),
legendrePolynomialP k x * legendrePolynomialP (n - k) x = (Chebyshev.U ℂ n).eval x`. -/
@[dlmf 18.18.E36]
theorem legendre_convolution (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        legendrePolynomialP k x * legendrePolynomialP (n - k) x = (Chebyshev.U ℂ n).eval x := by
  simp_rw [legendre_eq_ultrasphericalPolynomial]
  rw [ultrasphericalPolynomial_convolution (by norm_num) (by norm_num),
      eval_U_eq_ultrasphericalPolynomial]
  norm_num

/-- The sum of Laguerre polynomials `∑_{k ≤ n} L_k^{(α)} = L_n^{(α + 1)}` (DLMF 18.18.37): `∑ k ∈
Finset.range (n + 1), laguerreExtended α k x = laguerreExtended (α + 1) n x`. -/
@[dlmf 18.18.E37]
theorem laguerrePolynomialL_sum (α : ℂ) (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), laguerreExtended α k x = laguerreExtended (α + 1) n x := by
  -- the polynomial identity in `α` is proved for `Re α > 0` and extended by analyticity
  have hana : ∀ m : ℕ, AnalyticOnNhd ℂ (fun a : ℂ => laguerreExtended a m x) Set.univ := by
    intro m a _
    unfold laguerreExtended
    refine Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun k _ => ?_
    have h : AnalyticAt ℂ (fun a : ℂ => pochhammer (a + k + 1) (m - k)) a :=
      (((Polynomial.differentiable (ascPochhammer ℂ (m - k))).comp
        ((differentiable_id.add_const _).add_const _))).analyticAt a
    exact (h.div_const).mul analyticAt_const
  have key : (fun a : ℂ => ∑ k ∈ Finset.range (n + 1), laguerreExtended a k x) =
      fun a => laguerreExtended (a + 1) n x := by
    refine DLMF.Hypergeometric.eq_of_eqOn_re_pos ?_ ?_ ?_
    · intro a _
      exact Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun k _ => hana k a (Set.mem_univ a)
    · intro a _
      exact ((hana n) (a + 1) (Set.mem_univ _)).comp (f := fun a : ℂ => a + 1) (by fun_prop)
    intro a ha
    have h1 : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
      simp only [Complex.add_re, Complex.one_re]
      linarith)
    have h2 : ∀ k : ℕ, a + 1 + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
      simp only [Complex.add_re, Complex.one_re]
      linarith)
    have ha' : -1 < a.re := by linarith
    simp only [laguerreExtended_eq h1, laguerreExtended_eq h2]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, laguerrePolynomialL_raise_parameter ha']
      ring
  exact congrFun key α

/-- A binomial convolution of even-degree Hermite polynomials (DLMF 18.18.40): `∑ k ∈ Finset.range
(n + 1), (n.choose k : ℂ) * (aeval x (hermitePolynomialH (2 * k)) : ℂ) * aeval y
(hermitePolynomialH (2 * n - 2 * k)) = (-1 : ℂ) ^ n * 2 ^ (2 * n) * n.factorial *
laguerrePolynomialL 0 n (x ^ 2 + y ^ 2)`. -/
@[dlmf 18.18.E40]
theorem hermitePolynomialH_even_convolution (n : ℕ) (x y : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (aeval x (hermitePolynomialH (2 * k)) : ℂ) *
      aeval y (hermitePolynomialH (2 * n - 2 * k)) = (-1 : ℂ) ^ n * 2 ^ (2 * n) * n.factorial
          * laguerrePolynomialL 0 n (x ^ 2 + y ^ 2) := by
  have hc : ∀ k : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have hc0 : ∀ k : ℕ, (0 : ℂ) + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have hadd := laguerrePolynomialL_addition (-1 / 2) (-1 / 2) (x ^ 2) (y ^ 2) n
  rw [show (-1 / 2 : ℂ) + -1 / 2 + 1 = 0 by ring, laguerreExtended_eq hc0] at hadd
  rw [hadd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega, hermitePolynomialH_even_eq_laguerrePolynomialL,
    hermitePolynomialH_even_eq_laguerrePolynomialL, laguerreExtended_eq hc, laguerreExtended_eq hc,
    Nat.cast_choose ℂ hkn]
  have h1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow1 : (-1 : ℂ) ^ n = (-1) ^ k * (-1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hpow2 : (2 : ℂ) ^ (2 * n) = 2 ^ (2 * k) * 2 ^ (2 * (n - k)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow1, hpow2]
  field_simp

/-- The regularized `₀F₁` series converges absolutely everywhere. -/
theorem summable_norm_regularized0F1 (c w : ℂ) :
    Summable fun n : ℕ => ‖regularizedHGFunCoeff (∅ : Multiset ℂ) {c} n * w ^ n‖ := by
  have hr : (FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff ∅ {c})).radius = ⊤ :=
    top_le_iff.mp (hasFPowerSeriesOnBall_regularized0F1 c).r_le
  have := (FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff ∅ {c})).summable_norm_mul_pow
    (r := ‖w‖₊) (by rw [hr]; exact ENNReal.coe_lt_top)
  simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using this

/-- `(a)ₖ / Γ(a + k) = 1 / Γ(a)` away from the poles of `Γ`. -/
theorem pochhammer_div_Gamma_add_nat {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) (k : ℕ) :
    pochhammer a k / Complex.Gamma (a + k) = 1 / Complex.Gamma a := by
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := k) a ha
  have hG : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero ha
  rw [pochhammer, ← h]
  have hGk : Complex.Gamma (a + k) ≠ 0 := Complex.Gamma_ne_zero fun m hm =>
    ha (m + k) (by push_cast; linear_combination hm)
  field_simp

/-- The series with terms
`(fun n : ℕ => jacobiPolynomialP α β n x / (Gamma (n + α + 1) * Gamma (n + β + 1)) * z ^ n)`
converges to `(regularizedHGFun (∅ : Multiset ℂ) {α + 1} ((x - 1) * z / 2) * regularizedHGFun (∅ :
Multiset ℂ) {β + 1} ((x + 1) * z / 2))`. -/
@[dlmf 18.12.E2]
theorem jacobi_regularized_generating_function {α β : ℂ} (hα : -1 < α.re)
    (hβ : -1 < β.re) (x z : ℂ) :
    HasSum (fun n : ℕ => jacobiPolynomialP α β n x /
        (Gamma (n + α + 1) * Gamma (n + β + 1)) * z ^ n)
      (regularizedHGFun (∅ : Multiset ℂ) {α + 1} ((x - 1) * z / 2) *
       regularizedHGFun (∅ : Multiset ℂ) {β + 1} ((x + 1) * z / 2)) := by
  set u := (x - 1) * z / 2
  set v := (x + 1) * z / 2
  have hu := summable_norm_regularized0F1 (α + 1) u
  have hv := summable_norm_regularized0F1 (β + 1) v
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hv hu
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hv hu).of_norm.hasSum
  rw [← hprod, ((hasFPowerSeriesOnBall_regularized0F1 (β + 1)).hasSum_mul_pow
      (by simp)).tsum_eq, ((hasFPowerSeriesOnBall_regularized0F1 (α + 1)).hasSum_mul_pow
      (by simp)).tsum_eq] at hsum
  rw [mul_comm]
  refine hsum.congr_fun fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, jacobi_binomial_sum hα, Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hA : pochhammer (α + n - k + 1) k / Gamma (n + α + 1) = 1 / Gamma (α + 1 + (n - k : ℕ)) := by
    have := pochhammer_div_Gamma_add_nat (a := α + 1 + (n - k : ℕ))
        (Complex.ne_neg_natCast_of_re_pos (by
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
      linarith [(Nat.cast_nonneg (α := ℝ) (n - k))])) k
    rw [← this]
    congr 1
    · congr 1; push_cast [Nat.cast_sub hkn]; ring
    · congr 1; push_cast [Nat.cast_sub hkn]; ring
  have hB : pochhammer (β + k + 1) (n - k) / Gamma (n + β + 1) = 1 / Gamma (β + 1 + k) := by
    have := pochhammer_div_Gamma_add_nat (a := β + 1 + k) (Complex.ne_neg_natCast_of_re_pos (by
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
      linarith [(Nat.cast_nonneg (α := ℝ) k)])) (n - k)
    rw [← this]
    congr 1
    · congr 1; ring
    · congr 1; push_cast [Nat.cast_sub hkn]; ring
  simp only [regularizedHGFunCoeff_empty]
  have hGA : Gamma (n + α + 1) ≠ 0 := Complex.Gamma_ne_zero (Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg (α := ℝ) n)]))
  have hGB : Gamma (n + β + 1) ≠ 0 := Complex.Gamma_ne_zero (Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg (α := ℝ) n)]))
  rw [div_eq_iff hGA] at hA
  rw [div_eq_iff hGB] at hB
  have hzn : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have h2n : (2 : ℂ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hA, hB, hzn, h2n]
  simp only [u, v, div_pow, mul_pow]
  field_simp

end DLMF.OrthogonalPolynomials
end
end
