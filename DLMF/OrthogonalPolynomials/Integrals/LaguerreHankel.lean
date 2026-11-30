/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.Bessel.IntegralTransforms
import DLMF.OrthogonalPolynomials.LaguerreSeries
import DLMF.OrthogonalPolynomials.Classical
import DLMF.Confluent.Continuation
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Laguerre–Bessel transforms and Hankel eigenfunctions

Temme, *Special Functions* (1996), Exercise 9.8, pp. 250–251.
The polynomial continuation retains complex parameters below the usual
orthogonality range whenever the integral still converges. The Gamma-weighted regularized Bessel
kernel and Kummer's transformation give the first integral with absolute convergence. A finite
alternating Laguerre change of scale follows from DLMF 18.18.12 by parameter continuation and gives
the
Hankel eigenfunction formula.
-/

public noncomputable section
open Complex MeasureTheory Set DLMF.Bessel DLMF.Confluent DLMF.Hypergeometric
namespace DLMF.OrthogonalPolynomials

/-- Alternating change of scale for the polynomial continuation of Laguerre polynomials.
This follows from DLMF 18.18.12 at dilation two by entire continuation in the parameter. -/
theorem LaguerreHankel.sum_neg_two_pow_mul_laguerreExtended (α : ℂ) (n : ℕ) (y : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (-2 : ℂ) ^ k *
      pochhammer (α + k + 1) (n - k) / (n - k).factorial * laguerreExtended α k y =
        (-1 : ℂ) ^ n * laguerreExtended α n (2 * y) := by
  have hregular {a : ℂ} (ha : -1 < a.re) :
      ∑ k ∈ Finset.range (n + 1), (-2 : ℂ) ^ k *
        pochhammer (a + k + 1) (n - k) / (n - k).factorial * laguerreExtended a k y =
          (-1 : ℂ) ^ n * laguerreExtended a n (2 * y) := by
    have hc : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
    have hp (k : ℕ) : pochhammer (a + 1) k ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat hc k
    have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h := laguerrePolynomialL_multiplication ha 2 y n
    have hval : laguerrePolynomialL a n 0 ≠ 0 := by
      rw [laguerrePolynomialL_at_zero]
      exact div_ne_zero (hp n) (hf n)
    have he := congrArg (fun z : ℂ => (-1) ^ n * (z * laguerrePolynomialL a n 0)) h
    simp only [div_mul_cancel₀ _ hval, Finset.mul_sum, Finset.sum_mul] at he
    simp only [laguerreExtended_eq hc]
    rw [he]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpoch : pochhammer (a + 1) n =
        pochhammer (a + 1) k * pochhammer (a + k + 1) (n - k) := by
      rw [show a + (k : ℂ) + 1 = a + 1 + k by ring, ← pochhammer_add,
        Nat.add_sub_of_le hkn]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k := by
      have hpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      rw [hpow, mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [laguerrePolynomialL_at_zero, laguerrePolynomialL_at_zero,
      Nat.cast_choose ℂ hkn, hpoch, show (1 : ℂ) - 2 = -1 by norm_num,
      show (-2 : ℂ) ^ k = (-1 : ℂ) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    field_simp [hp, hf]
    linear_combination -pochhammer (a + k + 1) (n - k) *
      laguerrePolynomialL a k y * hsign
  refine eq_of_differentiable_of_re_gt
    (f := fun a => ∑ k ∈ Finset.range (n + 1), (-2 : ℂ) ^ k *
      pochhammer (a + k + 1) (n - k) / (n - k).factorial * laguerreExtended a k y)
    (g := fun a => (-1 : ℂ) ^ n * laguerreExtended a n (2 * y)) ?_ ?_ ?_ α
  · refine Differentiable.fun_sum fun k _ => ?_
    have hp : Differentiable ℂ (fun a : ℂ => pochhammer (a + k + 1) (n - k)) :=
      (ascPochhammer ℂ (n - k)).differentiable.comp
        ((differentiable_id.add_const _).add_const _)
    exact ((hp.const_mul _).div_const _).mul (differentiable_laguerreExtended k y)
  · exact (differentiable_laguerreExtended n (2 * y)).const_mul _
  · intro a ha
    exact hregular ha

/-- The Laguerre–Bessel integral on its full complex-parameter convergence domain,
Temme Exercise 9.8. -/
theorem integral_laguerreExtended_besselJ {α : ℂ} (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hα : -1 < (n : ℝ) + α.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (n + α / 2) *
      besselJ α (2 * Real.sqrt (x * t)) * exp (-t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (n + α / 2) *
        besselJ α (2 * Real.sqrt (x * t)) * exp (-t)) =
        (x : ℂ) ^ (α / 2) * exp (-x) * n.factorial * laguerreExtended α n x := by
  have ha : 0 < ((n : ℂ) + α + 1).re := by
    simp only [add_re, natCast_re, one_re]
    linarith
  have hp (t : ℝ) (ht : 0 < t) :
      (t : ℂ) ^ (n + α / 2) * besselJ α (2 * Real.sqrt (x * t)) * exp (-t) =
        (x : ℂ) ^ (α / 2) * (exp (-t) *
          (t : ℂ) ^ ((n : ℂ) + α + 1 - 1) *
            regularizedHGFun ∅ {α + 1} (-(x : ℂ) * t)) := by
    have hs : ((Real.sqrt (x * t) : ℝ) : ℂ) =
        ((x : ℂ) * t) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow (mul_pos hx ht).le]
      norm_num only [ofReal_div, ofReal_one, ofReal_ofNat, ofReal_mul]
    rw [hs, besselJ_two_sqrt (ofReal_ne_zero.mpr hx.ne') ht α]
    have he : (t : ℂ) ^ (n + α / 2) * (t : ℂ) ^ (α / 2) =
        (t : ℂ) ^ ((n : ℂ) + α + 1 - 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
      congr 1
      ring
    calc
      _ = (x : ℂ) ^ (α / 2) * (exp (-t) *
          ((t : ℂ) ^ (n + α / 2) * (t : ℂ) ^ (α / 2)) *
            regularizedHGFun ∅ {α + 1} (-(x : ℂ) * t)) := by ring
      _ = _ := by rw [he]
  have hpair := integrableOn_and_integral_exp_cpow_regularized0F1_complex_scaled
    (a := (n : ℂ) + α + 1)
    (c := α + 1) (w := -(x : ℂ)) (b := 1) ha (by norm_num)
  simp only [neg_one_mul, one_mul, one_cpow, div_one] at hpair
  refine ⟨?_, ?_⟩
  · apply (hpair.1.const_mul ((x : ℂ) ^ (α / 2))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).symm
  calc
    _ = (x : ℂ) ^ (α / 2) * ∫ t : ℝ in Ioi 0, exp (-t) *
        (t : ℂ) ^ ((n : ℂ) + α + 1 - 1) *
          regularizedHGFun ∅ {α + 1} (-(x : ℂ) * t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi hp
    _ = _ := by
      rw [hpair.2, regularizedConfluent_kummer_transform, neg_neg,
        show α + 1 - ((n : ℂ) + α + 1) = -(n : ℂ) by ring,
        laguerreExtended_eq_gamma_mul_regularized (by simpa only [add_comm α (n : ℂ)] using ha)]
      have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [show α + (n : ℂ) + 1 = (n : ℂ) + α + 1 by ring]
      field_simp

/-- Laguerre functions diagonalize the normalized Hankel transform,
Temme Exercise 9.8. -/
theorem integral_laguerreExtended_hankel {α : ℝ} (hα : -1 < α) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (α / 2 : ℂ) *
      besselJ α (Real.sqrt (x * t)) * exp (-(t : ℂ) / 2) *
        laguerreExtended α n t) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (α / 2 : ℂ) *
        besselJ α (Real.sqrt (x * t)) * exp (-(t : ℂ) / 2) *
          laguerreExtended α n t) =
        2 * (-1 : ℂ) ^ n * (x : ℂ) ^ (α / 2 : ℂ) * exp (-(x : ℂ) / 2) *
          laguerreExtended α n x := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (α / 2 : ℂ) *
    besselJ α (Real.sqrt (x * t)) * exp (-(t : ℂ) / 2) * laguerreExtended α n t
  let F (k : ℕ) (u : ℝ) : ℂ := (u : ℂ) ^ (k + (α : ℂ) / 2) *
    besselJ α (2 * Real.sqrt ((x / 2) * u)) * exp (-u)
  let c (k : ℕ) : ℂ := pochhammer ((α : ℂ) + k + 1) (n - k) /
    ((k.factorial : ℂ) * (n - k).factorial) * (-2 : ℂ) ^ k
  let A : ℂ := (2 : ℂ) ^ ((α : ℂ) / 2)
  have hF (k : ℕ) : IntegrableOn (F k) (Ioi 0) ∧
      (∫ u : ℝ in Ioi 0, F k u) =
        (x / 2 : ℝ) ^ ((α : ℂ) / 2) * exp (-(x / 2 : ℝ)) *
          k.factorial * laguerreExtended α k (x / 2) := by
    simpa only [F, ofReal_div, ofReal_ofNat] using
      integral_laguerreExtended_besselJ (α := (α : ℂ)) k (x := x / 2) (by positivity) (by
        simp only [ofReal_re]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith [hk])
  have hp (u : ℝ) (hu : 0 < u) : f (2 * u) =
      A * ∑ k ∈ Finset.range (n + 1), c k * F k u := by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    have hs : Real.sqrt (x * (2 * u)) = 2 * Real.sqrt ((x / 2) * u) := by
      rw [show x * (2 * u) = 4 * ((x / 2) * u) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have he : -(((2 * u : ℝ) : ℂ)) / 2 = -(u : ℂ) := by push_cast; ring
    have hpow : ((2 * u : ℝ) : ℂ) ^ ((α : ℂ) / 2) =
        A * (u : ℂ) ^ ((α : ℂ) / 2) := by
      simpa only [A, ofReal_mul, ofReal_ofNat] using
        mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu.le ((α : ℂ) / 2)
    dsimp only [f]
    rw [hs, he, hpow, laguerreExtended, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have huk : (u : ℂ) ^ ((α : ℂ) / 2) * (u : ℂ) ^ k =
        (u : ℂ) ^ (k + (α : ℂ) / 2) := by
      rw [← cpow_natCast, ← cpow_add _ _ hu0, add_comm]
    have hminus : (-((2 * u : ℝ) : ℂ)) ^ k = (-2 : ℂ) ^ k * (u : ℂ) ^ k := by
      rw [← mul_pow]
      congr 1
      push_cast
      ring
    rw [hminus]
    dsimp only [c, F]
    push_cast
    calc
      _ = A * (pochhammer ((α : ℂ) + k + 1) (n - k) /
          ((k.factorial : ℂ) * (n - k).factorial) * (-2 : ℂ) ^ k) *
            (((u : ℂ) ^ ((α : ℂ) / 2) * (u : ℂ) ^ k) *
              besselJ α (2 * Real.sqrt ((x / 2) * u)) * exp (-u)) := by ring
      _ = _ := by rw [huk]; ring
  have hsum : IntegrableOn (fun u => A *
      ∑ k ∈ Finset.range (n + 1), c k * F k u) (Ioi 0) :=
    (integrable_finsetSum _ fun k _ => (hF k).1.const_mul (c k)).const_mul A
  have hi : IntegrableOn (fun u => f (2 * u)) (Ioi 0) := by
    apply hsum.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hp u hu).symm
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num : (0 : ℝ) < 2)).mp hi
  have hint : (∫ u : ℝ in Ioi 0, f (2 * u)) =
      A * ∑ k ∈ Finset.range (n + 1), c k * ∫ u : ℝ in Ioi 0, F k u := by
    calc
      _ = ∫ u : ℝ in Ioi 0, A * ∑ k ∈ Finset.range (n + 1), c k * F k u :=
        setIntegral_congr_fun measurableSet_Ioi hp
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hF k).1.const_mul (c k)]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        exact integral_const_mul _ _

  have hsubst := integral_comp_mul_left_Ioi' f 0 (by norm_num : (0 : ℝ) < 2)
  simp only [mul_zero, Complex.real_smul, ofReal_ofNat] at hsubst
  rw [← hsubst, hint]
  simp_rw [(hF _).2]
  have hcoeff (k : ℕ) : c k *
      ((x / 2 : ℝ) ^ ((α : ℂ) / 2) * exp (-(x / 2 : ℝ)) *
        k.factorial * laguerreExtended α k (x / 2)) =
      ((x / 2 : ℝ) ^ ((α : ℂ) / 2) * exp (-(x / 2 : ℝ))) *
        ((-2 : ℂ) ^ k * pochhammer ((α : ℂ) + k + 1) (n - k) /
          (n - k).factorial * laguerreExtended α k (x / 2)) := by
    dsimp only [c]
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp
  simp_rw [hcoeff]
  rw [← Finset.mul_sum, LaguerreHankel.sum_neg_two_pow_mul_laguerreExtended (α : ℂ)]
  have hA : A * ((x / 2 : ℝ) : ℂ) ^ ((α : ℂ) / 2) =
      (x : ℂ) ^ ((α : ℂ) / 2) := by
    have h := mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ x / 2) ((α : ℂ) / 2)
    dsimp only [A]
    norm_num only [ofReal_ofNat] at h
    rw [← h]
    congr 1
    push_cast
    ring
  rw [show 2 * (x / 2 : ℂ) = x by ring]
  calc
    _ = 2 * (-1 : ℂ) ^ n * (A * ((x / 2 : ℝ) : ℂ) ^ ((α : ℂ) / 2)) *
        exp (-(x / 2 : ℝ)) * laguerreExtended α n x := by ring
    _ = _ := by
      rw [hA]
      simp only [ofReal_div, ofReal_ofNat, neg_div]

end DLMF.OrthogonalPolynomials
