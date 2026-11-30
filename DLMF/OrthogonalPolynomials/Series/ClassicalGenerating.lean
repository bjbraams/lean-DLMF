/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.Explicit
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.LaguerreSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import DLMFMathlib.Analysis.Complex.LagrangeBurmann
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner
import DLMF.Hypergeometric.FiniteConvolution
import DLMF.OrthogonalPolynomials.Classical
import DLMFMathlib.Analysis.Complex.ScalarSeries
import Carlson.Elliptic.Addition
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical polynomial generating functions

Generating functions of the Chebyshev, Legendre and Hermite polynomials (DLMF §18.12), and the
addition and multiplication theorems for Laguerre and Hermite polynomials
(DLMF 18.18.10–18.18.13). The Jacobi and Gegenbauer generating functions live in
`DLMF.OrthogonalPolynomials.Series.HermiteGenerating`.

## Main results

* `chebyshevT_generating_function`, `chebyshevT_log_generating_function`,
  `chebyshevU_generating_function`: DLMF 18.12.8–18.12.10.
* `legendre_generating_function`: DLMF 18.12.11.
* `hermite_generating_function`: DLMF 18.12.16.
* `laguerrePolynomialL_addition`, `hermitePolynomialH_addition`: DLMF 18.18.10 and 18.18.11 (also
  18.18.38 and 18.18.39).
* `laguerrePolynomialL_multiplication`, `hermitePolynomialH_multiplication`: DLMF 18.18.12 and
  18.18.13.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- `1 - 2xz + z²` does not vanish for `|x| ≤ 1` and `‖z‖ < 1`. -/
theorem one_sub_two_mul_add_sq_ne_zero {x : ℝ} (hx : |x| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - 2 * x * z + z ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq] at hre him
  have hn : z.re ^ 2 + z.im ^ 2 < 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
  rcases mul_eq_zero.mp (show z.im * (z.re - x) = 0 by linarith) with hb | ha
  · rw [hb] at hre hn
    nlinarith [sq_nonneg (z.re - x)]
  · have : z.re = x := by linarith
    rw [this] at hre hn
    nlinarith

/-- Chebyshev polynomials at a real point are real. -/
theorem chebyshevT_eval_ofReal (n : ℤ) (x : ℝ) :
    (Chebyshev.T ℂ n).eval (x : ℂ) = ((Chebyshev.T ℝ n).eval x : ℝ) := by
  rw [← Chebyshev.map_T (algebraMap ℝ ℂ), eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-- Chebyshev polynomials of the second kind at a real point are real. -/
theorem chebyshevU_eval_ofReal (n : ℤ) (x : ℝ) :
    (Chebyshev.U ℂ n).eval (x : ℂ) = ((Chebyshev.U ℝ n).eval x : ℝ) := by
  rw [← Chebyshev.map_U (algebraMap ℝ ℂ), eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-- `|Uₙ(x)| ≤ n + 1` on `[-1, 1]`. -/
theorem abs_eval_U_real_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |(Chebyshev.U ℝ n).eval x| ≤ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Chebyshev.U_eq_X_mul_U_add_T ℝ (n : ℤ)
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h
    rw [h, eval_add, eval_mul, eval_X]
    have hT := Chebyshev.abs_eval_T_real_le_one ((n + 1 : ℕ) : ℤ) hx
    calc |x * (Chebyshev.U ℝ n).eval x + (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval x|
        ≤ |x| * |(Chebyshev.U ℝ n).eval x| + 1 := by
          rw [← abs_mul]; exact (abs_add_le _ _).trans (by linarith)
      _ ≤ 1 * (n + 1) + 1 := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- The series with terms `(fun n : ℕ => (Chebyshev.T ℂ n).eval (x : ℂ) * z ^ n)` converges to
`((1 - x * z) / (1 - 2 * x * z + z ^ 2))`. -/
@[dlmf 18.12.E8]
theorem chebyshevT_generating_function {x : ℝ} (hx : |x| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (Chebyshev.T ℂ n).eval (x : ℂ) * z ^ n)
        ((1 - x * z) / (1 - 2 * x * z + z ^ 2)) := by
  have hs : Summable fun n : ℕ => (Chebyshev.T ℂ n).eval (x : ℂ) * z ^ n := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n => ?_
    rw [norm_mul, norm_pow, chebyshevT_eval_ofReal, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (Chebyshev.abs_eval_T_real_le_one _ hx)
  have h := hasSum_of_three_term (a := fun n : ℕ => (Chebyshev.T ℂ n).eval (x : ℂ))
    (p := 2 * x) (q := -1) (fun n => by
      have := Chebyshev.T_add_two ℂ (n : ℤ)
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, this]
      simp; ring) hs (by
        have := one_sub_two_mul_add_sq_ne_zero hx hz
        convert this using 1; ring)
  convert h using 2
  · simp; ring
  · ring

/-- `1 - z e^{iθ}` lies in the right half-plane for `‖z‖ < 1`. -/
theorem one_sub_mul_exp_re_pos {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    0 < (1 - z * exp (θ * I)).re := by
  have h : ‖z * exp (θ * I)‖ < 1 := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]; exact hz
  have := Complex.re_le_norm (z * exp (θ * I))
  simp only [sub_re, one_re]
  linarith

/-- The series with terms `(fun n : ℕ => 2 * (Chebyshev.T ℂ (n + 1)).eval (x : ℂ) / (n + 1) * z ^
(n + 1))` converges to `(-log (1 - 2 * x * z + z ^ 2))`. -/
@[dlmf 18.12.E9]
theorem chebyshevT_log_generating_function {x : ℝ} (hx : |x| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => 2 * (Chebyshev.T ℂ (n + 1)).eval (x : ℂ) / (n + 1) * z ^ (n + 1))
      (-log (1 - 2 * x * z + z ^ 2)) := by
  set θ := Real.arccos x with hθ
  have hcos : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  set u := z * exp (θ * I) with hu
  set v := z * exp (-θ * I) with hv
  have hun : ‖u‖ < 1 := by rw [hu, norm_mul, norm_exp_ofReal_mul_I, mul_one]; exact hz
  have hvn : ‖v‖ < 1 := by
    rw [hv, norm_mul, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]; exact hz
  have h := (Complex.hasSum_taylorSeries_neg_log' hun).add
      (Complex.hasSum_taylorSeries_neg_log' hvn)
  have hprod : (1 - u) * (1 - v) = 1 - 2 * x * z + z ^ 2 := by
    rw [← hcos, ofReal_cos, Complex.cos, hu, hv]
    have : exp (θ * I) * exp (-θ * I) = 1 := by rw [← exp_add]; ring_nf; simp
    linear_combination z ^ 2 * this
  have hre1 : 0 < (1 - u).re := one_sub_mul_exp_re_pos hz θ
  have hre2 : 0 < (1 - v).re := by
    have := one_sub_mul_exp_re_pos hz (-θ); push_cast at this; exact this
  have harg1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  have harg2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
  have hne1 : 1 - u ≠ 0 := fun h => by rw [h] at hre1; simp at hre1
  have hne2 : 1 - v ≠ 0 := fun h => by rw [h] at hre2; simp at hre2
  have hlog : log ((1 - u) * (1 - v)) = log (1 - u) + log (1 - v) := by
    apply Complex.log_mul hne1 hne2
    constructor <;> linarith [abs_lt.mp harg1, abs_lt.mp harg2, Real.pi_pos]
  rw [← hprod, hlog, neg_add]
  refine h.congr_fun fun n => ?_
  have hT : (Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).eval (x : ℂ) = cos ((n + 1 : ℕ) * (θ : ℂ)) := by
    rw [← hcos, ofReal_cos, Chebyshev.T_complex_cos]; push_cast; ring_nf
  push_cast at hT ⊢
  have e1 : exp (θ * I) ^ (n + 1) = exp (((n : ℂ) + 1) * θ * I) := by
    rw [← exp_nat_mul]; push_cast; ring_nf
  have e2 : exp (-θ * I) ^ (n + 1) = exp (-(((n : ℂ) + 1) * θ * I)) := by
    rw [← exp_nat_mul]; push_cast; ring_nf
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [hT, Complex.cos, hu, hv, mul_pow, mul_pow, e1, e2]
  field_simp

/-- The series with terms `(fun n : ℕ => (Chebyshev.U ℂ n).eval (x : ℂ) * z ^ n)` converges to
`((1 - 2 * x * z + z ^ 2)⁻¹)`. -/
@[dlmf 18.12.E10]
theorem chebyshevU_generating_function {x : ℝ} (hx : |x| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (Chebyshev.U ℂ n).eval (x : ℂ) * z ^ n) ((1 - 2 * x * z + z ^ 2)⁻¹) := by
  have hs : Summable fun n : ℕ => (Chebyshev.U ℂ n).eval (x : ℂ) * z ^ n := by
    refine Summable.of_norm_bounded (((summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖‖z‖‖ < 1 by simpa using hz)).add
      (summable_geometric_of_lt_one (norm_nonneg z) hz))) fun n => ?_
    rw [norm_mul, norm_pow, chebyshevU_eval_ofReal, norm_real, Real.norm_eq_abs, pow_one]
    have := abs_eval_U_real_le hx n
    nlinarith [pow_nonneg (norm_nonneg z) n]
  have h := hasSum_of_three_term (a := fun n : ℕ => (Chebyshev.U ℂ n).eval (x : ℂ))
    (p := 2 * x) (q := -1) (fun n => by
      have := Chebyshev.U_add_two ℂ (n : ℤ)
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, this]
      simp; ring) hs (by
        have := one_sub_two_mul_add_sq_ne_zero hx hz
        convert this using 1; ring)
  convert h using 2
  simp

/-- The series with terms `(fun n : ℕ => legendrePolynomialP n x * z ^ n)` converges to
`((1 - 2 * x * z + z ^ 2) ^ (-1 / 2 : ℂ))`. -/
@[dlmf 18.12.E11]
theorem legendre_generating_function {x : ℝ} (hx : |x| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => legendrePolynomialP n x * z ^ n)
        ((1 - 2 * x * z + z ^ 2) ^ (-1 / 2 : ℂ)) := by
  simp_rw [legendre_eq_ultrasphericalPolynomial]
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring]
  exact ultrasphericalPolynomial_generating_function (by norm_num) hx hz

/-- The series with terms `(fun n : ℕ => aeval x (hermite n) / (n.factorial : ℂ) * z ^ n)`
converges to `(exp (x * z - z ^ 2 / 2))`. -/
@[dlmf 18.12.E16]
theorem hermite_generating_function (x z : ℂ) :
    HasSum (fun n : ℕ => aeval x (hermite n) / (n.factorial : ℂ) * z ^ n)
      (exp (x * z - z ^ 2 / 2)) := by
  have hf : Differentiable ℂ (fun y : ℂ => exp (-(y ^ 2 / 2))) := by fun_prop
  have hne : exp (-(x ^ 2 / 2)) ≠ 0 := exp_ne_zero _
  have hderiv (n : ℕ) (y : ℂ) :
      iteratedDeriv n (fun t : ℂ => exp (-(t ^ 2 / 2))) y =
        (-1 : ℂ) ^ n * (aeval y (hermite n) : ℂ) * exp (-(y ^ 2 / 2)) := by
    rw [iteratedDeriv_eq_iterate, mul_assoc]
    induction n generalizing y with
    | zero => simp [hermite_zero]
    | succ n ih =>
      replace ih : deriv^[n] _ = _ := funext ih
      have hgaussian : deriv (fun t : ℂ => exp (-(t ^ 2 / 2))) y =
          -y * exp (-(y ^ 2 / 2)) := by
        rw [deriv_cexp (by fun_prop)]
        simp [pow_two]
        ring
      rw [Function.iterate_succ_apply', ih, deriv_const_mul_field, deriv_fun_mul,
        pow_succ, hgaussian, hermite_succ, map_sub, map_mul, aeval_X,
        Polynomial.deriv_aeval]
      · ring
      · apply Polynomial.differentiable_aeval
      · fun_prop
  have hs := Complex.hasSum_taylorSeries_of_entire (E := ℂ) hf x (x - z)
  have hterm : (fun n : ℕ =>
      (n ! : ℂ)⁻¹ • ((x - z) - x) ^ n •
        iteratedDeriv n (fun y : ℂ => exp (-(y ^ 2 / 2))) x) =
      fun n => (aeval x (hermite n) : ℂ) * z ^ n / n ! * exp (-(x ^ 2 / 2)) := by
    funext n
    simp only [sub_sub_cancel_left, smul_eq_mul]
    rw [hderiv, neg_pow]
    ring_nf
    rw [mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    ring
  rw [hterm] at hs
  have hs' := hs.mul_right (exp (-(x ^ 2 / 2)))⁻¹
  have hsimp : (fun n : ℕ =>
      (aeval x (hermite n) : ℂ) * z ^ n / n ! * exp (-(x ^ 2 / 2)) *
        (exp (-(x ^ 2 / 2)))⁻¹) =
      fun n => (aeval x (hermite n) : ℂ) * z ^ n / n ! := by
    funext n
    field [hne]
  rw [hsimp] at hs'
  have hval : exp (-((x - z) ^ 2 / 2)) * (exp (-(x ^ 2 / 2)))⁻¹ =
      exp (x * z - z ^ 2 / 2) := by
    rw [← div_eq_mul_inv, div_eq_iff hne, ← exp_add]
    congr 1
    ring
  rw [hval] at hs'
  convert hs' using 1
  funext n
  ring

/-- The exponential generating function with an arbitrary starting degree. -/
theorem hasSum_hermitePolynomialH_shifted (m : ℕ) (x t : ℂ) :
    HasSum (fun n : ℕ => (aeval x (hermitePolynomialH (m + n)) : ℂ) * t ^ n / n !)
      ((aeval (x - t) (hermitePolynomialH m) : ℂ) * exp (2 * x * t - t ^ 2)) := by
  have hderiv (n : ℕ) (y : ℂ) :
      iteratedDeriv n (fun v : ℂ => (aeval v (hermitePolynomialH m) : ℂ) * exp (-(v ^ 2))) y =
        (-1 : ℂ) ^ n * (aeval y (hermitePolynomialH (m + n)) : ℂ) * exp (-(y ^ 2)) := by
    rw [iteratedDeriv_eq_iterate, mul_assoc]
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      replace ih := funext ih
      have hg : deriv (fun v : ℂ => exp (-(v ^ 2))) y = -(2 * y) * exp (-(y ^ 2)) := by
        rw [deriv_cexp (by fun_prop)]
        simp [pow_two]; ring
      rw [Function.iterate_succ_apply', ih, deriv_const_mul_field, deriv_fun_mul,
        pow_succ, hg, show m + (n + 1) = (m + n) + 1 by omega, hermitePolynomialH_succ,
        map_sub, map_mul, map_mul, map_ofNat, aeval_X, Polynomial.deriv_aeval]
      · ring
      · apply Polynomial.differentiable_aeval
      · fun_prop
  have hf : Differentiable ℂ
      (fun y : ℂ => (aeval y (hermitePolynomialH m) : ℂ) * exp (-(y ^ 2))) := by
    apply Differentiable.mul
    · apply Polynomial.differentiable_aeval
    · fun_prop
  have hne : exp (-(x ^ 2)) ≠ 0 := exp_ne_zero _
  have hs := Complex.hasSum_taylorSeries_of_entire (E := ℂ) hf x (x - t)
  have hterm : (fun n : ℕ =>
      (n ! : ℂ)⁻¹ • ((x - t) - x) ^ n •
        iteratedDeriv n (fun y : ℂ => (aeval y (hermitePolynomialH m) : ℂ) * exp (-(y ^ 2))) x) =
      fun n => (aeval x (hermitePolynomialH (m + n)) : ℂ) * t ^ n / n ! * exp (-(x ^ 2)) := by
    funext n
    simp only [sub_sub_cancel_left, smul_eq_mul]
    rw [hderiv, neg_pow]
    ring_nf
    rw [mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    ring
  rw [hterm] at hs
  have hs' := hs.mul_right (exp (-(x ^ 2)))⁻¹
  have hsimp : (fun n : ℕ =>
      (aeval x (hermitePolynomialH (m + n)) : ℂ) * t ^ n / n ! * exp (-(x ^ 2)) *
        (exp (-(x ^ 2)))⁻¹) =
      fun n => (aeval x (hermitePolynomialH (m + n)) : ℂ) * t ^ n / n ! := by
    funext n
    field [hne]
  rw [hsimp] at hs'
  have hval : exp (-((x - t) ^ 2)) * (exp (-(x ^ 2)))⁻¹ =
      exp (2 * x * t - t ^ 2) := by
    rw [← div_eq_mul_inv, div_eq_iff hne, ← exp_add]
    congr 1
    ring
  simpa only [mul_assoc, hval] using hs'

/-- Translation of a Hermite polynomial by an arbitrary complex number. -/
theorem hermitePolynomialH_translation (m : ℕ) (x y : ℂ) :
    (aeval (x + y) (hermitePolynomialH m) : ℂ) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (2 * y) ^ k *
        aeval x (hermitePolynomialH (m - k)) := by
  have hc := Complex.powerSeries_coefficients_unique
    (c := fun n => (aeval (x + y) (hermitePolynomialH n) : ℂ) / n !)
    (d := fun n => ∑ k ∈ Finset.range (n + 1),
      ((2 * y) ^ k / k !) * ((aeval x (hermitePolynomialH (n - k)) : ℂ) / (n - k)!))
    (f := fun z => exp (2 * (x + y) * z - z ^ 2))
    (fun z _ => (hasSum_hermitePolynomialH_generating_function _ z).congr_fun (by intro n; ring))
    (fun z _ => by
      have he : HasSum (fun k : ℕ => ((2 * y) ^ k / k !) * z ^ k) (exp (2 * y * z)) := by
        convert NormedSpace.expSeries_div_hasSum_exp (2 * y * z) using 1
        · funext k; rw [mul_pow]; ring
        · simp only [Complex.exp_eq_exp_ℂ]
      have hh : HasSum (fun k => ((aeval x (hermitePolynomialH k) : ℂ) / k !) * z ^ k)
          (exp (2 * x * z - z ^ 2)) :=
        (hasSum_hermitePolynomialH_generating_function x z).congr_fun (by intro k; ring)
      convert hasSum_scalar_convolution he hh using 1
      rw [← exp_add]; congr 1; ring)
  have h := congrArg (fun c : ℕ → ℂ => c m * m !) hc
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero), Finset.sum_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (m.choose k : ℂ) * k ! * (m - k)! = m ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by simpa using Finset.mem_range.mp hk)
  rw [← he]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))]

/-- The probabilists' Hermite polynomial as a finite monomial sum. -/
theorem hermite_finite_sum (n : ℕ) (x : ℂ) :
    (aeval x (hermite n) : ℂ) = ∑ k ∈ Finset.range (n / 2 + 1),
      (-1 : ℂ) ^ k * n.factorial /
        (2 ^ k * (k.factorial : ℂ) * (n - 2 * k).factorial) * x ^ (n - 2 * k) := by
  have hc := Complex.powerSeries_coefficients_unique
    (c := fun j => (aeval x (hermite j) : ℂ) / j !)
    (d := fun j => ∑ k ∈ Finset.range (j / 2 + 1),
      (-1 / 2 : ℂ) ^ k / k ! * (x ^ (j - 2 * k) / (j - 2 * k)!))
    (f := fun z => exp (x * z - z ^ 2 / 2))
    (fun z _ => hermite_generating_function x z)
    (fun z _ => by
      have he : HasSum (fun j : ℕ => (x ^ j / j !) * z ^ j) (exp (x * z)) := by
        convert NormedSpace.expSeries_div_hasSum_exp (x * z) using 1
        · funext j; rw [mul_pow]; ring
        · simp only [Complex.exp_eq_exp_ℂ]
      have h := hasSum_scalar_convolution (hasSum_exp_quadratic (-1 / 2) z) he
      rw [← exp_add, show (-1 / 2 : ℂ) * z ^ 2 + x * z = x * z - z ^ 2 / 2 by ring] at h
      convert h using 1
      funext j
      congr 1
      simp_rw [ite_mul, zero_mul]
      rw [sum_even_range]
      simp)
  have h := congrArg (fun c : ℕ → ℂ => c n * n !) hc
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Finset.sum_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow]
  ring

/-- The addition formula of the Laguerre polynomials (DLMF 18.18.10 and DLMF 18.18.38):
`laguerreExtended (α + β + 1) n (x + y) = ∑ k ∈ Finset.range (n + 1), laguerreExtended α k x *
laguerreExtended β (n - k) y`. -/
@[dlmf 18.18.E10, dlmf 18.18.E38]
theorem laguerrePolynomialL_addition (α β x y : ℂ) (n : ℕ) :
    laguerreExtended (α + β + 1) n (x + y) =
      ∑ k ∈ Finset.range (n + 1), laguerreExtended α k x * laguerreExtended β (n - k) y := by
  have hdiffL : ∀ β : ℂ, Differentiable ℂ fun α : ℂ => laguerreExtended (α + β + 1) n (x + y) :=
    fun β => (differentiable_laguerreExtended n (x + y)).comp
      ((differentiable_id.add_const _).add_const _)
  have hstep : ∀ β : ℂ, -1 < β.re → ∀ α : ℂ, laguerreExtended (α + β + 1) n (x + y) =
      ∑ k ∈ Finset.range (n + 1), laguerreExtended α k x * laguerreExtended β (n - k) y := by
    intro β hβ
    refine eq_of_differentiable_of_re_gt (hdiffL β) ?_
      fun α hα => laguerrePolynomialL_addition_of_re hα hβ x y n
    exact Differentiable.fun_sum fun k _ =>
      (differentiable_laguerreExtended k x).mul (differentiable_const _)
  refine eq_of_differentiable_of_re_gt (f := fun β => laguerreExtended (α + β + 1) n (x + y))
    (g := fun β => ∑ k ∈ Finset.range (n + 1), laguerreExtended α k x *
      laguerreExtended β (n - k) y) ?_ ?_ (fun β hβ => hstep β hβ α) β
  · exact (differentiable_laguerreExtended n (x + y)).comp
      ((differentiable_const _).add differentiable_id |>.add_const _)
  · exact Differentiable.fun_sum fun k _ =>
      (differentiable_const _).mul (differentiable_laguerreExtended (n - k) y)

/-- The addition formula of the Hermite polynomials, for `a² + b² = 1` (DLMF 18.18.11 and DLMF
18.18.39): `(aeval (a * x + b * y) (hermitePolynomialH n) : ℝ) = ∑ k ∈ Finset.range (n + 1),
(n.choose k : ℝ) * a ^ k * b ^ (n - k) * aeval x (hermitePolynomialH k) * aeval y
(hermitePolynomialH (n - k))`. -/
@[dlmf 18.18.E11, dlmf 18.18.E39]
theorem hermitePolynomialH_addition (a b x y : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (n : ℕ) :
    (aeval (a * x + b * y) (hermitePolynomialH n) : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k * b ^ (n - k) *
        aeval x (hermitePolynomialH k) * aeval y (hermitePolynomialH (n - k)) := by
  have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hcoeff := Complex.powerSeries_coefficients_unique
    (c := fun n => (aeval ((a : ℂ) * x + b * y) (hermitePolynomialH n) : ℂ) / n !)
    (d := fun n => ∑ k ∈ Finset.range (n + 1),
      ((aeval (x : ℂ) (hermitePolynomialH k) : ℂ) / k ! * (a : ℂ) ^ k) *
      ((aeval (y : ℂ) (hermitePolynomialH (n - k)) : ℂ) / (n - k) ! * (b : ℂ) ^ (n - k)))
    (f := fun z => exp (2 * ((a : ℂ) * x + b * y) * z - z ^ 2))
    (fun z _ => (hasSum_hermitePolynomialH_generating_function _ z).congr_fun (by intro k; ring))
    (fun z _ => ?_)
  · have h := congrArg (fun c : ℕ → ℂ => c n * n !) hcoeff
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Finset.sum_mul] at h
    have ht (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        ((aeval (x : ℂ) (hermitePolynomialH k) : ℂ) / k ! * (a : ℂ) ^ k *
          ((aeval (y : ℂ) (hermitePolynomialH (n - k)) : ℂ) / (n - k) ! *
              (b : ℂ) ^ (n - k))) * n ! =
        (n.choose k : ℂ) * a ^ k * b ^ (n - k) *
          aeval (x : ℂ) (hermitePolynomialH k) * aeval (y : ℂ) (hermitePolynomialH (n - k)) := by
      have he : (n.choose k : ℂ) * k ! * (n - k) ! = n ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial
            (by simpa using Finset.mem_range.mp hk)
      rw [← he]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
    rw [Finset.sum_congr rfl ht] at h
    have castH (t : ℝ) (j : ℕ) :
        (aeval (t : ℂ) (hermitePolynomialH j) : ℂ) = ((aeval t (hermitePolynomialH j) : ℝ) : ℂ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) t (hermitePolynomialH j)
    rw [show (a : ℂ) * x + b * y = ((a * x + b * y : ℝ) : ℂ) by push_cast; rfl] at h
    simp_rw [castH] at h
    exact_mod_cast h
  · have h1 : HasSum (fun k => ((aeval (x : ℂ) (hermitePolynomialH k) : ℂ) / k ! *
        (a : ℂ) ^ k) * z ^ k) (exp (2 * x * (a * z) - (a * z) ^ 2)) := by
      convert hasSum_hermitePolynomialH_generating_function (x : ℂ) (a * z) using 1
      funext k; rw [mul_pow]; ring
    have h2 : HasSum (fun k => ((aeval (y : ℂ) (hermitePolynomialH k) : ℂ) / k ! *
        (b : ℂ) ^ k) * z ^ k) (exp (2 * y * (b * z) - (b * z) ^ 2)) := by
      convert hasSum_hermitePolynomialH_generating_function (y : ℂ) (b * z) using 1
      funext k; rw [mul_pow]; ring
    convert hasSum_scalar_convolution h1 h2 using 1
    rw [← exp_add]
    congr 1
    linear_combination z ^ 2 * hab'

/-- The multiplication formula of the Laguerre polynomials, for `-1 < α.re` (DLMF 18.18.12):
`laguerrePolynomialL α n (lam * x) / laguerrePolynomialL α n 0 = ∑ k ∈ Finset.range (n + 1),
(n.choose k : ℂ) * lam ^ k * (1 - lam) ^ (n - k) * laguerrePolynomialL α k x /
laguerrePolynomialL α k 0`. -/
@[dlmf 18.18.E12]
theorem laguerrePolynomialL_multiplication {α : ℂ} (hα : -1 < α.re) (lam x : ℂ) (n : ℕ) :
    laguerrePolynomialL α n (lam * x) / laguerrePolynomialL α n 0 = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * lam ^ k * (1 - lam) ^ (n - k) * laguerrePolynomialL α k x
          / laguerrePolynomialL α k 0 := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hpk : ∀ k, pochhammer (α + 1) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc
  have hL : ∀ m ≤ n, ∀ y, laguerrePolynomialL α m y / laguerrePolynomialL α m 0 =
      ∑ j ∈ Finset.range (n + 1), pochhammer (-(m : ℂ)) j /
          (pochhammer (α + 1) j * j !) * y ^ j := by
    intro m hm y
    have hp : pochhammer (α + 1) m / m ! ≠ 0 :=
      div_ne_zero (hpk m) (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    unfold laguerrePolynomialL
    rw [kummerM_zero, mul_one, mul_div_cancel_left₀ _ hp, kummerM_eq_sum_neg_nat]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
    rw [pochhammer_neg_nat_eq_zero (by simpa using hj)]; simp
  rw [hL n le_rfl]
  simp_rw [mul_div_assoc _ (laguerrePolynomialL α _ x)]
  conv_rhs => rw [Finset.sum_congr rfl fun k hk => by
    rw [hL k (by simpa [Nat.lt_succ_iff] using hk) x]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simp at hj; omega
  have hb := sum_choose_mul_pochhammer_neg_nat_mul_pow hjn lam (1 - lam)
  rw [add_sub_cancel, one_pow, mul_one] at hb
  rw [Finset.sum_congr rfl (g := fun k => (n.choose k : ℂ) * pochhammer (-(k : ℂ)) j * lam ^ k *
    (1 - lam) ^ (n - k) * (x ^ j / (pochhammer (α + 1) j * j !))) (fun k _ => by ring),
    ← Finset.sum_mul, hb, mul_pow]
  ring

/-- The multiplication formula of the Hermite polynomials (DLMF 18.18.13): `aeval (lam * x)
(hermitePolynomialH n) = ∑ k ∈ Finset.range (n / 2 + 1), pochhammer (-(n : ℂ)) (2 * k) /
k.factorial * lam ^ (n - 2 * k) * (lam ^ 2 - 1) ^ k * aeval x (hermitePolynomialH (n - 2 * k))`. -/
@[dlmf 18.18.E13]
theorem hermitePolynomialH_multiplication (lam x : ℂ) (n : ℕ) :
    aeval (lam * x) (hermitePolynomialH n) = ∑ k ∈ Finset.range (n / 2 + 1),
      pochhammer (-(n : ℂ)) (2 * k) / k.factorial * lam ^ (n - 2 * k) * (lam ^ 2 - 1) ^ k *
        aeval x (hermitePolynomialH (n - 2 * k)) := by
  have hc := Complex.powerSeries_coefficients_unique
    (c := fun j => (aeval (lam * x) (hermitePolynomialH j) : ℂ) / j !)
    (d := fun j => ∑ k ∈ Finset.range (j / 2 + 1),
      (lam ^ 2 - 1) ^ k / k ! *
        ((aeval x (hermitePolynomialH (j - 2 * k)) : ℂ) / (j - 2 * k)! * lam ^ (j - 2 * k)))
    (f := fun z => exp (2 * (lam * x) * z - z ^ 2))
    (fun z _ => (hasSum_hermitePolynomialH_generating_function _ z).congr_fun (by intro j; ring))
    (fun z _ => by
      convert hasSum_exp_quadratic_mul_hermite (lam ^ 2 - 1) lam x z using 1
      congr 1; ring)
  have h := congrArg (fun c : ℕ → ℂ => c n * n !) hc
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Finset.sum_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [← pochhammer_neg_nat_even_mul_factorial hk']
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * k))]

end DLMF.OrthogonalPolynomials
end
end
