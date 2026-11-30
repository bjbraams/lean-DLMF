/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Volterra
public import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
public import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Gamma.Inequalities
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Hermite polynomials of large degree at a fixed point

The Hermite function `u = e^{-x²/2} H_n` (`hermiteFunction`) solves `u'' + (2n+1) u = x² u`.
The Volterra perturbation estimate `ODE.norm_sub_oscFree_le'` with `ω = √(2n+1)` and `g = x²`
compares `u` with the free oscillation having the same data at `0`, and the data at `0` are known
explicitly. This gives the leading term of the large-`n` expansion at fixed `x`
(Beals–Wong, §13.1; Szegő, (8.22.8)) with an explicit error bound.

## Main definitions

* `hermiteFunction`, `hermiteFunctionDeriv`: the Hermite function `e^{-x²/2} H_n(x)` and its
derivative.
* `hermiteLambda`: the parity-dependent constant `λ_n` of DLMF 18.15.25.
* `szegoConst`: Szegő's normalizing constant `Γ(n+1)/Γ(n/2+1)`.

## Main results

* `abs_hermite_div_lambda_sub_cos_le`, `hermite_div_lambda_isBigO`: DLMF 18.15.27 with
  `M = 1`, `e^{-x²/2} H_n(x) / λ_n = cos (√(2n+1) x - nπ/2) + O(n^{-1/2})`.
* `abs_hermite_scaled_sub_cos_le`, `hermite_scaled_isBigO`: Szegő's form with the constant
  `Γ(n+1)/Γ(n/2+1)`.
* `hermiteRealPolynomial_even_eval_zero`: `H_{2m}(0) = (-1)^m (2m)!/m!`.
-/

public section

open Polynomial Filter Asymptotics Set Real

noncomputable section

namespace DLMF.OrthogonalPolynomials

namespace HermiteFixedX

/-- The Hermite function `e^{-x²/2} H_n(x)`. -/
@[expose]
def hermiteFunction (n : ℕ) (x : ℝ) : ℝ := exp (-x ^ 2 / 2) * (hermiteRealPolynomial n).eval x

/-- `hermiteFunction` unfolds to its defining formula. -/
theorem hermiteFunction_def (n : ℕ) (x : ℝ) :
    hermiteFunction n x = exp (-x ^ 2 / 2) * (hermiteRealPolynomial n).eval x := rfl

/-- The derivative of the Hermite function. -/
@[expose]
def hermiteFunctionDeriv (n : ℕ) (x : ℝ) : ℝ :=
  exp (-x ^ 2 / 2) *
      ((hermiteRealPolynomial n).derivative.eval x - x * (hermiteRealPolynomial n).eval x)

/-- `hermiteFunctionDeriv` unfolds to its defining formula. -/
theorem hermiteFunctionDeriv_def (n : ℕ) (x : ℝ) :
    hermiteFunctionDeriv n x =
      exp (-x ^ 2 / 2) *
          ((hermiteRealPolynomial n).derivative.eval x - x * (hermiteRealPolynomial n).eval x) :=
  rfl

/-- The frequency `√(2n+1)`. -/
@[expose]
def frequency (n : ℕ) : ℝ := √(2 * n + 1)

/-- `frequency` unfolds to its defining formula. -/
theorem frequency_def (n : ℕ) :
    frequency n = √(2 * n + 1) := rfl

/-- `√(2n+1) > 0`. -/
theorem frequency_pos (n : ℕ) : 0 < frequency n := Real.sqrt_pos.2 (by positivity)

/-- `√(2n+1) ≥ 1`. -/
theorem one_le_frequency (n : ℕ) : 1 ≤ frequency n := by
  rw [frequency, Real.one_le_sqrt]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- `(√(2n+1))² = 2n+1`. -/
theorem frequency_sq (n : ℕ) : frequency n ^ 2 = 2 * n + 1 := Real.sq_sqrt (by positivity)

/-- Hermite's equation `H_n'' - 2x H_n' + 2n H_n = 0`. -/
theorem hermiteRealPolynomial_ode (n : ℕ) (x : ℝ) :
    (hermiteRealPolynomial n).derivative.derivative.eval x -
        2 * x * (hermiteRealPolynomial n).derivative.eval x + 2 * n *
            (hermiteRealPolynomial n).eval x = 0 := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval x)
    (hermitePolynomialH_differential_equation n)
  simpa [Polynomial.derivative_map, hermiteRealPolynomial] using h

/-- The derivative of `e^{-x²/2}` is `-x e^{-x²/2}`. -/
theorem hasDerivAt_exp_neg_sq_half (x : ℝ) :
    HasDerivAt (fun x => exp (-x ^ 2 / 2)) (exp (-x ^ 2 / 2) * -x) x := by
  have h := ((hasDerivAt_pow 2 x).neg.div_const 2).exp
  simp only [Pi.neg_apply] at h
  convert h using 1
  push_cast
  ring

/-- The derivative of the Hermite function `hermiteFunction n` is `hermiteFunctionDeriv n`. -/
theorem hasDerivAt_hermiteFunction (n : ℕ) (x : ℝ) : HasDerivAt (hermiteFunction n)
    (hermiteFunctionDeriv n x) x := by
  have h := (hasDerivAt_exp_neg_sq_half x).mul (Polynomial.hasDerivAt (hermiteRealPolynomial n) x)
  refine h.congr_deriv ?_
  simp only [hermiteFunctionDeriv]
  ring

/-- The Hermite function satisfies `u'' = (x² - (2n+1)) u`. -/
theorem hasDerivAt_hermiteFunctionDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunctionDeriv n) ((x ^ 2 - frequency n ^ 2) * hermiteFunction n x) x := by
  have h := (hasDerivAt_exp_neg_sq_half x).mul
    ((Polynomial.hasDerivAt (hermiteRealPolynomial n).derivative x).sub
      ((hasDerivAt_id x).mul (Polynomial.hasDerivAt (hermiteRealPolynomial n) x)))
  simp only [Pi.sub_apply, Pi.mul_apply, id] at h
  refine h.congr_deriv ?_
  simp only [hermiteFunction, frequency_sq]
  linear_combination (exp (-x ^ 2 / 2)) * hermiteRealPolynomial_ode n x

/-- The perturbation estimate for `x ≥ 0`. -/
theorem abs_hermiteFunction_sub_oscFree_le_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |hermiteFunction n x -
        ODE.oscFree (frequency n) 0 (hermiteFunction n 0) (hermiteFunctionDeriv n 0) x| ≤
      (|hermiteFunction n 0| + |hermiteFunctionDeriv n 0| / frequency n) *
          (exp (x ^ 3 / 3 / frequency n) - 1) := by
  have h := ODE.norm_sub_oscFree_le' (E := ℝ) (a := 0) (b := x) (ω := frequency n)
    (frequency_pos n).ne' (g := fun t => t ^ 2) (u := hermiteFunction n) (u' :=
        hermiteFunctionDeriv n)
    (continuous_pow 2).continuousOn (fun t _ => hasDerivAt_hermiteFunction n t)
    (fun t _ => by simpa [smul_eq_mul] using hasDerivAt_hermiteFunctionDeriv n t) ⟨hx, le_rfl⟩
  have hint : ∫ t in (0 : ℝ)..x, |t ^ 2| = x ^ 3 / 3 := by
    simp only [fun t : ℝ => abs_of_nonneg (sq_nonneg t)]
    rw [integral_pow]
    norm_num
  simpa only [Real.norm_eq_abs, hint, abs_of_pos (frequency_pos n)] using h

/-- The perturbation estimate on all of `ℝ`, using the parity of the equation for `x < 0`. -/
theorem abs_hermiteFunction_sub_oscFree_le (n : ℕ) (x : ℝ) :
    |hermiteFunction n x -
        ODE.oscFree (frequency n) 0 (hermiteFunction n 0) (hermiteFunctionDeriv n 0) x| ≤
      (|hermiteFunction n 0| + |hermiteFunctionDeriv n 0| / frequency n) *
          (exp (|x| ^ 3 / 3 / frequency n) - 1) := by
  rcases le_or_gt 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using abs_hermiteFunction_sub_oscFree_le_of_nonneg n hx
  · set v : ℝ → ℝ := fun t => hermiteFunction n (-t)
    set v' : ℝ → ℝ := fun t => -hermiteFunctionDeriv n (-t)
    have hv : ∀ t, HasDerivAt v (v' t) t := fun t => by
      have := (hasDerivAt_hermiteFunction n (-t)).comp t (hasDerivAt_neg t)
      refine this.congr_deriv ?_
      simp [v']
    have hv' : ∀ t, HasDerivAt v' ((t ^ 2 - frequency n ^ 2) • v t) t := fun t => by
      have := ((hasDerivAt_hermiteFunctionDeriv n (-t)).comp t (hasDerivAt_neg t)).neg
      refine this.congr_deriv ?_
      simp [v, smul_eq_mul]
    have h := ODE.norm_sub_oscFree_le' (E := ℝ) (a := 0) (b := -x) (ω := frequency n)
      (frequency_pos n).ne' (g := fun t => t ^ 2) (u := v) (u' := v')
      (continuous_pow 2).continuousOn (fun t _ => hv t) (fun t _ => hv' t)
      ⟨by linarith, le_rfl⟩
    have hint : ∫ t in (0 : ℝ)..(-x), |t ^ 2| = (-x) ^ 3 / 3 := by
      simp only [fun t : ℝ => abs_of_nonneg (sq_nonneg t)]
      rw [integral_pow]
      norm_num
    have hosc : ODE.oscFree (frequency n) 0 (v 0) (v' 0) (-x) =
        ODE.oscFree (frequency n) 0 (hermiteFunction n 0) (hermiteFunctionDeriv n 0) x := by
      simp only [ODE.oscFree, v, v', neg_zero, sub_zero, mul_neg, Real.cos_neg, Real.sin_neg,
        smul_eq_mul]
      ring
    simp only [Real.norm_eq_abs, hint, abs_of_pos (frequency_pos n), hosc] at h
    simpa [v, v', abs_of_neg hx, abs_neg] using h

/-! ### The data at `0` -/

/-- `H_{2m+1}(0) = 0`. -/
theorem hermitePolynomialH_odd_at_zero (m : ℕ) : (hermitePolynomialH (2 * m + 1)).eval 0 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, hermitePolynomialH_succ,
      hermitePolynomialH_derivative]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C, ih, mul_zero, zero_mul,
      sub_zero]

/-- The real Hermite polynomial at `0` is the cast of the integer value. -/
theorem hermiteRealPolynomial_eval_zero (n : ℕ) :
    (hermiteRealPolynomial n).eval 0 = ((hermitePolynomialH n).eval 0 : ℤ) :=
  eval_zero_map _ _

/-- `H_{k+1}'(0) = 2(k+1) H_k(0)`. -/
theorem hermiteRealPolynomial_derivative_eval_zero (k : ℕ) :
    (hermiteRealPolynomial (k + 1)).derivative.eval 0 = 2 * (k + 1) *
        (hermiteRealPolynomial k).eval 0 := by
  rw [hermiteRealPolynomial, Polynomial.derivative_map, hermitePolynomialH_derivative,
      Polynomial.map_mul,
    Polynomial.map_C, eval_mul, eval_C]
  simp [hermiteRealPolynomial]

/-- `H_{2m}(0) = (-1)^m (2m)!/m!`. -/
theorem hermiteRealPolynomial_even_eval_zero (m : ℕ) :
    (hermiteRealPolynomial (2 * m)).eval 0 =
      (-1) ^ m * ((2 * m).factorial / m.factorial : ℝ) := by
  rw [hermiteRealPolynomial_eval_zero, hermitePolynomialH_even_at_zero, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]

/-- `hermiteFunction n 0 = H_n(0)`. -/
theorem hermiteFunction_zero (n : ℕ) : hermiteFunction n 0 = (hermiteRealPolynomial n).eval 0 :=
    by simp [hermiteFunction]

/-- `hermiteFunctionDeriv n 0 = H_n'(0)`. -/
theorem hermiteFunctionDeriv_zero (n : ℕ) : hermiteFunctionDeriv n 0 =
    (hermiteRealPolynomial n).derivative.eval 0 := by simp [hermiteFunctionDeriv]

end HermiteFixedX

open HermiteFixedX in
/-- The constant `λ_n` of DLMF 18.15.25: `Γ(n+1)/Γ(n/2+1)` for even `n` and
`Γ(n+2)/(√(2n+1) Γ(n/2+3/2))` for odd `n`. -/
@[expose,
  dlmf 18.15.E25]
def hermiteLambda (n : ℕ) : ℝ :=
  if Even n then Real.Gamma (n + 1) / Real.Gamma (n / 2 + 1)
  else Real.Gamma (n + 2) / (√(2 * n + 1) * Real.Gamma (n / 2 + 3 / 2))

open HermiteFixedX in
/-- `hermiteLambda` unfolds to its defining formula. -/
theorem hermiteLambda_def (n : ℕ) :
    hermiteLambda n =
      if Even n then Real.Gamma (n + 1) / Real.Gamma (n / 2 + 1)
        else Real.Gamma (n + 2) / (√(2 * n + 1) * Real.Gamma (n / 2 + 3 / 2)) := rfl

namespace HermiteFixedX

/-- `λ_{2m} = (2m)!/m!`. -/
theorem hermiteLambda_even (m : ℕ) :
    hermiteLambda (2 * m) = ((2 * m).factorial / m.factorial : ℝ) := by
  simp only [hermiteLambda, even_two_mul m, ↓reduceIte]
  rw [show (((2 * m : ℕ) : ℝ) / 2 + 1) = (m : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- `λ_{2m+1} = (2m+2)!/((m+1)! √(4m+3))`. -/
theorem hermiteLambda_odd (m : ℕ) :
    hermiteLambda (2 * m + 1) =
      ((2 * m + 2).factorial / (m + 1).factorial : ℝ) / frequency (2 * m + 1) := by
  have hne : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)
  simp only [hermiteLambda, hne, ↓reduceIte]
  rw [show (((2 * m + 1 : ℕ) : ℝ) / 2 + 3 / 2) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show (((2 * m + 1 : ℕ) : ℝ) + 2) = ((2 * m + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, frequency]
  field_simp

/-- The data at `0` of the Hermite function in terms of `λ_n`. -/
theorem data_zero (n : ℕ) :
    hermiteFunction n 0 = hermiteLambda n * Real.cos (n * π / 2) ∧
      hermiteFunctionDeriv n 0 = frequency n * (hermiteLambda n * Real.sin (n * π / 2)) ∧
      |hermiteFunction n 0| + |hermiteFunctionDeriv n 0| / frequency n = hermiteLambda n ∧ 0 <
          hermiteLambda n := by
  have hω := frequency_pos n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hpos : 0 < ((2 * m).factorial / m.factorial : ℝ) := by positivity
    have harg : ((2 * m : ℕ) : ℝ) * π / 2 = (m : ℝ) * π := by push_cast; ring
    have hd : hermiteFunctionDeriv (2 * m) 0 = 0 := by
      rw [hermiteFunctionDeriv_zero]
      rcases m with _ | k
      · simp
      · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, hermiteRealPolynomial_derivative_eval_zero,
          hermiteRealPolynomial_eval_zero, hermitePolynomialH_odd_at_zero]
        simp
    rw [hd, harg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hermiteLambda_even,
        hermiteFunction_zero,
      hermiteRealPolynomial_even_eval_zero]
    refine ⟨by ring, by ring, ?_, hpos⟩
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]
    simp
  · have hpos : 0 < ((2 * m + 2).factorial / (m + 1).factorial : ℝ) / frequency (2 * m + 1) := by
      positivity
    have harg : ((2 * m + 1 : ℕ) : ℝ) * π / 2 = (m : ℝ) * π + π / 2 := by push_cast; ring
    have h0 : hermiteFunction (2 * m + 1) 0 = 0 := by
      rw [hermiteFunction_zero, hermiteRealPolynomial_eval_zero, hermitePolynomialH_odd_at_zero]
      simp
    have hd : hermiteFunctionDeriv (2 * m + 1) 0 =
        2 * (2 * m + 1) * ((-1) ^ m * ((2 * m).factorial / m.factorial : ℝ)) := by
      rw [hermiteFunctionDeriv_zero, hermiteRealPolynomial_derivative_eval_zero,
          hermiteRealPolynomial_even_eval_zero]
      push_cast
      ring
    have hfac : 2 * (2 * m + 1) * ((2 * m).factorial / m.factorial : ℝ) =
        ((2 * m + 2).factorial / (m + 1).factorial : ℝ) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ m]
      push_cast
      field_simp
      ring
    rw [h0, hd, harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi, hermiteLambda_odd]
    refine ⟨by ring, ?_, ?_, hpos⟩
    · rw [← hfac]
      field_simp [hω.ne']
    · rw [show 2 * (2 * (m : ℝ) + 1) * ((-1) ^ m * ((2 * m).factorial / m.factorial : ℝ)) =
          (-1) ^ m * (2 * (2 * m + 1) * ((2 * m).factorial / m.factorial : ℝ)) by ring, hfac,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_zero, zero_add,
        abs_of_pos (by positivity)]

/-- The free oscillation with the data of the Hermite function is `λ_n cos (√(2n+1) x - nπ/2)`. -/
theorem oscFree_eq (n : ℕ) (x : ℝ) :
    ODE.oscFree (frequency n) 0 (hermiteFunction n 0) (hermiteFunctionDeriv n 0) x =
      hermiteLambda n * Real.cos (frequency n * x - n * π / 2) := by
  obtain ⟨h0, h1, -, -⟩ := data_zero n
  rw [ODE.oscFree, h0, h1, Real.cos_sub, sub_zero, smul_eq_mul, smul_eq_mul]
  field_simp [(frequency_pos n).ne']

/-- `e^y - 1 ≤ y e^y` for real `y`. -/
theorem exp_sub_one_le (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have he : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, exp_zero]
  have hpos := Real.exp_pos y
  nlinarith

/-- The explicit error bound behind DLMF 18.15.27 with `M = 1`. -/
theorem abs_hermiteFunction_div_sub_cos_le (n : ℕ) (x : ℝ) :
    |hermiteFunction n x / hermiteLambda n - Real.cos (frequency n * x - n * π / 2)| ≤
      |x| ^ 3 * Real.exp (|x| ^ 3 / 3) / (3 * frequency n) := by
  obtain ⟨-, -, hM, hlam⟩ := data_zero n
  have hω := frequency_pos n
  have h1 := one_le_frequency n
  have hb := abs_hermiteFunction_sub_oscFree_le n x
  rw [hM, oscFree_eq] at hb
  have hy : 0 ≤ |x| ^ 3 / 3 / frequency n := by positivity
  have hy' : |x| ^ 3 / 3 / frequency n ≤ |x| ^ 3 / 3 := div_le_self (by positivity) h1
  have he := exp_sub_one_le (|x| ^ 3 / 3 / frequency n)
  have he' : Real.exp (|x| ^ 3 / 3 / frequency n) ≤ Real.exp (|x| ^ 3 / 3) := Real.exp_le_exp.2 hy'
  rw [show hermiteFunction n x / hermiteLambda n - Real.cos (frequency n * x - n * π / 2) =
      (hermiteFunction n x - hermiteLambda n * Real.cos (frequency n * x - n * π / 2)) /
          hermiteLambda n by
    field_simp, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
  calc _ ≤ hermiteLambda n * (Real.exp (|x| ^ 3 / 3 / frequency n) - 1) := hb
    _ ≤ hermiteLambda n * (|x| ^ 3 / 3 / frequency n * Real.exp (|x| ^ 3 / 3)) := by
        gcongr
        exact he.trans (mul_le_mul_of_nonneg_left he' hy)
    _ = _ := by field_simp

end HermiteFixedX

open HermiteFixedX

/-- **Hermite polynomials of large degree at a fixed point**, DLMF 18.15.27 with `M = 1`,
with an explicit error bound:
`|e^{-x²/2} H_n(x) / λ_n - cos (√(2n+1) x - nπ/2)| ≤ |x|³ e^{|x|³/3} / (3 √(2n+1))`. -/
@[dlmf 18.15.E27]
theorem abs_hermite_div_lambda_sub_cos_le (n : ℕ) (x : ℝ) :
    |Real.exp (-x ^ 2 / 2) * aeval x (hermitePolynomialH n) / hermiteLambda n -
        Real.cos (√(2 * n + 1) * x - n * π / 2)| ≤
      |x| ^ 3 * Real.exp (|x| ^ 3 / 3) / (3 * √(2 * n + 1)) := by
  have h := abs_hermiteFunction_div_sub_cos_le n x
  rwa [hermiteFunction, ← aeval_hermitePolynomialH_eq_eval] at h

/-- DLMF 18.15.27 with `M = 1`: `e^{-x²/2} H_n(x) = λ_n (cos (√(2n+1) x - nπ/2) + O(n^{-1/2}))`
as `n → ∞`, for fixed real `x`. -/
@[dlmf 18.15.E27]
theorem hermite_div_lambda_isBigO (x : ℝ) :
    (fun n : ℕ => Real.exp (-x ^ 2 / 2) * aeval x (hermitePolynomialH n) / hermiteLambda n -
        Real.cos (√(2 * n + 1) * x - n * π / 2)) =O[atTop]
      fun n : ℕ => (√(2 * n + 1))⁻¹ := by
  refine IsBigO.of_bound (|x| ^ 3 * Real.exp (|x| ^ 3 / 3) / 3) (Eventually.of_forall fun n => ?_)
  have hω : 0 < √(2 * (n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hω]
  calc _ ≤ |x| ^ 3 * Real.exp (|x| ^ 3 / 3) / (3 * √(2 * n + 1)) :=
        abs_hermite_div_lambda_sub_cos_le n x
    _ = _ := by field_simp

namespace HermiteFixedX

/-- Szegő's normalizing constant `Γ(n+1)/Γ(n/2+1)`. -/
@[expose]
def szegoConst (n : ℕ) : ℝ := Real.Gamma (n + 1) / Real.Gamma (n / 2 + 1)

/-- `szegoConst` unfolds to its defining formula. -/
theorem szegoConst_def (n : ℕ) :
    szegoConst n = Real.Gamma (n + 1) / Real.Gamma (n / 2 + 1) := rfl

/-- Szegő's normalizing constant is positive. -/
theorem szegoConst_pos (n : ℕ) : 0 < szegoConst n :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-- `λ_n` and Szegő's constant agree up to a factor `1 + O(1/n)`. -/
theorem lambda_div_szegoConst (n : ℕ) :
    hermiteLambda n / szegoConst n ≤ 2 ∧
      |hermiteLambda n / szegoConst n - 1| ≤ 3 / (2 * n + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : hermiteLambda (2 * m) = szegoConst (2 * m) := by
      simp only [hermiteLambda, even_two_mul m, ↓reduceIte, szegoConst]
    rw [h, div_self (szegoConst_pos _).ne']
    refine ⟨by norm_num, ?_⟩
    rw [sub_self, abs_zero]
    positivity
  · set Q := Real.Gamma (m + 1 / 2 + 1) / Real.Gamma (m + 1 / 2 + 1 / 2) with hQ
    have hω := frequency_pos (2 * m + 1)
    have hω2 : frequency (2 * m + 1) ^ 2 = 4 * m + 3 := by rw [frequency_sq]; push_cast; ring
    have hratio : hermiteLambda (2 * m + 1) / szegoConst (2 * m + 1) =
        2 * Q / frequency (2 * m + 1) := by
      have hne : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)
      simp only [hermiteLambda, hne, ↓reduceIte, szegoConst, hQ]
      have hG1 : Real.Gamma ((2 * m + 1 : ℕ) + 2) =
          ((2 * m + 1 : ℕ) + 1) * Real.Gamma ((2 * m + 1 : ℕ) + 1) := by
        rw [show ((2 * m + 1 : ℕ) : ℝ) + 2 = ((2 * m + 1 : ℕ) + 1) + 1 by ring,
          Real.Gamma_add_one (by positivity)]
      have hG2 : Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2 + 3 / 2) =
          ((m : ℝ) + 1) * Real.Gamma (m + 1 / 2 + 1 / 2) := by
        rw [show ((2 * m + 1 : ℕ) : ℝ) / 2 + 3 / 2 = ((m : ℝ) + 1 / 2 + 1 / 2) + 1 by
          push_cast; ring, Real.Gamma_add_one (by positivity)]
        ring
      have hG3 : ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 / 2 + 1 := by push_cast; ring
      rw [hG1, hG2, hG3, frequency]
      have h1 : 0 < Real.Gamma (((2 * m + 1 : ℕ) : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      have h2 : 0 < Real.Gamma ((m : ℝ) + 1 / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have h3 : 0 < Real.Gamma ((m : ℝ) + 1 / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      have h4 : 0 < √(2 * ((2 * m + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      field_simp
      push_cast
      ring
    obtain ⟨hlo, hhi⟩ := DLMF.Gamma.Gamma_ratio_bounds (x := (m : ℝ) + 1 / 2) (s := 1 / 2)
      (by positivity) (by norm_num) (by norm_num)
    rw [← hQ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hlo hhi
    have hQpos : 0 < Q := lt_of_le_of_lt (Real.sqrt_nonneg _) hlo
    have hQ2lo : (m : ℝ) + 1 / 2 < Q ^ 2 := (Real.sqrt_lt' hQpos).1 hlo
    have hQ2hi : Q ^ 2 < (m : ℝ) + 1 / 2 + 1 := (Real.lt_sqrt hQpos.le).1 hhi
    rw [hratio]
    set r := 2 * Q / frequency (2 * m + 1) with hr
    have hrω : r * frequency (2 * m + 1) = 2 * Q := by rw [hr]; field_simp
    have hr2 : r ^ 2 * (4 * m + 3) = 4 * Q ^ 2 := by
      rw [← hω2, ← mul_pow, hrω]; ring
    have hrpos : 0 < r := by positivity
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hden : (0 : ℝ) < 4 * m + 3 := by positivity
    have hr4 : r ^ 2 < 4 := by
      have : r ^ 2 * (4 * m + 3) < 4 * (4 * m + 3) := by nlinarith
      exact lt_of_mul_lt_mul_right this hden.le
    refine ⟨by nlinarith, ?_⟩
    rw [show 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 = 4 * m + 3 by push_cast; ring]
    have hup : (r - 1) * (4 * m + 3) ≤ 3 := by
      rcases le_or_gt r 1 with h | h
      · nlinarith
      · nlinarith [mul_nonneg (mul_nonneg hrpos.le (sub_nonneg.2 h.le)) hden.le]
    have hlo' : -3 ≤ (r - 1) * (4 * m + 3) := by
      rcases le_or_gt r 1 with h | h
      · nlinarith [mul_nonneg (mul_nonneg hrpos.le (sub_nonneg.2 h)) hden.le]
      · nlinarith
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hden]
      exact hlo'
    · rw [le_div_iff₀ hden]
      exact hup

end HermiteFixedX

/-- **Hermite polynomials of large degree at a fixed point** in Szegő's normalization
(Szegő, (8.22.8); Beals–Wong, §13.1), with an explicit error bound:
`|Γ(n/2+1)/Γ(n+1) e^{-x²/2} H_n(x) - cos (√(2n+1) x - nπ/2)| ≤
(3 + |x|³ e^{|x|³/3}) / √(2n+1)`. -/
theorem abs_hermite_scaled_sub_cos_le (n : ℕ) (x : ℝ) :
    |Real.exp (-x ^ 2 / 2) * aeval x (hermitePolynomialH n) * Real.Gamma (n / 2 + 1) /
          Real.Gamma (n + 1) - Real.cos (√(2 * n + 1) * x - n * π / 2)| ≤
      (3 + |x| ^ 3 * Real.exp (|x| ^ 3 / 3)) / √(2 * n + 1) := by
  obtain ⟨hρ2, hρ1⟩ := lambda_div_szegoConst n
  obtain ⟨-, -, -, hlam⟩ := data_zero n
  have hA := abs_hermite_div_lambda_sub_cos_le n x
  have hC := szegoConst_pos n
  have hω : 0 < √(2 * (n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hω1 : 1 ≤ √(2 * (n : ℝ) + 1) := one_le_frequency n
  set A := Real.exp (-x ^ 2 / 2) * aeval x (hermitePolynomialH n) / hermiteLambda n -
    Real.cos (√(2 * n + 1) * x - n * π / 2) with hAdef
  set c := Real.cos (√(2 * n + 1) * x - n * π / 2) with hc
  set ρ := hermiteLambda n / szegoConst n with hρ
  have hρpos : 0 < ρ := div_pos hlam hC
  have hexpr : Real.exp (-x ^ 2 / 2) * aeval x (hermitePolynomialH n) * Real.Gamma (n / 2 + 1) /
      Real.Gamma (n + 1) - c = A * ρ + c * (ρ - 1) := by
    rw [hAdef, hρ, szegoConst]
    have h1 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    field_simp
    ring
  rw [hexpr]
  have hc1 : |c| ≤ 1 := Real.abs_cos_le_one _
  have hK : 0 ≤ |x| ^ 3 * Real.exp (|x| ^ 3 / 3) := by positivity
  have hsq : 3 / (2 * (n : ℝ) + 1) ≤ 3 / √(2 * n + 1) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n + 1 by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hω (by nlinarith)
  calc |A * ρ + c * (ρ - 1)| ≤ |A| * ρ + 1 * |ρ - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hρpos]
        gcongr
    _ ≤ |x| ^ 3 * Real.exp (|x| ^ 3 / 3) / (3 * √(2 * n + 1)) * 2 +
          1 * (3 / √(2 * n + 1)) := by
        gcongr
        exact hρ1.trans hsq
    _ = (3 + 2 / 3 * (|x| ^ 3 * Real.exp (|x| ^ 3 / 3))) / √(2 * n + 1) := by
        field_simp
        ring
    _ ≤ (3 + |x| ^ 3 * Real.exp (|x| ^ 3 / 3)) / √(2 * n + 1) :=
        div_le_div_of_nonneg_right (by linarith) hω.le

/-- Szegő's form (8.22.8): `Γ(n/2+1)/Γ(n+1) e^{-x²/2} H_n(x) = cos (√(2n+1) x - nπ/2) +
O(n^{-1/2})` as `n → ∞`, for fixed real `x`. -/
theorem hermite_scaled_isBigO (x : ℝ) :
    (fun n : ℕ => Real.exp (-x ^ 2 / 2) * aeval x (hermitePolynomialH n) * Real.Gamma (n / 2 + 1) /
          Real.Gamma (n + 1) - Real.cos (√(2 * n + 1) * x - n * π / 2)) =O[atTop]
      fun n : ℕ => (√(2 * n + 1))⁻¹ := by
  refine IsBigO.of_bound (3 + |x| ^ 3 * Real.exp (|x| ^ 3 / 3))
    (Eventually.of_forall fun n => ?_)
  have hω : 0 < √(2 * (n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hω, ← div_eq_mul_inv]
  exact abs_hermite_scaled_sub_cos_le n x

end DLMF.OrthogonalPolynomials
