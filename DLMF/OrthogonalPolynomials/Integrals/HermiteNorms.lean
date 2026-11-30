/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import DLMF.OrthogonalPolynomials.Classical
import DLMF.Hypergeometric.IntegralRepresentations
import DLMF.Hypergeometric.Continuation
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Norms of Jacobi, Laguerre, Hermite and Legendre polynomials

Orthogonality and squared norms of the Jacobi, Laguerre, Hermite and Legendre polynomials
(DLMF Table 18.3.1), with the Gaussian and Beta integrals they rest on.

## Main definitions

* `hermiteRealPolynomial`: the physicists' Hermite polynomials as real polynomials.

## Main results

* `jacobi_norm`, `jacobi_norm_all`: Jacobi squared norms, DLMF Table 18.3.1.
* `laguerrePolynomialL_norm`, `hermitePolynomialH_orthogonality`, `hermite_orthogonality`:
  Laguerre norms and Hermite orthogonality in both normalizations, DLMF Table 18.3.1.
* `legendre_orthogonality`: Legendre orthogonality, DLMF Table 18.3.1.

## Implementation notes

Jacobi norms reduce by weighted integration by parts to shifted parameters and end at the
Beta integral; the denominator in `jacobi_norm_all` is regular at degree zero. Legendre norms
follow from the three-term recurrence.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Hypergeometric (Gamma_add_nat_eq_pochhammer_mul_Gamma)

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- `x^k e^{-x²}` is integrable. -/
theorem integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-(x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (k : ℝ)) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [Real.rpow_natCast]

/-- Physicists' Hermite polynomials as real polynomials. -/
abbrev hermiteRealPolynomial (n : ℕ) : ℝ[X] := (hermitePolynomialH n).map (Int.castRingHom ℝ)

/-- Evaluating the integer Hermite polynomial at a real point agrees with its real form. -/
theorem aeval_hermitePolynomialH_eq_eval (n : ℕ) (x : ℝ) :
    (aeval x (hermitePolynomialH n) : ℝ) = (hermiteRealPolynomial n).eval x := by
  rw [aeval_def, hermiteRealPolynomial, eval_map]
  congr 1

/-- The recursion `H_{n+1} = 2X H_n - H_n'` for the real Hermite polynomials. -/
theorem hermiteRealPolynomial_succ (n : ℕ) :
    hermiteRealPolynomial (n + 1) = 2 * X * hermiteRealPolynomial n -
        derivative (hermiteRealPolynomial n) := by
  simp [hermiteRealPolynomial, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

/-- Rodrigues step: the derivative of `H_n(x) e^{-x²}` is `-H_{n+1}(x) e^{-x²}`. -/
theorem hasDerivAt_hermite_gauss (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (hermiteRealPolynomial n).eval y * Real.exp (-(y ^ 2)))
      (-((hermiteRealPolynomial (n + 1)).eval x * Real.exp (-(x ^ 2)))) x := by
  have hg : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2))) (Real.exp (-(x ^ 2)) * (-(2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).neg).exp
    simpa using this
  have h := ((hermiteRealPolynomial n).hasDerivAt x).mul hg
  convert h using 1
  rw [hermiteRealPolynomial_succ, eval_sub, eval_mul, eval_mul, eval_X]
  simp
  ring

/-- Repeated integration by parts against the Hermite–Gaussian. -/
theorem integral_eval_mul_hermite_gauss (n : ℕ) :
    ∀ q : ℝ[X], ∫ x : ℝ, q.eval x * ((hermiteRealPolynomial n).eval x * Real.exp (-(x ^ 2))) =
      ∫ x : ℝ, (derivative^[n] q).eval x * Real.exp (-(x ^ 2)) := by
  induction n with
  | zero => intro q; simp [hermiteRealPolynomial]
  | succ n ih =>
    intro q
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => q.eval x) (u' := fun x => (derivative q).eval x)
      (v := fun x => (hermiteRealPolynomial n).eval x * Real.exp (-(x ^ 2)))
      (v' := fun x => -((hermiteRealPolynomial (n + 1)).eval x * Real.exp (-(x ^ 2))))
      (fun x _ => q.hasDerivAt x) (fun x _ => hasDerivAt_hermite_gauss n x)
      (by
        have := (TauCeti.integrable_eval_mul_exp_neg_sq (q * hermiteRealPolynomial (n + 1))).neg
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.mul_apply, eval_mul, Pi.neg_apply]; ring)
      (by
        have := TauCeti.integrable_eval_mul_exp_neg_sq (derivative q * hermiteRealPolynomial n)
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.mul_apply, eval_mul]; ring)
      (by
        have := TauCeti.integrable_eval_mul_exp_neg_sq (q * hermiteRealPolynomial n)
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.mul_apply, eval_mul]; ring)
    have h1 : ∫ x : ℝ, q.eval x * ((hermiteRealPolynomial (n + 1)).eval x * Real.exp (-(x ^ 2))) =
        -∫ x : ℝ, q.eval x * -((hermiteRealPolynomial (n + 1)).eval x * Real.exp (-(x ^ 2))) := by
      rw [← integral_neg]; congr 1; funext x; ring
    rw [h1, hibp, neg_neg, ih, Function.iterate_succ_apply]

/-- `H_n` has degree at most `n` and leading coefficient `2ⁿ`. -/
theorem hermiteRealPolynomial_natDegree_coeff (n : ℕ) :
    (hermiteRealPolynomial n).natDegree ≤ n ∧ (hermiteRealPolynomial n).coeff n = 2 ^ n := by
  induction n with
  | zero => simp [hermiteRealPolynomial]
  | succ n ih =>
    obtain ⟨hd, hc⟩ := ih
    rw [hermiteRealPolynomial_succ]
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_mul_le).trans ?_
        have : (2 * X : ℝ[X]).natDegree ≤ 1 := by
          rw [show (2 * X : ℝ[X]) = C 2 * X by rw [← map_ofNat C 2]]
          exact (natDegree_C_mul_le 2 X).trans natDegree_X_le
        omega
      · exact (natDegree_derivative_le _).trans (by omega)
    · rw [coeff_sub, show (2 * X : ℝ[X]) = C 2 * X by rw [← map_ofNat C 2], mul_assoc,
                                                        coeff_C_mul, coeff_X_mul,
        hc, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]
      ring

/-- Scaling Mathlib's Beta integral gives the power moments used in Laguerre
convolutions, including singular but integrable endpoints. -/
theorem integral_cpow_mul_sub_cpow {a b : ℂ} {x : ℝ}
    (ha : -1 < a.re) (hb : -1 < b.re) (hx : 0 < x) :
    (∫ t : ℝ in (0 : ℝ)..x, (t : ℂ) ^ a * ((x : ℂ) - t) ^ b) =
      (x : ℂ) ^ (a + b + 1) * (Gamma (a + 1) * Gamma (b + 1) / Gamma (a + b + 2)) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ a * ((x : ℂ) - t) ^ b
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hs := intervalIntegral.smul_integral_comp_mul_left f x (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, Complex.real_smul] at hs
  have hpow : (x : ℂ) * (x : ℂ) ^ a * (x : ℂ) ^ b = (x : ℂ) ^ (a + b + 1) := by
    calc
      _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ a * (x : ℂ) ^ b := by rw [cpow_one]
      _ = _ := by
        rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]
        congr 1
        ring
  have hi : (∫ t : ℝ in (0 : ℝ)..x, f t) =
      (x : ℂ) ^ (a + b + 1) * betaIntegral (a + 1) (b + 1) := by
    rw [← hs, betaIntegral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have hp : ((x : ℂ) * (1 - (t : ℂ))) ^ b = (x : ℂ) ^ b * (1 - (t : ℂ)) ^ b := by
      simpa only [ofReal_sub, ofReal_one] using
        mul_cpow_ofReal_nonneg hx.le (sub_nonneg.mpr ht.2.le) b
    dsimp [f]
    simp only [ofReal_mul, add_sub_cancel_right]
    rw [show (x : ℂ) - (x : ℂ) * t = (x : ℂ) * (1 - (t : ℂ)) by ring,
      mul_cpow_ofReal_nonneg hx.le ht.1.le, hp]
    linear_combination (t : ℂ) ^ a * (1 - (t : ℂ)) ^ b * hpow
  rw [betaIntegral_eq_Gamma_mul_div (a + 1) (b + 1) (by simp; linarith) (by simp; linarith)] at hi
  simpa only [show a + 1 + (b + 1) = a + b + 2 by ring] using hi

/-- Integrability of scaled Beta kernels, including integrable endpoint singularities. -/
theorem intervalIntegrable_cpow_mul_sub_cpow {a b : ℂ} {x : ℝ}
    (ha : -1 < a.re) (hb : -1 < b.re) (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ a * ((x : ℂ) - t) ^ b) volume 0 x := by
  have hi := (betaIntegral_convergent (u := a + 1) (v := b + 1)
    (by simp; linarith) (by simp; linarith)).comp_mul_left (c := x⁻¹)
  simp only [add_sub_cancel_right, zero_div, one_div, inv_inv] at hi
  apply (hi.const_mul ((x : ℂ) ^ a * (x : ℂ) ^ b)).congr_ae
  apply (ae_restrict_mem measurableSet_Ioc).mono
  intro t ht
  simp only [min_eq_left hx.le, max_eq_right hx.le, Set.mem_Ioc] at ht
  dsimp only
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - x⁻¹ * t := by
    rw [inv_mul_eq_div]; exact sub_nonneg.mpr ((div_le_one hx).mpr ht.2)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have he : (x : ℂ) * ((x⁻¹ * t : ℝ) : ℂ) = t := by
    push_cast; field_simp
  have he' : (x : ℂ) * ((1 - x⁻¹ * t : ℝ) : ℂ) = (x : ℂ) - t := by
    push_cast; field_simp
  have hp := mul_cpow_ofReal_nonneg hx.le
    (mul_nonneg (inv_nonneg.mpr hx.le) ht0) a
  have hp' := mul_cpow_ofReal_nonneg hx.le ht1 b
  rw [he] at hp
  rw [he'] at hp'
  simp only [ofReal_sub, ofReal_one] at hp'
  rw [hp, hp']
  ring

/-- Integrability of the Jacobi weight on its orthogonality interval. -/
theorem intervalIntegrable_jacobi_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ)) ^ (α : ℂ) *
      (1 + (t : ℂ)) ^ (β : ℂ)) volume (-1) 1 := by
  have hi := (intervalIntegrable_cpow_mul_sub_cpow (a := (β : ℂ)) (b := (α : ℂ))
    hβ hα (show (0 : ℝ) < 2 by norm_num)).comp_add_right 1
  norm_num only [zero_sub, sub_self, sub_add_cancel] at hi
  convert hi using 1
  · ext t
    push_cast
    rw [show (2 : ℂ) - ((t : ℂ) + 1) = 1 - t by ring]
    rw [add_comm (t : ℂ) 1]
    ring

/-- Integrability of Jacobi polynomial products against their weight. -/
theorem intervalIntegrable_jacobi_product {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    IntervalIntegrable (fun t : ℝ => jacobiPolynomialP α β m t * jacobiPolynomialP α β n t *
      (1 - (t : ℂ)) ^ (α : ℂ) * (1 + (t : ℂ)) ^ (β : ℂ)) volume (-1) 1 := by
  have hP (k : ℕ) : Continuous (fun t : ℝ => jacobiPolynomialP α β k t) :=
    (continuous_iff_continuousAt.mpr fun z =>
        (analyticAt_jacobiPolynomialP α β k z).continuousAt).comp
      continuous_ofReal
  convert (intervalIntegrable_jacobi_weight hα hβ).continuousOn_mul
    ((hP m).mul (hP n)).continuousOn using 1
  ext t
  simp only [Pi.mul_apply]
  ring

/-- Integration by parts reduces a Jacobi squared norm to a shifted norm. -/
theorem jacobi_norm_shift {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    4 * (n + 1 : ℂ) * (∫ t : ℝ in (-1 : ℝ)..1, jacobiPolynomialP α β (n + 1) t ^ 2 *
      (1 - (t : ℂ)) ^ (α : ℂ) * (1 + (t : ℂ)) ^ (β : ℂ)) =
    (n + α + β + 2 : ℂ) * (∫ t : ℝ in (-1 : ℝ)..1, jacobiPolynomialP (α + 1) (β + 1) n t ^ 2 *
      (1 - (t : ℂ)) ^ (α + 1 : ℂ) * (1 + (t : ℂ)) ^ (β + 1 : ℂ)) := by
  let w (a b : ℝ) (t : ℝ) : ℂ := (1 - (t : ℂ)) ^ (a : ℂ) * (1 + (t : ℂ)) ^ (b : ℂ)
  let g (t : ℝ) : ℂ := w (α + 1) (β + 1) t * jacobiPolynomialP (α + 1) (β + 1) n t
  let H (t : ℝ) : ℂ := g t * jacobiPolynomialP α β (n + 1) t
  let f (a b : ℝ) (k : ℕ) (t : ℝ) : ℂ := jacobiPolynomialP a b k t ^ 2 * w a b t
  have hP (a b : ℝ) (k : ℕ) : Continuous (fun t : ℝ => jacobiPolynomialP a b k t) :=
    (continuous_iff_continuousAt.mpr fun z =>
        (analyticAt_jacobiPolynomialP a b k z).continuousAt).comp
      continuous_ofReal
  have hw : ContinuousOn (w (α + 1) (β + 1)) (Set.Icc (-1) 1) := by
    intro t ht
    dsimp only [w]
    apply ContinuousWithinAt.mul
    · exact ((continuousAt_cpow_const_of_re_pos (z := 1 - (t : ℂ))
        (Or.inl (by simp; linarith [ht.2]))
        (show 0 < ((α + 1 : ℝ) : ℂ).re by simp; linarith)).comp (x := t)
        (show ContinuousAt (fun u : ℝ => 1 - (u : ℂ)) t by fun_prop)).continuousWithinAt
    · exact ((continuousAt_cpow_const_of_re_pos (z := 1 + (t : ℂ))
        (Or.inl (by simp; linarith [ht.1]))
        (show 0 < ((β + 1 : ℝ) : ℂ).re by simp; linarith)).comp (x := t)
        (show ContinuousAt (fun u : ℝ => 1 + (u : ℂ)) t by fun_prop)).continuousWithinAt
  have hHcont : ContinuousOn H (Set.Icc (-1) 1) := by
    simpa only [H, g, ofReal_add, ofReal_one, Pi.mul_def] using
      (hw.mul (hP (α + 1) (β + 1) n).continuousOn).mul (hP α β (n + 1)).continuousOn
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (-1) 1) : HasDerivAt H
      (-2 * (n + 1 : ℂ) * f α β (n + 1) t +
        (n + α + β + 2 : ℂ) / 2 * f (α + 1) (β + 1) n t) t := by
    have h1 : 1 - (t : ℂ) ∈ slitPlane := Or.inl (by simp; linarith [ht.2])
    have h2 : 1 + (t : ℂ) ∈ slitPlane := Or.inl (by simp; linarith [ht.1])
    have hA := ((((hasDerivAt_id' (t : ℂ)).const_sub 1).cpow_const
      (c := ((α + 1 : ℝ) : ℂ)) h1).comp_ofReal)
    have hB := ((((hasDerivAt_id' (t : ℂ)).const_add 1).cpow_const
      (c := ((β + 1 : ℝ) : ℂ)) h2).comp_ofReal)
    have hJ := (analyticAt_jacobiPolynomialP ((α + 1 : ℝ) : ℂ) ((β + 1 : ℝ) : ℂ) n
        (t : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
    have hg : DifferentiableAt ℝ g t := by
      simpa only [g, w, ofReal_add, ofReal_one, Function.comp_apply, Pi.mul_def] using
        ((hA.mul hB).mul hJ).differentiableAt
    have he := jacobi_weighted_derivative (α := α + 1) (β := β + 1)
      (by linarith) n ht
    simp only [ofReal_add, ofReal_one, add_sub_cancel_right, add_sub_cancel_right] at he
    have he' : deriv g t = -2 * (n + 1 : ℂ) * w α β t * jacobiPolynomialP α β (n + 1) t := by
      simpa only [g, w, ofReal_add, ofReal_one, mul_assoc] using he
    have hJ' :=
        (analyticAt_jacobiPolynomialP (α : ℂ) β (n + 1)
            (t : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
    rw [jacobi_derivative hα] at hJ'
    have h := hg.hasDerivAt.mul hJ'
    rw [he'] at h
    convert h using 1
    dsimp [H, g, f, w]
    push_cast
    ring
  have hf (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (k : ℕ) :
      IntervalIntegrable (f a b k) volume (-1) 1 := by
    simpa only [f, w, pow_two, mul_assoc] using intervalIntegrable_jacobi_product ha hb k k
  have hi := ((hf α β hα hβ (n + 1)).const_mul (-2 * (n + 1 : ℂ))).add
    ((hf (α + 1) (β + 1) (by linarith) (by linarith) n).const_mul ((n + α + β + 2 : ℂ) / 2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hHcont hd hi
  have ha0 : ((α + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hb0 : ((β + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  simp only [H, g, w, ofReal_one, ofReal_neg, sub_self, add_neg_cancel,
    zero_cpow ha0, zero_cpow hb0, zero_mul, mul_zero] at he
  rw [intervalIntegral.integral_add (f := fun t => -2 * (n + 1 : ℂ) * f α β (n + 1) t)
    (g := fun t => (n + α + β + 2 : ℂ) / 2 * f (α + 1) (β + 1) n t)
    ((hf α β hα hβ (n + 1)).const_mul _)
        ((hf (α + 1) (β + 1) (by linarith) (by linarith) n).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  dsimp [f, w] at he
  push_cast at he ⊢
  simp only [mul_assoc] at he ⊢
  linear_combination -2 * he

/-- The Jacobi weight integral in a form regular throughout the orthogonality range. -/
theorem integral_jacobi_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    (∫ t : ℝ in (-1 : ℝ)..1, (1 - (t : ℂ)) ^ (α : ℂ) * (1 + (t : ℂ)) ^ (β : ℂ)) =
      (2 : ℂ) ^ ((α : ℂ) + β + 1) * (Gamma ((α : ℂ) + 1) * Gamma ((β : ℂ) + 1) /
        Gamma ((α : ℂ) + β + 2)) := by
  have he := intervalIntegral.integral_comp_add_right
    (fun t : ℝ => (t : ℂ) ^ (β : ℂ) * ((2 : ℂ) - t) ^ (α : ℂ)) 1
    (a := (-1 : ℝ)) (b := 1)
  norm_num only [neg_add_cancel, one_add_one_eq_two] at he
  have hm := integral_cpow_mul_sub_cpow (a := (β : ℂ)) (b := (α : ℂ)) hβ hα
    (by norm_num : (0 : ℝ) < 2)
  norm_num only [ofReal_ofNat] at hm
  rw [hm] at he
  calc
    _ = ∫ t : ℝ in (-1 : ℝ)..1, ((t + 1 : ℝ) : ℂ) ^ (β : ℂ) *
        ((2 : ℂ) - ((t + 1 : ℝ) : ℂ)) ^ (α : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      push_cast
      rw [show (2 : ℂ) - ((t : ℂ) + 1) = 1 - t by ring, add_comm (t : ℂ) 1]
      ring
    _ = _ := by rw [he, add_comm (β : ℂ) α, mul_comm (Gamma ((β : ℂ) + 1))]

/-- Jacobi squared norms at all degrees, with a denominator regular at degree zero. -/
theorem jacobi_norm_all {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (∫ t : ℝ in (-1 : ℝ)..1, jacobiPolynomialP α β n t ^ 2 *
      (1 - (t : ℂ)) ^ (α : ℂ) * (1 + (t : ℂ)) ^ (β : ℂ)) =
      (2 : ℂ) ^ ((α : ℂ) + β + 1) * Gamma ((α : ℂ) + n + 1) * Gamma ((β : ℂ) + n + 1) *
        pochhammer ((α : ℂ) + β + n + 1) n /
          (n.factorial * Gamma ((α : ℂ) + β + 2 * n + 2)) := by
  induction n generalizing α β with
  | zero => simpa only [jacobiPolynomialP_zero, one_pow, one_mul, Nat.cast_zero, add_zero, mul_zero,
      pochhammer_zero, mul_one, Nat.factorial_zero, Nat.cast_one, mul_div_assoc,
          mul_assoc] using integral_jacobi_weight hα hβ
  | succ n ih =>
    have h := jacobi_norm_shift hα hβ n
    have hih := ih (by linarith : -1 < α + 1) (by linarith : -1 < β + 1)
    push_cast at hih
    rw [hih] at h
    have hn : (4 : ℂ) * (n + 1 : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn
    rw [h]
    push_cast
    rw [pochhammer_succ_left, Nat.factorial_succ]
    push_cast
    have hp : (2 : ℂ) ^ (((α : ℂ) + 1) + ((β : ℂ) + 1) + 1) =
        4 * (2 : ℂ) ^ ((α : ℂ) + β + 1) := by
      rw [show ((α : ℂ) + 1) + ((β : ℂ) + 1) + 1 = ((α : ℂ) + β + 1) + 2 by ring,
        cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      norm_num
      ring
    rw [hp]
    have hG : Gamma ((α : ℂ) + β + 2 * n + 4) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [show ((α : ℂ) + 1) + n + 1 = (α : ℂ) + (n + 1) + 1 by ring,
      show ((β : ℂ) + 1) + n + 1 = (β : ℂ) + (n + 1) + 1 by ring,
      show ((α : ℂ) + 1) + ((β : ℂ) + 1) + n + 1 = ((α : ℂ) + β + (n + 1) + 1) + 1 by ring,
      show ((α : ℂ) + 1) + ((β : ℂ) + 1) + 2 * n + 2 = (α : ℂ) + β + 2 * n + 4 by ring,
      show (α : ℂ) + β + 2 * (n + 1) + 2 = (α : ℂ) + β + 2 * n + 4 by ring]
    field_simp
    ring

/-- The squared norm of the Jacobi polynomial of positive degree, for `-1 < α` and `-1 < β` (DLMF
Table 18.3.1): `∫ x : ℝ in (-1 : ℝ)..1, jacobiPolynomialP α β (n + 1) x ^ 2 * (1 - (x : ℂ)) ^ (α
: ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) = (2 : ℂ) ^ ((α : ℂ) + β + 1) * Gamma (n + (α : ℂ) + 2) * Gamma
(n + (β : ℂ) + 2) / ((2 * n + α + β + 3) * (n + 1).factorial * Gamma (n + (α : ℂ) + β + 2))`. -/
@[dlmf 18.3.T1]
theorem jacobi_norm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x : ℝ in (-1 : ℝ)..1, jacobiPolynomialP α β (n + 1) x ^ 2 *
      (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) =
      (2 : ℂ) ^ ((α : ℂ) + β + 1) * Gamma (n + (α : ℂ) + 2) * Gamma (n + (β : ℂ) + 2) /
      ((2 * n + α + β + 3) * (n + 1).factorial * Gamma (n + (α : ℂ) + β + 2)) := by
  rw [jacobi_norm_all hα hβ]
  have hz : 0 < ((α : ℂ) + β + n + 2).re := by
    simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hg := Gamma_add_nat_div_Gamma_eq (n := n + 1) ((α : ℂ) + β + n + 2)
    (Complex.ne_neg_natCast_of_re_pos hz)
  change _ = pochhammer ((α : ℂ) + β + n + 2) (n + 1) at hg
  push_cast at hg ⊢
  rw [show (α : ℂ) + β + (n + 1) + 1 = (α : ℂ) + β + n + 2 by ring, ← hg,
    show (α : ℂ) + β + n + 2 + (n + 1) = (α : ℂ) + β + 2 * n + 3 by ring,
    show (α : ℂ) + β + 2 * (n + 1) + 2 = ((α : ℂ) + β + 2 * n + 3) + 1 by ring,
    Gamma_add_one ((α : ℂ) + β + 2 * n + 3) (by
      have hp : 0 < ((α : ℂ) + β + 2 * n + 3).re := by
        simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      intro he; rw [he] at hp; simp at hp)]
  have hG : Gamma ((α : ℂ) + β + 2 * n + 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  rw [show (α : ℂ) + (n + 1) + 1 = n + (α : ℂ) + 2 by ring,
    show (β : ℂ) + (n + 1) + 1 = n + (β : ℂ) + 2 by ring,
    show (α : ℂ) + β + n + 2 = n + (α : ℂ) + β + 2 by ring,
    show (α : ℂ) + β + 2 * n + 3 = 2 * n + (α : ℂ) + β + 3 by ring] at *
  have hG' : Gamma ((n : ℂ) * 2 + α + β + 3) ≠ 0 := by
    convert hG using 1
    congr 1
    ring
  field_simp [hG']

/-- The squared Laguerre norm for the weight `x^α exp (-x)` on the positive ray. -/
@[dlmf 18.3.T1]
theorem laguerrePolynomialL_norm {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ x : ℝ in Set.Ioi 0, laguerrePolynomialL α n x ^ 2 * exp (-x) * (x : ℂ) ^ (α : ℂ) =
      Gamma (n + (α : ℂ) + 1) / n.factorial := by
  have heq : (fun x : ℝ => laguerrePolynomialL α n x ^ 2 * exp (-x) * (x : ℂ) ^ (α : ℂ)) =
      fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        (pochhammer ((α : ℂ) + 1) n / n.factorial * kummerMCoeff (-(n : ℂ)) (α + 1) k) *
          (laguerrePolynomialL α n x * (x : ℂ) ^ k * (x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ))) := by
    funext x
    rw [pow_two]
    conv_lhs => arg 1; arg 1; arg 1; rw [laguerrePolynomialL_eq_sum_coeff (α : ℂ) n]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq, integral_finsetSum _ (fun k _ =>
    (integrable_laguerrePolynomialL_mul_monomial hα n k).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul, integral_laguerrePolynomialL_mul_monomial hα]
  rw [Finset.sum_eq_single n]
  · have hc : ∀ j : ℕ, (α : ℂ) + 1 ≠ -j := Complex.ne_neg_natCast_of_re_pos (by
      simp only [add_re, ofReal_re, one_re]; linarith)
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hp := pochhammer_ne_zero_of_not_neg_nat hc n
    change (pochhammer ((α : ℂ) + 1) n / n.factorial *
      (pochhammer (-(n : ℂ)) n / (pochhammer ((α : ℂ) + 1) n * n.factorial))) *
      (Gamma ((α : ℂ) + n + 1) * pochhammer (-(n : ℂ)) n / n.factorial) = _
    rw [pochhammer_neg_coe_nat, Nat.descFactorial_self]
    have hs : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [show (α : ℂ) + n + 1 = n + (α : ℂ) + 1 by ring]
    field_simp [hn, hp]
    linear_combination (Gamma (n + (α : ℂ) + 1)) * hs
  · intro k hk hkn
    have hlt : k < n := by have := Finset.mem_range.mp hk; omega
    rw [pochhammer_neg_nat_eq_zero hlt]
    simp
  · simp

/-- Orthogonality and norms of the Hermite polynomials with the weight `e^{-x²}` (DLMF Table
18.3.1): `∫ x : ℝ, (aeval x (hermitePolynomialH m) : ℝ) * aeval x (hermitePolynomialH n) *
Real.exp (-(x ^ 2)) = if m = n then Real.sqrt Real.pi * 2 ^ n * n.factorial else 0`. -/
@[dlmf 18.3.T1]
theorem hermitePolynomialH_orthogonality (m n : ℕ) :
    ∫ x : ℝ, (aeval x (hermitePolynomialH m) : ℝ) * aeval x (hermitePolynomialH n) *
        Real.exp (-(x ^ 2)) =
      if m = n then Real.sqrt Real.pi * 2 ^ n * n.factorial else 0 := by
  have key : ∀ a b : ℕ, ∫ x : ℝ, (aeval x (hermitePolynomialH a) : ℝ) *
      aeval x (hermitePolynomialH b) *
      Real.exp (-(x ^ 2)) = ∫ x : ℝ, (derivative^[b] (hermiteRealPolynomial a)).eval x *
        Real.exp (-(x ^ 2)) := fun a b => by
    rw [← integral_eval_mul_hermite_gauss b]
    congr 1; funext x
    rw [aeval_hermitePolynomialH_eq_eval, aeval_hermitePolynomialH_eq_eval]; ring
  have hzero : ∀ a b : ℕ, a < b → ∫ x : ℝ,
      (aeval x (hermitePolynomialH a) : ℝ) * aeval x (hermitePolynomialH b) *
      Real.exp (-(x ^ 2)) = 0 := fun a b hab => by
    rw [key, iterate_derivative_eq_zero ((hermiteRealPolynomial_natDegree_coeff a).1.trans_lt hab)]
    simp
  split_ifs with hmn
  · subst hmn
    rw [key]
    obtain ⟨hd, hc⟩ := hermiteRealPolynomial_natDegree_coeff m
    have hconst : derivative^[m] (hermiteRealPolynomial m) = C ((m ! : ℝ) * 2 ^ m) := by
      rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans (by omega)),
        coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hc, nsmul_eq_mul]
    simp only [hconst, eval_C]
    rw [integral_const_mul, show (fun x : ℝ => Real.exp (-(x ^ 2))) =
      fun x => Real.exp (-1 * x ^ 2) by funext x; ring_nf, integral_gaussian, div_one]
    ring
  · rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact hzero m n h
    · rw [← hzero n m h]
      congr 1; funext x; ring

/-- Orthogonality and norms of the probabilists' Hermite polynomials with the weight `e^{-x²/2}`
(DLMF Table 18.3.1): `∫ x : ℝ, (aeval x (hermite m) : ℝ) * aeval x (hermite n) * Real.exp (-(x ^
2) / 2) = if m = n then Real.sqrt (2 * Real.pi) * n.factorial else 0`. -/
@[dlmf 18.3.T1]
theorem hermite_orthogonality (m n : ℕ) :
    ∫ x : ℝ, (aeval x (hermite m) : ℝ) * aeval x (hermite n) * Real.exp (-(x ^ 2) / 2) =
      if m = n then Real.sqrt (2 * Real.pi) * n.factorial else 0 := by
  simpa only [neg_div, mul_comm] using
    TauCeti.integral_hermite_mul_hermite_mul_gaussian m n

/-- Orthogonality and norms of the Legendre polynomials on `[-1, 1]` (DLMF Table 18.3.1): `∫ x : ℝ
in (-1 : ℝ)..1, legendrePolynomialP m x * legendrePolynomialP n x = if m = n then 2 / (2 * (n :
ℂ) + 1) else 0`. -/
@[dlmf 18.3.T1]
theorem legendre_orthogonality (m n : ℕ) :
    ∫ x : ℝ in (-1 : ℝ)..1, legendrePolynomialP m x * legendrePolynomialP n x =
      if m = n then 2 / (2 * (n : ℂ) + 1) else 0 := by
  let K : ℕ → ℕ → ℂ := fun i j => ∫ x : ℝ in (-1 : ℝ)..1, legendrePolynomialP i x *
      legendrePolynomialP j x
  let J : ℕ → ℕ → ℂ := fun i j => ∫ x : ℝ in (-1 : ℝ)..1,
    (x : ℂ) * legendrePolynomialP i x * legendrePolynomialP j x
  have hL (i : ℕ) : Continuous (fun x : ℝ => legendrePolynomialP i x) :=
    (continuous_iff_continuousAt.mpr fun z =>
      ((analyticOnNhd_jacobiPolynomialP 0 0 i) z (Set.mem_univ z)).continuousAt).comp
          continuous_ofReal
  have hK (i j : ℕ) : IntervalIntegrable
      (fun x : ℝ => legendrePolynomialP i x * legendrePolynomialP j x) volume (-1) 1 :=
    ((hL i).mul (hL j)).intervalIntegrable _ _
  have hJ (i j : ℕ) : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) * legendrePolynomialP i x * legendrePolynomialP j x) volume (-1) 1 :=
    ((continuous_ofReal.mul (hL i)).mul (hL j)).intervalIntegrable _ _
  have hzero (i j : ℕ) (hij : i ≠ j) : K i j = 0 := by
    simpa only [K, legendrePolynomialP, ofReal_zero, cpow_zero, mul_one] using
      jacobiPolynomialP_orthogonal (α := 0) (β := 0) (by norm_num) (by norm_num) hij
  have hR (i j : ℕ) : (i + 2 : ℂ) * K (i + 2) j =
      (2 * i + 3 : ℂ) * J (i + 1) j - (i + 1 : ℂ) * K i j := by
    dsimp [K, J]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hJ (i + 1) j).const_mul _) ((hK i j).const_mul _)]
    apply intervalIntegral.integral_congr
    intro x _
    linear_combination legendrePolynomialP j x * legendrePolynomialP_recurrence i x
  have hJsym (i j : ℕ) : J i j = J j i :=
    intervalIntegral.integral_congr fun x _ => by ring
  have hnorm : ∀ i : ℕ, K i i = 2 / (2 * (i : ℂ) + 1) := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => norm_num [K, legendrePolynomialP_zero]
    | one =>
      have h := hR 0 0
      rw [hzero 2 0 (by omega)] at h
      have h00 : K 0 0 = 2 := by norm_num [K, legendrePolynomialP_zero]
      have h10 : J 1 0 = K 1 1 := by simp [J, K, legendrePolynomialP_zero]
      rw [h00, h10] at h
      norm_num at h ⊢
      linear_combination -h / 3
    | more i _hi hi1 =>
      have h₁ := hR i (i + 2)
      have h₂ := hR (i + 1) (i + 1)
      rw [hzero i (i + 2) (by omega), mul_zero, sub_zero] at h₁
      rw [hzero (i + 1 + 2) (i + 1) (by omega), mul_zero, hi1] at h₂
      have hsym : J (i + 1 + 1) (i + 1) = J (i + 1) (i + 2) := by
        simpa only [Nat.add_assoc] using hJsym (i + 2) (i + 1)
      rw [hsym] at h₂
      have hd : (2 * (i + 2 : ℂ) + 1) ≠ 0 := by
        have hp : 0 < (2 * (i + 2 : ℂ) + 1).re := by simp; positivity
        intro h; rw [h] at hp; simp at hp
      have hd1 : (2 * (i + 1 : ℂ) + 1) ≠ 0 := by
        have hp : 0 < (2 * (i + 1 : ℂ) + 1).re := by simp; positivity
        intro h; rw [h] at hp; simp at hp
      have hn : (i + 2 : ℂ) ≠ 0 := by
        have hp : 0 < (i + 2 : ℂ).re := by simp; positivity
        intro h; rw [h] at hp; simp at hp
      push_cast at h₁ h₂ ⊢
      apply (eq_div_iff hd).mpr
      have h₂' : (2 * (i : ℂ) + 5) * J (i + 1) (i + 2) *
          (2 * (i : ℂ) + 3) = 2 * ((i : ℂ) + 2) := by
        have he : (2 * (i : ℂ) + 5) * J (i + 1) (i + 2) =
            (2 * ((i : ℂ) + 2)) / (2 * (i : ℂ) + 3) := by
          linear_combination -h₂
        exact (eq_div_iff (by convert hd1 using 1; ring)).mp he
      apply mul_left_cancel₀ hn
      linear_combination (2 * (i : ℂ) + 5) * h₁ + h₂'
  split_ifs with hmn
  · subst m
    exact hnorm n
  · exact hzero m n hmn

end DLMF.OrthogonalPolynomials
end
end
