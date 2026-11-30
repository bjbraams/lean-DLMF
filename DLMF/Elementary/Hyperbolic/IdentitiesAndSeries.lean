/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.Hyperbolic
public import Mathlib.NumberTheory.Bernoulli
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.NumberTheory.BernoulliTaylor

import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMF.Elementary.Trigonometric.DirectIdentities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import DLMF.Elementary.Hyperbolic.InverseValueSets

/-!
# Hyperbolic functions: series and differential equations

This file proves the power series and differential equations of the hyperbolic functions
(DLMF §§4.33–4.34). The multivalued inverse hyperbolic functions, the interrelations, special
values and inequalities of DLMF §§4.30–4.32 live in `DLMF.Elementary.Hyperbolic.InverseValueSets`.
The reciprocal and principal inverse hyperbolic functions, the relations to the trigonometric
functions, the zeros of `sinh` and `cosh` and the derivatives are in
`DLMF.Elementary.Basic.Hyperbolic`.

## Main results

* `hasSum_tanh`, `hasSum_csch`, `hasSum_sech`, `hasSum_coth`: Maclaurin series (DLMF §4.33).
* `hasSum_log_sinhc`, `hasSum_log_cosh`, `hasSum_log_tanhc`: Bernoulli expansions of normalized
  logarithms (DLMF §4.33).
* `hyperbolic_linear_ode`, `hyperbolic_squared_ode_plus`, `hyperbolic_squared_ode_minus`,
  `hyperbolic_riccati_ode`: the differential equations DLMF 4.34.7–4.34.14, including the
  equilibrium solutions omitted in DLMF.

## Implementation notes

Reciprocals have Lean's totalized values at poles; every meromorphic identity requiring a finite
value has its pole exclusions stated. The normalized logarithmic series integrate the Bernoulli
expansions of their logarithmic derivatives, using Cauchy–Taylor uniqueness and the removable
values at the origin.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory

open scoped Real Topology

namespace DLMF.Elementary

/-- Powers of the rotated argument `iz` produce the alternating sign `(-1)^k`. -/
private lemma mul_I_mul_pow_two_mul (z c : ℂ) (k : ℕ) : (c*(I*z))^(2*k) = (-1:ℂ)^k*(c*z)^(2*k) := by
  rw [show c*(I*z) = I*(c*z) by ring, mul_pow, pow_mul, Complex.I_sq]

/-- The square of the alternating sign is one. -/
private lemma neg_one_pow_mul_self (k : ℕ) : (-1:ℂ)^k*(-1:ℂ)^k = 1 := by
  rw [← mul_pow]; norm_num

/-- The rotated point `iz/π` has norm `‖z‖/π`. -/
private lemma norm_I_mul_div_pi (z : ℂ) : ‖I*z/π‖ = ‖z‖/π := by
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]

/-- The series with terms `(fun n : ℕ => (2:ℂ)^(2*(n+1))*((2:ℂ)^(2*(n+1))-1)* (bernoulli
(2*(n+1)):ℂ)/((2*(n+1)).factorial:ℂ)*z^(2*n+1))` converges to `(Complex.tanh z)`. -/
@[dlmf 4.33.E3]
theorem hasSum_tanh {z : ℂ} (hz : ‖z‖<π/2) :
    HasSum (fun n : ℕ => (2:ℂ)^(2*(n+1))*((2:ℂ)^(2*(n+1))-1)*
      (bernoulli (2*(n+1)):ℂ)/((2*(n+1)).factorial:ℂ)*z^(2*n+1)) (Complex.tanh z) := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hw : ‖I*z/π‖ < 1/2 := by
    rw [norm_I_mul_div_pi, div_lt_iff₀ Real.pi_pos]; linarith
  have hw0 : I*z/π ≠ 0 := by simp [hz0, hπ, Complex.I_ne_zero]
  have h := Complex.hasSum_pi_mul_tan_bernoulli hw hw0
  have h2 : HasSum (fun k : ℕ => (bernoulli (2*k):ℂ)*(1-4^k)*(2*z)^(2*k)/((2*k).factorial:ℂ))
      (-z*Complex.tanh z) := by
    convert h using 1
    · funext k
      rw [show (2:ℂ)*π*(I*z/π) = 2*(I*z) by field_simp, mul_I_mul_pow_two_mul]
      linear_combination (-(bernoulli (2*k):ℂ)*(1-4^k)*(2*z)^(2*k)/((2*k).factorial:ℂ))*
        neg_one_pow_mul_self k
    · rw [show (π:ℂ)*(I*z/π) = z*I by field_simp, Complex.tan_mul_I]
      linear_combination (-z*Complex.tanh z)*Complex.I_sq
  have h3 := ((hasSum_nat_add_iff' 1).mpr h2).div_const (-z)
  convert h3 using 1
  · funext n
    have e : 2*(n+1) = 2*n+2 := by ring
    have e4 : (4:ℂ)^(n+1) = 2^(2*n+2) := by
      rw [show 2*n+2 = 2*(n+1) by ring, pow_mul]; norm_num
    rw [e, e4]
    field_simp
    ring
  · simp
    field_simp

/-- The series with terms `(fun n : ℕ => 2*(1-(2:ℂ)^(2*n+1))*(bernoulli (2*n+2):ℂ)/
((2*n+2).factorial:ℂ)*z^(2*n+1))` converges to `(csch z-z⁻¹)`. -/
theorem hasSum_csch {z : ℂ} (hz0 : z≠0) (hz : ‖z‖<π) :
    HasSum (fun n : ℕ => 2*(1-(2:ℂ)^(2*n+1))*(bernoulli (2*n+2):ℂ)/
      ((2*n+2).factorial:ℂ)*z^(2*n+1)) (csch z-z⁻¹) := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : ‖I*z/π‖ < 1 := by rw [norm_I_mul_div_pi, div_lt_one Real.pi_pos]; exact hz
  have hw0 : I*z/π ≠ 0 := by simp [hz0, hπ, Complex.I_ne_zero]
  have hs : Complex.sinh z ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := (sinh_zeros z).mp h
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hz0 hk
    have : ‖z‖ = (|(k:ℝ)|)*π := by
      rw [hk, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]
  have h := Complex.hasSum_pi_mul_div_sin_bernoulli hw hw0
  have h2 : HasSum (fun k : ℕ => (bernoulli (2*k):ℂ)*(2-4^k)*z^(2*k)/((2*k).factorial:ℂ))
      (z*csch z) := by
    convert h using 1
    · funext k
      rw [show (π:ℂ)*(I*z/π) = 1*(I*z) by field_simp, mul_I_mul_pow_two_mul, one_mul]
      linear_combination (-(bernoulli (2*k):ℂ)*(2-4^k)*z^(2*k)/((2*k).factorial:ℂ))*
        neg_one_pow_mul_self k
    · rw [show (π:ℂ)*(I*z/π) = z*I by field_simp, Complex.sin_mul_I, csch]
      field_simp
  have h3 := ((hasSum_nat_add_iff' 1).mpr h2).div_const z
  convert h3 using 1
  · funext n
    have e : 2*(n+1) = 2*n+2 := by ring
    have e4 : (4:ℂ)^(n+1) = 2*2^(2*n+1) := by
      rw [show 2*2^(2*n+1) = (2:ℂ)^(2*(n+1)) by ring, pow_mul]; norm_num
    rw [e, e4]
    field_simp
    ring
  · simp [bernoulli_zero]
    field_simp
    ring

/-- The series with terms `(fun n : ℕ => (eulerNumber (2*n):ℂ)/((2*n).factorial:ℂ)*z^(2*n))`
converges to `(sech z)`. -/
theorem hasSum_sech {z : ℂ} (hz : ‖z‖<π/2) :
    HasSum (fun n : ℕ => (eulerNumber (2*n):ℂ)/((2*n).factorial:ℂ)*z^(2*n)) (sech z) := by
  have hw : ‖1*(I*z)‖ < π/2 := by rw [one_mul, norm_mul, Complex.norm_I, one_mul]; exact hz
  have h := hasSum_sec_euler hw
  convert h using 1
  · funext n
    rw [mul_I_mul_pow_two_mul, one_mul]
    linear_combination (-(eulerNumber (2*n):ℂ)*z^(2*n)/((2*n).factorial:ℂ))*neg_one_pow_mul_self n
  · rw [sec, one_mul, mul_comm, Complex.cos_mul_I, sech]

/-- The series with terms `(fun n : ℕ => (2:ℂ)^(2*n+2)*(bernoulli (2*n+2):ℂ)/
((2*n+2).factorial:ℂ)*z^(2*n+1))` converges to `(coth z-z⁻¹)`. -/
theorem hasSum_coth {z : ℂ} (hz0 : z≠0) (hz : ‖z‖<π) :
    HasSum (fun n : ℕ => (2:ℂ)^(2*n+2)*(bernoulli (2*n+2):ℂ)/
      ((2*n+2).factorial:ℂ)*z^(2*n+1)) (coth z-z⁻¹) := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : ‖I*z/π‖ < 1 := by rw [norm_I_mul_div_pi, div_lt_one Real.pi_pos]; exact hz
  have hw0 : I*z/π ≠ 0 := by simp [hz0, hπ, Complex.I_ne_zero]
  have hs : Complex.sinh z ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := (sinh_zeros z).mp h
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hz0 hk
    have : ‖z‖ = (|(k:ℝ)|)*π := by
      rw [hk, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]
  have h := Complex.hasSum_pi_mul_cot_bernoulli hw hw0
  have h2 : HasSum (fun k : ℕ => (bernoulli (2*k):ℂ)*(2*z)^(2*k)/((2*k).factorial:ℂ))
      (z*coth z) := by
    convert h using 1
    · funext k
      rw [show (2:ℂ)*π*(I*z/π) = 2*(I*z) by field_simp, mul_I_mul_pow_two_mul]
      linear_combination (-(bernoulli
          (2*k):ℂ)*(2*z)^(2*k)/((2*k).factorial:ℂ))*neg_one_pow_mul_self k
    · rw [show (π:ℂ)*(I*z/π) = z*I by field_simp, Complex.cot, Complex.cos_mul_I,
        Complex.sin_mul_I, coth]
      field_simp
  have h3 := ((hasSum_nat_add_iff' 1).mpr h2).div_const z
  convert h3 using 1
  · funext n
    have : 2*(n+1) = 2*n+2 := by ring
    rw [this]
    field_simp
    ring
  · simp [bernoulli_zero]
    field_simp

/-- The derivative of a normalized analytic logarithm is the logarithmic derivative of its
exponential; equality on the open domain supplies differentiability of the exponential. -/
private lemma deriv_hyperbolicNormalizedLog {U : Set ℂ} (hU : IsOpen U) {f L : ℂ → ℂ}
    (hL : IsNormalizedAnalyticLog U f L) {z : ℂ} (hz : z ∈ U) :
    deriv L z = deriv f z / f z := by
  have hd : HasDerivAt L (deriv L z) z := (hL.1 z hz).differentiableAt.hasDerivAt
  have he : (fun w => Complex.exp (L w)) =ᶠ[𝓝 z] f :=
    eventually_of_mem (hU.mem_nhds hz) hL.2.2
  have hh := (hd.cexp).congr_of_eventuallyEq he.symm
  have hne : f z ≠ 0 := by rw [← hL.2.2 z hz]; exact Complex.exp_ne_zero _
  apply (eq_div_iff hne).mpr
  have hval := hh.deriv
  rw [hL.2.2 z hz] at hval
  simpa [mul_comm] using hval.symm

/-- A normalized analytic logarithm of an even function has zero derivative at the origin. -/
private lemma deriv_hyperbolicNormalizedLog_zero_of_even {R : ℝ} (hR : 0 < R) {f L : ℂ → ℂ}
    (hL : IsNormalizedAnalyticLog (Metric.ball 0 R) f L) (heven : ∀ z, f (-z) = f z) :
    deriv L 0 = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simpa using hR
  have hd : HasDerivAt L (deriv L 0) 0 := (hL.1 0 h0).differentiableAt.hasDerivAt
  have he : (fun w => Complex.exp (L w)) =ᶠ[𝓝 (0 : ℂ)] f :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) hL.2.2
  have hh := (hd.cexp).congr_of_eventuallyEq he.symm
  have hn := hh.comp_of_eq (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).neg) (by simp)
  have hh' : HasDerivAt f (-(Complex.exp (L 0) * deriv L 0)) 0 := by
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, heven, mul_neg, mul_one] using hn
  have h := hh.unique hh'
  simp only [hL.2.1, Complex.exp_zero, one_mul] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The Bernoulli expansion of an analytic logarithm of the removable quotient `sinh z / z`,
normalized to vanish at zero, on the disk `‖z‖ < π`. -/
theorem hasSum_log_sinhc {L : ℂ → ℂ} (hL : IsNormalizedAnalyticLog (Metric.ball 0 π) sinhc L)
    {z : ℂ} (hz : ‖z‖<π) :
    HasSum (fun n : ℕ => (2:ℂ)^(2*n+1)*(bernoulli (2*n+2):ℂ)/
      ((n+1:ℂ)*((2*n+2).factorial:ℂ))*z^(2*n+2)) (L z) := by
  let b : ℕ → ℂ := fun n => (2:ℂ)^(2*n+2)*(bernoulli (2*n+2):ℂ)/
      ((2*n+2).factorial:ℂ)
  have hb : ∀ w : ℂ, ‖w‖ < π → HasSum (fun n => b n * w ^ (2*n+1)) (deriv L w) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      have hd := deriv_hyperbolicNormalizedLog_zero_of_even Real.pi_pos hL (by
        intro w
        simp [sinhc])
      rw [hd]
      convert hasSum_zero using 1
      ext n
      simp
    · have hd := deriv_hyperbolicNormalizedLog Metric.isOpen_ball hL (by simpa using hw)
      have he : sinhc =ᶠ[𝓝 w] (fun v => Complex.sinh v / v) := by
        filter_upwards [eventually_ne_nhds hw0] with v hv
        simp [sinhc, hv]
      have hdq := ((Complex.hasDerivAt_sinh w).div (hasDerivAt_id w) hw0).congr_of_eventuallyEq he
      rw [hdq.deriv, sinhc, ite_eq_right hw0] at hd
      have hs : Complex.sinh w ≠ 0 := by
        have hne : sinhc w ≠ 0 := by rw [← hL.2.2 w (by simpa using hw)];
                                     exact Complex.exp_ne_zero _
        rw [sinhc, ite_eq_right hw0] at hne
        exact (div_ne_zero_iff.mp hne).1
      have hd' : deriv L w = coth w - w⁻¹ := by
        rw [hd, coth]
        simp only [id_eq, mul_one]
        field_simp
      rw [hd']
      exact hasSum_coth hw0 hw
  have hs := Complex.hasSum_odd_primitive_on_ball Real.pi_pos hL.1.differentiableOn hL.2.1 hb hz
  convert hs using 1
  ext n
  dsimp only [b]
  rw [show 2*n+2 = (2*n+1)+1 by omega, pow_succ (2:ℂ)]
  have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : ((2*n+1+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

/-- The Bernoulli expansion of an analytic logarithm of `cosh`, normalized to vanish at zero,
on the disk `‖z‖ < π / 2`. -/
theorem hasSum_log_cosh {L : ℂ → ℂ}
    (hL : IsNormalizedAnalyticLog (Metric.ball 0 (π/2)) Complex.cosh L)
    {z : ℂ} (hz : ‖z‖<π/2) :
    HasSum (fun n : ℕ => (2:ℂ)^(2*n+1)*((2:ℂ)^(2*n+2)-1)*(bernoulli (2*n+2):ℂ)/
      ((n+1:ℂ)*((2*n+2).factorial:ℂ))*z^(2*n+2)) (L z) := by
  let b : ℕ → ℂ := fun n => (2:ℂ)^(2*(n+1))*((2:ℂ)^(2*(n+1))-1)*
      (bernoulli (2*(n+1)):ℂ)/((2*(n+1)).factorial:ℂ)
  have hb : ∀ w : ℂ, ‖w‖ < π/2 → HasSum (fun n => b n * w^(2*n+1)) (deriv L w) := by
    intro w hw
    have hd := deriv_hyperbolicNormalizedLog Metric.isOpen_ball hL (by simpa using hw)
    rw [Complex.deriv_cosh, ←Complex.tanh_eq_sinh_div_cosh] at hd
    rw [hd]
    exact hasSum_tanh hw
  have hs := Complex.hasSum_odd_primitive_on_ball (by positivity : 0 < π/2)
    hL.1.differentiableOn hL.2.1 hb hz
  convert hs using 1
  ext n
  dsimp only [b]
  rw [show 2*(n+1) = 2*n+2 by omega,
    show 2*n+2 = (2*n+1)+1 by omega, pow_succ (2:ℂ)]
  have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : ((2*n+1+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

/-- The Bernoulli expansion of an analytic logarithm of the removable quotient `tanh z / z`,
normalized to vanish at zero, on the disk `‖z‖ < π / 2`. -/
theorem hasSum_log_tanhc {L : ℂ → ℂ} (hL : IsNormalizedAnalyticLog (Metric.ball 0 (π/2)) tanhc L)
    {z : ℂ} (hz : ‖z‖<π/2) :
    HasSum (fun n : ℕ => (2:ℂ)^(2*n+2)*(1-(2:ℂ)^(2*n+1))*(bernoulli (2*n+2):ℂ)/
      ((n+1:ℂ)*((2*n+2).factorial:ℂ))*z^(2*n+2)) (L z) := by
  let b : ℕ → ℂ := fun n => (2:ℂ)^(2*n+2)*(bernoulli (2*n+2):ℂ)/
      ((2*n+2).factorial:ℂ) -
      (2:ℂ)^(2*(n+1))*((2:ℂ)^(2*(n+1))-1)*(bernoulli (2*(n+1)):ℂ)/
        ((2*(n+1)).factorial:ℂ)
  have hb : ∀ w : ℂ, ‖w‖ < π/2 → HasSum (fun n => b n * w ^ (2*n+1)) (deriv L w) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      have hd := deriv_hyperbolicNormalizedLog_zero_of_even (by positivity : 0 < π/2) hL (by
        intro w
        simp only [tanhc, neg_eq_zero, Complex.tanh_eq_sinh_div_cosh,
          Complex.sinh_neg, Complex.cosh_neg]
        split_ifs <;> ring)
      rw [hd]
      convert hasSum_zero using 1
      ext n
      simp
    · have hne : Complex.tanh w ≠ 0 := by
        have hne : tanhc w ≠ 0 := by
          rw [← hL.2.2 w (by simpa using hw)]
          exact Complex.exp_ne_zero _
        rw [tanhc, ite_eq_right hw0] at hne
        exact (div_ne_zero_iff.mp hne).1
      have hs : Complex.sinh w ≠ 0 := by
        rw [Complex.tanh_eq_sinh_div_cosh] at hne
        exact (div_ne_zero_iff.mp hne).1
      have hc : Complex.cosh w ≠ 0 := by
        rw [Complex.tanh_eq_sinh_div_cosh] at hne
        exact (div_ne_zero_iff.mp hne).2
      have hd := deriv_hyperbolicNormalizedLog Metric.isOpen_ball hL (by simpa using hw)
      have he : tanhc =ᶠ[𝓝 w] (fun v => Complex.tanh v / v) := by
        filter_upwards [eventually_ne_nhds hw0] with v hv
        simp [tanhc, hv]
      have hdq := ((hasDerivAt_tanh hc).div (hasDerivAt_id w) hw0).congr_of_eventuallyEq he
      rw [hdq.deriv, tanhc, ite_eq_right hw0] at hd
      have hd' : deriv L w = (coth w - w⁻¹) - Complex.tanh w := by
        rw [hd, coth, sech, Complex.tanh_eq_sinh_div_cosh]
        simp only [id_eq, mul_one]
        field_simp
        linear_combination -w * (Complex.cosh_sq_sub_sinh_sq w)
      rw [hd']
      have hp : ‖w‖ < π := lt_trans hw (by linarith [Real.pi_pos])
      convert (hasSum_coth hw0 hp).sub (hasSum_tanh hw) using 1
      ext n
      dsimp only [b]
      ring
  have ht := Complex.hasSum_odd_primitive_on_ball (by positivity : 0 < π/2)
    hL.1.differentiableOn hL.2.1 hb hz
  convert ht using 1
  ext n
  dsimp only [b]
  rw [show 2*(n+1) = 2*n+2 by omega,
    show 2*n+2 = (2*n+1)+1 by omega, pow_succ (2:ℂ)]
  have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : ((2*n+1+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

/-- DLMF 4.34.7 and 4.34.11: on a connected open set `U`, for `a ≠ 0` and `f` with differentiable
`f` and `f'` on `U`, `f'' = a² f` on `U` if and only if `f = A cosh (a z) + B sinh (a z)` on `U` for
some constants `A`, `B`. -/
@[dlmf 4.34.E7, dlmf 4.34.E11]
theorem hyperbolic_linear_ode {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U) {a : ℂ} (ha : a≠0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf' : DifferentiableOn ℂ (deriv f) U) :
    (∀ z ∈ U, deriv (deriv f) z-a^2*f z=0) ↔
      ∃ A B : ℂ, ∀ z ∈ U, f z=A*Complex.cosh (a*z)+B*Complex.sinh (a*z) := by
  have hd1 : ∀ z ∈ U, HasDerivAt f (deriv f z) z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hd2 : ∀ z ∈ U, HasDerivAt (deriv f) (deriv (deriv f) z) z := fun z hz =>
    (hf'.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hcF : ∀ A B : ℂ, ∀ w : ℂ, HasDerivAt (fun w => A*Complex.cosh (a*w)+B*Complex.sinh (a*w))
      (a*(A*Complex.sinh (a*w)+B*Complex.cosh (a*w))) w := by
    intro A B w
    have h1 := ((Complex.hasDerivAt_cosh (a*w)).comp w ((hasDerivAt_id w).const_mul a)).const_mul A
    have h2 := ((Complex.hasDerivAt_sinh (a*w)).comp w ((hasDerivAt_id w).const_mul a)).const_mul B
    exact (h1.add h2).congr_deriv (by ring)
  constructor
  · intro hode
    have hconst : ∀ s : ℂ, (∀ z ∈ U, deriv (deriv f) z - s*deriv f z = -s*(deriv f z - s*f z)) →
        ∃ C, ∀ z ∈ U, (deriv f z - s*f z)*Complex.exp (s*z) = C := by
      intro s hs
      have hD : ∀ z ∈ U, HasDerivAt (fun w => (deriv f w - s*f w)*Complex.exp (s*w)) 0 z := by
        intro z hz
        have he : HasDerivAt (fun w => Complex.exp (s*w)) (Complex.exp (s*z)*s) z := by
          simpa using ((hasDerivAt_id z).const_mul s).cexp
        have := ((hd2 z hz).sub ((hd1 z hz).const_mul s)).mul he
        convert this using 1
        simp only [Pi.sub_apply]
        linear_combination (-Complex.exp (s*z))*hs z hz
      exact hU.exists_is_const_of_deriv_eq_zero hc.isPreconnected
        (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hD z hz).deriv)
    obtain ⟨C1, hC1⟩ := hconst a (fun z hz => by linear_combination hode z hz)
    obtain ⟨C2, hC2⟩ := hconst (-a) (fun z hz => by linear_combination hode z hz)
    refine ⟨(C2 - C1)/(2*a), (C1 + C2)/(2*a), fun z hz => ?_⟩
    have e1 := hC1 z hz
    have e2 := hC2 z hz
    have hep : Complex.exp (a*z) = Complex.cosh (a*z) + Complex.sinh (a*z) :=
      (Complex.cosh_add_sinh _).symm
    have hem : Complex.exp (-a*z) = Complex.cosh (a*z) - Complex.sinh (a*z) := by
      rw [neg_mul]; exact (Complex.cosh_sub_sinh _).symm
    have hinv : Complex.exp (a*z)*Complex.exp (-a*z) = 1 := by rw [← Complex.exp_add]; simp
    have hcs : Complex.cosh (a*z)^2 - Complex.sinh (a*z)^2 = 1 := Complex.cosh_sq_sub_sinh_sq _
    field_simp
    rw [hep] at e1; rw [hem] at e2
    linear_combination (Complex.sinh (a*z) - Complex.cosh (a*z))*e1 +
      (Complex.cosh (a*z) + Complex.sinh (a*z))*e2 - 2*a*f z*hcs
  · rintro ⟨A, B, hAB⟩ z hz
    have hev : f =ᶠ[𝓝 z] fun w => A*Complex.cosh (a*w)+B*Complex.sinh (a*w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hAB
    have hdF : deriv (fun w => A*Complex.cosh (a*w)+B*Complex.sinh (a*w)) =
        fun w => a*(A*Complex.sinh (a*w)+B*Complex.cosh (a*w)) := by
      funext w; exact (hcF A B w).deriv
    have hev' : deriv f =ᶠ[𝓝 z] fun w => a*(A*Complex.sinh (a*w)+B*Complex.cosh (a*w)) := by
      rw [← hdF]; exact hev.deriv
    have h2 : HasDerivAt (fun w => a*(A*Complex.sinh (a*w)+B*Complex.cosh (a*w)))
        (a*(a*(A*Complex.cosh (a*z)+B*Complex.sinh (a*z)))) z := by
      have := (hcF B A z).const_mul a
      convert this using 1
      · funext w; ring
      · ring
    rw [hev'.deriv_eq, h2.deriv, hAB z hz]
    ring

/-- Reduction of the squared first-order equation `f'² - a² f² = σ`: either `f` is locally
constant or `f = A cosh (a z) + B sinh (a z)` with `a² (B² - A²) = σ`. -/
private lemma squared_ode_reduce {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U) {a : ℂ}
    (ha : a ≠ 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {σ : ℂ}
    (h : ∀ z ∈ U, (deriv f z) ^ 2 - a ^ 2 * (f z) ^ 2 = σ) :
    (∀ z ∈ U, deriv f z = 0) ∨
      ∃ A B : ℂ, (∀ z ∈ U, f z = A * Complex.cosh (a * z) + B * Complex.sinh (a * z)) ∧
        a ^ 2 * (B ^ 2 - A ^ 2) = σ := by
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hf1 := hfa.deriv
  have hf2 := hf1.deriv
  have hprod : ∀ z ∈ U, deriv f z * (deriv (deriv f) z - a ^ 2 * f z) = 0 := by
    intro z hz
    have hd : HasDerivAt (fun w => (deriv f w) ^ 2 - a ^ 2 * (f w) ^ 2)
        (2 * deriv f z * deriv (deriv f) z - a ^ 2 * (2 * f z * deriv f z)) z := by
      have h1 := (hf1 z hz).differentiableAt.hasDerivAt.pow 2
      have h2 := ((hfa z hz).differentiableAt.hasDerivAt.pow 2).const_mul (a ^ 2)
      convert h1.sub h2 using 1; push_cast; ring
    have hc0 : HasDerivAt (fun w => (deriv f w) ^ 2 - a ^ 2 * (f w) ^ 2) 0 z := by
      apply (hasDerivAt_const z σ).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hz] with w hw
      exact h w hw
    have := hd.unique hc0
    linear_combination this / 2
  rcases hf1.eq_zero_or_eq_zero_of_mul_eq_zero (hf2.sub (analyticOnNhd_const.mul hfa)) hprod
    hc.isPreconnected with h0 | h1
  · exact Or.inl h0
  · right
    obtain ⟨A, B, hAB⟩ := (hyperbolic_linear_ode hU hc ha hf hf1.differentiableOn).mp
      (fun z hz => by simpa using h1 z hz)
    refine ⟨A, B, hAB, ?_⟩
    obtain ⟨z0, hz0⟩ := hc.nonempty
    have hF : HasDerivAt (fun w => A * Complex.cosh (a * w) + B * Complex.sinh (a * w))
        (a * (A * Complex.sinh (a * z0) + B * Complex.cosh (a * z0))) z0 := by
      have h1 := ((Complex.hasDerivAt_cosh (a * z0)).comp z0
        ((hasDerivAt_id z0).const_mul a)).const_mul A
      have h2 := ((Complex.hasDerivAt_sinh (a * z0)).comp z0
        ((hasDerivAt_id z0).const_mul a)).const_mul B
      exact (h1.add h2).congr_deriv (by simp; ring)
    have hev : f =ᶠ[𝓝 z0] fun w => A * Complex.cosh (a * w) + B * Complex.sinh (a * w) := by
      filter_upwards [hU.mem_nhds hz0] with w hw
      exact hAB w hw
    have hd := h z0 hz0
    rw [hev.deriv_eq, hF.deriv, hAB z0 hz0] at hd
    have hcs := Complex.cosh_sq_sub_sinh_sq (a * z0)
    rw [← hd]
    linear_combination (-(a ^ 2) * (B ^ 2 - A ^ 2)) * hcs

/-- General squared first-order equation, including the equilibrium solutions omitted in the source
shorthand. -/
@[dlmf 4.34.E8, dlmf 4.34.E12]
theorem hyperbolic_squared_ode_plus {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U)
    {a : ℂ} (ha : a≠0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∀ z ∈ U, (deriv f z)^2-a^2*(f z)^2=1) ↔
      (∃ c : ℂ, ∀ z ∈ U, f z=a⁻¹*Complex.sinh (a*z+c)) ∨
      (∃ w : ℂ, -a^2*w^2=1 ∧ ∀ z ∈ U, f z=w) := by
  constructor
  · intro h
    rcases squared_ode_reduce hU hc ha hf h with h0 | ⟨A, B, hAB, hid⟩
    · right
      obtain ⟨w, hw⟩ := hU.exists_is_const_of_deriv_eq_zero hc.isPreconnected hf h0
      obtain ⟨z0, hz0⟩ := hc.nonempty
      refine ⟨w, ?_, hw⟩
      have := h z0 hz0
      rw [h0 z0 hz0, hw z0 hz0] at this
      linear_combination this
    · left
      set p := a * B + a * A
      have hp : p * (a * B - a * A) = 1 := by simp only [p]; linear_combination hid
      have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hp
      refine ⟨Complex.log p, fun z hz => ?_⟩
      have hinv : Complex.exp (-Complex.log p) = a * B - a * A := by
        rw [Complex.exp_neg, Complex.exp_log hp0]; exact (eq_inv_of_mul_eq_one_right hp).symm
      have hch : Complex.cosh (Complex.log p) = a * B := by
        rw [Complex.cosh, Complex.exp_log hp0, hinv]; simp only [p]; ring
      have hsh : Complex.sinh (Complex.log p) = a * A := by
        rw [Complex.sinh, Complex.exp_log hp0, hinv]; simp only [p]; ring
      rw [hAB z hz, Complex.sinh_add, hch, hsh]
      field_simp
      ring
  · rintro (⟨c, hc'⟩ | ⟨w, hw, hfw⟩) z hz
    · have hev : f =ᶠ[𝓝 z] fun u => a⁻¹ * Complex.sinh (a * u + c) := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact hc' u hu
      have hd : HasDerivAt (fun u => a⁻¹ * Complex.sinh (a * u + c))
          (a⁻¹ * (Complex.cosh (a * z + c) * a)) z :=
        ((Complex.hasDerivAt_sinh _).comp z (((hasDerivAt_id z).const_mul a).add_const c)
          |>.congr_deriv (by simp)).const_mul a⁻¹
      rw [hev.deriv_eq, hd.deriv, hc' z hz]
      have := Complex.cosh_sq_sub_sinh_sq (a * z + c)
      field_simp
      linear_combination this
    · have hev : f =ᶠ[𝓝 z] fun _ => w := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact hfw u hu
      rw [hev.deriv_eq, deriv_const, hfw z hz]
      linear_combination hw

/-- General squared first-order equation, including the equilibrium solutions omitted in the source
shorthand. -/
@[dlmf 4.34.E9, dlmf 4.34.E13]
theorem hyperbolic_squared_ode_minus {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U)
    {a : ℂ} (ha : a≠0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∀ z ∈ U, (deriv f z)^2-a^2*(f z)^2=-1) ↔
      (∃ c : ℂ, ∀ z ∈ U, f z=a⁻¹*Complex.cosh (a*z+c)) ∨
      (∃ w : ℂ, -a^2*w^2=-1 ∧ ∀ z ∈ U, f z=w) := by
  constructor
  · intro h
    rcases squared_ode_reduce hU hc ha hf h with h0 | ⟨A, B, hAB, hid⟩
    · right
      obtain ⟨w, hw⟩ := hU.exists_is_const_of_deriv_eq_zero hc.isPreconnected hf h0
      obtain ⟨z0, hz0⟩ := hc.nonempty
      refine ⟨w, ?_, hw⟩
      have := h z0 hz0
      rw [h0 z0 hz0, hw z0 hz0] at this
      linear_combination this
    · left
      set p := a * A + a * B
      have hp : p * (a * A - a * B) = 1 := by simp only [p]; linear_combination -hid
      have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hp
      refine ⟨Complex.log p, fun z hz => ?_⟩
      have hinv : Complex.exp (-Complex.log p) = a * A - a * B := by
        rw [Complex.exp_neg, Complex.exp_log hp0]; exact (eq_inv_of_mul_eq_one_right hp).symm
      have hch : Complex.cosh (Complex.log p) = a * A := by
        rw [Complex.cosh, Complex.exp_log hp0, hinv]; simp only [p]; ring
      have hsh : Complex.sinh (Complex.log p) = a * B := by
        rw [Complex.sinh, Complex.exp_log hp0, hinv]; simp only [p]; ring
      rw [hAB z hz, Complex.cosh_add, hch, hsh]
      field_simp
  · rintro (⟨c, hc'⟩ | ⟨w, hw, hfw⟩) z hz
    · have hev : f =ᶠ[𝓝 z] fun u => a⁻¹ * Complex.cosh (a * u + c) := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact hc' u hu
      have hd : HasDerivAt (fun u => a⁻¹ * Complex.cosh (a * u + c))
          (a⁻¹ * (Complex.sinh (a * z + c) * a)) z :=
        ((Complex.hasDerivAt_cosh _).comp z (((hasDerivAt_id z).const_mul a).add_const c)
          |>.congr_deriv (by simp)).const_mul a⁻¹
      rw [hev.deriv_eq, hd.deriv, hc' z hz]
      have := Complex.cosh_sq_sub_sinh_sq (a * z + c)
      field_simp
      linear_combination -this
    · have hev : f =ᶠ[𝓝 z] fun _ => w := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact hfw u hu
      rw [hev.deriv_eq, deriv_const, hfw z hz]
      linear_combination hw

/-- The Riccati general solution, with both constant equilibria and all pole exclusions. -/
@[dlmf 4.34.E10, dlmf 4.34.E14]
theorem hyperbolic_riccati_ode {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U) {a : ℂ} (ha : a≠0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∀ z ∈ U, deriv f z+a^2*(f z)^2=1) ↔
      (∃ c : ℂ, (∀ z ∈ U, Complex.sinh (a*z+c)≠0) ∧ ∀ z ∈ U, f z=a⁻¹*coth (a*z+c)) ∨
      (∀ z ∈ U, f z=a⁻¹) ∨ (∀ z ∈ U, f z= -a⁻¹) := by
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  constructor
  · intro h
    set P : ℂ → ℂ := fun z => (1 + a * f z) * Complex.exp (-(a * z))
    set Q : ℂ → ℂ := fun z => (1 - a * f z) * Complex.exp (a * z)
    have hPa : AnalyticOnNhd ℂ P U := fun z hz =>
      ((analyticAt_const.add (analyticAt_const.mul (hfa z hz))).mul
        (analyticAt_const.mul analyticAt_id).neg.cexp)
    have hQa : AnalyticOnNhd ℂ Q U := fun z hz =>
      ((analyticAt_const.sub (analyticAt_const.mul (hfa z hz))).mul
        (analyticAt_const.mul analyticAt_id).cexp)
    have hdf : ∀ z ∈ U, HasDerivAt f (1 - a ^ 2 * (f z) ^ 2) z := fun z hz => by
      have := (hfa z hz).differentiableAt.hasDerivAt
      rwa [show deriv f z = 1 - a ^ 2 * (f z) ^ 2 by linear_combination h z hz] at this
    have hdP : ∀ z ∈ U, HasDerivAt P (-(a ^ 2) * f z * P z) z := by
      intro z hz
      have he : HasDerivAt (fun w => Complex.exp (-(a * w))) (Complex.exp (-(a * z)) * (-a)) z := by
        simpa using ((hasDerivAt_id z).const_mul a).neg.cexp
      have := (((hdf z hz).const_mul a).const_add 1).mul he
      convert this using 1; simp only [P]; ring
    have hdQ : ∀ z ∈ U, HasDerivAt Q (-(a ^ 2) * f z * Q z) z := by
      intro z hz
      have he : HasDerivAt (fun w => Complex.exp (a * w)) (Complex.exp (a * z) * a) z := by
        simpa using ((hasDerivAt_id z).const_mul a).cexp
      have := (((hdf z hz).const_mul a).const_sub 1).mul he
      convert this using 1; simp only [Q]; ring
    by_cases hQ0 : ∀ z ∈ U, Q z = 0
    · right; left
      intro z hz
      have := hQ0 z hz
      simp only [Q, mul_eq_zero, Complex.exp_ne_zero, or_false] at this
      field_simp; linear_combination -this
    by_cases hP0 : ∀ z ∈ U, P z = 0
    · right; right
      intro z hz
      have := hP0 z hz
      simp only [P, mul_eq_zero, Complex.exp_ne_zero, or_false] at this
      field_simp; linear_combination this
    left
    simp only [not_forall] at hQ0
    obtain ⟨z0, hz0, hQz0⟩ := hQ0
    -- `P = K Q` near `z0`
    have hV : IsOpen (U ∩ {z | Q z ≠ 0}) :=
      hQa.continuousOn.isOpen_inter_preimage hU isOpen_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV z0 ⟨hz0, hQz0⟩
    have hR : DifferentiableOn ℂ (fun z => P z / Q z) (Metric.ball z0 r) := fun z hz =>
      ((hPa z (hball hz).1).differentiableAt.div (hQa z (hball hz).1).differentiableAt
        (hball hz).2).differentiableWithinAt
    have hR0 : (Metric.ball z0 r).EqOn (deriv fun z => P z / Q z) 0 := by
      intro z hz
      have hzU := (hball hz).1
      have hd : HasDerivAt (fun z => P z / Q z) ((-(a ^ 2) * f z * P z * Q z -
          P z * (-(a ^ 2) * f z * Q z)) / Q z ^ 2) z := (hdP z hzU).div (hdQ z hzU) (hball hz).2
      rw [hd.deriv]
      simp only [Pi.zero_apply]
      ring
    obtain ⟨K, hK⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball z0 r).isPreconnected hR hR0
    have hPK : EqOn P (fun z => K * Q z) U := by
      refine hPa.eqOn_of_preconnected_of_frequently_eq (fun z hz => analyticAt_const.mul
        (hQa z hz)) hc.isPreconnected hz0 ?_
      refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
      filter_upwards [Metric.ball_mem_nhds z0 hr] with z hz
      have := hK z hz
      have hq := (hball hz).2
      rwa [div_eq_iff hq] at this
    have hK0 : K ≠ 0 := by
      rintro rfl; apply hP0; intro z hz; simpa using hPK hz
    set c := Complex.log (-K) / 2
    refine ⟨c, ?_⟩
    have key : ∀ z ∈ U, Complex.exp (a * z + c) ^ 2 = -K * Complex.exp (a * z) ^ 2 ∧
        (1 + a * f z) = -(Complex.exp (a * z + c) ^ 2) * (1 - a * f z) := by
      intro z hz
      have e1 : Complex.exp (a * z + c) ^ 2 = -K * Complex.exp (a * z) ^ 2 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (a * z + c) =
          2 * (a * z) + Complex.log (-K) by simp only [c]; push_cast; ring, Complex.exp_add,
          Complex.exp_log (neg_ne_zero.mpr hK0)]
        push_cast; ring
      refine ⟨e1, ?_⟩
      have := hPK hz
      simp only [P, Q] at this
      rw [e1]
      have hE := Complex.exp_ne_zero (a * z)
      rw [Complex.exp_neg] at this
      field_simp at this
      linear_combination this
    have hsinh : ∀ z ∈ U, Complex.sinh (a * z + c) ≠ 0 := by
      intro z hz hs
      obtain ⟨-, h2⟩ := key z hz
      have hY := Complex.exp_ne_zero (a * z + c)
      have : Complex.exp (a * z + c) ^ 2 = 1 := by
        rw [Complex.sinh, Complex.exp_neg] at hs
        field_simp at hs; linear_combination hs
      rw [this] at h2
      have : (2 : ℂ) = 0 := by linear_combination h2
      norm_num at this
    refine ⟨hsinh, fun z hz => ?_⟩
    obtain ⟨-, h2⟩ := key z hz
    have hs := hsinh z hz
    have hY := Complex.exp_ne_zero (a * z + c)
    set Y := Complex.exp (a * z + c)
    have hY1 : Y ^ 2 - 1 ≠ 0 := by
      intro h0; apply hs; rw [Complex.sinh, Complex.exp_neg]; field_simp
      linear_combination h0
    have haf : a * f z = (Y ^ 2 + 1) / (Y ^ 2 - 1) := by
      rw [eq_div_iff hY1]; linear_combination -h2
    have hcoth : coth (a * z + c) = (Y ^ 2 + 1) / (Y ^ 2 - 1) := by
      rw [coth, Complex.cosh, Complex.sinh, Complex.exp_neg,
        show Complex.exp (a * z + c) = Y from rfl]
      have hY2 : Y ^ 2 - 1 ≠ 0 := hY1
      field_simp
    rw [hcoth, ← haf]; field_simp
  · rintro (⟨c, hs, hc'⟩ | h1 | h1) z hz
    · have hev : f =ᶠ[𝓝 z] fun u => a⁻¹ * coth (a * u + c) := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact hc' u hu
      have hsz := hs z hz
      have hd : HasDerivAt (fun u => a⁻¹ * coth (a * u + c))
          (a⁻¹ * ((Complex.sinh (a * z + c) * Complex.sinh (a * z + c) -
            Complex.cosh (a * z + c) * Complex.cosh (a * z + c)) /
              Complex.sinh (a * z + c) ^ 2 * a)) z := by
        have hin : HasDerivAt (fun u => a * u + c) a z := by
          simpa using ((hasDerivAt_id z).const_mul a).add_const c
        have hco := ((Complex.hasDerivAt_cosh _).div (Complex.hasDerivAt_sinh _) hsz).comp z hin
        exact hco.const_mul a⁻¹
      rw [hev.deriv_eq, hd.deriv, hc' z hz, coth]
      have := Complex.cosh_sq_sub_sinh_sq (a * z + c)
      field_simp
      ring
    · have hev : f =ᶠ[𝓝 z] fun _ => a⁻¹ := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact h1 u hu
      rw [hev.deriv_eq, deriv_const, h1 z hz]; field_simp; ring
    · have hev : f =ᶠ[𝓝 z] fun _ => -a⁻¹ := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact h1 u hu
      rw [hev.deriv_eq, deriv_const, h1 z hz]; field_simp; ring

end DLMF.Elementary
end
