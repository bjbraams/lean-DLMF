/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.EquationAndPhaseData
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The Weber function `W(a,x)` (DLMF §12.14)

This file defines the real Weber function `W(a,x)` of DLMF §12.14 from the even and odd
solutions of the oscillatory Weber equation `w'' = (a - z²/4)w`, and proves its initial
values, Kummer representations, derivative, differential equation, reality and Wronskian.
It also gives the Kummer-transformed forms of the even and odd solutions `u₁`, `u₂` of Weber's
equation (DLMF 12.7.12–12.7.13) and the connection factor `k` of DLMF 12.14.5.

## Main definitions

* `parabolicCylinderWZero`, `parabolicCylinderWDerivZero`: the initial values `W(a,0)`, `W'(a,0)`
  (DLMF 12.14.1–12.14.2).
* `parabolicCylinderWEven`, `parabolicCylinderWOdd`: the even and odd entire solutions (DLMF
  12.14.15–12.14.16).
* `parabolicCylinderW`, `parabolicCylinderWDeriv`: the Weber function (DLMF 12.14.8) and its
  derivative.
* `parabolicCylinderWK`: the connection factor `√(1 + e^{2πa}) - e^{πa}` (DLMF 12.14.5).

## Main results

* `parabolicCylinderEven_kummer_alternative`, `parabolicCylinderOdd_kummer_alternative`: the
  Kummer-transformed forms of DLMF 12.7.12–12.7.13.
* `parabolicCylinderW_initial`: the initial values DLMF 12.14.1–12.14.2.
* `parabolicCylinderWEven_kummer`, `parabolicCylinderWOdd_kummer`: DLMF 12.14.15–12.14.16.
* `parabolicCylinderW_ode`: `W(a,x)` satisfies the oscillatory equation DLMF 12.2.3.
* `parabolicCylinderW_real`, `conj_parabolicCylinderW_conj`: reality on the real axis and
  conjugation symmetry.
* `parabolicCylinderW_wronskian`: the Wronskian DLMF 12.14.3.
* `parabolicCylinderWK_recip`: the reciprocal of the connection factor (DLMF 12.14.5).
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology Nat ComplexConjugate

namespace DLMF.Confluent

/-- DLMF 12.7.12: `u₁(a, z) = e^{z²/4} M(-a/2 + 1/4, 1/2, -z²/2)` (Kummer's transformation of the
even solution). -/
@[dlmf 12.7.E12]
theorem parabolicCylinderEven_kummer_alternative (a z : ℂ) :
    parabolicCylinderEven a z = exp (z^2/4)*kummerM (-a/2+1/4) (1/2) (-z^2/2) := by
  have hb : ∀ k : ℕ, (1/2:ℂ) ≠ -k := by
    intro k hk
    have h := congrArg Complex.re hk
    norm_num at h
    linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  rw [parabolicCylinderEven, kummerM_kummer_transform hb, ← mul_assoc, ← Complex.exp_add]
  congr 2 <;> ring

/-- DLMF 12.7.13: `u₂(a, z) = z e^{z²/4} M(-a/2 + 3/4, 3/2, -z²/2)` (Kummer's transformation of the
odd solution). -/
@[dlmf 12.7.E13]
theorem parabolicCylinderOdd_kummer_alternative (a z : ℂ) :
    parabolicCylinderOdd a z = z*exp (z^2/4)*kummerM (-a/2+3/4) (3/2) (-z^2/2) := by
  have hb : ∀ k : ℕ, (3/2:ℂ) ≠ -k := by
    intro k hk
    have h := congrArg Complex.re hk
    norm_num at h
    linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  rw [parabolicCylinderOdd, kummerM_kummer_transform hb]
  rw [show (3/2:ℂ)-(a/2+3/4) = -a/2+3/4 by ring,
    ← mul_assoc, mul_assoc z (exp (-z^2/4)) (exp (z^2/2)), ← Complex.exp_add]
  congr 2 <;> ring

/-- The value at zero of the normalized real Weber function W, given by the modulus of a
quarter-shifted Gamma ratio. -/
@[expose,
  dlmf 12.14.E1]
def parabolicCylinderWZero (a : ℝ) : ℝ :=
  2^(-3/4:ℝ)*Real.sqrt ‖Gamma (1/4+I*a/2)/Gamma (3/4+I*a/2)‖

/-- The derivative at zero of the normalized real Weber function W, with its negative Gamma-ratio
normalization. -/
@[expose,
  dlmf 12.14.E2]
def parabolicCylinderWDerivZero (a : ℝ) : ℝ :=
  -2^(-1/4:ℝ)*Real.sqrt ‖Gamma (3/4+I*a/2)/Gamma (1/4+I*a/2)‖

/-- The even entire solution of the oscillatory Weber equation, obtained by rotating the even
cylinder solution. -/
@[expose,
  dlmf 12.14.E15]
def parabolicCylinderWEven (a z : ℂ) : ℂ :=
  parabolicCylinderEven (-I*a) (exp (π*I/4)*z)

/-- The odd entire solution of the oscillatory Weber equation, with the phase factor chosen to
preserve its initial derivative. -/
@[expose,
  dlmf 12.14.E16]
def parabolicCylinderWOdd (a z : ℂ) : ℂ :=
  exp (-π*I/4)*parabolicCylinderOdd (-I*a) (exp (π*I/4)*z)

/-- The real-normalized Weber function W, formed from its even and odd entire solutions with the
prescribed initial values. -/
@[expose,
  dlmf 12.14.E8]
def parabolicCylinderW (a : ℝ) (z : ℂ) : ℂ :=
  parabolicCylinderWZero a*parabolicCylinderWEven a z+parabolicCylinderWDerivZero
      a*parabolicCylinderWOdd a z

/-- DLMF 12.14.1–12.14.2: the initial values `W(a, 0)` and `W'(a, 0)` of Weber's function. -/
@[dlmf 12.14.E1, dlmf 12.14.E2]
theorem parabolicCylinderW_initial (a : ℝ) :
    parabolicCylinderW a 0=parabolicCylinderWZero a ∧ HasDerivAt (parabolicCylinderW a)
        (parabolicCylinderWDerivZero a) 0 := by
  constructor
  · simp [parabolicCylinderW, parabolicCylinderWEven, parabolicCylinderWOdd, parabolicCylinderEven,
      parabolicCylinderOdd]
  · have he : HasDerivAt (parabolicCylinderWEven (a:ℂ)) 0 0 := by
      have h := (hasDerivAt_parabolicCylinderEven (-I*a) (exp (π*I/4)*0)).comp 0
        ((hasDerivAt_id (0:ℂ)).const_mul (exp (π*I/4)))
      have h' : HasDerivAt (parabolicCylinderWEven (a:ℂ)) _ 0 :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)
      simpa [parabolicCylinderEvenDeriv] using h'
    have ho : HasDerivAt (parabolicCylinderWOdd (a:ℂ)) 1 0 := by
      have h := ((hasDerivAt_parabolicCylinderOdd (-I*a) (exp (π*I/4)*0)).comp 0
        ((hasDerivAt_id (0:ℂ)).const_mul (exp (π*I/4)))).const_mul (exp (-π*I/4))
      have h' : HasDerivAt (parabolicCylinderWOdd (a:ℂ)) _ 0 :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)
      simpa [parabolicCylinderOddDeriv, ← Complex.exp_add, neg_div] using h'
    have h : HasDerivAt (parabolicCylinderW a) _ 0 :=
      ((he.const_mul (parabolicCylinderWZero a:ℂ)).add (ho.const_mul (parabolicCylinderWDerivZero
          a:ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => rfl)
    simpa only [mul_zero, mul_one, zero_add] using h

/-- `(e^{iπ/4})² = i`. -/
theorem exp_pi_I_quarter_sq : exp (π*I/4)^2 = I := by
  rw [← Complex.exp_nat_mul, show ((2:ℕ):ℂ)*(π*I/4) = (π/2:ℝ)*I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `e^{-iπ/4} e^{iπ/4} = 1`. -/
theorem exp_neg_pi_I_quarter_mul : exp (-π*I/4) * exp (π*I/4) = 1 := by
  rw [← Complex.exp_add]; ring_nf; simp

/-- DLMF 12.14.15: the even solution is `e^{-iz²/4} M(1/4 - ia/2, 1/2, iz²/2) = e^{iz²/4} M(1/4 +
ia/2, 1/2, -iz²/2)`. -/
@[dlmf 12.14.E15]
theorem parabolicCylinderWEven_kummer (a z : ℂ) :
    parabolicCylinderWEven a z = exp (-I*z^2/4)*kummerM (1/4-I*a/2) (1/2) (I*z^2/2) ∧
        parabolicCylinderWEven a z =
        exp (I*z^2/4)*kummerM (1/4+I*a/2) (1/2) (-I*z^2/2) := by
  constructor
  · rw [parabolicCylinderWEven, parabolicCylinderEven, mul_pow, exp_pi_I_quarter_sq, show -I*a/2 +
      1/4 =
        1/4-I*a/2 by ring,
      show -(I*z^2)/4 = -I*z^2/4 by ring]
  · rw [parabolicCylinderWEven, parabolicCylinderEven_kummer_alternative, mul_pow,
      exp_pi_I_quarter_sq,
      show -(-I*a)/2 + 1/4 = 1/4+I*a/2 by ring, show -(I*z^2)/2 = -I*z^2/2 by ring]

/-- DLMF 12.14.16: the odd solution is `z e^{-iz²/4} M(3/4 - ia/2, 3/2, iz²/2) = z e^{iz²/4} M(3/4 +
ia/2, 3/2, -iz²/2)`. -/
@[dlmf 12.14.E16]
theorem parabolicCylinderWOdd_kummer (a z : ℂ) :
    parabolicCylinderWOdd a z = z*exp (-I*z^2/4)*kummerM (3/4-I*a/2) (3/2) (I*z^2/2) ∧
        parabolicCylinderWOdd a z =
        z*exp (I*z^2/4)*kummerM (3/4+I*a/2) (3/2) (-I*z^2/2) := by
  have h1 := exp_neg_pi_I_quarter_mul
  constructor
  · rw [parabolicCylinderWOdd, parabolicCylinderOdd, mul_pow, exp_pi_I_quarter_sq, show -I*a/2 + 3/4
      =
        3/4-I*a/2 by ring,
      show -(I*z^2)/4 = -I*z^2/4 by ring]
    linear_combination (z * exp (-I*z^2/4)*kummerM (3/4-I*a/2) (3/2) (I*z^2/2)) * h1
  · rw [parabolicCylinderWOdd, parabolicCylinderOdd_kummer_alternative, mul_pow,
      exp_pi_I_quarter_sq,
      show -(-I*a)/2 + 3/4 = 3/4+I*a/2 by ring, show -(I*z^2)/2 = -I*z^2/2 by ring]
    linear_combination (z * exp (I*z^2/4)*kummerM (3/4+I*a/2) (3/2) (-I*z^2/2)) * h1

/-- Derivative of `W(a,z)`. -/
@[expose]
def parabolicCylinderWDeriv (a : ℝ) (z : ℂ) : ℂ :=
  parabolicCylinderWZero a * (exp (π*I/4) * parabolicCylinderEvenDeriv (-I*a) (exp (π*I/4)*z)) +
    parabolicCylinderWDerivZero a * parabolicCylinderOddDeriv (-I*a) (exp (π*I/4)*z)

/-- A rotated solution of Weber's equation. -/
theorem IsWeberSolution.hasDerivAt_rot {b : ℂ} {f f' : ℂ → ℂ}
    (hf : IsWeberSolution b f f') (c z : ℂ) :
    HasDerivAt (fun w => f (c*w)) (c * f' (c*z)) z ∧
      HasDerivAt (fun w => c * f' (c*w)) (c^2*((c*z)^2/4+b) * f (c*z)) z := by
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ => c*w) c w := fun w =>
    ((hasDerivAt_id w).const_mul c).congr_deriv (mul_one c)
  constructor
  · exact ((hf (c*z)).1.comp z (hl z)).congr_deriv (mul_comm _ _)
  · exact (((hf (c*z)).2.comp z (hl z)).const_mul c).congr_deriv (by ring)

/-- `W` has derivative `parabolicCylinderWDeriv`. -/
theorem hasDerivAt_parabolicCylinderW (a : ℝ) (z : ℂ) : HasDerivAt (parabolicCylinderW a)
    (parabolicCylinderWDeriv a z) z := by
  have he := ((isWeberSolution_parabolicCylinderEven (-I*a)).hasDerivAt_rot (exp (π*I/4)) z).1
  have ho := ((isWeberSolution_parabolicCylinderOdd (-I*a)).hasDerivAt_rot (exp (π*I/4)) z).1
  have h := (he.const_mul (parabolicCylinderWZero a : ℂ)).add
      ((ho.const_mul (exp (-π*I/4))).const_mul (parabolicCylinderWDerivZero a : ℂ))
  convert h using 1
  · funext w; simp [parabolicCylinderW, parabolicCylinderWEven, parabolicCylinderWOdd]
  · rw [parabolicCylinderWDeriv, ← mul_assoc (exp (-π*I/4)), exp_neg_pi_I_quarter_mul, one_mul]

/-- Weber's oscillatory equation `W'' = (a - z²/4) W`. -/
theorem hasDerivAt_parabolicCylinderWDeriv (a : ℝ) (z : ℂ) :
    HasDerivAt (parabolicCylinderWDeriv a) ((a - z^2/4) * parabolicCylinderW a z) z := by
  have he := ((isWeberSolution_parabolicCylinderEven (-I*a)).hasDerivAt_rot (exp (π*I/4)) z).2
  have ho := ((isWeberSolution_parabolicCylinderOdd (-I*a)).hasDerivAt_rot (exp (π*I/4)) z).2
  have h := (he.const_mul (parabolicCylinderWZero a : ℂ)).add
      ((ho.const_mul (exp (-π*I/4))).const_mul (parabolicCylinderWDerivZero a : ℂ))
  have h1 := exp_neg_pi_I_quarter_mul
  have h2 := exp_pi_I_quarter_sq
  convert h using 1
  · funext w; simp only [Pi.add_apply, parabolicCylinderWDeriv]
    linear_combination (-(parabolicCylinderWDerivZero a : ℂ) *
        parabolicCylinderOddDeriv (-I*a) (exp (π*I/4)*w)) * h1
  · rw [parabolicCylinderW, parabolicCylinderWEven, parabolicCylinderWOdd, mul_pow, h2]
    linear_combination ((a:ℂ) - z^2/4) *
        ((parabolicCylinderWZero a : ℂ) * parabolicCylinderEven (-I*a) (exp (π*I/4)*z) +
      (parabolicCylinderWDerivZero a : ℂ) * (exp (-π*I/4) * parabolicCylinderOdd (-I*a) (exp
          (π*I/4)*z))) * I_sq

/-- The derivative of `W`. -/
theorem deriv_parabolicCylinderW (a : ℝ) : deriv (parabolicCylinderW a) = parabolicCylinderWDeriv a
    :=
  funext fun z => (hasDerivAt_parabolicCylinderW a z).deriv

/-- DLMF 12.2.3: `W(a, ·)` satisfies `w'' + (z²/4 - a) w = 0`. -/
@[dlmf 12.2.E3]
theorem parabolicCylinderW_ode (a : ℝ) :
    IsOscillatoryCylinderSolution a (parabolicCylinderW a) := by
  intro z
  rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_parabolicCylinderW,
    (hasDerivAt_parabolicCylinderWDeriv a z).deriv]
  ring

/-- `W(a, z̄) = conj W(a, z)`. -/
theorem conj_parabolicCylinderW_conj (a : ℝ) (z : ℂ) : conj (parabolicCylinderW a (conj z)) =
    parabolicCylinderW a z := by
  have hE : conj (parabolicCylinderWEven a (conj z)) = parabolicCylinderWEven a z := by
    rw [(parabolicCylinderWEven_kummer _ _).1, (parabolicCylinderWEven_kummer _ _).2]
    simp [conj_kummerM, ← Complex.exp_conj, map_div₀, map_ofNat]
    ring_nf
  have hO : conj (parabolicCylinderWOdd a (conj z)) = parabolicCylinderWOdd a z := by
    rw [(parabolicCylinderWOdd_kummer _ _).1, (parabolicCylinderWOdd_kummer _ _).2]
    simp [conj_kummerM, ← Complex.exp_conj, map_div₀, map_ofNat]
    left; ring_nf
  simp only [parabolicCylinderW, map_add, map_mul, Complex.conj_ofReal, hE, hO]

/-- W is real on the real axis. -/
theorem parabolicCylinderW_real (a x : ℝ) :
    (parabolicCylinderW a x).im=0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa using conj_parabolicCylinderW_conj a x

/-- `W'(a,x)` is real for real `x`. -/
theorem conj_parabolicCylinderWDeriv_ofReal (a x : ℝ) : conj (parabolicCylinderWDeriv a x) =
    parabolicCylinderWDeriv a x := by
  have h := (hasDerivAt_parabolicCylinderW a (conj (x:ℂ))).conj_conj
  have he : (conj ∘ parabolicCylinderW a ∘ conj) = parabolicCylinderW a := funext fun z =>
      conj_parabolicCylinderW_conj a z
  rw [he, Complex.conj_conj, Complex.conj_ofReal] at h
  exact h.unique (hasDerivAt_parabolicCylinderW a x)

/-- The Wronskian of `W(a,z)` and `W(a,-z)`. -/
lemma parabolicCylinderW_wronskian_eq_initial (a : ℝ) (z : ℂ) :
    parabolicCylinderW a z*(-parabolicCylinderWDeriv a (-z))-parabolicCylinderW a
        (-z)*parabolicCylinderWDeriv a z = -2 * parabolicCylinderWZero a *
            parabolicCylinderWDerivZero a := by
  have hn : ∀ w : ℂ, HasDerivAt (fun w => parabolicCylinderW a (-w)) (-parabolicCylinderWDeriv a
      (-w)) w := fun w => by
    exact ((hasDerivAt_parabolicCylinderW a (-w)).comp w (hasDerivAt_neg w)).congr_deriv (by ring)
  have hn' : ∀ w : ℂ, HasDerivAt (fun w => -parabolicCylinderWDeriv a (-w)) ((a - (-w)^2/4) *
      parabolicCylinderW a (-w))
      w := fun w => by
    exact ((hasDerivAt_parabolicCylinderWDeriv a (-w)).comp w (hasDerivAt_neg w)).neg.congr_deriv
        (by ring)
  have hd : ∀ w, HasDerivAt (fun w => parabolicCylinderW a w*(-parabolicCylinderWDeriv a
      (-w))-parabolicCylinderW a (-w)*parabolicCylinderWDeriv a w) 0 w :=
    fun w => (((hasDerivAt_parabolicCylinderW a w).mul (hn' w)).sub
        ((hn w).mul (hasDerivAt_parabolicCylinderWDeriv a w))).congr_deriv
      (by ring)
  have := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
  rw [this, neg_zero]
  have h0 : parabolicCylinderW a 0 = parabolicCylinderWZero a := by
      simp [parabolicCylinderW, parabolicCylinderWEven, parabolicCylinderWOdd,
          parabolicCylinderEven, parabolicCylinderOdd]
  have h1 : parabolicCylinderWDeriv a 0 = parabolicCylinderWDerivZero a := by
    simp [parabolicCylinderWDeriv, parabolicCylinderEvenDeriv_zero, parabolicCylinderOddDeriv_zero]
  rw [h0, h1]; ring

/-- `W(a,0) W'(a,0) = -1/2`. -/
theorem parabolicCylinderWZero_mul_parabolicCylinderWDerivZero (a : ℝ) : parabolicCylinderWZero a *
    parabolicCylinderWDerivZero a = -1/2 := by
  have hpos : 0 < ‖Gamma (1/4+I*a/2)/Gamma (3/4+I*a/2)‖ := by
    refine norm_pos_iff.mpr (div_ne_zero ?_ ?_) <;> apply Complex.Gamma_ne_zero_of_re_pos <;> simp
  have hinv : ‖Gamma (3/4+I*a/2)/Gamma (1/4+I*a/2)‖ = ‖Gamma (1/4+I*a/2)/Gamma (3/4+I*a/2)‖⁻¹ := by
    rw [← norm_inv, inv_div]
  rw [parabolicCylinderWZero, parabolicCylinderWDerivZero, hinv]
  have hs : Real.sqrt ‖Gamma (1/4+I*a/2)/Gamma (3/4+I*a/2)‖ *
      Real.sqrt ‖Gamma (1/4+I*a/2)/Gamma (3/4+I*a/2)‖⁻¹ = 1 := by
    rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
  have h2 : (2:ℝ)^(-3/4:ℝ) * 2^(-1/4:ℝ) = 1/2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  linear_combination (-(2:ℝ)^(-3/4:ℝ) * 2^(-1/4:ℝ)) * hs - h2

/-- DLMF 12.14.3: the Wronskian `𝒲{W(a, z), W(a, -z)} = 1`. -/
@[dlmf 12.14.E3]
theorem parabolicCylinderW_wronskian (a : ℝ) (z : ℂ) :
    parabolicCylinderW a z*(-deriv (parabolicCylinderW a) (-z))-parabolicCylinderW a (-z)*deriv
        (parabolicCylinderW a) z=1 := by
  rw [deriv_parabolicCylinderW, parabolicCylinderW_wronskian_eq_initial]
  have := parabolicCylinderWZero_mul_parabolicCylinderWDerivZero a
  have : (parabolicCylinderWZero a : ℂ) * parabolicCylinderWDerivZero a = -1/2 :=
      by exact_mod_cast this
  linear_combination (-2) * this

/-- The positive connection factor `√(1+exp(2πa)) - exp(πa)` for the real Weber function. -/
@[expose,
  dlmf 12.14.E5]
def parabolicCylinderWK (a : ℝ) : ℝ :=
  Real.sqrt (1+Real.exp (2*π*a))-Real.exp (π*a)

/-- parabolicCylinderWK reciprocal. -/
@[dlmf 12.14.E5]
theorem parabolicCylinderWK_recip (a : ℝ) :
    0 < parabolicCylinderWK a ∧ (parabolicCylinderWK a)⁻¹=Real.sqrt (1+Real.exp (2*π*a))+Real.exp
        (π*a) := by
  unfold parabolicCylinderWK
  have hE : Real.exp (2*π*a)=(Real.exp (π*a))^2 := by
    rw [show 2*π*a=π*a+π*a by ring, Real.exp_add, pow_two]
  have hs:=Real.sq_sqrt (by positivity : 0 ≤ 1+Real.exp (2*π*a))
  have hp : 0 < Real.sqrt (1+Real.exp (2*π*a))-Real.exp (π*a) := by
    nlinarith [hE, Real.sqrt_nonneg (1+Real.exp (2*π*a)),Real.exp_pos (π*a)]
  refine ⟨hp, ?_⟩
  apply (mul_eq_one_iff_inv_eq₀ hp.ne').mp
  nlinarith [hE]

end DLMF.Confluent
