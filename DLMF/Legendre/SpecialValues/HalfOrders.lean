/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
import DLMF.Hypergeometric.Clausen
import DLMF.Legendre.Associated.QuadraticFerrers
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Continuation
import DLMF.Hypergeometric.DiffEq
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Half-odd-integer-order Ferrers and Legendre functions

The Ferrers functions at `cos θ`, for `0 < θ < π`, and the principal associated
functions at `cosh ξ`, for `ξ > 0`, have trigonometric and hyperbolic formulas
at orders `±1/2` (DLMF 14.5.11–14.5.17).

## Main results

* `ferrersP_one_half_cos`.
* `ferrersQ_neg_one_half_cos`.
* `associatedP_one_half_cosh`.
* `olverQ_neg_one_half_cosh`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat

namespace DLMF.Legendre

/-- DLMF 14.5.11: for `0 < θ < π`, `𝖯^{1/2}_ν(cos θ) = (2/(π sin θ))^{1/2} cos((ν+1/2)θ)`. -/
@[dlmf 14.5.E11]
theorem ferrersP_one_half_cos (ν : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersP ν (1/2) (Real.cos θ)=(2/(π*Real.sin θ):ℂ)^(1/2:ℂ)*cos ((ν+1/2)*θ)/(1) := by
  set t := θ/2 with ht
  have ht0 : 0 < t := by positivity
  have htπ : t < π/2 := by linarith
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, htπ⟩
  have hθ : θ = 2*t := by rw [ht]; ring
  have hcos : Real.cos θ = 1 - 2*Real.sin t^2 := by rw [hθ, Real.cos_two_mul, Real.cos_sq']; ring
  have hsin : Real.sin θ = 2*Real.sin t*Real.cos t := by rw [hθ, Real.sin_two_mul]
  have habs : |t| < π/2 := by rw [abs_of_pos ht0]; exact htπ
  have hsq1 : Real.sin t^2 < 1 := by
    have := Real.sin_sq_add_cos_sq t; nlinarith
  have hz : ‖((1:ℂ) - (Real.cos θ:ℝ))/2‖ < 1 := by
    rw [hcos, show ((1:ℂ) - ((1 - 2*Real.sin t^2 : ℝ) : ℂ))/2 =
        ((Real.sin t^2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hsq1
  have hc : ∀ k : ℕ, (1 - 1/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [ferrersP, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc,
    show (1 - 1/2 : ℂ) = 1/2 by norm_num, show -ν = 1 - (ν+1) by ring,
    show ((1:ℂ) - (Real.cos θ:ℝ))/2 = (Real.sin t:ℂ)^2 by rw [hcos]; push_cast; ring,
    sin_sq_cos_quotient (ν+1) habs, Complex.Gamma_one_half_eq_sqrt]
  have hr : (1+Real.cos θ)/(1-Real.cos θ) = (Real.cos t/Real.sin t)^2 := by
    rw [hcos, div_pow, Real.cos_sq']; field_simp; ring
  have hR : (2:ℂ)/(π*Real.sin θ) = ((1/(π*Real.sin t*Real.cos t) : ℝ) : ℂ) := by
    rw [hsin]; push_cast; field_simp
  have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
  have hC : ((Real.cos t : ℝ) : ℂ) = exp (Real.log (Real.cos t) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hct]
  rw [hr, hR, Complex.ofReal_cpow_eq_exp (by positivity),
      Complex.ofReal_cpow_eq_exp (by positivity), hpi, hC,
    Real.log_pow, Real.log_div hct.ne' hst.ne', one_div (π * Real.sin t * Real.cos t), Real.log_inv,
    Real.log_mul (by positivity) hct.ne', Real.log_mul Real.pi_pos.ne' hst.ne',
    show ((ν+1/2)*(θ:ℂ)) = (2*(ν+1)-1)*(t:ℂ) by rw [hθ]; push_cast; ring]
  have e : ∀ (A B C D : ℂ), exp A * (D / exp B / exp C) = exp (A - B - C) * D := by
    intros; rw [exp_sub, exp_sub]; field_simp
  rw [e, div_one]
  congr 2
  push_cast; ring

/-- DLMF 14.5.12: for `0 < θ < π`, `𝖯^{-1/2}_ν(cos θ) = (2/(π sin θ))^{1/2} sin((ν+1/2)θ)/(ν+1/2)`,
with the limiting value `(2/(π sin θ))^{1/2} θ` at `ν = -1/2`. -/
@[dlmf 14.5.E12]
theorem ferrersP_neg_one_half_cos (ν : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersP ν (-1/2) (Real.cos θ)=if ν=-1/2 then (2/(π*Real.sin θ):ℂ)^(1/2:ℂ)*θ else
        (2/(π*Real.sin θ):ℂ)^(1/2:ℂ)*sin ((ν+1/2)*θ)/(ν+1/2) := by
  set t := θ/2 with ht
  have ht0 : 0 < t := by positivity
  have htπ : t < π/2 := by linarith
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, htπ⟩
  have hθ : θ = 2*t := by rw [ht]; ring
  have hcos : Real.cos θ = 1 - 2*Real.sin t^2 := by rw [hθ, Real.cos_two_mul, Real.cos_sq']; ring
  have hsin : Real.sin θ = 2*Real.sin t*Real.cos t := by rw [hθ, Real.sin_two_mul]
  have habs : |t| < π/2 := by rw [abs_of_pos ht0]; exact htπ
  have hsq1 : Real.sin t^2 < 1 := by
    have := Real.sin_sq_add_cos_sq t; nlinarith
  have hz : ‖((1:ℂ) - (Real.cos θ:ℝ))/2‖ < 1 := by
    rw [hcos, show ((1:ℂ) - ((1 - 2*Real.sin t^2 : ℝ) : ℂ))/2 =
        ((Real.sin t^2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hsq1
  have hc : ∀ k : ℕ, (1 - -1/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [ferrersP, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc,
    show (1 - -1/2 : ℂ) = 3/2 by norm_num, show -ν = 1 - (ν+1) by ring,
    show ((1:ℂ) - (Real.cos θ:ℝ))/2 = (Real.sin t:ℂ)^2 by rw [hcos]; push_cast; ring,
    Gamma_three_halves_eq_sqrt_pi_div_two]
  -- the common prefactor
  have hK : (((1+Real.cos θ)/(1-Real.cos θ) : ℝ) : ℂ)^((-1/2:ℂ)/2) / ((Real.sqrt π : ℂ)/2) =
      2 * Real.sin t * (2/(π*Real.sin θ):ℂ)^(1/2:ℂ) := by
    have hr : (1+Real.cos θ)/(1-Real.cos θ) = (Real.cos t/Real.sin t)^2 := by
      rw [hcos, div_pow, Real.cos_sq']; field_simp; ring
    have hR : (2:ℂ)/(π*Real.sin θ) = ((1/(π*Real.sin t*Real.cos t) : ℝ) : ℂ) := by
      rw [hsin]; push_cast; field_simp
    have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
    have hS : ((Real.sin t : ℝ) : ℂ) = exp (Real.log (Real.sin t) : ℂ) := by
      rw [← ofReal_exp, Real.exp_log hst]
    rw [hr, hR, Complex.ofReal_cpow_eq_exp (by positivity),
        Complex.ofReal_cpow_eq_exp (by positivity), hpi, hS,
      Real.log_pow, Real.log_div hct.ne' hst.ne',
          one_div (π * Real.sin t * Real.cos t), Real.log_inv,
      Real.log_mul (by positivity) hct.ne', Real.log_mul Real.pi_pos.ne' hst.ne']
    rw [div_div_eq_mul_div, mul_comm (exp _) 2, mul_div_assoc, mul_assoc, ← exp_sub, ← exp_add]
    congr 2
    push_cast; ring
  rw [mul_div_assoc', mul_comm _ (₂F₁ _ _ _ _), mul_div_assoc, hK]
  have hRne : (2/(π*Real.sin θ):ℂ)^(1/2:ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exfalso
    have : (π:ℂ)*Real.sin θ ≠ 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
      exact mul_ne_zero (by exact_mod_cast Real.pi_pos.ne') (by exact_mod_cast this.ne')
    exact absurd h (div_ne_zero two_ne_zero this)
  split_ifs with hν
  · subst hν
    have hA := arcsin_eq_ordinaryHypergeometric (x := Real.sin t)
        (by rw [abs_of_pos hst]; nlinarith)
    have hI := ordinaryHypergeometric_half_im (x := Real.sin t) (by rw [abs_of_pos hst]; nlinarith)
    rw [Real.arcsin_sin (by linarith) htπ.le] at hA
    have hF : ₂F₁ (1/2:ℂ) (1/2) (3/2) ((Real.sin t:ℂ)^2) = (t:ℂ) / Real.sin t := by
      have hre : ₂F₁ (1/2:ℂ) (1/2) (3/2) ((Real.sin t:ℂ)^2) =
          ((₂F₁ (1/2:ℂ) (1/2) (3/2) ((Real.sin t:ℂ)^2)).re : ℂ) := by
        apply Complex.ext
        · rw [ofReal_re]
        · rw [ofReal_im]; exact hI
      have hA' : (t:ℂ) = Real.sin t * ((₂F₁ (1/2:ℂ) (1/2) (3/2) ((Real.sin t:ℂ)^2)).re : ℂ) := by
        exact_mod_cast hA
      rw [eq_div_iff (by exact_mod_cast hst.ne'), hre]
      linear_combination -hA'
    rw [show (-1/2:ℂ) + 1 = 1/2 by norm_num, show (1:ℂ) - 1/2 = 1/2 by norm_num, hF, hθ]
    have : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hst.ne'
    field_simp
    push_cast; ring
  · have hS := sin_sq_sin (ν+1) habs
    have h2 : (2*(ν+1)-1) ≠ 0 := by
      intro h; apply hν; linear_combination h/2
    have : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hst.ne'
    have hF : ₂F₁ (ν+1) (1-(ν+1)) (3/2) ((Real.sin t:ℂ)^2) =
        sin ((2*(ν+1)-1)*t) / ((2*(ν+1)-1) * Real.sin t) := by
      rw [eq_div_iff (mul_ne_zero h2 this)]; linear_combination hS
    have h3 : ν + 1/2 ≠ 0 := by intro h; apply h2; linear_combination 2*h
    rw [hF, show (2*(ν+1)-1)*(t:ℂ) = (ν+1/2)*θ by rw [hθ]; push_cast; ring,
      show (2*(ν+1)-1) = 2*(ν+1/2) by ring]
    field_simp

/-- DLMF 14.5.13: for `ν+1/2 ∉ {-1,-2,…}` and `0 < θ < π`, `𝖰^{1/2}_ν(cos θ) = -(π/(2 sin θ))^{1/2}
sin((ν+1/2)θ)`. -/
@[dlmf 14.5.E13]
theorem ferrersQ_one_half_cos (ν : ℂ) (h : LegendreQRegular ν (1/2)) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < π) :
    ferrersQ ν (1/2) (Real.cos θ)=-(π/(2*Real.sin θ):ℂ)^(1/2:ℂ)*sin ((ν+1/2)*θ)/(1) := by
  set ph := π/2 - θ with hph
  have hphabs : |ph| < π/2 := by rw [abs_lt]; constructor <;> linarith
  have hx : Real.cos θ = Real.sin ph := by rw [hph, Real.sin_pi_div_two_sub]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hx2 : ‖((Real.cos θ : ℝ) : ℂ)^2‖ < 1 := by
    rw [← ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := Real.sin_sq_add_cos_sq θ; nlinarith
  have hc1 : ∀ k : ℕ, (1/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hc3 : ∀ k : ℕ, (3/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [ferrersQ, ferrersW1, ferrersW2,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx2,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc1,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx2,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc3,
    Complex.Gamma_one_half_eq_sqrt, Gamma_three_halves_eq_sqrt_pi_div_two]
  set b := (ν + 1/2)/2 with hb
  -- Gamma ratios
  have hG1 : Gamma ((ν + 1/2 + 1)/2) / Gamma ((ν - 1/2 + 2)/2) = 1 := by
    rw [show (ν - 1/2 + 2)/2 = (ν + 1/2 + 1)/2 by ring]
    apply div_self
    apply Complex.Gamma_ne_zero
    intro k hk
    apply h (2*k)
    push_cast; linear_combination 2*hk
  have hG2 : Gamma ((ν + 1/2 + 2)/2) / Gamma ((ν - 1/2 + 1)/2) = b := by
    rw [show (ν + 1/2 + 2)/2 = b + 1 by rw [hb]; ring, show (ν - 1/2 + 1)/2 = b by rw [hb]; ring]
    by_cases hb0 : b = 0
    · rw [hb0, zero_add, Complex.Gamma_zero, div_zero]
    · have hGb : Gamma b ≠ 0 := by
        apply Complex.Gamma_ne_zero
        intro k hk
        rcases k with _ | k
        · exact hb0 (by simpa using hk)
        · apply h (2*k+1)
          rw [hb] at hk
          push_cast at hk ⊢; linear_combination 2*hk
      rw [Complex.Gamma_add_one _ hb0]; field_simp
  have hF1 : ₂F₁ (-(ν + 1/2)/2) ((ν - 1/2 + 1)/2) (1/2) (((Real.cos θ : ℝ) : ℂ)^2) =
      cos ((ν + 1/2) * ph) := by
    rw [hx, show -(ν + 1/2)/2 = -b by rw [hb]; ring, show (ν - 1/2 + 1)/2 = b by rw [hb]; ring,
      sin_sq_cos b hphabs]; congr 1; rw [hb]; ring
  have hF2 : 2 * b * ((Real.cos θ : ℝ) : ℂ) *
      ₂F₁ ((1 - ν - 1/2)/2) ((ν - 1/2 + 2)/2) (3/2) (((Real.cos θ : ℝ) : ℂ)^2) =
          sin ((ν + 1/2) * ph) := by
    have hS := sin_sq_sin ((ν - 1/2 + 2)/2) hphabs
    rw [show (1:ℂ) - (ν - 1/2 + 2)/2 = (1 - ν - 1/2)/2 by ring, ordinaryHypergeometric_symm,
      show 2 * ((ν - 1/2 + 2)/2) - 1 = ν + 1/2 by ring] at hS
    rw [hx, ← hS, hb]; ring
  rw [mul_div_assoc (2 ^ (1/2:ℂ)) (Gamma ((ν + 1/2 + 1)/2)), hG1,
    mul_div_assoc (2 ^ (1/2:ℂ)) (Gamma ((ν + 1/2 + 2)/2)), hG2, hF1]
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi2 : (Real.sqrt π : ℂ)^2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have htrig : -(sin ((ν + 1/2) * π/2) * cos ((ν + 1/2) * ph)) + cos ((ν + 1/2) * π/2) *
      sin ((ν + 1/2) * ph)
      = -sin ((ν + 1/2) * θ) := by
    rw [← neg_neg (sin ((ν + 1/2) * (θ:ℂ))), ← Complex.sin_neg,
      show -((ν + 1/2) * (θ:ℂ)) = (ν + 1/2) * ph - (ν + 1/2) * π/2 by rw [hph]; push_cast; ring,
      Complex.sin_sub]; ring
  have hT : (2:ℂ)^(1/2:ℂ) * (1 - ((Real.cos θ : ℝ) : ℂ)^2)^(-(1/2:ℂ)/2) * (Real.sqrt π : ℂ) =
      2 * ((π:ℂ)/(2*Real.sin θ))^(1/2:ℂ) := by
    have h2 : (2:ℂ) = exp (Real.log 2 : ℂ) := by rw [← ofReal_exp, Real.exp_log two_pos]; norm_num
    have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
    rw [show (1:ℂ) - ((Real.cos θ : ℝ) : ℂ)^2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) by
        rw [Real.sin_sq]; push_cast; ring,
      show (π:ℂ)/(2*Real.sin θ) = ((π/(2*Real.sin θ) : ℝ) : ℂ) by push_cast; ring,
      show (2:ℂ)^(1/2:ℂ) = ((2:ℝ):ℂ)^(1/2:ℂ) by norm_num,
      Complex.ofReal_cpow_eq_exp two_pos, Complex.ofReal_cpow_eq_exp (by positivity),
          Complex.ofReal_cpow_eq_exp (by positivity),
      hpi, Real.log_pow, Real.log_div Real.pi_pos.ne' (by positivity),
          Real.log_mul two_ne_zero hs.ne']
    conv_rhs => arg 1; rw [h2]
    simp only [← exp_add]; congr 1; push_cast; ring
  set Q := (2:ℂ)^(1/2:ℂ)
  set R := (1 - ((Real.cos θ : ℝ) : ℂ)^2)^(-(1/2:ℂ)/2)
  set T := ((π:ℂ)/(2*Real.sin θ))^(1/2:ℂ)
  set F2 := ₂F₁ ((1 - ν - 1/2)/2) ((ν - 1/2 + 2)/2) (3/2) (((Real.cos θ : ℝ) : ℂ)^2)
  set sp := (Real.sqrt π : ℂ)
  have hpi' : (π:ℂ) * sp⁻¹ = sp := by rw [← hpi2]; field_simp
  linear_combination (π * Q * R * sp⁻¹ / 2) * htrig +
      (π * cos ((ν + 1/2) * π/2) * Q * R * sp⁻¹ / 2) * hF2
    - (sin ((ν + 1/2) * θ) / 2) * hT - (sin ((ν + 1/2) * θ) * Q * R / 2) * hpi'

/-- DLMF 14.5.14: for `ν-1/2 ∉ {-1,-2,…}` and `0 < θ < π`, `𝖰^{-1/2}_ν(cos θ) = (π/(2 sin θ))^{1/2}
cos((ν+1/2)θ)/(ν+1/2)`. -/
@[dlmf 14.5.E14]
theorem ferrersQ_neg_one_half_cos (ν : ℂ) (h : LegendreQRegular ν (-1/2)) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < π) :
    ferrersQ ν (-1/2) (Real.cos θ)=(π/(2*Real.sin θ):ℂ)^(1/2:ℂ)*cos ((ν+1/2)*θ)/(ν+1/2) := by
  set ph := π/2 - θ with hph
  have hphabs : |ph| < π/2 := by rw [abs_lt]; constructor <;> linarith
  have hx : Real.cos θ = Real.sin ph := by rw [hph, Real.sin_pi_div_two_sub]
  have hcph : Real.cos ph = Real.sin θ := by rw [hph, Real.cos_pi_div_two_sub]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hx2 : ‖((Real.cos θ : ℝ) : ℂ)^2‖ < 1 := by
    rw [← ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := Real.sin_sq_add_cos_sq θ; nlinarith
  have hc1 : ∀ k : ℕ, (1/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hc3 : ∀ k : ℕ, (3/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hn : ν + 1/2 ≠ 0 := by
    intro h'; apply h 0; push_cast; linear_combination h'
  rw [ferrersQ, ferrersW1, ferrersW2,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx2,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc1,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx2,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc3,
    Complex.Gamma_one_half_eq_sqrt, Gamma_three_halves_eq_sqrt_pi_div_two]
  set b := (ν + 1/2)/2 with hb
  have hb0 : b ≠ 0 := by rw [hb]; exact div_ne_zero hn two_ne_zero
  have hG1 : Gamma ((ν + -1/2 + 1)/2) / Gamma ((ν - -1/2 + 2)/2) = 1/b := by
    rw [show (ν + -1/2 + 1)/2 = b by rw [hb]; ring, show (ν - -1/2 + 2)/2 = b + 1 by rw [hb]; ring]
    have hGb : Gamma b ≠ 0 := by
      apply Complex.Gamma_ne_zero
      intro k hk
      apply h (2*k)
      rw [hb] at hk
      push_cast at hk ⊢; linear_combination 2*hk
    rw [Complex.Gamma_add_one _ hb0]; field_simp
  have hG2 : Gamma ((ν + -1/2 + 2)/2) / Gamma ((ν - -1/2 + 1)/2) = 1 := by
    rw [show (ν + -1/2 + 2)/2 = (ν - -1/2 + 1)/2 by ring]
    apply div_self
    apply Complex.Gamma_ne_zero
    intro k hk
    apply h (2*k+1)
    push_cast at hk ⊢; linear_combination 2*hk
  have hF1 : ₂F₁ (-(ν + -1/2)/2) ((ν - -1/2 + 1)/2) (1/2) (((Real.cos θ : ℝ) : ℂ)^2) =
      cos ((ν + 1/2) * ph) / (Real.sin θ : ℂ) := by
    have hq := sin_sq_cos_quotient ((ν - -1/2 + 1)/2) hphabs
    rw [show (1:ℂ) - (ν - -1/2 + 1)/2 = -(ν + -1/2)/2 by ring, ordinaryHypergeometric_symm,
      show 2 * ((ν - -1/2 + 1)/2) - 1 = ν + 1/2 by ring, hcph] at hq
    rw [hx, hq]
  have hF2 : (ν + 1/2) * ((Real.cos θ : ℝ) : ℂ) * (Real.sin θ : ℂ) *
      ₂F₁ ((1 - ν - -1/2)/2) ((ν - -1/2 + 2)/2) (3/2) (((Real.cos θ : ℝ) : ℂ)^2) =
          sin ((ν + 1/2) * ph) := by
    rw [euler_transformation_of_ne_neg_nat hc3 hx2,
      show (3/2:ℂ) - (1 - ν - -1/2)/2 - (ν - -1/2 + 2)/2 = -(1/2) by ring,
      show (3/2:ℂ) - (1 - ν - -1/2)/2 = (ν - -1/2 + 1)/2 by ring,
      show (3/2:ℂ) - (ν - -1/2 + 2)/2 = 1 - (ν - -1/2 + 1)/2 by ring]
    have hS := sin_sq_sin ((ν - -1/2 + 1)/2) hphabs
    rw [show 2 * ((ν - -1/2 + 1)/2) - 1 = ν + 1/2 by ring] at hS
    have hE : (1 - ((Real.cos θ : ℝ) : ℂ)^2)^(-(1/2):ℂ) * (Real.sin θ : ℂ) = 1 := by
      rw [show (1:ℂ) - ((Real.cos θ : ℝ) : ℂ)^2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) by
        rw [Real.sin_sq]; push_cast; ring, Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow,
        show (Real.sin θ : ℂ) =
            exp (Real.log (Real.sin θ) : ℂ) by rw [← ofReal_exp, Real.exp_log hs],
        ← exp_add]
      push_cast; ring_nf; exact exp_zero
    rw [← hS, hx]
    rw [hx] at hE
    linear_combination ((ν + 1/2) * (Real.sin ph : ℂ) *
      ₂F₁ ((ν - -1/2 + 1)/2) (1 - (ν - -1/2 + 1)/2) (3/2) ((Real.sin ph : ℂ)^2)) * hE
  rw [mul_div_assoc ((2:ℂ) ^ (-1/2:ℂ)) (Gamma ((ν + -1/2 + 1)/2)), hG1,
    mul_div_assoc ((2:ℂ) ^ (-1/2:ℂ)) (Gamma ((ν + -1/2 + 2)/2)), hG2, hF1]
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi2 : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have htrig : -(sin ((ν + -1/2) * π/2) * cos ((ν + 1/2) * ph)) + cos ((ν + -1/2) * π/2) *
      sin ((ν + 1/2) * ph)
      = cos ((ν + 1/2) * θ) := by
    rw [show (ν + 1/2) * (θ:ℂ) = π/2 - ((ν + 1/2) * ph - (ν + -1/2) * π/2) by rw [hph];
                                                                              push_cast; ring,
      Complex.cos_pi_div_two_sub, Complex.sin_sub]; ring
  have hT : (2:ℂ)^(-1/2:ℂ) * (1 - ((Real.cos θ : ℝ) : ℂ)^2)^(-(-1/2:ℂ)/2) * (Real.sqrt π : ℂ) =
      ((π:ℂ)/(2*Real.sin θ))^(1/2:ℂ) * (Real.sin θ : ℂ) := by
    have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
    have hS : ((Real.sin θ : ℝ) : ℂ) = exp (Real.log (Real.sin θ) : ℂ) := by
      rw [← ofReal_exp, Real.exp_log hs]
    rw [show (1:ℂ) - ((Real.cos θ : ℝ) : ℂ)^2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) by
        rw [Real.sin_sq]; push_cast; ring,
      show (π:ℂ)/(2*Real.sin θ) = ((π/(2*Real.sin θ) : ℝ) : ℂ) by push_cast; ring,
      show (2:ℂ)^(-1/2:ℂ) = ((2:ℝ):ℂ)^(-1/2:ℂ) by norm_num,
      Complex.ofReal_cpow_eq_exp two_pos, Complex.ofReal_cpow_eq_exp (by positivity),
          Complex.ofReal_cpow_eq_exp (by positivity),
      hpi, hS, Real.log_pow, Real.log_div Real.pi_pos.ne' (by positivity),
          Real.log_mul two_ne_zero hs.ne']
    simp only [← exp_add]; congr 1; push_cast; ring
  have alg : ∀ (pi Q R s sp T n x F2 cB sB sA cA C : ℂ), s ≠ 0 → sp ≠ 0 → n ≠ 0 →
      n * x * s * F2 = sB → -(sA * cB) + cA * sB = C → Q * R * sp = T * s → pi = sp^2 →
      -pi/2 * sA * (Q * (2/n) * R * (cB / s / sp)) + pi/2 * cA * (Q * 1 * x * R * (F2 / (sp/2))) =
          T * C / n := by
    intro pi Q R s sp T n x F2 cB sB sA cA C hs hsp hn h1 h2 h3 h4
    subst h4
    field_simp
    linear_combination (sp * Q * R) * h2 + (cA * sp * Q * R) * h1 + (C) * h3
  rw [show (1:ℂ)/b = 2/(ν + 1/2) by rw [hb]; field_simp]
  exact alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsC hsp hn hF2 htrig hT hpi2

/-- DLMF 14.5.15: for `ξ > 0`, `P^{1/2}_ν(cosh ξ) = (2/(π sinh ξ))^{1/2} cosh((ν+1/2)ξ)`. -/
@[dlmf 14.5.E15]
theorem associatedP_one_half_cosh (ν : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    associatedP ν (1/2) (Real.cosh ξ)=(2/(π*Real.sinh ξ):ℂ)^(1/2:ℂ)*cosh ((ν+1/2)*ξ) := by
  set s := ξ/2 with hsdef
  set S := Real.sinh s
  set C := Real.cosh s
  have hs0 : 0 < s := by positivity
  have hS0 : 0 < S := Real.sinh_pos_iff.2 hs0
  have hC0 : 0 < C := Real.cosh_pos _
  have hcs : C^2 = 1 + S^2 := by rw [Real.cosh_sq]; ring
  have hξ2 : ξ = 2*s := by rw [hsdef]; ring
  have hcosh : Real.cosh ξ = 1 + 2*S^2 := by
    rw [hξ2, Real.cosh_two_mul, Real.cosh_sq]; ring
  have hsinh : Real.sinh ξ = 2*S*C := by rw [hξ2, Real.sinh_two_mul]
  have htanh : Real.tanh s = S / C := Real.tanh_eq_sinh_div_cosh _
  have hTlt : S / C < 1 := by
    rw [div_lt_one hC0]; nlinarith
  have hm : ‖((S/C : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hTlt
  have hz : ((1:ℂ) - (Real.cosh ξ:ℝ))/2 = ((-S^2 : ℝ) : ℂ) := by rw [hcosh]; push_cast; ring
  have hcut : (((-S^2 : ℝ) : ℂ)) ∈ cutPlane := by
    rw [mem_cutPlane]; exact Or.inl (by simp only [sub_re, one_re, ofReal_re]; nlinarith)
  have hq : (((-S^2 : ℝ) : ℂ)) / ((((-S^2 : ℝ) : ℂ)) - 1) = ((S/C : ℝ) : ℂ)^2 := by
    have h1 : (1 + (S:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 1 + S^2).ne'
    have h2 : (-(S:ℂ)^2 - 1) ≠ 0 := by
      intro h; apply h1; linear_combination -h
    have hC2 : (C:ℂ)^2 = 1 + (S:ℂ)^2 := by exact_mod_cast hcs
    have hCne : (C:ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
    push_cast; rw [div_pow, hC2]; field_simp; ring
  have hnorm : ‖((S/C : ℝ) : ℂ)^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hm two_ne_zero
  have hc : ∀ k : ℕ, (1 - 1/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [associatedP, hz, regularizedGaussHypergeometric_pfaff _ _ _ hcut, hq,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hnorm,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc,
    ordinaryHypergeometric_symm, show (1 - 1/2 : ℂ) - -ν = ν + 1/2 by ring,
    show ν + 1 = (ν + 1/2) + 1/2 by ring, show (1 - 1/2 : ℂ) = 1/2 by norm_num, even_binomial _ hm,
    Complex.Gamma_one_half_eq_sqrt]
  have hp : (Real.cosh ξ : ℂ) + 1 = ((2*C^2 : ℝ) : ℂ) := by rw [hcosh, hcs]; push_cast; ring
  have hm1 : (Real.cosh ξ : ℂ) - 1 = ((2*S^2 : ℝ) : ℂ) := by rw [hcosh]; push_cast; ring
  have h1 : (1:ℂ) - ((-S^2:ℝ):ℂ) = ((C^2:ℝ):ℂ) := by rw [hcs]; push_cast; ring
  have hTp : (1:ℂ) + ((S/C:ℝ):ℂ) = ((Real.exp s / C : ℝ) : ℂ) := by
    have hCne : (C:ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
    rw [← Real.cosh_add_sinh]; change _ = (((C + S)/C : ℝ):ℂ); push_cast; field_simp
  have hTm : (1:ℂ) - ((S/C:ℝ):ℂ) = ((Real.exp (-s) / C : ℝ) : ℂ) := by
    have hCne : (C:ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
    rw [← Real.cosh_sub_sinh]; change _ = (((C - S)/C : ℝ):ℂ); push_cast; field_simp
  have hR : (2:ℂ)/(π*Real.sinh ξ) = ((1/(π*S*C) : ℝ) : ℂ) := by
    rw [hsinh]; push_cast; field_simp
  have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
  rw [hp, hm1, h1, hTp, hTm, hR, hpi, ← ofReal_log (by positivity), ← ofReal_log (by positivity),
    Complex.ofReal_cpow_eq_exp (by positivity), Complex.ofReal_cpow_eq_exp (by positivity),
    Complex.ofReal_cpow_eq_exp (by positivity), Complex.ofReal_cpow_eq_exp (by positivity),
    Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div (Real.exp_pos _).ne' hC0.ne',
        Real.log_div (Real.exp_pos _).ne' hC0.ne',
    Real.log_exp, Real.log_exp, one_div (π*S*C), Real.log_inv,
    Real.log_mul (by positivity) hC0.ne', Real.log_mul Real.pi_pos.ne' hS0.ne', Complex.cosh, hξ2]
  have key : ∀ x y z u v w : ℂ, x + y + z = u + v + w →
      exp x * exp y * exp z = exp u * exp v * exp w := by
    intro x y z u v w h; rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, h]
  set Ea := cexp (1 / 2 / 2 *
      (((Real.log 2 + ((2:ℕ):ℝ) * Real.log C : ℝ) : ℂ) -
      ((Real.log 2 + ((2:ℕ):ℝ) * Real.log S : ℝ) : ℂ)))
  set Eb := cexp (((((2:ℕ):ℝ) * Real.log C : ℝ) : ℂ) * -(ν + 1 / 2 + 1 / 2))
  set Ec := cexp (((s - Real.log C : ℝ) : ℂ) * (-2 * (ν + 1 / 2)))
  set Ed := cexp (((-s - Real.log C : ℝ) : ℂ) * (-2 * (ν + 1 / 2)))
  set Ee := cexp ((Real.log π : ℂ) / 2)
  set Ef := cexp (((-(Real.log π + Real.log S + Real.log C)) : ℝ) * (1 / 2 : ℂ))
  set Eg := cexp ((ν + 1 / 2) * ((2 * s : ℝ) : ℂ))
  set Eh := cexp (-((ν + 1 / 2) * ((2 * s : ℝ) : ℂ)))
  have k1 : Ea * Eb * Ec = Ef * Eh * Ee := key _ _ _ _ _ _ (by push_cast; ring)
  have k2 : Ea * Eb * Ed = Ef * Eg * Ee := key _ _ _ _ _ _ (by push_cast; ring)
  have hEe : Ee ≠ 0 := exp_ne_zero _
  rw [show Ea * (Eb * ((Ec + Ed)/2/Ee)) = (Ea*Eb*Ec + Ea*Eb*Ed)/(2*Ee) by ring, k1, k2,
    div_eq_iff (mul_ne_zero two_ne_zero hEe)]
  ring

/-- DLMF 14.5.16: for `ξ > 0`, `P^{-1/2}_ν(cosh ξ) = (2/(π sinh ξ))^{1/2} sinh((ν+1/2)ξ)/(ν+1/2)`,
with the limiting value `(2/(π sinh ξ))^{1/2} ξ` at `ν = -1/2`. -/
@[dlmf 14.5.E16]
theorem associatedP_neg_one_half_cosh (ν : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    associatedP ν (-1/2) (Real.cosh ξ)=if ν=-1/2 then (2/(π*Real.sinh ξ):ℂ)^(1/2:ℂ)*ξ else
        (2/(π*Real.sinh ξ):ℂ)^(1/2:ℂ)*sinh ((ν+1/2)*ξ)/(ν+1/2) := by
  set s := ξ/2 with hsdef
  set S := Real.sinh s
  set C := Real.cosh s
  have hs0 : 0 < s := by positivity
  have hS0 : 0 < S := Real.sinh_pos_iff.2 hs0
  have hC0 : 0 < C := Real.cosh_pos _
  have hcs : C^2 = 1 + S^2 := by rw [Real.cosh_sq]; ring
  have hξ2 : ξ = 2*s := by rw [hsdef]; ring
  have hcosh : Real.cosh ξ = 1 + 2*S^2 := by
    rw [hξ2, Real.cosh_two_mul, Real.cosh_sq]; ring
  have hsinh : Real.sinh ξ = 2*S*C := by rw [hξ2, Real.sinh_two_mul]
  have htanh : Real.tanh s = S / C := Real.tanh_eq_sinh_div_cosh _
  have hTlt : S / C < 1 := by
    rw [div_lt_one hC0]; nlinarith
  have hm : ‖((S/C : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hTlt
  have hz : ((1:ℂ) - (Real.cosh ξ:ℝ))/2 = ((-S^2 : ℝ) : ℂ) := by rw [hcosh]; push_cast; ring
  have hcut : (((-S^2 : ℝ) : ℂ)) ∈ cutPlane := by
    rw [mem_cutPlane]; exact Or.inl (by simp only [sub_re, one_re, ofReal_re]; nlinarith)
  have hq : (((-S^2 : ℝ) : ℂ)) / ((((-S^2 : ℝ) : ℂ)) - 1) = ((S/C : ℝ) : ℂ)^2 := by
    have h1 : (1 + (S:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 1 + S^2).ne'
    have h2 : (-(S:ℂ)^2 - 1) ≠ 0 := by
      intro h; apply h1; linear_combination -h
    have hC2 : (C:ℂ)^2 = 1 + (S:ℂ)^2 := by exact_mod_cast hcs
    have hCne : (C:ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
    push_cast; rw [div_pow, hC2]; field_simp; ring
  have hnorm : ‖((S/C : ℝ) : ℂ)^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hm two_ne_zero
  have hc : ∀ k : ℕ, (1 - -1/2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [associatedP, hz, regularizedGaussHypergeometric_pfaff _ _ _ hcut, hq,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hnorm,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc,
    show (1 - -1/2 : ℂ) - -ν = (ν + 1) + 1/2 by ring, show (1 - -1/2 : ℂ) = 3/2 by norm_num,
    Gamma_three_halves_eq_sqrt_pi_div_two]
  have hp : (Real.cosh ξ : ℂ) + 1 = ((2*C^2 : ℝ) : ℂ) := by rw [hcosh, hcs]; push_cast; ring
  have hm1 : (Real.cosh ξ : ℂ) - 1 = ((2*S^2 : ℝ) : ℂ) := by rw [hcosh]; push_cast; ring
  have h1 : (1:ℂ) - ((-S^2:ℝ):ℂ) = ((C^2:ℝ):ℂ) := by rw [hcs]; push_cast; ring
  have hCne : (C:ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
  have hTp : (1:ℂ) + ((S/C:ℝ):ℂ) = ((Real.exp s / C : ℝ) : ℂ) := by
    rw [← Real.cosh_add_sinh]; change _ = (((C + S)/C : ℝ):ℂ); push_cast; field_simp
  have hTm : (1:ℂ) - ((S/C:ℝ):ℂ) = ((Real.exp (-s) / C : ℝ) : ℂ) := by
    rw [← Real.cosh_sub_sinh]; change _ = (((C - S)/C : ℝ):ℂ); push_cast; field_simp
  have hR : (2:ℂ)/(π*Real.sinh ξ) = ((1/(π*S*C) : ℝ) : ℂ) := by
    rw [hsinh]; push_cast; field_simp
  have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
  have hT : ((S/C:ℝ):ℂ) = exp ((Real.log S - Real.log C : ℝ) : ℂ) := by
    rw [← ofReal_exp, ← Real.log_div hS0.ne' hC0.ne', Real.exp_log (by positivity)]
  have key : ∀ x y z t u v w : ℂ, x + y + z - t = u + v + w →
      exp x * exp y * exp z / exp t = exp u * exp v * exp w := by
    intro x y z t u v w h; rw [← exp_add, ← exp_add, ← exp_sub, ← exp_add, ← exp_add, h]
  rw [hp, hm1, h1, hR, hpi, ← ofReal_log (by positivity), ← ofReal_log (by positivity),
    Complex.ofReal_cpow_eq_exp (by positivity), Complex.ofReal_cpow_eq_exp (by positivity),
    Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity),
    Real.log_pow, Real.log_pow, one_div (π*S*C), Real.log_inv,
    Real.log_mul (by positivity) hC0.ne', Real.log_mul Real.pi_pos.ne' hS0.ne']
  have hEe : cexp ((Real.log π : ℂ)/2) ≠ 0 := exp_ne_zero _
  split_ifs with hν
  · subst hν
    have hL := log_ratio hm
    rw [hTp, hTm, ← ofReal_div, div_div_div_cancel_right₀ hC0.ne', ← Real.exp_sub,
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp] at hL
    rw [show (-1/2:ℂ) + 1 = 1/2 by norm_num, show (1/2:ℂ) + 1/2 = 1 by norm_num]
    have hF : ₂F₁ (1/2:ℂ) 1 (3/2) (((S/C:ℝ):ℂ)^2) = (s:ℂ) / ((S/C:ℝ):ℂ) := by
      have hTne : ((S/C:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < S/C).ne'
      rw [eq_div_iff hTne]; push_cast at hL ⊢; linear_combination hL/2
    rw [hF, hT, hξ2, show ((2*s:ℝ):ℂ) = 2*(s:ℂ) by push_cast; ring]
    have alg : ∀ a b t e f s : ℂ, t ≠ 0 → e ≠ 0 → a*b = f*t*e → a*(b*(s/t/(e/2))) = f*(2*s) := by
      intro a b t e f s ht he h; field_simp; linear_combination s*h
    refine alg _ _ _ _ _ _ (exp_ne_zero _) (exp_ne_zero _) ?_
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  · have hn : ν + 1/2 ≠ 0 := by intro h; apply hν; linear_combination h
    have hO := odd_binomial (ν+1) hm
    rw [hTp, hTm, Complex.ofReal_cpow_eq_exp (by positivity),
        Complex.ofReal_cpow_eq_exp (by positivity),
      Real.log_div (Real.exp_pos _).ne' hC0.ne', Real.log_div (Real.exp_pos _).ne' hC0.ne',
      Real.log_exp, Real.log_exp] at hO
    have alg : ∀ a b e f F P M g h k T n : ℂ, n ≠ 0 → e ≠ 0 → T ≠ 0 → k = -4*n → k*T*F = P - M →
        a*b*P = f*h*T*e → a*b*M = f*g*T*e → a*(b*(F/(e/2))) = f*((g - h)/2)/n := by
      intro a b e f F P M g h k T n hn he hT hk hF h1 h2
      subst hk
      have hF' : F = (P - M)/(-4*n*T) := by
        rw [eq_div_iff (by simp [hn, hT])]; linear_combination hF
      rw [hF']
      field_simp
      linear_combination (-4) * h1 + 4 * h2
    rw [Complex.sinh]
    refine alg _ _ _ _ _ _ _ _ _ _ _ _ hn hEe (by rw [hT]; exact exp_ne_zero _) (by ring) hO ?_ ?_
    · rw [hT, hξ2]; simp only [← exp_add]; congr 1; push_cast; ring
    · rw [hT, hξ2]; simp only [← exp_add]; congr 1; push_cast; ring

/-- DLMF 14.5.17 (order `+1/2`): for `ξ > 0`, `𝑸^{1/2}_ν(cosh ξ) = (π/(2 sinh ξ))^{1/2}
e^{-(ν+1/2)ξ}/Γ(ν+3/2)`. -/
@[dlmf 14.5.E17]
theorem olverQ_one_half_cosh (ν : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    olverQ ν (1/2) (Real.cosh ξ)=(π/(2*Real.sinh ξ):ℂ)^(1/2:ℂ)*exp (-(ν+1/2)*ξ)/Gamma (ν+3/2) := by
  set Z := Real.cosh ξ
  set Sh := Real.sinh ξ
  have hZ1 : 1 < Z := Real.one_lt_cosh.2 hξ.ne'
  have hZ0 : 0 < Z := by linarith
  have hS0 : 0 < Sh := Real.sinh_pos_iff.2 hξ
  have hZS : Z^2 = 1 + Sh^2 := by rw [Real.cosh_sq]; ring
  have hSZ : Sh < Z := by nlinarith
  have hw : ‖(1:ℂ)/(Z:ℂ)^2‖ < 1 := by
    rw [show (1:ℂ)/(Z:ℂ)^2 = ((1/Z^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]; nlinarith
  rw [olverQ, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
    show (ν + 1/2 + 2)/2 = (ν+3/2)/2 + 1/2 by ring, show (ν + 1/2 + 1)/2 = (ν+3/2)/2 by ring]
  by_cases hc : ∀ k : ℕ, ν + 3/2 ≠ -(k:ℂ)
  · have hq := quadratic_binomial_derivative (a := (ν+3/2)/2)
      (by rw [show 2*((ν+3/2)/2) = ν+3/2 by ring]; exact hc) hw
    rw [show 2*((ν+3/2)/2) = ν+3/2 by ring] at hq
    rw [regularizedGaussHypergeometricFun_eq_div_Gamma hc, ordinaryHypergeometric_symm, hq]
    have hZne : (Z:ℂ) ≠ 0 := by exact_mod_cast hZ0.ne'
    have h1w : (1:ℂ) - 1/(Z:ℂ)^2 = (((Sh/Z)^2 : ℝ) : ℂ) := by
      have : ((Z:ℂ))^2 = 1 + (Sh:ℂ)^2 := by exact_mod_cast hZS
      push_cast; field_simp; linear_combination this
    have hSZ0 : 0 < Sh/Z := by positivity
    have hsq : (1 - 1/(Z:ℂ)^2)^(1/2:ℂ) = ((Sh/Z : ℝ) : ℂ) := by
      rw [h1w, Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow,
        show (((2:ℕ) * Real.log (Sh/Z) : ℝ) : ℂ) * (1/2) = (Real.log (Sh/Z) : ℂ) by push_cast; ring,
        ← ofReal_exp, Real.exp_log hSZ0]
    have hsqm : (1 - 1/(Z:ℂ)^2)^(-(1/2):ℂ) = exp (-((Real.log Sh - Real.log Z : ℝ) : ℂ)) := by
      rw [h1w, Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow,
          Real.log_div hS0.ne' hZ0.ne']
      congr 1; push_cast; ring
    have hhalf : (1 + ((Sh/Z : ℝ) : ℂ))/2 = ((Real.exp ξ / (2*Z) : ℝ) : ℂ) := by
      rw [← Real.cosh_add_sinh]; change _ = (((Z + Sh)/(2*Z) : ℝ):ℂ); push_cast; field_simp
    have hBP : legendreBranchPower (1/2) (Z:ℂ) = exp ((1/2)/2 * (2 * (Real.log Sh : ℂ))) := by
      rw [legendreBranchPower, show (Z:ℂ) - 1 = ((Z - 1 : ℝ) : ℂ) by push_cast; ring,
        show (Z:ℂ) + 1 = ((Z + 1 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_log (by linarith), ← ofReal_log (by linarith), ← ofReal_add,
        ← Real.log_mul (by linarith) (by linarith),
        show (Z - 1)*(Z + 1) = Sh^2 by nlinarith [hZS], Real.log_pow]
      push_cast; ring_nf
    have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
    rw [hsq, hsqm, hhalf, hBP, hpi,
        Complex.ofReal_cpow_eq_exp (q := Real.exp ξ / (2*Z)) (by positivity),
      show (2:ℂ)^(ν+1) = ((2:ℝ):ℂ)^(ν+1) by norm_num, Complex.ofReal_cpow_eq_exp two_pos,
                                              Complex.ofReal_cpow_eq_exp hZ0,
      show ((π:ℝ):ℂ) / (2 * (Sh:ℂ)) = ((π / (2*Sh) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow_eq_exp (q := π / (2*Sh)) (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by positivity),
          Real.log_mul two_ne_zero hZ0.ne', Real.log_exp,
      Real.log_div Real.pi_pos.ne' (by positivity), Real.log_mul two_ne_zero hS0.ne']
    have alg : ∀ e1 e2 e3 e4 e5 e6 e7 e8 G : ℂ, e3 ≠ 0 → e4 ≠ 0 →
        e1*e2*e5*e6 = e7*e8*e3*e4 → e1*e2/(e3*e4)*(e5*e6/G) = e7*e8/G := by
      intro e1 e2 e3 e4 e5 e6 e7 e8 G h3 h4 h
      by_cases hG : G = 0
      · simp [hG]
      field_simp; linear_combination h
    refine alg _ _ _ _ _ _ _ _ _ (exp_ne_zero _) (exp_ne_zero _) ?_
    simp only [← exp_add]; congr 1; push_cast; ring
  · push Not at hc
    obtain ⟨n, hn⟩ := hc
    have hG : Gamma (ν + 3/2) = 0 := by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n
    rw [hG, div_zero, ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _
        hw, hn,
      regularizedGaussHypergeometric_neg_nat _ _ _ (mem_cutPlane_of_norm_lt_one hw)]
    have hν : ν = -(n:ℂ) - 3/2 := by linear_combination hn
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : -(n:ℂ)/2 = -(j:ℂ) := by rw [hj]; push_cast; ring
      rw [this, pochhammer_neg_nat_eq_zero (by omega : j < n + 1)]; simp
    · have : -(n:ℂ)/2 + 1/2 = -(j:ℂ) := by rw [hj]; push_cast; ring
      rw [this, pochhammer_neg_nat_eq_zero (by omega : j < n + 1)]; simp

/-- DLMF 14.5.17 (order `-1/2`): for `ξ > 0`, `𝑸^{-1/2}_ν(cosh ξ) = (π/(2 sinh ξ))^{1/2}
e^{-(ν+1/2)ξ}/Γ(ν+3/2)`. -/
@[dlmf 14.5.E17]
theorem olverQ_neg_one_half_cosh (ν : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    olverQ ν (-1/2) (Real.cosh ξ)=(π/(2*Real.sinh ξ):ℂ)^(1/2:ℂ)*exp (-(ν+1/2)*ξ)/Gamma (ν+3/2) := by
  set Z := Real.cosh ξ
  set Sh := Real.sinh ξ
  have hZ1 : 1 < Z := Real.one_lt_cosh.2 hξ.ne'
  have hZ0 : 0 < Z := by linarith
  have hS0 : 0 < Sh := Real.sinh_pos_iff.2 hξ
  have hZS : Z^2 = 1 + Sh^2 := by rw [Real.cosh_sq]; ring
  have hSZ : Sh < Z := by nlinarith
  have hw : ‖(1:ℂ)/(Z:ℂ)^2‖ < 1 := by
    rw [show (1:ℂ)/(Z:ℂ)^2 = ((1/Z^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]; nlinarith
  rw [olverQ, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
    show (ν + -1/2 + 2)/2 = (ν+1/2)/2 + 1/2 by ring, show (ν + -1/2 + 1)/2 = (ν+1/2)/2 by ring]
  by_cases hc : ∀ k : ℕ, ν + 3/2 ≠ -(k:ℂ)
  · have hq := quadratic_binomial (a := (ν+1/2)/2)
      (by rw [show 1 + 2*((ν+1/2)/2) = ν+3/2 by ring]; exact hc) hw
    rw [show 1 + 2*((ν+1/2)/2) = ν+3/2 by ring] at hq
    rw [regularizedGaussHypergeometricFun_eq_div_Gamma hc, ordinaryHypergeometric_symm, hq]
    have hZne : (Z:ℂ) ≠ 0 := by exact_mod_cast hZ0.ne'
    have h1w : (1:ℂ) - 1/(Z:ℂ)^2 = (((Sh/Z)^2 : ℝ) : ℂ) := by
      have : ((Z:ℂ))^2 = 1 + (Sh:ℂ)^2 := by exact_mod_cast hZS
      push_cast; field_simp; linear_combination this
    have hSZ0 : 0 < Sh/Z := by positivity
    have hsq : (1 - 1/(Z:ℂ)^2)^(1/2:ℂ) = ((Sh/Z : ℝ) : ℂ) := by
      rw [h1w, Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow,
        show (((2:ℕ) * Real.log (Sh/Z) : ℝ) : ℂ) * (1/2) = (Real.log (Sh/Z) : ℂ) by push_cast; ring,
        ← ofReal_exp, Real.exp_log hSZ0]
    have hsqm : (1 - 1/(Z:ℂ)^2)^(-(1/2):ℂ) = exp (-((Real.log Sh - Real.log Z : ℝ) : ℂ)) := by
      rw [h1w, Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow,
          Real.log_div hS0.ne' hZ0.ne']
      congr 1; push_cast; ring
    have hhalf : (1 + ((Sh/Z : ℝ) : ℂ))/2 = ((Real.exp ξ / (2*Z) : ℝ) : ℂ) := by
      rw [← Real.cosh_add_sinh]; change _ = (((Z + Sh)/(2*Z) : ℝ):ℂ); push_cast; field_simp
    have hBP : legendreBranchPower (-1/2) (Z:ℂ) = exp ((-1/2)/2 * (2 * (Real.log Sh : ℂ))) := by
      rw [legendreBranchPower, show (Z:ℂ) - 1 = ((Z - 1 : ℝ) : ℂ) by push_cast; ring,
        show (Z:ℂ) + 1 = ((Z + 1 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_log (by linarith), ← ofReal_log (by linarith), ← ofReal_add,
        ← Real.log_mul (by linarith) (by linarith),
        show (Z - 1)*(Z + 1) = Sh^2 by nlinarith [hZS], Real.log_pow]
      push_cast; ring_nf
    have hpi : ((Real.sqrt π : ℝ) : ℂ) = exp ((Real.log π : ℂ)/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, ofReal_exp]; push_cast; ring_nf
    rw [hsq, hhalf, hBP, hpi, Complex.ofReal_cpow_eq_exp (q := Real.exp ξ / (2*Z)) (by positivity),
      show (2:ℂ)^(ν+1) = ((2:ℝ):ℂ)^(ν+1) by norm_num, Complex.ofReal_cpow_eq_exp two_pos,
                                              Complex.ofReal_cpow_eq_exp hZ0,
      show ((π:ℝ):ℂ) / (2 * (Sh:ℂ)) = ((π / (2*Sh) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow_eq_exp (q := π / (2*Sh)) (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by positivity),
          Real.log_mul two_ne_zero hZ0.ne', Real.log_exp,
      Real.log_div Real.pi_pos.ne' (by positivity), Real.log_mul two_ne_zero hS0.ne']
    have alg : ∀ e1 e2 e3 e4 e6 e7 e8 G : ℂ, e3 ≠ 0 → e4 ≠ 0 →
        e1*e2*e6 = e7*e8*e3*e4 → e1*e2/(e3*e4)*(e6/G) = e7*e8/G := by
      intro e1 e2 e3 e4 e6 e7 e8 G h3 h4 h
      by_cases hG : G = 0
      · simp [hG]
      field_simp; linear_combination h
    refine alg _ _ _ _ _ _ _ _ (exp_ne_zero _) (exp_ne_zero _) ?_
    simp only [← exp_add]; congr 1; push_cast; ring
  · push Not at hc
    obtain ⟨n, hn⟩ := hc
    have hG : Gamma (ν + 3/2) = 0 := by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n
    rw [hG, div_zero, ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _
        hw, hn,
      regularizedGaussHypergeometric_neg_nat _ _ _ (mem_cutPlane_of_norm_lt_one hw)]
    have hν : ν = -(n:ℂ) - 3/2 := by linear_combination hn
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : (ν + 1/2)/2 + 1/2 = -(j:ℂ) := by rw [hν, hj]; push_cast; ring
      rw [this, pochhammer_neg_nat_eq_zero (by omega : j < n + 1)]; simp
    · have : (ν + 1/2)/2 = -((j+1:ℕ):ℂ) := by rw [hν, hj]; push_cast; ring
      rw [this, pochhammer_neg_nat_eq_zero (by omega : j + 1 < n + 1)]; simp

end DLMF.Legendre
