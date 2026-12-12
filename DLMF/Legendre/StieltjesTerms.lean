/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.QuadraticConnections
import DLMF.Legendre.IntegerTheory
import DLMFMathlib.Analysis.Complex.PowerTaylorBounds
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Legendre.Associated.QuadraticFerrers
import DLMF.Hypergeometric.Continuation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import DLMF.Legendre.Basic.Functions
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Terms of the Stieltjes expansion

The terms of the Stieltjes expansion of Legendre polynomials, and the hypergeometric kernel
behind it. The complementary quadratic connection (DLMF 15.8.26) and Pfaff's transformation
(DLMF 15.8.1) identify the two hypergeometric factors with the even and odd Ferrers solutions of
DLMF 14.3.11. Principal logarithms determine the oscillatory phases. Real analytic continuation
gives the identity on the whole interior angular interval. Reciprocal Gamma identities retain
both even and odd degrees without canceling a pole.

## Main definitions

* `legendreStieltjesTerm`: the complete Stieltjes summand, including the Gamma prefactor
  (Temme §6.8.4).

## Main results

* `LegendreStieltjes.hypergeometricKernel_eq_ferrersP`: the hypergeometric kernel equals
  `𝖯_n(cos θ)` on the whole interval `0 < θ < π`.
-/

public noncomputable section
open Complex Filter Set Finset MeasureTheory DLMF.Hypergeometric DLMF.OrthogonalPolynomials
open scoped Real Topology ComplexConjugate
namespace DLMF.Legendre

/-- The complete Stieltjes summand, including the Gamma prefactor,
Temme §6.8.4, pp. 158–160. -/
@[expose]
def legendreStieltjesTerm (n : ℕ) (θ : ℝ) (k : ℕ) : ℂ :=
  Real.sqrt (2 / (Real.pi * Real.sin θ)) *
    (Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2)) *
    pochhammer (1 / 2) k ^ 2 /
    (k.factorial * pochhammer (n + 3 / 2) k * (2 * Real.sin θ : ℂ) ^ k) *
    Real.cos (((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2)

/-- The full Stieltjes summand formula, Temme §6.8.4. -/
theorem legendreStieltjesTerm_def (n : ℕ) (θ : ℝ) (k : ℕ) :
    legendreStieltjesTerm n θ k =
      Real.sqrt (2 / (Real.pi * Real.sin θ)) *
        (Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2)) * pochhammer (1 / 2) k ^ 2 /
        (k.factorial * pochhammer (n + 3 / 2) k * (2 * Real.sin θ : ℂ) ^ k) *
        Real.cos (((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2) := rfl

namespace LegendreStieltjes

/-- The continued hypergeometric kernel for Legendre's Stieltjes representation.
The complex powers are principal. At real angles strictly between zero and `π`, its
amplitude is the positive square root of `2/(π*sin θ)`, multiplied by `Γ(n+1)/2`. -/
@[expose] def hypergeometricKernel (n : ℕ) (θ : ℂ) : ℂ :=
  ((2 : ℂ) / (Real.pi * Complex.sin θ)) ^ (1 / 2 : ℂ) * Gamma (n + 1) / 2 *
    (exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
          ((1 - I * Complex.cos θ / Complex.sin θ) / 2) +
      exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
          ((1 + I * Complex.cos θ / Complex.sin θ) / 2))

/-- The explicit principal-power formula for the Stieltjes hypergeometric kernel. -/
theorem hypergeometricKernel_def (n : ℕ) (θ : ℂ) :
    hypergeometricKernel n θ =
      ((2 : ℂ) / (Real.pi * Complex.sin θ)) ^ (1 / 2 : ℂ) * Gamma (n + 1) / 2 *
        (exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
            regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
              ((1 - I * Complex.cos θ / Complex.sin θ) / 2) +
          exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
            regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
              ((1 + I * Complex.cos θ / Complex.sin θ) / 2)) := rfl

/-- The two complementary Stieltjes arguments have opposite principal logarithmic phases
for every real angle strictly between zero and `π`. -/
private theorem log_one_sub_cotangent_arguments {θ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < Real.pi) :
    log (1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
        -(Real.log (2 * Real.sin θ) : ℂ) + ((Real.pi : ℂ) / 2 - θ) * I ∧
      log (1 - (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
        -(Real.log (2 * Real.sin θ) : ℂ) - ((Real.pi : ℂ) / 2 - θ) * I := by
  have hArgumentExponential {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2 =
        ((1 / (2 * Real.sin θ) : ℝ) : ℂ) * exp (((Real.pi : ℂ) / 2 - θ) * I) := by
    have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
    rw [exp_mul_I, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two,
      ← ofReal_cos, ← ofReal_sin]
    norm_num only [ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
    have hsC : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
    field_simp [hsC]
    ring
  have hArgumentLog {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      log (1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
        -(Real.log (2 * Real.sin θ) : ℂ) + ((Real.pi : ℂ) / 2 - θ) * I := by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
    rw [hArgumentExponential hθ hθπ, log_ofReal_mul (by positivity) (exp_ne_zero _),
      Real.log_div one_ne_zero (by positivity : (2 : ℝ) * Real.sin θ ≠ 0), Real.log_one,
      zero_sub, ofReal_neg, log_exp]
    · simp only [mul_im, sub_re, div_ofNat_re, ofReal_re, I_im, I_re, mul_one,
        mul_zero, add_zero]
      linarith [Real.pi_pos]
    · simp only [mul_im, sub_re, div_ofNat_re, ofReal_re, I_im, I_re, mul_one,
        mul_zero, add_zero]
      linarith [Real.pi_pos]
  have hArgumentLogConjugate {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      log (1 - (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
        -(Real.log (2 * Real.sin θ) : ℂ) - ((Real.pi : ℂ) / 2 - θ) * I := by
    have hc : conj (1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
        1 - (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2 := by
      simp only [map_sub, map_div₀, map_one, map_ofNat, map_mul, conj_I, conj_ofReal]
      ring
    have ha : (1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2).arg ≠ Real.pi := by
      apply slitPlane_arg_ne_pi
      left
      norm_num [div_re, mul_re]
    rw [← hc, log_conj _ ha, hArgumentLog hθ hθπ]
    simp only [map_add, map_neg, map_mul, map_sub, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring
  exact ⟨hArgumentLog hθ hθπ, hArgumentLogConjugate hθ hθπ⟩

set_option maxHeartbeats 2000000 in
/-- Combining the phase with the principal cotangent power. -/
private theorem phase_mul_cpow_eq (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        (1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ ((n : ℂ) + 1 / 2) =
      ((2 * Real.sin θ : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)) *
        exp ((n : ℂ) * Real.pi * I / 2) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hb : 1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2 ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    norm_num [div_re, mul_re]
  rw [cpow_def_of_ne_zero hb, (log_one_sub_cotangent_arguments hθ hθπ).1,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
    ← ofReal_log (by positivity : 0 ≤ 2 * Real.sin θ), ← exp_add, ← exp_add]
  congr 1
  ring

/-- The opposite phase and principal cotangent power. -/
private theorem conjugate_phase_mul_cpow_eq (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        (1 - (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ ((n : ℂ) + 1 / 2) =
      ((2 * Real.sin θ : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)) *
        exp (-(n : ℂ) * Real.pi * I / 2) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hb : 1 - (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2 ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    norm_num [div_re, mul_re]
  rw [cpow_def_of_ne_zero hb, (log_one_sub_cotangent_arguments hθ hθπ).2,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
    ← ofReal_log (by positivity : 0 ≤ 2 * Real.sin θ), ← exp_add, ← exp_add]
  congr 1
  ring

/-- Normalization of the positive-base powers in the kernel. -/
private theorem mul_cpow_normalization (a b : ℂ) {q : ℝ} (hq : 0 < q) :
    ((2 / (Real.pi * q) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((2 * q : ℝ) : ℂ) ^ (-(a + 1 / 2)) *
        ((1 / q ^ 2 : ℝ) : ℂ) ^ (-((a + 1 + b) / 2)) =
      (2 : ℂ) ^ (-a) / (Real.sqrt Real.pi : ℂ) * (q : ℂ) ^ b := by
  have hq0 : q ≠ 0 := hq.ne'
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq0
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    norm_num only [ofReal_div, ofReal_one, ofReal_ofNat]
  have hl1 : Real.log (2 / (Real.pi * q)) = Real.log 2 - (Real.log Real.pi + Real.log q) := by
    rw [Real.log_div (by norm_num) (mul_ne_zero hπ hq0), Real.log_mul hπ hq0]
  have hl2 : Real.log (2 * q) = Real.log 2 + Real.log q := Real.log_mul (by norm_num) hq0
  have hl3 : Real.log (1 / q ^ 2) = -2 * Real.log q := by
    rw [Real.log_div one_ne_zero hq2, Real.log_one, Real.log_pow]
    ring
  rw [hsqrt]
  conv_rhs => rw [div_eq_mul_inv, ← cpow_neg]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero hπ hq0))),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hq0)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hq2)),
    cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hπ), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq0)]
  have hlog2 : log (2 : ℂ) = (Real.log 2 : ℂ) := by
    simpa only [ofReal_ofNat] using
      (ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [← ofReal_log (by positivity : 0 ≤ 2 / (Real.pi * q)),
    ← ofReal_log (by positivity : 0 ≤ 2 * q),
    ← ofReal_log (by positivity : 0 ≤ 1 / q ^ 2),
    ← ofReal_log Real.pi_pos.le, ← ofReal_log hq.le, hlog2]
  simp only [hl1, hl2, hl3, ofReal_sub, ofReal_add, ofReal_mul, ofReal_neg, ofReal_ofNat]
  simp only [← exp_add]
  congr 1
  ring

/-- The Gauss arguments in the quadratic transformation lie in the unit disk. -/
private theorem cotangent_quadratic_arguments_norm_lt_one {u : ℝ} (hu : |u| < 1) :
    ‖(1 - I * (u : ℂ)) / 2‖ < 1 ∧
      ‖(1 - 2 * ((1 - I * (u : ℂ)) / 2)) ^ 2‖ < 1 := by
  have hu2 : u ^ 2 < 1 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hu
    nlinarith
  have hz : ‖(1 - I * (u : ℂ)) / 2‖ ^ 2 = (1 + u ^ 2) / 4 := by
    rw [Complex.sq_norm, normSq_apply]
    norm_num only [div_ofNat_re, div_ofNat_im, sub_re, sub_im, one_re, one_im,
      mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero, zero_add,
      add_zero, one_mul, sub_zero, zero_sub]
    ring
  refine ⟨by nlinarith [norm_nonneg ((1 - I * (u : ℂ)) / 2)], ?_⟩
  rw [show 1 - 2 * ((1 - I * (u : ℂ)) / 2) = I * u by ring,
    mul_pow, I_sq, neg_one_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  exact hu2
/-- The quadratic variable `(1 - 2z)²` of the cotangent argument `z` and its two images. -/
private theorem cotangent_quadratic_identities {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    let z : ℂ := (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2
    (1 - 2 * z) ^ 2 = -((Real.cos θ / Real.sin θ : ℝ) : ℂ) ^ 2 ∧
      1 - (1 - 2 * z) ^ 2 = ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) ∧
      (1 - 2 * z) ^ 2 / ((1 - 2 * z) ^ 2 - 1) = (Real.cos θ : ℂ) ^ 2 := by
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
  have hsC : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  have htrig : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  dsimp only
  have hw : (1 - 2 * ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2)) ^ 2 =
      -((Real.cos θ / Real.sin θ : ℝ) : ℂ) ^ 2 := by
    rw [show 1 - 2 * ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
      I * ((Real.cos θ : ℂ) / Real.sin θ) by ring, mul_pow, I_sq, neg_one_mul, ofReal_div]
  rw [hw]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [ofReal_div, ofReal_one, ofReal_pow, div_pow]
    field_simp [hsC]
    linear_combination htrig
  · rw [ofReal_div, div_pow]
    have hd : -(Real.cos θ : ℂ) ^ 2 / (Real.sin θ : ℂ) ^ 2 - 1 =
        -(1 / (Real.sin θ : ℂ) ^ 2) := by
      field_simp [hsC]
      linear_combination -htrig
    simp only [neg_div] at hd
    rw [hd]
    field_simp [hsC]

/-- The complementary quadratic connection (DLMF 15.8.26) and Pfaff's transformation
(DLMF 15.8.1) at the cotangent argument, in the central region `|cos θ| < sin θ`. -/
private theorem regularizedGaussHGFun_cotangent_quadratic (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < Real.pi)
    (hcentral : |Real.cos θ| < Real.sin θ) :
    let z : ℂ := (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2
    regularizedGaussHGFun (1 / 2) (1 / 2) (n + 3 / 2) z =
      (1 - z) ^ ((n : ℂ) + 1 / 2) * Real.pi *
        (Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
        ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-(((n : ℂ) + 1) / 2)) *
        regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
          ((Real.cos θ : ℂ) ^ 2) -
      (I * (Real.cos θ : ℂ) / Real.sin θ) *
        (1 - z) ^ ((n : ℂ) + 1 / 2) * Real.pi *
        (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
        ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-(((n : ℂ) + 2) / 2)) *
        regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
          ((Real.cos θ : ℂ) ^ 2) := by
  let z : ℂ := (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let w : ℂ := (1 - 2 * z) ^ 2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hu : |Real.cos θ / Real.sin θ| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    exact hcentral
  have hn := cotangent_quadratic_arguments_norm_lt_one hu
  have hz : ‖z‖ < 1 := by simpa only [z, ofReal_div, mul_div_assoc] using hn.1
  have hw : ‖w‖ < 1 := by simpa only [w, z, ofReal_div, mul_div_assoc] using hn.2
  have hmap : w / (w - 1) = (Real.cos θ : ℂ) ^ 2 :=
    (cotangent_quadratic_identities hθ hθπ).2.2
  have hminus : 1 - w = ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) :=
    (cotangent_quadratic_identities hθ hθπ).2.1
  have hmapnorm : ‖w / (w - 1)‖ < 1 := by
    rw [hmap, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hs]
  have hq := regularized_quadratic_connection_complementary (1 / 2) (n + 3 / 2) hz hw
  simp only [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (n : ℂ) + 3 / 2 - 1 = n + 1 / 2 by ring,
    show ((n : ℂ) + 3 / 2 - 1 / 2 + 1) / 2 = (n + 2) / 2 by ring,
    show ((n : ℂ) + 3 / 2 + 1 / 2) / 2 = (n + 2) / 2 by ring,
    show ((n : ℂ) + 3 / 2 - 1 / 2) / 2 = (n + 1) / 2 by ring,
    show ((n : ℂ) + 3 / 2 + 1 / 2 - 1) / 2 = (n + 1) / 2 by ring] at hq
  have hp0 := regularizedGaussHypergeometricFun_pfaff
    (((n : ℂ) + 1) / 2) (((n : ℂ) + 1) / 2) (1 / 2) hw hmapnorm
  rw [hmap, hminus, show (1 / 2 : ℂ) - ((n : ℂ) + 1) / 2 = -(n : ℂ) / 2 by ring,
    regularizedGaussHGFun_symm (((n : ℂ) + 1) / 2) (-(n : ℂ) / 2) (1 / 2)] at hp0
  have hp1 := regularizedGaussHypergeometricFun_pfaff
    (((n : ℂ) + 2) / 2) (((n : ℂ) + 2) / 2) (3 / 2) hw hmapnorm
  rw [hmap, hminus, show (3 / 2 : ℂ) - ((n : ℂ) + 2) / 2 = (1 - (n : ℂ)) / 2 by ring,
    regularizedGaussHGFun_symm (((n : ℂ) + 2) / 2) ((1 - (n : ℂ)) / 2) (3 / 2)] at hp1
  have hhalf : Gamma (1 / 2 : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq_sqrt]
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hodd : Gamma (-1 / 2 : ℂ) * Gamma (3 / 2 : ℂ) = -(Real.pi : ℂ) := by
    have hh := Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at hh
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
    calc
      _ = -Gamma (1 / 2 : ℂ) ^ 2 := by
        linear_combination Gamma (1 / 2 : ℂ) * hh
      _ = _ := by rw [hhalf]
  dsimp only
  rw [hq, hp0, hp1, hhalf, hodd]
  rw [show 1 - 2 * z = I * (Real.cos θ : ℂ) / Real.sin θ by dsimp only [z]; ring]
  ring

/-- The Gamma factor of the even Ferrers solution, by duplication and reflection. -/
private theorem Gamma_even_coefficient (n : ℕ) :
    (Real.sqrt Real.pi : ℂ) * Gamma (n + 1) * (2 : ℂ) ^ (-(n : ℂ)) *
        cos ((n : ℂ) * Real.pi / 2) * (Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 =
      Real.pi * (Gamma ((1 - (n : ℂ)) / 2))⁻¹ *
        (Gamma (((n : ℂ) + 2) / 2))⁻¹ := by
  have hA : Gamma (((n : ℂ) + 1) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [div_ofNat_re, add_re, natCast_re, one_re]
    positivity)
  have hB : Gamma (((n : ℂ) + 2) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [div_ofNat_re, add_re, natCast_re, re_ofNat]
    positivity)
  have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have htwo : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Gamma_add_one_eq_duplication, ← pi_mul_inv_Gamma_mul_inv_Gamma_eq_cos, cpow_neg, cpow_natCast]
  generalize (Gamma ((1 - (n : ℂ)) / 2))⁻¹ = E
  field_simp

/-- The Gamma factor of the odd Ferrers solution, by duplication and reflection. -/
private theorem Gamma_odd_coefficient (n : ℕ) :
    (Real.sqrt Real.pi : ℂ) * Gamma (n + 1) * (2 : ℂ) ^ (-(n : ℂ)) *
        sin ((n : ℂ) * Real.pi / 2) * (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 =
      -Real.pi * (Gamma (-(n : ℂ) / 2))⁻¹ *
        (Gamma (((n : ℂ) + 1) / 2))⁻¹ := by
  have hA : Gamma (((n : ℂ) + 1) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [div_ofNat_re, add_re, natCast_re, one_re]
    positivity)
  have hB : Gamma (((n : ℂ) + 2) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [div_ofNat_re, add_re, natCast_re, re_ofNat]
    positivity)
  have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have htwo : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hr := pi_mul_inv_Gamma_mul_inv_Gamma_eq_neg_sin (n : ℂ)
  have hsin : sin ((n : ℂ) * Real.pi / 2) =
      -Real.pi * (Gamma (-(n : ℂ) / 2))⁻¹ * (Gamma (((n : ℂ) + 2) / 2))⁻¹ := by
    linear_combination hr
  rw [Gamma_add_one_eq_duplication, hsin, cpow_neg, cpow_natCast]
  generalize (Gamma (-(n : ℂ) / 2))⁻¹ = E
  field_simp

/-- The first summand of the kernel after phase and power normalization. -/
private theorem kernel_first_summand (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi)
    (hcentral : |Real.cos θ| < Real.sin θ) :
    ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
      regularizedGaussHGFun (1 / 2) (1 / 2) (n + 3 / 2)
        ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
      (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (-(n : ℂ)) *
        exp ((n : ℂ) * Real.pi * I / 2) *
        ((Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
          regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
            ((Real.cos θ : ℂ) ^ 2) -
          I * (Real.cos θ : ℂ) * (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
            regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
              ((Real.cos θ : ℂ) ^ 2)) := by
  let A : ℂ := ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  let P : ℂ := exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4))
  let E : ℂ := (1 - (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ ((n : ℂ) + 1 / 2)
  let B : ℂ := ((2 * Real.sin θ : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2))
  let T (b : ℂ) : ℂ :=
    ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-(((n : ℂ) + 1 + b) / 2))
  let Q : ℂ := exp ((n : ℂ) * Real.pi * I / 2)
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hphase : P * E = B * Q := phase_mul_cpow_eq n hθ hθπ
  have hp0 : A * B * T 0 = (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) := by
    simpa only [A, B, T, add_zero, cpow_zero, mul_one] using
      mul_cpow_normalization (n : ℂ) 0 hs
  have hp1 : A * B * T 1 =
      (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) * Real.sin θ := by
    simpa only [A, B, T, cpow_one] using mul_cpow_normalization (n : ℂ) 1 hs
  have hS0 : A * P * E * T 0 =
      (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) * Q := by
    calc
      _ = (A * (P * E)) * T 0 := by ring_nf
      _ = (A * B * T 0) * Q := by rw [hphase]; ring_nf
      _ = _ := by rw [hp0]
  have hS1 : A * P * E * T 1 =
      (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) * Real.sin θ * Q := by
    calc
      _ = (A * (P * E)) * T 1 := by ring_nf
      _ = (A * B * T 1) * Q := by rw [hphase]; ring_nf
      _ = _ := by rw [hp1]
  have hqmul : (Real.sin θ : ℂ) * (I * (Real.cos θ : ℂ) / Real.sin θ) =
      I * (Real.cos θ : ℂ) := by
    have hsC : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    rw [← mul_div_assoc, mul_comm (Real.sin θ : ℂ) (I * (Real.cos θ : ℂ)),
      mul_div_cancel_right₀ _ hsC]
  have hroot : (Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    apply (div_eq_iff (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')).mpr
    exact_mod_cast (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [regularizedGaussHGFun_cotangent_quadratic n hθ hθπ hcentral]
  have hT1 : -(((n : ℂ) + 2) / 2) = -(((n : ℂ) + 1 + 1) / 2) := by ring_nf
  rw [hT1]
  calc
    _ = (A * P * E * T 0) * Real.pi * (Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
        regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
          ((Real.cos θ : ℂ) ^ 2) -
      (A * P * E * T 1) * (I * (Real.cos θ : ℂ) / Real.sin θ) * Real.pi *
        (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
          regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
            ((Real.cos θ : ℂ) ^ 2) := by dsimp only [A, P, E, T]; ring_nf
    _ = (Real.pi / (Real.sqrt Real.pi : ℂ)) * (2 : ℂ) ^ (-(n : ℂ)) * Q *
        ((Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
          regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
            ((Real.cos θ : ℂ) ^ 2) -
          ((Real.sin θ : ℂ) * (I * (Real.cos θ : ℂ) / Real.sin θ)) *
            (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
              regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
                ((Real.cos θ : ℂ) ^ 2)) := by rw [hS0, hS1]; ring_nf
    _ = _ := by rw [hqmul, hroot]

/-- The second summand of the kernel, by reflection `θ ↦ π - θ` of the first. -/
private theorem kernel_second_summand (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi)
    (hcentral : |Real.cos θ| < Real.sin θ) :
    ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
      regularizedGaussHGFun (1 / 2) (1 / 2) (n + 3 / 2)
        ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) =
      (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (-(n : ℂ)) *
        exp (-(n : ℂ) * Real.pi * I / 2) *
        ((Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
          regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
            ((Real.cos θ : ℂ) ^ 2) +
          I * (Real.cos θ : ℂ) * (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
            regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
              ((Real.cos θ : ℂ) ^ 2)) := by
  let A : ℂ := ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  let P : ℂ := exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4))
  let E : ℂ := (1 - (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ ((n : ℂ) + 1 / 2)
  let B : ℂ := ((2 * Real.sin θ : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2))
  let T (b : ℂ) : ℂ :=
    ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-(((n : ℂ) + 1 + b) / 2))
  let Q : ℂ := exp (-(n : ℂ) * Real.pi * I / 2)
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hphase : P * E = B * Q := conjugate_phase_mul_cpow_eq n hθ hθπ
  have hp0 : A * B * T 0 = (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) := by
    simpa only [A, B, T, add_zero, cpow_zero, mul_one] using
      mul_cpow_normalization (n : ℂ) 0 hs
  have hp1 : A * B * T 1 =
      (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) * Real.sin θ := by
    simpa only [A, B, T, cpow_one] using mul_cpow_normalization (n : ℂ) 1 hs
  have hS0 : A * P * E * T 0 =
      (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) * Q := by
    calc
      _ = (A * (P * E)) * T 0 := by ring_nf
      _ = (A * B * T 0) * Q := by rw [hphase]; ring_nf
      _ = _ := by rw [hp0]
  have hS1 : A * P * E * T 1 =
      (2 : ℂ) ^ (-(n : ℂ)) / (Real.sqrt Real.pi : ℂ) * Real.sin θ * Q := by
    calc
      _ = (A * (P * E)) * T 1 := by ring_nf
      _ = (A * B * T 1) * Q := by rw [hphase]; ring_nf
      _ = _ := by rw [hp1]
  have hqmul : (Real.sin θ : ℂ) * (I * (Real.cos θ : ℂ) / Real.sin θ) =
      I * (Real.cos θ : ℂ) := by
    have hsC : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    rw [← mul_div_assoc, mul_comm (Real.sin θ : ℂ) (I * (Real.cos θ : ℂ)),
      mul_div_cancel_right₀ _ hsC]
  have hroot : (Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    apply (div_eq_iff (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')).mpr
    exact_mod_cast (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hcore := regularizedGaussHGFun_cotangent_quadratic n (θ := Real.pi - θ) (by linarith)
    (by linarith)
    (by simpa only [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] using hcentral)
  dsimp only at hcore
  simp only [Real.cos_pi_sub, Real.sin_pi_sub, ofReal_neg, mul_neg, neg_div,
    sub_neg_eq_add, neg_sq] at hcore
  rw [hcore]
  have hT1 : -(((n : ℂ) + 2) / 2) = -(((n : ℂ) + 1 + 1) / 2) := by ring_nf
  rw [hT1]
  calc
    _ = (A * P * E * T 0) * Real.pi * (Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
        regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
          ((Real.cos θ : ℂ) ^ 2) +
      (A * P * E * T 1) * (I * (Real.cos θ : ℂ) / Real.sin θ) * Real.pi *
        (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
          regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
            ((Real.cos θ : ℂ) ^ 2) := by dsimp only [A, P, E, T]; ring_nf
    _ = (Real.pi / (Real.sqrt Real.pi : ℂ)) * (2 : ℂ) ^ (-(n : ℂ)) * Q *
        ((Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2 *
          regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
            ((Real.cos θ : ℂ) ^ 2) +
          ((Real.sin θ : ℂ) * (I * (Real.cos θ : ℂ) / Real.sin θ)) *
            (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2 *
              regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
                ((Real.cos θ : ℂ) ^ 2)) := by rw [hS0, hS1]; ring_nf
    _ = _ := by rw [hqmul, hroot]

/-- In the central overlap region, the complementary quadratic connection and Pfaff
transformation identify the Stieltjes kernel with the Ferrers polynomial solution.
Reciprocal Gamma reflection identities retain the even and odd exceptional cases. -/
private theorem hypergeometricKernel_eq_ferrersP_of_abs_cos_lt_sin (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi)
      (hcentral : |Real.cos θ| < Real.sin θ) :
      hypergeometricKernel n θ = ferrersP n 0 (Real.cos θ)  := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hu : |Real.cos θ / Real.sin θ| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    exact hcentral
  have hz0 : ‖(1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2‖ < 1 := by
    simpa only [ofReal_div, mul_div_assoc] using (cotangent_quadratic_arguments_norm_lt_one hu).1
  have hz1 : ‖(1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2‖ < 1 := by
    have h := (cotangent_quadratic_arguments_norm_lt_one (u := -(Real.cos θ / Real.sin θ))
      (by simpa only [abs_neg] using hu)).1
    simpa only [ofReal_neg, ofReal_div, mul_neg, sub_neg_eq_add, mul_div_assoc] using h
  have hc2 : Real.cos θ ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hs]
  have hx : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (Real.cos θ - 1), sq_nonneg (Real.cos θ + 1)]
  have hxn : ‖(Real.cos θ : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact hc2
  have hF := ferrersP_even_odd (n : ℂ) 0 hx
  rw [ferrersEven, ferrersOdd] at hF
  simp only [cpow_zero, one_mul, add_zero, sub_zero, neg_zero, zero_div,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hxn] at hF
  rw [hypergeometricKernel_def]
  rw [← ofReal_sin, ← ofReal_cos,
    show (2 : ℂ) / (Real.pi * (Real.sin θ : ℂ)) = ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) by
      push_cast; rfl,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz0,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz1]
  calc
    _ = Gamma (n + 1) / 2 *
        (((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          regularizedGaussHGFun (1 / 2) (1 / 2) (n + 3 / 2)
            ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) +
        ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          regularizedGaussHGFun (1 / 2) (1 / 2) (n + 3 / 2)
            ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2)) := by ring_nf
    _ =
      ((Real.sqrt Real.pi : ℂ) * Gamma (n + 1) * (2 : ℂ) ^ (-(n : ℂ)) *
          cos ((n : ℂ) * Real.pi / 2) * (Gamma (((n : ℂ) + 2) / 2))⁻¹ ^ 2) *
        regularizedGaussHGFun (-(n : ℂ) / 2) (((n : ℂ) + 1) / 2) (1 / 2)
          ((Real.cos θ : ℂ) ^ 2) +
      ((Real.sqrt Real.pi : ℂ) * Gamma (n + 1) * (2 : ℂ) ^ (-(n : ℂ)) *
          sin ((n : ℂ) * Real.pi / 2) * (Gamma (((n : ℂ) + 1) / 2))⁻¹ ^ 2) *
        ((Real.cos θ : ℂ) *
          regularizedGaussHGFun ((1 - (n : ℂ)) / 2) (((n : ℂ) + 2) / 2) (3 / 2)
            ((Real.cos θ : ℂ) ^ 2)) := by
      rw [kernel_first_summand n hθ hθπ hcentral, kernel_second_summand n hθ hθπ hcentral,
        show (n : ℂ) * Real.pi * I / 2 = ((n : ℂ) * Real.pi / 2) * I by ring,
        show -(n : ℂ) * Real.pi * I / 2 = -((n : ℂ) * Real.pi / 2) * I by ring,
        exp_mul_I, exp_mul_I, cos_neg, sin_neg]
      ring_nf
      simp only [I_sq, mul_neg, mul_one, neg_mul, sub_neg_eq_add]
    _ = _ := by
      rw [Gamma_even_coefficient, Gamma_odd_coefficient, hF]
      ring_nf

/-- The Stieltjes kernel is complex analytic near each real angle in `(0,π)`; all continued
Gauss arguments and the principal amplitude remain off their cuts. -/
private theorem analyticAt_hypergeometricKernel (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < Real.pi) : AnalyticAt ℂ (hypergeometricKernel n) (θ : ℂ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hs0 : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← ofReal_sin]
    exact ofReal_ne_zero.mpr hs.ne'
  have hden : (Real.pi : ℂ) * Complex.sin (θ : ℂ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hs0
  have ha : (2 : ℂ) / (Real.pi * Complex.sin (θ : ℂ)) ∈ slitPlane := by
    rw [← ofReal_sin, show (2 : ℂ) / (Real.pi * (Real.sin θ : ℂ)) =
      ((2 / (Real.pi * Real.sin θ) : ℝ) : ℂ) by push_cast; rfl]
    left
    exact div_pos (by norm_num) (mul_pos Real.pi_pos hs)
  have hz0 : (1 - I * Complex.cos (θ : ℂ) / Complex.sin (θ : ℂ)) / 2 ∈ cutPlane := by
    rw [← ofReal_sin, ← ofReal_cos, mem_cutPlane]
    left
    norm_num [div_re, mul_re]
  have hz1 : (1 + I * Complex.cos (θ : ℂ) / Complex.sin (θ : ℂ)) / 2 ∈ cutPlane := by
    rw [← ofReal_sin, ← ofReal_cos, mem_cutPlane]
    left
    norm_num [div_re, mul_re]
  have hA : AnalyticAt ℂ (fun z : ℂ =>
      ((2 : ℂ) / (Real.pi * Complex.sin z)) ^ (1 / 2 : ℂ)) (θ : ℂ) :=
    (analyticAt_const.div (analyticAt_const.mul analyticAt_sin) hden).cpow analyticAt_const ha
  have hcot : AnalyticAt ℂ (fun z : ℂ => I * Complex.cos z / Complex.sin z) (θ : ℂ) :=
    (analyticAt_const.mul analyticAt_cos).div analyticAt_sin hs0
  have hG0 : AnalyticAt ℂ (fun z : ℂ =>
      regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
        ((1 - I * Complex.cos z / Complex.sin z) / 2)) (θ : ℂ) :=
    (analyticAt_regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2) hz0).comp
      (f := fun z : ℂ => (1 - I * Complex.cos z / Complex.sin z) / 2)
      ((analyticAt_const.sub hcot).div_const)
  have hG1 : AnalyticAt ℂ (fun z : ℂ =>
      regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
        ((1 + I * Complex.cos z / Complex.sin z) / 2)) (θ : ℂ) :=
    (analyticAt_regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2) hz1).comp
      (f := fun z : ℂ => (1 + I * Complex.cos z / Complex.sin z) / 2)
      ((analyticAt_const.add hcot).div_const)
  have hE0 : AnalyticAt ℂ (fun z : ℂ =>
      exp (I * (((n : ℂ) + 1 / 2) * z - (Real.pi : ℂ) / 4))) (θ : ℂ) := by fun_prop
  have hE1 : AnalyticAt ℂ (fun z : ℂ =>
      exp (-I * (((n : ℂ) + 1 / 2) * z - (Real.pi : ℂ) / 4))) (θ : ℂ) := by fun_prop
  unfold hypergeometricKernel
  exact (((hA.mul analyticAt_const).div_const).mul ((hE0.mul hG0).add (hE1.mul hG1)))

/-- Real analytic continuation extends the central Stieltjes identity to the full interval
`0 < θ < π`, with the same principal branches. -/
theorem hypergeometricKernel_eq_ferrersP (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < Real.pi) : hypergeometricKernel n θ = ferrersP n 0 (Real.cos θ) := by
  have hS : AnalyticOnNhd ℝ (fun θ : ℝ => hypergeometricKernel n θ) (Set.Ioo 0 Real.pi) := by
    intro θ hθ
    exact ((analyticAt_hypergeometricKernel n hθ.1 hθ.2).restrictScalars (𝕜 := ℝ)).comp
      (f := fun r : ℝ => (r : ℂ))
      (Complex.ofRealCLM.analyticAt θ)
  have hF : AnalyticOnNhd ℝ (fun θ : ℝ => ferrersP n 0 (Real.cos θ))
      (Set.Ioo 0 Real.pi) := by
    intro θ hθ
    have hx : -1 < Real.cos θ := by
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hs,
        sq_nonneg (Real.cos θ + 1)]
    have hc : ((1 - Complex.cos (θ : ℂ)) / 2) ∈ cutPlane := by
      rw [← ofReal_cos, mem_cutPlane]
      left
      simp only [sub_re, one_re, div_ofNat_re, ofReal_re]
      linarith
    have hf : AnalyticAt ℂ (fun z : ℂ =>
        regularizedGaussHypergeometric ((n : ℂ) + 1) (-(n : ℂ)) 1
          ((1 - Complex.cos z) / 2)) (θ : ℂ) :=
      (analyticAt_regularizedGaussHypergeometric ((n : ℂ) + 1) (-(n : ℂ)) 1 hc).comp
        (f := fun z : ℂ => (1 - Complex.cos z) / 2) (by fun_prop)
    have hr := (hf.restrictScalars (𝕜 := ℝ)).comp
      (f := fun r : ℝ => (r : ℂ)) (Complex.ofRealCLM.analyticAt θ)
    simpa only [ferrersP, zero_div, cpow_zero, one_mul, sub_zero, ofReal_cos,
      Function.comp_def] using hr
  have hopen : IsOpen {t : ℝ | 0 < t ∧ t < Real.pi ∧ |Real.cos t| < Real.sin t} := by
    have h0 : IsOpen {t : ℝ | 0 < t} := isOpen_lt continuous_const continuous_id
    have hπ : IsOpen {t : ℝ | t < Real.pi} := isOpen_lt continuous_id continuous_const
    have hc : IsOpen {t : ℝ | |Real.cos t| < Real.sin t} :=
      isOpen_lt Real.continuous_cos.abs Real.continuous_sin
    exact h0.inter (hπ.inter hc)
  have hmid : (Real.pi / 2) ∈ {t : ℝ | 0 < t ∧ t < Real.pi ∧ |Real.cos t| < Real.sin t} := by
    simp only [Set.mem_ofPred_eq, Real.cos_pi_div_two, Real.sin_pi_div_two, abs_zero]
    constructor
    · exact half_pos Real.pi_pos
    · exact ⟨by linarith [Real.pi_pos], by norm_num⟩
  have hev : (fun t : ℝ => hypergeometricKernel n t) =ᶠ[𝓝 (Real.pi / 2)]
      fun t => ferrersP n 0 (Real.cos t) := by
    filter_upwards [hopen.mem_nhds hmid] with t ht
    exact hypergeometricKernel_eq_ferrersP_of_abs_cos_lt_sin n ht.1 ht.2.1 ht.2.2
  exact hS.eqOn_of_preconnected_of_eventuallyEq hF (convex_Ioo (0 : ℝ) Real.pi).isPreconnected
    ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩ hev ⟨hθ, hθπ⟩

end LegendreStieltjes

end DLMF.Legendre
