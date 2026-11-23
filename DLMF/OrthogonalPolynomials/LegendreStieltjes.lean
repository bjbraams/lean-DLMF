/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.QuadraticConnections
import DLMF.Legendre.IntegerTheory
import DLMFMathlib.Analysis.Complex.PowerTaylorBounds
import DLMF.Gamma.Asymptotics.Stirling

/-!
# Stieltjes expansions of Legendre polynomials

The complementary quadratic connection (DLMF 15.8.26) and Pfaff's transformation
(DLMF 15.8.1) identify the two hypergeometric factors with the even and odd Ferrers
solutions of DLMF 14.3.11. Principal logarithms determine the oscillatory phases.
Real analytic continuation gives the identity on the whole interior angular interval.
Reciprocal Gamma identities retain both even and odd degrees without canceling a pole.
The two Gauss series give convergence of the cosine expansion in their overlap region.
Mathlib's vector-valued Taylor theorem, applied uniformly to compact kernel families,
and exact beta moments give all finite Stieltjes remainders away from the angular endpoints.

## Main results

* `legendrePolynomialP_eq_stieltjes_hypergeometric`: the continued hypergeometric identity.
* `hasSum_legendreStieltjesTerm`: convergence of the full cosine series in its overlap region.
* `legendrePolynomialP_stieltjes_uniform`: every finite compact-uniform expansion.
-/

public noncomputable section
open Complex Filter Set Finset MeasureTheory DLMF.Hypergeometric DLMF.Legendre
open scoped Real Topology ComplexConjugate
namespace DLMF.OrthogonalPolynomials

/-- The complete Stieltjes summand, including the Gamma prefactor,
Temme §6.8.4, pp. 158–160, synopsis TEM-06-13. -/
@[expose]
def legendreStieltjesTerm (n : ℕ) (θ : ℝ) (k : ℕ) : ℂ :=
  Real.sqrt (2 / (Real.pi * Real.sin θ)) *
    (Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2)) *
    pochhammer (1 / 2) k ^ 2 /
    (k.factorial * pochhammer (n + 3 / 2) k * (2 * Real.sin θ : ℂ) ^ k) *
    Real.cos (((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2)

/-- The full Stieltjes summand formula, Temme §6.8.4, synopsis TEM-06-13. -/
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
private def hypergeometricKernel (n : ℕ) (θ : ℂ) : ℂ :=
  ((2 : ℂ) / (Real.pi * Complex.sin θ)) ^ (1 / 2 : ℂ) * Gamma (n + 1) / 2 *
    (exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
          ((1 - I * Complex.cos θ / Complex.sin θ) / 2) +
      exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
          ((1 + I * Complex.cos θ / Complex.sin θ) / 2))

/-- The explicit principal-power formula for the Stieltjes hypergeometric kernel. -/
private theorem hypergeometricKernel_def (n : ℕ) (θ : ℂ) :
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

/-- In the central overlap region, the complementary quadratic connection and Pfaff
transformation identify the Stieltjes kernel with the Ferrers polynomial solution.
Reciprocal Gamma reflection identities retain the even and odd exceptional cases. -/
private theorem hypergeometricKernel_eq_ferrersP_of_abs_cos_lt_sin (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi)
      (hcentral : |Real.cos θ| < Real.sin θ) :
      hypergeometricKernel n θ = ferrersP n 0 (Real.cos θ)  := by
  have hQuadraticArgument {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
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
  have hQuadraticCore (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi)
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
      (hQuadraticArgument hθ hθπ).2.2
    have hminus : 1 - w = ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) :=
      (hQuadraticArgument hθ hθπ).2.1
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
      rw [legendre_Gamma_one_half]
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
  have hGammaEven (n : ℕ) :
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
    rw [legendre_duplication, ← legendre_reflection_even, cpow_neg, cpow_natCast]
    generalize (Gamma ((1 - (n : ℂ)) / 2))⁻¹ = E
    field_simp
  have hGammaOdd (n : ℕ) :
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
    have hr := legendre_reflection_odd (n : ℂ)
    have hsin : sin ((n : ℂ) * Real.pi / 2) =
        -Real.pi * (Gamma (-(n : ℂ) / 2))⁻¹ * (Gamma (((n : ℂ) + 2) / 2))⁻¹ := by
      linear_combination hr
    rw [legendre_duplication, hsin, cpow_neg, cpow_natCast]
    generalize (Gamma (-(n : ℂ) / 2))⁻¹ = E
    field_simp
  have hOneSide (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi)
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
    rw [hQuadraticCore n hθ hθπ hcentral]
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
  have hOtherSide (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi)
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
    have hcore := hQuadraticCore n (θ := Real.pi - θ) (by linarith) (by linarith)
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
      rw [hOneSide n hθ hθπ hcentral, hOtherSide n hθ hθπ hcentral,
        show (n : ℂ) * Real.pi * I / 2 = ((n : ℂ) * Real.pi / 2) * I by ring,
        show -(n : ℂ) * Real.pi * I / 2 = -((n : ℂ) * Real.pi / 2) * I by ring,
        exp_mul_I, exp_mul_I, cos_neg, sin_neg]
      ring_nf
      simp only [I_sq, mul_neg, mul_one, neg_mul, sub_neg_eq_add]
    _ = _ := by
      rw [hGammaEven, hGammaOdd, hF]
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
private theorem hypergeometricKernel_eq_ferrersP (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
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

/-- The exact hypergeometric form underlying the Stieltjes expansion of Legendre polynomials.
The powers are principal, and the angle lies strictly between zero and `π`.
The proof uses DLMF 15.8.26, 15.8.1 and the quadratic Ferrers basis of 14.3.11. -/
theorem legendrePolynomialP_eq_stieltjes_hypergeometric (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    legendrePolynomialP n (Real.cos θ) =
      (Real.sqrt (2 / (Real.pi * Real.sin θ)) : ℂ) * Gamma (n + 1) / 2 *
        (exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
            regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
              ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) +
          exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
            regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2)
              ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2)) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hx : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hs,
      sq_nonneg (Real.cos θ - 1), sq_nonneg (Real.cos θ + 1)]
  have hf := LegendreStieltjes.hypergeometricKernel_eq_ferrersP n hθ hθπ
  rw [ferrersP_nat_polynomial n hx] at hf
  simp only [LegendreStieltjes.hypergeometricKernel_def, ← ofReal_sin, ← ofReal_cos] at hf
  have ha : ((2 : ℂ) / (Real.pi * (Real.sin θ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 / (Real.pi * Real.sin θ)) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity : 0 ≤ 2 / (Real.pi * Real.sin θ))]
    norm_num only [ofReal_div, ofReal_ofNat, ofReal_mul, ofReal_one]
  rw [ha] at hf
  exact hf.symm

set_option maxHeartbeats 2000000 in
/-- Uniform finite Stieltjes expansion, Temme §6.8.4, synopsis TEM-06-13. -/
theorem legendrePolynomialP_stieltjes_uniform {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
      ∀ θ ∈ Set.Icc δ (Real.pi - δ),
        ‖legendrePolynomialP n (Real.cos θ) - ∑ k ∈ range N, legendreStieltjesTerm n θ k‖ ≤
          C * (n : ℝ) ^ (-(N : ℝ) - 1 / 2) := by
  have hDiskArguments {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2 =
        exp (I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) / (2 * (Real.sin θ : ℂ)) ∧
      (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2 =
        exp (-I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) / (2 * (Real.sin θ : ℂ)) := by
    have hs : (Real.sin θ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
    constructor
    · rw [show I * ((θ : ℂ) - (Real.pi : ℂ) / 2) = ((θ : ℂ) - (Real.pi : ℂ) / 2) * I by ring,
        exp_mul_I, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two,
        ← ofReal_cos, ← ofReal_sin]
      field_simp [hs]
      ring_nf
    · rw [show -I * ((θ : ℂ) - (Real.pi : ℂ) / 2) =
        -((θ : ℂ) - (Real.pi : ℂ) / 2) * I by ring,
        exp_mul_I, cos_neg, sin_neg, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two,
        ← ofReal_cos, ← ofReal_sin]
      field_simp [hs]
      ring_nf
  have hCosineSummand (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k +
        exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k =
        2 * (Real.cos (((n : ℝ) + k + 1 / 2) * θ -
          ((k : ℝ) + 1 / 2) * Real.pi / 2) : ℂ) / (2 * (Real.sin θ : ℂ)) ^ k := by
    obtain ⟨hz0, hz1⟩ := hDiskArguments hθ hθπ
    rw [hz0, hz1, div_pow, div_pow, ← exp_nat_mul, ← exp_nat_mul,
      ← mul_div_assoc, ← exp_add, ← mul_div_assoc, ← exp_add, ← add_div]
    have hp : I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4) +
        (k : ℂ) * (I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) =
          ((((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2 : ℝ) : ℂ) * I := by
      push_cast
      ring_nf
    have hm : -I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4) +
        (k : ℂ) * (-I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) =
          -((((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2 : ℝ) : ℂ) * I := by
      push_cast
      ring_nf
    rw [hp, hm, exp_mul_I, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos]
    ring_nf
  have hBetaMoment (n k : ℕ) :
      IntervalIntegrable (fun t : ℝ => t ^ ((k : ℝ) - 1 / 2) * (1 - t) ^ n) volume 0 1 ∧
      (∫ t : ℝ in (0 : ℝ)..1, t ^ ((k : ℝ) - 1 / 2) * (1 - t) ^ n) =
        Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
          Real.Gamma ((n : ℝ) + k + 3 / 2) := by
    let a : ℂ := (k : ℂ) + 1 / 2
    let b : ℂ := (n : ℂ) + 1
    have ha : 0 < a.re := by norm_num [a]; positivity
    have hb : 0 < b.re := by norm_num [b]; positivity
    have hpoint (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1) =
          ((t ^ ((k : ℝ) - 1 / 2) * (1 - t) ^ n : ℝ) : ℂ) := by
      have hae : a - 1 = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) := by dsimp [a]; push_cast; ring
      have hbe : b - 1 = (n : ℂ) := by dsimp [b]; ring
      rw [hae, hbe, cpow_natCast, ← ofReal_cpow ht.1.le]
      push_cast
      rfl
    have hi := betaIntegral_convergent ha hb
    have hir : IntervalIntegrable (fun t : ℝ =>
        ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1)).re) volume 0 1 :=
      ⟨reCLM.integrableOn_comp hi.1, reCLM.integrableOn_comp hi.2⟩
    have hg : (fun t : ℝ => ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1)).re) =ᵐ[
        volume.restrict (uIoc (0 : ℝ) 1)]
        (fun t : ℝ => t ^ ((k : ℝ) - 1 / 2) * (1 - t) ^ n) := by
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hpoint t ht, ofReal_re]
    constructor
    · exact hir.congr_ae hg
    · apply ofReal_injective
      rw [← intervalIntegral.integral_ofReal]
      have he : (∫ t : ℝ in (0 : ℝ)..1,
          ((t ^ ((k : ℝ) - 1 / 2) * (1 - t) ^ n : ℝ) : ℂ)) = betaIntegral a b := by
        unfold betaIntegral
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro t ht
        exact (hpoint t ⟨ht.1, ht.2.le⟩).symm
      rw [he, betaIntegral_eq_Gamma_mul_div a b ha hb]
      have hGa : Gamma a = (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) := by
        rw [← Gamma_ofReal]; congr 1; dsimp [a]; push_cast; rfl
      have hGb : Gamma b = (Real.Gamma ((n : ℝ) + 1) : ℂ) := by
        rw [← Gamma_ofReal]; congr 1; dsimp [b]; push_cast; rfl
      have hGab : Gamma (a + b) = (Real.Gamma ((n : ℝ) + k + 3 / 2) : ℂ) := by
        rw [← Gamma_ofReal]; congr 1; dsimp [a, b]; push_cast; ring
      rw [hGa, hGb, hGab, ofReal_div, ofReal_mul]
  have hGaussBetaRemainder (n N : ℕ) {z : ℂ} (hz : z ∈ cutPlane)
      {C : ℝ}
      (hTaylor : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(1 - z * (t : ℂ)) ^ (-(1 / 2 : ℂ)) - ∑ k ∈ range N,
          pochhammer (1 / 2) k / (k.factorial : ℂ) * (z * (t : ℂ)) ^ k‖ ≤ C * t ^ N) :
      ‖Gamma (1 / 2) * Gamma ((n : ℂ) + 1) *
          regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2) z -
        ∑ k ∈ range N, pochhammer (1 / 2) k / (k.factorial : ℂ) * z ^ k *
          ((Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
            Real.Gamma ((n : ℝ) + k + 3 / 2) : ℝ) : ℂ)‖ ≤
        C * (Real.Gamma ((N : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
          Real.Gamma ((n : ℝ) + N + 3 / 2)) := by
    let g (k : ℕ) (t : ℝ) : ℝ := t ^ ((k : ℝ) - 1 / 2) * (1 - t) ^ n
    let d (k : ℕ) : ℂ := pochhammer (1 / 2) k / (k.factorial : ℂ) * z ^ k
    let F (t : ℝ) : ℂ := (g 0 t : ℂ) * (1 - z * (t : ℂ)) ^ (-(1 / 2 : ℂ))
    let L (k : ℕ) (t : ℝ) : ℂ := d k * (g k t : ℂ)
    have hgi (k : ℕ) : IntervalIntegrable (fun t : ℝ => (g k t : ℂ)) volume 0 1 := by
      have h := (hBetaMoment n k).1
      exact ⟨ofRealCLM.integrableOn_comp h.1, ofRealCLM.integrableOn_comp h.2⟩
    have hLi (k : ℕ) : IntervalIntegrable (L k) volume 0 1 := (hgi k).const_mul (d k)
    have hFi : IntervalIntegrable F volume 0 1 := (hgi 0).mul_continuousOn (by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_one_sub_mul_cpow hz _)
    have hweight (k : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        g 0 t * t ^ k = g k t := by
      dsimp [g]
      rw [Nat.cast_zero, zero_sub, ← Real.rpow_natCast t k, mul_right_comm,
        ← Real.rpow_add ht.1]
      congr 2
      ring
    have hF : Gamma (1 / 2) * Gamma ((n : ℂ) + 1) *
        regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2) z =
          ∫ t : ℝ in (0 : ℝ)..1, F t := by
      rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral
        (a := (1 / 2 : ℂ)) (b := (1 / 2 : ℂ)) (c := (n : ℂ) + 3 / 2)
        (by norm_num) (by norm_num; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hz,
        regularizedGaussHypergeometricIntegral]
      have hsub : (n : ℂ) + 3 / 2 - 1 / 2 = n + 1 := by ring
      rw [hsub, mul_inv_cancel_left₀]
      · apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro t ht
        dsimp [F, g, eulerKernel]
        norm_num only [Nat.cast_zero, zero_sub, show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring,
          show (n : ℂ) + 3 / 2 - 1 / 2 - 1 = n by ring]
        rw [cpow_natCast]
        have hr := ofReal_cpow ht.1.le (-(1 / 2 : ℝ))
        norm_num only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] at hr
        rw [← hr]
        push_cast
        rfl
      · exact mul_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num))
          (Gamma_ne_zero_of_re_pos (by simp; positivity))
    have hL (k : ℕ) : (∫ t : ℝ in (0 : ℝ)..1, L k t) = d k *
        ((Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
          Real.Gamma ((n : ℝ) + k + 3 / 2) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      rw [(hBetaMoment n k).2]
    have hbound : ‖∫ t : ℝ in (0 : ℝ)..1, F t - ∑ k ∈ range N, L k t‖ ≤
        C * (Real.Gamma ((N : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
          Real.Gamma ((n : ℝ) + N + 3 / 2)) := by
      calc
        _ ≤ ∫ t : ℝ in (0 : ℝ)..1, C * g N t := by
          apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          · apply Filter.Eventually.of_forall
            intro t ht
            have hg0 : 0 ≤ g 0 t :=
              mul_nonneg (Real.rpow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
            have hsum : ∑ k ∈ range N, L k t = (g 0 t : ℂ) *
                ∑ k ∈ range N, pochhammer (1 / 2) k / (k.factorial : ℂ) *
                  (z * (t : ℂ)) ^ k := by
              rw [mul_sum]
              apply sum_congr rfl
              intro k _
              dsimp [L, d]
              rw [mul_pow]
              have hw : (g k t : ℂ) = (g 0 t : ℂ) * (t : ℂ) ^ k := by
                rw [← ofReal_pow, ← ofReal_mul, hweight k t ht]
              rw [hw]
              ring
            rw [hsum, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hg0]
            calc
              _ ≤ g 0 t * (C * t ^ N) :=
                mul_le_mul_of_nonneg_left (hTaylor t ⟨ht.1.le, ht.2⟩) hg0
              _ = C * g N t := by rw [← mul_assoc, mul_comm (g 0 t) C, mul_assoc,
                hweight N t ht]
          · exact (hBetaMoment n N).1.const_mul C
        _ = _ := by rw [intervalIntegral.integral_const_mul, (hBetaMoment n N).2]
    have hSi : IntervalIntegrable (fun t => ∑ k ∈ range N, L k t) volume 0 1 := by
      convert IntervalIntegrable.sum (range N) (fun k _ => hLi k) using 1
      ext t
      simp only [Finset.sum_apply]
    rw [intervalIntegral.integral_sub hFi hSi,
      intervalIntegral.integral_finsetSum (fun k _ => hLi k)] at hbound
    simp_rw [hL] at hbound
    rw [← hF] at hbound
    exact hbound
  have hCoefficientMoment (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      (Real.sqrt (2 / (Real.pi * Real.sin θ)) : ℂ) / (2 * Gamma (1 / 2)) *
        (exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          (pochhammer (1 / 2) k / (k.factorial : ℂ) *
            ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k) +
        exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          (pochhammer (1 / 2) k / (k.factorial : ℂ) *
            ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k)) *
        ((Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
          Real.Gamma ((n : ℝ) + k + 3 / 2) : ℝ) : ℂ) =
        legendreStieltjesTerm n θ k := by
    have hcos := hCosineSummand n k hθ hθπ
    have hΓ (r : ℝ) : (Real.Gamma r : ℂ) = Gamma (r : ℂ) := (Gamma_ofReal r).symm
    have hM : ((Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
        Real.Gamma ((n : ℝ) + k + 3 / 2) : ℝ) : ℂ) =
        Gamma ((k : ℂ) + 1 / 2) * Gamma ((n : ℂ) + 1) /
          Gamma ((n : ℂ) + k + 3 / 2) := by
      simp only [ofReal_div, ofReal_mul, hΓ]
      push_cast
      rfl
    have hΓk : Gamma ((k : ℂ) + 1 / 2) = pochhammer (1 / 2) k * Gamma (1 / 2) := by
      rw [add_comm]
      exact Gamma_add_nat_eq_pochhammer_mul_Gamma (by norm_num) k
    have hc : 0 < ((n : ℂ) + 3 / 2).re := by norm_num; positivity
    have hΓnk : Gamma ((n : ℂ) + k + 3 / 2) =
        pochhammer ((n : ℂ) + 3 / 2) k * Gamma ((n : ℂ) + 3 / 2) := by
      rw [show (n : ℂ) + k + 3 / 2 = ((n : ℂ) + 3 / 2) + k by ring]
      exact Gamma_add_nat_eq_pochhammer_mul_Gamma hc k
    have hGammaHalf : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    rw [show exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        (pochhammer (1 / 2) k / (k.factorial : ℂ) *
          ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k) +
        exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        (pochhammer (1 / 2) k / (k.factorial : ℂ) *
          ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k) =
        pochhammer (1 / 2) k / (k.factorial : ℂ) *
          (exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
            ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k +
          exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
            ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k) by ring,
      hcos, hM, hΓk, hΓnk]
    simp only [legendreStieltjesTerm, hΓ]
    push_cast
    field_simp [hGammaHalf]
  have hCompactKernel {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
      ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Icc δ (Real.pi - δ), ∀ σ ∈ Icc (-1 : ℝ) 1,
        ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(1 - ((1 + (σ : ℂ) * I * Real.cos θ / Real.sin θ) / 2) * (t : ℂ)) ^
            (-(1 / 2 : ℂ)) - ∑ k ∈ Finset.range N,
          (ascPochhammer ℂ k).eval (1 / 2) / (k.factorial : ℂ) *
            (((1 + (σ : ℂ) * I * Real.cos θ / Real.sin θ) / 2) * (t : ℂ)) ^ k‖ ≤
              C * t ^ N := by
    let S : Set (ℝ × ℝ) := Icc δ (Real.pi - δ) ×ˢ Icc (-1 : ℝ) 1
    let z (p : ℝ × ℝ) : ℂ := (1 + (p.2 : ℂ) * I * Real.cos p.1 / Real.sin p.1) / 2
    have hθ (p : ℝ × ℝ) (hp : p ∈ S) : 0 < p.1 ∧ p.1 < Real.pi := by
      exact ⟨hδ.trans_le hp.1.1, lt_of_le_of_lt hp.1.2 (by linarith)⟩
    have hz : ContinuousOn z S := by
      intro p hp
      have hs : (Real.sin p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (hθ p hp).1 (hθ p hp).2).ne'
      dsimp [z]
      fun_prop
    have hK : IsCompact (z '' S) := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hz
    have hcut (w : ℂ) (hw : w ∈ z '' S) : w ∈ DLMF.Hypergeometric.cutPlane := by
      obtain ⟨p, _, rfl⟩ := hw
      rw [DLMF.Hypergeometric.mem_cutPlane]
      left
      norm_num [z, div_re, mul_re]
    obtain ⟨C, hC, hTaylor⟩ := exists_pos_norm_one_sub_mul_cpow_sub_sum_le (1 / 2) N hK
      (fun w hw t ht => DLMF.Hypergeometric.one_sub_mul_mem_slitPlane (hcut w hw) ht)
    exact ⟨C, hC, fun θ hθ σ hσ t ht => hTaylor (z (θ, σ)) ⟨(θ, σ), ⟨hθ, hσ⟩, rfl⟩ t ht⟩
  have hGammaRatio (N : ℕ) :
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + N + 3 / 2) ≤
          C * (n : ℝ) ^ (-(N : ℝ) - 1 / 2) := by
    have hlim := (DLMF.Gamma.Gamma_ratio_power (a := 1)
      (b := (N : ℂ) + 3 / 2)).comp tendsto_natCast_atTop_atTop
    have hb := hlim.norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))
    obtain ⟨A, hA⟩ := eventually_atTop.mp hb
    refine ⟨2, by norm_num, max A 1, le_max_right _ _, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right A 1).trans hn))
    have he : (1 : ℂ) - ((N : ℂ) + 3 / 2) =
        (((-(N : ℝ) - 1 / 2 : ℝ)) : ℂ) := by push_cast; ring
    have hGa : Gamma ((n : ℂ) + 1) = (Real.Gamma ((n : ℝ) + 1) : ℂ) := by
      rw [← Gamma_ofReal]; congr 1; push_cast; rfl
    have hGb : Gamma ((n : ℂ) + ((N : ℂ) + 3 / 2)) =
        (Real.Gamma ((n : ℝ) + N + 3 / 2) : ℂ) := by
      rw [← Gamma_ofReal]; congr 1; push_cast; ring
    have h := hA n ((le_max_left A 1).trans hn)
    simp only [Function.comp_apply, ofReal_natCast, he, norm_div, hGa, hGb, norm_real,
      Real.norm_eq_abs, norm_cpow_real, norm_natCast] at h
    have hGaR : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hGbR : 0 < Real.Gamma ((n : ℝ) + N + 3 / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [abs_of_pos hGaR, abs_of_pos hGbR] at h
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp h).le
  let S := Icc δ (Real.pi - δ)
  let amp (θ : ℝ) : ℝ := Real.sqrt (2 / (Real.pi * Real.sin θ))
  have hθ (θ : ℝ) (hθ : θ ∈ S) : 0 < θ ∧ θ < Real.pi :=
    ⟨hδ.trans_le hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
  have hamp : ContinuousOn amp S := by
    intro θ hθS
    have hs : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (hθ θ hθS).1 (hθ θ hθS).2).ne'
    exact (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul Real.continuous_sin.continuousAt)
        (mul_ne_zero Real.pi_ne_zero hs))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hamp
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB (Real.pi / 2) ⟨hδπ.le, by linarith⟩)
  let D := B + 1
  have hD : 0 < D := by dsimp [D]; linarith
  have hampB (θ : ℝ) (hθS : θ ∈ S) : |amp θ| ≤ D :=
    (hB θ hθS).trans (by dsimp [D]; linarith)
  obtain ⟨C, hC, hTaylor⟩ := hCompactKernel hδ N
  obtain ⟨R, hR, A, hA, hGamma⟩ := hGammaRatio N
  let G := Real.Gamma (1 / 2)
  let H := Real.Gamma ((N : ℝ) + 1 / 2)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  have hH : 0 < H := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨D * C * H / G * R,
    mul_pos (div_pos (mul_pos (mul_pos hD hC) hH) hG) hR, A, hA, fun n hn θ hθS => ?_⟩
  obtain ⟨hθ0, hθπ⟩ := hθ θ hθS
  let z₀ : ℂ := (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let z₁ : ℂ := (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let χ : ℂ := ((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4
  let Q : ℂ := (amp θ : ℂ) / (2 * Gamma (1 / 2))
  let M (k : ℕ) : ℝ := Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
    Real.Gamma ((n : ℝ) + k + 3 / 2)
  let T (z : ℂ) : ℂ := ∑ k ∈ range N,
    pochhammer (1 / 2) k / (k.factorial : ℂ) * z ^ k * (M k : ℂ)
  let E (z : ℂ) : ℂ := Gamma (1 / 2) * Gamma ((n : ℂ) + 1) *
    regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2) z - T z
  have hz₀ : z₀ ∈ cutPlane := by
    rw [mem_cutPlane]; left; norm_num [z₀, div_re, mul_re]
  have hz₁ : z₁ ∈ cutPlane := by
    rw [mem_cutPlane]; left; norm_num [z₁, div_re, mul_re]
  have hArg₀ : (1 + ((-1 : ℝ) : ℂ) * I * Real.cos θ / Real.sin θ) / 2 = z₀ := by
    dsimp [z₀]
    norm_num only [ofReal_neg, ofReal_one]
    ring
  have hArg₁ : (1 + ((1 : ℝ) : ℂ) * I * Real.cos θ / Real.sin θ) / 2 = z₁ := by
    dsimp [z₁]
    norm_num
  have hE₀ : ‖E z₀‖ ≤ C * M N := by
    apply hGaussBetaRemainder n N (C := C) hz₀
    intro t ht
    have hp := hTaylor θ hθS (-1) (by norm_num) t ht
    rw [hArg₀] at hp
    exact hp
  have hE₁ : ‖E z₁‖ ≤ C * M N := by
    apply hGaussBetaRemainder n N (C := C) hz₁
    intro t ht
    have hp := hTaylor θ hθS 1 (by norm_num) t ht
    rw [hArg₁] at hp
    exact hp
  have hphase : ‖exp (I * χ)‖ = 1 ∧ ‖exp (-I * χ)‖ = 1 := by
    dsimp [χ]
    simp [norm_exp, mul_re, mul_im]
  have hGammaHalf : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hsum : (∑ k ∈ range N, legendreStieltjesTerm n θ k) =
      Q * (exp (I * χ) * T z₀ + exp (-I * χ) * T z₁) := by
    dsimp [T]
    simp_rw [mul_add, mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hc := hCoefficientMoment n k hθ0 hθπ
    dsimp [Q, χ, z₀, z₁, M, amp]
    rw [← hc]
    ring
  have herror : legendrePolynomialP n (Real.cos θ) -
      ∑ k ∈ range N, legendreStieltjesTerm n θ k =
        Q * (exp (I * χ) * E z₀ + exp (-I * χ) * E z₁) := by
    rw [hsum, legendrePolynomialP_eq_stieltjes_hypergeometric n hθ0 hθπ]
    dsimp [Q, E, χ, amp]
    field_simp [hGammaHalf]
    ring
  have hQ : ‖Q‖ ≤ D / (2 * G) := by
    have hΓG : Gamma (1 / 2) = (G : ℂ) := by
      dsimp [G]
      rw [← Gamma_ofReal]
      norm_num
    dsimp [Q]
    simp only [norm_div, norm_mul, norm_ofNat, hΓG, norm_real, Real.norm_eq_abs,
      abs_of_pos hG]
    exact div_le_div_of_nonneg_right (hampB θ hθS) (by positivity)
  rw [herror]
  calc
    _ ≤ ‖Q‖ * (‖exp (I * χ)‖ * ‖E z₀‖ + ‖exp (-I * χ)‖ * ‖E z₁‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _ |>.trans_eq (by rw [norm_mul,
        norm_mul])) (norm_nonneg _)
    _ ≤ D / (2 * G) * (1 * (C * M N) + 1 * (C * M N)) :=
      mul_le_mul hQ (by rw [hphase.1, hphase.2]; gcongr) (by positivity) (by positivity)
    _ = D * C * H / G *
        (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + N + 3 / 2)) := by
      dsimp [M, H]
      ring
    _ ≤ D * C * H / G * (R * (n : ℝ) ^ (-(N : ℝ) - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (hGamma n hn) (by positivity)
    _ = _ := by ring

/-- The Stieltjes expansion also converges in its overlap region,
Temme §6.8.4, synopsis TEM-06-13. -/
theorem hasSum_legendreStieltjesTerm (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi) (hconv : 1 < 2 * Real.sin θ) :
    HasSum (legendreStieltjesTerm n θ) (legendrePolynomialP n (Real.cos θ)) := by
  have disk_arguments_proved {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2 =
        exp (I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) / (2 * (Real.sin θ : ℂ)) ∧
      (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2 =
        exp (-I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) / (2 * (Real.sin θ : ℂ)) := by
    have hs : (Real.sin θ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
    constructor
    · rw [show I * ((θ : ℂ) - (Real.pi : ℂ) / 2) = ((θ : ℂ) - (Real.pi : ℂ) / 2) * I by ring,
        exp_mul_I, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two,
        ← ofReal_cos, ← ofReal_sin]
      field_simp [hs]
      ring_nf
    · rw [show -I * ((θ : ℂ) - (Real.pi : ℂ) / 2) =
        -((θ : ℂ) - (Real.pi : ℂ) / 2) * I by ring,
        exp_mul_I, cos_neg, sin_neg, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two,
        ← ofReal_cos, ← ofReal_sin]
      field_simp [hs]
      ring_nf
  have cosine_summand_proved (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
      exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k +
        exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
          ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k =
        2 * (Real.cos (((n : ℝ) + k + 1 / 2) * θ -
          ((k : ℝ) + 1 / 2) * Real.pi / 2) : ℂ) / (2 * (Real.sin θ : ℂ)) ^ k := by
    obtain ⟨hz0, hz1⟩ := disk_arguments_proved hθ hθπ
    rw [hz0, hz1, div_pow, div_pow, ← exp_nat_mul, ← exp_nat_mul,
      ← mul_div_assoc, ← exp_add, ← mul_div_assoc, ← exp_add, ← add_div]
    have hp : I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4) +
        (k : ℂ) * (I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) =
          ((((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2 : ℝ) : ℂ) * I := by
      push_cast
      ring_nf
    have hm : -I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4) +
        (k : ℂ) * (-I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) =
          -((((n : ℝ) + k + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * Real.pi / 2 : ℝ) : ℂ) * I := by
      push_cast
      ring_nf
    rw [hp, hm, exp_mul_I, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos]
    ring_nf
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  let z₀ : ℂ := (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let z₁ : ℂ := (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let χ : ℂ := ((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4
  let c : ℂ := (n : ℂ) + 3 / 2
  let A : ℂ := (Real.sqrt (2 / (Real.pi * Real.sin θ)) : ℂ) *
    Gamma ((n : ℂ) + 1) / (2 * Gamma c)
  have hz (z : ℂ) (he : z = exp (I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) /
      (2 * (Real.sin θ : ℂ)) ∨ z = exp (-I * ((θ : ℂ) - (Real.pi : ℂ) / 2)) /
      (2 * (Real.sin θ : ℂ))) : ‖z‖ < 1 := by
    rcases he with he | he <;> rw [he, norm_div, norm_exp]
    all_goals
      simp only [mul_re, I_re, I_im, sub_im, ofReal_im, div_ofNat_im,
        zero_sub, zero_mul, neg_re, neg_im, neg_zero,
        norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hs]
      norm_num only [zero_div, neg_zero, mul_zero, Real.exp_zero]
      exact (div_lt_one (by positivity)).mpr hconv
  have hz₀ : ‖z₀‖ < 1 := hz z₀ (Or.inl (disk_arguments_proved hθ hθπ).1)
  have hz₁ : ‖z₁‖ < 1 := hz z₁ (Or.inr (disk_arguments_proved hθ hθπ).2)
  have hc : ∀ k : ℕ, c ≠ -(k : ℂ) := not_neg_nat_of_re_pos (by
    norm_num [c]
    positivity)
  have h₀ := (hasFPowerSeriesOnBall_ordinaryHypergeometric (1 / 2) (1 / 2) c).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hz₀)
  have h₁ := (hasFPowerSeriesOnBall_ordinaryHypergeometric (1 / 2) (1 / 2) c).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hz₁)
  have hsum := ((h₀.mul_left (exp (I * χ))).add
    (h₁.mul_left (exp (-I * χ)))).mul_left A
  have hterm (k : ℕ) : A * (exp (I * χ) *
      (gaussHypergeometricCoeff (1 / 2) (1 / 2) c k * z₀ ^ k) + exp (-I * χ) *
      (gaussHypergeometricCoeff (1 / 2) (1 / 2) c k * z₁ ^ k)) =
        legendreStieltjesTerm n θ k := by
    have hcos := cosine_summand_proved n k hθ hθπ
    have hg₁ : Gamma ((n : ℂ) + 1) = (Real.Gamma ((n : ℝ) + 1) : ℂ) := by
      rw [← Gamma_ofReal]; congr 1; push_cast; rfl
    have hgc : Gamma c = (Real.Gamma ((n : ℝ) + 3 / 2) : ℂ) := by
      rw [← Gamma_ofReal]; congr 1; dsimp [c]; push_cast; rfl
    calc
      _ = A * gaussHypergeometricCoeff (1 / 2) (1 / 2) c k *
          (exp (I * χ) * z₀ ^ k + exp (-I * χ) * z₁ ^ k) := by ring
      _ = _ := by
        rw [hcos]
        simp only [A, hg₁, hgc, gaussHypergeometricCoeff, c, legendreStieltjesTerm,
           ]
        ring
  have hval : A * (exp (I * χ) * ₂F₁ (1 / 2) (1 / 2) c z₀ +
      exp (-I * χ) * ₂F₁ (1 / 2) (1 / 2) c z₁) =
        legendrePolynomialP n (Real.cos θ) := by
    have hf := legendrePolynomialP_eq_stieltjes_hypergeometric n hθ hθπ
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz₀,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz₁,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc] at hf
    rw [hf]
    dsimp [A, χ, z₀, z₁, c]
    ring
  rw [hval] at hsum
  exact hsum.congr_fun (fun k => (hterm k).symm)

end DLMF.OrthogonalPolynomials
