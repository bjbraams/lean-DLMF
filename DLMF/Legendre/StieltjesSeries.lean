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
public import DLMF.Legendre.StieltjesTerms

/-!
# Stieltjes expansions of Legendre polynomials

The Stieltjes expansion of Legendre polynomials (Temme §6.8.4). The identification of the
hypergeometric kernel with the Ferrers function and the Stieltjes terms live in
`DLMF.Legendre.StieltjesTerms`. The two Gauss series
 give convergence of the cosine expansion in their overlap region.
Mathlib's vector-valued Taylor theorem, applied uniformly to compact kernel families,
and exact beta moments give all finite Stieltjes remainders away from the angular endpoints.

## Main results

* `legendrePolynomialP_eq_stieltjes_hypergeometric`: the continued hypergeometric identity.
* `hasSum_legendreStieltjesTerm`: convergence of the full cosine series in its overlap region.
* `legendrePolynomialP_stieltjes_uniform`: every finite compact-uniform expansion.
-/

public noncomputable section
open Complex Filter Set Finset MeasureTheory DLMF.Hypergeometric DLMF.OrthogonalPolynomials
open scoped Real Topology ComplexConjugate
namespace DLMF.Legendre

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

namespace LegendreStieltjes

/-- The two Stieltjes arguments as unimodular phases divided by `2 sin θ`. -/
private theorem disk_arguments {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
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

/-- The two phased powers combine to the cosine summand of the Stieltjes series. -/
private theorem cosine_summand (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    exp (I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        ((1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k +
      exp (-I * (((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4)) *
        ((1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2) ^ k =
      2 * (Real.cos (((n : ℝ) + k + 1 / 2) * θ -
        ((k : ℝ) + 1 / 2) * Real.pi / 2) : ℂ) / (2 * (Real.sin θ : ℂ)) ^ k := by
  obtain ⟨hz0, hz1⟩ := disk_arguments hθ hθπ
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

/-- The beta moments `∫₀¹ t^(k-1/2) (1-t)^n dt = Γ(k+1/2) Γ(n+1) / Γ(n+k+3/2)`. -/
private theorem beta_moment (n k : ℕ) :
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

/-- Euler's integral (DLMF 15.6.1) for the Stieltjes Gauss function on the cut plane. -/
private theorem euler_integral_eq (n : ℕ) {z : ℂ} (hz : z ∈ cutPlane) :
    Gamma (1 / 2) * Gamma ((n : ℂ) + 1) *
        regularizedGaussHypergeometric (1 / 2) (1 / 2) (n + 3 / 2) z =
      ∫ t : ℝ in (0 : ℝ)..1, ((t ^ (((0 : ℕ) : ℝ) - 1 / 2) * (1 - t) ^ n : ℝ) : ℂ) *
        (1 - z * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral
      (a := (1 / 2 : ℂ)) (b := (1 / 2 : ℂ)) (c := (n : ℂ) + 3 / 2)
      (by norm_num) (by norm_num; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hz,
      regularizedGaussHypergeometricIntegral]
    have hsub : (n : ℂ) + 3 / 2 - 1 / 2 = n + 1 := by ring
    rw [hsub, mul_inv_cancel_left₀]
    · apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      dsimp only [eulerKernel]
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

/-- A Taylor bound for `(1 - z t)^(-1/2)` gives the Stieltjes remainder of the Gauss
function through Euler's integral and the beta moments. -/
private theorem gauss_beta_remainder (n N : ℕ) {z : ℂ} (hz : z ∈ cutPlane)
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
    have h := (beta_moment n k).1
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
        ∫ t : ℝ in (0 : ℝ)..1, F t := euler_integral_eq n hz
  have hL (k : ℕ) : (∫ t : ℝ in (0 : ℝ)..1, L k t) = d k *
      ((Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
        Real.Gamma ((n : ℝ) + k + 3 / 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [(beta_moment n k).2]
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
        · exact (beta_moment n N).1.const_mul C
      _ = _ := by rw [intervalIntegral.integral_const_mul, (beta_moment n N).2]
  have hSi : IntervalIntegrable (fun t => ∑ k ∈ range N, L k t) volume 0 1 := by
    convert IntervalIntegrable.sum (range N) (fun k _ => hLi k) using 1
    ext t
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_sub hFi hSi,
    intervalIntegral.integral_finsetSum (fun k _ => hLi k)] at hbound
  simp_rw [hL] at hbound
  rw [← hF] at hbound
  exact hbound

/-- Each pair of moment terms is the `k`-th Stieltjes summand. -/
private theorem coefficient_moment (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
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
  have hcos := cosine_summand n k hθ hθπ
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

/-- A uniform Taylor bound for the kernel `(1 - z t)^(-1/2)` over compact angle families. -/
private theorem compact_kernel_taylor {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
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

/-- The Gamma ratio `Γ(n+1)/Γ(n+N+3/2)` is `O(n^(-N-1/2))`. -/
private theorem Gamma_ratio_bound (N : ℕ) :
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

/-- The Stieltjes remainder at one angle, from the kernel Taylor bound at `σ = ±1` and a
bound on the amplitude. -/
private theorem norm_remainder_le (n N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {C D : ℝ} (hD : 0 < D)
    (hTaylor : ∀ σ ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - ((1 + (σ : ℂ) * I * Real.cos θ / Real.sin θ) / 2) * (t : ℂ)) ^
          (-(1 / 2 : ℂ)) - ∑ k ∈ Finset.range N,
        (ascPochhammer ℂ k).eval (1 / 2) / (k.factorial : ℂ) *
          (((1 + (σ : ℂ) * I * Real.cos θ / Real.sin θ) / 2) * (t : ℂ)) ^ k‖ ≤
            C * t ^ N)
    (hamp : |Real.sqrt (2 / (Real.pi * Real.sin θ))| ≤ D) :
    ‖legendrePolynomialP n (Real.cos θ) - ∑ k ∈ range N, legendreStieltjesTerm n θ k‖ ≤
      D * C * Real.Gamma ((N : ℝ) + 1 / 2) / Real.Gamma (1 / 2) *
        (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + N + 3 / 2)) := by
  let G := Real.Gamma (1 / 2)
  let H := Real.Gamma ((N : ℝ) + 1 / 2)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  let z₀ : ℂ := (1 - I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let z₁ : ℂ := (1 + I * (Real.cos θ : ℂ) / Real.sin θ) / 2
  let χ : ℂ := ((n : ℂ) + 1 / 2) * θ - (Real.pi : ℂ) / 4
  let Q : ℂ := (Real.sqrt (2 / (Real.pi * Real.sin θ)) : ℂ) / (2 * Gamma (1 / 2))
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
    apply gauss_beta_remainder n N (C := C) hz₀
    intro t ht
    have hp := hTaylor (-1) (by norm_num) t ht
    rw [hArg₀] at hp
    exact hp
  have hE₁ : ‖E z₁‖ ≤ C * M N := by
    apply gauss_beta_remainder n N (C := C) hz₁
    intro t ht
    have hp := hTaylor 1 (by norm_num) t ht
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
    have hc := coefficient_moment n k hθ0 hθπ
    dsimp [Q, χ, z₀, z₁, M]
    rw [← hc]
    ring
  have herror : legendrePolynomialP n (Real.cos θ) -
      ∑ k ∈ range N, legendreStieltjesTerm n θ k =
        Q * (exp (I * χ) * E z₀ + exp (-I * χ) * E z₁) := by
    rw [hsum, legendrePolynomialP_eq_stieltjes_hypergeometric n hθ0 hθπ]
    dsimp [Q, E, χ]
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
    exact div_le_div_of_nonneg_right hamp (by positivity)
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
      dsimp [M, H, G]
      ring

end LegendreStieltjes

set_option maxHeartbeats 2000000 in
/-- Uniform finite Stieltjes expansion, Temme §6.8.4. -/
theorem legendrePolynomialP_stieltjes_uniform {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
      ∀ θ ∈ Set.Icc δ (Real.pi - δ),
        ‖legendrePolynomialP n (Real.cos θ) - ∑ k ∈ range N, legendreStieltjesTerm n θ k‖ ≤
          C * (n : ℝ) ^ (-(N : ℝ) - 1 / 2) := by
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
  obtain ⟨C, hC, hTaylor⟩ := LegendreStieltjes.compact_kernel_taylor hδ N
  obtain ⟨R, hR, A, hA, hGamma⟩ := LegendreStieltjes.Gamma_ratio_bound N
  let G := Real.Gamma (1 / 2)
  let H := Real.Gamma ((N : ℝ) + 1 / 2)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  have hH : 0 < H := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨D * C * H / G * R,
    mul_pos (div_pos (mul_pos (mul_pos hD hC) hH) hG) hR, A, hA, fun n hn θ hθS => ?_⟩
  obtain ⟨hθ0, hθπ⟩ := hθ θ hθS
  calc
    _ ≤ D * C * H / G *
        (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + N + 3 / 2)) :=
      LegendreStieltjes.norm_remainder_le n N hθ0 hθπ hD (hTaylor θ hθS) (hampB θ hθS)
    _ ≤ D * C * H / G * (R * (n : ℝ) ^ (-(N : ℝ) - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (hGamma n hn) (by positivity)
    _ = _ := by ring

/-- The Stieltjes expansion also converges in its overlap region,
Temme §6.8.4. -/
theorem hasSum_legendreStieltjesTerm (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi) (hconv : 1 < 2 * Real.sin θ) :
    HasSum (legendreStieltjesTerm n θ) (legendrePolynomialP n (Real.cos θ)) := by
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
  have hz₀ : ‖z₀‖ < 1 := hz z₀ (Or.inl (LegendreStieltjes.disk_arguments hθ hθπ).1)
  have hz₁ : ‖z₁‖ < 1 := hz z₁ (Or.inr (LegendreStieltjes.disk_arguments hθ hθπ).2)
  have hc : ∀ k : ℕ, c ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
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
    have hcos := LegendreStieltjes.cosine_summand n k hθ hθπ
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

end DLMF.Legendre
