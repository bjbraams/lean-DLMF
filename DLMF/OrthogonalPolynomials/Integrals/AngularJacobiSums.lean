/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Integrals.ConvolutionsAndFourier
import DLMF.OrthogonalPolynomials.Integrals.LaguerreAndHermite
import DLMF.OrthogonalPolynomials.Integrals.GegenbauerAndLegendre
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Explicit
import DLMF.Confluent.Continuation
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Gamma.Pochhammer
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Angular Jacobi sums and the Jacobi double Laplace integral

The angular Jacobi sums, the normalized Gegenbauer polynomials, Gaussian and Beta radial
moments, and the double Laplace integral for Jacobi polynomials (DLMF 18.10.3).

## Main definitions

* `angularJacobiSum`: homogenized symmetric Jacobi coefficients from the binomial formula.

## Main results

* `gegenbauer_normalized_jacobi`, `angularJacobiSum_eq`: the angular sum as a normalized
  Gegenbauer polynomial.
* `jacobi_double_laplace_integral`: DLMF 18.10.3.

## Implementation notes

The double Laplace integral uses the Gegenbauer angular representation, finite Jacobi binomial
coefficients and the square substitution, and retains integrable endpoint singularities.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Bessel

open DLMF.Hypergeometric (Gamma_add_nat_eq_pochhammer_mul_Gamma)

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

section DoubleLaplaceIntegrals

open Set

set_option maxHeartbeats 1000000

/-- Homogenized symmetric Jacobi coefficients from the binomial formula. -/
@[expose]
def angularJacobiSum (β : ℂ) (n : ℕ) (x y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), pochhammer (β + n - k + 1) k / k ! *
    (pochhammer (β + k + 1) (n - k) / (n - k) !) * (-y ^ 2) ^ (n - k) * (x ^ 2) ^ k

/-- `angularJacobiSum` unfolds to its defining formula. -/
theorem angularJacobiSum_def (β : ℂ) (n : ℕ) (x y : ℂ) :
    angularJacobiSum β n x y =
      ∑ k ∈ Finset.range (n + 1), pochhammer (β + n - k + 1) k / k ! *
          (pochhammer (β + k + 1) (n - k) / (n - k) !) * (-y ^ 2) ^ (n - k) * (x ^ 2) ^ k := rfl

/-- A normalized Gegenbauer polynomial is the corresponding normalized symmetric Jacobi polynomial.
-/
theorem gegenbauer_normalized_jacobi {β : ℝ} (hβ : -1 / 2 < β) (n : ℕ) (z : ℂ) :
    ultrasphericalPolynomial (β + 1 / 2) n z / ultrasphericalPolynomial (β + 1 / 2) n 1 =
      jacobiPolynomialP β β n z / jacobiPolynomialP β β n 1 := by
  have hb : -1 < (β : ℂ).re := by simp; linarith
  have hp : pochhammer ((β : ℂ) + 1) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) n
  have hq : pochhammer (2 * ((β : ℂ) + 1 / 2)) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) n
  rw [ultrasphericalPolynomial_eq_jacobiPolynomialP n z (by convert hp using 1 ; congr 1 ; ring),
    ultrasphericalPolynomial_eq_jacobiPolynomialP n 1 (by convert hp using 1 ; congr 1 ; ring)]
  simp only [show (β : ℂ) + 1 / 2 - 1 / 2 = β by ring]
  have hp' : pochhammer ((β : ℂ) + 1 / 2 + 1 / 2) n ≠ 0 := by convert hp using 1 ; congr 1 ; ring
  exact mul_div_mul_left _ _ (div_ne_zero hq hp')

/-- Homogenization of the finite Jacobi binomial sum. -/
theorem angularJacobiSum_eq {β : ℝ} (hβ : -1 / 2 < β) (n : ℕ) {x y : ℝ}
    (hs : 0 < x ^ 2 + y ^ 2) :
    (x ^ 2 + y ^ 2 : ℂ) ^ n * jacobiPolynomialP β β n ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) : ℂ) =
      angularJacobiSum β n x y := by
  have hs0 : (x ^ 2 + y ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [jacobi_binomial_sum (by simp; linarith), angularJacobiSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have h1 : (x ^ 2 - y ^ 2 : ℂ) / (x ^ 2 + y ^ 2) - 1 = 2 * (-((y : ℂ) ^ 2)) / (x ^ 2 + y ^ 2) := by
    field_simp; ring
  have h2 : (x ^ 2 - y ^ 2 : ℂ) / (x ^ 2 + y ^ 2) + 1 = 2 * (x : ℂ) ^ 2 / (x ^ 2 + y ^ 2) := by
    field_simp; ring
  rw [h1, h2, div_pow, div_pow, mul_pow, mul_pow]
  have hpow : (2 : ℂ) ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hk']
  have hspow : (x ^ 2 + y ^ 2 : ℂ) ^ (n - k) * (x ^ 2 + y ^ 2) ^ k = (x ^ 2 + y ^ 2 : ℂ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  linear_combination (pochhammer ((β : ℂ) + n - k + 1) k * pochhammer ((β : ℂ) + k + 1) (n - k) *
    (-((y : ℂ) ^ 2)) ^ (n - k) * ((x : ℂ) ^ 2) ^ k) *
    ((x ^ 2 + y ^ 2 : ℂ) ^ n * hpow - (2 : ℂ) ^ n * hspow)

/-- The angular weight is integrable, including the allowed singular endpoint exponents. -/
theorem angular_weight_integrable {β : ℝ} (hβ : -1 / 2 < β) :
    IntervalIntegrable (fun phi : ℝ => (Real.sin phi : ℂ) ^ (2 * β : ℂ)) volume 0 Real.pi := by
  have h := (integral_sin_rpow_two_mul_sub_one (lam := β + 1 / 2) (by linarith)).1
  have hc : IntervalIntegrable (fun phi : ℝ => ((Real.sin phi ^ (2 * β) : ℝ) : ℂ)) volume
      0 Real.pi := by
    have hh : IntervalIntegrable (fun phi : ℝ => Real.sin phi ^ (2 * β)) volume 0 Real.pi := by
      convert h using 1  ; ring
    exact ⟨hh.1.ofReal, hh.2.ofReal⟩
  apply hc.congr_uIoo
  intro phi hphi
  dsimp only
  rw [Set.uIoo_of_lt Real.pi_pos] at hphi
  rw [show (2 * (β : ℂ)) = ((2 * β : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_cpow (Real.sin_pos_of_pos_of_lt_pi hphi.1 hphi.2).le]

/-- Homogeneous angular Laplace integral, reduced to a finite symmetric Jacobi sum. -/
theorem angular_homogeneous {β : ℝ} (hβ : -1 / 2 < β) (n : ℕ) {x y : ℝ}
    (hs : 0 < x ^ 2 + y ^ 2) :
    (∫ phi : ℝ in (0 : ℝ)..Real.pi,
      ((x : ℂ) ^ 2 - y ^ 2 + 2 * I * x * y * Real.cos phi) ^ n *
        (Real.sin phi : ℂ) ^ (2 * β : ℂ)) =
      (Real.sqrt Real.pi * Gamma (β + 1 / 2 : ℂ) * n ! / Gamma (β + n + 1 : ℂ)) *
        angularJacobiSum β n x y := by
  let q : ℂ := (x + y * I) ^ 2
  have hqnorm : ‖q‖ = x ^ 2 + y ^ 2 := by
    simp only [q, norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hqnorm]; exact hs.ne')
  have hc : Real.cos q.arg = (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) := by
    rw [Complex.cos_arg hq, hqnorm]
    simp [q, pow_two]
  have hsin : Real.sin q.arg = 2 * x * y / (x ^ 2 + y ^ 2) := by
    rw [Complex.sin_arg, hqnorm]
    simp [q, pow_two] ; ring
  have hs0 : (x ^ 2 + y ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hβC : -1 < (β : ℂ).re := by simp; linarith
  have hG0 : Gamma (β + 1 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG1 : Gamma (β + 1 / 2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hP : pochhammer ((β : ℂ) + 1) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) n
  have hF : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hG : Gamma (β + n + 1 : ℂ) = pochhammer ((β : ℂ) + 1) n * Gamma (β + 1 : ℂ) := by
    rw [show (β : ℂ) + n + 1 = ((β : ℂ) + 1) + n by ring]
    exact Gamma_add_nat_eq_pochhammer_mul_Gamma (by simp; linarith) n
  have hL := ultrasphericalPolynomial_laplace_integral (lam := β + 1 / 2) (by linarith) n q.arg
  rw [show ((β + 1 / 2 : ℝ) : ℂ) = (β : ℂ) + 1 / 2 by push_cast; ring,
    gegenbauer_normalized_jacobi hβ] at hL
  have hpow : ∀ phi : ℝ,
      ((x : ℂ) ^ 2 - y ^ 2 + 2 * I * x * y * Real.cos phi) ^ n =
      (x ^ 2 + y ^ 2 : ℂ) ^ n *
        (Real.cos q.arg + I * Real.sin q.arg * Real.cos phi : ℂ) ^ n := by
    intro phi
    rw [← mul_pow, hc, hsin]
    push_cast
    congr 1
    field_simp
  have hW : ∀ phi ∈ Set.uIcc (0 : ℝ) Real.pi,
      (Real.sin phi : ℂ) ^ (2 * β : ℂ) =
        ((Real.sin phi ^ (2 * (β + 1 / 2) - 1) : ℝ) : ℂ) := by
    intro phi hphi
    rw [Set.uIcc_of_le Real.pi_pos.le] at hphi
    rw [show (2 * (β : ℂ)) = ((2 * β : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (Real.sin_nonneg_of_mem_Icc hphi)]
    congr 2
    ring
  have hI : (∫ phi : ℝ in (0 : ℝ)..Real.pi,
      ((x : ℂ) ^ 2 - y ^ 2 + 2 * I * x * y * Real.cos phi) ^ n *
        (Real.sin phi : ℂ) ^ (2 * β : ℂ)) =
      (x ^ 2 + y ^ 2 : ℂ) ^ n * ∫ phi : ℝ in (0 : ℝ)..Real.pi,
      (Real.cos q.arg + I * Real.sin q.arg * Real.cos phi : ℂ) ^ n *
        ((Real.sin phi ^ (2 * (β + 1 / 2) - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro phi hphi
    dsimp only
    rw [hpow, hW phi hphi]
    ring
  rw [hI]
  have hscaled := angularJacobiSum_eq hβ n hs
  have harg : ((Real.cos q.arg : ℝ) : ℂ) = (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) :=
      by rw [hc]; push_cast; rfl
  conv_lhs at hL => rw [harg, jacobiPolynomialP_one ]
  have hGammaArgs : (β + 1 / 2 + 1 / 2 : ℂ) = β + 1 := by ring
  rw [show (β : ℂ) + 1 / 2 + 1 / 2 = β + 1 by ring] at hL
  rw [hG]
  let J : ℂ := ∫ phi : ℝ in (0 : ℝ)..Real.pi,
    (Real.cos q.arg + I * Real.sin q.arg * Real.cos phi : ℂ) ^ n *
      ((Real.sin phi ^ (2 * (β + 1 / 2) - 1) : ℝ) : ℂ)
  change _ = _ * J at hL
  change (x ^ 2 + y ^ 2 : ℂ) ^ n * J = _
  rw [div_div_eq_mul_div, div_mul_eq_mul_div] at hL
  have hLcross := (div_eq_div_iff hP (mul_ne_zero hπ hG1)).mp hL
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero hP hG0)).mpr
  linear_combination (Real.sqrt Real.pi * Gamma (β + 1 / 2 : ℂ) * (n ! : ℂ)) * hscaled -
    ((x ^ 2 + y ^ 2 : ℂ) ^ n) * hLcross

/-- Gaussian radial moments, including integrability at zero. -/
theorem gaussian_radial_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => exp (-(r : ℂ) ^ 2) * (r : ℂ) ^ (2 * s - 1 : ℂ)) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, exp (-(r : ℂ) ^ 2) * (r : ℂ) ^ (2 * s - 1 : ℂ)) =
      (1 / 2) * Gamma (s : ℂ) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (2 * s - 1) * Real.exp (-r ^ 2)) (Ioi 0) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * s - 1) (b := 1)
        (by linarith) (by norm_num) (by norm_num))
  have he : ∀ r : ℝ, 0 < r → exp (-(r : ℂ) ^ 2) * (r : ℂ) ^ (2 * s - 1 : ℂ) =
      ((r ^ (2 * s - 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) := by
    intro r hr
    rw [show (2 * (s : ℂ) - 1) = ((2 * s - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hr.le]
    push_cast
    ring
  refine ⟨(hi.ofReal).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => (he r hr).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_complex_ofReal]
  -- Mathlib's real Gaussian moment theorem fixes the radial Gamma normalization.
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * s - 1) (b := 1)
    (by norm_num) (by linarith) (by norm_num)
  simp only [neg_mul, one_mul, Real.one_rpow,
    show (2 * s - 1 + 1) / 2 = s by ring] at h
  have hr : (∫ x : ℝ in Ioi 0, x ^ (2 * s - 1) * Real.exp (-x ^ 2)) = (1 / 2) * Real.Gamma s := by
    convert h using 1
    congr 1
    funext x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr, Complex.Gamma_ofReal]
  push_cast
  ring

/-- The square map takes the open unit interval bijectively to itself. -/
theorem square_image_Ioo : (fun r : ℝ => r ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  · intro hx
    exact ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx.1,
        (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx.2)⟩,
      Real.sq_sqrt hx.1.le⟩

/-- Beta radial moments after the square substitution; endpoint singularities are retained. -/
theorem beta_radial_moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (2 * a - 1 : ℂ) *
        (1 - (r : ℂ) ^ 2) ^ (b - 1 : ℂ)) volume 0 1 ∧
    (∫ r : ℝ in (0 : ℝ)..1, (r : ℂ) ^ (2 * a - 1 : ℂ) * (1 - (r : ℂ) ^ 2) ^ (b - 1 : ℂ)) =
      (1 / 2) * (Gamma (a : ℂ) * Gamma (b : ℂ) / Gamma (a + b : ℂ)) := by
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (a - 1 : ℂ) * (1 - (u : ℂ)) ^ (b - 1 : ℂ)
  have hf : IntegrableOn f (Ioo 0 1) := by
    exact ((betaIntegral_convergent (by simpa using ha) (by simpa using hb)).1).mono_set
        Ioo_subset_Ioc_self
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioo 0 1) r := by
    intro r _
    simpa only [Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat] using
      (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioo 0 1)
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioo 0 1) := by
    intro r hr t ht hrt
    nlinarith [hr.1, ht.1]
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj f)
  rw [square_image_Ioo] at hi
  have ht : ∀ r ∈ Ioo (0 : ℝ) 1, |2 * r| • f (r ^ 2) =
      2 * ((r : ℂ) ^ (2 * a - 1 : ℂ) * (1 - (r : ℂ) ^ 2) ^ (b - 1 : ℂ)) := by
    intro r hr
    rw [abs_of_pos (by linarith [hr.1]), Complex.real_smul]
    dsimp only [f]
    push_cast
    have hsq : ((r : ℂ) ^ 2) ^ ((a : ℂ) - 1) = (r : ℂ) ^ (2 * ((a : ℂ) - 1)) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast]
      exact (Complex.cpow_mul_ofReal_nonneg hr.1.le 2 ((a : ℂ) - 1)).symm
    rw [hsq]
    rw [show (2 : ℂ) * ((a : ℂ) - 1) = (2 * (a : ℂ) - 1) - 1 by ring,
      cpow_sub _ _ (ofReal_ne_zero.mpr hr.1.ne'), cpow_one]
    field_simp [ofReal_ne_zero.mpr hr.1.ne']
  have hif : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (2 * a - 1 : ℂ) *
      (1 - (r : ℂ) ^ 2) ^ (b - 1 : ℂ)) (Ioo 0 1) := by
    have htwo := (hi.mp hf).congr_fun ht measurableSet_Ioo
    have hh := htwo.const_mul (1 / 2 : ℂ)
    exact hh.congr (Filter.Eventually.of_forall fun r => by dsimp only; ring)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hif, ?_⟩
  -- Mathlib's Jacobian formula also applies to these integrable endpoint singularities.
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj f
  rw [square_image_Ioo, setIntegral_congr_fun measurableSet_Ioo ht, integral_const_mul] at hchange
  have hbval : (∫ u : ℝ in Ioo 0 1, f u) = Gamma (a : ℂ) * Gamma (b : ℂ) / Gamma (a + b : ℂ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hgab : Gamma (a + b : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    apply (eq_div_iff hgab).mpr
    change betaIntegral (a : ℂ) (b : ℂ) * Gamma (a + b : ℂ) = _
    rw [mul_comm]
    exact (Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ)) (by simpa using ha)
        (by simpa using hb)).symm
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hbval] at hchange
  linear_combination -(1 / 2 : ℂ) * hchange

/-- Gamma-normalized finite Jacobi expansion at a real angle. -/
theorem jacobi_half_angle_normalized {α β : ℝ} (hα : -1 < α) (n : ℕ) (θ : ℝ) :
    jacobiPolynomialP α β n (Real.cos θ) / jacobiPolynomialP α β n 1 =
      Gamma (α + 1 : ℂ) * n ! * ∑ k ∈ Finset.range (n + 1),
        pochhammer ((β : ℂ) + k + 1) (n - k) /
          ((k ! : ℂ) * (n - k) ! * Gamma (α + (n - k : ℕ) + 1 : ℂ)) *
        (-((Real.sin (θ / 2) : ℂ) ^ 2)) ^ (n - k) * ((Real.cos (θ / 2) : ℂ) ^ 2) ^ k := by
  have hm : (Real.cos θ : ℂ) - 1 = 2 * (-((Real.sin (θ / 2) : ℂ) ^ 2)) := by
    have h := Real.cos_two_mul (θ / 2)
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact_mod_cast (by nlinarith : Real.cos θ - 1 = 2 * (-(Real.sin (θ / 2) ^ 2)))
  have hp : (Real.cos θ : ℂ) + 1 = 2 * ((Real.cos (θ / 2) : ℂ) ^ 2) := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact_mod_cast (by linarith : Real.cos θ + 1 = 2 * Real.cos (θ / 2) ^ 2)
  have hP : pochhammer ((α : ℂ) + 1) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) n
  rw [jacobi_binomial_sum (by simpa using hα), jacobiPolynomialP_one ]
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hA : 0 < ((α : ℂ) + (n - k : ℕ) + 1).re := by
    simp; linarith [Nat.cast_nonneg (α := ℝ) (n - k)]
  have hG : Gamma (α + (n - k : ℕ) + 1 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos hA
  have h0 : Gamma (α + n + 1 : ℂ) = pochhammer ((α : ℂ) + 1) n * Gamma (α + 1 : ℂ) := by
    rw [show (α : ℂ) + n + 1 = ((α : ℂ) + 1) + n by ring]
    exact Gamma_add_nat_eq_pochhammer_mul_Gamma (by simp; linarith) n
  have h1 : Gamma (α + n + 1 : ℂ) =
      pochhammer ((α : ℂ) + n - k + 1) k * Gamma (α + (n - k : ℕ) + 1 : ℂ) := by
    have h := Gamma_add_nat_eq_pochhammer_mul_Gamma hA k
    convert h using 1 <;> push_cast [Nat.cast_sub hk'] <;> congr 1 <;> ring
  have hratio : pochhammer ((α : ℂ) + n - k + 1) k / pochhammer ((α : ℂ) + 1) n =
      Gamma (α + 1 : ℂ) / Gamma (α + (n - k : ℕ) + 1 : ℂ) := by
    apply (div_eq_div_iff hP hG).mpr
    linear_combination h0 - h1
  have htwo : (2 : ℂ) ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hm, hp, mul_pow, mul_pow, htwo]
  calc
    _ = (pochhammer ((β : ℂ) + k + 1) (n - k) / ((k ! : ℂ) * (n - k) !) * n ! *
        (-((Real.sin (θ / 2) : ℂ) ^ 2)) ^ (n - k) * ((Real.cos (θ / 2) : ℂ) ^ 2) ^ k) *
        (pochhammer ((α : ℂ) + n - k + 1) k / pochhammer ((α : ℂ) + 1) n) := by
      field_simp
    _ = _ := by rw [hratio]; ring

/-- The Laplace-type double integral representation of normalized Jacobi polynomials, for `β < α`
and `-1 / 2 < β` (DLMF 18.10.3): `jacobiPolynomialP α β n (Real.cos θ) / jacobiPolynomialP α β n
1 = 2 * Gamma (α + 1 : ℂ) / (Real.sqrt Real.pi * Gamma (α - β : ℂ) * Gamma (β + 1 / 2 : ℂ)) * ∫
r : ℝ in (0 : ℝ)..1, ∫ phi : ℝ in (0 : ℝ)..Real.pi, ((Real.cos (θ / 2) : ℂ) ^ 2 - r ^ 2 *
(Real.sin (θ / 2) : ℂ) ^ 2 + I * r * Real.sin θ * Real.cos phi) ^ n * (1 - r ^ 2 : ℂ) ^ (α - β -
1 : ℂ) * (r : ℂ) ^ (2 * β + 1 : ℂ) * (Real.sin phi : ℂ) ^ (2 * β : ℂ)`. -/
@[dlmf 18.10.E3]
theorem jacobi_double_laplace_integral {α β : ℝ} (hαβ : β < α) (hβ : -1 / 2 < β)
    (n : ℕ) (θ : ℝ) :
    jacobiPolynomialP α β n (Real.cos θ) / jacobiPolynomialP α β n 1 =
      2 * Gamma (α + 1 : ℂ) / (Real.sqrt Real.pi * Gamma (α - β : ℂ) * Gamma (β + 1 / 2 : ℂ)) *
      ∫ r : ℝ in (0 : ℝ)..1, ∫ phi : ℝ in (0 : ℝ)..Real.pi,
        ((Real.cos (θ / 2) : ℂ) ^ 2 - r ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 +
          I * r * Real.sin θ * Real.cos phi) ^ n *
        (1 - r ^ 2 : ℂ) ^ (α - β - 1 : ℂ) * (r : ℂ) ^ (2 * β + 1 : ℂ) *
        (Real.sin phi : ℂ) ^ (2 * β : ℂ) := by
  let c : ℝ := Real.cos (θ / 2)
  let s : ℝ := Real.sin (θ / 2)
  let K : ℂ := Real.sqrt Real.pi * Gamma (β + 1 / 2 : ℂ) * n ! / Gamma (β + n + 1 : ℂ)
  let D : ℕ → ℂ := fun k => pochhammer ((β : ℂ) + n - k + 1) k / k ! *
    (pochhammer ((β : ℂ) + k + 1) (n - k) / (n - k) !) * (-((s : ℂ) ^ 2)) ^ (n - k) *
        ((c : ℂ) ^ 2) ^ k
  let F : ℕ → ℝ → ℂ := fun k r => (r : ℂ) ^ (2 * ((β : ℂ) + (n - k : ℕ) + 1) - 1) *
    (1 - (r : ℂ) ^ 2) ^ (α - β - 1 : ℂ)
  have hpos (k : ℕ) : 0 < β + (n - k : ℕ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (n - k)
    linarith
  have hF (k : ℕ) : IntervalIntegrable (F k) volume 0 1 ∧
      (∫ r : ℝ in (0 : ℝ)..1, F k r) = (1 / 2) *
        (Gamma (β + (n - k : ℕ) + 1 : ℂ) * Gamma (α - β : ℂ) /
          Gamma (α + (n - k : ℕ) + 1 : ℂ)) := by
    have h := beta_radial_moment (hpos k) (sub_pos.mpr hαβ)
    dsimp only [F]
    convert h using 1 <;> push_cast <;> ring
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hsin : Real.sin θ = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hin (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
      (∫ phi : ℝ in (0 : ℝ)..Real.pi,
        ((c : ℂ) ^ 2 - r ^ 2 * (s : ℂ) ^ 2 + I * r * Real.sin θ * Real.cos phi) ^ n *
        (1 - r ^ 2 : ℂ) ^ (α - β - 1 : ℂ) * (r : ℂ) ^ (2 * β + 1 : ℂ) *
        (Real.sin phi : ℂ) ^ (2 * β : ℂ)) = K * ∑ k ∈ Finset.range (n + 1), D k * F k r := by
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    have hnorm : 0 < c ^ 2 + (r * s) ^ 2 := by
      by_cases hc : c = 0
      · have hs : s ≠ 0 := by intro h; simp [hc, h] at hcs
        rw [hc, zero_pow (by norm_num), zero_add]
        exact sq_pos_of_ne_zero (mul_ne_zero hr.1.ne' hs)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)
    have h := angular_homogeneous hβ n (x := c) (y := r * s) hnorm
    have heq : (∫ phi : ℝ in (0 : ℝ)..Real.pi,
        ((c : ℂ) ^ 2 - r ^ 2 * (s : ℂ) ^ 2 + I * r * Real.sin θ * Real.cos phi) ^ n *
        (1 - r ^ 2 : ℂ) ^ (α - β - 1 : ℂ) * (r : ℂ) ^ (2 * β + 1 : ℂ) *
        (Real.sin phi : ℂ) ^ (2 * β : ℂ)) =
      ((1 - r ^ 2 : ℂ) ^ (α - β - 1 : ℂ) * (r : ℂ) ^ (2 * β + 1 : ℂ)) *
      ∫ phi : ℝ in (0 : ℝ)..Real.pi,
        ((c : ℂ) ^ 2 - (r * s : ℝ) ^ 2 + 2 * I * c * ((r * s : ℝ) : ℂ) * Real.cos phi) ^ n *
          (Real.sin phi : ℂ) ^ (2 * β : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro phi _
      dsimp only
      rw [hsin]
      push_cast
      have he : (c : ℂ) ^ 2 - r ^ 2 * (s : ℂ) ^ 2 + I * r * ((2 * s * c : ℝ) : ℂ) * Real.cos phi =
          (c : ℂ) ^ 2 - ((r * s : ℝ) : ℂ) ^ 2 + 2 * I * c * ((r * s : ℝ) : ℂ) * Real.cos phi := by
        push_cast
        ring
      push_cast at he
      rw [he]
      ring
    rw [heq, h]
    simp only [angularJacobiSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hp : (r : ℂ) ^ (2 * β + 1 : ℂ) * (r : ℂ) ^ (2 * (n - k)) =
        (r : ℂ) ^ (2 * ((β : ℂ) + (n - k : ℕ) + 1) - 1) := by
      rw [← cpow_natCast, ← cpow_add _ _ hr0]
      congr 1
      push_cast
      ring
    dsimp only [K, D, F]
    push_cast
    rw [mul_pow, neg_pow, mul_pow, ← pow_mul]
    linear_combination
      (Real.sqrt Real.pi * Gamma (β + 1 / 2 : ℂ) * n ! / Gamma (β + n + 1 : ℂ) *
        (pochhammer ((β : ℂ) + n - k + 1) k / k !) *
        (pochhammer ((β : ℂ) + k + 1) (n - k) / (n - k) !) * (-1) ^ (n - k) *
        ((s : ℂ) ^ 2) ^ (n - k) * ((c : ℂ) ^ 2) ^ k * (1 - (r : ℂ) ^ 2) ^ (α - β - 1 : ℂ)) * hp
  have houter : (∫ r : ℝ in (0 : ℝ)..1, ∫ phi : ℝ in (0 : ℝ)..Real.pi,
        ((c : ℂ) ^ 2 - r ^ 2 * (s : ℂ) ^ 2 + I * r * Real.sin θ * Real.cos phi) ^ n *
        (1 - r ^ 2 : ℂ) ^ (α - β - 1 : ℂ) * (r : ℂ) ^ (2 * β + 1 : ℂ) *
        (Real.sin phi : ℂ) ^ (2 * β : ℂ)) =
      K * ∑ k ∈ Finset.range (n + 1), D k *
        ((1 / 2) * (Gamma (β + (n - k : ℕ) + 1 : ℂ) * Gamma (α - β : ℂ) /
          Gamma (α + (n - k : ℕ) + 1 : ℂ))) := by
    have hfi (k : ℕ) : IntegrableOn (F k) (Set.Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hF k).1
    have hval (k : ℕ) : (∫ r : ℝ in Set.Ioo 0 1, F k r) = (1 / 2) *
        (Gamma (β + (n - k : ℕ) + 1 : ℂ) * Gamma (α - β : ℂ) /
          Gamma (α + (n - k : ℕ) + 1 : ℂ)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact (hF k).2
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hin, integral_const_mul,
      integral_finsetSum _ fun k _ => (hfi k).const_mul _]
    simp only [integral_const_mul]
    simp_rw [hval]
  rw [show (Real.cos (θ / 2) : ℂ) = (c : ℂ) from rfl,
    show (Real.sin (θ / 2) : ℂ) = (s : ℂ) from rfl, houter,
    jacobi_half_angle_normalized (by linarith : -1 < α)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hA : 0 < ((β : ℂ) + (n - k : ℕ) + 1).re := by simpa using hpos k
  have hg : Gamma (β + n + 1 : ℂ) =
      pochhammer ((β : ℂ) + n - k + 1) k * Gamma (β + (n - k : ℕ) + 1 : ℂ) := by
    have h := Gamma_add_nat_eq_pochhammer_mul_Gamma hA k
    convert h using 1 <;> push_cast [Nat.cast_sub hk'] <;> congr 1 <;> ring
  have hG : Gamma (β + n + 1 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hGr : Gamma (α + (n - k : ℕ) + 1 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp; linarith [Nat.cast_nonneg (α := ℝ) (n - k)])
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓ : Gamma (β + 1 / 2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓ' : Gamma (((β : ℂ) * 2 + 1) / 2) ≠ 0 := by
    convert hΓ using 1 ; congr 1 ; ring
  have hΓab : Gamma (α - β : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hf (j : ℕ) : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  dsimp only [K, D, c, s]
  field_simp [hf k, hf (n - k), hf n, hΓ, hΓ', hG, hGr, hΓab, hπ]
  linear_combination (Gamma (α + 1 : ℂ) * pochhammer ((β : ℂ) + k + 1) (n - k) *
    (-((Real.sin (θ / 2) : ℂ) ^ 2)) ^ (n - k) * ((Real.cos (θ / 2) : ℂ) ^ 2) ^ k) * hg

end DoubleLaplaceIntegrals

end DLMF.OrthogonalPolynomials

end

end
