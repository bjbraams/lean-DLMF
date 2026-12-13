/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Elliptic.Basic.Integrals
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.Elliptic.AGM
import DLMF.Elliptic.Complete
import DLMF.Legendre.Connections
import DLMF.Legendre.Laplace
import DLMF.Legendre.Associated.ConjugationAndValues
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Derivatives
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Legendre functions with equal degree and order and elliptic values

The case `μ = -ν` and degrees `±1/2` reduce to elementary powers and complete
elliptic integrals (DLMF 14.5.18–14.5.27). The real complete integrals take the
parameter `m = k²`; complex logarithms retain the principal branch.

## Main results

* `ferrersP_negative_degree_order`.
* `associatedP_negative_degree_order`.
* `ferrersP_half_cos_eq_completeElliptic`.
* `olverQ_neg_half_cosh_eq_completeElliptic`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat

namespace DLMF.Legendre

/-- DLMF 14.5.18: for `0 < θ < π`, `𝖯^{-ν}_ν(cos θ) = (sin θ)^ν/(2^ν Γ(ν+1))`. -/
@[dlmf 14.5.E18]
theorem ferrersP_negative_degree_order (ν : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersP ν (-ν) (Real.cos θ)=(Real.sin θ:ℂ)^ν/(2^ν*Gamma (ν+1)) := by
  set x := Real.cos θ with hxdef
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hx1 : -1 < x := by rw [← Real.cos_pi];
                          exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  have hx2 : x < 1 := by rw [← Real.cos_zero];
                         exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
  have hz : ‖((1:ℂ) - x)/2‖ < 1 := by
    rw [show ((1:ℂ) - x)/2 = (((1-x)/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  rw [ferrersP, show 1 - -ν = ν + 1 by ring,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz]
  by_cases hc : ∀ k : ℕ, ν + 1 ≠ -(k:ℂ)
  · rw [regularizedGaussHypergeometricFun_eq_div_Gamma hc, ordinaryHypergeometric_symm,
      ordinaryHypergeometric_eq_one_sub_neg_cpow (fun k h => hc k (by rw [h, neg_neg])) hz,
      neg_neg]
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 1 - x := by linarith
    rw [show (1:ℂ) - (1 - x)/2 = (((1+x)/2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow_eq_exp (div_pos h1 h2), Complex.ofReal_cpow_eq_exp (by positivity),
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.ofReal_cpow_eq_exp hs,
                                  Complex.ofReal_cpow_eq_exp two_pos,
      Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' two_ne_zero]
    have hsin : Real.log (Real.sin θ) = (Real.log (1+x) + Real.log (1-x))/2 := by
      rw [← Real.log_mul h1.ne' h2.ne', show (1+x)*(1-x) = Real.sin θ^2 by
        rw [hxdef, Real.sin_sq]; ring, Real.log_pow]; push_cast; ring
    rw [hsin]
    have hG : Gamma (ν+1) ≠ 0 := Complex.Gamma_ne_zero (fun m h => hc m (by rw [h]))
    field_simp
    rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
  · push Not at hc
    obtain ⟨k, hk⟩ := hc
    have hG : Gamma (ν+1) = 0 := by rw [hk]; exact Complex.Gamma_neg_nat_eq_zero k
    rw [hG, mul_zero, div_zero,
        ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz, hk,
      regularizedGaussHypergeometric_neg_nat]
    · rw [pochhammer_neg_nat_eq_zero (Nat.lt_succ_self k)]; simp
    · exact mem_cutPlane_of_norm_lt_one hz

/-- The degree-order balanced regularized function `𝐅(ν+1,-ν;ν+1;w) = (1-w)^ν/Γ(ν+1)`
on the cut plane, including the exceptional parameters. -/
theorem regularizedGaussHypergeometric_legendre_neg_degree (ν : ℂ) {w : ℂ} (hw : w ∈ cutPlane) :
    regularizedGaussHypergeometric (ν+1) (-ν) (ν+1) w = (1-w)^ν / Gamma (ν+1) := by
  refine eqOn_cutPlane_of_eqOn_disk (f := regularizedGaussHypergeometric (ν+1) (-ν) (ν+1))
    (g := fun w => (1-w)^ν / Gamma (ν+1)) (analyticOnNhd_regularizedGaussHypergeometric _ _ _)
    (fun w hw => ?_) (fun w hz => ?_) hw
  · exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw).div_const
  · rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz]
    by_cases hc : ∀ k : ℕ, ν + 1 ≠ -(k:ℂ)
    · rw [regularizedGaussHypergeometricFun_eq_div_Gamma hc, ordinaryHypergeometric_symm,
        ordinaryHypergeometric_eq_one_sub_neg_cpow
            (fun k h => hc k (by rw [h, neg_neg])) hz, neg_neg]
    · push Not at hc
      obtain ⟨k, hk⟩ := hc
      have hG : Gamma (ν+1) = 0 := by rw [hk]; exact Complex.Gamma_neg_nat_eq_zero k
      rw [hG, div_zero, ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _
          hz, hk,
        regularizedGaussHypergeometric_neg_nat _ _ _ (mem_cutPlane_of_norm_lt_one hz),
        pochhammer_neg_nat_eq_zero (Nat.lt_succ_self k)]
      simp

/-- DLMF 14.5.19: for `ξ > 0`, `P^{-ν}_ν(cosh ξ) = (sinh ξ)^ν/(2^ν Γ(ν+1))`. -/
@[dlmf 14.5.E19]
theorem associatedP_negative_degree_order (ν : ℂ) {θ : ℝ} (h0 : 0 < θ) :
    associatedP ν (-ν) (Real.cosh θ)=(Real.sinh θ:ℂ)^ν/(2^ν*Gamma (ν+1)) := by
  set z := Real.cosh θ with hzdef
  have hz1 : 1 < z := Real.one_lt_cosh.2 h0.ne'
  have hs : 0 < Real.sinh θ := Real.sinh_pos_iff.2 h0
  have h1 : 0 < z + 1 := by linarith
  have h2 : 0 < z - 1 := by linarith
  have hw : ((1:ℂ) - z)/2 ∈ cutPlane := by
    rw [mem_cutPlane, show (1:ℂ) - (1 - z)/2 = (((1+z)/2 : ℝ) : ℂ) by push_cast; ring]
    exact Or.inl (by simp only [ofReal_re]; linarith)
  rw [associatedP, show 1 - -ν = ν + 1 by ring,
                                            regularizedGaussHypergeometric_legendre_neg_degree ν hw,
    show (1:ℂ) - (1 - z)/2 = (((z+1)/2 : ℝ) : ℂ) by push_cast; ring,
    show (z:ℂ) + 1 = ((z+1:ℝ):ℂ) by push_cast; ring, show (z:ℂ) - 1 =
                                      ((z-1:ℝ):ℂ) by push_cast; ring,
    ← ofReal_log h1.le, ← ofReal_log h2.le,
    Complex.ofReal_cpow_eq_exp (by positivity), show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    Complex.ofReal_cpow_eq_exp hs, Complex.ofReal_cpow_eq_exp two_pos,
        Real.log_div h1.ne' two_ne_zero]
  have hsinh : Real.log (Real.sinh θ) = (Real.log (z+1) + Real.log (z-1))/2 := by
    rw [← Real.log_mul h1.ne' h2.ne', show (z+1)*(z-1) = Real.sinh θ^2 by
      rw [hzdef, Real.sinh_sq]; ring, Real.log_pow]; push_cast; ring
  rw [hsinh]
  by_cases hG : Gamma (ν+1) = 0
  · simp [hG]
  field_simp
  rw [← exp_add, ← exp_add]; congr 1; push_cast; ring

/-- The Ferrers order-zero function as a Gauss function of `sin²(θ/2)`. -/
theorem ferrersP_zero_order_sin_sq (ν : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersP ν 0 (Real.cos θ) = ₂F₁ (ν+1) (-ν) 1 (((Real.sin (θ/2))^2 : ℝ) : ℂ) ∧
      |(Real.sin (θ/2))^2| < 1 := by
  have ht0 : 0 < θ/2 := by positivity
  have hst : 0 < Real.sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hct : 0 < Real.cos (θ/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : Real.cos θ = 1 - 2*Real.sin (θ/2)^2 := by
    rw [show θ = 2*(θ/2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
  have hsq1 : |(Real.sin (θ/2))^2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    have := Real.sin_sq_add_cos_sq (θ/2); nlinarith
  refine ⟨?_, hsq1⟩
  have hz : ‖((1:ℂ) - (Real.cos θ:ℝ))/2‖ < 1 := by
    rw [hcos, show ((1:ℂ) - ((1 - 2*Real.sin (θ/2)^2 : ℝ) : ℂ))/2 = ((Real.sin (θ/2)^2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    exact hsq1
  have hc : ∀ k : ℕ, (1 - 0 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [ferrersP, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc,
    zero_div, cpow_zero, one_mul, sub_zero, Complex.Gamma_one, div_one,
    show ((1:ℂ) - (Real.cos θ:ℝ))/2 = ((Real.sin (θ/2)^2 : ℝ) : ℂ) by rw [hcos]; push_cast; ring]

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E20]
theorem ferrersP_half_cos_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersP (1/2) 0 (Real.cos
        θ)=2/π*(2*(EllipticIntegrals.Real.completeEllipticEOfParameter
        ((Real.sin (θ/2))^2):ℂ)-(EllipticIntegrals.Real.completeEllipticKOfParameter
            ((Real.sin (θ/2))^2):ℂ)) := by
  obtain ⟨h, hm⟩ := ferrersP_zero_order_sin_sq (1/2) h0 hπ
  rw [h, EllipticIntegrals.Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric hm,
    EllipticIntegrals.Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric hm]
  have hz : ‖(((Real.sin (θ/2))^2 : ℝ) : ℂ)‖ < 1 := by
                                                      rw [Complex.norm_real,
                                                        Real.norm_eq_abs]; exact hm
  have hc : ∀ k : ℕ, (1:ℂ) ≠ -(k:ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcon := contiguous_ab (a := (1/2:ℂ)) (b := -(1/2)) (c := 1) hc hz
  have hπ0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [ordinaryHypergeometric_symm (-(1/2)) (1/2)]
  norm_num at hcon ⊢
  field_simp
  linear_combination 2 * hcon

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E21]
theorem ferrersP_neg_half_cos_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersP (-1/2) 0 (Real.cos θ)=2/π*(EllipticIntegrals.Real.completeEllipticKOfParameter
        ((Real.sin (θ/2))^2):ℂ) := by
  obtain ⟨h, hm⟩ := ferrersP_zero_order_sin_sq (-1/2) h0 hπ
  rw [h, EllipticIntegrals.Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric hm]
  have hπ0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  norm_num

/-- `cos θ` lies in `(-1, 1)` for `0 < θ < π`. -/
private lemma cos_mem_Ioo_of_pos_of_lt_pi {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    Real.cos θ ∈ Ioo (-1:ℝ) 1 := by
  constructor
  · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0

/-- DLMF 14.9.10 at order zero, written with the reflected angle `π - θ`. -/
private lemma ferrersQ_zero_order_connection {ν : ℂ} (hν : LegendreQRegular ν 0) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < π) :
    2/π*sin (ν*π)*ferrersQ ν 0 (Real.cos θ) =
      cos (ν*π)*ferrersP ν 0 (Real.cos θ) - ferrersP ν 0 (Real.cos (π-θ)) := by
  have h := ferrersQ_neg_order_eq_ferrersP_neg_order_reflection ν 0 hν (by simpa using hν)
      (cos_mem_Ioo_of_pos_of_lt_pi h0 hπ)
  simp only [sub_zero, neg_zero] at h
  rw [Real.cos_pi_sub]; exact h

/-- `sin((π - θ)/2) = cos(θ/2)`. -/
private lemma sin_half_pi_sub (θ : ℝ) : Real.sin ((π-θ)/2) = Real.cos (θ/2) := by
  rw [show (π-θ)/2 = π/2 - θ/2 by ring, Real.sin_pi_div_two_sub]

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E22]
theorem ferrersQ_half_cos_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersQ (1/2) 0 (Real.cos θ)=(EllipticIntegrals.Real.completeEllipticKOfParameter
        ((Real.cos (θ/2))^2):ℂ)-2*(EllipticIntegrals.Real.completeEllipticEOfParameter
            ((Real.cos (θ/2))^2):ℂ) := by
  have hr : LegendreQRegular (1/2) 0 := by
    intro n h; have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have h := ferrersQ_zero_order_connection hr h0 hπ
  rw [ferrersP_half_cos_eq_completeElliptic (θ := π-θ) (by linarith) (by linarith), sin_half_pi_sub]
      at h
  have hs : sin ((1/2:ℂ)*π) = 1 := by
    rw [show (1/2:ℂ)*π = π/2 by ring, Complex.sin_pi_div_two]
  have hc : cos ((1/2:ℂ)*π) = 0 := by
    rw [show (1/2:ℂ)*π = π/2 by ring, Complex.cos_pi_div_two]
  rw [hs, hc] at h
  have hπ0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  generalize ferrersQ (1/2) 0 (Real.cos θ) = Q at h ⊢
  generalize ferrersP (1/2) 0 (Real.cos θ) = P at h
  field_simp at h
  linear_combination h/2

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E23]
theorem ferrersQ_neg_half_cos_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ferrersQ (-1/2) 0 (Real.cos θ)=(EllipticIntegrals.Real.completeEllipticKOfParameter
        ((Real.cos (θ/2))^2):ℂ) := by
  have hr : LegendreQRegular (-1/2) 0 := by
    intro n h; have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have h := ferrersQ_zero_order_connection hr h0 hπ
  rw [ferrersP_neg_half_cos_eq_completeElliptic (θ := π-θ) (by linarith) (by linarith),
      sin_half_pi_sub] at h
  have hs : sin ((-1/2:ℂ)*π) = -1 := by
    rw [show (-1/2:ℂ)*π = -(π/2) by ring, Complex.sin_neg, Complex.sin_pi_div_two]
  have hc : cos ((-1/2:ℂ)*π) = 0 := by
    rw [show (-1/2:ℂ)*π = -(π/2) by ring, Complex.cos_neg, Complex.cos_pi_div_two]
  rw [hs, hc] at h
  have hπ0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  generalize ferrersQ (-1/2) 0 (Real.cos θ) = Q at h ⊢
  generalize ferrersP (-1/2) 0 (Real.cos θ) = P at h
  field_simp at h
  linear_combination -h/2

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E24]
theorem associatedP_half_cosh_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) :
    associatedP (1/2) 0 (Real.cosh θ)=2/π*Real.exp
        (θ/2)*(EllipticIntegrals.Real.completeEllipticEOfParameter
            ((Real.sqrt (1-Real.exp (-2*θ)))^2):ℂ) := by
  have hc1 : 1 < Real.cosh θ := Real.one_lt_cosh.mpr h0.ne'
  have hsl : (Real.cosh θ : ℂ) - 1 ∈ slitPlane := Or.inl (by simp; linarith)
  set m : ℝ := 1 - Real.exp (-2*θ) with hm
  have he : Real.exp (-2*θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith [Real.exp_pos (-2*θ)]
  rw [Real.sq_sqrt hm0, associatedP_zero_order _ hsl, legendreP_laplace _ hc1.le]
  have hsq : Real.sqrt (Real.cosh θ ^ 2 - 1) = Real.sinh θ := by
    rw [Real.cosh_sq, show Real.sinh θ ^ 2 + 1 - 1 = Real.sinh θ ^ 2 by ring,
      Real.sqrt_sq (Real.sinh_nonneg_iff.mpr h0.le)]
  have hpt : ∀ phi : ℝ,
      (((Real.cosh θ + Real.sqrt (Real.cosh θ ^ 2 - 1) * Real.cos phi : ℝ)) : ℂ) ^ (1/2:ℂ) =
      ((Real.exp (θ/2) * (1 - m * Real.sin (phi/2) ^ 2) ^ (1/2:ℝ) : ℝ) : ℂ) := by
    intro phi
    have hs2 : Real.sin (phi/2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hb : 0 ≤ 1 - m * Real.sin (phi/2) ^ 2 := by nlinarith [sq_nonneg (Real.sin (phi/2))]
    have ha : Real.cosh θ + Real.sqrt (Real.cosh θ ^ 2 - 1) * Real.cos phi =
        Real.exp θ * (1 - m * Real.sin (phi/2) ^ 2) := by
      rw [hsq, hm, Real.cosh_eq, Real.sinh_eq,
        show Real.cos phi = 1 - 2 * Real.sin (phi/2) ^ 2 by
          rw [show phi = 2*(phi/2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf,
        show -2*θ = -θ + -θ by ring, Real.exp_add, Real.exp_neg]
      have := Real.exp_pos θ
      field_simp; ring
    rw [ha, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (mul_nonneg (Real.exp_pos θ).le hb),
      Real.mul_rpow (Real.exp_pos θ).le hb, ← Real.exp_mul, show θ * (1/2) = θ/2 by ring]
  simp_rw [hpt]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => (1 - m * Real.sin t ^ 2) ^ (1/2:ℝ)) two_ne_zero,
    zero_div]
  simp only [EllipticIntegrals.Real.completeEllipticEOfParameter, smul_eq_mul]
  push_cast; ring

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E25]
theorem associatedP_neg_half_cosh_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) :
    associatedP (-1/2) 0
        (Real.cosh θ)=2/(π*Real.cosh (θ/2))*(EllipticIntegrals.Real.completeEllipticKOfParameter
        ((Real.tanh (θ/2))^2):ℂ) := by
  set s := Real.sinh (θ/2)
  set c := Real.cosh (θ/2)
  have hc0 : 0 < c := Real.cosh_pos _
  have hcs : c^2 = 1 + s^2 := by rw [Real.cosh_sq]; ring
  have hcosh : Real.cosh θ = 1 + 2*s^2 := by
    rw [show θ = 2*(θ/2) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have htanh : Real.tanh (θ/2) = s / c := Real.tanh_eq_sinh_div_cosh _
  have hm : |(Real.tanh (θ/2))^2| < 1 := by
    rw [abs_of_nonneg (by positivity), htanh, div_pow, div_lt_one (by positivity), hcs]; linarith
  have hz : ((1:ℂ) - (Real.cosh θ:ℝ))/2 = ((-s^2 : ℝ) : ℂ) := by rw [hcosh]; push_cast; ring
  have hcut : (((-s^2 : ℝ) : ℂ)) ∈ cutPlane := by
    rw [mem_cutPlane]; exact Or.inl (by simp only [sub_re, one_re, ofReal_re]; nlinarith)
  have hq : (((-s^2 : ℝ) : ℂ)) / ((((-s^2 : ℝ) : ℂ)) - 1) = (((Real.tanh (θ/2))^2 : ℝ) : ℂ) := by
    rw [htanh, div_pow, hcs]
    have h1 : (1 + (s:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 1 + s^2).ne'
    have h2 : (-(s:ℂ)^2 - 1) ≠ 0 := by
      intro h; apply h1; linear_combination -h
    push_cast; field_simp; ring
  have hnorm : ‖(((Real.tanh (θ/2))^2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hm
  have hc1 : ∀ k : ℕ, (1 - 0 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [associatedP, zero_div, zero_mul, exp_zero, one_mul, hz,
      regularizedGaussHypergeometric_pfaff _ _ _ hcut, hq,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hnorm,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc1,
    EllipticIntegrals.Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric hm]
  have h1 : (1:ℂ) - ((-s^2:ℝ):ℂ) = ((c^2:ℝ):ℂ) := by rw [hcs]; push_cast; ring
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hπ0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hE : ((c^2:ℝ):ℂ)^(-((-1/2:ℂ)+1)) = 1/c := by
    rw [Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow, eq_div_iff hcC]
    conv_lhs => rhs; rw [show (c:ℂ) = exp (Real.log c : ℂ) by rw [← ofReal_exp, Real.exp_log hc0]]
    rw [← exp_add]; push_cast; ring_nf; exact exp_zero
  rw [h1, hE, show (1:ℂ) - 0 - -(-1/2) = 1/2 by norm_num, show (-1/2:ℂ)+1 = 1/2 by norm_num,
    sub_zero, Complex.Gamma_one]
  field_simp

/-- `₂F₁(1/2, 3/2; 2; q) = 4(K(q) - E(q))/(πq)`, from `dE/dm = (E-K)/(2m)` and DLMF 15.5.1. -/
private lemma hyp_half_three_halves_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ₂F₁ (1/2:ℂ) (3/2) 2 (q:ℂ) = 4/π *
        ((EllipticIntegrals.Real.completeEllipticKOfParameter q:ℂ) -
            EllipticIntegrals.Real.completeEllipticEOfParameter q)/q := by
  have hqn : ‖(q:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hc : ∀ k : ℕ, (1:ℂ) ≠ -k := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hd1 := (hasDerivAt_ordinaryHypergeometric (a := -(1/2)) (b := 1/2) hc hqn).comp_ofReal
  have hd2 :=
    (EllipticIntegrals.Real.hasDerivAt_completeEllipticEOfParameter hq1 hq0.ne').ofReal_comp
  have heq : (fun m : ℝ => (EllipticIntegrals.Real.completeEllipticEOfParameter m : ℂ)) =ᶠ[𝓝 q]
      fun m : ℝ => (π/2:ℂ) * ₂F₁ (-(1/2):ℂ) (1/2) 1 (m:ℂ) := by
    have : ∀ᶠ m in 𝓝 q, |m| < 1 := by
      have : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
      exact (continuous_abs.tendsto q).eventually (gt_mem_nhds this)
    filter_upwards [this] with m hm
    exact EllipticIntegrals.Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric hm
  have hd3 := (hd1.const_mul (π/2:ℂ)).congr_of_eventuallyEq heq
  have hu := hd2.unique hd3
  rw [show -(1/2:ℂ)+1 = 1/2 by norm_num, show (1/2:ℂ)+1 = 3/2 by norm_num,
    show (1:ℂ)+1 = 2 by norm_num] at hu
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  push_cast at hu
  field_simp at hu ⊢
  linear_combination hu

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E26]
theorem olverQ_half_cosh_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) :
    olverQ (1/2) 0 (Real.cosh θ)=2/Real.sqrt π*Real.cosh θ/Real.cosh
        (θ/2)*(EllipticIntegrals.Real.completeEllipticKOfParameter
            ((1/Real.cosh (θ/2))^2):ℂ)-4/Real.sqrt π*Real.cosh
        (θ/2)*(EllipticIntegrals.Real.completeEllipticEOfParameter ((1/Real.cosh (θ/2))^2):ℂ) := by
  set Z := Real.cosh θ
  set k := Real.exp (-θ) with hkdef
  set q := k^2 with hqdef
  have hZ0 : 0 < Z := Real.cosh_pos _
  have hk0 : 0 < k := Real.exp_pos _
  have hk1 : k < 1 := by rw [hkdef, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ hk0.le hk1 two_ne_zero
  have hZq : Z = Real.exp θ * (1 + q) / 2 := by
    show Real.cosh θ = _
    rw [Real.cosh_eq, hqdef, hkdef, ← Real.exp_nat_mul, mul_add, mul_one, ← Real.exp_add];
        push_cast; ring_nf
  have hqn : ‖(q:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have h4 : 4 * (q:ℂ) / (1 + q)^2 = 1/(Z:ℂ)^2 := by
    have hq' : (q:ℂ) * (Real.exp θ : ℂ)^2 = 1 := by
      rw [hqdef, hkdef, ofReal_pow, ← mul_pow, ← ofReal_mul, ← Real.exp_add]; simp
    have h1q : (1 + (q:ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < 1 + q).ne'
    have hE : (Real.exp θ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos θ).ne'
    rw [hZq, ofReal_div, ofReal_mul, ofReal_add, ofReal_one, ofReal_ofNat]
    field_simp; linear_combination 4 * hq'
  have hw : ‖1/(Z:ℂ)^2‖ < 1 := by
    rw [show (1:ℂ)/(Z:ℂ)^2 = ((1/Z^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
    have := Real.one_lt_cosh.2 h0.ne'; nlinarith
  have hc : ∀ k : ℕ, (3/2:ℂ) - 1/2 + 1 ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hwp := quadratic_well_poised_plus hc hqn (by rw [h4]; exact hw)
  rw [h4, show (3/2:ℂ) - 1/2 + 1 = 2 by norm_num, show (3/2:ℂ)/2 = 3/4 by norm_num,
    show ((3/2:ℂ)+1)/2 = 5/4 by norm_num, ordinaryHypergeometric_symm (3/2),
                                  hyp_half_three_halves_two hq0 hq1] at hwp
  have hc1 : ∀ k : ℕ, (1/2 : ℂ) + 3/2 ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hG2 : Gamma (2:ℂ) = 1 := by simp
  rw [olverQ, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc1,
    show (1/2:ℂ) + 0 + 2 = 5/2 by norm_num, show (1/2:ℂ) + 0 + 1 = 3/2 by norm_num,
    show (5/2:ℂ)/2 = 5/4 by norm_num, show (3/2:ℂ)/2 = 3/4 by norm_num,
    show (1/2:ℂ) + 3/2 = 2 by norm_num, hG2, div_one,
    ordinaryHypergeometric_symm (5/4), legendreBranchPower, zero_div, zero_mul, exp_zero, mul_one]
  have h1q : 0 < 1 + q := by linarith
  have hpre : (1:ℂ) / ((2:ℂ)^((1/2:ℂ)+1) * (Z:ℂ)^(3/2:ℂ)) =
      (Real.exp (-3*θ/2) : ℂ) * (((1 + q : ℝ) : ℂ))^(-(3/2:ℂ)) := by
    rw [show (2:ℂ)^((1/2:ℂ)+1) = ((2:ℝ):ℂ)^(3/2:ℂ) by norm_num, Complex.ofReal_cpow_eq_exp two_pos,
      Complex.ofReal_cpow_eq_exp hZ0, Complex.ofReal_cpow_eq_exp h1q, ofReal_exp, ← exp_add,
          ← exp_add, one_div, ← exp_neg,
      hZq, Real.log_div (by positivity) two_ne_zero,
          Real.log_mul (Real.exp_pos _).ne' h1q.ne', Real.log_exp]
    congr 1; push_cast; ring
  rw [ofReal_add, ofReal_one] at hpre
  rw [div_eq_mul_one_div (Real.sqrt π : ℂ), hpre, mul_assoc, mul_assoc, ← hwp]
  -- Landen
  set u := Real.exp (θ/2) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hku : k = (u⁻¹)^2 := by
    rw [hkdef, hu, ← Real.exp_neg, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hsq : Real.sqrt q = k := by rw [hqdef, Real.sqrt_sq hk0.le]
  have hsk : Real.sqrt k = u⁻¹ := by rw [hku, Real.sqrt_sq (by positivity)]
  have hcu : Real.cosh (θ/2) = (u + u⁻¹)/2 := by rw [Real.cosh_eq, hu, Real.exp_neg]
  have hM : (2 * Real.sqrt (Real.sqrt q) / (1 + Real.sqrt q))^2 = (1/Real.cosh (θ/2))^2 := by
    rw [hsq, hsk, hcu, hku]; field_simp
  have hKa := EllipticIntegrals.Real.completeEllipticKOfParameter_landen_ascending hq0.le hq1
  have hEa := EllipticIntegrals.Real.completeEllipticEOfParameter_landen_ascending hq0.le hq1
  rw [hM, hsq] at hKa hEa
  have hZu : Z = (u^2 + (u⁻¹)^2)/2 := by
    show Real.cosh θ = _
    rw [Real.cosh_eq, hu, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul];
        push_cast; ring_nf
  have he3 : Real.exp (-3*θ/2) = (u⁻¹)^3 := by
    rw [hu, ← Real.exp_neg, ← Real.exp_nat_mul]; push_cast; ring_nf
  set A := EllipticIntegrals.Real.completeEllipticKOfParameter ((1/Real.cosh (θ/2))^2)
  set B := EllipticIntegrals.Real.completeEllipticEOfParameter ((1/Real.cosh (θ/2))^2)
  set Kq := EllipticIntegrals.Real.completeEllipticKOfParameter q
  set Eq := EllipticIntegrals.Real.completeEllipticEOfParameter q
  have hK' : Kq = A / (1 + k) := hKa
  have hE' : Eq = (1 + k)/2 * B + (1 - q)/2 * Kq := hEa
  rw [hE', hK', he3, hcu, hZu, hqdef, hku]
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi2 : (Real.sqrt π : ℂ)^2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have huC : (u:ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have h1 : (u:ℂ)^2 + 1 ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < u^2+1).ne'
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  rw [← hpi2]
  field_simp
  ring

/-- Complete elliptic integrals use parameter equal to the square of DLMF modulus. -/
@[dlmf 14.5.E27]
theorem olverQ_neg_half_cosh_eq_completeElliptic {θ : ℝ} (h0 : 0 < θ) :
    olverQ (-1/2) 0 (Real.cosh θ)=2/Real.sqrt π*Real.exp
        (-θ/2)*(EllipticIntegrals.Real.completeEllipticKOfParameter ((Real.exp (-θ))^2):ℂ) := by
  set Z := Real.cosh θ
  set q := (Real.exp (-θ))^2 with hqdef
  have hZ0 : 0 < Z := Real.cosh_pos _
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have : Real.exp (-θ) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    exact pow_lt_one₀ (Real.exp_pos _).le this two_ne_zero
  have hZq : Z = Real.exp θ * (1 + q) / 2 := by
    show Real.cosh θ = _
    rw [Real.cosh_eq, hqdef, ← Real.exp_nat_mul, mul_add, mul_one, ← Real.exp_add];
        push_cast; ring_nf
  have hm : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have hqn : ‖(q:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hm
  have h4 : 4 * (q:ℂ) / (1 + q)^2 = 1/(Z:ℂ)^2 := by
    have hq' : (q:ℂ) * (Real.exp θ : ℂ)^2 = 1 := by
      rw [hqdef, ofReal_pow, ← mul_pow, ← ofReal_mul, ← Real.exp_add]; simp
    have h1q : (1 + (q:ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < 1 + q).ne'
    have hE : (Real.exp θ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos θ).ne'
    rw [hZq, ofReal_div, ofReal_mul, ofReal_add, ofReal_one, ofReal_ofNat]
    field_simp; linear_combination 4 * hq'
  have hw : ‖1/(Z:ℂ)^2‖ < 1 := by
    rw [show (1:ℂ)/(Z:ℂ)^2 = ((1/Z^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
    have := Real.one_lt_cosh.2 h0.ne'; nlinarith
  have hc : ∀ k : ℕ, (1/2:ℂ) - 1/2 + 1 ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hwp := quadratic_well_poised_plus hc hqn (by rw [h4]; exact hw)
  rw [h4, show (1/2:ℂ) - 1/2 + 1 = 1 by norm_num, show (1/2:ℂ)/2 = 1/4 by norm_num,
    show ((1/2:ℂ)+1)/2 = 3/4 by norm_num] at hwp
  have hc1 : ∀ k : ℕ, (-1/2 : ℂ) + 3/2 ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [olverQ, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc1,
    show (-1/2:ℂ) + 0 + 2 = 2*(3/4) by norm_num, show (-1/2:ℂ) + 0 + 1 = 1/2 by norm_num,
    show (2*(3/4:ℂ))/2 = 3/4 by norm_num, show (1/2:ℂ)/2 = 1/4 by norm_num,
    show (-1/2:ℂ) + 3/2 = 1 by norm_num, Complex.Gamma_one, div_one,
    ordinaryHypergeometric_symm (3/4),
        EllipticIntegrals.Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric hm]
  rw [hwp, legendreBranchPower, zero_div, zero_mul, exp_zero, mul_one]
  have h1q : 0 < 1 + q := by linarith
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi2 : (Real.sqrt π : ℂ)^2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpre : (1:ℂ) / ((2:ℂ)^((-1/2:ℂ)+1) * (Z:ℂ)^(1/2:ℂ)) =
      (Real.exp (-θ/2) : ℂ) * (((1 + q : ℝ) : ℂ))^(-(1/2:ℂ)) := by
    rw [show (2:ℂ)^((-1/2:ℂ)+1) = ((2:ℝ):ℂ)^(1/2:ℂ) by norm_num, Complex.ofReal_cpow_eq_exp two_pos,
      Complex.ofReal_cpow_eq_exp hZ0, Complex.ofReal_cpow_eq_exp h1q, ofReal_exp, ← exp_add,
          ← exp_add, one_div, ← exp_neg,
      hZq, Real.log_div (by positivity) two_ne_zero,
          Real.log_mul (Real.exp_pos _).ne' h1q.ne', Real.log_exp]
    congr 1; push_cast; ring
  rw [ofReal_add, ofReal_one] at hpre
  rw [div_eq_mul_one_div (Real.sqrt π : ℂ), hpre]
  field_simp
  linear_combination (((1:ℂ) + q)^(-(1/2:ℂ)) * ₂F₁ (1/4:ℂ) (3/4) 1 (1/(Z:ℂ)^2)) * hpi2

end DLMF.Legendre
