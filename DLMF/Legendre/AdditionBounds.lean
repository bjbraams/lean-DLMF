/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

public import DLMF.Legendre.FourierCoefficients
public import DLMF.OrthogonalPolynomials.LegendreAddition
public import DLMF.Legendre.Basic.Harmonics
public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Legendre.Harmonics
import DLMF.Legendre.Integrals.ExteriorGreen
import DLMF.Legendre.FourierEstimates
import DLMF.Legendre.IntegralRepresentations.Ferrers
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Laplace
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Legendre.FirstKindProperties
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import DLMF.Hypergeometric.IntegralRepresentations
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Legendre.Basic.Properties
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Bounds and the hyperbolic argument for the Legendre addition theorems

Bounds for Legendre functions on `(1, ∞)`, the hyperbolic argument of the addition theorems,
and the hyperbolic addition theorem DLMF 14.18.4.

## Main definitions

* `AdditionTheorem.hyperbolicArg`: the argument `cosh ξ₁ cosh ξ₂ - sinh ξ₁ sinh ξ₂ cos t` of the
  hyperbolic addition theorem.

## Main results

* `AdditionTheorem.norm_legendreP_le`, `AdditionTheorem.norm_associatedP_nat_le`,
  `AdditionTheorem.norm_associatedP_neg_le`: Laplace-type bounds on `(1, ∞)`:
  `|P_ν(x)| ≤ (2x)^{|Re ν|}` from Laplace's first integral, and bounds from 14.12.7 and from
  the fractional integral 14.12.5.
* `AdditionTheorem.coeff_kernel`, `AdditionTheorem.hyperbolic_nat`: Fourier coefficients of the
  finite Legendre angular kernel, giving the integer-degree identity.
* `AdditionTheorem.hyperbolic_coeff_eq`, `associatedP_addition`: the Fourier
  coefficients of `φ ↦ P_ν(cosh ξ₁ cosh ξ₂ - sinh ξ₁ sinh ξ₂ cos φ)` for all complex `ν`, and DLMF
  14.18.4.

-/

public noncomputable section
open Complex Filter Set MeasureTheory DLMF.Hypergeometric DLMF
open scoped Real Topology Nat

namespace DLMF.Legendre

/-- A power of a number in `[B⁻¹, B]`, `B ≥ 1`, is at most `B^{|r|}`. -/
theorem AdditionTheorem.rpow_le {b B r : ℝ} (hb : 0 < b) (h1 : B⁻¹ ≤ b) (h2 : b ≤ B) :
    b ^ r ≤ B ^ |r| := by
  have hB : 0 < B := hb.trans_le h2
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; exact Real.rpow_le_rpow hb.le h2 hr
  · rw [abs_of_neg hr, show b ^ r = (b⁻¹) ^ (-r) by
      rw [Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, neg_neg]]
    exact Real.rpow_le_rpow (inv_pos.2 hb).le (by
      rw [inv_le_comm₀ hb hB]; exact h1) (by linarith)

/-- The Laplace base `x + √(x²-1) cos u` lies in `[(2x)⁻¹, 2x]` for `x ≥ 1`. -/
theorem AdditionTheorem.laplace_base_mem {x : ℝ} (hx : 1 ≤ x) (u : ℝ) :
    0 < x + Real.sqrt (x ^ 2 - 1) * Real.cos u ∧
    (2 * x)⁻¹ ≤ x + Real.sqrt (x ^ 2 - 1) * Real.cos u ∧
    x + Real.sqrt (x ^ 2 - 1) * Real.cos u ≤ 2 * x := by
  set s := Real.sqrt (x ^ 2 - 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsx : s < x := by nlinarith
  have hc1 := Real.cos_le_one u
  have hc2 := Real.neg_one_le_cos u
  have hlow : x - s ≤ x + s * Real.cos u := by nlinarith
  have hxs : 0 < x - s := by linarith
  have hprod : (x - s) * (x + s) = 1 := by nlinarith
  refine ⟨by linarith, ?_, by nlinarith⟩
  refine le_trans ?_ hlow
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- `associatedP ν 0 = legendreP ν` on `[1, ∞)`. -/
theorem AdditionTheorem.associatedP_zero {ν : ℂ} {x : ℝ} (hx : 1 ≤ x) :
    associatedP ν 0 x = legendreP ν x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h
    rw [ofReal_one, legendreP_one]
    simp only [associatedP, zero_div, zero_mul, exp_zero, one_mul, sub_zero, sub_self]
    rw [regularizedGaussHypergeometric_zero_of_regular]
    · simp
    · intro k hk
      have := congrArg Complex.re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  · exact associatedP_zero_order ν (LaplaceIntegrals.one_lt_mem h)

/-- Laplace bound `|P_ν(x)| ≤ (2x)^{|Re ν|}` for real `x ≥ 1`. -/
theorem AdditionTheorem.norm_legendreP_le (ν : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖legendreP ν x‖ ≤ (2 * x) ^ |ν.re| := by
  rw [legendreP_laplace ν hx, norm_mul]
  have hI : ‖∫ u in (0:ℝ)..π, (((x + Real.sqrt (x ^ 2 - 1) * Real.cos u : ℝ)) : ℂ) ^ ν‖ ≤
      (2 * x) ^ |ν.re| * |π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    obtain ⟨h0, h1, h2⟩ := AdditionTheorem.laplace_base_mem hx u
    rw [norm_cpow_eq_rpow_re_of_pos h0]
    exact AdditionTheorem.rpow_le h0 h1 h2
  have hπ := Real.pi_pos
  rw [sub_zero, abs_of_pos hπ] at hI
  rw [show ‖(1:ℂ) / π‖ = 1 / π by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]]
  calc 1 / π * ‖∫ u in (0:ℝ)..π, (((x + Real.sqrt (x ^ 2 - 1) * Real.cos u : ℝ)) : ℂ) ^ ν‖
      ≤ 1 / π * ((2 * x) ^ |ν.re| * π) := by gcongr
    _ = (2 * x) ^ |ν.re| := by field_simp

/-- Bound for nonnegative integer order on `(1, ∞)` from 14.12.7. -/
theorem AdditionTheorem.norm_associatedP_nat_le (ν : ℂ) (m : ℕ) {x : ℝ} (hx : 1 < x) :
    ‖associatedP ν m x‖ ≤ ‖pochhammer (ν + 1) m‖ * (2 * x) ^ |ν.re| := by
  rw [associatedP_fourier_integral ν m hx, norm_mul, norm_div]
  have hI : ‖∫ θ : ℝ in (0:ℝ)..π, (x + Real.sqrt (x ^ 2 - 1) * Real.cos θ : ℂ) ^ ν *
      Real.cos (m * θ)‖ ≤ (2 * x) ^ |ν.re| * |π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    obtain ⟨h0, h1, h2⟩ := AdditionTheorem.laplace_base_mem hx.le u
    rw [norm_mul, show (x + Real.sqrt (x ^ 2 - 1) * Real.cos u : ℂ) =
      ((x + Real.sqrt (x ^ 2 - 1) * Real.cos u : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_real, Real.norm_eq_abs]
    calc (x + Real.sqrt (x ^ 2 - 1) * Real.cos u) ^ ν.re * |Real.cos (m * u)|
        ≤ (2 * x) ^ |ν.re| * 1 := by
          gcongr
          · exact AdditionTheorem.rpow_le h0 h1 h2
          · exact Real.abs_cos_le_one _
      _ = _ := mul_one _
  have hπ := Real.pi_pos
  rw [sub_zero, abs_of_pos hπ] at hI
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  calc ‖pochhammer (ν + 1) m‖ / π * ‖∫ θ : ℝ in (0:ℝ)..π,
        (x + Real.sqrt (x ^ 2 - 1) * Real.cos θ : ℂ) ^ ν * Real.cos (m * θ)‖
      ≤ ‖pochhammer (ν + 1) m‖ / π * ((2 * x) ^ |ν.re| * π) := by gcongr
    _ = _ := by field_simp

/-- Bound for negative integer order on `(1, ∞)` from the fractional integral 14.12.5. -/
theorem AdditionTheorem.norm_associatedP_neg_le (ν : ℂ) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 1 < x) :
    ‖associatedP ν (-(m:ℂ)) x‖ ≤ ‖((x:ℂ) ^ 2 - 1) ^ (-(m:ℂ) / 2) / Gamma m‖ *
      ((2 * x) ^ |ν.re| * (x - 1) ^ (m - 1) * (x - 1)) := by
  have hm' : (0:ℝ) < (m:ℂ).re := by simp; exact_mod_cast hm
  rw [associatedP_fractional_integral hm' ν hx, norm_mul]
  gcongr
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := x)
    (C := (2 * x) ^ |ν.re| * (x - 1) ^ (m - 1))
    (f := fun t : ℝ => associatedP ν 0 t * ((x:ℂ) - t) ^ ((m:ℂ) - 1)) (fun t ht => by
      rw [uIoc_of_le hx.le] at ht
      rw [norm_mul, AdditionTheorem.associatedP_zero ht.1.le, show (m:ℂ) - 1 = ((m - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub hm]; simp, cpow_natCast, norm_pow]
      gcongr
      · exact (AdditionTheorem.norm_legendreP_le ν ht.1.le).trans
          (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (abs_nonneg _))
      · rw [show (x:ℂ) - t = ((x - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.1])
  rwa [abs_of_pos (by linarith : (0:ℝ) < x - 1)] at hI

/-- `|(ν+1)_m| ≤ m! e^m e^{|ν|}`. -/
theorem AdditionTheorem.norm_pochhammer_le (ν : ℂ) (m : ℕ) :
    ‖pochhammer (ν + 1) m‖ ≤ m ! * Real.exp m * Real.exp ‖ν‖ := by
  have h1 : ‖pochhammer (ν + 1) m‖ ≤ (‖ν‖ + m) ^ m := by
    have key : ∀ k : ℕ, k ≤ m → ‖pochhammer (ν + 1) k‖ ≤ (‖ν‖ + m) ^ k := by
      intro k
      induction k with
      | zero => intro _; simp [pochhammer_zero]
      | succ k ih =>
        intro hk
        rw [pochhammer_succ, norm_mul, pow_succ]
        gcongr
        · exact ih (by omega)
        · calc ‖ν + 1 + k‖ ≤ ‖ν‖ + ‖(1:ℂ) + k‖ := by
                rw [add_assoc]; exact norm_add_le _ _
            _ ≤ ‖ν‖ + m := by
                gcongr
                rw [show (1:ℂ) + k = ((1 + k : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
                exact_mod_cast (by omega : 1 + k ≤ m)
    exact key m le_rfl
  have h2 := Real.pow_div_factorial_le_exp (x := ‖ν‖ + m) (by positivity) m
  have hf : (0:ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, Real.exp_add] at h2
  calc ‖pochhammer (ν + 1) m‖ ≤ (‖ν‖ + m) ^ m := h1
    _ ≤ Real.exp ‖ν‖ * Real.exp m * m ! := h2
    _ = _ := by ring

/-- A real number below `1` lies in the cut plane. -/
theorem AdditionTheorem.ofReal_mem_cutPlane {r : ℝ} (hr : r < 1) : (r : ℂ) ∈ cutPlane := by
  rw [mem_cutPlane]; left; simp; linarith

/-- The argument `cosh ξ₁ cosh ξ₂ - sinh ξ₁ sinh ξ₂ cos t` of the hyperbolic addition theorem. -/
@[expose]
def AdditionTheorem.hyperbolicArg (ξ₁ ξ₂ t : ℝ) : ℝ :=
  Real.cosh ξ₁ * Real.cosh ξ₂ - Real.sinh ξ₁ * Real.sinh ξ₂ * Real.cos t

/-- The defining equation of `hyperbolicArg`. -/
theorem AdditionTheorem.hyperbolicArg_def (ξ₁ ξ₂ t : ℝ) :
    hyperbolicArg ξ₁ ξ₂ t = Real.cosh ξ₁ * Real.cosh ξ₂ - Real.sinh ξ₁ * Real.sinh ξ₂ * Real.cos t
      :=
  rfl

/-- For `ξ₁, ξ₂ ≥ 0` and real `t`, `1 ≤ AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t ≤ cosh (ξ₁ + ξ₂)`. -/
theorem AdditionTheorem.hyperbolicArg_mem {ξ₁ ξ₂ : ℝ} (h1 : 0 ≤ ξ₁) (h2 : 0 ≤ ξ₂) (t : ℝ) :
    1 ≤ AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t ∧ AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t ≤
        Real.cosh (ξ₁ + ξ₂) := by
  have hs : 0 ≤ Real.sinh ξ₁ * Real.sinh ξ₂ :=
    mul_nonneg (Real.sinh_nonneg_iff.2 h1) (Real.sinh_nonneg_iff.2 h2)
  have hc1 := Real.cos_le_one t
  have hc2 := Real.neg_one_le_cos t
  have hsub := Real.one_le_cosh (ξ₁ - ξ₂)
  rw [Real.cosh_sub] at hsub
  rw [Real.cosh_add]
  unfold AdditionTheorem.hyperbolicArg
  constructor <;> nlinarith

/-- The order-zero Legendre function along `AdditionTheorem.hyperbolicArg` is `C²` in the angle. -/
theorem AdditionTheorem.hyperbolicArg_contDiff (ν : ℂ) {ξ₁ ξ₂ : ℝ} (h1 : 0 ≤ ξ₁) (h2 : 0 ≤ ξ₂) :
    ContDiff ℝ 2 (fun t : ℝ => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) := by
  have hG : DifferentiableOn ℂ
      (fun z => regularizedGaussHypergeometric (ν + 1) (-ν) 1 z) cutPlane :=
    DifferentiableOn.regularizedGaussHypergeometric (differentiableOn_const _)
        (differentiableOn_const _)
      (differentiableOn_const _) differentiableOn_id fun w hw => hw
  have hG2 : ContDiffOn ℝ 2 (fun z => regularizedGaussHypergeometric (ν + 1) (-ν) 1 z) cutPlane :=
    (hG.contDiffOn isOpen_cutPlane).restrict_scalars ℝ
  have hh : ContDiff ℝ 2
      (fun t : ℝ => (((1 - AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t) / 2 : ℝ) : ℂ)) := by
    refine ofRealCLM.contDiff.comp ?_
    unfold AdditionTheorem.hyperbolicArg
    exact (contDiff_const.sub
        (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))).div_const 2
  have := hG2.comp_contDiff hh fun t =>
    AdditionTheorem.ofReal_mem_cutPlane
        (by linarith [(AdditionTheorem.hyperbolicArg_mem h1 h2 t).1])
  convert this using 1
  funext t
  simp only [Function.comp, ExteriorGreen.associatedP_eq]
  congr 1; push_cast; ring

/-- Order-zero values along `AdditionTheorem.hyperbolicArg` are bounded by
`(2 cosh (ξ₁+ξ₂))^{|Re ν|}`. -/
theorem AdditionTheorem.hyperbolicArg_norm_le (ν : ℂ) {ξ₁ ξ₂ : ℝ} (h1 : 0 ≤ ξ₁)
    (h2 : 0 ≤ ξ₂) (t : ℝ) :
    ‖associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)‖ ≤
        (2 * Real.cosh (ξ₁ + ξ₂)) ^ |ν.re| := by
  obtain ⟨hX1, hX2⟩ := AdditionTheorem.hyperbolicArg_mem h1 h2 t
  rw [AdditionTheorem.associatedP_zero hX1]
  exact (AdditionTheorem.norm_legendreP_le ν hX1).trans
    (Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _))

/-- Bound on the Fourier coefficients in the hyperbolic case. -/
theorem AdditionTheorem.hyperbolic_coeff_bound (ν : ℂ) {ξ₁ ξ₂ : ℝ} (h1 : 0 ≤ ξ₁)
    (h2 : 0 ≤ ξ₂) (m : ℤ) :
    ‖AdditionTheorem.coeff (fun t => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) m‖ ≤
      (2 * Real.cosh (ξ₁ + ξ₂)) ^ |ν.re| := by
  rw [AdditionTheorem.coeff, norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := (2 * Real.cosh (ξ₁ + ξ₂)) ^ |ν.re|)
    (f := fun t : ℝ => exp (-((m:ℂ) * t * I)) *
        associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t))
    (fun t _ => by
      rw [norm_mul, show -((m:ℂ) * t * I) = ((-(m * t) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      exact AdditionTheorem.hyperbolicArg_norm_le ν h1 h2 t)
  have hπ := Real.pi_pos
  rw [abs_of_pos (by linarith : (0:ℝ) < π - -π)] at hI
  rw [show ‖(1:ℂ) / (2 * π)‖ = 1 / (2 * π) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hπ]]
  calc 1 / (2 * π) * ‖∫ t : ℝ in (-π)..π, exp (-((m:ℂ) * t * I)) *
        associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)‖
      ≤ 1 / (2 * π) * ((2 * Real.cosh (ξ₁ + ξ₂)) ^ |ν.re| * (π - -π)) := by gcongr
    _ = _ := by field_simp; ring

/-- The order-zero function at a fixed argument in the cut plane is entire in the degree. -/
theorem AdditionTheorem.differentiable_associatedP_zero {z : ℂ} (hz : (1 - z) / 2 ∈ cutPlane) :
    Differentiable ℂ (fun ν : ℂ => associatedP ν 0 z) := by
  simp only [ExteriorGreen.associatedP_eq]
  exact differentiable_regularizedGaussHypergeometric_comp (A := fun ν : ℂ => ν + 1)
      (B := fun ν : ℂ => -ν)
    (C := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop) hz

/-- The Fourier coefficients in the hyperbolic case are entire in the degree. -/
theorem AdditionTheorem.differentiable_hyperbolic_coeff {ξ₁ ξ₂ : ℝ} (h1 : 0 ≤ ξ₁)
    (h2 : 0 ≤ ξ₂) (m : ℤ) :
    Differentiable ℂ (fun ν =>
        AdditionTheorem.coeff
        (fun t => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) m) := by
  have hz : ∀ t, (1 - ((AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t : ℝ) : ℂ)) / 2 ∈
      cutPlane := fun t => by
    rw [show (1 - ((AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t : ℝ) : ℂ)) / 2 =
        (((1 - AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t) / 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact AdditionTheorem.ofReal_mem_cutPlane
        (by linarith [(AdditionTheorem.hyperbolicArg_mem h1 h2 t).1])
  have key : DifferentiableOn ℂ (fun ν => ∫ t in (-π)..π, exp (-((m:ℂ) * t * I)) *
      associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) univ := by
    apply Complex.differentiableOn_intervalIntegral_of_locally_dominated isOpen_univ
    · intro ν _
      exact ((by fun_prop : Continuous fun t : ℝ => exp (-((m:ℂ) * t * I))).mul
        (AdditionTheorem.hyperbolicArg_contDiff ν h1 h2).continuous).aestronglyMeasurable
    · refine ae_of_all _ fun t => ?_
      exact ((differentiable_const _).mul
        (AdditionTheorem.differentiable_associatedP_zero (hz t))).differentiableOn
    · intro ν₀ _
      refine ⟨Metric.ball ν₀ 1, Metric.ball_mem_nhds _ one_pos,
        fun _ => (2 * Real.cosh (ξ₁ + ξ₂)) ^ (|ν₀.re| + 1),
        integrableOn_const (by rw [uIoc_of_le (by linarith [Real.pi_pos])]; simp), ae_of_all _ ?_⟩
      intro t y hy
      rw [norm_mul, show -((m:ℂ) * t * I) = ((-(m * t) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      refine (AdditionTheorem.hyperbolicArg_norm_le y h1 h2 t).trans
          (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
      · have := Real.one_le_cosh (ξ₁ + ξ₂); linarith
      · have hd : ‖y - ν₀‖ < 1 := by simpa [dist_eq_norm] using hy
        have h3 := abs_re_le_norm (y - ν₀)
        rw [sub_re] at h3
        have h4 := abs_sub_abs_le_abs_sub y.re ν₀.re
        linarith
  rw [← differentiableOn_univ]
  exact (key.const_mul _).congr fun ν _ => rfl

/-- `associatedP ν μ z` is entire in the degree for `(1 - z)/2` in the cut plane. -/
theorem AdditionTheorem.differentiable_associatedP (μ : ℂ) {z : ℂ} (hz : (1 - z) / 2 ∈ cutPlane) :
    Differentiable ℂ (fun ν : ℂ => associatedP ν μ z) := by
  unfold associatedP
  exact (differentiable_const _).mul (differentiable_regularizedGaussHypergeometric_comp
    (A := fun ν : ℂ => ν + 1) (B := fun ν : ℂ => -ν) (C := fun _ => 1 - μ)
    (by fun_prop) (by fun_prop) (by fun_prop) hz)

/-- `(2x)^{|r|} = exp (log (2x) |r|)`. -/
theorem AdditionTheorem.rpow_eq_exp {x : ℝ} (hx : 0 < x) (r : ℝ) :
    (2 * x) ^ |r| = Real.exp (Real.log (2 * x) * |r|) := by
  rw [Real.rpow_def_of_pos (by linarith)]

/-- The right-hand side coefficients of the hyperbolic addition theorem satisfy a Carlson bound. -/
theorem AdditionTheorem.hyperbolic_rhs_bound {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (hx₂ : 1 < x₂) (m : ℕ) :
    ∃ C : ℝ, ∀ ν : ℂ, ‖(-1:ℂ) ^ m * associatedP ν (-(m:ℂ)) x₁ * associatedP ν m x₂‖ ≤
      C * Real.exp ((Real.log (2 * x₁) + Real.log (2 * x₂) + 1) * |ν.re| + 1 * |ν.im|) := by
  have hl1 : 0 ≤ Real.log (2 * x₁) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2 * x₂) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, fun ν => ?_⟩
    rw [pow_zero, one_mul, Nat.cast_zero, neg_zero, norm_mul]
    have e1 := (AdditionTheorem.norm_associatedP_nat_le ν 0 hx₁).trans_eq (by
      rw [pochhammer_zero, norm_one, one_mul, AdditionTheorem.rpow_eq_exp (by linarith)])
    have e2 := (AdditionTheorem.norm_associatedP_nat_le ν 0 hx₂).trans_eq (by
      rw [pochhammer_zero, norm_one, one_mul, AdditionTheorem.rpow_eq_exp (by linarith)])
    simp only [Nat.cast_zero] at e1 e2
    calc ‖associatedP ν 0 x₁‖ * ‖associatedP ν 0 x₂‖
        ≤ Real.exp (Real.log (2 * x₁) * |ν.re|) * Real.exp (Real.log (2 * x₂) * |ν.re|) :=
          mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ 1 * Real.exp ((Real.log (2 * x₁) + Real.log (2 * x₂) + 1) * |ν.re| + 1 * |ν.im|) := by
          rw [← Real.exp_add]
          refine (Real.exp_le_exp.mpr ?_).trans (le_of_eq (one_mul _).symm)
          nlinarith [abs_nonneg ν.re, abs_nonneg ν.im]
  · set C₁ := ‖((x₁:ℂ) ^ 2 - 1) ^ (-(m:ℂ) / 2) / Gamma m‖ * ((x₁ - 1) ^ (m - 1) * (x₁ - 1))
    have hC₁ : 0 ≤ C₁ := by
      have : 0 ≤ x₁ - 1 := by linarith
      positivity
    refine ⟨C₁ * (m ! * Real.exp m), fun ν => ?_⟩
    have e1 : ‖associatedP ν (-(m:ℂ)) x₁‖ ≤ C₁ * Real.exp (Real.log (2 * x₁) * |ν.re|) := by
      refine (AdditionTheorem.norm_associatedP_neg_le ν hm hx₁).trans_eq ?_
      rw [AdditionTheorem.rpow_eq_exp (by linarith)]; ring
    have e2 : ‖associatedP ν m x₂‖ ≤ m ! * Real.exp m * Real.exp ‖ν‖ *
        Real.exp (Real.log (2 * x₂) * |ν.re|) := by
      refine (AdditionTheorem.norm_associatedP_nat_le ν m hx₂).trans ?_
      rw [AdditionTheorem.rpow_eq_exp (by linarith)]
      gcongr
      exact AdditionTheorem.norm_pochhammer_le ν m
    have hn : ‖ν‖ ≤ |ν.re| + |ν.im| := norm_le_abs_re_add_abs_im ν
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖associatedP ν (-(m:ℂ)) x₁‖ * ‖associatedP ν m x₂‖
        ≤ (C₁ * Real.exp (Real.log (2 * x₁) * |ν.re|)) * (m ! * Real.exp m * Real.exp ‖ν‖ *
            Real.exp (Real.log (2 * x₂) * |ν.re|)) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = C₁ * (m ! * Real.exp m) * Real.exp (Real.log (2 * x₁) * |ν.re| + ‖ν‖ +
            Real.log (2 * x₂) * |ν.re|) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [abs_nonneg ν.re, abs_nonneg ν.im]

/-- Linearity of the Fourier coefficient: sums. -/
theorem AdditionTheorem.coeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (m : ℤ) :
    AdditionTheorem.coeff (fun t => f t + g t) m = AdditionTheorem.coeff f m +
        AdditionTheorem.coeff g m := by
  simp only [AdditionTheorem.coeff, mul_add]
  rw [intervalIntegral.integral_add, mul_add]
  · exact ((by fun_prop : Continuous fun t : ℝ => exp (-((m:ℂ) * t * I))).mul
      hf).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun t : ℝ => exp (-((m:ℂ) * t * I))).mul
      hg).intervalIntegrable _ _

/-- Linearity of the Fourier coefficient: scalars. -/
theorem AdditionTheorem.coeff_const_mul (c : ℂ) (f : ℝ → ℂ) (m : ℤ) :
    AdditionTheorem.coeff (fun t => c * f t) m = c * AdditionTheorem.coeff f m := by
  simp only [AdditionTheorem.coeff]
  rw [show (fun t : ℝ => exp (-((m:ℂ) * t * I)) * (c * f t)) =
    fun t : ℝ => c * (exp (-((m:ℂ) * t * I)) * f t) by funext t; ring,
    intervalIntegral.integral_const_mul]
  ring

/-- Linearity of the Fourier coefficient: finite sums. -/
theorem AdditionTheorem.coeff_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i, Continuous (F i))
    (m : ℤ) : AdditionTheorem.coeff (fun t => ∑ i ∈ s, F i t) m = ∑ i ∈ s,
        AdditionTheorem.coeff (F i) m := by
  simp only [AdditionTheorem.coeff, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  intro i _
  exact ((by fun_prop : Continuous fun t : ℝ => exp (-((m:ℂ) * t * I))).mul
    (hF i)).intervalIntegrable _ _

/-- The Fourier coefficients of a constant. -/
theorem AdditionTheorem.coeff_const (a : ℂ) (m : ℕ) :
    AdditionTheorem.coeff (fun _ => a) m = if m = 0 then a else 0 := by
  have h := TauCeti.integral_cexp_intCast_mul_mul_I (-(m:ℤ))
  rw [AdditionTheorem.coeff, show (fun t : ℝ => exp (-(((m:ℤ):ℂ) * t * I)) * a) =
    fun t : ℝ => a * exp (((-(m:ℤ) : ℤ):ℂ) * t * I) by funext t; push_cast; ring_nf,
    intervalIntegral.integral_const_mul, h]
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hm : m = 0
  · subst hm; simp; field_simp
  · simp [hm]

/-- The Fourier coefficients of `cos (j t)`, `j ≥ 1`. -/
theorem AdditionTheorem.coeff_cos {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    AdditionTheorem.coeff (fun t : ℝ => cos ((j:ℂ) * t)) m = if j = m then 1 / 2 else 0 := by
  have h1 := TauCeti.integral_cexp_intCast_mul_mul_I ((j:ℤ) - m)
  have h2 := TauCeti.integral_cexp_intCast_mul_mul_I (-((j:ℤ) + m))
  have hsplit : (fun t : ℝ => exp (-(((m:ℤ):ℂ) * t * I)) * cos ((j:ℂ) * t)) =
      fun t : ℝ => (1/2:ℂ) * exp ((((j:ℤ) - m : ℤ):ℂ) * t * I) +
        (1/2:ℂ) * exp (((-((j:ℤ) + m) : ℤ):ℂ) * t * I) := by
    funext t
    have e1 : exp ((((j:ℤ) - m : ℤ):ℂ) * t * I) =
        exp (-(((m:ℤ):ℂ) * t * I)) * exp ((j:ℂ) * t * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have e2 : exp (((-((j:ℤ) + m) : ℤ):ℂ) * t * I) =
        exp (-(((m:ℤ):ℂ) * t * I)) * exp (-((j:ℂ) * t) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e1, e2, Complex.cos]
    ring
  rw [AdditionTheorem.coeff, hsplit, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, h2]
  · have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hjm : -((j:ℤ) + m) ≠ 0 := by omega
    simp only [hjm, ite_false, mul_zero, add_zero]
    by_cases h : j = m
    · subst h; simp; field_simp
    · have : (j:ℤ) - m ≠ 0 := by omega
      simp [this, h]
  · exact ((by fun_prop : Continuous fun t : ℝ =>
      exp ((((j:ℤ) - m : ℤ):ℂ) * t * I)).const_mul _).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun t : ℝ =>
      exp (((-((j:ℤ) + m) : ℤ):ℂ) * t * I)).const_mul _).intervalIntegrable _ _

open DLMF.OrthogonalPolynomials.LegendreAddition in
/-- The Fourier coefficients of the finite Legendre angular kernel are its coefficients. -/
theorem AdditionTheorem.coeff_kernel (n : ℕ) (x y s t : ℂ) (m : ℕ) :
    AdditionTheorem.coeff (fun u : ℝ => kernel n x y s t u) m =
        OrthogonalPolynomials.LegendreAddition.coeff n m x y s t := by
  have hc : ∀ k : ℕ, Continuous fun u : ℝ =>
      OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t * cos (((k:ℂ)+1) * u) :=
    fun k => by fun_prop
  have hg : Continuous fun u : ℝ => ∑ k ∈ Finset.range n,
      OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t * cos (((k:ℂ)+1) * u) :=
          continuous_finsetSum _ fun k _ => hc k
  unfold kernel
  rw [AdditionTheorem.coeff_add
      (f := fun _ : ℝ => OrthogonalPolynomials.LegendreAddition.coeff n 0 x y s t)
      (g := fun u : ℝ => 2 *
      ∑ k ∈ Finset.range n, OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t *
          cos (((k:ℂ)+1) * u)) continuous_const
      (continuous_const.mul hg), AdditionTheorem.coeff_const,
    AdditionTheorem.coeff_const_mul (f := fun u : ℝ => ∑ k ∈ Finset.range n,
      OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t * cos (((k:ℂ)+1) * u)),
    AdditionTheorem.coeff_sum
        (F := fun k (u : ℝ) => OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t *
        cos (((k:ℂ)+1) * u)) _
      fun k => hc k]
  have hterm : ∀ k : ℕ,
      AdditionTheorem.coeff
      (fun u : ℝ => OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t *
      cos (((k:ℂ)+1) * u)) m = if k + 1 = m then
          OrthogonalPolynomials.LegendreAddition.coeff n (k+1) x y s t / 2 else 0 := by
    intro k
    rw [AdditionTheorem.coeff_const_mul]
    have := AdditionTheorem.coeff_cos (j := k + 1) (by omega) m
    push_cast at this
    rw [this]
    split_ifs <;> ring
  simp only [hterm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [show (if m = 0 then OrthogonalPolynomials.LegendreAddition.coeff n 0 x y s t else 0) = 0 by
        simp; omega, zero_add]
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    simp only [add_left_inj, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hp
    · ring
    · rw [coeff_eq_zero (by omega)]; ring

open DLMF.OrthogonalPolynomials.LegendreAddition in
/-- Integer degree and order on `(1, ∞)`: `P^m_n(x) = (x²-1)^{m/2} P_n^{(m)}(x)`. -/
theorem AdditionTheorem.associatedP_nat_nat (n m : ℕ) {x : ℝ} (hx : 1 < x) :
    associatedP n m x = (Real.sqrt (x ^ 2 - 1) : ℂ) ^ m * jet n m x := by
  have hz := LaplaceIntegrals.one_lt_mem hx
  have hev : associatedP (n:ℂ) 0 =ᶠ[𝓝 (x:ℂ)] DLMF.OrthogonalPolynomials.legendrePolynomialP n := by
    filter_upwards [(isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => w-1)).mem_nhds
      hz] with w hw
    rw [associatedP_zero_order _ hw, legendreP_nat n (one_add_mem_slitPlane_of_sub_one hw)]
  rw [associatedP_nat_order_derivative n m hz, hev.iteratedDeriv_eq,
    OrthogonalityIntegrals.legendreBranchPower_real _ hx]
  have hpow : ((x:ℂ)^2-1)^((m:ℂ)/2) = (Real.sqrt (x^2-1):ℂ)^m := by
    rw [show (x:ℂ)^2-1 = ((x^2-1:ℝ):ℂ) by push_cast; ring,
      show (m:ℂ)/2 = (((m:ℝ)/2 : ℝ):ℂ) by push_cast; ring, ← ofReal_cpow (by nlinarith),
      ← ofReal_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by nlinarith)]
    ring_nf
  rw [hpow]; rfl

/-- `√(cosh² ξ - 1) = sinh ξ` for `ξ ≥ 0`. -/
theorem AdditionTheorem.sqrt_cosh_sq {ξ : ℝ} (h : 0 ≤ ξ) : Real.sqrt (Real.cosh ξ ^ 2 - 1) =
    Real.sinh ξ := by
  rw [Real.cosh_sq, add_sub_cancel_right, Real.sqrt_sq (Real.sinh_nonneg_iff.2 h)]

open DLMF.OrthogonalPolynomials.LegendreAddition in
/-- The hyperbolic addition theorem at integer degree, coefficientwise. -/
theorem AdditionTheorem.hyperbolic_nat (n : ℕ) {ξ₁ ξ₂ : ℝ} (h1 : 0 < ξ₁) (h2 : 0 < ξ₂) (m : ℕ) :
    AdditionTheorem.coeff (fun t => associatedP (n:ℂ) 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) m =
      (-1:ℂ) ^ m * associatedP n (-(m:ℂ)) (Real.cosh ξ₁) * associatedP n m (Real.cosh ξ₂) := by
  have hsq : ∀ ξ : ℝ, (I * (Real.sinh ξ : ℂ)) ^ 2 = 1 - (Real.cosh ξ : ℂ) ^ 2 := by
    intro ξ
    have h' : ((Real.cosh ξ : ℝ) : ℂ) ^ 2 = (Real.sinh ξ : ℂ) ^ 2 + 1 := by
      rw [← ofReal_pow, Real.cosh_sq]; push_cast; ring
    rw [mul_pow, I_sq, h']; ring
  have hfun : (fun u : ℝ => associatedP (n:ℂ) 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ u)) =
      fun u : ℝ => kernel n (Real.cosh ξ₁) (Real.cosh ξ₂) (I * Real.sinh ξ₁)
          (I * Real.sinh ξ₂) u := by
    funext u
    obtain ⟨hX1, -⟩ := AdditionTheorem.hyperbolicArg_mem h1.le h2.le u
    rw [AdditionTheorem.associatedP_zero hX1, legendreP_nat n (Or.inl (by simp; linarith)),
      ← legendre_eq_kernel n _ _ _ _ u (hsq ξ₁) (hsq ξ₂)]
    congr 1
    have hI : (I * (Real.sinh ξ₁ : ℂ)) * (I * Real.sinh ξ₂) =
        -((Real.sinh ξ₁ : ℂ) * Real.sinh ξ₂) := by
      rw [show (I * (Real.sinh ξ₁ : ℂ)) * (I * Real.sinh ξ₂) = I ^ 2 *
          ((Real.sinh ξ₁ : ℂ) * Real.sinh ξ₂) by ring,
        I_sq]; ring
    rw [hI, AdditionTheorem.hyperbolicArg]
    push_cast
    ring
  have hc1 : (1:ℝ) < Real.cosh ξ₁ := Real.one_lt_cosh.2 h1.ne'
  have hc2 : (1:ℝ) < Real.cosh ξ₂ := Real.one_lt_cosh.2 h2.ne'
  rw [hfun, AdditionTheorem.coeff_kernel]
  rcases le_or_gt m n with hmn | hmn
  · have hG : ∀ j : ℕ, (n:ℂ) - m + 1 ≠ -j := by
      intro j h
      have : ((n - m + 1 + j : ℕ) : ℂ) = 0 := by push_cast [Nat.cast_sub hmn]; linear_combination h
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    rw [associatedP_negative_integer_order (n:ℂ) m hG (LaplaceIntegrals.one_lt_mem hc1),
      show (n:ℂ) - m + 1 = ((n - m : ℕ) : ℂ) + 1 by push_cast [Nat.cast_sub hmn]; ring,
      show (n:ℂ) + m + 1 = ((n + m : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
      AdditionTheorem.associatedP_nat_nat n m hc1, AdditionTheorem.associatedP_nat_nat n m hc2,
      AdditionTheorem.sqrt_cosh_sq h1.le, AdditionTheorem.sqrt_cosh_sq h2.le]
    simp only [OrthogonalPolynomials.LegendreAddition.coeff, weight]
    rw [show (I * (Real.sinh ξ₁ : ℂ) * (I * Real.sinh ξ₂)) = -((Real.sinh ξ₁ : ℂ) * Real.sinh ξ₂) by
      rw [show (I * (Real.sinh ξ₁ : ℂ)) * (I * Real.sinh ξ₂) = I ^ 2 *
          ((Real.sinh ξ₁ : ℂ) * Real.sinh ξ₂) by ring,
        I_sq]; ring, neg_pow, mul_pow]
    ring
  · rw [coeff_eq_zero hmn, AdditionTheorem.associatedP_nat_nat n m hc2, jet_eq_zero hmn]
    simp

/-- The Fourier coefficients of `φ ↦ P_ν(cosh ξ₁ cosh ξ₂ - sinh ξ₁ sinh ξ₂ cos φ)`, for every
complex degree (Carlson's theorem from the integer case). -/
theorem AdditionTheorem.hyperbolic_coeff_eq (ν : ℂ) {ξ₁ ξ₂ : ℝ} (h1 : 0 < ξ₁)
    (h2 : 0 < ξ₂) (m : ℕ) :
    AdditionTheorem.coeff (fun t => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) m =
      (-1:ℂ) ^ m * associatedP ν (-(m:ℂ)) (Real.cosh ξ₁) * associatedP ν m (Real.cosh ξ₂) := by
  have hc1 : (1:ℝ) < Real.cosh ξ₁ := Real.one_lt_cosh.2 h1.ne'
  have hc2 : (1:ℝ) < Real.cosh ξ₂ := Real.one_lt_cosh.2 h2.ne'
  have hz : ∀ x : ℝ, 1 < x → (1 - (x:ℂ)) / 2 ∈ cutPlane := fun x hx => by
    rw [show (1 - (x:ℂ)) / 2 = (((1 - x) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact AdditionTheorem.ofReal_mem_cutPlane (by linarith)
  obtain ⟨C, hC⟩ := AdditionTheorem.hyperbolic_rhs_bound hc1 hc2 m
  set A := Real.log (2 * Real.cosh ξ₁) + Real.log (2 * Real.cosh ξ₂) + 1
  set K := 2 * Real.cosh (ξ₁ + ξ₂)
  have hK : 1 ≤ K := by have := Real.one_le_cosh (ξ₁ + ξ₂); simp only [K]; linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hA : 0 ≤ A := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Real.cosh ξ₁)
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Real.cosh ξ₂)
    simp only [A]; linarith
  have key := AdditionTheorem.eq_zero_of_carlson
      (f := fun ν => AdditionTheorem.coeff (fun t => associatedP ν 0
      (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) m - (-1:ℂ) ^ m *
          associatedP ν (-(m:ℂ)) (Real.cosh ξ₁) *
      associatedP ν m (Real.cosh ξ₂))
    ((AdditionTheorem.differentiable_hyperbolic_coeff h1.le h2.le m).sub
      (((differentiable_const _).mul (AdditionTheorem.differentiable_associatedP _ (hz _ hc1))).mul
        (AdditionTheorem.differentiable_associatedP _ (hz _ hc2))))
    (C := 1 + |C|) (A := Real.log K + A) (B := 1) (by linarith) zero_le_one
    (by linarith [Real.pi_gt_three])
    (fun w _ => by
      refine (norm_sub_le _ _).trans ?_
      have e1 := AdditionTheorem.hyperbolic_coeff_bound w h1.le h2.le m
      rw [show (2 * Real.cosh (ξ₁ + ξ₂)) = 2 * (Real.cosh (ξ₁ + ξ₂)) from rfl,
        AdditionTheorem.rpow_eq_exp (Real.cosh_pos _)] at e1
      have e2 := hC w
      have hE1 : Real.exp (Real.log K * |w.re|) ≤
          Real.exp ((Real.log K + A) * |w.re| + 1 * |w.im|) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg w.re, abs_nonneg w.im])
      have hE2 : Real.exp (A * |w.re| + 1 * |w.im|) ≤
          Real.exp ((Real.log K + A) * |w.re| + 1 * |w.im|) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg w.re, abs_nonneg w.im])
      have hCa : C * Real.exp (A * |w.re| + 1 * |w.im|) ≤
          |C| * Real.exp ((Real.log K + A) * |w.re| + 1 * |w.im|) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hE2 (abs_nonneg C))
      have e1' : ‖AdditionTheorem.coeff
          (fun t => associatedP w 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) m‖ ≤
          Real.exp (Real.log K * |w.re|) := e1
      nlinarith)
    (fun n => by rw [AdditionTheorem.hyperbolic_nat n h1 h2 m, sub_self]) ν
  exact sub_eq_zero.mp key

/-- At coincident arguments and phi zero, the order-zero P value is understood by its regular
extension at one. -/
@[dlmf 14.18.E4]
theorem associatedP_addition (ν : ℂ) {ξ₁ ξ₂ : ℝ} (h1 : 0 < ξ₁) (h2 : 0 < ξ₂) (phi : ℝ) :
    HasSum (fun j : ℕ => let m:=j+1;
        2*(-1)^m*associatedP ν (-m) (Real.cosh ξ₁)*associatedP ν m (Real.cosh ξ₂)*Real.cos (m*phi))
        (associatedP ν 0 (Real.cosh ξ₁*Real.cosh ξ₂-Real.sinh ξ₁*Real.sinh ξ₂*Real.cos
        phi)-associatedP ν 0 (Real.cosh ξ₁)*associatedP ν 0 (Real.cosh ξ₂)) := by
  have hper : Function.Periodic
      (fun t : ℝ => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) (2 * π) :=
    fun t => by simp only [AdditionTheorem.hyperbolicArg, Real.cos_add_two_pi]
  have hev : ∀ t, (fun t : ℝ => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) (-t) =
      (fun t : ℝ => associatedP ν 0 (AdditionTheorem.hyperbolicArg ξ₁ ξ₂ t)) t :=
    fun t => by simp only [AdditionTheorem.hyperbolicArg, Real.cos_neg]
  have hF := AdditionTheorem.hasSum_cos
      (AdditionTheorem.hyperbolicArg_contDiff ν h1.le h2.le) hper hev phi
  have h0 := AdditionTheorem.hyperbolic_coeff_eq ν h1 h2 0
  simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero] at h0
  convert hF using 1
  · funext j
    rw [AdditionTheorem.hyperbolic_coeff_eq ν h1 h2 (j + 1)]
    push_cast
    ring
  · rw [h0, AdditionTheorem.hyperbolicArg]; push_cast; rfl

end DLMF.Legendre
