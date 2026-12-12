/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
import DLMF.Legendre.Neumann
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.SecondKind
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import DLMF.Hypergeometric.QuadraticConnections
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Ferrers and Legendre values at zero and integer degrees

Ferrers functions on `(-1, 1)` and associated Legendre functions on the principal
slit plane have explicit zero-argument and small-integer-degree values
(DLMF 14.5.1–14.5.10, 14.5.28–14.5.30).

## Main results

* `ferrersP_apply_zero`.
* `ferrersQ_apply_zero`.
* `ferrersP_degree_2`.
* `olverQ_degree_2`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat

namespace DLMF.Legendre

/-- DLMF 14.5.1: for all complex `ν, μ`, `𝖯^μ_ν(0) = 2^μ π^{1/2}/(Γ((ν-μ)/2+1) Γ((1-ν-μ)/2))`. -/
@[dlmf 14.5.E1]
theorem ferrersP_apply_zero (ν μ : ℂ) :
    ferrersP ν μ 0=2^μ*Real.sqrt π/(Gamma ((ν-μ)/2+1)*Gamma ((1-ν-μ)/2)) := by
  have hz : ‖(1/2:ℂ)‖ < 1 := by norm_num
  have hw : ‖(1-2*(1/2:ℂ))^2‖ < 1 := by norm_num
  have hq := regularized_quadratic_connection_complementary (ν+1) (1-μ) hz hw
  have hh : ∀ k : ℕ, (1/2:ℂ) ≠ -(k:ℂ) := fun k h => by
    have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  unfold ferrersP
  simp only [ofReal_zero, add_zero, sub_zero, div_one, ofReal_one, one_cpow, one_mul]
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz, show -ν =
      1-(ν+1) by ring, hq,
    show (1:ℂ)-2*(1/2) = 0 by norm_num, zero_pow two_ne_zero,
                                regularizedGaussHypergeometricFun_zero,
    show (1:ℂ)-1/2 = 1/2 by norm_num, show 1-μ-1 = -μ by ring, half_cpow_neg,
    show (1-μ-(ν+1)+1)/2 = (1-ν-μ)/2 by ring, show (1-μ+(ν+1))/2 = (ν-μ)/2+1 by ring,
    Complex.Gamma_one_half_eq_sqrt]
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- DLMF 14.5.2: for all complex `ν, μ`, `𝖯^μ_ν` has derivative `-2^{μ+1} π^{1/2}/(Γ((ν-μ+1)/2)
Γ(-(ν+μ)/2))` at `x = 0`. -/
@[dlmf 14.5.E2]
theorem hasDerivAt_ferrersP_zero (ν μ : ℂ) :
    HasDerivAt (ferrersP ν μ) (-2^(μ+1)*Real.sqrt π/(Gamma ((ν-μ+1)/2)*Gamma (-(ν+μ)/2))) 0 := by
  have h1 := (hasDerivAt_quadratic_even (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) μ).comp_ofReal (z := 0)
  have h2 := (hasDerivAt_quadratic_odd ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) μ).comp_ofReal (z := 0)
  have hd := ((h1.const_mul (π/(Gamma ((1-ν-μ)/2)*Gamma ((ν-μ+2)/2)))).sub
    (h2.const_mul (π/(Gamma (-(ν+μ)/2)*Gamma ((ν-μ+1)/2))))).const_mul ((2:ℂ)^μ)
  have hev : ferrersP ν μ =ᶠ[𝓝 0] fun x : ℝ => 2^μ*(π/(Gamma ((1-ν-μ)/2)*Gamma ((ν-μ+2)/2))*
        ((1-(x:ℂ)^2)^(-μ/2)*regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) ((x:ℂ)^2)) -
      π/(Gamma (-(ν+μ)/2)*Gamma ((ν-μ+1)/2))*
        ((x:ℂ)*((1-(x:ℂ)^2)^(-μ/2)*regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2)
            ((x:ℂ)^2)))) := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
      with x hx using ferrersP_eq_quadratic ν μ hx
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [regularizedGaussHypergeometric_zero,
      Gamma_three_halves_eq_sqrt_pi_div_two,
    cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), cpow_one]
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hpi]
  field_simp
  ring

/-- DLMF 14.5.3: when `ν+μ ∉ {-1,-2,…}`, `𝖰^μ_ν(0) = -2^{μ-1} π^{1/2} sin((ν+μ)π/2)
Γ((ν+μ+1)/2)/Γ((ν-μ)/2+1)`. -/
@[dlmf 14.5.E3]
theorem ferrersQ_apply_zero (ν μ : ℂ) :
    ferrersQ ν μ 0=-2^(μ-1)*Real.sqrt π*sin ((ν+μ)*π/2)*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ)/2+1) := by
  unfold ferrersQ ferrersW1 ferrersW2
  simp only [ofReal_zero, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
    zero_pow, sub_zero, one_cpow, mul_one]
  rw [regularizedGaussHypergeometric_zero,
      Complex.Gamma_one_half_eq_sqrt,
    cpow_sub _ _ (by norm_num : (2:ℂ) ≠ 0), cpow_one, show (ν-μ+2)/2 = (ν-μ)/2+1 by ring]
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hpi]
  field_simp

/-- DLMF 14.5.4: when `ν+μ ∉ {-1,-2,…}`, `𝖰^μ_ν` has derivative `2^μ π^{1/2} cos((ν+μ)π/2)
Γ((ν+μ)/2+1)/Γ((ν-μ+1)/2)` at `x = 0`. -/
@[dlmf 14.5.E4]
theorem hasDerivAt_ferrersQ_zero (ν μ : ℂ) :
    HasDerivAt (ferrersQ ν μ)
        (2^μ*Real.sqrt π*cos ((ν+μ)*π/2)*Gamma ((ν+μ)/2+1)/Gamma ((ν-μ+1)/2)) 0 := by
  have h1 := (hasDerivAt_quadratic_even (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) μ).comp_ofReal (z := 0)
  have h2 := (hasDerivAt_quadratic_odd ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) μ).comp_ofReal (z := 0)
  have hd := ((h1.const_mul (-π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2))))).add
    (h2.const_mul (π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2))))
  have he : ferrersQ ν μ = fun x : ℝ =>
      -π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2))*
        ((1-(x:ℂ)^2)^(-μ/2)*regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) ((x:ℂ)^2)) +
      π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2))*
        ((x:ℂ)*((1-(x:ℂ)^2)^(-μ/2)*regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2)
            ((x:ℂ)^2))) := by
    funext x
    unfold ferrersQ ferrersW1 ferrersW2
    ring
  rw [he]
  refine hd.congr_deriv ?_
  rw [regularizedGaussHypergeometric_zero,
      Gamma_three_halves_eq_sqrt_pi_div_two,
    show (ν+μ+2)/2 = (ν+μ)/2+1 by ring]
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hpi]
  field_simp
  ring

/-- DLMF 14.5.5: `𝖯_0(x) = 1` for `-1 < x < 1`. -/
@[dlmf 14.5.E5]
theorem ferrersP_degree_0 {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP 0 0 x=1 := by
  have hz : 1+(x:ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.1])
  rw [ferrersP_zero _ hx.1]
  have hN := legendreP_nat 0 hz
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hN
  rw [hN]
  exact DLMF.OrthogonalPolynomials.legendrePolynomialP_zero _

/-- DLMF 14.5.6: `𝖯_1(x) = x` for `-1 < x < 1`. -/
@[dlmf 14.5.E6]
theorem ferrersP_degree_1 {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP 1 0 x=x := by
  have hz : 1+(x:ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.1])
  rw [ferrersP_zero _ hx.1]
  have hN := legendreP_nat 1 hz
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hN
  rw [hN]
  exact DLMF.OrthogonalPolynomials.legendrePolynomialP_one _

/-- DLMF 14.5.28: `𝖯_2(x) = (3x²-1)/2` for `-1 < x < 1`. -/
@[dlmf 14.5.E28]
theorem ferrersP_degree_2 {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP 2 0 x=(3*x^2-1)/2 := by
  have hz : 1+(x:ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.1])
  rw [ferrersP_zero _ hx.1]
  have hN := legendreP_nat 2 hz
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hN
  rw [hN]
  have h := DLMF.OrthogonalPolynomials.legendrePolynomialP_recurrence 0 (x:ℂ)
  norm_num [DLMF.OrthogonalPolynomials.legendrePolynomialP_zero,
    DLMF.OrthogonalPolynomials.legendrePolynomialP_one] at h
  linear_combination h/2

/-- DLMF 14.5.5: `P_0(z) = 1` for `z-1` in the slit plane (`z ∉ (-∞, 1]`). -/
@[dlmf 14.5.E5]
theorem associatedP_degree_0 {z : ℂ} (hz : z-1 ∈ slitPlane) :
    associatedP 0 0 z=1 := by
  have hz' := one_add_mem_slitPlane_of_sub_one hz
  rw [associatedP_zero_order _ hz]
  have hN := legendreP_nat 0 hz'
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hN
  rw [hN]
  exact DLMF.OrthogonalPolynomials.legendrePolynomialP_zero _

/-- DLMF 14.5.6: `P_1(z) = z` for `z-1` in the slit plane (`z ∉ (-∞, 1]`). -/
@[dlmf 14.5.E6]
theorem associatedP_degree_1 {z : ℂ} (hz : z-1 ∈ slitPlane) :
    associatedP 1 0 z=z := by
  have hz' := one_add_mem_slitPlane_of_sub_one hz
  rw [associatedP_zero_order _ hz]
  have hN := legendreP_nat 1 hz'
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hN
  rw [hN]
  exact DLMF.OrthogonalPolynomials.legendrePolynomialP_one _

/-- DLMF 14.5.28: `P_2(z) = (3z²-1)/2` for `z-1` in the slit plane (`z ∉ (-∞, 1]`). -/
@[dlmf 14.5.E28]
theorem associatedP_degree_2 {z : ℂ} (hz : z-1 ∈ slitPlane) :
    associatedP 2 0 z=(3*z^2-1)/2 := by
  have hz' := one_add_mem_slitPlane_of_sub_one hz
  rw [associatedP_zero_order _ hz]
  have hN := legendreP_nat 2 hz'
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hN
  rw [hN]
  have h := DLMF.OrthogonalPolynomials.legendrePolynomialP_recurrence 0 z
  norm_num [DLMF.OrthogonalPolynomials.legendrePolynomialP_zero,
    DLMF.OrthogonalPolynomials.legendrePolynomialP_one] at h
  linear_combination h/2

/-- `𝐅(1/2,1;1/2;w) = (1-w)⁻¹/Γ(1/2)` on the cut plane. -/
theorem regularizedGaussHypergeometric_half_one_half {w : ℂ} (hw : w ∈ cutPlane) :
    regularizedGaussHypergeometric (1/2) 1 (1/2) w = (1-w)⁻¹/Real.sqrt π := by
  rw [regularizedGaussHypergeometric_euler _ _ _ hw, show (1/2:ℂ)-1/2-1 = -1 by norm_num,
    show (1/2:ℂ)-1/2 = 0 by norm_num, regularizedGaussHypergeometric_zero_left _ _ hw,
                              Complex.Gamma_one_half_eq_sqrt,
    cpow_neg_one]
  ring

/-- Values of `𝐅(·,·;·;x²)` behind `𝖰₀, 𝖰₁, 𝖰₂`, in terms of `A = 𝐅(1/2,1;3/2;x²)`. -/
lemma regularizedGaussHypergeometric_sq_ferrersQ_values {w : ℂ} (hw : w ∈ cutPlane) :
    regularizedGaussHypergeometric (-(1/2)) 1 (1/2) w = 1/Real.sqrt π -
        w/2*regularizedGaussHypergeometric (1/2) 1 (3/2) w ∧
    w*regularizedGaussHypergeometric (-(1/2)) 2 (3/2) w =
      w*(3/(2*Real.sqrt π) + (1-3*w)/4*regularizedGaussHypergeometric (1/2) 1 (3/2) w) := by
  have h1 := regularizedGaussHypergeometric_contiguous_a_pred_c_succ (1/2) 1 (1/2) hw
  have h2 := regularizedGaussHypergeometric_contiguous_a_c_succ (-1/2) 1 (1/2) hw
  have h3 := regularizedGaussHypergeometric_contiguous_ab (-1/2) 1 (3/2) hw
  have hh := regularizedGaussHypergeometric_half_one_half hw
  have hw1 : 1-w ≠ 0 := one_sub_ne_zero_of_mem_cutPlane hw
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num at h1 h2 h3
  rw [hh] at h1 h2
  have e : (1-w)*((1-w)⁻¹/(Real.sqrt π:ℂ)) = 1/Real.sqrt π := by field_simp
  rw [e] at h1
  exact ⟨by linear_combination -h1, by linear_combination (-w)*h3 - 3*h2 - (3/2)*(w-1)*h1 + (3/2)*e⟩

/-- `x 𝐅(1/2,1;3/2;x²) = log((1+x)/(1-x))/√π` on `(-1,1)`. -/
theorem ofReal_mul_regularizedGaussHypergeometric_log_ratio {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (x:ℂ)*regularizedGaussHypergeometric (1/2) 1 (3/2) ((x:ℂ)^2) =
        log ((1+x)/(1-x):ℂ)/Real.sqrt π := by
  have hx1 : ‖(x:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx.1, hx.2⟩
  have hw : ‖(x:ℂ)^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (x:ℂ)]
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
    regularizedGaussHypergeometricFun_eq_div_Gamma Complex.three_div_two_ne_neg_natCast,
        Gamma_three_halves_eq_sqrt_pi_div_two,
    ← log_ratio hx1]
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- DLMF 14.5.7: `𝖰_0(x) = (1/2) ln((1+x)/(1-x))` for `-1 < x < 1`. -/
@[dlmf 14.5.E7]
theorem ferrersQ_degree_0 {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ 0 0 x=1/2*log ((1+x)/(1-x):ℂ) := by
  have hA := ofReal_mul_regularizedGaussHypergeometric_log_ratio hx
  unfold ferrersQ ferrersW1 ferrersW2
  norm_num
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [Complex.Gamma_one_half_eq_sqrt, mul_assoc, hA, hpi]
  field_simp

/-- DLMF 14.5.8: `𝖰_1(x) = (x/2) ln((1+x)/(1-x)) - 1` for `-1 < x < 1`. -/
@[dlmf 14.5.E8]
theorem ferrersQ_degree_1 {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ 1 0 x=x/2*log ((1+x)/(1-x):ℂ)-1 := by
  have hA := ofReal_mul_regularizedGaussHypergeometric_log_ratio hx
  unfold ferrersQ ferrersW1 ferrersW2
  norm_num
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hw : (x:ℂ)^2 ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [hx.1, hx.2])
  obtain ⟨h1, h2⟩ := regularizedGaussHypergeometric_sq_ferrersQ_values hw
  rw [h1, Gamma_three_halves_eq_sqrt_pi_div_two, hpi]
  field_simp at hA ⊢
  linear_combination (x:ℂ) * hA

/-- DLMF 14.5.29: `𝖰_2(x) = ((3x²-1)/4) ln((1+x)/(1-x)) - 3x/2` for `-1 < x < 1`. -/
@[dlmf 14.5.E29]
theorem ferrersQ_degree_2 {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ 2 0 x=(3*x^2-1:ℂ)/4*log ((1+x)/(1-x):ℂ)-3*x/2 := by
  have hA := ofReal_mul_regularizedGaussHypergeometric_log_ratio hx
  unfold ferrersQ ferrersW1 ferrersW2
  norm_num
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (π:ℂ) = (Real.sqrt π : ℂ)^2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hw : (x:ℂ)^2 ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [hx.1, hx.2])
  obtain ⟨h1, h2⟩ := regularizedGaussHypergeometric_sq_ferrersQ_values hw
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx0' : (x:ℂ)^2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hx0)
  have h2' := mul_left_cancel₀ hx0' h2
  rw [h2', Gamma_three_halves_eq_sqrt_pi_div_two, hpi]
  field_simp at hA ⊢
  linear_combination (6*(x:ℂ)^2-2) * hA

/-- DLMF 14.5.9: `𝑸_0(z) = (1/2)(ln(z+1) - ln(z-1))` for `z-1` in the slit plane (`z ∉ (-∞, 1]`),
principal logarithms. -/
@[dlmf 14.5.E9]
theorem olverQ_degree_0 {z : ℂ} (hz : z-1 ∈ slitPlane) :
    olverQ 0 0 z=1/2*(log (z+1)-log (z-1)) := by
  have h := olverQ_nat_zero_order 0 (z := z)
  norm_num at h
  rw [h, legendreQ_zero hz, Complex.log_add_one_sub_log_sub_one hz]

/-- DLMF 14.5.10: `𝑸_1(z) = (z/2)(ln(z+1) - ln(z-1)) - 1` for `z-1` in the slit plane (`z ∉ (-∞,
1]`), principal logarithms. -/
@[dlmf 14.5.E10]
theorem olverQ_degree_1 {z : ℂ} (hz : z-1 ∈ slitPlane) :
    olverQ 1 0 z=z/2*(log (z+1)-log (z-1))-1 := by
  have h := olverQ_nat_zero_order 1 (z := z)
  norm_num at h
  rw [h, legendreQ_one hz, legendreQ_zero hz, Complex.log_add_one_sub_log_sub_one hz]
  ring

/-- DLMF 14.5.30: `𝑸_2(z) = ((3z²-1)/8)(ln(z+1) - ln(z-1)) - 3z/4` for `z-1` in the slit plane (`z ∉
(-∞, 1]`), principal logarithms. -/
@[dlmf 14.5.E30]
theorem olverQ_degree_2 {z : ℂ} (hz : z-1 ∈ slitPlane) :
    olverQ 2 0 z=(3*z^2-1)/8*(log (z+1)-log (z-1))-3*z/4 := by
  have h := olverQ_nat_zero_order 2 (z := z)
  norm_num at h
  have hr := legendreQ_recurrence (ν := 1) one_ne_zero hz
  norm_num at hr
  rw [h, Complex.log_add_one_sub_log_sub_one hz]
  rw [legendreQ_one hz, legendreQ_zero hz] at hr
  linear_combination hr/4

end DLMF.Legendre
