/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.RecipGammaDeriv
public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Hypergeometric.Boundary
import DLMF.Legendre.Connections
import DLMF.Legendre.Associated.QuadraticFerrers
import DLMF.Hypergeometric.AnalyticProperties
import DLMF.Hypergeometric.LogConnectionTools
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Limits of Legendre functions at the singular points

Limits of the regularized Gauss function and the Legendre functions at `±1` and `∞`: the
leading behaviour of `𝖰^μ_ν` as `x → 1⁻` and of `𝑸^μ_ν`, `P^μ_ν` as `x → 1⁺` and `x → ∞`
(DLMF §14.8) for every order with `Re μ > 0`.

## Main results

* `BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one`,
  `BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one_neg`,
  `BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_log`: Abelian limits for the
  regularized Gauss function valid for every `c` (DLMF 15.4.20, 15.4.23, 15.4.21).
* `BoundaryAsymptotics.ferrersQ_tendsto`, `BoundaryAsymptotics.ferrersQ_neg_tendsto`: the boundary
  limits behind DLMF 14.8.4 and 14.8.6 for `Re μ > 0`.
* `BoundaryAsymptotics.olverQ_tendsto`: the boundary limit behind DLMF 14.8.11.
* `BoundaryAsymptotics.associatedP_tendsto_atTop`,
  `BoundaryAsymptotics.associatedP_half_tendsto_atTop`: the limits behind DLMF 14.8.12 and 14.8.14.

## Implementation notes

The Abelian limit `BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one` comes from the
shared regularized Gauss summation and Mathlib's Abel limit theorem, including nonpositive integer
`c`. Applied to the defining hypergeometric representations (DLMF 14.3.11–14.3.14 for `𝖰`, 14.3.7
for `𝑸`, 14.3.18 for `P`) these limits give the leading behaviour at every order with `Re μ > 0`,
integer orders included, without any connection formula.
-/

public noncomputable section
open Complex Filter Set Asymptotics DLMF.Hypergeometric
open scoped Real Topology Nat
namespace DLMF.Legendre

/-- For real `x` tending to `1` from the left, eventually `‖(x : ℂ)‖ < 1`. -/
theorem BoundaryAsymptotics.eventually_norm_lt_one :
    ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), ‖(x:ℂ)‖ < 1 := by
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx

/-- DLMF 15.4.20 as an Abelian limit for the regularized function, valid for every `c`:
`𝐅(a,b;c;x) → Γ(c-a-b)/(Γ(c-a)Γ(c-b))` as `x → 1⁻` when `Re(c-a-b) > 0`. -/
theorem BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one {a b c : ℂ}
    (h : 0 < (c-a-b).re) :
    Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b c x) (𝓝[<] 1)
      (𝓝 (Gamma (c-a-b) * ((Gamma (c-a))⁻¹ * (Gamma (c-b))⁻¹))) := by
  simpa only [div_eq_mul_inv, mul_inv] using tendsto_regularizedGaussHypergeometric_left_one h

/-- DLMF 15.4.23 for the regularized function, valid for every `c`: when `Re(c-a-b) < 0`,
`(1-x)^(a+b-c) 𝐅(a,b;c;x) → Γ(a+b-c)/(Γ(a)Γ(b))` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one_neg {a b c : ℂ}
    (h : (c-a-b).re < 0) :
    Tendsto (fun x : ℝ => ((1-x:ℝ):ℂ)^(a+b-c) * regularizedGaussHypergeometric a b c x) (𝓝[<] 1)
      (𝓝 (Gamma (a+b-c) * ((Gamma a)⁻¹ * (Gamma b)⁻¹))) := by
  have h' : 0 < (c-(c-a)-(c-b)).re := by
    rw [show c-(c-a)-(c-b) = -(c-a-b) by ring, neg_re]; linarith
  have hT := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one h'
  rw [show c-(c-a)-(c-b) = a+b-c by ring, sub_sub_cancel, sub_sub_cancel] at hT
  refine hT.congr' ?_
  filter_upwards [BoundaryAsymptotics.eventually_norm_lt_one, self_mem_nhdsWithin] with x hx hx1
  have hpos : (0:ℝ) < 1-x := by simp only [mem_Iio] at hx1; linarith
  have hne : ((1-x:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  rw [regularizedGaussHypergeometric_euler a b c (mem_cutPlane_of_norm_lt_one hx),
    show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; ring, ← mul_assoc, ← cpow_add _ _ hne,
    show a+b-c+(c-a-b) = 0 by ring, cpow_zero, one_mul]

/-- `x² → 1⁻` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_sq_nhdsLT :
    Tendsto (fun x : ℝ => x^2) (𝓝[<] (1:ℝ)) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((continuous_pow 2).tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    simp only [mem_Iio]; nlinarith [hx.1, hx.2]

/-- `1-x² ≠ 0`-type cancellation `(1-x²)^(μ/2) (1-x²)^(-μ/2) = 1` on `(-1,1)`. -/
theorem BoundaryAsymptotics.one_sub_sq_cpow_mul_neg (μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-(x:ℂ)^2)^(μ/2) * (1-(x:ℂ)^2)^(-μ/2) = 1 := by
  have hne : (1-(x:ℂ)^2) ≠ 0 := by
    rw [show (1:ℂ)-(x:ℂ)^2 = ((1-x^2:ℝ):ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by nlinarith [hx.1, hx.2])
  rw [← cpow_add _ _ hne, show μ/2+(-μ/2) = 0 by ring, cpow_zero]

/-- The regularized pullbacks in `ferrersQ` tend to their Gauss values as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_sq {a b c : ℂ}
    (h : 0 < (c-a-b).re) :
    Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b c ((x:ℂ)^2)) (𝓝[<] 1)
      (𝓝 (Gamma (c-a-b) * ((Gamma (c-a))⁻¹ * (Gamma (c-b))⁻¹))) := by
  have := (BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one h).comp
      BoundaryAsymptotics.tendsto_sq_nhdsLT
  simpa [Function.comp_def] using this

/-- Boundary limit behind DLMF 14.8.4 for every order with `Re μ > 0`:
`(1-x²)^(μ/2) 𝖰^μ_ν(x) → 2^(μ-1) Γ(μ) cos(μπ)` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.ferrersQ_tendsto {ν μ : ℂ} (h : LegendreQRegular ν μ) (hμ : 0 < μ.re) :
    Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^(μ/2) * ferrersQ ν μ x) (𝓝[<] 1)
      (𝓝 (2^(μ-1) * Gamma μ * cos (μ*π))) := by
  obtain ⟨hg1, hg2⟩ := legendre_Gamma_half_ne_zero h
  have h1 := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_sq (a := -(ν+μ)/2)
      (b := (ν-μ+1)/2) (c := 1/2)
    (by rw [show (1/2:ℂ)-(-(ν+μ)/2)-((ν-μ+1)/2) = μ by ring]; exact hμ)
  have h2 := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_sq (a := (1-ν-μ)/2)
      (b := (ν-μ+2)/2) (c := 3/2)
    (by rw [show (3/2:ℂ)-((1-ν-μ)/2)-((ν-μ+2)/2) = μ by ring]; exact hμ)
  rw [show (1/2:ℂ)-(-(ν+μ)/2)-((ν-μ+1)/2) = μ by ring,
    show (1/2:ℂ)-(-(ν+μ)/2) = (ν+μ+1)/2 by ring, show (1/2:ℂ)-((ν-μ+1)/2) = -(ν-μ)/2 by ring] at h1
  rw [show (3/2:ℂ)-((1-ν-μ)/2)-((ν-μ+2)/2) = μ by ring,
    show (3/2:ℂ)-((1-ν-μ)/2) = (ν+μ+2)/2 by ring, show (3/2:ℂ)-((ν-μ+2)/2) =
                                              (1-(ν-μ))/2 by ring] at h2
  have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_ofReal.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  have hT := ((h1.const_mul (-π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)))).add
    ((hx.mul h2).const_mul (π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)))))
  have eL : -π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)) *
      (Gamma μ * ((Gamma ((ν+μ+1)/2))⁻¹ * (Gamma (-(ν-μ)/2))⁻¹)) +
      π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)) *
      (1 * (Gamma μ * ((Gamma ((ν+μ+2)/2))⁻¹ * (Gamma ((1-(ν-μ))/2))⁻¹))) =
      2^(μ-1) * Gamma μ * cos (μ*π) := by
    have ro := pi_mul_inv_Gamma_mul_inv_Gamma_eq_neg_sin (ν-μ)
    have re := pi_mul_inv_Gamma_mul_inv_Gamma_eq_cos (ν-μ)
    have hc : cos (μ*π) = cos ((ν+μ)*π/2)*cos ((ν-μ)*π/2) + sin ((ν+μ)*π/2)*sin ((ν-μ)*π/2) := by
      rw [← cos_sub]; congr 1; ring
    have h2m : (2:ℂ)^μ = 2 * 2^(μ-1) := by
      rw [show μ = 1 + (μ-1) by ring, cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), cpow_one]
      ring_nf
    have k1 : Gamma ((ν+μ+1)/2) * (Gamma ((ν+μ+1)/2))⁻¹ = 1 := mul_inv_cancel₀ hg1
    have k2 : Gamma ((ν+μ+2)/2) * (Gamma ((ν+μ+2)/2))⁻¹ = 1 := mul_inv_cancel₀ hg2
    rw [hc, h2m]
    linear_combination (-(1/2)*sin ((ν+μ)*π/2)*2*2^(μ-1)*Gamma μ) * ro * 1 +
      ((1/2)*cos ((ν+μ)*π/2)*2*2^(μ-1)*Gamma μ) * re +
      (-π/2*sin ((ν+μ)*π/2)*(2*2^(μ-1))*Gamma μ*(Gamma ((ν-μ+2)/2))⁻¹*(Gamma (-(ν-μ)/2))⁻¹) * k1 +
      (π/2*cos ((ν+μ)*π/2)*(2*2^(μ-1))*Gamma μ*(Gamma ((ν-μ+1)/2))⁻¹*(Gamma ((1-(ν-μ))/2))⁻¹) * k2
  rw [eL] at hT
  refine hT.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have hc := BoundaryAsymptotics.one_sub_sq_cpow_mul_neg μ hx
  simp only [ferrersQ, ferrersW1, ferrersW2]
  linear_combination (-(-π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)) *
    regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) ((x:ℂ)^2)) -
    π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)) *
          ((x:ℂ) * regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) ((x:ℂ)^2))) * hc

/-- The regularized pullbacks with negative balance, `(1-x²)^(a+b-c) 𝐅(a,b;c;x²)`, as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_sq_neg {a b c : ℂ}
    (h : (c-a-b).re < 0) :
    Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^(a+b-c) *
        regularizedGaussHypergeometric a b c ((x:ℂ)^2)) (𝓝[<] 1)
      (𝓝 (Gamma (a+b-c) * ((Gamma a)⁻¹ * (Gamma b)⁻¹))) := by
  have := (BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one_neg h).comp
      BoundaryAsymptotics.tendsto_sq_nhdsLT
  simpa [Function.comp_def] using this

/-- `(1-x²)^(μ/2) (1-x²)^(μ/2) = (1-x²)^μ` on `(-1,1)`. -/
theorem BoundaryAsymptotics.one_sub_sq_cpow_half_mul (μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-(x:ℂ)^2)^(μ/2) * (1-(x:ℂ)^2)^(μ/2) = (1-(x:ℂ)^2)^μ := by
  have hne : (1-(x:ℂ)^2) ≠ 0 := by
    rw [show (1:ℂ)-(x:ℂ)^2 = ((1-x^2:ℝ):ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by nlinarith [hx.1, hx.2])
  rw [← cpow_add _ _ hne]; ring_nf

/-- `2^(-μ) 2^(ν+μ) / 2^(ν-μ) = 2 · 2^(μ-1)`. -/
theorem BoundaryAsymptotics.two_cpow_identity (ν μ : ℂ) :
    (2:ℂ)^(-μ) * 2^(ν+μ) * (2^(ν-μ))⁻¹ = 2 * 2^(μ-1) := by
  have h2 : (2:ℂ) ≠ 0 := by norm_num
  rw [← cpow_neg, ← cpow_add _ _ h2, ← cpow_add _ _ h2]
  conv_rhs => rw [show (2:ℂ) * 2^(μ-1) = 2^(1:ℂ) * 2^(μ-1) by rw [cpow_one]]
  rw [← cpow_add _ _ h2]; ring_nf

/-- Boundary limit behind DLMF 14.8.6 for every order with `Re μ > 0`:
`(1-x²)^(μ/2) 𝖰^{-μ}_ν(x) → 2^(μ-1) Γ(μ) Γ(ν-μ+1)/Γ(ν+μ+1)` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.ferrersQ_neg_tendsto {ν μ : ℂ} (hp : LegendreQRegular ν μ)
    (hm : LegendreQRegular ν (-μ)) (hμ : 0 < μ.re) :
    Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^(μ/2) * ferrersQ ν (-μ) x) (𝓝[<] 1)
      (𝓝 (2^(μ-1) * Gamma μ * Gamma (ν-μ+1) / Gamma (ν+μ+1))) := by
  obtain ⟨hg1, hg2⟩ := legendre_Gamma_half_ne_zero hp
  obtain ⟨hg3, hg4⟩ := legendre_Gamma_half_ne_zero_neg hm
  have h1 := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_sq_neg (a := -(ν+-μ)/2)
      (b := (ν-(-μ)+1)/2) (c := 1/2)
    (by rw [show (1/2:ℂ)-(-(ν+-μ)/2)-((ν-(-μ)+1)/2) = -μ by ring, neg_re]; linarith)
  have h2 := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_sq_neg (a := (1-ν-(-μ))/2)
      (b := (ν-(-μ)+2)/2) (c := 3/2)
    (by rw [show (3/2:ℂ)-((1-ν-(-μ))/2)-((ν-(-μ)+2)/2) = -μ by ring, neg_re]; linarith)
  rw [show -(ν+-μ)/2+(ν-(-μ)+1)/2-1/2 = μ by ring, show -(ν+-μ)/2 = -(ν-μ)/2 by ring,
    show (ν-(-μ)+1)/2 = (ν+μ+1)/2 by ring] at h1
  rw [show (1-ν-(-μ))/2+(ν-(-μ)+2)/2-3/2 = μ by ring, show (1-ν-(-μ))/2 = (1-(ν-μ))/2 by ring,
    show (ν-(-μ)+2)/2 = (ν+μ+2)/2 by ring] at h2
  have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_ofReal.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  have hT := ((h1.const_mul
      (-π/2*sin ((ν+-μ)*π/2)*(2^(-μ)*Gamma ((ν+-μ+1)/2)/Gamma ((ν-(-μ)+2)/2)))).add
    ((hx.mul h2).const_mul (π/2*cos ((ν+-μ)*π/2)*(2^(-μ)*Gamma ((ν+-μ+2)/2)/Gamma ((ν-(-μ)+1)/2)))))
  have eL : -π/2*sin ((ν+-μ)*π/2)*(2^(-μ)*Gamma ((ν+-μ+1)/2)/Gamma ((ν-(-μ)+2)/2)) *
      (Gamma μ * ((Gamma (-(ν-μ)/2))⁻¹ * (Gamma ((ν+μ+1)/2))⁻¹)) +
      π/2*cos ((ν+-μ)*π/2)*(2^(-μ)*Gamma ((ν+-μ+2)/2)/Gamma ((ν-(-μ)+1)/2)) *
      (1 * (Gamma μ * ((Gamma ((1-(ν-μ))/2))⁻¹ * (Gamma ((ν+μ+2)/2))⁻¹))) =
      2^(μ-1) * Gamma μ * Gamma (ν-μ+1) / Gamma (ν+μ+1) := by
    have ro := pi_mul_inv_Gamma_mul_inv_Gamma_eq_neg_sin (ν-μ)
    have re := pi_mul_inv_Gamma_mul_inv_Gamma_eq_cos (ν-μ)
    have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have ro' : (Gamma (-(ν-μ)/2))⁻¹ = -sin ((ν-μ)*π/2) * Gamma ((ν-μ+2)/2) / π := by
      rw [eq_div_iff hpi]
      have k4 : (Gamma ((ν-μ+2)/2))⁻¹ * Gamma ((ν-μ+2)/2) = 1 := inv_mul_cancel₀ hg4
      linear_combination Gamma ((ν-μ+2)/2) * ro - π * (Gamma (-(ν-μ)/2))⁻¹ * k4
    have re' : (Gamma ((1-(ν-μ))/2))⁻¹ = cos ((ν-μ)*π/2) * Gamma ((ν-μ+1)/2) / π := by
      rw [eq_div_iff hpi]
      have k3 : (Gamma ((ν-μ+1)/2))⁻¹ * Gamma ((ν-μ+1)/2) = 1 := inv_mul_cancel₀ hg3
      linear_combination Gamma ((ν-μ+1)/2) * re - π * (Gamma ((1-(ν-μ))/2))⁻¹ * k3
    have d1 := Gamma_add_one_eq_duplication (ν-μ)
    have d2 := Gamma_add_one_eq_duplication (ν+μ)
    have hG : Gamma (ν+μ+1) ≠ 0 := by
      rw [d2]; have : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hg1 hg2) (by simp)) this
    have hpy := sin_sq_add_cos_sq ((ν-μ)*π/2)
    have h22 := BoundaryAsymptotics.two_cpow_identity ν μ
    rw [show ν+-μ = ν-μ by ring, show ν-(-μ) = ν+μ by ring, ro', re', d1, d2]
    have hsq : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2c : (2:ℂ)^(ν+μ) ≠ 0 := by simp
    have h2d : (2:ℂ)^(ν-μ) ≠ 0 := by simp
    have h22' : (2:ℂ)^(-μ) * 2^(ν+μ) = 2 * 2^(μ-1) * 2^(ν-μ) := by
      rw [← h22]; field_simp
    field_simp
    rw [show (π:ℂ)*(ν-μ)/2 = (ν-μ)*π/2 by ring, hpy]
    linear_combination Gamma μ * h22'
  rw [eL] at hT
  simp only [show ν+-μ = ν-μ by ring, show ν-(-μ) = ν+μ by ring] at hT
  refine hT.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have hc := BoundaryAsymptotics.one_sub_sq_cpow_half_mul μ hx
  simp only [ferrersQ, ferrersW1, ferrersW2]
  simp only [show ν+-μ = ν-μ by ring, show ν-(-μ) = ν+μ by ring, show -(-μ)/2 = μ/2 by ring]
  rw [show (1-ν-(-μ))/2 = (1-(ν-μ))/2 by ring]
  linear_combination (-(-π/2*sin ((ν-μ)*π/2)*(2^(-μ)*Gamma ((ν-μ+1)/2)/Gamma ((ν+μ+2)/2)) *
    regularizedGaussHypergeometric (-(ν-μ)/2) ((ν+μ+1)/2) (1/2) ((x:ℂ)^2)) -
    π/2*cos ((ν-μ)*π/2)*(2^(-μ)*Gamma ((ν-μ+2)/2)/Gamma ((ν+μ+1)/2)) *
          ((x:ℂ) * regularizedGaussHypergeometric ((1-(ν-μ))/2) ((ν+μ+2)/2) (3/2) ((x:ℂ)^2))) * hc

/-- `u ~ v` when `u = v g` eventually and `g → 1`. -/
theorem BoundaryAsymptotics.isEquivalent_of_eventuallyEq_mul {l : Filter ℝ} {u v g : ℝ → ℂ}
    (h : u =ᶠ[l] fun x => v x * g x) (hg : Tendsto g l (𝓝 1)) : u ~[l] v := by
  have h1 : g ~[l] Function.const _ (1:ℂ) := (isEquivalent_const_iff_tendsto one_ne_zero).mpr hg
  have h2 := (IsEquivalent.refl (u := v)).mul h1
  have e : v * Function.const ℝ (1:ℂ) = v := by funext x; simp
  rw [e] at h2
  exact h2.congr_left (h.symm.trans (Eventually.of_forall fun x => rfl))

/-- Transfer of a weighted limit to an asymptotic equivalence: if `r u → K` and `r v → M`
with `K, M ≠ 0`, then `u ~ (K/M) v`. -/
theorem BoundaryAsymptotics.isEquivalent_of_tendsto {l : Filter ℝ} {u v r : ℝ → ℂ} {K M : ℂ}
    (hu : Tendsto (fun x => r x * u x) l (𝓝 K)) (hv : Tendsto (fun x => r x * v x) l (𝓝 M))
    (hK : K ≠ 0) (hM : M ≠ 0) :
    u ~[l] fun x => K / M * v x := by
  have hne : ∀ᶠ x in l, r x * v x ≠ 0 := hv.eventually_ne hM
  have hg : Tendsto (fun x => (r x * u x) / (r x * v x) * (M / K)) l (𝓝 1) := by
    have := ((hu.div hv hM).mul_const (M / K))
    rwa [show K / M * (M / K) = 1 by field_simp] at this
  refine (BoundaryAsymptotics.isEquivalent_of_eventuallyEq_mul ?_ hg)
  filter_upwards [hne] with x hx
  have hr : r x ≠ 0 := left_ne_zero_of_mul hx
  have hvx : v x ≠ 0 := right_ne_zero_of_mul hx
  field_simp

/-- `(1-x²)^(μ/2) (2/(1-x))^(μ/2) → 2^μ` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_weight_left (μ : ℂ) :
    Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^(μ/2) * (2/(1-(x:ℂ)))^(μ/2)) (𝓝[<] 1) (𝓝 (2^μ)) := by
  have hc : ContinuousAt (fun x : ℝ => (2*(1+(x:ℂ)))^(μ/2)) 1 :=
    ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
  have h4 : (2*(1+((1:ℝ):ℂ)))^(μ/2) = (2:ℂ)^μ := by
    have hl : (log (2:ℂ)).im = 0 := by
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ← ofReal_log (by norm_num), ofReal_im]
    rw [show (2*(1+((1:ℝ):ℂ))) = (2:ℂ)^(2:ℂ) by norm_num,
      ← cpow_mul _ (by simp [hl, Real.pi_pos]) (by simp [hl, Real.pi_pos.le])]
    ring_nf
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rw [h4] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have h1 : (0:ℝ) ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  have h2 : (0:ℝ) ≤ 2/(1-x) := div_nonneg (by norm_num) (by linarith [hx.2])
  have hx1 : (1:ℝ)-x ≠ 0 := by linarith [hx.2]
  have e := mul_cpow_ofReal_nonneg h1 h2 (μ/2)
  push_cast at e
  rw [← e]
  congr 1
  have : (1:ℂ)-x ≠ 0 := by exact_mod_cast hx1
  field_simp; ring

/-- `2^(μ-1)/2^μ = 1/2`. -/
theorem BoundaryAsymptotics.two_cpow_sub_one_div (μ : ℂ) : (2:ℂ)^(μ-1) / 2^μ = 1/2 := by
  have h2 : (2:ℂ) ≠ 0 := by norm_num
  rw [cpow_sub _ _ h2, cpow_one]
  have : (2:ℂ)^μ ≠ 0 := by simp
  field_simp

/-- `cos(μπ) ≠ 0` when `Re μ > 0` and `μ` is not a positive half-odd integer. -/
theorem BoundaryAsymptotics.cos_ne_zero {μ : ℂ} (hμ : 0 < μ.re) (hh : ∀ n : ℕ, μ ≠ n+1/2) : cos
    (μ*π) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hμk : μ = k + 1/2 := by
    have e : μ * π = (k + 1/2) * π := by rw [hk]; ring
    exact mul_right_cancel₀ hpi e
  have hre : (0:ℝ) < k + 1/2 := by
    have := congrArg re hμk; simp at this; linarith
  have hk0 : 0 ≤ k := by
    by_contra hneg; push Not at hneg
    have : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  exact hh n (by rw [hμk]; push_cast; ring)

/-- `1/x² → 1⁻` as `x → 1⁺`. -/
theorem BoundaryAsymptotics.tendsto_recip_sq_nhdsGT :
    Tendsto (fun x : ℝ => 1/x^2) (𝓝[>] (1:ℝ)) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((by fun_prop (disch := norm_num) : ContinuousAt (fun x : ℝ => 1/x^2)
                   1).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    simp only [mem_Iio]
    rw [div_lt_one (by positivity)]; nlinarith

/-- `1-1/x² → 1⁻` as `x → ∞`. -/
theorem BoundaryAsymptotics.tendsto_one_sub_recip_sq_atTop :
    Tendsto (fun x : ℝ => 1-1/x^2) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => 1/x^2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (two_ne_zero)))
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [mem_Iio]
    have : 0 < 1/x^2 := by positivity
    linarith

/-- For `x > 1`, the inherited branch is `(x²-1)^(μ/2) = x^μ (1-1/x²)^(μ/2)`. -/
theorem BoundaryAsymptotics.branchPower_eq (μ : ℂ) {x : ℝ} (hx : 1 < x) :
    legendreBranchPower μ x = (x:ℂ)^μ * (1-1/(x:ℂ)^2)^(μ/2) := by
  have h0 : (0:ℝ) < x := by linarith
  have h1 : (0:ℝ) < x-1 := by linarith
  have h2 : (0:ℝ) < x+1 := by linarith
  have h3 : (0:ℝ) < 1-1/x^2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have e3 : (1-1/(x:ℂ)^2) = ((1-1/x^2:ℝ):ℂ) := by push_cast; ring
  have l3 : Real.log (1-1/x^2) = Real.log (x-1) + Real.log (x+1) - 2*Real.log x := by
    rw [show 1-1/x^2 = (x-1)*(x+1)/x^2 by field_simp; ring, Real.log_div (by positivity)
      (by positivity), Real.log_mul h1.ne' h2.ne', Real.log_pow]
    push_cast; ring
  have hl1 : log ((x:ℂ)-1) = (Real.log (x-1):ℂ) := by
    rw [show (x:ℂ)-1 = ((x-1:ℝ):ℂ) by push_cast; ring, ofReal_log h1.le]
  have hl2 : log ((x:ℂ)+1) = (Real.log (x+1):ℂ) := by
    rw [show (x:ℂ)+1 = ((x+1:ℝ):ℂ) by push_cast; ring, ofReal_log h2.le]
  rw [legendreBranchPower, cpow_def_of_ne_zero (ofReal_ne_zero.mpr h0.ne'),
    cpow_def_of_ne_zero (by rw [e3]; exact ofReal_ne_zero.mpr h3.ne'), ← exp_add, e3,
    ← ofReal_log h3.le, ← ofReal_log h0.le, l3, hl1, hl2]
  congr 1; push_cast; ring

/-- `Γ((t+1)/2)⁻¹ Γ((t+2)/2)⁻¹ = 2^t Γ(t+1)⁻¹ / √π` (reciprocal duplication, all `t`). -/
theorem BoundaryAsymptotics.recip_half_Gammas (t : ℂ) :
    (Gamma ((t+1)/2))⁻¹ * (Gamma ((t+2)/2))⁻¹ = 2^t * (Gamma (t+1))⁻¹ / (Real.sqrt π : ℂ) := by
  have hsq : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2:ℂ)^t ≠ 0 := by simp
  rw [inv_Gamma_add_one_eq_duplication t, cpow_neg]
  field_simp

/-- Boundary limit behind DLMF 14.8.11 for every order with `Re μ > 0`:
`(1-1/x²)^(μ/2) 𝑸^μ_ν(x) → 2^(μ-1) Γ(μ)/Γ(ν+μ+1)` as `x → 1⁺`. -/
theorem BoundaryAsymptotics.olverQ_tendsto (ν : ℂ) {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun x : ℝ => (1-1/(x:ℂ)^2)^(μ/2) * olverQ ν μ x) (𝓝[>] 1)
      (𝓝 (2^(μ-1) * Gamma μ * (Gamma (ν+μ+1))⁻¹)) := by
  have h1 := (BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one_neg (a := (ν+μ+2)/2)
      (b := (ν+μ+1)/2) (c := ν+3/2)
    (by rw [show ν+3/2-(ν+μ+2)/2-(ν+μ+1)/2 = -μ by ring, neg_re]; linarith)).comp
    BoundaryAsymptotics.tendsto_recip_sq_nhdsGT
  rw [show (ν+μ+2)/2+(ν+μ+1)/2-(ν+3/2) = μ by ring] at h1
  have hc : ContinuousAt (fun x : ℝ => (x:ℂ)^μ / (x:ℂ)^(ν+μ+1)) 1 := by
    refine ContinuousAt.div ?_ ?_ (by simp)
    · exact ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
    · exact ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
  have hc1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  simp only [ofReal_one, one_cpow, div_one] at hc1
  have hT := (hc1.mul h1).const_mul ((Real.sqrt π:ℂ) / 2^(ν+1))
  have eK : (Real.sqrt π:ℂ) / 2^(ν+1) * (1 * (Gamma μ * ((Gamma ((ν+μ+2)/2))⁻¹ *
      (Gamma ((ν+μ+1)/2))⁻¹))) = 2^(μ-1) * Gamma μ * (Gamma (ν+μ+1))⁻¹ := by
    have hd := BoundaryAsymptotics.recip_half_Gammas (ν+μ)
    have hsq : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : (2:ℂ)^(ν+μ) = 2^(ν+1) * 2^(μ-1) := by
      rw [← cpow_add _ _ (by norm_num)]; ring_nf
    have h2n : (2:ℂ)^(ν+1) ≠ 0 := by simp
    rw [show (Gamma ((ν+μ+2)/2))⁻¹ * (Gamma ((ν+μ+1)/2))⁻¹ =
      (Gamma ((ν+μ+1)/2))⁻¹ * (Gamma ((ν+μ+2)/2))⁻¹ by ring, hd, h2]
    field_simp
  rw [eK] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have h0 : (0:ℝ) < x := by linarith
  have h3 : (0:ℝ) < 1-1/x^2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have e3 : (1-1/(x:ℂ)^2) = ((1-1/x^2:ℝ):ℂ) := by push_cast; ring
  have hne : ((1-1/x^2:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr h3.ne'
  simp only [Function.comp_apply, olverQ]
  rw [BoundaryAsymptotics.branchPower_eq μ hx]
  have hpp : (1-1/(x:ℂ)^2)^(μ/2) * (1-1/(x:ℂ)^2)^(μ/2) = (1-1/(x:ℂ)^2)^μ := by
    rw [← cpow_add _ _ (by rw [e3]; exact hne)]; ring_nf
  have hx0 : (x:ℂ)^(ν+μ+1) ≠ 0 := by simp [h0.ne']
  have h2n : (2:ℂ)^(ν+1) ≠ 0 := by simp
  push_cast
  rw [← hpp]
  field_simp

/-- `4^(μ/2) = 2^μ`. -/
theorem BoundaryAsymptotics.four_cpow_half (μ : ℂ) : (4:ℂ)^(μ/2) = 2^μ := by
  have hl : (log (2:ℂ)).im = 0 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ← ofReal_log (by norm_num), ofReal_im]
  rw [show (4:ℂ) = (2:ℂ)^(2:ℂ) by norm_num,
    ← cpow_mul _ (by simp [hl, Real.pi_pos]) (by simp [hl, Real.pi_pos.le])]
  ring_nf

/-- `(1-1/x²)^(μ/2) (2/(x-1))^(μ/2) → 2^μ` as `x → 1⁺`. -/
theorem BoundaryAsymptotics.tendsto_weight_right (μ : ℂ) :
    Tendsto (fun x : ℝ => (1-1/(x:ℂ)^2)^(μ/2) * (2/((x:ℂ)-1))^(μ/2)) (𝓝[>] 1) (𝓝 (2^μ)) := by
  have hc : ContinuousAt (fun x : ℝ => (2*((x:ℂ)+1)/(x:ℂ)^2)^(μ/2)) 1 :=
    ContinuousAt.cpow (by fun_prop (disch := norm_num)) continuousAt_const (Or.inl (by norm_num))
  have h4 : (2*(((1:ℝ):ℂ)+1)/((1:ℝ):ℂ)^2)^(μ/2) = (2:ℂ)^μ := by
    rw [← BoundaryAsymptotics.four_cpow_half]; norm_num
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  rw [h4] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have h1 : (0:ℝ) ≤ 1-1/x^2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have h2 : (0:ℝ) ≤ 2/(x-1) := div_nonneg (by norm_num) (by linarith)
  have e := mul_cpow_ofReal_nonneg h1 h2 (μ/2)
  push_cast at e
  rw [← e]
  congr 1
  have : (x:ℂ)-1 ≠ 0 := by exact_mod_cast (show x-1 ≠ 0 by linarith)
  have : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
  field_simp; ring

/-- Boundary limit behind DLMF 14.8.12, valid for every order: when `Re ν > -1/2`,
`x^(-ν) P^μ_ν(x) → 2^ν Γ(ν+1/2)/(√π Γ(ν-μ+1))` as `x → ∞`. -/
theorem BoundaryAsymptotics.associatedP_tendsto_atTop {ν : ℂ} (hν : -1/2 < ν.re) (μ : ℂ) :
    Tendsto (fun x : ℝ => (x:ℂ)^(-ν) * associatedP ν μ x) atTop
      (𝓝 (2^ν * Gamma (ν+1/2) * (Gamma (ν-μ+1))⁻¹ / (Real.sqrt π : ℂ))) := by
  have h1 := (BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one (a := (-μ-ν)/2)
      (b := (-μ-ν+1)/2) (c := -μ+1)
    (by rw [show -μ+1-(-μ-ν)/2-(-μ-ν+1)/2 = ν+1/2 by ring, add_re]; norm_num; linarith)).comp
    BoundaryAsymptotics.tendsto_one_sub_recip_sq_atTop
  rw [show -μ+1-(-μ-ν)/2-(-μ-ν+1)/2 = ν+1/2 by ring, show -μ+1-(-μ-ν)/2 = ((ν-μ)+2)/2 by ring,
    show -μ+1-(-μ-ν+1)/2 = ((ν-μ)+1)/2 by ring] at h1
  have hw : Tendsto (fun x : ℝ => (1-1/(x:ℂ)^2)^((-μ)/2)) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun w : ℂ => (1-w)^((-μ)/2)) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (by norm_num)
    have h0 : Tendsto (fun x : ℝ => 1/(x:ℂ)^2) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => ((1/x^2 : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) :=
        (continuous_ofReal.tendsto 0).comp (by
          simpa [Function.comp_def] using
              (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (two_ne_zero))))
      simpa using h
    have := hc.tendsto.comp h0
    simpa [Function.comp_def] using this
  have hT := (hw.mul h1).const_mul ((2:ℂ)^μ)
  have eK : (2:ℂ)^μ * (1 * (Gamma (ν+1/2) * ((Gamma (((ν-μ)+2)/2))⁻¹ * (Gamma (((ν-μ)+1)/2))⁻¹))) =
      2^ν * Gamma (ν+1/2) * (Gamma (ν-μ+1))⁻¹ / (Real.sqrt π : ℂ) := by
    have hd := BoundaryAsymptotics.recip_half_Gammas (ν-μ)
    have h2 : (2:ℂ)^μ * 2^(ν-μ) = 2^ν := by rw [← cpow_add _ _ (by norm_num)]; ring_nf
    rw [show (Gamma (((ν-μ)+2)/2))⁻¹ * (Gamma (((ν-μ)+1)/2))⁻¹ =
      (Gamma ((ν-μ+1)/2))⁻¹ * (Gamma ((ν-μ+2)/2))⁻¹ by ring, hd, ← h2]
    ring
  rw [eK] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have h0 : (0:ℝ) < x := by linarith
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have hz : (x:ℂ)-1 ∈ slitPlane := Or.inl (by simp; linarith)
  have hq := associatedP_neg_eq_quadratic ν (-μ) hz (by simp; linarith)
  rw [neg_neg] at hq
  simp only [Function.comp_apply]
  rw [hq, BoundaryAsymptotics.branchPower_eq (-μ) hx]
  have hp : (x:ℂ)^(-ν) * (x:ℂ)^(ν-(-μ)) * (x:ℂ)^(-μ) = 1 := by
    rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]; ring_nf; simp
  push_cast
  linear_combination (-(2:ℂ)^μ * ((1-1/(x:ℂ)^2)^((-μ)/2)) *
    regularizedGaussHypergeometric ((-μ-ν)/2) ((-μ-ν+1)/2) (-μ+1) (1-1/(x:ℂ)^2)) * hp

/-- Regular-`c` case of the zero-balanced logarithmic limit. -/
theorem BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_log_of_regular {a b : ℂ}
    (hc : ∀ k : ℕ, a + b ≠ -(k : ℂ)) :
    Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b (a+b) x /
        (-Real.log (1 - x) : ℂ)) (𝓝[<] 1)
      (𝓝 ((Gamma a)⁻¹ * (Gamma b)⁻¹)) := by
  have hΓ : Gamma (a+b) ≠ 0 := Gamma_ne_zero fun k hk => hc k hk
  have hA := (zero_balanced_limit hc).div_const (Gamma (a+b))
  have e : Gamma (a + b) / (Gamma a * Gamma b) / Gamma (a+b) = (Gamma a)⁻¹ * (Gamma b)⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (Gamma (a+b)), mul_assoc, mul_inv_cancel₀ hΓ,
      mul_one, mul_inv]
  rw [e] at hA
  refine hA.congr' ?_
  filter_upwards [BoundaryAsymptotics.eventually_norm_lt_one] with x hx
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx,
      regularizedGaussHypergeometricFun_eq_div_Gamma hc]
  ring

/-- DLMF 15.4.21 for the regularized function, valid for all `a, b`:
`𝐅(a,b;a+b;x) / (-ln(1-x)) → 1/(Γ(a)Γ(b))` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_log (a b : ℂ) :
    Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b (a+b) x /
        (-Real.log (1 - x) : ℂ)) (𝓝[<] 1)
      (𝓝 ((Gamma a)⁻¹ * (Gamma b)⁻¹)) := by
  by_cases hc : ∀ k : ℕ, a + b ≠ -(k : ℂ)
  · exact BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_log_of_regular hc
  push Not at hc
  obtain ⟨n, hn⟩ := hc
  have hc2 : ∀ k : ℕ, (a+n+1) + (b+n+1) ≠ -(k : ℂ) := fun k hk => by
    have e : (a+n+1) + (b+n+1) = (n:ℂ)+2 := by linear_combination hn
    rw [e] at hk
    have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hT := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_log_of_regular hc2
  have hx : Tendsto (fun x : ℝ => (x:ℂ)^(n+1)) (𝓝[<] 1) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun x : ℝ => (x:ℂ)^(n+1)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  have hT2 := (hx.const_mul (pochhammer a (n+1) * pochhammer b (n+1))).mul hT
  have e : pochhammer a (n+1) * pochhammer b (n+1) * 1 * ((Gamma (a+n+1))⁻¹ * (Gamma (b+n+1))⁻¹) =
      (Gamma a)⁻¹ * (Gamma b)⁻¹ := by
    have ha := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat a (n+1)
    have hb := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat b (n+1)
    push_cast at ha hb
    rw [show a+(n+1) = a+n+1 by ring] at ha
    rw [show b+(n+1) = b+n+1 by ring] at hb
    rw [← ha, ← hb]; ring
  rw [e] at hT2
  refine hT2.congr' ?_
  filter_upwards [BoundaryAsymptotics.eventually_norm_lt_one] with x hx
  rw [hn, regularizedGaussHypergeometric_neg_nat _ _ _ (mem_cutPlane_of_norm_lt_one hx),
    show (n:ℂ)+2 = (a+n+1)+(b+n+1) by linear_combination -hn]
  ring

/-- Boundary limit behind DLMF 14.8.14, valid for every order:
`x^(1/2) P^μ_{-1/2}(x) / ln x → 2^(1/2)/(√π Γ(1/2-μ))` as `x → ∞`. -/
theorem BoundaryAsymptotics.associatedP_half_tendsto_atTop (μ : ℂ) :
    Tendsto (fun x : ℝ => (x:ℂ)^(1/2:ℂ) / (Real.log x : ℂ) * associatedP (-1/2) μ x) atTop
      (𝓝 (2^(1/2:ℂ) * (Gamma (1/2-μ))⁻¹ / (Real.sqrt π : ℂ))) := by
  have h1 := (BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_log ((1/2-μ)/2)
      ((3/2-μ)/2)).comp
    BoundaryAsymptotics.tendsto_one_sub_recip_sq_atTop
  have hw : Tendsto (fun x : ℝ => (1-1/(x:ℂ)^2)^((-μ)/2)) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun w : ℂ => (1-w)^((-μ)/2)) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (by norm_num)
    have h0 : Tendsto (fun x : ℝ => 1/(x:ℂ)^2) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => ((1/x^2 : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) :=
        (continuous_ofReal.tendsto 0).comp (by
          simpa [Function.comp_def] using
              (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (two_ne_zero))))
      simpa using h
    have := hc.tendsto.comp h0
    simpa [Function.comp_def] using this
  have hT := (hw.mul h1).const_mul ((2:ℂ)^μ * 2)
  have eK : (2:ℂ)^μ * 2 * (1 * ((Gamma ((1/2-μ)/2))⁻¹ * (Gamma ((3/2-μ)/2))⁻¹)) =
      2^(1/2:ℂ) * (Gamma (1/2-μ))⁻¹ / (Real.sqrt π : ℂ) := by
    have hd := BoundaryAsymptotics.recip_half_Gammas (-1/2-μ)
    rw [show (-1/2-μ+1)/2 = (1/2-μ)/2 by ring, show (-1/2-μ+2)/2 = (3/2-μ)/2 by ring,
      show -1/2-μ+1 = 1/2-μ by ring] at hd
    have h2 : (2:ℂ)^μ * 2 * 2^(-1/2-μ) = 2^(1/2:ℂ) := by
      conv_lhs => rw [show (2:ℂ)^μ * 2 * 2^(-1/2-μ) = 2^μ * 2^(1:ℂ) * 2^(-1/2-μ) by rw [cpow_one]]
      rw [← cpow_add _ _ (by norm_num), ← cpow_add _ _ (by norm_num)]; ring_nf
    rw [hd, ← h2]; ring
  rw [eK] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have h0 : (0:ℝ) < x := by linarith
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have hlog : (0:ℝ) < Real.log x := Real.log_pos hx
  have hl : (-Real.log (1 - (1-1/x^2)) : ℂ) = 2 * (Real.log x : ℂ) := by
    rw [show (1:ℝ) - (1-1/x^2) = (x^2)⁻¹ by ring, Real.log_inv, Real.log_pow]; push_cast; ring
  have hz : (x:ℂ)-1 ∈ slitPlane := Or.inl (by simp; linarith)
  have hq := associatedP_neg_eq_quadratic (-1/2) (-μ) hz (by simp; linarith)
  rw [neg_neg] at hq
  simp only [Function.comp_apply]
  rw [hq, BoundaryAsymptotics.branchPower_eq (-μ) hx, hl]
  have hp : (x:ℂ)^(1/2:ℂ) * (x:ℂ)^(-1/2-(-μ)) * (x:ℂ)^(-μ) = 1 := by
    rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]; ring_nf; simp
  have hc : (1/2-μ)/2 + (3/2-μ)/2 = -μ+1 := by ring
  have hlc : (Real.log x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlog.ne'
  push_cast
  rw [show ((-μ - -1/2)/2 : ℂ) = (1/2-μ)/2 by ring, show ((-μ - -1/2 + 1)/2 : ℂ) =
                                                (3/2-μ)/2 by ring,
    show (-μ + 1 : ℂ) = (1/2-μ)/2 + (3/2-μ)/2 by ring]
  linear_combination (-(2:ℂ)^μ * ((1-1/(x:ℂ)^2)^((-μ)/2)) *
    regularizedGaussHypergeometric ((1/2-μ)/2) ((3/2-μ)/2) ((1/2-μ)/2 + (3/2-μ)/2) (1-1/(x:ℂ)^2) /
      (Real.log x : ℂ)) * hp

end DLMF.Legendre

end
