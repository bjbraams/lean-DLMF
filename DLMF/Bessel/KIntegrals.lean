/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMFMathlib.Analysis.Asymptotics.ShiftedPowerLaplace
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel

import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
/-!
# Laplace-type integrals for `K_ν` (DLMF 10.32.8)

Kummer's relation `U(ν+½, 2ν+1, 2z) = π^{-1/2} eᶻ (2z)^{-ν} K_ν(z)` (DLMF 13.6.10) and the
Laplace integral for `U` (DLMF 13.4.4) give, for `Re ν > -½` and `Re z > 0`,

`K_ν(z) = √π (2z)^ν e^{-z} / Γ(ν+½) ∫₀^∞ e^{-2zt} t^{ν-½} (1+t)^{ν-½} dt`,

and the substitution `u = 1 + 2t` turns this into DLMF 10.32.8,

`K_ν(z) = √π (z/2)^ν / Γ(ν+½) ∫₁^∞ e^{-zu} (u²-1)^{ν-½} du`.

## Main results

* `besselK_eq_integral_tricomi`: the Tricomi form of the Laplace integral for `K_ν`.
* `besselK_eq_integral_Ioi_one`: the Laplace-type integral DLMF 10.32.8.
* `besselK_eq_shiftedPower_laplace_integral`: the positive-axis Laplace formula on `(0,∞)`.
-/

public section

open Complex MeasureTheory Set DLMF.Confluent
open scoped Real

noncomputable section

namespace DLMF.Bessel

/-- The Tricomi form of the Laplace integral for `K_ν`. -/
theorem besselK_eq_integral_tricomi {ν z : ℂ} (hν : -1 / 2 < ν.re) (hz : 0 < z.re) :
    besselK ν z = (Real.sqrt π : ℂ) * (2 * z) ^ ν * exp (-z) / Gamma (ν + 1 / 2) *
      ∫ t : ℝ in Ioi 0, exp (-(2 * z) * t) * (t : ℂ) ^ (ν - 1 / 2) *
        (1 + (t : ℂ)) ^ (ν - 1 / 2) := by
  have hzs : z ∈ slitPlane := Or.inl hz
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero (slitPlane_ne_zero hzs)
  have ha : 0 < (ν + 1 / 2).re := by simp; linarith
  have h2re : 0 < (2 * z).re := by simp; linarith
  have hU := kummerU_besselK ν z hzs
  rw [kummerU_laplace ha h2re] at hU
  have hexp : ν + 1 / 2 - 1 = ν - 1 / 2 := by ring
  have hexp' : 2 * ν + 1 - (ν + 1 / 2) - 1 = ν - 1 / 2 := by ring
  rw [hexp, hexp'] at hU
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow : (2 * z) ^ ν * (2 * z) ^ (-ν) = 1 := by
    rw [cpow_neg, mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl h2z))]
  set J := ∫ t : ℝ in Ioi 0, exp (-(2 * z) * t) * (t : ℂ) ^ (ν - 1 / 2) *
    (1 + (t : ℂ)) ^ (ν - 1 / 2)
  rw [show (Real.sqrt π : ℂ) * (2 * z) ^ ν * exp (-z) / Gamma (ν + 1 / 2) * J =
    (Real.sqrt π : ℂ) * (2 * z) ^ ν * exp (-z) * (1 / Gamma (ν + 1 / 2) * J) by ring, hU,
    exp_neg]
  have hE := exp_ne_zero z
  field_simp
  linear_combination (-besselK ν z) * hpow

/-- The affine substitution `u = 1 + 2t` on `(1, ∞)`. -/
theorem integral_Ioi_one_eq_two_mul (G : ℝ → ℂ) :
    ∫ u : ℝ in Ioi 1, G u = 2 * ∫ t : ℝ in Ioi 0, G (1 + 2 * t) := by
  have hscale := integral_comp_mul_left_Ioi (fun s => G (1 + s)) 0 (b := 2) two_pos
  rw [mul_zero] at hscale
  have hshift : ∫ s : ℝ in Ioi 0, G (1 + s) = ∫ u : ℝ in Ioi 1, G u := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have h : ∀ s : ℝ, (Ioi (0 : ℝ)).indicator (fun s => G (1 + s)) s =
        (Ioi (1 : ℝ)).indicator G (1 + s) := by
      intro s
      by_cases hs : 0 < s
      · rw [indicator_of_mem (show s ∈ Ioi 0 from hs),
          indicator_of_mem (show 1 + s ∈ Ioi 1 by simp [hs])]
      · rw [indicator_of_notMem (show s ∉ Ioi 0 from hs),
          indicator_of_notMem (show 1 + s ∉ Ioi 1 by simpa using hs)]
    simp_rw [h]
    exact integral_add_left_eq_self (fun u => (Ioi (1 : ℝ)).indicator G u) 1
  rw [← hshift, hscale]
  simp

/-- Laplace-type integral `K_ν(z) = √π (z/2)^ν / Γ(ν+½) ∫₁^∞ e^{-zu} (u²-1)^{ν-½} du`
for `Re ν > -½` and `Re z > 0` (DLMF 10.32.8). -/
@[dlmf 10.32.E8]
theorem besselK_eq_integral_Ioi_one {ν z : ℂ} (hν : -1 / 2 < ν.re) (hz : 0 < z.re) :
    besselK ν z = (Real.sqrt π : ℂ) * (z / 2) ^ ν / Gamma (ν + 1 / 2) *
      ∫ u : ℝ in Ioi 1, exp (-z * u) * ((u : ℂ) ^ 2 - 1) ^ (ν - 1 / 2) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  rw [integral_Ioi_one_eq_two_mul, besselK_eq_integral_tricomi hν hz]
  have hint : ∫ t : ℝ in Ioi 0, exp (-z * ((1 + 2 * t : ℝ) : ℂ)) *
        ((((1 + 2 * t : ℝ)) : ℂ) ^ 2 - 1) ^ (ν - 1 / 2) =
      exp (-z) * (4 : ℂ) ^ (ν - 1 / 2) * ∫ t : ℝ in Ioi 0, exp (-(2 * z) * t) *
        (t : ℂ) ^ (ν - 1 / 2) * (1 + (t : ℂ)) ^ (ν - 1 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have hsq : (((1 + 2 * t : ℝ)) : ℂ) ^ 2 - 1 = ((4 : ℝ) : ℂ) * ((t * (1 + t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsq, mul_cpow_ofReal_nonneg (by norm_num) (by positivity), ofReal_mul,
      mul_cpow_ofReal_nonneg ht0 (by linarith)]
    have he : exp (-z * ((1 + 2 * t : ℝ) : ℂ)) = exp (-z) * exp (-(2 * z) * t) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [he]
    push_cast
    ring
  rw [hint]
  have h4 : (4 : ℂ) ^ (ν - 1 / 2) = (4 : ℂ) ^ ν / 2 := by
    rw [cpow_sub _ _ (by norm_num)]
    congr 1
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h2z : (2 * z) ^ ν = (4 : ℂ) ^ ν * (z / 2) ^ ν := by
    rw [show 2 * z = ((4 : ℝ) : ℂ) * (z / 2) by push_cast; ring,
      ofReal_mul_cpow' (by norm_num) (div_ne_zero hz0 two_ne_zero)]
    norm_num
  rw [h4, h2z]
  ring

/-- Positive dilation converts Tricomi’s integral to a shifted Laplace integral. -/
private theorem tricomiIntegral_eq_laplaceKernel (μ τ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * (τ * θ)) * t) *
        t ^ (μ - 1 / 2) * (1 + t) ^ (μ - 1 / 2)) =
      (2 * θ) ^ (-(2 * μ)) * ∫ r in Ioi (0 : ℝ),
        Real.shiftedPowerWeight (μ - 1 / 2) (2 * θ) r * Real.exp (-(τ * r)) := by
  let a := μ - 1 / 2
  let k := 2 * θ
  let F (t : ℝ) := Real.exp (-(k * τ) * t) * t ^ a * (1 + t) ^ a
  have hk : 0 < k := by unfold k; positivity
  have h := integral_comp_mul_left_Ioi' F 0 (b := k⁻¹) (inv_pos.mpr hk)
  rw [mul_zero, smul_eq_mul] at h
  have he : (∫ r in Ioi (0 : ℝ), F (k⁻¹ * r)) =
      k ^ (-(2 * a)) * ∫ r in Ioi (0 : ℝ),
        Real.shiftedPowerWeight (μ - 1 / 2) (2 * θ) r * Real.exp (-(τ * r)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    have hb : 0 < k + r := by positivity
    have hh : k⁻¹ * r * (1 + k⁻¹ * r) = (k⁻¹ * k⁻¹) * (r * (k + r)) := by
      field_simp [hk.ne']
    unfold F Real.shiftedPowerWeight
    change Real.exp (-(k * τ) * (k⁻¹ * r)) * (k⁻¹ * r) ^ a * (1 + k⁻¹ * r) ^ a =
      k ^ (-(2 * a)) * ((r * (k + r)) ^ a * Real.exp (-(τ * r)))
    rw [show -(k * τ) * (k⁻¹ * r) = -(τ * r) by field_simp [hk.ne'], mul_assoc,
      ← Real.mul_rpow (by positivity) (by positivity), hh,
      Real.mul_rpow (by positivity) (mul_pos hr' hb).le,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hk.le,
      ← Real.rpow_neg hk.le, ← Real.rpow_add hk, show -a + -a = -(2 * a) by ring]
    ring
  rw [show -(2 * (τ * θ)) = -(k * τ) by unfold k; ring]
  change (∫ t in Ioi (0 : ℝ), F t) = _
  rw [← h, he, ← mul_assoc, show k⁻¹ = k ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
    ← Real.rpow_add hk,
    show -1 + -(2 * a) = -(2 * μ) by unfold a; ring]

/-- The positive-axis Laplace formula for `K_μ(k ξ)` with the integration variable
shifted to start at zero. The order satisfies `μ > -1/2` and both `k` and `ξ` are positive. -/
theorem besselK_eq_shiftedPower_laplace_integral {μ k ξ : ℝ} (hμ : -1 / 2 < μ)
    (hk : 0 < k) (hξ : 0 < ξ) :
    besselK (μ : ℂ) ((k * ξ : ℝ) : ℂ) = Complex.ofReal
      ((Real.sqrt π * (k / (2 * ξ)) ^ μ / Real.Gamma (μ + 1 / 2)) * Real.exp (-(k * ξ)) *
        ∫ r in Ioi (0 : ℝ),
          Real.shiftedPowerWeight (μ - 1 / 2) (2 * ξ) r * Real.exp (-(k * r))) := by
  let z := k * ξ
  let a := μ - 1 / 2
  have hz : 0 < z := mul_pos hk hξ
  have h := besselK_eq_integral_tricomi (ν := (μ : ℂ)) (z := (z : ℂ))
    (by simpa only [Complex.ofReal_re] using hμ)
    (by simpa only [Complex.ofReal_re] using hz)
  have hJ : (∫ t : ℝ in Ioi 0, Complex.exp (-(2 * (z : ℂ)) * t) * (t : ℂ) ^ ((μ : ℂ) - 1 / 2) *
      (1 + (t : ℂ)) ^ ((μ : ℂ) - 1 / 2)) = Complex.ofReal
      (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * z) * t) * t ^ a * (1 + t) ^ a) := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
      (integral_complex_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun t => Real.exp (-(2 * z) * t) * t ^ a * (1 + t) ^ a))
    have ht' : 0 < t := ht
    rw [show ((μ : ℂ) - 1 / 2) = (a : ℂ) by unfold a; push_cast; ring,
      show (1 : ℂ) + t = ((1 + t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht'.le, ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 + t),
      show -(2 * (z : ℂ)) * t = ((-(2 * z) * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [h, hJ, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    show (2 : ℂ) * (z : ℂ) = ((2 * z : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * z),
    show (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [show z = k * ξ from rfl, show a = μ - 1 / 2 from rfl, tricomiIntegral_eq_laplaceKernel μ k hξ]
  have hpow : (2 * (k * ξ)) ^ μ * (2 * ξ) ^ (-(2 * μ)) = (k / (2 * ξ)) ^ μ := by
    have hb : 0 < 2 * ξ := by positivity
    rw [show 2 * (k * ξ) = k * (2 * ξ) by ring, Real.mul_rpow hk.le hb.le, mul_assoc,
      ← Real.rpow_add hb, show μ + -(2 * μ) = -μ by ring, Real.rpow_neg hb.le,
      ← div_eq_mul_inv, ← Real.div_rpow hk.le hb.le]
  rw [← hpow]
  ring

end DLMF.Bessel
