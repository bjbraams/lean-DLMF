/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.Integrals.BarnesIntegrals
import DLMF.Hypergeometric.BetaIntegrals
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evaluation of Barnes's second integral

Two beta integrals and the two-Gamma Barnes transform express the vertical integral
in terms of Euler's Gauss integral. The remaining endpoint beta integral is a Gauss sum.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.4.3.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace DLMF.Gamma

/-- Open unit interval for the Euler beta integral. -/
private abbrev betaInterval : Set ℝ := Ioo 0 1

/-- Euler beta density with principal complex powers. -/
private def betaDensity (a b : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1)

/-- Continuity of the beta density in the open interval. -/
private theorem betaDensity_continuousOn (a b : ℂ) :
    ContinuousOn (betaDensity a b) betaInterval := by
  have hf : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (a - 1)) betaInterval :=
    Complex.continuous_ofReal.continuousOn.cpow_const
      (fun x hx => ofReal_mem_slitPlane.mpr hx.1)
  have hg : ContinuousOn (fun x : ℝ => (1 - (x : ℂ)) ^ (b - 1)) betaInterval :=
    (continuous_const.sub Complex.continuous_ofReal).continuousOn.cpow_const (fun x hx => by
      change 1 - (x : ℂ) ∈ slitPlane
      rw [← ofReal_one, ← ofReal_sub]
      exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2))
  exact hf.mul hg

/-- Integrability of the beta density for parameters with positive real parts. -/
private theorem integrableOn_betaDensity {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (betaDensity a b) betaInterval :=
  (betaIntegral_convergent ha hb).1.mono_set Ioo_subset_Ioc_self

/-- Imaginary powers of a positive real number have unit norm. -/
private theorem norm_cpow_I_mul_real {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖(u : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [norm_cpow_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), arg_ofReal_of_nonneg hu.le]
  simp [mul_re]

/-- Separate the oscillatory factor for one shifted beta parameter. -/
private theorem betaIntegral_add_I_mul_right (a b : ℂ) (t : ℝ) :
    betaIntegral (a + I * t) b =
      ∫ x in betaInterval, betaDensity a b x * (x : ℂ) ^ (I * (t : ℂ)) := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [betaDensity]
  rw [show a + I * (t : ℂ) - 1 = (a - 1) + I * t by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne')]
  ring

/-- Separate the oscillatory factor for opposite imaginary shifts. -/
private theorem betaIntegral_add_sub_I_mul (a b : ℂ) (t : ℝ) :
    betaIntegral (a + I * t) (b - I * t) =
      ∫ x in betaInterval, betaDensity a b x * ((x / (1 - x) : ℝ) : ℂ) ^ (I * (t : ℂ)) := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hy : 0 < 1 - x := sub_pos.mpr hx.2
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hy₀ : (1 - (x : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.mpr hy.ne'
  simp only [betaDensity]
  rw [show a + I * (t : ℂ) - 1 = (a - 1) + I * t by ring,
    show b - I * (t : ℂ) - 1 = (b - 1) - I * t by ring,
    cpow_add _ _ hx₀, cpow_sub _ _ hy₀, ofReal_div, div_cpow_ofReal_nonneg hx.1.le hy.le,
    ofReal_sub, ofReal_one]
  simp only [div_eq_mul_inv]
  ring

/-- Interchange beta and Fourier integration against an integrable continuous function. -/
private theorem integral_beta_fourier_swap {G : ℝ → ℂ} (hGc : Continuous G)
    (hG : Integrable G) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {u : ℝ → ℝ}
    (hu : ContinuousOn u betaInterval) (hu₀ : ∀ x ∈ betaInterval, 0 < u x) :
    Integrable (fun t : ℝ => G t * ∫ x in betaInterval,
      betaDensity a b x * (u x : ℂ) ^ (I * (t : ℂ))) ∧
    (∫ t : ℝ, G t * ∫ x in betaInterval, betaDensity a b x * (u x : ℂ) ^ (I * (t : ℂ))) =
      ∫ x in betaInterval, betaDensity a b x * ∫ t : ℝ, G t * (u x : ℂ) ^ (I * (t : ℂ)) := by
  let ν := (volume : Measure ℝ).restrict betaInterval
  let S : Set (ℝ × ℝ) := univ ×ˢ betaInterval
  let f (z : ℝ × ℝ) := G z.1 * (betaDensity a b z.2 * (u z.2 : ℂ) ^ (I * (z.1 : ℂ)))
  have hμ : (volume : Measure ℝ).prod ν = (volume.prod volume).restrict S := by
    simpa only [ν, S, Measure.restrict_univ] using
      Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (univ : Set ℝ) betaInterval
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
  have hSnd : MapsTo Prod.snd S betaInterval := fun _ hz => hz.2
  have hu' : ContinuousOn (fun z : ℝ × ℝ => (u z.2 : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (hu.comp continuous_snd.continuousOn hSnd)
  have hPhase : ContinuousOn (fun z : ℝ × ℝ => (u z.2 : ℂ) ^ (I * (z.1 : ℂ))) S :=
    hu'.cpow ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).continuousOn)
      (fun z hz => ofReal_mem_slitPlane.mpr (hu₀ _ hz.2))
  have hFc : ContinuousOn f S := (hGc.comp continuous_fst).continuousOn.mul
    (((betaDensity_continuousOn a b).comp continuous_snd.continuousOn hSnd).mul hPhase)
  have hm : AEStronglyMeasurable f ((volume : Measure ℝ).prod ν) :=
    hμ.symm ▸ hFc.aestronglyMeasurable hS
  have hBeta : Integrable (betaDensity a b) ν := integrableOn_betaDensity ha hb
  have hInt : Integrable f ((volume : Measure ℝ).prod ν) :=
    (hG.norm.mul_prod hBeta.norm).mono' hm (by
      have hAE : ∀ᵐ z ∂(volume : Measure ℝ).prod ν, z ∈ S := hμ.symm ▸ ae_restrict_mem hS
      filter_upwards [hAE] with z hz
      simp only [f, norm_mul, norm_cpow_I_mul_real (hu₀ _ hz.2), mul_one, le_refl])
  refine ⟨?_, ?_⟩
  · simpa only [f, ν, integral_const_mul] using hInt.integral_prod_left
  · have H := integral_integral_swap (f := fun t x => f (t, x)) hInt
    have he (x t : ℝ) : f (t, x) = betaDensity a b x * (G t * (u x : ℂ) ^ (I * (t : ℂ))) := by
      dsimp only [f]
      ring
    have hR (x : ℝ) : (∫ t : ℝ, f (t, x)) =
        betaDensity a b x * ∫ t : ℝ, G t * (u x : ℂ) ^ (I * (t : ℂ)) := by
      simp only [he, integral_const_mul]
    simp_rw [hR] at H
    simpa only [f, ν, integral_const_mul] using H

/-- Product of Gamma factors with opposite imaginary shifts. -/
private def gammaPair (a b : ℂ) (t : ℝ) : ℂ := Gamma (a + I * t) * Gamma (b - I * t)

/-- A point in the right half-plane avoids every nonpositive integer. -/
private theorem not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -n := by
  intro h
  have hn := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Continuity of the shifted Gamma product for right half-plane parameters. -/
private theorem continuous_gammaPair {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Continuous (gammaPair a b) := by
  have ha' (t : ℝ) : 0 < (a + I * (t : ℂ)).re := by simpa [mul_re] using ha
  have hb' (t : ℝ) : 0 < (b - I * (t : ℂ)).re := by simpa [mul_re] using hb
  have h₁ : Continuous (fun t : ℝ => a + I * (t : ℂ)) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => b - I * (t : ℂ)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hg₁ : ContinuousAt (fun x : ℝ => Gamma (a + I * (x : ℂ))) t :=
    ContinuousAt.comp' (f := fun x : ℝ => a + I * (x : ℂ))
      (continuousAt_Gamma _ (not_neg_nat_of_re_pos (ha' t))) h₁.continuousAt
  have hg₂ : ContinuousAt (fun x : ℝ => Gamma (b - I * (x : ℂ))) t :=
    ContinuousAt.comp' (f := fun x : ℝ => b - I * (x : ℂ))
      (continuousAt_Gamma _ (not_neg_nat_of_re_pos (hb' t))) h₂.continuousAt
  exact hg₁.mul hg₂

/-- Beta integral representation of the shifted Gamma product. -/
private theorem gammaPair_eq_beta {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (t : ℝ) :
    gammaPair a b t = Gamma (a + b) * ∫ x in betaInterval,
      betaDensity a b x * ((x / (1 - x) : ℝ) : ℂ) ^ (I * (t : ℂ)) := by
  rw [gammaPair,
    Gamma_mul_Gamma_eq_betaIntegral (by simpa [mul_re] using ha) (by simpa [mul_re] using hb),
    show a + I * (t : ℂ) + (b - I * t) = a + b by ring,
    betaIntegral_add_sub_I_mul]

/-- Uniform bound for the Gamma product from the absolute beta integral. -/
private theorem norm_gammaPair_le {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (t : ℝ) :
    ‖gammaPair a b t‖ ≤ ‖Gamma (a + b)‖ * ∫ x in betaInterval, ‖betaDensity a b x‖ := by
  rw [gammaPair_eq_beta ha hb, norm_mul]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [norm_mul, norm_cpow_I_mul_real (div_pos hx.1 (sub_pos.mpr hx.2)), mul_one]

/-- Integrability of a product of two shifted Gamma pairs. -/
private theorem integrable_gammaPair_mul {a b d e : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hd : 0 < d.re) (he : 0 < e.re) : Integrable (fun t => gammaPair a d t * gammaPair b e t) := by
  have hG : Integrable (gammaPair a d) := integrable_Gamma_add_mul_Gamma_sub ha hd
  have hg := (continuous_gammaPair ha hd).mul (continuous_gammaPair hb he)
  let C := ‖Gamma (b + e)‖ * ∫ x in betaInterval, ‖betaDensity b e x‖
  refine (hG.norm.mul_const C).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_gammaPair_le hb he t) (norm_nonneg _)

/-- Beta integral expression for a quotient of shifted Gamma factors. -/
private theorem gamma_div_gamma_eq_beta {c K : ℂ} (hc : 0 < c.re) (hK : 0 < K.re) (t : ℝ) :
    Gamma (c + I * t) / Gamma (c + K + I * t) =
      (∫ x in betaInterval, betaDensity c K x * (x : ℂ) ^ (I * (t : ℂ))) / Gamma K := by
  have h := betaIntegral_eq_Gamma_mul_div (c + I * (t : ℂ)) K
    (by simpa [mul_re] using hc) hK
  rw [show c + I * (t : ℂ) + K = c + K + I * t by ring, betaIntegral_add_I_mul_right] at h
  rw [h]
  field_simp [Gamma_ne_zero_of_re_pos hK]

/-- Reduction of an oscillatory integral of four Gamma factors. -/
private theorem integral_four_gamma_cpow {a b d e : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hd : 0 < d.re) (he : 0 < e.re) {x : ℝ} (hx : x ∈ betaInterval) :
    (∫ t : ℝ, gammaPair a d t * gammaPair b e t * (x : ℂ) ^ (I * (t : ℂ))) =
      (Gamma (b + e) * (2 * Real.pi * Gamma (a + d))) *
        ∫ y in betaInterval, betaDensity b e y * (((x * (y / (1 - y))) : ℝ) : ℂ) ^ d *
          ((1 + x * (y / (1 - y)) : ℝ) : ℂ) ^ (-(a + d)) := by
  let u (y : ℝ) := x * (y / (1 - y))
  have hu : ContinuousOn u betaInterval := by
    change ContinuousOn (fun y : ℝ => x * (y / (1 - y))) betaInterval
    exact continuousOn_const.mul (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun y hy => (sub_pos.mpr hy.2).ne'))
  have hu₀ (y : ℝ) (hy : y ∈ betaInterval) : 0 < u y :=
    mul_pos hx.1 (div_pos hy.1 (sub_pos.mpr hy.2))
  have hs := (integral_beta_fourier_swap (continuous_gammaPair ha hd)
    (integrable_Gamma_add_mul_Gamma_sub ha hd) hb he hu hu₀).2
  calc
    _ = Gamma (b + e) * ∫ t : ℝ, gammaPair a d t *
          ∫ y in betaInterval, betaDensity b e y * (u y : ℂ) ^ (I * (t : ℂ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [gammaPair_eq_beta hb he]
        have hp : (∫ y in betaInterval,
            betaDensity b e y * ((y / (1 - y) : ℝ) : ℂ) ^ (I * (t : ℂ))) *
              (x : ℂ) ^ (I * (t : ℂ)) =
            ∫ y in betaInterval, betaDensity b e y * (u y : ℂ) ^ (I * (t : ℂ)) := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
          dsimp only [u]
          rw [ofReal_mul, mul_cpow_ofReal_nonneg hx.1.le
            (div_nonneg hy.1.le (sub_nonneg.mpr hy.2.le))]
          ring
        rw [← hp]
        ring
    _ = Gamma (b + e) * ∫ y in betaInterval,
          betaDensity b e y * ∫ t : ℝ, gammaPair a d t * (u y : ℂ) ^ (I * (t : ℂ)) := by rw [hs]
    _ = _ := by
      rw [mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      change betaDensity b e y * (∫ t : ℝ, Gamma (a + I * t) * Gamma (d - I * t) *
        (u y : ℂ) ^ (I * (t : ℂ))) = _
      rw [integral_Gamma_mul_Gamma_mul_cpow ha hd (hu₀ y hy)]
      dsimp only [u]
      ring

/-- Combine the beta density with the power from the inner integral. -/
private theorem betaDensity_mul_cpow {a b d e : ℂ} {x y : ℝ}
    (hx : x ∈ betaInterval) (hy : y ∈ betaInterval) :
    betaDensity b e y * ((x * (y / (1 - y)) : ℝ) : ℂ) ^ d *
        ((1 + x * (y / (1 - y)) : ℝ) : ℂ) ^ (-(a + d)) =
      (x : ℂ) ^ d * (betaDensity (b + d) (a + e) y *
        (1 - (1 - (x : ℂ)) * (y : ℂ)) ^ (-(a + d))) := by
  let r : ℝ := 1 - y
  let v : ℝ := 1 - (1 - x) * y
  have hr : 0 < r := sub_pos.mpr hy.2
  have hv : 0 < v := by
    change 0 < 1 - (1 - x) * y
    apply sub_pos.mpr
    calc (1 - x) * y < 1 * y := mul_lt_mul_of_pos_right (by linarith [hx.1]) hy.1
      _ < 1 := by simpa using hy.2
  have hh : 1 + x * (y / r) = v / r := by
    dsimp only [v]
    field_simp [hr.ne']
    dsimp only [r]
    ring
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.1.ne'
  have hyPow : (y : ℂ) ^ (b - 1) * (y : ℂ) ^ d = (y : ℂ) ^ (b + d - 1) := by
    rw [← cpow_add _ _ hyC]
    congr 1
    ring
  have hrPow : ((r : ℂ) ^ (e - 1) / (r : ℂ) ^ d) * (r : ℂ) ^ (a + d) =
      (r : ℂ) ^ (a + e - 1) := by
    rw [← cpow_sub _ _ hrC, ← cpow_add _ _ hrC]
    congr 1
    ring
  have Er : (r : ℂ) = 1 - (y : ℂ) := by simp [r]
  have Ev : (v : ℂ) = 1 - (1 - (x : ℂ)) * (y : ℂ) := by push_cast [v]; rfl
  simp only [betaDensity, ← Er, ← Ev]
  change _ * ((x * (y / r) : ℝ) : ℂ) ^ d * ((1 + x * (y / r) : ℝ) : ℂ) ^ (-(a + d)) = _
  rw [hh, ofReal_mul, mul_cpow_ofReal_nonneg hx.1.le (div_nonneg hy.1.le hr.le),
    ofReal_div, div_cpow_ofReal_nonneg hy.1.le hr.le, ofReal_div,
    div_cpow_ofReal_nonneg hv.le hr.le, cpow_neg (r : ℂ) (a + d), div_inv_eq_mul, ← hyPow, ← hrPow]
  ring

/-- Evaluate the four-Gamma integral through a Gauss hypergeometric function. -/
private theorem integral_four_gamma_cpow_eq_gauss {a b d e : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hd : 0 < d.re) (he : 0 < e.re) {x : ℝ} (hx : x ∈ betaInterval) :
    (∫ t : ℝ, gammaPair a d t * gammaPair b e t * (x : ℂ) ^ (I * (t : ℂ))) =
      (Gamma (b + e) * (2 * Real.pi * Gamma (a + d)) *
        (Gamma (b + d) * Gamma (a + e) / Gamma (a + b + d + e))) *
          ((x : ℂ) ^ d * ordinaryHypergeometric (a + d) (b + d)
            (a + b + d + e) ((1 - x : ℝ) : ℂ)) := by
  let K := a + b + d + e
  have hK : 0 < K.re := by simp only [K, add_re]; linarith
  have hz : ‖((1 - x : ℝ) : ℂ)‖ < 1 := by
    simp only [norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]
    linarith [hx.1]
  have hs : K - (b + d) = a + e := by dsimp only [K]; ring
  have hbd : 0 < (b + d).re := by simp only [add_re]; linarith
  have hae : 0 < (a + e).re := by simp only [add_re]; linarith
  have hE := Hypergeometric.ordinaryHypergeometric_eq_integral (a := a + d) (b := b + d)
    (c := K) (z := ((1 - x : ℝ) : ℂ)) hbd (by simpa only [hs] using hae) hz
  rw [hs, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_sub, ofReal_one] at hE
  rw [integral_four_gamma_cpow ha hb hd he hx]
  have hI : (∫ y in betaInterval, betaDensity b e y * ((x * (y / (1 - y)) : ℝ) : ℂ) ^ d *
        ((1 + x * (y / (1 - y)) : ℝ) : ℂ) ^ (-(a + d))) =
      (x : ℂ) ^ d * ∫ y in betaInterval, betaDensity (b + d) (a + e) y *
        (1 - (1 - (x : ℂ)) * (y : ℂ)) ^ (-(a + d)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ hy => betaDensity_mul_cpow hx hy)
  rw [hI]
  -- Solve Euler's representation for the integral.
  have hEuler' : (∫ y in betaInterval, betaDensity (b + d) (a + e) y *
        (1 - (1 - (x : ℂ)) * (y : ℂ)) ^ (-(a + d))) =
      (Gamma (b + d) * Gamma (a + e) / Gamma K) *
        ordinaryHypergeometric (a + d) (b + d) K ((1 - x : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one, hE]
    simp only [betaDensity]
    field_simp [Gamma_ne_zero_of_re_pos hK, Gamma_ne_zero_of_re_pos hbd,
      Gamma_ne_zero_of_re_pos hae]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    rw [mul_comm (y : ℂ) (1 - (x : ℂ))]
  rw [hEuler']
  dsimp only [K]
  ring

/-- Evaluate the reflected Gauss integral for right half-plane parameters. -/
private theorem integral_gauss_reflected {a b c d e : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re) :
    let K := a + b + d + e
    (∫ x in betaInterval, betaDensity c K x *
        ((x : ℂ) ^ d * ordinaryHypergeometric (a + d) (b + d) K ((1 - x : ℝ) : ℂ))) =
      Gamma K * Gamma (c + d) * Gamma (c + e) /
        (Gamma (b + c + d + e) * Gamma (a + c + d + e)) := by
  dsimp only
  let K := a + b + d + e
  let f (x : ℝ) := betaDensity K (c + d) x * ordinaryHypergeometric (a + d) (b + d) K (x : ℂ)
  have hK : 0 < K.re := by simp only [K, add_re]; linarith
  have hcd : 0 < (c + d).re := by simp only [add_re]; linarith
  have hex : c + d + K - (a + d) - (b + d) = c + e := by dsimp only [K]; ring
  have h₁ : c + d + K - (a + d) = b + c + d + e := by dsimp only [K]; ring
  have h₂ : c + d + K - (b + d) = a + c + d + e := by dsimp only [K]; ring
  have hF := Hypergeometric.integral_cpow_mul_ordinaryHypergeometric
    (a := a + d) (b := b + d) (c := K) (σ := c + d) hK hcd (by rw [hex, add_re]; linarith)
  rw [hex, h₁, h₂] at hF
  have hChange := intervalIntegral.integral_comp_sub_left f (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hChange
  change (∫ x in betaInterval, betaDensity c K x *
    ((x : ℂ) ^ d * ordinaryHypergeometric (a + d) (b + d) K ((1 - x : ℝ) : ℂ))) = _
  have hEval : (∫ x in betaInterval, f x) = _ := hF
  rw [← hEval, ← hChange]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [f, betaDensity, ofReal_sub, ofReal_one, sub_sub_cancel]
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hp : (x : ℂ) ^ (c - 1) * (x : ℂ) ^ d = (x : ℂ) ^ (c + d - 1) := by
    rw [← cpow_add _ _ hxC]
    congr 1
    ring
  rw [← hp]
  ring

/-- Reduction of the second Barnes integral to the reflected Gauss integral. -/
private theorem integral_secondBarnesKernel_eq {a b c d e : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re) :
    let K := a + b + d + e
    let f (t : ℝ) := gammaPair a d t * gammaPair b e t *
      (Gamma (c + I * t) / Gamma (c + K + I * t))
    Integrable f ∧
      (∫ t, f t) = 2 * Real.pi *
        (Gamma (a + d) * Gamma (b + d) * Gamma (c + d) *
          Gamma (a + e) * Gamma (b + e) * Gamma (c + e) /
          (Gamma K * Gamma (a + c + d + e) * Gamma (b + c + d + e))) := by
  dsimp only
  let K := a + b + d + e
  let g (t : ℝ) := gammaPair a d t * gammaPair b e t
  have hK : 0 < K.re := by simp only [K, add_re]; linarith
  have hg : Continuous g := (continuous_gammaPair ha hd).mul (continuous_gammaPair hb he)
  have hgi : Integrable g := integrable_gammaPair_mul ha hb hd he
  have hF := integral_beta_fourier_swap hg hgi hc hK (u := id) continuous_id.continuousOn
    (fun x hx => hx.1)
  simp only [id_eq] at hF
  have hf (t : ℝ) : g t * (Gamma (c + I * t) / Gamma (c + K + I * t)) =
      (g t * ∫ x in betaInterval, betaDensity c K x * (x : ℂ) ^ (I * (t : ℂ))) / Gamma K := by
    rw [gamma_div_gamma_eq_beta hc hK]
    ring
  change Integrable (fun t : ℝ => g t * (Gamma (c + I * t) / Gamma (c + K + I * t))) ∧
    (∫ t : ℝ, g t * (Gamma (c + I * t) / Gamma (c + K + I * t))) = _
  simp_rw [hf]
  refine ⟨hF.1.div_const _, ?_⟩
  rw [integral_div, hF.2]
  let C := Gamma (b + e) * (2 * Real.pi * Gamma (a + d)) *
    (Gamma (b + d) * Gamma (a + e) / Gamma K)
  have hI : (∫ x in betaInterval, betaDensity c K x * (∫ t : ℝ, g t * (x : ℂ) ^ (I * (t : ℂ)))) =
      C * ∫ x in betaInterval, betaDensity c K x *
        ((x : ℂ) ^ d * ordinaryHypergeometric (a + d) (b + d) K ((1 - x : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    dsimp only [g, C]
    rw [integral_four_gamma_cpow_eq_gauss ha hb hd he hx]
    ring
  rw [hI, integral_gauss_reflected ha hb hc hd he]
  dsimp only [C, K]
  field_simp [Gamma_ne_zero_of_re_pos hK]

/-- Barnes's second lemma on the imaginary axis for parameters of positive real part. -/
theorem barnes_second_lemma_at_zero (a b c d e : ℂ) (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re) :
    let f (t : ℝ) := (Gamma (a + I * t) * Gamma (b + I * t) * Gamma (c + I * t) *
      (Gamma (d - I * t) * Gamma (e - I * t))) / Gamma (a + b + c + d + e + I * t)
    Integrable f ∧ (∫ t, f t) / (2 * Real.pi) =
      Gamma (a + d) * Gamma (b + d) * Gamma (c + d) *
        Gamma (a + e) * Gamma (b + e) * Gamma (c + e) /
        (Gamma (a + b + d + e) * Gamma (a + c + d + e) * Gamma (b + c + d + e)) := by
  dsimp only
  have h := integral_secondBarnesKernel_eq ha hb hc hd he
  dsimp only at h
  have hfun (t : ℝ) : (Gamma (a + I * t) * Gamma (b + I * t) * Gamma (c + I * t) *
      (Gamma (d - I * t) * Gamma (e - I * t))) / Gamma (a + b + c + d + e + I * t) =
      gammaPair a d t * gammaPair b e t *
        (Gamma (c + I * t) / Gamma (c + (a + b + d + e) + I * t)) := by
    unfold gammaPair
    rw [show c + (a + b + d + e) + I * (t : ℂ) = a + b + c + d + e + I * t by ring]
    ring
  simp_rw [hfun]
  refine ⟨h.1, ?_⟩
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [h.2, mul_comm (2 * Real.pi : ℂ), mul_div_cancel_right₀ _ hπ]

end DLMF.Gamma
