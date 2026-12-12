/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.IncompleteGamma.Asymptotics.LargeArgumentRemainders
import DLMF.IncompleteGamma.Asymptotics.FixedRatioKernel
import DLMF.Elementary.Basic.LambertWLogMap
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Laplace kernel for the negative-parameter incomplete Gamma expansion

For positive `λ`, the logarithmic integral for `Γ(-a, λa)` has phase
`λ (exp t - 1) + t`. After changing variables by this phase, the Laplace
kernel is the reciprocal of one plus Wright's omega function, translated by
`λ + log λ`. Its Taylor coefficients are the polynomials of DLMF 8.11.9.
The angular restriction in DLMF §8.11(iii) places the rotated rays inside the
domain of the translated omega function. For the saddle geometry and the
corresponding expansion, see Nemes, *The resurgence properties of the
incomplete gamma function II*, Stud. Appl. Math. 135 (2015), 86–116.
-/

public noncomputable section

open Asymptotics Complex Filter Set DLMF.Core DLMF.Elementary
open scoped Real Topology Interval ComplexConjugate

namespace DLMF.Confluent

open IncompleteGammaAsymptotics

/-- The angular width available for the deformed Laplace kernel. -/
private def negativeRatioWidth (lam0 : ℝ) : ℝ :=
  π - arg ((↑(lam0 + Real.log lam0) : ℂ) + π * I)

/-- Both boundary angles are strictly inside the principal argument interval. -/
private theorem negativeRatioWidth_pos_lt_pi (lam0 : ℝ) :
    0 < negativeRatioWidth lam0 ∧ negativeRatioWidth lam0 < π := by
  let c : ℂ := (↑(lam0 + Real.log lam0) : ℂ) + π * I
  have hc : c.im = π := by simp [c, mul_im]
  have hpos : 0 < c.im := hc.symm ▸ Real.pi_pos
  have harg₀ : 0 < c.arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hpos.le)
    (fun h => hpos.ne' (arg_eq_zero_iff.mp h.symm).2)
  have harg₁ : c.arg < π := arg_lt_pi_iff.mpr (Or.inr hpos.ne')
  exact ⟨sub_pos.mpr harg₁, sub_lt_self _ harg₀⟩

/-- Along a ray of admissible angle, the translated Wright omega argument avoids its cuts. -/
private theorem negativeRatio_ray_mem_lambertOmegaDomain (lam0 : ℝ) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : |θ| < negativeRatioWidth lam0) :
    (r : ℂ) * exp (θ * I) + ↑(lam0 + Real.log lam0) ∈ lambertOmegaDomain := by
  let c : ℝ := lam0 + Real.log lam0
  let A : ℂ := c + π * I
  have hAim : A.im = π := by simp [A, mul_im]
  have hAre : A.re = c := by simp [A, mul_re]
  have hArg : 0 < A.arg := by
    have hpos : 0 < A.im := by rw [hAim]; exact Real.pi_pos
    exact lt_of_le_of_ne (arg_nonneg_iff.mpr hpos.le)
      (fun h => hpos.ne' (arg_eq_zero_iff.mp h.symm).2)
  have hupper {y : ℝ} (hy : |y| < negativeRatioWidth lam0) (hy0 : 0 ≤ y) :
      (r : ℂ) * exp (y * I) + (c : ℂ) ∈ lambertOmegaDomain := by
    let T : ℂ := (r : ℂ) * exp (y * I)
    have hsum : y + A.arg < π := by
      rw [abs_of_nonneg hy0] at hy
      exact add_lt_of_lt_sub_right hy
    have hyπ : y ≤ π := by linarith
    have hTim : 0 ≤ T.im := by
      rw [show T = (r : ℂ) * exp (y * I) from rfl, im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hy0 hyπ)
    have hmul : 0 ≤ (T * A).im := by
      have he :
          T * A = (↑(r * ‖A‖ : ℝ) : ℂ) * exp (((y + A.arg : ℝ) : ℂ) * I) := by
        dsimp only [T]
        conv_lhs => rw [← norm_mul_exp_arg_mul_I A]
        rw [ofReal_mul, ofReal_add, add_mul, exp_add]
        ring
      rw [he, im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_nonneg (mul_nonneg hr (norm_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hsum.le)
    rw [mem_lambertOmegaDomain]
    by_contra h
    push Not at h
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at h
    change T.re + c ≤ -1 ∧ |T.im| = π at h
    rw [abs_of_nonneg hTim] at h
    rw [mul_im, hAim, hAre, h.2] at hmul
    have hneg : π * (T.re + c) < 0 := mul_neg_of_pos_of_neg Real.pi_pos (by linarith [h.1])
    nlinarith
  rcases le_total 0 θ with hθ0 | hθ0
  · exact hupper hθ hθ0
  · have h := hupper (y := -θ) (by rwa [abs_neg]) (neg_nonneg.mpr hθ0)
    have hEq : conj ((r : ℂ) * exp (θ * I) + (c : ℂ)) =
        (r : ℂ) * exp ((-θ : ℝ) * I) + (c : ℂ) := by
      simp only [map_add, map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg, ofReal_neg, neg_mul]
    rw [← hEq, mem_lambertOmegaDomain, conj_re, conj_im, abs_neg] at h
    exact h

/-- The inverse of `z + log z` has the Wright omega derivative. -/
private theorem hasDerivAt_lambertLogMapInv {ζ : ℂ} (hζ : ζ ∈ lambertOmegaDomain) :
    HasDerivAt lambertLogMapInv (lambertLogMapInv ζ / (1 + lambertLogMapInv ζ)) ζ := by
  let v := lambertLogMapInv ζ
  have hv := (lambertLogMapInv_spec hζ).1
  have hv0 := slitPlane_ne_zero hv
  have hv1 : 1 + v ≠ 0 := by
    intro he
    have hneg : v = -1 := by linear_combination he
    change v ∈ slitPlane at hv
    rw [hneg, mem_slitPlane_iff] at hv
    norm_num at hv
  have hd := (differentiableAt_lambertLogMapInv hζ).hasDerivAt
  have hp : HasDerivAt lambertLogMap (1 + v⁻¹) v :=
    (hasDerivAt_id v).add (hasDerivAt_log hv)
  have he : lambertLogMap ∘ lambertLogMapInv =ᶠ[𝓝 ζ] id := by
    filter_upwards [isOpen_lambertOmegaDomain.mem_nhds hζ] with z hz
    exact (lambertLogMapInv_spec hz).2
  have h := ((hp.comp ζ hd).congr_of_eventuallyEq he.symm).deriv
  simp only [deriv_id] at h
  have hh : (1 + v⁻¹) * deriv lambertLogMapInv ζ = 1 := h.symm
  have hfactor : 1 + v⁻¹ = (1 + v) / v := by
    rw [add_div, div_self hv0, one_div, add_comm]
  rw [hfactor, div_mul_eq_mul_div, div_eq_iff hv0, one_mul] at hh
  exact hd.congr_deriv ((eq_div_iff hv1).2 (by simpa only [mul_comm] using hh))

/-- Inverse phase expressed through a translated Lambert logarithmic inverse. -/
private def negativeRatioPhaseInverse (lam0 : ℝ) (u : ℂ) : ℂ :=
  -lambertLogMapInv (u + ↑(lam0 + Real.log lam0))

/-- Domain of the inverse phase for a negative ratio. -/
private def negativeRatioDomain (lam0 : ℝ) : Set ℂ :=
  {u | u + ↑(lam0 + Real.log lam0) ∈ lambertOmegaDomain}

/-- The translated Lambert domain is open. -/
private theorem isOpen_negativeRatioDomain (lam0 : ℝ) : IsOpen (negativeRatioDomain lam0) :=
  isOpen_lambertOmegaDomain.preimage (by fun_prop)

/-- The negative ratio inverse avoids the singular value one. -/
private theorem negativeRatioPhaseInverse_ne_one (lam0 : ℝ) {u : ℂ}
    (hu : u ∈ negativeRatioDomain lam0) :
    negativeRatioPhaseInverse lam0 u ≠ 1 := by
  intro he
  have hv := (lambertLogMapInv_spec hu).1
  have he' : lambertLogMapInv (u + ↑(lam0 + Real.log lam0)) = -1 := by
    change -lambertLogMapInv (u + ↑(lam0 + Real.log lam0)) = 1 at he
    linear_combination -he
  rw [he', mem_slitPlane_iff] at hv
  norm_num at hv

/-- Differentiate the inverse phase for a negative ratio. -/
private theorem hasDerivAt_negativeRatioPhaseInverse (lam0 : ℝ) {u : ℂ}
    (hu : u ∈ negativeRatioDomain lam0) :
    HasDerivAt (negativeRatioPhaseInverse lam0)
      (negativeRatioPhaseInverse lam0 u / ((1 : ℂ) * (1 - negativeRatioPhaseInverse lam0 u)))
      u := by
  change HasDerivAt (-(fun t => lambertLogMapInv (t + ↑(lam0 + Real.log lam0))))
    _ u
  simpa only [negativeRatioPhaseInverse, Function.comp_def, id_eq, mul_one, one_mul,
    sub_neg_eq_add, neg_div] using ((hasDerivAt_lambertLogMapInv hu).comp u
      ((hasDerivAt_id u).add_const ↑(lam0 + Real.log lam0))).neg

/-- Real values of the negative ratio inverse. -/
private theorem negativeRatioPhaseInverse_real {lam0 : ℝ} (hlam0 : 0 < lam0) (t : ℝ) :
    negativeRatioPhaseInverse lam0 (↑(lam0 * (Real.exp t - 1) + t) : ℂ) =
      -(↑(lam0 * Real.exp t) : ℂ) := by
  have hpos : 0 < lam0 * Real.exp t := by positivity
  have hmap : lambertLogMap (↑(lam0 * Real.exp t) : ℂ) =
      ↑(lam0 * (Real.exp t - 1) + t) + ↑(lam0 + Real.log lam0) := by
    rw [lambertLogMap, ← Complex.ofReal_log hpos.le,
      Real.log_mul hlam0.ne' (Real.exp_ne_zero _), Real.log_exp]
    push_cast
    ring
  rw [negativeRatioPhaseInverse, ← hmap,
    lambertLogMapInv_lambertLogMap (ofReal_mem_slitPlane.mpr hpos)]

/-- Bound the density of the negative ratio integral. -/
private theorem norm_negativeRatioDensity_le {lam0 : ℝ} {u : ℂ} (hu : u ∈ negativeRatioDomain lam0)
    (hR : 4 + π + |lam0 + Real.log lam0| ≤ ‖u‖) :
    ‖fixedRatioDerivative 1 (negativeRatioPhaseInverse lam0) 0 u‖ ≤ 2 := by
  let c := lam0 + Real.log lam0
  let v := lambertLogMapInv (u + (c : ℂ))
  have he : v + log v = u + (c : ℂ) := (lambertLogMapInv_spec hu).2
  have hphase : ‖u‖ ≤ ‖v‖ + ‖log v‖ + |c| := by
    have h : u = (v + log v) - (c : ℂ) := by rw [he, add_sub_cancel_right]
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (by simp [Complex.norm_real]))
  rw [fixedRatioDerivative_zero, negativeRatioPhaseInverse, one_mul, sub_neg_eq_add, add_comm]
  simpa only [sub_neg_eq_add] using norm_inv_sub_le_of_large_phase (s := -1) (by simp) hphase hR

/-- Fixed-ratio expansion of `Γ(-a, λa)` for positive real `λ`, in the angular sector
specified by DLMF §8.11(iii). -/
theorem upperIncompleteGamma_negative_ratio_expansion {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion
      (logSector (3 * π / 2 - arg ((↑(lam0 + Real.log lam0) : ℂ) + π * I) - δ))
      (fun (n : ℕ) (w : ℂ) => exp (-exp w * (w + Real.log lam0) - lam0 * exp w - (n + 1 : ℂ) * w) /
        (1 + (lam0 : ℂ)) ^ (2 * n + 1))
      (fun n => (incGammaLambdaPolynomial n).eval (-(lam0 : ℂ)))
      (fun w : ℂ => upperIncompleteGammaOnLog (-exp w) (w + Real.log lam0)) := by
  let β := negativeRatioWidth lam0
  let q := fixedRatioDerivative 1 (negativeRatioPhaseInverse lam0) 0
  let A (n : ℕ) := (1 + (lam0 : ℂ)) ^ (2 * n + 1)
  have hA (n : ℕ) : A n ≠ 0 := pow_ne_zero _
    (by exact_mod_cast (show (1 : ℝ) + lam0 ≠ 0 by positivity))
  have hq (t : ℝ) (_ : 0 < t) :
      q (↑(lam0 * (Real.exp t - 1) - (-1) * t) : ℂ) = 1 / ↑(lam0 * Real.exp t - (-1)) := by
    dsimp only [q]
    rw [neg_mul, one_mul, sub_neg_eq_add, fixedRatioDerivative_zero,
      negativeRatioPhaseInverse_real hlam0, one_mul, sub_neg_eq_add, ofReal_sub, ofReal_neg,
      ofReal_one, sub_neg_eq_add, add_comm]
  have hDiff' : DifferentiableOn ℂ q (negativeRatioDomain lam0) := fun u hu =>
    (differentiableAt_fixedRatioDensity one_ne_zero (negativeRatioPhaseInverse_ne_one lam0 hu)
      (hasDerivAt_negativeRatioPhaseInverse lam0 hu)).differentiableWithinAt
  have hDiff (r : ℝ) (hr : 0 < r) (θ : ℝ) (hθ : |θ| < β) :
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)) := by
    have hu : (r : ℂ) * exp (θ * I) ∈ negativeRatioDomain lam0 :=
      negativeRatio_ray_mem_lambertOmegaDomain lam0 hr.le hθ
    exact (hDiff' _ hu).differentiableAt ((isOpen_negativeRatioDomain lam0).mem_nhds hu)
  have h0 : (0 : ℂ) ∈ negativeRatioDomain lam0 := by
    simpa only [negativeRatioDomain, mem_ofPred_eq, ofReal_zero, zero_mul] using
      negativeRatio_ray_mem_lambertOmegaDomain lam0 (r := 0) (θ := 0) le_rfl
        (by simpa using (negativeRatioWidth_pos_lt_pi lam0).1)
  have hAnalytic : AnalyticAt ℂ q 0 := hDiff'.analyticOnNhd (isOpen_negativeRatioDomain lam0) 0 h0
  have hFar (r : ℝ) (hr : 4 + π + |lam0 + Real.log lam0| ≤ r) (θ : ℝ) (hθ : |θ| < β) :
      ‖q ((r : ℂ) * exp (θ * I))‖ ≤ 2 := by
    have hr0 : 0 ≤ r := (by positivity : 0 ≤ 4 + π + |lam0 + Real.log lam0|).trans hr
    apply norm_negativeRatioDensity_le (negativeRatio_ray_mem_lambertOmegaDomain lam0 hr0 hθ)
    simpa only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0]
      using hr
  have H := hasAsymptoticExpansion_upperIncompleteGamma_fixed_ratio
    hlam0 (show (-1 : ℝ) < lam0 by linarith) (negativeRatioWidth_pos_lt_pi lam0).1
    (negativeRatioWidth_pos_lt_pi lam0).2.le hδ hA hq hDiff
    hAnalytic (by norm_num : (0 : ℝ) ≤ 2) hFar
  have hδeq : π / 2 + β - δ =
      3 * π / 2 - arg ((↑(lam0 + Real.log lam0) : ℂ) + π * I) - δ := by
    dsimp [β, negativeRatioWidth]
    ring
  rw [hδeq] at H
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at H
  simp only [neg_mul]
  apply H.congr_coeff (congrFun ?_)
  funext n
  have hv : negativeRatioPhaseInverse lam0 0 = -(lam0 : ℂ) := by
    simpa using negativeRatioPhaseInverse_real hlam0 0
  dsimp only [q]
  rw [iteratedDeriv_fixedRatioDerivative (isOpen_negativeRatioDomain lam0) one_ne_zero
    (fun _ hu => negativeRatioPhaseInverse_ne_one lam0 hu)
    (fun _ hu => hasDerivAt_negativeRatioPhaseInverse lam0 hu) n h0,
    fixedRatioDerivative, hv, one_pow, one_mul, sub_neg_eq_add]
  simpa only [one_mul] using mul_div_cancel₀ _ (hA n)

end DLMF.Confluent
