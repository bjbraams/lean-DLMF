/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.ComplexEnvelopes
public import DLMF.AsymptoticApproximations.ODE.ComplexAiryKernels
public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral
import DLMFMathlib.Analysis.Complex.Sqrt
import DLMFMathlib.Analysis.ODE.ComplexGreenEquation
import DLMFMathlib.Analysis.ODE.LinearODEContinuation
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Complex turning-point expansions with certified variation errors

The square-root lift is normalized in the reference recessive sector, and paths
avoid the turning point before their evaluation endpoint. This retains a genuine
continued branch of the phase. Every estimate uses the same lift for both
coefficient variations and includes the source's choice of adjacent modulus.
The two Airy weights are reciprocal on the progressive sector pair, giving
one Green bound for both the value and the derivative.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
Theorem 9.1, pp. 417–418.
-/

public noncomputable section

open Complex Set Filter ODE DLMF.Airy.ComplexEnvelope
open scoped Real Topology

namespace DLMF.AsymptoticApproximations

namespace ComplexAiry

open MeasureTheory

set_option maxHeartbeats 600000

/-- After multiplying by the path speed, the weighted Airy forcing is
controlled by the two coefficient-variation densities. -/
private theorem norm_weighted_airy_forcing_le
    {u v z p q r ε : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (hp : p ^ 2 = z) {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hz : v * z ∈ sector j ∪ sector (j - σ)) (n : ℕ)
    {d d₀ dₙ : ℝ} (hd : 0 ≤ d) (hd₀ : 0 ≤ d₀) (hdₙ : 0 ≤ dₙ)
    (hq : ‖q‖ * d = 2 * ‖p‖ * d₀) (hr : ‖r‖ * d = 2 * ‖p‖ * dₙ) :
    let M := modulus (j + σ) (v * z)
    let E := weight j (v * z)
    let S := solution j (v * z)
    let φ := ‖ε‖ * E / M
    M * E * (2 * Real.pi / ‖v‖) * ‖q * ε + S * r / u ^ (2 * n)‖ * d ≤
      4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * dₙ +
        (4 * firstErrorConstant / ‖u‖ * d₀) * φ := by
  intro M E S φ
  have hn := norm_pos_iff.mpr hu
  obtain ⟨hv, _, hvEq⟩ := norm_scale_relations hu hscale
  have hm : 0 < M := ((envelope_properties (j + σ)).2.2.2 (v * z)).1
  have he : 0 < E := weight_pos j (v * z)
  have he₁ : ‖p‖ = Real.sqrt ‖z‖ := by
    rw [← hp, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have he₂ : (2 * Real.pi / ‖v‖) * (2 * ‖p‖) = 4 * Real.pi * Real.sqrt ‖v * z‖ / ‖u‖ := by
    rw [he₁, norm_mul, Real.sqrt_mul (norm_nonneg _), ← hvEq]
    field_simp [hv.ne', (Real.sqrt_pos.mpr hv).ne']
    ring
  have hnorm := norm_add_le (q * ε) (S * r / u ^ (2 * n))
  rw [norm_mul, norm_div, norm_mul, norm_pow] at hnorm
  have hf : ‖q * ε + S * r / u ^ (2 * n)‖ * d ≤
      (2 * ‖p‖) * (‖ε‖ * d₀ + ‖S‖ * dₙ / ‖u‖ ^ (2 * n)) := calc
    _ ≤ (‖q‖ * ‖ε‖ + ‖S‖ * ‖r‖ / ‖u‖ ^ (2 * n)) * d :=
      mul_le_mul_of_nonneg_right hnorm hd
    _ = ‖ε‖ * (‖q‖ * d) + ‖S‖ * (‖r‖ * d) / ‖u‖ ^ (2 * n) := by ring
    _ = _ := by rw [hq, hr]; ring
  obtain ⟨h₁, h₂⟩ := error_densities_le_on_pair hσ hz
  calc
    _ = M * E * (2 * Real.pi / ‖v‖) * (‖q * ε + S * r / u ^ (2 * n)‖ * d) := by ring
    _ ≤ M * E * (2 * Real.pi / ‖v‖) *
        ((2 * ‖p‖) * (‖ε‖ * d₀ + ‖S‖ * dₙ / ‖u‖ ^ (2 * n))) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (4 / ‖u‖ ^ (2 * n + 1) * dₙ) *
        (Real.pi * E * M * Real.sqrt ‖v * z‖ * ‖S‖) +
        (4 / ‖u‖ * d₀ * φ) * (Real.pi * Real.sqrt ‖v * z‖ * M ^ 2) := by
      rw [mul_assoc (M * E), ← mul_assoc (2 * Real.pi / ‖v‖), he₂, pow_succ]
      dsimp only [φ]
      field_simp [hm.ne', hn.ne']
      ring
    _ ≤ (4 / ‖u‖ ^ (2 * n + 1) * dₙ) * secondErrorConstant +
        (4 / ‖u‖ * d₀ * φ) * firstErrorConstant :=
      add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (mul_le_mul_of_nonneg_left h₁ (by dsimp only [φ]; positivity))
    _ = _ := by ring

/-- Forcing of the Airy remainder with the coefficient coupling included. -/
private def airyRemainderForcing (u v : ℂ) (j : ℤ) (n : ℕ)
    (ψ B ε : ℂ → ℂ) (z : ℂ) : ℂ :=
  ψ z * ε z + solution j (v * z) * (B z + 2 * z * deriv B z) / u ^ (2 * n)

/-- Analytic coefficient and error functions give an analytic forcing term for the Airy remainder.
-/
private theorem analyticOnNhd_airyRemainderForcing {D : Set ℂ}
    {ψ B ε : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ D) (hB : AnalyticOnNhd ℂ B D)
    (hε : AnalyticOnNhd ℂ ε D) (u v : ℂ) (j : ℤ) (n : ℕ) :
    AnalyticOnNhd ℂ (airyRemainderForcing u v j n ψ B ε) D := by
  have harg : AnalyticOnNhd ℂ (fun z : ℂ => v * z) D := analyticOnNhd_const.mul analyticOnNhd_id
  have hC := (analyticOnNhd_solution_univ j).comp harg (mapsTo_univ _ _)
  have he : AnalyticOnNhd ℂ (fun z : ℂ => B z + 2 * z * deriv B z) D :=
    hB.add ((analyticOnNhd_const.mul analyticOnNhd_id).mul hB.deriv)
  exact (hψ.mul hε).add ((hC.mul he).div_const (c := u ^ (2 * n)))

/-- The Euler recurrence at order zero identifies the leading control with the
perturbing coefficient. -/
private theorem leading_turningPoint_euler_eq {D : Set ℂ} (hD : IsOpen D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ} (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {z : ℂ} (hz : z ∈ D) :
    B 0 z + 2 * z * deriv (B 0) z = ψ z := by
  have he : A 0 =ᶠ[𝓝 z] fun _ => 1 := eventually_of_mem (hD.mem_nhds hz) hcoeff.2.2.1
  have hr := hcoeff.2.2.2.1 0 z hz
  change 2 * z * deriv (B 0) z + B 0 z = ψ z * A 0 z - deriv (deriv (A 0)) z at hr
  rw [hcoeff.2.2.1 z hz, he.deriv.deriv_eq, deriv_const', deriv_const, mul_one, sub_zero] at hr
  linear_combination hr

/-- At each source point the two Green kernels have the same forcing majorant
after dividing by their respective envelope. -/
private theorem norm_scaled_airy_forcing_kernels_le
    {u v z t : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hz : v * z ∈ sector j ∪ sector (j - σ)) (ht : v * t ∈ sector j ∪ sector (j - σ))
    (hE : weight j (v * z) ≤ weight j (v * t)) {F speed : ℂ} {C : ℝ}
    (hforce : modulus (j + σ) (v * t) * weight j (v * t) *
      (2 * Real.pi / ‖v‖) * ‖F‖ * ‖speed‖ ≤ C) :
    let U := fun z => solution j (v * z)
    let V := fun z => solution (j - σ) (v * z)
    let W := U t * deriv V t - deriv U t * V t
    ‖(U t * V z - V t * U z) / W * F * speed‖ ≤
      (modulus (j + σ) (v * z) / weight j (v * z)) * C ∧
    ‖(U t * deriv V z - V t * deriv U z) / W * F * speed‖ ≤
      (‖v‖ * derivativeModulus (j + σ) (v * z) / weight j (v * z)) * C := by
  intro U V W
  have hv := (norm_scale_relations hu hscale).1
  have hW : ‖W‖ = ‖v‖ / (2 * Real.pi) := norm_wronskian_scaled_solution hσ v t
  let L := modulus (j + σ) (v * t) * weight j (v * t)
  have hfinish {K : ℂ} {P : ℝ} (hP : 0 ≤ P) (h : ‖K‖ ≤ P * L) :
      ‖K / W * F * speed‖ ≤ P * C := calc
    _ = ‖K‖ * (2 * Real.pi / ‖v‖) * ‖F‖ * ‖speed‖ := by
      rw [norm_mul, norm_mul, norm_div, hW]
      field_simp [Real.pi_ne_zero, hv.ne']
    _ ≤ (P * L) * (2 * Real.pi / ‖v‖) * ‖F‖ * ‖speed‖ := by gcongr
    _ = P * (L * (2 * Real.pi / ‖v‖) * ‖F‖ * ‖speed‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hforce hP
  have hM := div_nonneg ((envelope_properties (j + σ)).2.2.2 (v * z)).1.le
    (weight_pos j (v * z)).le
  have hN := div_nonneg (mul_nonneg hv.le ((envelope_properties (j + σ)).2.2.2
    (v * z)).2.le) (weight_pos j (v * z)).le
  refine ⟨hfinish hM ?_, hfinish hN ?_⟩
  · have H := norm_greenKernel_le hσ hz ht hE
    refine H.trans_eq ?_
    dsimp only [L]
    ring
  · have H := norm_greenKernel_derivative_le hσ hz ht hE
    change ‖solution j (v * t) * deriv (fun z => solution (j - σ) (v * z)) z -
      solution (j - σ) (v * t) * deriv (fun z => solution j (v * z)) z‖ ≤ _
    rw [(hasDerivAt_scaled_solution (j - σ) v z).deriv, (hasDerivAt_scaled_solution j v z).deriv]
    rw [show solution j (v * t) * (v * derivative (j - σ) (v * z)) -
        solution (j - σ) (v * t) * (v * derivative j (v * z)) =
        v * (solution j (v * t) * derivative (j - σ) (v * z) -
          solution (j - σ) (v * t) * derivative j (v * z)) by ring, norm_mul]
    refine (mul_le_mul_of_nonneg_left H hv.le).trans_eq ?_
    dsimp only [L]
    ring

/-- On a compact portion of a progressive path away from the turning point,
the differentiated square-root primitive supplies the coefficient variation. -/
private theorem exists_airy_coefficient_variation_density
    {D : Set ℂ} {B : ℂ → ℂ} (hB : AnalyticOnNhd ℂ B D)
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) (j : ℤ)
    {γ p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D)
    (hbranch : ∀ t ∈ Icc a b, p t = scaledRoot u v j (γ t) ∧
      rotation j * (v * γ t) ∈ slitPlane) :
    ∃ r : ℝ → ℝ, IntervalIntegrable r volume a b ∧ (∀ t, 0 ≤ r t) ∧
      (∀ t ∈ Icc a b, ‖B (γ t) + 2 * γ t * deriv B (γ t)‖ * ‖deriv γ t‖ =
        2 * ‖p t‖ * r t) ∧
      ∀ t ∈ Icc a b, (∫ s in a..t, r s) =
        (eVariationOn (fun s => p s * B (γ s)) (Icc a t)).toReal := by
  let Ω := D ∩ {z | rotation j * (v * z) ∈ slitPlane}
  let F := fun z => scaledRoot u v j z * B z
  have hF : AnalyticOnNhd ℂ F Ω :=
    ((analyticOnNhd_scaledRoot u v j).mono inter_subset_right).mul (hB.mono inter_subset_left)
  have hmaps : MapsTo γ (uIcc a b) Ω := by
    rw [uIcc_of_le hab]
    exact fun t ht => ⟨himage ht, (hbranch t ht).2⟩
  let r := fun t => ‖deriv F (γ t) * deriv γ t‖
  have hr : IntervalIntegrable r volume a b :=
    (hγ.intervalIntegrable_deriv.continuousOn_mul
      (hF.deriv.continuousOn.comp hγ.continuousOn hmaps)).norm
  refine ⟨r, hr, fun t => norm_nonneg _, ?_, ?_⟩
  · intro t ht
    have H := deriv_scaledRoot_mul_euler hu hscale j (hbranch t ht).2 (hB _ (himage ht))
    change 2 * scaledRoot u v j (γ t) * deriv F (γ t) = _ at H
    rw [← H, ← (hbranch t ht).1]
    simp only [r, norm_mul, norm_ofNat, mul_assoc]
  · intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have H := integral_norm_deriv_mul_path_eq_variation hF ht.1 (hγ.mono hsub)
      (hmaps.mono_left hsub)
    have he : EqOn (F ∘ γ) (fun t => p t * B (γ t)) (Icc a t) := by
      intro s hs
      change scaledRoot u v j (γ s) * B (γ s) = _
      rw [← (hbranch s (Icc_subset_Icc_right ht.2 hs)).1]
    simpa only [eVariationOn.congr he] using H

/-- A compact piece of the progressive path admits the two pointwise majorants
for the zero-jet Airy Green error. -/
private theorem norm_airy_remainder_le_of_densities
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ B ε : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ D) (hB : AnalyticOnNhd ℂ B D) (hε : AnalyticOnNhd ℂ ε D)
    (hODE : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
      airyRemainderForcing u v j n ψ B ε z)
    {γ p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (h₀ : ε (γ a) = 0) (h₁ : deriv ε (γ a) = 0)
    (hpair : ∀ t ∈ Icc a b, v * γ t ∈ sector j ∪ sector (j - σ))
    (hE : AntitoneOn (fun t => weight j (v * γ t)) (Icc a b))
    (hroot : ∀ t ∈ Icc a b, p t ^ 2 = γ t)
    {r₀ rₙ : ℝ → ℝ} (hI₀ : IntervalIntegrable r₀ volume a b)
    (hIₙ : IntervalIntegrable rₙ volume a b)
    (hr₀ : ∀ t, 0 ≤ r₀ t) (hrₙ : ∀ t, 0 ≤ rₙ t)
    (hvar₀ : ∀ t ∈ Icc a b, ‖ψ (γ t)‖ * ‖deriv γ t‖ = 2 * ‖p t‖ * r₀ t)
    (hvarₙ : ∀ t ∈ Icc a b, ‖B (γ t) + 2 * γ t * deriv B (γ t)‖ * ‖deriv γ t‖ =
      2 * ‖p t‖ * rₙ t) :
    let M := fun t => modulus (j + σ) (v * γ t)
    let N := fun t => derivativeModulus (j + σ) (v * γ t)
    let E := fun t => weight j (v * γ t)
    max (‖ε (γ b)‖ / (M b / E b)) (‖deriv ε (γ b)‖ / (‖v‖ * N b / E b)) ≤
      (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * ∫ t in a..b, rₙ t) *
        Real.exp (4 * firstErrorConstant / ‖u‖ * ∫ t in a..b, r₀ t) := by
  intro M N E
  obtain ⟨hv, _, _⟩ := norm_scale_relations hu hscale
  let U := fun z => solution j (v * z)
  let V := fun z => solution (j - σ) (v * z)
  let F := airyRemainderForcing u v j n ψ B ε
  have harg : AnalyticOnNhd ℂ (fun z : ℂ => v * z) D := analyticOnNhd_const.mul analyticOnNhd_id
  have hUa : AnalyticOnNhd ℂ U D := (analyticOnNhd_solution_univ j).comp harg (mapsTo_univ _ _)
  have hVa : AnalyticOnNhd ℂ V D :=
    (analyticOnNhd_solution_univ (j - σ)).comp harg (mapsTo_univ _ _)
  have hW (z : ℂ) (_ : z ∈ D) : U z * deriv V z - deriv U z * V z ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖solution j (v * z) * deriv V z - deriv U z * solution (j - σ) (v * z)‖
    rw [norm_wronskian_scaled_solution hσ]
    positivity
  have hγc : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hZ : ContinuousOn (fun t => v * γ t) (Icc a b) := continuousOn_const.mul hγc
  have hP₀ : ContinuousOn (fun t => M t / E t) (Icc a b) :=
    ((envelope_properties (j + σ)).2.1.comp_continuousOn hZ).div
      ((envelope_properties j).1.comp_continuousOn hZ) (fun t _ => (weight_pos j _).ne')
  have hP₁ : ContinuousOn (fun t => ‖v‖ * N t / E t) (Icc a b) :=
    (continuousOn_const.mul ((envelope_properties (j + σ)).2.2.1.comp_continuousOn hZ)).div
      ((envelope_properties j).1.comp_continuousOn hZ) (fun t _ => (weight_pos j _).ne')
  let ρ := fun t => 4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * rₙ t
  let k := fun t => 4 * firstErrorConstant / ‖u‖ * r₀ t
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hR := norm_green_pair_le_mul_exp_of_pointwise_bounds hD hUa hVa hε
    (analyticOnNhd_airyRemainderForcing hψ hB hε u v j n)
    (fun z _ => deriv_deriv_scaled_solution hscale j z)
    (fun z _ => deriv_deriv_scaled_solution hscale (j - σ) z) hODE hW hab hγ himage h₀ h₁ hP₀ hP₁
    (fun t _ => div_pos ((envelope_properties (j + σ)).2.2.2 _).1 (weight_pos j _))
    (fun t _ => div_pos (mul_pos hv ((envelope_properties (j + σ)).2.2.2 _).2) (weight_pos j _))
    (hIₙ.const_mul (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1)))
    (hI₀.const_mul (4 * firstErrorConstant / ‖u‖))
    (fun t => mul_nonneg (by positivity [errorConstant_bounds.2.1]) (hrₙ t))
    (fun t => mul_nonneg (by positivity [errorConstant_bounds.1]) (hr₀ t))
  apply hR
  intro t ht s hs
  have hsb := Icc_subset_Icc_right ht.2 hs
  have H := norm_weighted_airy_forcing_le hu hscale (hroot s hsb) hσ (hpair s hsb) n
    (norm_nonneg _) (hr₀ s) (hrₙ s) (hvar₀ s hsb) (hvarₙ s hsb) (ε := ε (γ s))
  change M s * E s * (2 * Real.pi / ‖v‖) * ‖F (γ s)‖ * ‖deriv γ s‖ ≤
    ρ s + k s * (‖ε (γ s)‖ * E s / M s) at H
  have hφ : ‖ε (γ s)‖ * E s / M s = ‖ε (γ s)‖ / (M s / E s) := by
    rw [div_div_eq_mul_div]
  rw [hφ] at H
  have hk₀ : 0 ≤ k s := mul_nonneg (by positivity [errorConstant_bounds.1]) (hr₀ s)
  exact norm_scaled_airy_forcing_kernels_le hu hscale hσ (hpair t ht) (hpair s hsb)
    (hE hsb ht hs.2) (H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hk₀)))

/-- The normalized error extends continuously to the evaluation endpoint,
including when the endpoint is the turning point. -/
private theorem continuousOn_normalized_airy_remainder {D : Set ℂ} {ε : ℂ → ℂ}
    (hε : AnalyticOnNhd ℂ ε D) {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (himage : MapsTo γ (Icc a b) D) {v : ℂ} (hv : 0 < ‖v‖) (j k : ℤ) :
    ContinuousOn (fun t => max (‖ε (γ t)‖ / (modulus k (v * γ t) / weight j (v * γ t)))
      (‖deriv ε (γ t)‖ / (‖v‖ * derivativeModulus k (v * γ t) / weight j (v * γ t))))
      (Icc a b) := by
  have hζ : ContinuousOn (fun t => v * γ t) (Icc a b) := continuousOn_const.mul hγ
  have hE := (envelope_properties j).1.comp_continuousOn hζ
  have hM := (envelope_properties k).2.1.comp_continuousOn hζ
  have hN := (envelope_properties k).2.2.1.comp_continuousOn hζ
  have hEn (t : ℝ) (_ : t ∈ Icc a b) := (weight_pos j (v * γ t)).ne'
  have hMpos (t : ℝ) (_ : t ∈ Icc a b) :
      0 < modulus k (v * γ t) / weight j (v * γ t) :=
    div_pos ((envelope_properties k).2.2.2 _).1 (weight_pos j _)
  have hNpos (t : ℝ) (_ : t ∈ Icc a b) :
      0 < ‖v‖ * derivativeModulus k (v * γ t) / weight j (v * γ t) :=
    div_pos (mul_pos hv ((envelope_properties k).2.2.2 _).2) (weight_pos j _)
  exact ((hε.continuousOn.comp hγ himage).norm.div (hM.div hE hEn)
      (fun t ht => (hMpos t ht).ne')).sup
    ((hε.deriv.continuousOn.comp hγ himage).norm.div
      ((continuousOn_const.mul hN).div hE hEn) (fun t ht => (hNpos t ht).ne'))

/-- If the entire compact evaluation path avoids the turning point, its
normalized error is controlled by the two coefficient variations. -/
private theorem norm_airy_remainder_le_on_compact_path
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ ε : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hε : AnalyticOnNhd ℂ ε D)
    (hODE : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
      airyRemainderForcing u v j n ψ (B n) ε z)
    {γ p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (h₀ : ε (γ a) = 0) (h₁ : deriv ε (γ a) = 0)
    (hpair : ∀ t ∈ Icc a b, v * γ t ∈ sector j ∪ sector (j - σ))
    (hE : AntitoneOn (fun t => weight j (v * γ t)) (Icc a b))
    (hroot : ∀ t ∈ Icc a b, p t ^ 2 = γ t)
    (hbranch : ∀ t ∈ Icc a b, p t = scaledRoot u v j (γ t) ∧
      rotation j * (v * γ t) ∈ slitPlane) :
    let M := modulus (j + σ) (v * γ b)
    let N := derivativeModulus (j + σ) (v * γ b)
    let E := weight j (v * γ b)
    let Vzero := (eVariationOn (fun t => p t * B 0 (γ t)) (Icc a b)).toReal
    let Vn := (eVariationOn (fun t => p t * B n (γ t)) (Icc a b)).toReal
    max (‖ε (γ b)‖ / (M / E)) (‖deriv ε (γ b)‖ / (‖v‖ * N / E)) ≤
      (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn) *
        Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero) := by
  intro M N E Vzero Vn
  have hψ := (hcoeff.1.differentiableOn (by simp)).analyticOnNhd hD
  have hB (m : ℕ) := ((hcoeff.2.1 m).2.differentiableOn (by simp)).analyticOnNhd hD
  obtain ⟨r₀, hi₀, hr₀, hident₀, hvar₀⟩ := exists_airy_coefficient_variation_density
    (hB 0) hu hscale j hab hγ himage hbranch
  obtain ⟨rₙ, hiₙ, hrₙ, hidentₙ, hvarₙ⟩ := exists_airy_coefficient_variation_density
    (hB n) hu hscale j hab hγ himage hbranch
  have H := norm_airy_remainder_le_of_densities hD hu hscale hσ n hψ (hB n) hε hODE
    hab hγ himage h₀ h₁ hpair hE hroot hi₀ hiₙ hr₀ hrₙ (fun s hs => by
      simpa only [leading_turningPoint_euler_eq hD hcoeff (himage hs)] using hident₀ s hs)
    hidentₙ
  rw [hvar₀ b ⟨hab, le_rfl⟩, hvarₙ b ⟨hab, le_rfl⟩] at H
  exact H

/-- A bound for the weighted maximum gives separate bounds for the normalized error and
derivative. -/
private theorem norm_airy_remainder_le_div_weight
    {z u v ε ε' : ℂ} {j k : ℤ} {C : ℝ} (hv : ‖v‖ = ‖u‖ ^ (2 / 3 : ℝ))
    (h : max (‖ε‖ / (modulus k z / weight j z))
      (‖ε'‖ / (‖v‖ * derivativeModulus k z / weight j z)) ≤ C) :
    ‖ε‖ / modulus k z ≤ C / weight j z ∧
      ‖ε'‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus k z) ≤ C / weight j z := by
  rw [max_le_iff, div_div_eq_mul_div, div_div_eq_mul_div] at h
  rw [← hv]
  constructor
  · exact (le_div_iff₀ (weight_pos j z)).mpr (by
      simpa only [div_mul_eq_mul_div] using h.1)
  · exact (le_div_iff₀ (weight_pos j z)).mpr (by
      simpa only [div_mul_eq_mul_div] using h.2)

/-- The normalized error estimate along a full progressive path follows by
compact restriction and passage to the endpoint. -/
private theorem norm_airy_remainder_le_on_branch_path
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ ε : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hε : AnalyticOnNhd ℂ ε D)
    (hODE : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
      airyRemainderForcing u v j n ψ (B n) ε z)

    {γ p : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (h₀ : ε (γ a) = 0) (h₁ : deriv ε (γ a) = 0)
    (hbranch : ∀ t ∈ Ico a b, p t = scaledRoot u v j (γ t) ∧
      rotation j * (v * γ t) ∈ slitPlane)
    (hpair : ∀ t ∈ Icc a b, v * γ t ∈ sector j ∪ sector (j - σ))
    (hE : AntitoneOn (fun t => weight j (v * γ t)) (Icc a b))
    (hV₀ : BoundedVariationOn (fun t => p t * B 0 (γ t)) (Icc a b))
    (hVₙ : BoundedVariationOn (fun t => p t * B n (γ t)) (Icc a b)) :
    let Vzero := (eVariationOn (fun t => p t * B 0 (γ t)) (Icc a b)).toReal
    let Vn := (eVariationOn (fun t => p t * B n (γ t)) (Icc a b)).toReal
    let errorBound := 4 * secondErrorConstant / weight j (v * γ b) *
      Real.exp (4 * firstErrorConstant * Vzero / ‖u‖) * Vn / ‖u‖ ^ (2 * n + 1)
    ‖ε (γ b)‖ / modulus (j + σ) (v * γ b) ≤ errorBound ∧
      ‖deriv ε (γ b)‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + σ) (v * γ b)) ≤
        errorBound := by
  intro Vzero Vn bound
  obtain ⟨hv, hvEq, _⟩ := norm_scale_relations hu hscale
  have hγc : ContinuousOn γ (Icc a b) := uIcc_of_le hab.le ▸ hγ.continuousOn
  let Φ := fun t => max (‖ε (γ t)‖ / (modulus (j + σ) (v * γ t) / weight j (v * γ t)))
    (‖deriv ε (γ t)‖ / (‖v‖ * derivativeModulus (j + σ) (v * γ t) / weight j (v * γ t)))
  let C := (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn) *
    Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero)
  have hpref (t : ℝ) (ht : t ∈ Ico a b) : Φ t ≤ C := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have hγt : TauCeti.IsPiecewiseC1On γ a t := hγ.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]
      exact hsub)
    have hbr (s : ℝ) (hs : s ∈ Icc a t) :
        p s = scaledRoot u v j (γ s) ∧ rotation j * (v * γ s) ∈ slitPlane :=
      hbranch s ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hroot (s : ℝ) (hs : s ∈ Icc a t) : p s ^ 2 = γ s :=
      ((congrArg (· ^ (2 : ℕ)) (hbr s hs).1).trans (scaledRoot_sq hu hscale j _))
    have H := norm_airy_remainder_le_on_compact_path hD hu hscale hσ n hcoeff hε hODE
      ht.1 hγt (himage.mono_left hsub) h₀ h₁ (fun s hs => hpair s (hsub hs)) (hE.mono hsub)
      hroot hbr
    exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hVₙ (eVariationOn.mono _ hsub))
      (by positivity [errorConstant_bounds.2.1]))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hV₀ (eVariationOn.mono _ hsub))
        (by positivity [errorConstant_bounds.1])))
      (Real.exp_pos _).le (by dsimp only [Vn]; positivity [errorConstant_bounds.2.1]))
  have hΦc := continuousOn_normalized_airy_remainder hε hγc himage hv j (j + σ)
  have : NeBot (𝓝[Ico a b] b) := right_nhdsWithin_Ico_neBot hab
  have hmem : ∀ᶠ t : ℝ in 𝓝[Ico a b] b, t ∈ Ico a b := self_mem_nhdsWithin
  have hΦb : Φ b ≤ C := le_of_tendsto
    ((hΦc b ⟨hab.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self))
    (hmem.mono hpref)
  have hbound : C / weight j (v * γ b) = bound := by
    dsimp only [C, bound]
    rw [show 4 * firstErrorConstant / ‖u‖ * Vzero = 4 * firstErrorConstant * Vzero / ‖u‖ by ring]
    ring
  rw [← hbound]
  exact norm_airy_remainder_le_div_weight hvEq hΦb

/-- The normalized error estimate along a full progressive path follows by
compact restriction and passage to the endpoint. -/
private theorem norm_airy_remainder_le_on_path
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ ε : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hε : AnalyticOnNhd ℂ ε D)
    (hODE : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
      airyRemainderForcing u v j n ψ (B n) ε z)
    {γ p : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (himage : MapsTo γ (Icc 0 1) D) (h₀ : ε (γ 0) = 0) (h₁ : deriv ε (γ 0) = 0)
    (hγne : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0) (hp : ContinuousOn p (Icc 0 1))
    (hroot : ∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t)
    (hsector : |arg (rotation j * (v * γ 0))| < Real.pi / 3)
    (hphase : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ))
    (hprogressive : AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1))
    (hend : v * γ 1 ∈ sector j ∪ sector (j - σ))
    (hV₀ : BoundedVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1))
    (hVₙ : BoundedVariationOn (fun t => p t * B n (γ t)) (Icc 0 1)) :
    let Vzero := (eVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1)).toReal
    let Vn := (eVariationOn (fun t => p t * B n (γ t)) (Icc 0 1)).toReal
    let errorBound := 4 * secondErrorConstant / weight j (v * γ 1) *
      Real.exp (4 * firstErrorConstant * Vzero / ‖u‖) * Vn / ‖u‖ ^ (2 * n + 1)
    ‖ε (γ 1)‖ / modulus (j + σ) (v * γ 1) ≤ errorBound ∧
      ‖deriv ε (γ 1)‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + σ) (v * γ 1)) ≤
        errorBound := by
  have hγc : ContinuousOn γ (Icc 0 1) := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hγ.continuousOn
  obtain ⟨hbranch, hphase'⟩ := eq_sqrt_and_re_phase_on_progressive_path hu hscale j
    hγne hp hroot hsector hphase hprogressive
  have hE := antitone_weight_of_antitone_real_phase j (z := fun t => v * γ t) (by
    intro a ha b hb hab
    dsimp only
    rw [hphase' b hb, hphase' a ha]
    exact hprogressive ha hb hab)
  have hpair := mem_sector_pair_on_progressive_path hu hscale j hσ hγc
    hγne hp hroot hsector hphase hprogressive hend
  exact norm_airy_remainder_le_on_branch_path hD hu hscale hσ n hcoeff hε hODE
    zero_lt_one hγ himage h₀ h₁ (fun t ht =>
      ⟨(hbranch t (Ico_subset_Icc_self ht)).1, (hbranch t (Ico_subset_Icc_self ht)).2 (hγne t ht)⟩)
    hpair hE hV₀ hVₙ

/-- The prescribed zero remainder jet is obtained from the initial-value
solution with the same jet as the Airy truncation. -/
private theorem exists_airy_remainder_with_zero_jet {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {u v b : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) (hb : b ∈ D) (j : ℤ) (n : ℕ) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧ ε b = 0 ∧ deriv ε b = 0 ∧
      (∀ z ∈ D,
        let W := fun t => turningPointPartialSum A B (solution j) u v n t + ε t
        deriv (deriv W) z = (u ^ 2 * z + ψ z) * W z) ∧
      ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
        airyRemainderForcing u v j n ψ (B n) ε z := by
  let P := turningPointPartialSum A B (solution j) u v n
  have hP := analyticOnNhd_turningPointPartialSum hD hcoeff j u v n
  have hψ := (hcoeff.1.differentiableOn (by simp)).analyticOnNhd hD
  have hQ : AnalyticOnNhd ℂ (fun z => u ^ 2 * z + ψ z) D :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add hψ
  obtain ⟨W, hWa, hWe, hW₀, hW₁⟩ := ODE.exists_analytic_solution_linear_ode hD hsc
    (analyticOnNhd_const (v := (0 : ℂ))) hQ hb (P b) (deriv P b)
  let ε := fun z => W z - P z
  have hε := hWa.sub hP
  have hε' (z : ℂ) (hz : z ∈ D) : deriv ε z = deriv W z - deriv P z :=
    deriv_fun_sub (hWa z hz).differentiableAt (hP z hz).differentiableAt
  have hsum : (fun z => P z + ε z) = W := funext fun _ => add_sub_cancel _ _
  refine ⟨ε, hε, sub_eq_zero.mpr hW₀, (hε' b hb).trans (sub_eq_zero.mpr hW₁), ?_, ?_⟩
  · intro z hz
    change deriv (deriv (fun z => P z + ε z)) z = (u ^ 2 * z + ψ z) * (P z + ε z)
    rw [hsum, congrFun hsum z]
    simpa only [zero_mul, zero_add] using hWe z hz
  · intro z hz
    have he : deriv ε =ᶠ[𝓝 z] fun z => deriv W z - deriv P z :=
      eventually_of_mem (hD.mem_nhds hz) hε'
    have hCode (x : ℂ) : deriv (deriv (solution j)) x = x * solution j x := by
      simpa only [mul_one, one_mul, one_pow] using
        deriv_deriv_scaled_solution (u := 1) (v := 1) (by norm_num) j x
    have hres := turningPointPartialSum_residual hD hcoeff
      (analyticOnNhd_solution_univ j) hCode hu hscale n hz
    change deriv (deriv P) z - (u ^ 2 * z + ψ z) * P z =
      -solution j (v * z) * (B n z + 2 * z * deriv (B n) z) / u ^ (2 * n) at hres
    rw [he.deriv_eq, deriv_fun_sub (hWa.deriv z hz).differentiableAt
      (hP.deriv z hz).differentiableAt]
    dsimp only [airyRemainderForcing, ε]
    linear_combination hWe z hz - hres

/-- In a strict recessive sector the prescribed phase fixes the scaled square
root and keeps the rotated argument in the slit plane. -/
private theorem eq_scaledRoot_of_recessive_phase
    {u v z p : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) (hz : z ≠ 0) (hp : p ^ 2 = z)
    (hsector : |arg (rotation j * (v * z))| < Real.pi / 3)
    (hphase : u * z * p = (rotation j * (v * z)) ^ (3 / 2 : ℂ)) :
    p = scaledRoot u v j z ∧ rotation j * (v * z) ∈ slitPlane := by
  let R := rotation j * v
  let Z := rotation j * (v * z)
  have hv := norm_pos_iff.mp (norm_scale_relations hu hscale).1
  have hR : R ≠ 0 := mul_ne_zero (rotation_ne_zero j) hv
  have hZ : Z ≠ 0 := mul_ne_zero (rotation_ne_zero j) (mul_ne_zero hv hz)
  let w := u / R * p
  have ⟨hsq, hcube⟩ := sq_and_cube_scaled_lift hscale j hR hp
  have hw : w = sqrt Z := by
    apply mul_left_cancel₀ hZ
    calc
      Z * w = w ^ 3 := by rw [pow_succ, show w ^ 2 = Z from hsq]
      _ = Z ^ (3 / 2 : ℂ) := hcube.trans hphase
      _ = Z * sqrt Z := by rw [← sqrt_pow_three_eq_cpow, pow_succ, sq_sqrt]
  refine ⟨?_, ?_⟩
  · change p = R / u * sqrt Z
    rw [← hw]
    dsimp only [w]
    field_simp [hu, hR]
  · have hre := ((abs_arg_lt_pi_div_two_iff.mp
      (hsector.trans (by linarith [Real.pi_pos]))).resolve_right hZ)
    exact Or.inl hre

/-- Cutting off a continuous function at a zero preserves continuity on the interval. -/
private theorem continuousOn_indicator_Ioi_of_zero_at_cut
    {f : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hzero : f c = 0) :
    ContinuousOn ((Ioi c).indicator f) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact continuousOn_const.congr (fun t ht => indicator_of_notMem
      (show t ∉ Ioi c from not_lt.mpr ht.2) f)
  · apply (hf.mono (Icc_subset_Icc_left hac)).congr
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [indicator_of_notMem (show c ∉ Ioi c from lt_irrefl _), hzero]
    · exact indicator_of_mem (show t ∈ Ioi c from hlt) f

/-- After a cut, subtracting two Airy errors cancels their common residual.
The coefficient of the surviving residual is supported before the cut. -/
private theorem airy_cut_forcing_eq
    (u v : ℂ) (j : ℤ) (n : ℕ) {ψ B ε₀ ε₁ : ℂ → ℂ} {γ : ℝ → ℂ} (c s : ℝ) :
    airyRemainderForcing u v j n ψ B ε₀ (γ s) -
      (Ioi c).indicator (airyRemainderForcing u v j n ψ B ε₁ ∘ γ) s =
    ψ (γ s) * (ε₀ (γ s) - (Ioi c).indicator (ε₁ ∘ γ) s) +
      solution j (v * γ s) *
        (Iic c).indicator (fun s => B (γ s) + 2 * γ s * deriv B (γ s)) s / u ^ (2 * n) := by
  rcases le_or_gt s c with hs | hs
  · simp only [airyRemainderForcing, indicator_of_mem (show s ∈ Iic c from hs),
      indicator_of_notMem (show s ∉ Ioi c from not_lt.mpr hs), sub_zero]
  · simp only [airyRemainderForcing, indicator_of_mem (show s ∈ Ioi c from hs),
      indicator_of_notMem (show s ∉ Iic c from not_le.mpr hs), Function.comp_apply,
      mul_zero, zero_div, add_zero]
    ring

/-- The two positive normalizing envelopes vary continuously along the path. -/
private theorem airy_denominator_properties {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) {v : ℂ} (hv : 0 < ‖v‖) (j k : ℤ) :
    let P₀ := fun t => modulus k (v * γ t) / weight j (v * γ t)
    let P₁ := fun t => ‖v‖ * derivativeModulus k (v * γ t) / weight j (v * γ t)
    ContinuousOn P₀ (Icc a b) ∧ ContinuousOn P₁ (Icc a b) ∧
      (∀ t ∈ Icc a b, 0 < P₀ t) ∧ ∀ t ∈ Icc a b, 0 < P₁ t := by
  intro P₀ P₁
  have hZ : ContinuousOn (fun t => v * γ t) (Icc a b) := continuousOn_const.mul hγ
  have hEc := (envelope_properties j).1.comp_continuousOn hZ
  refine ⟨((envelope_properties k).2.1.comp_continuousOn hZ).div hEc
      (fun t _ => (weight_pos j _).ne'),
    (continuousOn_const.mul ((envelope_properties k).2.2.1.comp_continuousOn hZ)).div hEc
      (fun t _ => (weight_pos j _).ne'), ?_, ?_⟩
  · intro t _
    exact div_pos ((envelope_properties k).2.2.2 _).1 (weight_pos j _)
  · intro t _
    exact div_pos (mul_pos hv ((envelope_properties k).2.2.2 _).2) (weight_pos j _)

/-- Pairing the weighted forcing bound with the determinant estimate gives the
same normalized control for both integrands. -/
private theorem norm_airy_pointwise_kernels_le
    {u v z t p q r ε F speed : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hz : v * z ∈ sector j ∪ sector (j - σ)) (ht : v * t ∈ sector j ∪ sector (j - σ))
    (hE : weight j (v * z) ≤ weight j (v * t)) (hp : p ^ 2 = t) (n : ℕ)
    (hF : F = q * ε + solution j (v * t) * r / u ^ (2 * n))
    {d₀ dₙ φ : ℝ} (hd₀ : 0 ≤ d₀) (hdₙ : 0 ≤ dₙ)
    (hq : ‖q‖ * ‖speed‖ = 2 * ‖p‖ * d₀) (hr : ‖r‖ * ‖speed‖ = 2 * ‖p‖ * dₙ)
    (hφ : ‖ε‖ / (modulus (j + σ) (v * t) / weight j (v * t)) ≤ φ) :
    let U := fun z => solution j (v * z)
    let V := fun z => solution (j - σ) (v * z)
    let W := U t * deriv V t - deriv U t * V t
    let C := 4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * dₙ +
      (4 * firstErrorConstant / ‖u‖ * d₀) * φ
    ‖(U t * V z - V t * U z) / W * F * speed‖ ≤
      (modulus (j + σ) (v * z) / weight j (v * z)) * C ∧
    ‖(U t * deriv V z - V t * deriv U z) / W * F * speed‖ ≤
      (‖v‖ * derivativeModulus (j + σ) (v * z) / weight j (v * z)) * C := by
  have H := norm_weighted_airy_forcing_le hu hscale hp hσ ht n
    (norm_nonneg speed) hd₀ hdₙ hq hr (ε := ε)
  dsimp only at H
  have hratio : ‖ε‖ * weight j (v * t) / modulus (j + σ) (v * t) =
      ‖ε‖ / (modulus (j + σ) (v * t) / weight j (v * t)) := by rw [div_div_eq_mul_div]
  rw [← hF, hratio] at H
  exact norm_scaled_airy_forcing_kernels_le hu hscale hσ hz ht hE <|
    H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ
      (by positivity [errorConstant_bounds.1])))

/-- The specialized Green representation for two Airy errors with different
zero-jet references. -/
private theorem airy_cut_green_integral
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ B ε₀ ε₁ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ D) (hB : AnalyticOnNhd ℂ B D)
    (hε₀ : AnalyticOnNhd ℂ ε₀ D) (hε₁ : AnalyticOnNhd ℂ ε₁ D)
    (hODE₀ : ∀ z ∈ D, deriv (deriv ε₀) z = (u ^ 2 * z) * ε₀ z +
      airyRemainderForcing u v j n ψ B ε₀ z)
    (hODE₁ : ∀ z ∈ D, deriv (deriv ε₁) z = (u ^ 2 * z) * ε₁ z +
      airyRemainderForcing u v j n ψ B ε₁ z)
    {γ : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (himage : MapsTo γ (Icc a b) D)
    (h₀ : ε₀ (γ a) = 0) (h₀' : deriv ε₀ (γ a) = 0)
    (h₁ : ε₁ (γ c) = 0) (h₁' : deriv ε₁ (γ c) = 0) :
    let U := fun z => solution j (v * z)
    let V := fun z => solution (j - σ) (v * z)
    let W := fun z => U z * deriv V z - deriv U z * V z
    let F₀ := airyRemainderForcing u v j n ψ B ε₀
    let F₁ := airyRemainderForcing u v j n ψ B ε₁
    let L := fun s => F₀ (γ s) - (Ioi c).indicator (F₁ ∘ γ) s
    let K := fun (s : ℝ) (u v : ℂ) =>
      (U (γ s) * v - V (γ s) * u) / W (γ s) * L s * deriv γ s
    (∀ t ∈ Icc a b, ∀ u v : ℂ, IntervalIntegrable (fun s => K s u v) volume a t) ∧
      ∀ t ∈ Icc a b,
        ε₀ (γ t) - (Ioi c).indicator (ε₁ ∘ γ) t = (∫ s in a..t, K s (U (γ t)) (V (γ t))) ∧
        deriv ε₀ (γ t) - (Ioi c).indicator (deriv ε₁ ∘ γ) t =
          (∫ s in a..t, K s (deriv U (γ t)) (deriv V (γ t))) := by
  intro U V W F₀ F₁ L K
  have harg : AnalyticOnNhd ℂ (fun z : ℂ => v * z) D := analyticOnNhd_const.mul analyticOnNhd_id
  have hUa : AnalyticOnNhd ℂ U D := (analyticOnNhd_solution_univ j).comp harg (mapsTo_univ _ _)
  have hVa : AnalyticOnNhd ℂ V D :=
    (analyticOnNhd_solution_univ (j - σ)).comp harg (mapsTo_univ _ _)
  have hv := (norm_scale_relations hu hscale).1
  have hW (z : ℂ) (_ : z ∈ D) : U z * deriv V z - deriv U z * V z ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖solution j (v * z) * deriv V z - deriv U z * solution (j - σ) (v * z)‖
    rw [norm_wronskian_scaled_solution hσ]
    positivity
  exact complexGreen_forcing_integral_sub_at_cut hD hUa hVa hε₀ hε₁
    (analyticOnNhd_airyRemainderForcing hψ hB hε₀ u v j n)
    (analyticOnNhd_airyRemainderForcing hψ hB hε₁ u v j n)
    (fun z _ => deriv_deriv_scaled_solution hscale j z)
    (fun z _ => deriv_deriv_scaled_solution hscale (j - σ) z)
    hODE₀ hODE₁ hW hac hcb hγ himage h₀ h₀' h₁ h₁'

/-- The stitched value and derivative of two finite-reference errors are
bounded by the forcing variation before their normalization cut. -/
private theorem norm_airy_cut_remainder_le_of_densities
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ B ε₀ ε₁ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ D) (hB : AnalyticOnNhd ℂ B D)
    (hε₀ : AnalyticOnNhd ℂ ε₀ D) (hε₁ : AnalyticOnNhd ℂ ε₁ D)
    (hODE₀ : ∀ z ∈ D, deriv (deriv ε₀) z = (u ^ 2 * z) * ε₀ z +
      airyRemainderForcing u v j n ψ B ε₀ z)
    (hODE₁ : ∀ z ∈ D, deriv (deriv ε₁) z = (u ^ 2 * z) * ε₁ z +
      airyRemainderForcing u v j n ψ B ε₁ z)
    {γ p : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (himage : MapsTo γ (Icc a b) D)
    (h₀ : ε₀ (γ a) = 0) (h₀' : deriv ε₀ (γ a) = 0)
    (h₁ : ε₁ (γ c) = 0) (h₁' : deriv ε₁ (γ c) = 0)
    (hpair : ∀ t ∈ Icc a b, v * γ t ∈ sector j ∪ sector (j - σ))
    (hE : AntitoneOn (fun t => weight j (v * γ t)) (Icc a b))
    (hroot : ∀ t ∈ Icc a b, p t ^ 2 = γ t)
    {r₀ rₙ : ℝ → ℝ} (hI₀ : IntervalIntegrable r₀ volume a b)
    (hIₙ : IntervalIntegrable rₙ volume a b)
    (hr₀ : ∀ t, 0 ≤ r₀ t) (hrₙ : ∀ t, 0 ≤ rₙ t)
    (hvar₀ : ∀ t ∈ Icc a b, ‖ψ (γ t)‖ * ‖deriv γ t‖ = 2 * ‖p t‖ * r₀ t)
    (hvarₙ : ∀ t ∈ Icc a b, ‖B (γ t) + 2 * γ t * deriv B (γ t)‖ * ‖deriv γ t‖ =
      2 * ‖p t‖ * rₙ t) :
    let M := fun t => modulus (j + σ) (v * γ t)
    let N := fun t => derivativeModulus (j + σ) (v * γ t)
    let E := fun t => weight j (v * γ t)
    let X := fun t => ε₀ (γ t) - (Ioi c).indicator (ε₁ ∘ γ) t
    let Y := fun t => deriv ε₀ (γ t) - (Ioi c).indicator (deriv ε₁ ∘ γ) t
    max (‖X b‖ / (M b / E b)) (‖Y b‖ / (‖v‖ * N b / E b)) ≤
      (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * ∫ t in a..c, rₙ t) *
        Real.exp (4 * firstErrorConstant / ‖u‖ * ∫ t in a..b, r₀ t) := by
  intro M N E X Y
  let U := fun z => solution j (v * z)
  let V := fun z => solution (j - σ) (v * z)
  let R := (Iic c).indicator fun s => B (γ s) + 2 * γ s * deriv B (γ s)
  let d := (Iic c).indicator rₙ
  let ρ := fun s => 4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * d s
  have hd : IntervalIntegrable d volume a b :=
    ⟨hIₙ.1.indicator measurableSet_Iic, hIₙ.2.indicator measurableSet_Iic⟩
  have hd₀ (s : ℝ) : 0 ≤ d s := indicator_nonneg (fun _ _ => hrₙ _) _
  have hR (s : ℝ) (hs : s ∈ Icc a b) : ‖R s‖ * ‖deriv γ s‖ = 2 * ‖p s‖ * d s := by
    by_cases h : s ∈ Iic c
    · simpa only [R, d, indicator_of_mem h] using hvarₙ s hs
    · simp only [R, d, indicator_of_notMem h, norm_zero, zero_mul, mul_zero]
  obtain ⟨hI, he⟩ := airy_cut_green_integral hD hu hscale hσ n hψ hB hε₀ hε₁
    hODE₀ hODE₁ hac hcb hγ himage h₀ h₀' h₁ h₁'
  have hγc : ContinuousOn γ (Icc a b) := uIcc_of_le (hac.trans hcb) ▸ hγ.continuousOn
  have hx : ContinuousOn X (Icc a b) :=
    (hε₀.continuousOn.comp hγc himage).sub
      (continuousOn_indicator_Ioi_of_zero_at_cut hac hcb
        (hε₁.continuousOn.comp hγc himage) h₁)
  have hy : ContinuousOn Y (Icc a b) :=
    (hε₀.deriv.continuousOn.comp hγc himage).sub
      (continuousOn_indicator_Ioi_of_zero_at_cut hac hcb
        (hε₁.deriv.continuousOn.comp hγc himage) h₁')
  let P₀ := fun t => M t / E t
  let P₁ := fun t => ‖v‖ * N t / E t
  obtain ⟨hP₀, hP₁, hP₀p, hP₁p⟩ := airy_denominator_properties hγc
    (norm_scale_relations hu hscale).1 j (j + σ)
  have hc : ContinuousOn (fun s => max (‖X s‖ / P₀ s) (‖Y s‖ / P₁ s)) (Icc a b) :=
    (hx.norm.div hP₀ (fun s hs => (hP₀p s hs).ne')).sup
      (hy.norm.div hP₁ (fun s hs => (hP₁p s hs).ne'))
  have hcut : (∫ s in a..b, ρ s) = 4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) *
      ∫ s in a..c, rₙ s := by
    dsimp only [ρ, d]
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (fun x => (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1)) * x)
      (intervalIntegral.integral_indicator (f := rₙ) (μ := volume) ⟨hac, hcb⟩)
  rw [← hcut, ← intervalIntegral.integral_const_mul]
  refine ODE.max_norm_div_le_mul_exp_of_integral_bounds (hac.trans hcb) hP₀p hP₁p
    (hd.const_mul _) (hI₀.const_mul _)
    (fun s => mul_nonneg (by positivity [errorConstant_bounds.2.1]) (hd₀ s))
    (fun s => mul_nonneg (by positivity [errorConstant_bounds.1]) (hr₀ s))
    (fun t ht => hI t ht (U (γ t)) (V (γ t)))
    (fun t ht => hI t ht (deriv U (γ t)) (deriv V (γ t))) he hc ?_
  intro t ht s hs
  have hsb := Icc_subset_Icc_right ht.2 hs
  exact norm_airy_pointwise_kernels_le hu hscale hσ (hpair t ht) (hpair s hsb)
    (hE hsb ht hs.2) (hroot s hsb) n (airy_cut_forcing_eq u v j n c s)
    (hr₀ s) (hd₀ s) (hvar₀ s hsb) (hR s hsb) (le_max_left _ _)

/-- For two different finite reference points on the same compact path,
only the coefficient variation between those points forces the difference. -/
private theorem norm_airy_cut_remainder_le_on_compact_path
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ ε₀ ε₁ : ℂ → ℂ}
    {A B : ℕ → ℂ → ℂ} (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hε₀ : AnalyticOnNhd ℂ ε₀ D) (hε₁ : AnalyticOnNhd ℂ ε₁ D)
    (hODE₀ : ∀ z ∈ D, deriv (deriv ε₀) z = (u ^ 2 * z) * ε₀ z +
      airyRemainderForcing u v j n ψ (B n) ε₀ z)
    (hODE₁ : ∀ z ∈ D, deriv (deriv ε₁) z = (u ^ 2 * z) * ε₁ z +
      airyRemainderForcing u v j n ψ (B n) ε₁ z)
    {γ p : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c < b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (himage : MapsTo γ (Icc a b) D)
    (h₀ : ε₀ (γ a) = 0) (h₀' : deriv ε₀ (γ a) = 0)
    (h₁ : ε₁ (γ c) = 0) (h₁' : deriv ε₁ (γ c) = 0)
    (hpair : ∀ t ∈ Icc a b, v * γ t ∈ sector j ∪ sector (j - σ))
    (hE : AntitoneOn (fun t => weight j (v * γ t)) (Icc a b))
    (hroot : ∀ t ∈ Icc a b, p t ^ 2 = γ t)
    (hbranch : ∀ t ∈ Icc a b, p t = scaledRoot u v j (γ t) ∧
      rotation j * (v * γ t) ∈ slitPlane) :
    let M := modulus (j + σ) (v * γ b)
    let N := derivativeModulus (j + σ) (v * γ b)
    let E := weight j (v * γ b)
    let Vzero := (eVariationOn (fun t => p t * B 0 (γ t)) (Icc a b)).toReal
    let Vn := (eVariationOn (fun t => p t * B n (γ t)) (Icc a c)).toReal
    ‖(ε₀ (γ b) - ε₁ (γ b), deriv ε₀ (γ b) - deriv ε₁ (γ b))‖ ≤
      max (M / E) (‖v‖ * N / E) *
        ((4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn) *
          Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero)) := by
  intro M N E Vzero Vn
  have hab := (hac.trans_lt hcb).le
  have hψ := (hcoeff.1.differentiableOn (by simp)).analyticOnNhd hD
  have hB (m : ℕ) := ((hcoeff.2.1 m).2.differentiableOn (by simp)).analyticOnNhd hD
  obtain ⟨r₀, hi₀, hr₀, hident₀, hvar₀⟩ := exists_airy_coefficient_variation_density
    (hB 0) hu hscale j hab hγ himage hbranch
  obtain ⟨rₙ, hiₙ, hrₙ, hidentₙ, hvarₙ⟩ := exists_airy_coefficient_variation_density
    (hB n) hu hscale j hab hγ himage hbranch
  have h := norm_airy_cut_remainder_le_of_densities hD hu hscale hσ n hψ (hB n) hε₀ hε₁
    hODE₀ hODE₁ hac hcb.le hγ himage h₀ h₀' h₁ h₁' hpair hE hroot hi₀ hiₙ hr₀ hrₙ
    (fun s hs => by
      simpa only [leading_turningPoint_euler_eq hD hcoeff (himage hs)] using hident₀ s hs)
    hidentₙ
  dsimp only at h
  rw [hvar₀ b ⟨hab, le_rfl⟩, hvarₙ c ⟨hac, hcb.le⟩,
    indicator_of_mem (show b ∈ Ioi c from hcb), indicator_of_mem (show b ∈ Ioi c from hcb)] at h
  have hM : 0 < M / E :=
    div_pos ((envelope_properties (j + σ)).2.2.2 _).1 (weight_pos j _)
  have hN : 0 < ‖v‖ * N / E :=
    div_pos (mul_pos (norm_scale_relations hu hscale).1
      ((envelope_properties (j + σ)).2.2.2 _).2) (weight_pos j _)
  obtain ⟨h₀b, h₁b⟩ := max_le_iff.mp h
  have hC : 0 ≤ (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn) *
      Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero) := by
    dsimp only [Vn]
    positivity [errorConstant_bounds.2.1]
  rw [Prod.norm_def, max_le_iff]
  exact ⟨((div_le_iff₀ hM).mp h₀b).trans (by
      rw [mul_comm _ (M / E)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hC),
    ((div_le_iff₀ hN).mp h₁b).trans (by
      rw [mul_comm _ (‖v‖ * N / E)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hC)⟩

/-- Bounded variation on the initial half-open interval controls every compact
part of that interval by the variation up to its latest endpoint. -/
private theorem toReal_airy_Icc_variation_le_of_Ioc {F : ℝ → ℂ}
    (hF : BoundedVariationOn F (Ioc (0 : ℝ) 1)) {a b c : ℝ}
    (ha : 0 < a) (hbc : b ≤ c) (hc : c ≤ 1) :
    (eVariationOn F (Icc a b)).toReal ≤ (eVariationOn F (Ioc 0 c)).toReal :=
  ENNReal.toReal_mono (hF.mono (Ioc_subset_Ioc_right hc))
    (eVariationOn.mono _ fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hbc⟩)

/-- The ordinary error jets at the fixed terminal point form a Cauchy sequence
as the finite-reference point tends to the start of the prescribed tail. -/
private theorem cauchySeq_airy_remainder_jets_at_tail
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) (n : ℕ) {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {γ p : ℝ → ℂ}
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : MapsTo γ (Ioc 0 1) D)
    (hpair : ∀ t ∈ Ioc (0 : ℝ) 1, v * γ t ∈ sector j)
    (hE : AntitoneOn (fun t => weight j (v * γ t)) (Ioc 0 1))
    (hroot : ∀ t ∈ Ioc (0 : ℝ) 1, p t ^ 2 = γ t)
    (hbranch : ∀ t ∈ Ioc (0 : ℝ) 1, p t = scaledRoot u v j (γ t) ∧
      rotation j * (v * γ t) ∈ slitPlane)
    (hV₀ : BoundedVariationOn (fun t => p t * B 0 (γ t)) (Ioc 0 1))
    (hVₙ : BoundedVariationOn (fun t => p t * B n (γ t)) (Ioc 0 1))
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (haanti : Antitone a)
    (haT : Tendsto a atTop (𝓝[>] 0))
    {ε : ℕ → ℂ → ℂ} (hε : ∀ i, AnalyticOnNhd ℂ (ε i) D)
    (hODE : ∀ i z, z ∈ D → deriv (deriv (ε i)) z = (u ^ 2 * z) * ε i z +
      airyRemainderForcing u v j n ψ (B n) (ε i) z)
    (h₀ : ∀ i, ε i (γ (a i)) = 0) (h₁ : ∀ i, deriv (ε i) (γ (a i)) = 0) :
    CauchySeq (fun i => (ε i (γ 1), deriv (ε i) (γ 1))) := by
  let Vzero := (eVariationOn (fun t => p t * B 0 (γ t)) (Ioc 0 1)).toReal
  let Vn := fun t => (eVariationOn (fun t => p t * B n (γ t)) (Ioc 0 t)).toReal
  let M := modulus (j + 1) (v * γ 1)
  let N := derivativeModulus (j + 1) (v * γ 1)
  let E := weight j (v * γ 1)
  let C := fun i => max (M / E) (‖v‖ * N / E) *
    ((4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn (a i)) *
      Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero))
  have hC : Tendsto C atTop (𝓝 0) := by
    have H := (hVₙ.tendsto_toReal_eVariationOn_Ioc_zero_right zero_lt_one).comp haT
    simpa only [C, Vn, Function.comp_apply, mul_zero, zero_mul] using
      (((H.const_mul (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1))).mul_const
        (Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero))).const_mul
          (max (M / E) (‖v‖ * N / E)))
  have hgap (i k : ℕ) (hik : i ≤ k) :
      dist (ε k (γ 1), deriv (ε k) (γ 1)) (ε i (γ 1), deriv (ε i) (γ 1)) ≤ C i := by
    rw [dist_eq_norm, Prod.mk_sub_mk]
    have hsub : Icc (a k) 1 ⊆ Ioc (0 : ℝ) 1 := fun _ ht => ⟨(ha k).1.trans_le ht.1, ht.2⟩
    have H := norm_airy_cut_remainder_le_on_compact_path hD hu hscale (Or.inl (rfl : (1 : ℤ) = 1)) n
      hcoeff (hε k) (hε i) (hODE k) (hODE i) (haanti hik) (ha i).2
      (hregular _ (ha k).1 (ha k).2) (himage.mono_left hsub) (h₀ k) (h₁ k) (h₀ i) (h₁ i)
      (fun t ht => Or.inl (hpair t (hsub ht))) (hE.mono hsub)
      (fun t ht => hroot t (hsub ht)) (fun t ht => hbranch t (hsub ht))
    have hz := toReal_airy_Icc_variation_le_of_Ioc hV₀ (ha k).1 le_rfl le_rfl
    have hn := toReal_airy_Icc_variation_le_of_Ioc hVₙ (ha k).1 le_rfl (ha i).2.le
    refine H.trans (mul_le_mul_of_nonneg_left ?_ ((div_nonneg
      ((envelope_properties (j + 1)).2.2.2 (v * γ 1)).1.le (weight_pos j (v * γ 1)).le).trans
        (le_max_left _ _)))
    refine mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity [errorConstant_bounds.2.1]))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (by positivity [errorConstant_bounds.1])))
      (Real.exp_pos _).le (by dsimp only [Vn]; positivity [errorConstant_bounds.2.1])
  refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
  obtain ⟨I, hI⟩ := eventually_atTop.mp (hC.eventually (gt_mem_nhds hδ))
  refine ⟨I, fun i hi k hk => ?_⟩
  rcases le_total k i with hki | hik
  · exact (hgap k i hki).trans_lt (hI k hk)
  · rw [dist_comm]
    exact (hgap i k hik).trans_lt (hI i hi)

/-- A finite-reference error evaluated on the prescribed recessive tail is
bounded by the variations on the initial half-open interval up to that point. -/
private theorem norm_airy_remainder_le_on_tail_at_finite
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) (n : ℕ) {ψ ε : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hε : AnalyticOnNhd ℂ ε D)
    (hODE : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
      airyRemainderForcing u v j n ψ (B n) ε z)
    {γ₀ p₀ : ℝ → ℂ} (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ₀ a 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hsector : ∀ t ∈ Ioc (0 : ℝ) 1, v * γ₀ t ∈ sector j)
    (hE : AntitoneOn (fun t => weight j (v * γ₀ t)) (Ioc 0 1))
    (hroot : ∀ t ∈ Ioc (0 : ℝ) 1, p₀ t ^ 2 = γ₀ t)
    (hbranch : ∀ t ∈ Ioc (0 : ℝ) 1, p₀ t = scaledRoot u v j (γ₀ t) ∧
      rotation j * (v * γ₀ t) ∈ slitPlane)
    (hV₀ : BoundedVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 1))
    (hVₙ : BoundedVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 1))
    {a t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hat : a ≤ t) (ht : t ≤ 1)
    (h₀ : ε (γ₀ a) = 0) (h₁ : deriv ε (γ₀ a) = 0) :
    let M := modulus (j + 1) (v * γ₀ t)
    let N := derivativeModulus (j + 1) (v * γ₀ t)
    let E := weight j (v * γ₀ t)
    let Vzero := (eVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 t)).toReal
    let Vn := (eVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 t)).toReal
    max (‖ε (γ₀ t)‖ / (M / E)) (‖deriv ε (γ₀ t)‖ / (‖v‖ * N / E)) ≤
      (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn) *
        Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero) := by
  intro M N E Vzero Vn
  have hsub : Icc a t ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans ht⟩
  have hγ : TauCeti.IsPiecewiseC1On γ₀ a t := (hregular _ ha.1 ha.2).mono (by
    rw [uIcc_of_le hat, uIcc_of_le ha.2.le]
    exact Icc_subset_Icc_right ht)
  have H := norm_airy_remainder_le_on_compact_path hD hu hscale (Or.inl (rfl : (1 : ℤ) = 1)) n
    hcoeff hε hODE hat hγ (himage.mono_left hsub) h₀ h₁ (fun x hx => Or.inl (hsector x (hsub hx)))
    (hE.mono hsub) (fun x hx => hroot x (hsub hx)) (fun x hx => hbranch x (hsub hx))
  exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (toReal_airy_Icc_variation_le_of_Ioc hVₙ ha.1 le_rfl ht)
    (by positivity [errorConstant_bounds.2.1]))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (toReal_airy_Icc_variation_le_of_Ioc hV₀ ha.1 le_rfl ht)
      (by positivity [errorConstant_bounds.1])))
    (Real.exp_pos _).le (by dsimp only [Vn]; positivity [errorConstant_bounds.2.1]))

/-- A compact portion of the recessive tail can be joined to a later
progressive path, retaining its sector pair and the continued root. -/
private theorem exists_airy_progressive_concat
    {D : Set ℂ} {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {γ₀ p₀ γ p : ℝ → ℂ} {a s : ℝ} (has : a ≤ s)
    (hγ₀ : TauCeti.IsPiecewiseC1On γ₀ a s) (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hbase : γ 0 = γ₀ s) (hi₀ : MapsTo γ₀ (Icc a s) D) (hi : MapsTo γ (Icc 0 1) D)
    (hpair₀ : ∀ t ∈ Icc a s, v * γ₀ t ∈ sector j)
    (hE₀ : AntitoneOn (fun t => weight j (v * γ₀ t)) (Icc a s))
    (hbranch₀ : ∀ t ∈ Icc a s, p₀ t = scaledRoot u v j (γ₀ t) ∧
      rotation j * (v * γ₀ t) ∈ slitPlane)
    (hγne : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0) (hp : ContinuousOn p (Icc 0 1))
    (hroot : ∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t)
    (hsector : |arg (rotation j * (v * γ 0))| < Real.pi / 3)
    (hphase : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ))
    (hprogressive : AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1))
    (hend : v * γ 1 ∈ sector j ∪ sector (j - σ)) :
    ∃ Γ : ℝ → ℂ, TauCeti.IsPiecewiseC1On Γ a (s + 1) ∧ Γ a = γ₀ a ∧ Γ (s + 1) = γ 1 ∧
      MapsTo Γ (Icc a (s + 1)) D ∧
      AntitoneOn (fun t => weight j (v * Γ t)) (Icc a (s + 1)) ∧
      (∀ t ∈ Icc a (s + 1), v * Γ t ∈ sector j ∪ sector (j - σ)) ∧
      (∀ t ∈ Ico a (s + 1), rotation j * (v * Γ t) ∈ slitPlane) ∧
      ∀ B : ℂ → ℂ,
        eVariationOn (fun t => scaledRoot u v j (Γ t) * B (Γ t)) (Icc a (s + 1)) =
          eVariationOn (fun t => p₀ t * B (γ₀ t)) (Icc a s) +
            eVariationOn (fun t => p t * B (γ t)) (Icc 0 1) := by
  have hγc : ContinuousOn γ (Icc 0 1) := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hγ.continuousOn
  obtain ⟨hbranch, hphase'⟩ := eq_sqrt_and_re_phase_on_progressive_path hu hscale j
    hγne hp hroot hsector hphase hprogressive
  have hE := antitone_weight_of_antitone_real_phase j (z := fun t => v * γ t) (by
    intro a ha b hb hab
    dsimp only
    rw [hphase' b hb, hphase' a ha]
    exact hprogressive ha hb hab)
  have hpair := mem_sector_pair_on_progressive_path hu hscale j hσ hγc
    hγne hp hroot hsector hphase hprogressive hend
  let G := fun z => -weight j (v * z)
  have hG₀ : MonotoneOn (G ∘ γ₀) (Icc a s) :=
    fun r hr t ht hrt => neg_le_neg (hE₀ hr ht hrt)
  have hG : MonotoneOn (G ∘ γ) (Icc 0 1) :=
    fun r hr t ht hrt => neg_le_neg (hE hr ht hrt)
  obtain ⟨Γ, hΓ, hΓa, hΓb, hΓim, hΓpr, he₀, he₁, hΓVar⟩ :=
    TauCeti.IsPiecewiseC1On.exists_concat_progressive_with_variation (F := ℂ) (g := G)
      has hγ₀ hγ hbase hi₀ hi hG₀ hG
  refine ⟨Γ, hΓ, hΓa, hΓb, hΓim, ?_, ?_, ?_, ?_⟩
  · intro r hr t ht hrt
    exact neg_le_neg_iff.mp (hΓpr hr ht hrt)
  · intro t ht
    rcases le_or_gt t s with hts | hts
    · rw [he₀ ⟨ht.1, hts⟩]
      exact Or.inl (hpair₀ t ⟨ht.1, hts⟩)
    · rw [he₁ ⟨hts.le, ht.2⟩]
      exact hpair (t - s) ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    rcases le_or_gt t s with hts | hts
    · rw [he₀ ⟨ht.1, hts⟩]
      exact (hbranch₀ t ⟨ht.1, hts⟩).2
    · rw [he₁ ⟨hts.le, ht.2.le⟩]
      have hts' : t - s ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      exact (hbranch _ (Ico_subset_Icc_self hts')).2 (hγne _ hts')
  · intro B
    let C := fun z => scaledRoot u v j z * B z
    have hc₀ : EqOn (C ∘ γ₀) (fun t => p₀ t * B (γ₀ t)) (Icc a s) :=
      fun t ht => congrArg (· * B (γ₀ t)) (hbranch₀ t ht).1.symm
    have hc : EqOn (C ∘ γ) (fun t => p t * B (γ t)) (Icc 0 1) :=
      fun t ht => congrArg (· * B (γ t)) (hbranch t ht).1.symm
    exact (hΓVar C).trans (congrArg₂ (· + ·) (eVariationOn.congr hc₀) (eVariationOn.congr hc))

/-- The finite-reference error bound on a continuation of the prescribed tail
uses the sum of the two path variations. -/
private theorem norm_airy_remainder_le_on_joined_path_at_finite
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    {j σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) {ψ ε : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hε : AnalyticOnNhd ℂ ε D)
    (hODE : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 * z) * ε z +
      airyRemainderForcing u v j n ψ (B n) ε z)
    {γ₀ p₀ : ℝ → ℂ} (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ₀ a 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hpair₀ : ∀ t ∈ Ioc (0 : ℝ) 1, v * γ₀ t ∈ sector j)
    (hE₀ : AntitoneOn (fun t => weight j (v * γ₀ t)) (Ioc 0 1))
    (hbranch₀ : ∀ t ∈ Ioc (0 : ℝ) 1, p₀ t = scaledRoot u v j (γ₀ t) ∧
      rotation j * (v * γ₀ t) ∈ slitPlane)
    (hV₀ : BoundedVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 1))
    (hVₙ : BoundedVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 1))
    {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (has : a ≤ s) (hs : s ≤ 1)
    (h₀ : ε (γ₀ a) = 0) (h₁ : deriv ε (γ₀ a) = 0)
    {γ p : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hbase : γ 0 = γ₀ s) (hi : MapsTo γ (Icc 0 1) D)
    (hγne : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0) (hp : ContinuousOn p (Icc 0 1))
    (hroot : ∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t)
    (hsector : |arg (rotation j * (v * γ 0))| < Real.pi / 3)
    (hphase : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ))
    (hprogressive : AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1))
    (hVγ₀ : BoundedVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1))
    (hVγₙ : BoundedVariationOn (fun t => p t * B n (γ t)) (Icc 0 1))
    (hend : v * γ 1 ∈ sector j ∪ sector (j - σ)) :
    let Vzero := (eVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 s)).toReal +
      (eVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1)).toReal
    let Vn := (eVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 s)).toReal +
      (eVariationOn (fun t => p t * B n (γ t)) (Icc 0 1)).toReal
    let errorBound := 4 * secondErrorConstant / weight j (v * γ 1) *
      Real.exp (4 * firstErrorConstant * Vzero / ‖u‖) * Vn / ‖u‖ ^ (2 * n + 1)
    ‖ε (γ 1)‖ / modulus (j + σ) (v * γ 1) ≤ errorBound ∧
      ‖deriv ε (γ 1)‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + σ) (v * γ 1)) ≤
        errorBound := by
  intro Vzero Vn bound
  have hsub : Icc a s ⊆ Ioc (0 : ℝ) 1 := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans hs⟩
  have hγ₀ : TauCeti.IsPiecewiseC1On γ₀ a s := (hregular a ha.1 ha.2).mono (by
    rw [uIcc_of_le has, uIcc_of_le ha.2.le]
    exact Icc_subset_Icc_right hs)
  obtain ⟨Γ, hΓ, hΓa, hΓb, hΓim, hΓE, hΓpair, hΓslit, hΓVar⟩ :=
    exists_airy_progressive_concat hu hscale hσ has hγ₀ hγ hbase (himage.mono_left hsub) hi
      (fun t ht => hpair₀ t (hsub ht)) (hE₀.mono hsub) (fun t ht => hbranch₀ t (hsub ht))
      hγne hp hroot hsector hphase hprogressive hend
  let P := fun t => scaledRoot u v j (Γ t)
  have hVar (m : ℕ) (hVtail : BoundedVariationOn (fun t => p₀ t * B m (γ₀ t)) (Ioc 0 1))
      (hVγ : BoundedVariationOn (fun t => p t * B m (γ t)) (Icc 0 1)) :
      BoundedVariationOn (fun t => P t * B m (Γ t)) (Icc a (s + 1)) ∧
      (eVariationOn (fun t => P t * B m (Γ t)) (Icc a (s + 1))).toReal ≤
        (eVariationOn (fun t => p₀ t * B m (γ₀ t)) (Ioc 0 s)).toReal +
          (eVariationOn (fun t => p t * B m (γ t)) (Icc 0 1)).toReal := by
    have hVprefix := hVtail.mono hsub
    have H := hΓVar (B m)
    change eVariationOn (fun t => P t * B m (Γ t)) (Icc a (s + 1)) = _ at H
    constructor
    · simpa only [BoundedVariationOn, H, ENNReal.add_ne_top] using And.intro hVprefix hVγ
    · rw [H, ENNReal.toReal_add hVprefix hVγ]
      exact add_le_add (toReal_airy_Icc_variation_le_of_Ioc hVtail ha.1 le_rfl hs) le_rfl
  obtain ⟨hΓV₀, hΓV₀le⟩ := hVar 0 hV₀ hVγ₀
  obtain ⟨hΓVₙ, hΓVₙle⟩ := hVar n hVₙ hVγₙ
  have hab : a < s + 1 := by linarith
  have H := norm_airy_remainder_le_on_branch_path hD hu hscale hσ n hcoeff hε hODE
    hab hΓ hΓim (hΓa ▸ h₀) (hΓa ▸ h₁) (p := P) (fun t ht => ⟨rfl, hΓslit t ht⟩)
    hΓpair hΓE hΓV₀ hΓVₙ
  dsimp only at H
  rw [hΓb] at H
  have hle : 4 * secondErrorConstant / weight j (v * γ 1) *
      Real.exp (4 * firstErrorConstant *
        (eVariationOn (fun t => P t * B 0 (Γ t)) (Icc a (s + 1))).toReal / ‖u‖) *
      (eVariationOn (fun t => P t * B n (Γ t)) (Icc a (s + 1))).toReal / ‖u‖ ^ (2 * n + 1)
        ≤ bound := by
    have hc₁ : 0 ≤ 4 * firstErrorConstant := mul_nonneg (by norm_num) errorConstant_bounds.1.le
    have hc₂ : 0 ≤ 4 * secondErrorConstant / weight j (v * γ 1) :=
      div_nonneg (mul_nonneg (by norm_num) errorConstant_bounds.2.1.le) (weight_pos j _).le
    have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΓV₀le hc₁) (norm_nonneg u))
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left he hc₂) hΓVₙle ENNReal.toReal_nonneg
        (mul_nonneg hc₂ (Real.exp_pos _).le)) (pow_nonneg (norm_nonneg u) _)
  exact ⟨H.1.trans hle, H.2.trans hle⟩

/-- A Cauchy sequence of error jets gives the analytic limit of a family of
solutions with a common Airy truncation. -/
private theorem exists_airy_remainder_of_cauchy_jets
    {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (u v : ℂ) (j : ℤ) (n : ℕ) {b : ℂ} (hb : b ∈ D)
    {ε : ℕ → ℂ → ℂ} (hε : ∀ i, AnalyticOnNhd ℂ (ε i) D)
    (hODE : ∀ i z, z ∈ D →
      let W := fun t => turningPointPartialSum A B (solution j) u v n t + ε i t
      deriv (deriv W) z = (u ^ 2 * z + ψ z) * W z)
    (hC : CauchySeq (fun i => (ε i b, deriv (ε i) b))) :
    ∃ η : ℂ → ℂ, AnalyticOnNhd ℂ η D ∧
      (∀ z ∈ D,
        let W := fun t => turningPointPartialSum A B (solution j) u v n t + η t
        deriv (deriv W) z = (u ^ 2 * z + ψ z) * W z) ∧
      ∀ z ∈ D, Tendsto (fun i => ε i z) atTop (𝓝 (η z)) ∧
        Tendsto (fun i => deriv (ε i) z) atTop (𝓝 (deriv η z)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  let P := turningPointPartialSum A B (solution j) u v n
  let W := fun i z => P z + ε i z
  let Q := fun z => u ^ 2 * z + ψ z
  let p := fun _ : ℂ => (0 : ℂ)
  have hp : AnalyticOnNhd ℂ p D := analyticOnNhd_const
  have hP := analyticOnNhd_turningPointPartialSum hD hcoeff j u v n
  have hψ := (hcoeff.1.differentiableOn (by simp)).analyticOnNhd hD
  have hQ : AnalyticOnNhd ℂ Q D := (analyticOnNhd_const.mul analyticOnNhd_id).add hψ
  have hW (i : ℕ) : AnalyticOnNhd ℂ (W i) D := hP.add (hε i)
  have hWd (i : ℕ) (z : ℂ) (hz : z ∈ D) : deriv (W i) z = deriv P z + deriv (ε i) z :=
    deriv_fun_add (hP z hz).differentiableAt ((hε i) z hz).differentiableAt
  have hWODE (i : ℕ) (z : ℂ) (hz : z ∈ D) :
      deriv (deriv (W i)) z = p z * deriv (W i) z + Q z * W i z := by
    simpa only [p, zero_mul, zero_add] using hODE i z hz
  obtain ⟨V, hV, hVODE, hv₀, hv₁⟩ := ODE.exists_analytic_solution_linear_ode hD hsc hp hQ hb
    (P b + L.1) (deriv P b + L.2)
  have hT₀ : Tendsto (fun i => W i b) atTop (𝓝 (V b)) := by
    rw [hv₀]
    exact ((continuous_fst.tendsto L).comp hL).const_add (P b)
  have hT₁ : Tendsto (fun i => deriv (W i) b) atTop (𝓝 (deriv V b)) := by
    rw [hv₁]
    exact (((continuous_snd.tendsto L).comp hL).const_add (deriv P b)).congr
      (fun i => (hWd i b hb).symm)
  let η := fun z => V z - P z
  have hη : AnalyticOnNhd ℂ η D := hV.sub hP
  have hsum : (fun z => P z + η z) = V := funext fun _ => add_sub_cancel _ _
  refine ⟨η, hη, ?_, ?_⟩
  · intro z hz
    change deriv (deriv (fun z => P z + η z)) z = Q z * (P z + η z)
    rw [hsum, congrFun hsum z]
    simpa only [p, zero_mul, zero_add] using hVODE z hz
  · intro z hz
    obtain ⟨hz₀, hz₁⟩ := ODE.tendsto_solution_linear_ode_of_tendsto_jet hD hsc hp hQ hb
      hW hWODE hV hVODE hT₀ hT₁ z hz
    refine ⟨(hz₀.sub_const (P z)).congr ?_, ?_⟩
    · intro i
      exact add_sub_cancel_left _ _
    · have hη₁ : deriv η z = deriv V z - deriv P z :=
        deriv_fun_sub (hV z hz).differentiableAt (hP z hz).differentiableAt
      rw [hη₁]
      exact (hz₁.sub_const (deriv P z)).congr (fun i => by
        rw [hWd i z hz, add_sub_cancel_left])

/-- Vanishing variation forces both of the scaled endpoint errors to tend to
zero. -/
private theorem tendsto_normalized_airy_remainders_zero
    {u v : ℂ} (hscale : ‖v‖ = ‖u‖ ^ (2 / 3 : ℝ))
    (j : ℤ) {γ₀ : ℝ → ℂ} {η : ℂ → ℂ} {C : ℝ → ℝ} (hC : Tendsto C (𝓝[>] 0) (𝓝 0))
    (hle : ∀ t ∈ Ioc (0 : ℝ) 1,
      max (‖η (γ₀ t)‖ / (modulus (j + 1) (v * γ₀ t) / weight j (v * γ₀ t)))
        (‖deriv η (γ₀ t)‖ / (‖v‖ * derivativeModulus (j + 1) (v * γ₀ t) / weight j (v * γ₀ t)))
        ≤ C t) :
    Tendsto (fun t => η (γ₀ t) * weight j (v * γ₀ t) / modulus (j + 1) (v * γ₀ t))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => deriv η (γ₀ t) * weight j (v * γ₀ t) /
      (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + 1) (v * γ₀ t) : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    exact self_mem_nhdsWithin
  have hnorm (x : ℂ) {E P : ℝ} (hE : 0 ≤ E) (hP : 0 ≤ P) :
      ‖x * (E : ℂ) / (P : ℂ)‖ = ‖x‖ / (P / E) := by
    rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hE, Real.norm_of_nonneg hP,
      div_div_eq_mul_div]
  constructor <;> apply tendsto_zero_iff_norm_tendsto_zero.mpr
  · refine tendsto_const_nhds.squeeze' hC (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [he] with t ht
    rw [hnorm _ (weight_pos j _).le ((envelope_properties (j + 1)).2.2.2 _).1.le]
    exact (le_max_left _ _).trans (hle t ht)
  · refine tendsto_const_nhds.squeeze' hC (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [he] with t ht
    rw [← hscale, hnorm _ (weight_pos j _).le
      (mul_nonneg (norm_nonneg _) ((envelope_properties (j + 1)).2.2.2 _).2.le)]
    exact (le_max_right _ _).trans (hle t ht)

/-- Uniform compact-tail estimates pass to the limit at each point and give
the two vanishing conditions at the initial endpoint. -/
private theorem tendsto_airy_remainder_zero_of_finite_tail_limits
    {D : Set ℂ} (hD : IsOpen D) {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2)
    (j : ℤ) (n : ℕ) {ψ η : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {γ₀ p₀ : ℝ → ℂ} (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ₀ a 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hsector : ∀ t ∈ Ioc (0 : ℝ) 1, v * γ₀ t ∈ sector j)
    (hE : AntitoneOn (fun t => weight j (v * γ₀ t)) (Ioc 0 1))
    (hroot : ∀ t ∈ Ioc (0 : ℝ) 1, p₀ t ^ 2 = γ₀ t)
    (hbranch : ∀ t ∈ Ioc (0 : ℝ) 1, p₀ t = scaledRoot u v j (γ₀ t) ∧
      rotation j * (v * γ₀ t) ∈ slitPlane)
    (hV₀ : BoundedVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 1))
    (hVₙ : BoundedVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 1))
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (haT : Tendsto a atTop (𝓝 0))
    {ε : ℕ → ℂ → ℂ} (hε : ∀ i, AnalyticOnNhd ℂ (ε i) D)
    (hODE : ∀ i z, z ∈ D → deriv (deriv (ε i)) z = (u ^ 2 * z) * ε i z +
      airyRemainderForcing u v j n ψ (B n) (ε i) z)
    (h₀ : ∀ i, ε i (γ₀ (a i)) = 0) (h₁ : ∀ i, deriv (ε i) (γ₀ (a i)) = 0)
    (hLim : ∀ z ∈ D, Tendsto (fun i => ε i z) atTop (𝓝 (η z)) ∧
      Tendsto (fun i => deriv (ε i) z) atTop (𝓝 (deriv η z))) :
    Tendsto (fun t => η (γ₀ t) * weight j (v * γ₀ t) / modulus (j + 1) (v * γ₀ t))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => deriv η (γ₀ t) * weight j (v * γ₀ t) /
      (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + 1) (v * γ₀ t) : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
  let Vzero := fun t => (eVariationOn (fun s => p₀ s * B 0 (γ₀ s)) (Ioc 0 t)).toReal
  let Vn := fun t => (eVariationOn (fun s => p₀ s * B n (γ₀ s)) (Ioc 0 t)).toReal
  let C := fun t => (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1) * Vn t) *
    Real.exp (4 * firstErrorConstant / ‖u‖ * Vzero t)
  have hc : Tendsto C (𝓝[>] 0) (𝓝 0) := by
    have H₀ := hV₀.tendsto_toReal_eVariationOn_Ioc_zero_right zero_lt_one
    have Hₙ := hVₙ.tendsto_toReal_eVariationOn_Ioc_zero_right zero_lt_one
    simpa only [C, Vzero, Vn, mul_zero, Real.exp_zero, zero_mul] using
      (Hₙ.const_mul (4 * secondErrorConstant / ‖u‖ ^ (2 * n + 1))).mul
        ((H₀.const_mul (4 * firstErrorConstant / ‖u‖)).rexp)
  refine tendsto_normalized_airy_remainders_zero (norm_scale_relations hu hscale).2.1 j hc
    fun t ht => ?_
  obtain ⟨hL₀, hL₁⟩ := hLim _ (himage ht)
  apply le_of_tendsto ((hL₀.norm.div_const _).max (hL₁.norm.div_const _))
  filter_upwards [haT.eventually (Iio_mem_nhds ht.1)] with i hi
  exact norm_airy_remainder_le_on_tail_at_finite hD hu hscale j n hcoeff (hε i) (hODE i)
    hregular himage hsector hE hroot hbranch hV₀ hVₙ (ha i) hi.le ht.2 (h₀ i) (h₁ i)

end ComplexAiry

open ComplexAiry

-- Analytic initial values hold throughout the simply connected domain.
-- The progressive path supplies the nonvanishing initial argument used in the estimate.
set_option linter.unusedVariables false in
/-- The complex compound Airy expansion normalized at a finite recessive reference
point. Both the error and its derivative satisfy the source envelope bound
on every admissible continued progressive path. Olver, Chapter 11,
Theorem 9.1, pp. 417–418. -/
theorem exists_complex_airy_expansion_finite_reference {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {u v b : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) (hb : b ∈ D) (hbzero : b ≠ 0)
    (j : ℤ) (hsector : |arg (rotation j * (v * b))| < Real.pi / 3) (n : ℕ) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧ ε b = 0 ∧ deriv ε b = 0 ∧
      (∀ z ∈ D,
        let W := fun t => turningPointPartialSum A B (solution j) u v n t + ε t
        deriv (deriv W) z = (u ^ 2 * z + ψ z) * W z) ∧
      ∀ γ p : ℝ → ℂ, TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = b →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        (∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0) → ContinuousOn p (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t) →
        u * b * p 0 = (rotation j * (v * b)) ^ (3 / 2 : ℂ) →
        AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1) →
        BoundedVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1) →
        BoundedVariationOn (fun t => p t * B n (γ t)) (Icc 0 1) →
        ∀ k : ℤ,
          ((k = j + 1 ∧ v * γ 1 ∈ sector (j - 1) ∪ sector j) ∨
            (k = j - 1 ∧ v * γ 1 ∈ sector j ∪ sector (j + 1))) →
          let Vzero := (eVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1)).toReal
          let Vn := (eVariationOn (fun t => p t * B n (γ t)) (Icc 0 1)).toReal
          let errorBound := 4 * secondErrorConstant / weight j (v * γ 1) *
            Real.exp (4 * firstErrorConstant * Vzero / ‖u‖) * Vn / ‖u‖ ^ (2 * n + 1)
          ‖ε (γ 1)‖ / modulus k (v * γ 1) ≤ errorBound ∧
            ‖deriv ε (γ 1)‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus k (v * γ 1)) ≤
              errorBound := by
  obtain ⟨ε, hε, hε₀, hε₁, hW, hODE⟩ :=
    exists_airy_remainder_with_zero_jet hD hsc hcoeff hu hscale hb j n
  refine ⟨ε, hε, hε₀, hε₁, hW, ?_⟩
  intro γ p hγ hbase himage hγne hp hroot hphase hprogressive hV₀ hVₙ k hk
  have hs : |arg (rotation j * (v * γ 0))| < Real.pi / 3 := hbase ▸ hsector
  have hφ : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ) := hbase ▸ hphase
  have H (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
      (hend : v * γ 1 ∈ sector j ∪ sector (j - σ)) :=
    norm_airy_remainder_le_on_path hD hu hscale hσ n hcoeff hε hODE hγ
      (fun t ht => himage t ht) (hbase ▸ hε₀) (hbase ▸ hε₁) hγne hp hroot hs hφ
      hprogressive hend hV₀ hVₙ
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · exact H 1 (Or.inl rfl) (by simpa only [union_comm] using hk)
  · simpa only [sub_eq_add_neg, neg_neg] using H (-1) (Or.inr rfl)
      (by simpa only [sub_neg_eq_add] using hk)

-- The local tail bounds and convergence follow from the finite variations and the
-- progressive phase along the prescribed tail.
set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
/-- A prescribed boundary or infinite recessive tail gives the corresponding
complex Airy expansion. Every later path keeps that same initial tail, its square-
root branch and both coefficient variations. Olver, Chapter 11,
Theorem 9.1, pp. 417–418. -/
theorem exists_complex_airy_expansion_endpoint_reference {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {u v : ℂ} (hu : u ≠ 0) (hscale : v ^ 3 = u ^ 2) (j : ℤ) (n : ℕ)
    {γ₀ p₀ : ℝ → ℂ} (hγ₀ : ContinuousOn γ₀ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : ∀ t ∈ Ioc (0 : ℝ) 1, γ₀ t ∈ D ∧ γ₀ t ≠ 0)
    (hp₀ : ContinuousOn p₀ (Ioc 0 1))
    (hroot : ∀ t ∈ Ioc (0 : ℝ) 1, p₀ t ^ 2 = γ₀ t)
    (hsector : ∀ t ∈ Ioc (0 : ℝ) 1, |arg (rotation j * (v * γ₀ t))| < Real.pi / 3)
    (hphase : ∀ t ∈ Ioc (0 : ℝ) 1,
      u * γ₀ t * p₀ t = (rotation j * (v * γ₀ t)) ^ (3 / 2 : ℂ))
    (hprogressive : AntitoneOn (fun t => (u * γ₀ t * p₀ t).re) (Ioc 0 1))
    (hend : (∃ b : ℂ, b ∉ D ∧ Tendsto γ₀ (𝓝[>] 0) (𝓝 b)) ∨
      Tendsto (fun t => ‖γ₀ t‖) (𝓝[>] 0) atTop)
    (hVzero : BoundedVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 1))
    (hVn : BoundedVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 1)) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧
      (∀ z ∈ D,
        let W := fun t => turningPointPartialSum A B (solution j) u v n t + ε t
        deriv (deriv W) z = (u ^ 2 * z + ψ z) * W z) ∧
      Tendsto (fun t => ε (γ₀ t) * weight j (v * γ₀ t) / modulus (j + 1) (v * γ₀ t))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => deriv ε (γ₀ t) * weight j (v * γ₀ t) /
        (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + 1) (v * γ₀ t) : ℝ))
          (𝓝[>] 0) (𝓝 0) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ γ p : ℝ → ℂ,
        TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = γ₀ s →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        (∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0) → ContinuousOn p (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, p t ^ 2 = γ t) → p 0 = p₀ s →
        AntitoneOn (fun t => (u * γ t * p t).re) (Icc 0 1) →
        BoundedVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1) →
        BoundedVariationOn (fun t => p t * B n (γ t)) (Icc 0 1) →
        ∀ k : ℤ,
          ((k = j + 1 ∧ v * γ 1 ∈ sector (j - 1) ∪ sector j) ∨
            (k = j - 1 ∧ v * γ 1 ∈ sector j ∪ sector (j + 1))) →
          let Vzero := (eVariationOn (fun t => p₀ t * B 0 (γ₀ t)) (Ioc 0 s)).toReal +
            (eVariationOn (fun t => p t * B 0 (γ t)) (Icc 0 1)).toReal
          let Vn := (eVariationOn (fun t => p₀ t * B n (γ₀ t)) (Ioc 0 s)).toReal +
            (eVariationOn (fun t => p t * B n (γ t)) (Icc 0 1)).toReal
          let errorBound := 4 * secondErrorConstant / weight j (v * γ 1) *
            Real.exp (4 * firstErrorConstant * Vzero / ‖u‖) * Vn / ‖u‖ ^ (2 * n + 1)
          ‖ε (γ 1)‖ / modulus k (v * γ 1) ≤ errorBound ∧
            ‖deriv ε (γ 1)‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus k (v * γ 1)) ≤
              errorBound := by
  obtain ⟨a, haanti, ha, haT⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have haT' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨haT, Eventually.of_forall fun i => (ha i).1⟩
  have hsector₀ (t : ℝ) (ht : t ∈ Ioc 0 1) : v * γ₀ t ∈ sector j := (hsector t ht).le
  have hE : AntitoneOn (fun t => weight j (v * γ₀ t)) (Ioc 0 1) :=
    antitone_weight_of_antitone_real_phase j (z := fun t => v * γ₀ t) (by
      intro r hr t ht hrt
      dsimp only
      rw [← hphase t ht, ← hphase r hr]
      exact hprogressive hr ht hrt)
  have hbranch (t : ℝ) (ht : t ∈ Ioc 0 1) :
      p₀ t = scaledRoot u v j (γ₀ t) ∧ rotation j * (v * γ₀ t) ∈ slitPlane :=
    eq_scaledRoot_of_recessive_phase hu hscale j (himage t ht).2
      (hroot t ht) (hsector t ht) (hphase t ht)
  have hi : MapsTo γ₀ (Ioc 0 1) D := fun _ ht => (himage _ ht).1
  have hex (i : ℕ) := exists_airy_remainder_with_zero_jet hD hsc hcoeff hu hscale
    (hi ⟨(ha i).1, (ha i).2.le⟩) j n
  choose ε hε h₀ h₁ hode hODE using hex
  have hC := cauchySeq_airy_remainder_jets_at_tail hD hu hscale j n hcoeff hregular hi hsector₀
    hE hroot hbranch hVzero hVn ha haanti.antitone haT' hε hODE h₀ h₁
  obtain ⟨η, hη, hηode, hLim⟩ := exists_airy_remainder_of_cauchy_jets hD hsc hcoeff
    u v j n (hi ⟨zero_lt_one, le_rfl⟩) hε hode hC
  obtain ⟨htail, htail'⟩ := tendsto_airy_remainder_zero_of_finite_tail_limits hD hu hscale j n
    hcoeff hregular hi hsector₀ hE hroot hbranch hVzero hVn ha haT hε hODE h₀ h₁ hLim
  refine ⟨η, hη, hηode, htail, htail', ?_⟩
  intro s hsp hs γ p hγ hbase himage' hγne hp hp2 hp0 hprog hV₀ hVₙ k hk Vzero Vn bound
  obtain ⟨σ, hσ, rfl, hend'⟩ :
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ k = j + σ ∧ v * γ 1 ∈ sector j ∪ sector (j - σ) := by
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨1, Or.inl rfl, rfl, by simpa only [union_comm] using h⟩
    · exact ⟨-1, Or.inr rfl, sub_eq_add_neg _ _, by simpa only [sub_neg_eq_add] using h⟩
  have hsI : s ∈ Ioc (0 : ℝ) 1 := ⟨hsp, hs⟩
  have hs' : |arg (rotation j * (v * γ 0))| < Real.pi / 3 := hbase ▸ hsector s hsI
  have hφ : u * γ 0 * p 0 = (rotation j * (v * γ 0)) ^ (3 / 2 : ℂ) := by
    rw [hbase, hp0]
    exact hphase s hsI
  have hle : ∀ᶠ i in atTop,
      ‖ε i (γ 1)‖ / modulus (j + σ) (v * γ 1) ≤ bound ∧
        ‖deriv (ε i) (γ 1)‖ / (‖u‖ ^ (2 / 3 : ℝ) * derivativeModulus (j + σ) (v * γ 1)) ≤
          bound := by
    filter_upwards [haT.eventually (Iio_mem_nhds hsp)] with i hit
    exact norm_airy_remainder_le_on_joined_path_at_finite hD hu hscale hσ n hcoeff
      (hε i) (hODE i) hregular hi hsector₀ hE hbranch hVzero hVn (ha i) hit.le hs
      (h₀ i) (h₁ i) hγ hbase (fun t ht => himage' t ht) hγne hp hp2 hs' hφ hprog hV₀ hVₙ hend'
  obtain ⟨hL₀, hL₁⟩ := hLim _ (himage' 1 ⟨zero_le_one, le_rfl⟩)
  exact ⟨le_of_tendsto (hL₀.norm.div_const _) (hle.mono fun _ H => H.1),
    le_of_tendsto (hL₁.norm.div_const _) (hle.mono fun _ H => H.2)⟩

end DLMF.AsymptoticApproximations
