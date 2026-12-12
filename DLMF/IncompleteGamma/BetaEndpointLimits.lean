/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
import DLMF.IncompleteGamma.UniformCoefficients
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Incomplete beta endpoint limits

The substitution `u = x exp(-v/t)` isolates the endpoint contribution for `x < s`.
The integrand converges under an integrable exponential bound. Binet's formula supplies
the normalization. The resulting limit also controls the tails of the central expansion.

## Main results

* `IncompleteBetaUniform.betaEndpoint_prefactor_eq`: exact normalization by Binet's formula.
* `IncompleteBetaUniform.tendsto_betaEndpoint_normalized`: the scaled lower beta tail limit.
-/

public noncomputable section

open Filter Set MeasureTheory DLMF.Confluent
open scoped Real Topology

namespace DLMF.Statistical.IncompleteBetaUniform

/-- Complement ratio after exponential displacement of the beta endpoint. -/
private def betaEndpointRatio (x u : ℝ) : ℝ := (1 - x * Real.exp (-u)) / (1 - x)

/-- The transformed beta endpoint kernel in the scaled integration variable. -/
private def betaEndpointKernel (s x t v : ℝ) : ℝ :=
  Real.exp (-s * v + t * (1 - s) * Real.log (betaEndpointRatio x (v / t))) /
    (1 - x * Real.exp (-(v / t)))

/-- Exponential substitution expresses the endpoint integral through the scaled kernel. -/
private theorem integral_betaEndpoint_eq {s x t : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hx₁ : x < 1) :
    t / (x ^ (t * s) * (1 - x) ^ (t * (1 - s))) *
      (∫ u in (0 : ℝ)..x, u ^ (t * s - 1) * (1 - u) ^ (t * (1 - s) - 1)) =
    ∫ v in Ioi (0 : ℝ), betaEndpointKernel s x t v := by
  let X (v : ℝ) := x * Real.exp (-(v / t))
  have hX (v : ℝ) (hv : 0 < v) : 0 < X v ∧ X v < x := by
    refine ⟨by dsimp [X]; positivity, ?_⟩
    exact mul_lt_of_lt_one_right hx (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hv ht)))
  have h_image : X '' Ioi 0 = Ioo 0 x := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hX v hv
    · intro hy
      have hyx : 0 < y / x := div_pos hy.1 hx
      let v := -(t * Real.log (y / x))
      have hv : 0 < v := neg_pos.mpr
        (mul_neg_of_pos_of_neg ht (Real.log_neg hyx ((div_lt_one hx).2 hy.2)))
      refine ⟨v, hv, ?_⟩
      have he : -(v / t) = Real.log (y / x) := by dsimp [v]; field_simp
      rw [show X v = x * Real.exp (-(v / t)) by rfl, he, Real.exp_log hyx]
      field_simp
  have hd (v : ℝ) : HasDerivAt X (-(X v / t)) v := by
    refine ((((hasDerivAt_id v).div_const t).neg.exp).const_mul x).congr_deriv ?_
    dsimp [X]
    ring
  have hinj : Function.Injective X := by
    intro u v huv
    have hu := Real.exp_injective ((mul_right_inj' hx.ne').mp huv)
    exact (div_left_inj₀ ht.ne').mp (neg_injective hu)
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← h_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ => (hd v).hasDerivWithinAt) hinj.injOn, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hpos := (hX v hv).1
  have hOne : 0 < 1 - X v := by linarith [(hX v hv).2]
  have hOne₀ : 0 < 1 - x := sub_pos.mpr hx₁
  rw [abs_neg, abs_of_pos (div_pos hpos ht), smul_eq_mul, Real.rpow_sub_one hpos.ne',
    Real.rpow_sub_one hOne.ne', show betaEndpointKernel s x t v =
      Real.exp (-s * v + t * (1 - s) * Real.log ((1 - X v) / (1 - x))) / (1 - X v) from rfl,
    Real.exp_add, mul_comm (t * (1 - s)), ← Real.rpow_def_of_pos (div_pos hOne hOne₀),
    Real.div_rpow hOne.le hOne₀.le]
  have hp : (X v) ^ (t * s) = x ^ (t * s) * Real.exp (-s * v) := by
    unfold X
    rw [Real.mul_rpow hx.le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2
    field_simp
  rw [hp]
  field_simp [ht.ne', hpos.ne', hOne.ne', (Real.rpow_pos_of_pos hx _).ne',
    (Real.rpow_pos_of_pos hOne₀ _).ne']

/-- For 0 < x < s < 1 the scaled kernel integral tends to 1/(s-x). -/
private theorem tendsto_integral_betaEndpointKernel {s x : ℝ}
    (hs : s < 1) (hx : 0 < x) (hxs : x < s) :
    Tendsto (fun t : ℝ => ∫ v in Ioi (0 : ℝ), betaEndpointKernel s x t v)
      atTop (𝓝 ((s - x)⁻¹)) := by
  let c := (s - x) / (1 - x)
  have hx₁ := hxs.trans hs
  have hOne : 0 < 1 - x := sub_pos.mpr hx₁
  have hc : 0 < c := div_pos (sub_pos.mpr hxs) hOne
  let F (v : ℝ) : ℝ := Real.exp (-c * v) / (1 - x)
  have hint : IntegrableOn F (Ioi 0) := by
    exact (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).div_const _
  have hmeas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (betaEndpointKernel s x t)
      (volume.restrict (Ioi 0)) := Eventually.of_forall fun t => by
    apply Measurable.aestronglyMeasurable
    unfold betaEndpointKernel betaEndpointRatio
    fun_prop
  have hpt (v : ℝ) (hv : v ∈ Ioi 0) :
      Tendsto (fun t : ℝ => betaEndpointKernel s x t v) atTop (𝓝 (F v)) := by
    have hvt : Tendsto (fun t : ℝ => v / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hne : ∀ᶠ t : ℝ in atTop, v / t ≠ 0 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => (div_pos hv ht).ne'
    have hvt' : Tendsto (fun t : ℝ => v / t) atTop (𝓝[≠] 0) := by
      exact tendsto_inf.mpr ⟨hvt, tendsto_principal.mpr hne⟩
    have hbase : HasDerivAt (fun u : ℝ => 1 - x * Real.exp (-u)) x 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp.const_mul x).const_sub 1)
    have hd : HasDerivAt (fun u : ℝ => Real.log (betaEndpointRatio x u)) (x / (1 - x)) 0 := by
      have hd' : HasDerivAt (betaEndpointRatio x) (x / (1 - x)) 0 :=
        hbase.div_const (1 - x)
      have hd₀ : betaEndpointRatio x 0 = 1 := by simp [betaEndpointRatio, hOne.ne']
      have hd₁ := hd'.log (show betaEndpointRatio x 0 ≠ 0 by rw [hd₀]; norm_num)
      rw [hd₀, div_one] at hd₁
      exact hd₁
    have ht := ((hd.tendsto_slope.comp hvt').const_mul v).const_mul (1 - s)
    have ht' : Tendsto (fun t : ℝ => t * (1 - s) * Real.log (betaEndpointRatio x (v / t)))
        atTop (𝓝 ((1 - s) * (v * (x / (1 - x))))) := by
      apply ht.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t htpos
      dsimp only [Function.comp_apply]
      rw [slope_def_field]
      simp only [sub_zero, betaEndpointRatio, neg_zero, Real.exp_zero, mul_one, div_self hOne.ne',
        Real.log_one, sub_zero]
      field_simp [hv.ne', htpos.ne']
    have he := Real.continuous_exp.continuousAt.tendsto.comp hvt.neg
    have hden := (he.const_mul x).const_sub 1
    have hden' : Tendsto (fun t : ℝ => 1 - x * Real.exp (-(v / t))) atTop (𝓝 (1 - x)) := by
      simpa using hden
    have hh := ht'.const_add (-s * v)
    have h := (Real.continuous_exp.continuousAt.tendsto.comp hh).div hden' hOne.ne'
    unfold betaEndpointKernel F
    have he : -s * v + (1 - s) * (v * (x / (1 - x))) = -c * v := by
      unfold c
      field_simp
      ring
    rwa [he] at h
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ v ∂volume.restrict (Ioi 0),
      ‖betaEndpointKernel s x t v‖ ≤ F v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hu : 0 ≤ v / t := div_nonneg (mem_Ioi.mp hv).le ht.le
    have hden : 1 - x ≤ 1 - x * Real.exp (-(v / t)) := by
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
      nlinarith
    have hden₁ := hOne.trans_le hden
    have hR : 0 < betaEndpointRatio x (v / t) := div_pos hden₁ hOne
    have hlog : Real.log (betaEndpointRatio x (v / t)) ≤ x * (v / t) / (1 - x) := by
      have he := Real.add_one_le_exp (-(v/t))
      have h := Real.log_le_sub_one_of_pos hR
      refine h.trans ?_
      unfold betaEndpointRatio
      have heq : (1 - x * Real.exp (-(v / t))) / (1 - x) - 1 =
          x * (1 - Real.exp (-(v / t))) / (1 - x) := by
        field_simp [hOne.ne']
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by nlinarith) hOne.le
    have hExp : -s * v + t * (1 - s) * Real.log (betaEndpointRatio x (v / t)) ≤ -c * v := by
      have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ t * (1 - s))
      calc
        _ ≤ -s * v + t * (1 - s) * (x * (v / t) / (1 - x)) := add_le_add le_rfl h
        _ = _ := by unfold c; field_simp; ring
    unfold betaEndpointKernel F
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hden₁)]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hOne hden |>.trans'
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hExp) hden₁.le)
  have hlim := tendsto_integral_filter_of_dominated_convergence F hmeas hbound hint
    ((ae_restrict_mem measurableSet_Ioi).mono hpt)
  have he : (∫ v in Ioi 0, F v) = (s - x)⁻¹ := by
    unfold F
    rw [integral_div, integral_exp_mul_Ioi (by linarith : -c < 0)]
    simp only [mul_zero, Real.exp_zero, div_neg]
    unfold c
    field_simp
  rwa [he] at hlim


/-- The logarithmic change in the beta density from its saddle `s` to `x`. -/
@[expose]
def betaEndpointEntropy (s x : ℝ) : ℝ :=
  s * Real.log (x / s) + (1 - s) * Real.log ((1 - x) / (1 - s))

/-- The ratio of the Binet correction factors in the complete beta normalization. -/
def betaEndpointScale (s t : ℝ) : ℝ :=
  Real.exp (DLMF.Gamma.binetIntegral t - DLMF.Gamma.binetIntegral (t * s) -
    DLMF.Gamma.binetIntegral (t * (1 - s)))

open DLMF.Gamma in
/-- Binet’s formula normalizes the exponentially scaled beta endpoint prefactor. -/
theorem betaEndpoint_prefactor_eq {s x t : ℝ} (ht : 0 < t)
    (hs : 0 < s) (hs₁ : s < 1) (hx : 0 < x) (hx₁ : x < 1) :
    Real.sqrt (2 * π * t) * Real.exp (-t * betaEndpointEntropy s x) *
        (x ^ (t * s) * (1 - x) ^ (t * (1 - s))) /
          (t * ProbabilityTheory.beta (t * s) (t * (1 - s))) =
      Real.sqrt (s * (1 - s)) * betaEndpointScale s t := by
  have hs' : 0 < 1 - s := sub_pos.mpr hs₁
  have hx' : 0 < 1 - x := sub_pos.mpr hx₁
  have has := mul_pos ht hs
  have hbs := mul_pos ht hs'
  have hB := ProbabilityTheory.beta_pos has hbs
  have hG₀ := (Real.Gamma_pos_of_pos ht).ne'
  have hG₁ := (Real.Gamma_pos_of_pos has).ne'
  have hG₂ := (Real.Gamma_pos_of_pos hbs).ne'
  apply Real.log_injOn_pos (by change 0 < _; positivity)
    (by change 0 < _; unfold betaEndpointScale; positivity)
  have he : t * s + t * (1 - s) = t := by ring
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp,
    Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (by positivity),
    Real.log_rpow hx, Real.log_rpow hx',
    Real.log_mul ht.ne' hB.ne', ProbabilityTheory.beta, he,
    Real.log_div (mul_ne_zero hG₁ hG₂) hG₀, Real.log_mul hG₁ hG₂,
    log_Gamma_eq_add_binetIntegral ht, log_Gamma_eq_add_binetIntegral has,
    log_Gamma_eq_add_binetIntegral hbs,
    betaEndpointEntropy, Real.log_div hx.ne' hs.ne', Real.log_div hx'.ne' hs'.ne',
    betaEndpointScale, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) ht.ne',
    Real.log_mul hs.ne' hs'.ne',
    Real.log_mul ht.ne' hs.ne', Real.log_mul ht.ne' hs'.ne']
  ring

/-- The Binet correction in the real beta prefactor tends to one at fixed `s`. -/
theorem tendsto_betaEndpointScale {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    Tendsto (betaEndpointScale s) atTop (𝓝 1) := by
  have hΦ := IncompleteGammaUniform.tendsto_binetIntegral
  have h₁ := hΦ.comp (tendsto_id.atTop_mul_const hs)
  have h₂ := hΦ.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hs₁))
  have hΦ' := (hΦ.sub h₁).sub h₂
  have h : Tendsto (fun t : ℝ => DLMF.Gamma.binetIntegral t -
      DLMF.Gamma.binetIntegral (t * s) - DLMF.Gamma.binetIntegral (t * (1 - s)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, sub_zero] using hΦ'
  have h' := Real.continuous_exp.continuousAt.tendsto.comp h
  change Tendsto (fun t => Real.exp _) atTop (𝓝 1)
  simpa only [Function.comp_def, Real.exp_zero] using h'

/-- The exponentially normalized lower beta tail tends to its leading endpoint term. -/
theorem tendsto_betaEndpoint_normalized {s x : ℝ} (hs₁ : s < 1) (hx : 0 < x)
    (hxs : x < s) :
    Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) * Real.exp (-t * betaEndpointEntropy s x) *
      TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x)
      atTop (𝓝 (Real.sqrt (s * (1 - s)) / (s - x))) := by
  have hs := hx.trans hxs
  have hx₁ := hxs.trans hs₁
  have hm := tendsto_betaEndpointScale hs hs₁
  have h := (hm.const_mul (Real.sqrt (s * (1 - s)))).mul
    (tendsto_integral_betaEndpointKernel hs₁ hx hxs)
  rw [mul_one, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hx' : 0 < 1 - x := sub_pos.mpr hx₁
  have hβ : ProbabilityTheory.beta (t * s) (t * (1 - s)) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).ne'
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc (by positivity) (by positivity)
    ⟨hx.le, hx₁.le⟩, ← betaEndpoint_prefactor_eq ht hs hs₁ hx hx₁,
    ← integral_betaEndpoint_eq ht hx hx₁]
  field_simp [ht.ne', hβ, (Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hx' _).ne']

end DLMF.Statistical.IncompleteBetaUniform
