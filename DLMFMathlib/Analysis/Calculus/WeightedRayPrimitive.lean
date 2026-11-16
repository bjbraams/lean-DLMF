/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Regularity of weighted ray primitives

The integrable power `t^alpha`, `alpha>-1`, gives a removable primitive at the
ray's base point. Real derivatives may be passed under the integral at every
available order, and the differential identity gives one additional derivative
off the base point. The exponent `-1/2` is Olver's weighted primitive.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
Lemma 7.1, p. 410.
Mathlib's power integrability and exact power integral give the weighted kernel and
base value. TauCeti's `analyticAt_integral_smul` gives analytic parameter dependence
on the compact real unit segment, using the clipped inclusion of that segment.
TauCeti's `hasFDerivAt_integral_smul_of_analyticAt` differentiates the same integral;
Mathlib's real fundamental theorem of calculus gives the complex Euler identity.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Real Topology

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weighted radial primitive with real integrable exponent. Its value at
zero is the normalized weighted constant integral; values outside convergence
hypotheses use the totalized Bochner integral. Olver, Chapter 11, Lemma 7.1,
p. 410, generalized from exponent `-1/2` to every `alpha>-1`. -/
def weightedRayPrimitive (α : ℝ) (h : E → F) (x : E) : F :=
  ∫ t : ℝ in 0..1, t ^ α • h (t • x)

/-- The defining weighted unit-segment integral. -/
theorem weightedRayPrimitive_def (α : ℝ) (h : E → F) (x : E) :
    weightedRayPrimitive α h x = ∫ t : ℝ in 0..1, t ^ α • h (t • x) := rfl

variable [CompleteSpace F]

-- Keep the original completeness assumption in the public API.
set_option linter.unusedSectionVars false in
/-- Continuous data on a star-shaped domain give an integrable weighted kernel.
Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem intervalIntegrable_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : E → F} {D : Set E} (hD : StarConvex ℝ 0 D) (hh : ContinuousOn h D)
    {x : E} (hx : x ∈ D) :
    IntervalIntegrable (fun t : ℝ => t ^ α • h (t • x)) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_rpow' hα).smul_continuousOn
  have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
  apply hh.comp hc.continuousOn
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
  simpa only [smul_zero, zero_add, Pi.smul_apply, id_eq] using
    hD hx (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel 1 t)

/-- The base-point value is `h(0)/(alpha+1)`, hence `2h(0)` for exponent `-1/2`.
Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem weightedRayPrimitive_zero {α : ℝ} (hα : -1 < α) (h : E → F) :
    weightedRayPrimitive α h 0 = (α + 1)⁻¹ • h 0 := by
  simp only [weightedRayPrimitive, smul_zero, intervalIntegral.integral_smul_const]
  rw [integral_rpow (Or.inl hα)]
  simp only [Real.one_rpow, Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero, one_div]

/-- The weighted primitive preserves all real differentiability orders available
at the base point as well as away from it. Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem contDiffOn_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {n : ℕ∞} (hh : ContDiffOn ℝ n h D) :
    ContDiffOn ℝ n (weightedRayPrimitive α h) D := by
  sorry

/-- Every available derivative is the weighted integral with exponent `alpha+k`.
Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem iteratedDeriv_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {n : ℕ∞} (hh : ContDiffOn ℝ n h D) {k : ℕ} (hk : (k : ℕ∞) ≤ n)
    {x : ℝ} (hx : x ∈ D) :
    iteratedDeriv k (weightedRayPrimitive α h) x =
      ∫ t : ℝ in 0..1, t ^ (α + k) • iteratedDeriv k h (t * x) := by
  sorry

/-- The Euler differential identity for continuous data, off the base point.
At exponent `-1/2` it is `2xI'+I=2h`. Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem weightedRayPrimitive_differential_equation {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : ContinuousOn h D) {x : ℝ} (hx : x ∈ D) (hxzero : x ≠ 0) :
    x • deriv (weightedRayPrimitive α h) x +
      (α + 1) • weightedRayPrimitive α h x = h x := by
  sorry

/-- Away from the base point the primitive has one extra derivative, including
the case of merely continuous input data. Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem contDiffOn_weightedRayPrimitive_succ {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {n : ℕ} (hh : ContDiffOn ℝ n h D) :
    ContDiffOn ℝ (n + 1) (weightedRayPrimitive α h) (D \ {0}) := by
  sorry

/-- Analytic complex data give an analytic weighted primitive on an open
star-shaped domain, including zero. This is the analytic form used in turning-
point coefficient recursions. Olver, Chapter 11, §7, pp. 409–410. -/
theorem analyticOnNhd_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : AnalyticOnNhd ℂ h D) : AnalyticOnNhd ℂ (weightedRayPrimitive α h) D := by
  intro x hx
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  let φ : ℝ → ℂ := fun t => ((projIcc 0 1 (by norm_num) t : ℝ) : ℂ)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc 0 1 (by norm_num) t).property, rfl⟩
  have hjoint : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => h (p.2 * p.1)) (x, y) := by
    rintro y ⟨t, ht, rfl⟩
    have htx : t • x ∈ D := by
      simpa only [smul_zero, zero_add] using
        hstar hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have ha : AnalyticAt ℂ h ((t : ℂ) * x) := by
      simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal] using hh _ htx
    have hmul : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 * p.1) (x, (t : ℂ)) :=
      analyticAt_snd.mul analyticAt_fst
    exact ha.comp_of_eq hmul rfl
  have hweight : Integrable (fun t : ℝ => ((t ^ α : ℝ) : ℂ))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Complex.ofRealCLM.integrable_comp (intervalIntegral.intervalIntegrable_rpow' hα).1
  have han := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Ioc (0:ℝ) 1))
    hK hφ hφK hjoint hweight
  apply han.congr
  filter_upwards [hD.mem_nhds hx] with z _
  rw [weightedRayPrimitive, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  simp only [φ, projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ht',
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]

/-- Analytic complex data may be differentiated under the weighted ray integral.
The derivative increases the real weight exponent by one and differentiates the input. -/
theorem hasDerivAt_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : AnalyticOnNhd ℂ h D) {x : ℂ} (hx : x ∈ D) :
    HasDerivAt (weightedRayPrimitive α h) (weightedRayPrimitive (α + 1) (deriv h) x) x := by
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  let φ : ℝ → ℂ := fun t => ((projIcc 0 1 (by norm_num) t : ℝ) : ℂ)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc 0 1 (by norm_num) t).property, rfl⟩
  have hjoint : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => h (p.2 * p.1)) (x, y) := by
    rintro y ⟨t, ht, rfl⟩
    have htx : t • x ∈ D := by
      simpa only [smul_zero, zero_add] using
        hstar hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have ha : AnalyticAt ℂ h ((t : ℂ) * x) := by
      simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal] using hh _ htx
    have hmul : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 * p.1) (x, (t : ℂ)) :=
      analyticAt_snd.mul analyticAt_fst
    exact ha.comp_of_eq hmul rfl
  have hweight : Integrable (fun t : ℝ => ((t ^ α : ℝ) : ℂ))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Complex.ofRealCLM.integrable_comp (intervalIntegral.intervalIntegrable_rpow' hα).1
  let H : ℂ × ℂ → ℂ := fun p => h (p.2 * p.1)
  let A : ℝ → ℂ →L[ℂ] ℂ := fun t =>
    (fderiv ℂ H (x, φ t)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)
  have hAcont : Continuous A := continuous_iff_continuousAt.mpr fun t =>
    ((hjoint _ (hφK t)).fderiv.continuousAt.clm_comp continuousAt_const).comp_of_eq
      (continuous_const.prodMk hφ).continuousAt rfl
  have hintA : Integrable (fun t : ℝ => ((t ^ α : ℝ) : ℂ) • A t)
      (volume.restrict (Ioc (0:ℝ) 1)) := by
    have ht := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hα).smul_continuousOn
      hAcont.continuousOn).1
    simpa only [IntegrableOn, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal] using ht
  have hAe (t : ℝ) : A t 1 = deriv h (φ t * x) * φ t := by
    obtain ⟨v, hv, hvt⟩ := hφK t
    have htx : v • x ∈ D := by
      simpa only [smul_zero, zero_add] using
        hstar hx (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
    have ha : AnalyticAt ℂ h (φ t * x) := by
      rw [← hvt]
      simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal] using hh _ htx
    have hpair : HasFDerivAt (fun q : ℂ => (q, φ t))
        (ContinuousLinearMap.inl ℂ ℂ ℂ) x := hasFDerivAt_prodMk_left x (φ t)
    have hfd := ((hjoint _ (hφK t)).differentiableAt.hasFDerivAt).comp x hpair
    have hd := ha.differentiableAt.hasDerivAt.comp x ((hasDerivAt_id x).const_mul (φ t))
    have hfd' : HasDerivAt (fun q : ℂ => h (φ t * q)) (A t 1) x := by
      simpa only [A, H, Function.comp_def] using hfd.hasDerivAt
    have hd' : HasDerivAt (fun q : ℂ => h (φ t * q)) (deriv h (φ t * x) * φ t) x := by
      simpa only [Function.comp_def, mul_one] using hd
    exact hfd'.unique hd'
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_analyticAt
    (μ := volume.restrict (Ioc (0:ℝ) 1)) hK hφ hφK hjoint hweight
  have heq : (fun q => ∫ t : ℝ in Ioc (0:ℝ) 1,
      ((t ^ α : ℝ) : ℂ) • H (q, φ t)) =ᶠ[𝓝 x] weightedRayPrimitive α h := by
    filter_upwards [hD.mem_nhds hx] with z _
    rw [weightedRayPrimitive, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    simp only [H, φ, projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) ht',
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
  have hd := hfd.hasDerivAt.congr_of_eventuallyEq heq.symm
  convert hd using 1
  rw [ContinuousLinearMap.integral_apply hintA 1, weightedRayPrimitive,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  rw [Real.rpow_add ht.1, Real.rpow_one]
  simp only [smul_apply, hAe, φ,
    projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) ht', RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The analytic complex weighted primitive satisfies its Euler differential equation,
including the base point. No negative power or singular quotient occurs in the identity. -/
theorem weightedRayPrimitive_complex_differential_equation {α : ℝ} (hα : -1 < α)
    {h : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : AnalyticOnNhd ℂ h D) {x : ℂ} (hx : x ∈ D) :
    x * deriv (weightedRayPrimitive α h) x +
      ((α + 1 : ℝ) : ℂ) * weightedRayPrimitive α h x = h x := by
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ D := by
    simpa only [smul_zero, zero_add] using
      hstar hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => h (t • x)) (Icc 0 1) :=
    hh.continuousOn.comp hc.continuousOn (fun _ ht => hmem ht)
  let F := fun t : ℝ => t ^ (α + 1) • h (t • x)
  let F' := fun t : ℝ => ((α + 1 : ℝ) : ℂ) * (t ^ α • h (t • x)) +
    x * (t ^ (α + 1) • deriv h (t • x))
  have hFcont : ContinuousOn F (Icc 0 1) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).continuousOn.smul hcont
  have hFderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (F' t) t := by
    have houter : AnalyticAt ℂ h ((t : ℂ) * x) := by
      simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal] using
        hh _ (hmem ⟨ht.1.le, ht.2.le⟩)
    have hd := houter.differentiableAt.hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const x)
    have hreal : HasDerivAt (fun s : ℝ => h (s • x)) (deriv h (t • x) * x) t := by
      simpa only [Function.comp_def, id_eq, one_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.ofReal_eq_complex_ofReal] using hd.comp_ofReal
    have hw : HasDerivAt (fun s : ℝ => s ^ (α + 1)) ((α + 1) * t ^ α) t := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (ne_of_gt ht.1))
    convert hw.smul hreal using 1
    dsimp only [F']
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_mul]
    ring
  have hi₀ := intervalIntegrable_weightedRayPrimitive hα hstar hh.continuousOn hx
  have hi₁ := intervalIntegrable_weightedRayPrimitive
    (by linarith : -1 < α + 1) hstar hh.deriv.continuousOn hx
  have hint : IntervalIntegrable F' volume 0 1 :=
    (hi₀.const_mul ((α + 1 : ℝ) : ℂ)).add (hi₁.const_mul x)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hFcont hFderiv hint
  have hFTC' : ((α + 1 : ℝ) : ℂ) * weightedRayPrimitive α h x +
      x * weightedRayPrimitive (α + 1) (deriv h) x = h x := by
    simpa only [F', F, intervalIntegral.integral_add (hi₀.const_mul _) (hi₁.const_mul _),
      intervalIntegral.integral_const_mul, ← weightedRayPrimitive_def,
      Real.one_rpow, one_smul, Real.zero_rpow (by linarith : α + 1 ≠ 0), zero_smul,
      sub_zero] using hFTC
  rw [(hasDerivAt_weightedRayPrimitive hα hD hstar hh hx).deriv]
  exact (add_comm _ _).trans hFTC'

end MeasureTheory
