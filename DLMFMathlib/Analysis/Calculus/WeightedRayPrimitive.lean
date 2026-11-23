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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs
import DLMFMathlib.Analysis.Analytic.ScalarComplexification
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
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
TauCeti's `contDiffOn_integral_smul_of_contDiffOn` gives real regularity with an
integrable weight over the compact unit segment;
`hasFDerivAt_integral_smul_of_contDiffOn` gives its real first derivative.
For continuous real data, absolute-power rescaling and Mathlib's real fundamental
theorem of calculus give the Euler identity and the additional derivative off zero.
The converse Euler identity holds for Banach-valued data over normed real algebras.
Complexifying real analytic data with pinned TauCeti gives real analytic weighted
primitives, using the same compact-parameter analytic integral theorem.
The Euler identities for weights zero and one also differentiate the linear segment kernel
twice, recovering its negative analytic integrand including at the base point.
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

/-- The weighted unit-segment primitive rescales to the endpoint integral with absolute power.
The equality respects the totalized integral for every exponent and both endpoint signs. -/
theorem mul_abs_rpow_smul_weightedRayPrimitive (α : ℝ) (h : ℝ → F) (x : ℝ) :
    (x * |x| ^ α) • weightedRayPrimitive α h x =
      ∫ u : ℝ in 0..x, |u| ^ α • h u := by
  have he : (∫ t : ℝ in 0..1, |x * t| ^ α • h (x * t)) =
      |x| ^ α • weightedRayPrimitive α h x := by
    rw [weightedRayPrimitive, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht : t ∈ Icc (0 : ℝ) 1).1
    dsimp only
    rw [abs_mul, abs_of_nonneg ht0, Real.mul_rpow (abs_nonneg x) ht0,
      smul_smul, smul_eq_mul, mul_comm x t]
  simpa only [mul_zero, mul_one, ← smul_smul, he] using
    (intervalIntegral.smul_integral_comp_mul_left (fun u : ℝ => |u| ^ α • h u) x
      (a := 0) (b := 1))


/-- Real continuously differentiable data may be differentiated under the weighted integral.
The derivative increases the kernel exponent by one. -/
theorem hasDerivAt_weightedRayPrimitive_of_contDiffOn
    {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : ContDiffOn ℝ 1 h D) {x : ℝ} (hx : x ∈ D) :
    HasDerivAt (weightedRayPrimitive α h) (weightedRayPrimitive (α + 1) (deriv h) x) x := by
  let μ : Measure (Icc (0 : ℝ) 1) := volume.comap Subtype.val
  have hg : Integrable (fun t : Icc (0 : ℝ) 1 => (t : ℝ) ^ α) μ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ α) (Icc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1) enorm_ne_top).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
    simpa only [μ, Function.comp_def] using
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hi
  let W := (fun p : ℝ × ℝ => p.2 * p.1) ⁻¹' D
  have hW : IsOpen W := hD.preimage (continuous_snd.mul continuous_fst)
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => h (p.2 * p.1)) W :=
    hh.comp (contDiff_snd.mul contDiff_fst).contDiffOn (fun _ hx => hx)
  have hUW : ∀ x ∈ D, ∀ t : Icc (0 : ℝ) 1, (x, (t : ℝ)) ∈ W := by
    intro x hx t
    simpa only [W, mem_preimage, smul_zero, zero_add, smul_eq_mul, mul_zero] using
      hstar hx (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  have hpart (t : Icc (0 : ℝ) 1) : deriv (fun u : ℝ => h ((t : ℝ) * u)) x =
      (t : ℝ) • deriv h ((t : ℝ) * x) := by
    have htx : (t : ℝ) * x ∈ D := hUW x hx t
    have hhx := ((hh _ htx).contDiffAt (hD.mem_nhds htx)).differentiableAt one_ne_zero
    have hd := hhx.hasDerivAt.scomp x ((hasDerivAt_id x).const_mul (t : ℝ))
    simpa only [Function.comp_def, id_eq, mul_one] using hd.deriv
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ)
    hg continuous_subtype_val hW hF (hUW x hx)
  have heq : (fun x => ∫ t : Icc (0 : ℝ) 1, (t : ℝ) ^ α • h ((t : ℝ) * x) ∂μ) =
      weightedRayPrimitive α h := by
    funext y
    have he := integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc
      (fun t : ℝ => t ^ α • h (t * y))
    rw [he, integral_Icc_eq_integral_Ioc, weightedRayPrimitive,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [smul_eq_mul]
  have hd := hfd.hasDerivAt
  dsimp only [Prod.fst, Prod.snd] at hd
  rw [heq] at hd
  have hcomm := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).symm
    (fun t : Icc (0 : ℝ) 1 => (t : ℝ) ^ α •
      fderiv ℝ (fun u : ℝ => h ((t : ℝ) * u)) x)
  have hcomm' : (∫ t : Icc (0 : ℝ) 1, (t : ℝ) ^ α •
      fderiv ℝ (fun u : ℝ => h ((t : ℝ) * u)) x ∂μ) 1 =
      ∫ t : Icc (0 : ℝ) 1, (t : ℝ) ^ α • ((t : ℝ) • deriv h ((t : ℝ) * x)) ∂μ := by
    simpa only [ContinuousLinearMap.toSpanSingletonCLE_symm_apply, smul_apply,
      fderiv_apply_one_eq_deriv, hpart] using hcomm.symm
  have hv : (∫ t : Icc (0 : ℝ) 1, (t : ℝ) ^ α •
      fderiv ℝ (fun u : ℝ => h ((t : ℝ) * u)) x ∂μ) 1 =
      weightedRayPrimitive (α + 1) (deriv h) x := by
    rw [hcomm']
    have he := integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc
      (fun t : ℝ => t ^ α • (t • deriv h (t * x)))
    rw [he, integral_Icc_eq_integral_Ioc, weightedRayPrimitive,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.rpow_add ht.1, Real.rpow_one, smul_smul]
    simp only [smul_eq_mul]
  rw [hv] at hd
  exact hd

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

-- Keep the completeness assumption in the public weighted-primitive API.
set_option linter.unusedSectionVars false in
/-- The weighted primitive preserves all real differentiability orders available
at the base point as well as away from it. Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem contDiffOn_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {n : ℕ∞} (hh : ContDiffOn ℝ n h D) :
    ContDiffOn ℝ n (weightedRayPrimitive α h) D := by
  let μ : Measure (Icc (0 : ℝ) 1) := volume.comap Subtype.val
  have hg : Integrable (fun t : Icc (0 : ℝ) 1 => (t : ℝ) ^ α) μ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ α) (Icc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1) enorm_ne_top).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
    simpa only [μ, Function.comp_def] using
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hi
  let W := (fun p : ℝ × ℝ => p.2 * p.1) ⁻¹' D
  have hW : IsOpen W := hD.preimage (continuous_snd.mul continuous_fst)
  have hF : ContDiffOn ℝ n (fun p : ℝ × ℝ => h (p.2 * p.1)) W :=
    hh.comp (contDiff_snd.mul contDiff_fst).contDiffOn (fun _ hx => hx)
  have hUW : ∀ x ∈ D, ∀ t : Icc (0 : ℝ) 1, (x, (t : ℝ)) ∈ W := by
    intro x hx t
    simpa only [W, mem_preimage, smul_zero, zero_add, smul_eq_mul, mul_zero] using
      hstar hx (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  have ht := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
    hg continuous_subtype_val hW hF hUW
  apply ht.congr
  intro x _
  dsimp only [μ, Prod.fst, Prod.snd]
  have he : (∫ t : Icc (0 : ℝ) 1, (t : ℝ) ^ α • h ((t : ℝ) * x) ∂μ) =
      ∫ t in Icc (0 : ℝ) 1, t ^ α • h (t * x) := by
    exact integral_subtype_comap measurableSet_Icc (fun t : ℝ => t ^ α • h (t * x))
  rw [he, integral_Icc_eq_integral_Ioc, weightedRayPrimitive,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [smul_eq_mul]

-- Keep the completeness assumption in the public weighted-primitive API.
set_option linter.unusedSectionVars false in
/-- Every available derivative is the weighted integral with exponent `alpha+k`.
Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem iteratedDeriv_weightedRayPrimitive {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {n : ℕ∞} (hh : ContDiffOn ℝ n h D) {k : ℕ} (hk : (k : ℕ∞) ≤ n)
    {x : ℝ} (hx : x ∈ D) :
    iteratedDeriv k (weightedRayPrimitive α h) x =
      ∫ t : ℝ in 0..1, t ^ (α + k) • iteratedDeriv k h (t * x) := by
  have hformula : ∀ j : ℕ, (j : ℕ∞) ≤ n →
      EqOn (iteratedDeriv j (weightedRayPrimitive α h))
        (weightedRayPrimitive (α + j) (iteratedDeriv j h)) D := by
    intro j
    induction j with
    | zero =>
      intro hj y hy
      simp only [iteratedDeriv_zero, Nat.cast_zero, add_zero]
    | succ j ih =>
      intro hj y hy
      have hj' : (j : ℕ∞) ≤ n := (by exact_mod_cast Nat.le_succ j : (j : ℕ∞) ≤ (j + 1 : ℕ)).trans hj
      have he : iteratedDeriv j (weightedRayPrimitive α h) =ᶠ[𝓝 y]
          weightedRayPrimitive (α + j) (iteratedDeriv j h) :=
        Filter.eventually_of_mem (hD.mem_nhds hy) fun z hz => ih hj' hz
      have hnat : ContDiffOn ℝ (j + 1 : ℕ) h D := hh.of_le (by exact_mod_cast hj)
      have hwithin :=
        (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hD.uniqueDiffOn).mp hnat
      have hC1 : ContDiffOn ℝ 1 (iteratedDeriv j h) D :=
        hwithin.2.congr (iteratedDerivWithin_of_isOpen hD).symm
      rw [iteratedDeriv_succ, he.deriv_eq,
        (hasDerivAt_weightedRayPrimitive_of_contDiffOn
          (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < α + j)
          hD hstar hC1 hy).deriv]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc, iteratedDeriv_succ]
  simpa only [weightedRayPrimitive, smul_eq_mul] using hformula k hk hx

/-- Continuous data give the endpoint derivative of the weighted primitive away from zero.
Rescaling by the absolute power covers both signs of the endpoint. -/
theorem hasDerivAt_weightedRayPrimitive_of_continuousOn {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : ContinuousOn h D) {x : ℝ} (hx : x ∈ D) (hxzero : x ≠ 0) :
    HasDerivAt (weightedRayPrimitive α h)
      (x⁻¹ • (h x - (α + 1) • weightedRayPrimitive α h x)) x := by
  let f : ℝ → F := fun u => |u| ^ α • h u
  have hkernel : ∀ t ∈ uIcc (0 : ℝ) 1,
      |x| ^ α • (t ^ α • h (t • x)) = f (x * t) := by
    intro t ht
    have ht0 : 0 ≤ t := (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht : t ∈ Icc 0 1).1
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg ht0, Real.mul_rpow (abs_nonneg x) ht0, smul_smul]
    simp only [smul_eq_mul, mul_comm x t]
  have hi' : IntervalIntegrable (fun t => f (x * t)) volume 0 1 := by
    rw [← intervalIntegrable_congr (fun t ht => hkernel t (uIoc_subset_uIcc ht))]
    exact (intervalIntegrable_weightedRayPrimitive hα hstar hh hx).smul (|x| ^ α)
  have hi : IntervalIntegrable f volume 0 x := by
    apply (IntervalIntegrable.comp_mul_left_iff (f := f) (a := 0) (b := x) hxzero).mp
    simpa only [zero_div, div_self hxzero] using hi'
  have hS : IsOpen (D \ {0}) := hD.sdiff isClosed_singleton
  have hxc : x ∈ D \ {0} := ⟨hx, hxzero⟩
  have hfc : ContinuousOn f (D \ {0}) := by
    intro u hu
    have hu0 : u ≠ 0 := hu.2
    exact ((continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hu0))).smul
      (hh.continuousAt (hD.mem_nhds hu.1))).continuousWithinAt
  have hdH := intervalIntegral.integral_hasDerivAt_right hi
    (hfc.stronglyMeasurableAtFilter hS x hxc) (hfc.continuousAt (hS.mem_nhds hxc))
  have hpow : |x| ^ α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hxzero) α).ne'
  have hc : x * |x| ^ α ≠ 0 := mul_ne_zero hxzero hpow
  have hcder : HasDerivAt (fun u : ℝ => u * |u| ^ α) ((α + 1) * |x| ^ α) x := by
    have hp : |x| ^ (α - 1) * |x| = |x| ^ α := by
      rw [← Real.rpow_add_one (abs_ne_zero.mpr hxzero)]
      congr 1
      ring
    convert (hasDerivAt_id x).mul
      ((hasDerivAt_abs hxzero).rpow_const (p := α) (Or.inl (abs_ne_zero.mpr hxzero))) using 1
    · rfl
    · calc
        (α + 1) * |x| ^ α = |x| ^ α + α * (|x| ^ (α - 1) * |x|) := by rw [hp]; ring
        _ = 1 * |x| ^ α + x * ((SignType.sign x : ℝ) * α * |x| ^ (α - 1)) := by
          rw [← self_mul_sign x]
          ring
  have hd := (hcder.inv hc).smul hdH
  have heq : (fun u => (u * |u| ^ α)⁻¹ • ∫ t in 0..u, f t) =ᶠ[𝓝 x]
      weightedRayPrimitive α h := by
    filter_upwards [eventually_ne_nhds hxzero] with u hu
    rw [← mul_abs_rpow_smul_weightedRayPrimitive α h u, inv_smul_smul₀
      (mul_ne_zero hu (Real.rpow_pos_of_pos (abs_pos.mpr hu) α).ne')]
  have hv : (-( (α + 1) * |x| ^ α) / (x * |x| ^ α) ^ 2) • (∫ t in 0..x, f t) +
      (x * |x| ^ α)⁻¹ • f x =
      x⁻¹ • (h x - (α + 1) • weightedRayPrimitive α h x) := by
    dsimp only [f]
    rw [← mul_abs_rpow_smul_weightedRayPrimitive α h x]
    simp only [smul_sub, smul_smul]
    have hcoeff : (-( (α + 1) * |x| ^ α) / (x * |x| ^ α) ^ 2) * (x * |x| ^ α) =
        -(x⁻¹ * (α + 1)) := by field_simp
    have hcoeff' : (x * |x| ^ α)⁻¹ * |x| ^ α = x⁻¹ := by field_simp
    rw [hcoeff, hcoeff']
    module
  simp only [Pi.inv_apply] at hd
  rw [add_comm, hv] at hd
  exact hd.congr_of_eventuallyEq heq.symm


/-- The Euler differential identity for continuous data, off the base point.
At exponent `-1/2` it is `2xI'+I=2h`. Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem weightedRayPrimitive_differential_equation {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : ContinuousOn h D) {x : ℝ} (hx : x ∈ D) (hxzero : x ≠ 0) :
    x • deriv (weightedRayPrimitive α h) x +
      (α + 1) • weightedRayPrimitive α h x = h x := by
  rw [(hasDerivAt_weightedRayPrimitive_of_continuousOn hα hD hstar hh hx hxzero).deriv,
    smul_smul, mul_inv_cancel₀ hxzero, one_smul]
  module

/-- Away from the base point the primitive has one extra derivative, including
the case of merely continuous input data. Olver, Chapter 11, Lemma 7.1, p. 410. -/
theorem contDiffOn_weightedRayPrimitive_succ {α : ℝ} (hα : -1 < α)
    {h : ℝ → F} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {n : ℕ} (hh : ContDiffOn ℝ n h D) :
    ContDiffOn ℝ (n + 1) (weightedRayPrimitive α h) (D \ {0}) := by
  have hS : IsOpen (D \ {0}) := hD.sdiff isClosed_singleton
  have hder (x : ℝ) (hx : x ∈ D \ {0}) :=
    hasDerivAt_weightedRayPrimitive_of_continuousOn hα hD hstar hh.continuousOn hx.1 hx.2
  have hformula : ContDiffOn ℝ n
      (fun x => x⁻¹ • (h x - (α + 1) • weightedRayPrimitive α h x)) (D \ {0}) :=
    ((contDiffOn_id : ContDiffOn ℝ n (fun x : ℝ => x) (D \ {0})).inv
      (fun _ hx => hx.2)).smul
      ((hh.mono sdiff_subset).sub
        (ContDiffOn.const_smul (α + 1)
          ((contDiffOn_weightedRayPrimitive hα hD hstar hh).mono sdiff_subset)))
  refine (contDiffOn_succ_iff_deriv_of_isOpen hS).mpr ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (hder x hx).differentiableAt.differentiableWithinAt
  · simp
  · exact hformula.congr (fun x hx => (hder x hx).deriv)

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

/-- A continuous solution of the nonsingular Euler relation on a star-shaped domain
is its weighted radial primitive. The positive Euler coefficient excludes a free
singular homogeneous term at the center. -/
theorem eq_weightedRayPrimitive_of_euler_equation
    {K F : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace K F]
    [IsScalarTower ℝ K F] [CompleteSpace F] {α : ℝ} (hα : -1 < α)
    {b H : K → F} {D : Set K} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hb : DifferentiableOn K b D) (hH : ContinuousOn H D)
    (heuler : ∀ z ∈ D, z • deriv b z + (α + 1) • b z = H z)
    {z : K} (hz : z ∈ D) : b z = weightedRayPrimitive α H z := by
  have hαpos : 0 < α + 1 := by linarith
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ D := by
    simpa only [smul_zero, zero_add] using
      hstar hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hbd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => b (t • z)) (z • deriv b (t • z)) t := by
    have hd := (hb _ (hpath t ht)).differentiableAt (hD.mem_nhds (hpath t ht))
    have hc := (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const z)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, id_eq] using hc
  let P := fun t : ℝ => t ^ (α + 1) • b (t • z)
  have hcb : ContinuousOn (fun t : ℝ => b (t • z)) (Icc (0 : ℝ) 1) :=
    hb.continuousOn.comp (by fun_prop) (fun t ht => hpath t ht)
  have hcP : ContinuousOn P (Icc (0 : ℝ) 1) :=
    (Real.continuous_rpow_const hαpos.le).continuousOn.smul hcb
  have hdP (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt P (t ^ α • H (t • z)) t := by
    apply ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht.1.ne')).smul
      (hbd t ⟨ht.1.le, ht.2.le⟩)).congr_deriv
    have he := heuler (t • z) (hpath t ⟨ht.1.le, ht.2.le⟩)
    rw [← he, smul_add, smul_assoc, Real.rpow_add ht.1,
      Real.rpow_one, show α + 1 - 1 = α by ring]
    module
  have hi := intervalIntegrable_weightedRayPrimitive hα hstar hH hz
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hcP hdP hi
  simpa only [P, Real.one_rpow, one_smul, Real.zero_rpow hαpos.ne', zero_smul,
    sub_zero, weightedRayPrimitive] using hFTC.symm

/-- Complex-valued real analytic data give a real analytic weighted radial primitive
on an open star-shaped real domain, including the center. -/
theorem analyticOnNhd_weightedRayPrimitive_real {α : ℝ} (hα : -1 < α)
    {h : ℝ → ℂ} {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    (hh : AnalyticOnNhd ℝ h D) : AnalyticOnNhd ℝ (weightedRayPrimitive α h) D := by
  obtain ⟨V, hV, hVreal, H, hH, hHreal⟩ := hh.exists_complexification_ofReal hD
  intro x hx
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  let φ : ℝ → ℂ := fun t => ((projIcc 0 1 (by norm_num) t : ℝ) : ℂ)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc 0 1 (by norm_num) t).property, rfl⟩
  have hpath (z : ℝ) (hz : z ∈ D) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * z ∈ D := by
    simpa only [smul_eq_mul, mul_zero, zero_add] using
      hstar hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hjoint : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => H (p.2 * p.1)) ((x : ℂ), y) := by
    rintro y ⟨t, ht, rfl⟩
    have ha : AnalyticAt ℂ H ((t : ℂ) * x) := by
      rw [← Complex.ofReal_mul]
      exact hH _ ((hVreal _).mpr (hpath x hx t ht))
    exact ha.comp_of_eq (analyticAt_snd.mul analyticAt_fst) rfl
  have hweight : Integrable (fun t : ℝ => ((t ^ α : ℝ) : ℂ))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Complex.ofRealCLM.integrable_comp (intervalIntegral.intervalIntegrable_rpow' hα).1
  have han := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Ioc (0:ℝ) 1))
    hK hφ hφK hjoint hweight
  have har := han.restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
  apply har.congr
  filter_upwards [hD.mem_nhds hx] with z hz
  rw [weightedRayPrimitive, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  simp only [φ, projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ht',
    ← Complex.ofReal_mul, hHreal _ (hpath z hz t ht'),
    Complex.real_smul, smul_eq_mul]

end MeasureTheory

/-- The linear segment kernel differentiates to the negative first segment primitive
on an open set that is star-convex about zero. The identity includes the base point. -/
theorem Complex.hasDerivAt_sq_mul_integral_sub_one
    {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) {z : ℂ} (hz : z ∈ D) :
    HasDerivAt (fun z => z ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * z))
      (-z * ∫ s : ℝ in 0..1, f (s * z)) z := by
  let J₀ := weightedRayPrimitive 0 f
  let J₁ := weightedRayPrimitive 1 f
  let K := fun z : ℂ => z ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * z)
  have hJ₀ : AnalyticOnNhd ℂ J₀ D :=
    analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ)) hD hstar hf
  have hJ₁ : AnalyticOnNhd ℂ J₁ D :=
    analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (1 : ℝ)) hD hstar hf
  have hJ₀eq (z : ℂ) : J₀ z = ∫ s : ℝ in 0..1, f (s * z) := by
    simp only [J₀, weightedRayPrimitive, Real.rpow_zero, one_smul, Complex.real_smul]
  have hJ₁eq (z : ℂ) : J₁ z = ∫ s : ℝ in 0..1, (s : ℂ) * f (s * z) := by
    simp only [J₁, weightedRayPrimitive, Real.rpow_one, Complex.real_smul]
  have heq (z : ℂ) (hz : z ∈ D) : K z = z ^ 2 * (J₁ z - J₀ z) := by
    have hsegment (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (s : ℂ) * z ∈ D := by
      simpa only [Complex.real_smul, smul_zero, zero_add] using
        hstar hz (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hfc : ContinuousOn (fun s : ℝ => f (s * z)) (Icc 0 1) :=
      hf.continuousOn.comp (by fun_prop) (fun s hs => hsegment s hs)
    have hfi : IntervalIntegrable (fun s : ℝ => f (s * z)) volume 0 1 :=
      hfc.intervalIntegrable_of_Icc zero_le_one
    have hsi : IntervalIntegrable (fun s : ℝ => (s : ℂ) * f (s * z)) volume 0 1 :=
      ((Complex.continuous_ofReal.continuousOn).mul hfc).intervalIntegrable_of_Icc zero_le_one
    dsimp only [K]
    rw [hJ₀eq, hJ₁eq, ← intervalIntegral.integral_sub hsi hfi]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have he₀ (z : ℂ) (hz : z ∈ D) : z * deriv J₀ z + J₀ z = f z := by
    have h := weightedRayPrimitive_complex_differential_equation
      (by norm_num : -1 < (0 : ℝ)) hD hstar hf hz
    simpa only [ofReal_add, ofReal_zero, ofReal_one, zero_add, one_mul] using h
  have he₁ (z : ℂ) (hz : z ∈ D) : z * deriv J₁ z + 2 * J₁ z = f z := by
    have h := weightedRayPrimitive_complex_differential_equation
      (by norm_num : -1 < (1 : ℝ)) hD hstar hf hz
    norm_num only [ofReal_add, ofReal_one] at h
    exact h
  have hKd (z : ℂ) (hz : z ∈ D) : HasDerivAt K (-z * J₀ z) z := by
    have hd := ((hasDerivAt_id z).pow 2).mul
      ((hJ₁ z hz).differentiableAt.hasDerivAt.sub (hJ₀ z hz).differentiableAt.hasDerivAt)
    have hd' := hd.congr_of_eventuallyEq (by
      filter_upwards [hD.mem_nhds hz] with w hw
      exact heq w hw)
    apply hd'.congr_deriv
    simp only [id_eq, Pi.pow_apply, Pi.sub_apply, Nat.reduceSub, pow_one, mul_one]
    linear_combination z * he₁ z hz - z * he₀ z hz
  simpa only [hJ₀eq] using hKd z hz

/-- The linear segment integral of analytic data is analytic on its star-convex domain. -/
theorem Complex.analyticOnNhd_sq_mul_integral_sub_one
    {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    AnalyticOnNhd ℂ (fun z => z ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * z)) D :=
  by
    have hd : DifferentiableOn ℂ
        (fun z => z ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * z)) D := fun z hz =>
      (Complex.hasDerivAt_sq_mul_integral_sub_one hD hstar hf hz).differentiableAt
        |>.differentiableWithinAt
    exact hd.analyticOnNhd hD

/-- Two derivatives of the linear segment kernel recover the negative analytic integrand. -/
theorem Complex.deriv_deriv_sq_mul_integral_sub_one
    {D : Set ℂ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) {z : ℂ} (hz : z ∈ D) :
    deriv (deriv (fun z => z ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * z))) z = -f z := by
  let J := weightedRayPrimitive 0 f
  have hJ : AnalyticOnNhd ℂ J D :=
    analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ)) hD hstar hf
  have hJeq (w : ℂ) : J w = ∫ s : ℝ in 0..1, f (s * w) := by
    simp only [J, weightedRayPrimitive, Real.rpow_zero, one_smul, Complex.real_smul]
  have he : deriv (fun z => z ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * z)) =ᶠ[𝓝 z]
      (fun w => -w * J w) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    rw [hJeq]
    exact (Complex.hasDerivAt_sq_mul_integral_sub_one hD hstar hf hw).deriv
  have hEuler : z * deriv J z + J z = f z := by
    have h := weightedRayPrimitive_complex_differential_equation
      (by norm_num : -1 < (0 : ℝ)) hD hstar hf hz
    simpa only [ofReal_add, ofReal_zero, ofReal_one, zero_add, one_mul] using h
  have hd := (hasDerivAt_id z).neg.mul (hJ z hz).differentiableAt.hasDerivAt
  have hd' := hd.congr_deriv (show -1 * J z + -z * deriv J z = -f z by
    linear_combination -hEuler)
  exact (hd'.congr_of_eventuallyEq he).deriv
