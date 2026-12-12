/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.GreenOperator
import all DLMF.WaveEquation.RadialHeat.Measure
import DLMF.WaveEquation.Helmholtz
import DLMF.Bessel.Elementary
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.FourierBessel
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Bessel eigenfunctions of the radial Green operator

The Green operator's nonzero eigenvalues are positive. Their continuous eigenfunctions solve
`u' = p/r`, `p' = -λ r u`, with zero flux at `0` and zero value at `1`. The Wronskian of two
regular solutions is constant and vanishes at the origin. Ordinary uniqueness away from the
origin therefore identifies each eigenfunction with a scalar multiple of `J₀(√λ r)`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric DLMF.Bessel
open scoped Real Topology BoundedContinuousFunction InnerProductSpace ComplexConjugate ContDiff

namespace DLMF.WaveEquation

local instance : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure

/-- Continuous radial profiles agreeing in the interior agree on the closed interval. -/
private theorem eqOn_radialInterval_of_eqOn_interior {u v : ℝ → ℂ}
    (hu : ContinuousOn u RadialInterval) (hv : ContinuousOn v RadialInterval)
    (he : EqOn u v (Ioo 0 1)) : EqOn u v RadialInterval := by
  refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ hu hv
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => he hx

/-- A regular radial eigenmode on the unit interval with eigenvalue `lam`, profile `u` and flux `p
= r u′` in the interior. -/
private structure IsRegularRadialMode (lam : ℝ) (u p : ℝ → ℂ) : Prop where
  /-- The radial profile extends continuously to both endpoints. -/
  continuousOn_value : ContinuousOn u RadialInterval
  /-- The radial flux extends continuously to both endpoints. -/
  continuousOn_flux : ContinuousOn p RadialInterval
  /-- Regularity at the center forces the flux to vanish there. -/
  flux_zero : p 0 = 0
  /-- Inside the disk the flux is the radius times the radial derivative. -/
  deriv_value : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u ((r : ℂ)⁻¹ * p r) r
  /-- The radial flux equation is `p′(r) = -λ r u(r)` for `0 < r < 1`. -/
  deriv_flux : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (-(lam : ℂ) * (r : ℂ) * u r) r

/-- A regular radial mode satisfies the second-order radial equation away from the endpoints. -/
private theorem IsRegularRadialMode.deriv_deriv_value {lam : ℝ} {u p : ℝ → ℂ}
    (hu : IsRegularRadialMode lam u p) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t : ℝ => (t : ℂ)⁻¹ * p t)
      (-(r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * p r) - (lam : ℂ) * u r) r := by
  have hD := ((hasDerivAt_inv (x := r) hr.1.ne').ofReal_comp).mul (hu.deriv_flux r hr)
  convert hD using 1
  · funext t
    simp only [Pi.mul_apply, ofReal_inv]
  · have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    simp only [ofReal_neg, ofReal_pow, ofReal_inv]
    field_simp
    ring

/-- Multiplying the profile and flux by the same complex scalar preserves regularity. -/
private theorem IsRegularRadialMode.const_mul {lam : ℝ} {u p : ℝ → ℂ}
    (hu : IsRegularRadialMode lam u p) (c : ℂ) :
    IsRegularRadialMode lam (fun r => c * u r) (fun r => c * p r) := by
  refine ⟨continuousOn_const.mul hu.continuousOn_value,
    continuousOn_const.mul hu.continuousOn_flux, by simp only [hu.flux_zero, mul_zero], ?_, ?_⟩
  · intro r hr
    convert (hu.deriv_value r hr).const_mul c using 1
    ring
  · intro r hr
    convert (hu.deriv_flux r hr).const_mul c using 1
    ring

/-- Regular radial modes of the same eigenvalue have vanishing flux Wronskian. -/
private theorem regularRadialMode_wronskian_eq_zero {lam : ℝ} {u p v q : ℝ → ℂ}
    (hu : IsRegularRadialMode lam u p) (hv : IsRegularRadialMode lam v q) :
    ∀ r ∈ RadialInterval, u r * q r - p r * v r = 0 := by
  let W (r : ℝ) := u r * q r - p r * v r
  have hD (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt W 0 r := by
    convert (((hu.deriv_value r hr).mul (hv.deriv_flux r hr)).sub
      ((hu.deriv_flux r hr).mul (hv.deriv_value r hr))) using 1
    ring
  have hW : ContinuousOn W RadialInterval :=
    (hu.continuousOn_value.mul hv.continuousOn_flux).sub
      (hu.continuousOn_flux.mul hv.continuousOn_value)
  have he : EqOn W (fun _ => W (1 / 2)) (Ioo 0 1) := fun r hr =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hD r hr).deriv) hr (by norm_num)
  have he' := eqOn_radialInterval_of_eqOn_interior hW continuousOn_const he
  have h₀ : W 0 = 0 := by simp only [W, hu.flux_zero, hv.flux_zero, mul_zero, zero_mul, sub_self]
  intro r hr
  have hbase := he' (show (0 : ℝ) ∈ RadialInterval from ⟨le_rfl, zero_le_one⟩)
  exact (he' hr).trans (hbase.symm.trans h₀)

/-- A nonzero continuous radial profile is nonzero at some interior radius. -/
private theorem exists_pos_lt_one_of_continuousOn_ne_zero {v : ℝ → ℂ}
    (hC : ContinuousOn v RadialInterval) (h₀ : v 0 ≠ 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, v r ≠ 0 := by
  by_contra! h
  have he : EqOn v 0 (Ioo 0 1) := fun x hx => h x hx
  exact h₀ (eqOn_radialInterval_of_eqOn_interior hC continuousOn_const he ⟨le_rfl, zero_le_one⟩)

/-- The vanishing Wronskian makes regular radial eigenmodes proportional when the reference mode
is nonzero. -/
private theorem regularRadialMode_proportional {lam : ℝ} {u p v q : ℝ → ℂ}
    (hu : IsRegularRadialMode lam u p) (hv : IsRegularRadialMode lam v q) (h₀ : v 0 ≠ 0) :
    ∃ c : ℂ, EqOn u (fun r => c * v r) RadialInterval := by
  obtain ⟨r, hr, hvr⟩ := exists_pos_lt_one_of_continuousOn_ne_zero hv.continuousOn_value h₀
  let c := u r / v r
  have he : u r = c * v r := (div_mul_cancel₀ _ hvr).symm
  have hW := regularRadialMode_wronskian_eq_zero hu hv r (Ioo_subset_Icc_self hr)
  have hp : p r = c * q r := by
    rw [show c * q r = (u r * q r) / v r by dsimp only [c]; ring,
      eq_div_iff hvr]
    exact (sub_eq_zero.mp hW).symm
  have hi : ContinuousOn (fun t : ℝ => -(t : ℂ)⁻¹) (Ioo 0 1) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      (continuousAt_inv₀ (ofReal_ne_zero.mpr ht.1.ne')).comp continuous_ofReal.continuousAt |>.neg
  have hode {x f : ℝ → ℂ} (hx : IsRegularRadialMode lam x f) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt x ((t : ℂ)⁻¹ * f t) t ∧
        HasDerivAt (fun s : ℝ => (s : ℂ)⁻¹ * f s)
          (-(t : ℂ)⁻¹ • ((t : ℂ)⁻¹ * f t) + -(lam : ℂ) • x t) t :=
    ⟨hx.deriv_value t ht, by
      simpa only [smul_eq_mul, neg_mul, sub_eq_add_neg] using hx.deriv_deriv_value ht⟩
  have hder : (r : ℂ)⁻¹ * p r = (r : ℂ)⁻¹ * (c * q r) := by rw [hp]
  obtain ⟨h, _⟩ := ODE.eqOn_of_linear_ode isOpen_Ioo ordConnected_Ioo hr hi continuousOn_const
    (hode hu) (hode (hv.const_mul c)) he hder
  exact ⟨c, eqOn_radialInterval_of_eqOn_interior hu.continuousOn_value
    (continuousOn_const.mul hv.continuousOn_value) h⟩

/-- The order-zero Bessel function is entire. -/
private theorem differentiable_besselJ_zero : Differentiable ℂ (besselJ 0) := by
  intro z
  simpa only [Int.cast_zero] using
    (Complex.analyticOnNhd_besselJ_int (0 : ℤ) z (mem_univ z)).differentiableAt

/-- The order-zero Bessel profile `J₀(kr)` at real radius `r`. -/
private def radialBesselFun (k : ℝ) (r : ℝ) : ℂ := besselJ 0 (k * r : ℝ)

/-- The order-zero Bessel profile is smooth in the real radius. -/
private theorem radialBesselFun_contDiff (k : ℝ) : ContDiff ℝ ∞ (radialBesselFun k) :=
  ((differentiable_besselJ_zero.contDiff : ContDiff ℂ ∞ (besselJ 0)).restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))

/-- The Bessel profile has unit value at the center. -/
private theorem radialBesselFun_zero (k : ℝ) : radialBesselFun k 0 = 1 := by
  simp only [radialBesselFun, mul_zero, ofReal_zero, besselJ_zero_zero]

/-- At time zero the heat-mode derivative is the initial Bessel profile times `-k²`. -/
private theorem deriv_heatMode_time_zero (k r : ℝ) :
    deriv (fun t : ℝ => heatMode k r t) 0 = -(k : ℂ) ^ 2 * radialBesselFun k r := by
  have h := (((hasDerivAt_id (0 : ℂ)).const_mul (-(k : ℂ) ^ 2)).cexp).comp_ofReal
  have h' := h.const_mul (radialBesselFun k r)
  simpa [heatMode, radialBesselFun, mul_comm, mul_assoc] using h'.deriv

/-- The Bessel profile and its radial flux form a regular eigenmode of eigenvalue `k²`. -/
private theorem radialBesselFun_isRegular (k : ℝ) :
    IsRegularRadialMode (k ^ 2) (radialBesselFun k)
      (fun t : ℝ => (t : ℂ) * deriv (radialBesselFun k) t) := by
  let v := radialBesselFun k
  have hC := radialBesselFun_contDiff k
  have hD : Differentiable ℝ v := hC.differentiable (by simp)
  have hdD : Differentiable ℝ (deriv v) :=
    (hC.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).differentiable_deriv_two
  refine ⟨hD.continuous.continuousOn,
    (continuous_ofReal.mul hdD.continuous).continuousOn, by simp, ?_, ?_⟩
  · intro r hr
    change HasDerivAt v ((r : ℂ)⁻¹ * ((r : ℂ) * deriv v r)) r
    rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hr.1.ne'), one_mul]
    exact (hD r).hasDerivAt
  · intro r hr
    have he := heatMode_pde k 0 hr.1.ne'
    have hv : (fun s : ℝ => heatMode k s 0) = v := by funext s; simp [heatMode, v, radialBesselFun]
    rw [hv, deriv_heatMode_time_zero, iteratedDeriv_succ, iteratedDeriv_one] at he
    have h := ((hasDerivAt_id r).ofReal_comp).mul ((hdD r).hasDerivAt)
    apply h.congr_deriv
    simp only [id, ofReal_one, one_mul, ofReal_pow]
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    field_simp [hr'] at he
    linear_combination he

/-- A continuous representative of the radial data gives the derivative of its weighted primitive.
-/
private theorem radialPrimitive_hasDerivAt_of_ae {f : RadialL2} {u : ℝ → ℂ}
    (hu : ContinuousOn u RadialInterval) (hae : f =ᵐ[radialVolume] u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radialPrimitive f) ((r : ℂ) * u r) r := by
  have he (s : ℝ) (hs : s ∈ RadialInterval) :
      radialPrimitive f s = ∫ x in (0 : ℝ)..s, (x : ℂ) * u x := by
    rw [radialPrimitive, integral_congr_ae (ae_restrict_of_ae hae),
      integral_Ioc_radialVolume_eq_interval u hs]
  have hC : ContinuousOn (fun x : ℝ => (x : ℂ) * u x) RadialInterval :=
    continuous_ofReal.continuousOn.mul hu
  have hI : IntervalIntegrable (fun x : ℝ => (x : ℂ) * u x) volume 0 r :=
    (hC.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hr))).intervalIntegrable
  have hCo := hC.mono Ioo_subset_Icc_self
  have hm := hCo.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo r hr
  apply (intervalIntegral.integral_hasDerivAt_right hI hm
    (hCo.continuousAt (Ioo_mem_nhds hr.1 hr.2))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  exact he s (Ioo_subset_Icc_self hs)

/-- The Green potential divided by the eigenvalue, giving a pointwise radial profile. -/
private def radialGreenEigenFun (a : ℝ) (f : RadialL2) (r : ℝ) : ℂ :=
  (a : ℂ)⁻¹ * radialGreenFun f r

/-- The normalized Green potential represents the eigenvector almost everywhere. -/
private theorem radialGreenEigenFun_ae {f : RadialL2} {a : ℝ} (ha : 0 < a)
    (he : radialGreenOperator f = (a : ℂ) • f) :
    f =ᵐ[radialVolume] radialGreenEigenFun a f := by
  have h := radialGreenOperator_ae f
  rw [he] at h
  filter_upwards [h, Lp.coeFn_smul (a : ℂ) f] with r hr hs
  rw [hs] at hr
  change (a : ℂ) * f r = radialGreenFun f r at hr
  rw [radialGreenEigenFun, ← hr, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr ha.ne'), one_mul]

/-- The normalized Green potential and its flux form a regular mode for the reciprocal eigenvalue.
-/
private theorem radialGreenEigenFun_isRegular {f : RadialL2} {a : ℝ} (ha : 0 < a)
    (he : radialGreenOperator f = (a : ℂ) • f) :
    IsRegularRadialMode a⁻¹ (radialGreenEigenFun a f)
      (fun r => -(a : ℂ)⁻¹ * radialPrimitive f r) := by
  have hC : ContinuousOn (radialGreenEigenFun a f) RadialInterval :=
    continuousOn_const.mul (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (radialGreenFun_absoluteContinuous f).continuousOn)
  refine ⟨hC, continuousOn_const.mul (by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (radialPrimitive_absoluteContinuous f).continuousOn), by simp [radialPrimitive], ?_, ?_⟩
  · intro r hr
    apply ((hasDerivAt_radialGreenFun f hr).const_mul ((a : ℂ)⁻¹)).congr_deriv
    simp only [radialFlux, Complex.real_smul, ofReal_inv]
    ring
  · intro r hr
    have h := radialPrimitive_hasDerivAt_of_ae hC (radialGreenEigenFun_ae ha he) hr
    simpa only [ofReal_inv, mul_assoc] using h.const_mul (-(a : ℂ)⁻¹)

/-- The Bessel profile restricted to the compact radial interval as a bounded continuous function.
-/
private def radialBesselBcf (k : ℝ) : RadialInterval →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => radialBesselFun k x, (radialBesselFun_contDiff k).continuous.comp
      continuous_subtype_val⟩

/-- The square-integrable radial class of the order-zero Bessel profile. -/
private def radialBesselMode (k : ℝ) : RadialL2 := radialEmbed (radialBesselBcf k)

/-- The radial Bessel class agrees almost everywhere with the pointwise Bessel function. -/
private theorem radialBesselMode_ae (k : ℝ) :
    radialBesselMode k =ᵐ[radialVolume] radialBesselFun k := by
  filter_upwards [radialEmbed_ae (radialBesselBcf k), ae_radialVolume_mem_Icc] with r h hr
  exact h.trans (congrArg (radialBesselBcf k) (projIcc_of_mem zero_le_one hr))

/-- Every nonzero Green eigenvector under the spectral hypotheses is a multiple of a Bessel mode.
-/
private theorem radialGreenOperator_eigen_eq_smul_mode (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {f : RadialL2} (hf : f ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (he : radialGreenOperator f = z • f) :
    ∃ n : ℕ, ∃ c : ℂ, f = c • radialBesselMode (j n) := by
  obtain ⟨a, ha, rfl⟩ := radialGreenOperator_eigenvalue_pos hf hz he
  let k := Real.sqrt a⁻¹
  have hk : 0 < k := Real.sqrt_pos.mpr (inv_pos.mpr ha)
  have hksq : k ^ 2 = a⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ha.le)
  have hJ := radialBesselFun_isRegular k
  rw [hksq] at hJ
  obtain ⟨c, hc⟩ := regularRadialMode_proportional (radialGreenEigenFun_isRegular ha he) hJ
    (by rw [radialBesselFun_zero]; exact one_ne_zero)
  have hF := radialGreenEigenFun_ae ha he
  have hEq : f =ᵐ[radialVolume] fun r => c * radialBesselFun k r := by
    filter_upwards [hF, ae_radialVolume_mem_Icc] with r hr hmem
    exact hr.trans (hc hmem)
  have hc0 : c ≠ 0 := by
    intro h
    have heq : f =ᵐ[radialVolume] (0 : ℝ → ℂ) := hEq.mono fun r hr => by
      simpa only [h, zero_mul, Pi.zero_apply] using hr
    exact hf (Lp.ext (heq.trans (Lp.coeFn_zero ℂ 2 radialVolume).symm))
  have hC1 := hc (show (1 : ℝ) ∈ RadialInterval from ⟨zero_le_one, le_rfl⟩)
  change radialGreenEigenFun a f 1 = c * radialBesselFun k 1 at hC1
  have hJ1 : radialBesselFun k 1 = 0 := (mul_eq_zero.mp (show c * radialBesselFun k 1 = 0 by
    rw [← hC1]
    simp [radialGreenEigenFun, radialGreenFun])).resolve_left hc0
  have hkzero : besselJ 0 k = 0 := by
    simpa only [radialBesselFun, mul_one] using hJ1
  obtain ⟨n, hn⟩ := (hj.2.2.2 k).mp ⟨hk, hkzero⟩
  refine ⟨n, c, Lp.ext ?_⟩
  filter_upwards [hEq, radialBesselMode_ae (j n), Lp.coeFn_smul c (radialBesselMode (j n))]
    with r hr hn' hs
  rw [hs]
  change f r = c * radialBesselMode (j n) r
  rw [hn', hn]
  exact hr

end DLMF.WaveEquation
