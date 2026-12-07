/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral
import DLMFMathlib.Analysis.ODE.ComplexGreenEquation
import DLMFMathlib.Analysis.ODE.IntegralGronwall
import DLMFMathlib.Analysis.ODE.LinearODEContinuation
import DLMFMathlib.Analysis.ODE.Wronskian
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive

/-!
# Complex Liouville–Green solutions along progressive paths

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorems 11.1–12.1,
pp. 222–224, and the parameter scaling in §5. Branches of the fourth root,
the phase primitive and the error-control primitive are explicit. Path regularity
uses TauCeti's piecewise `C¹` API; variation is Mathlib's `eVariationOn`.
TauCeti's holomorphic-root theorem gives the amplitude branch. Its simply-connected
filled-hull criterion and contour primitive theorem give the normalized phase and
control primitives. The normalized value and derivative admit explicit progressive
kernel bounds controlled by the variation of the control primitive.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace Complex

/-- Analytic Liouville–Green branch data, Olver, Chapter 6, (2.01) and §11.
The amplitude is `f^(-1/4)`, the phase derivative is `sqrt f`, and the control
derivative is `f^(-1/4)(f^(-1/4))″-g/sqrt f`. -/
structure IsComplexLiouvilleGreenData
    (f g amplitude phase control : ℂ → ℂ) (D : Set ℂ) : Prop where
  /-- The leading equation coefficient is analytic. -/
  analytic_f : AnalyticOnNhd ℂ f D
  /-- The lower-order equation coefficient is analytic. -/
  analytic_g : AnalyticOnNhd ℂ g D
  /-- The chosen fourth-root amplitude is analytic. -/
  analytic_amplitude : AnalyticOnNhd ℂ amplitude D
  /-- The phase primitive is analytic. -/
  analytic_phase : AnalyticOnNhd ℂ phase D
  /-- The error-control primitive is analytic. -/
  analytic_control : AnalyticOnNhd ℂ control D
  /-- The amplitude is a branch of `f^(-1/4)`, excluding zeros of either factor. -/
  amplitude_fourth_mul : ∀ z ∈ D, amplitude z ^ 4 * f z = 1
  /-- The phase has the compatible square-root derivative. -/
  deriv_phase : ∀ z ∈ D, deriv phase z = (amplitude z ^ 2)⁻¹
  /-- The derivative of the error-control primitive. -/
  deriv_control : ∀ z ∈ D, deriv control z =
    amplitude z * deriv (deriv amplitude) z - g z * amplitude z ^ 2

/-- The analytic and normalization conditions defining the complex LG data,
Olver, Chapter 6, (2.01) and §11. -/
theorem isComplexLiouvilleGreenData_iff (f g amplitude phase control : ℂ → ℂ) (D : Set ℂ) :
    IsComplexLiouvilleGreenData f g amplitude phase control D ↔
      AnalyticOnNhd ℂ f D ∧ AnalyticOnNhd ℂ g D ∧ AnalyticOnNhd ℂ amplitude D ∧
      AnalyticOnNhd ℂ phase D ∧ AnalyticOnNhd ℂ control D ∧
      (∀ z ∈ D, amplitude z ^ 4 * f z = 1) ∧
      (∀ z ∈ D, deriv phase z = (amplitude z ^ 2)⁻¹) ∧
      ∀ z ∈ D, deriv control z =
        amplitude z * deriv (deriv amplitude) z - g z * amplitude z ^ 2 := by
  constructor
  · intro h
    exact ⟨h.analytic_f, h.analytic_g, h.analytic_amplitude, h.analytic_phase,
      h.analytic_control, h.amplitude_fourth_mul, h.deriv_phase, h.deriv_control⟩
  · rintro ⟨hf, hg, hA, hξ, hF, hroot, hphase, hcontrol⟩
    exact ⟨hf, hg, hA, hξ, hF, hroot, hphase, hcontrol⟩

/-- Olver, Chapter 6, §11: on a simply connected zero-free coefficient domain,
the branch amplitude and the two normalized primitives exist. -/
theorem exists_complexLiouvilleGreenData {D : Set ℂ} {f g : ℂ → ℂ} {b a₀ : ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hb : b ∈ D)
    (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (hfne : ∀ z ∈ D, f z ≠ 0) (ha₀ : a₀ ^ 4 * f b = 1) :
    ∃ amplitude phase control : ℂ → ℂ,
      IsComplexLiouvilleGreenData f g amplitude phase control D ∧
      amplitude b = a₀ ∧ phase b = 0 ∧ control b = 0 := by
  -- TauCeti supplies the holomorphic fourth root before fixing its normalization.
  obtain ⟨r, hr, hroot⟩ := TauCeti.exists_differentiableOn_pow_eq hsc hD hf.differentiableOn
    (by rintro ⟨z, hz, he⟩; exact hfne z hz he) (by decide : 4 ≠ 0)
  have hroot (z : ℂ) (hz : z ∈ D) : r z ^ 4 = f z := hroot hz
  have hrne (z : ℂ) (hz : z ∈ D) : r z ≠ 0 := by
    intro he
    have h := hroot z hz
    rw [he, zero_pow (by decide : 4 ≠ 0)] at h
    exact hfne z hz h.symm
  have hra : AnalyticOnNhd ℂ r D := hr.analyticOnNhd hD
  let A := fun z => a₀ * r b / r z
  have hA : AnalyticOnNhd ℂ A D := fun z hz => analyticAt_const.div (hra z hz) (hrne z hz)
  have hAroot (z : ℂ) (hz : z ∈ D) : A z ^ 4 * f z = 1 := by
    dsimp only [A]
    rw [div_pow, mul_pow, hroot b hb, hroot z hz]
    rw [div_mul_cancel₀ _ (hfne z hz)]
    exact ha₀
  have hAne (z : ℂ) (hz : z ∈ D) : A z ≠ 0 := by
    intro he
    have h := hAroot z hz
    rw [he, zero_pow (by decide : 4 ≠ 0), zero_mul] at h
    exact zero_ne_one h
  have hAb : A b = a₀ := by dsimp only [A]; field_simp [hrne b hb]
  -- TauCeti converts simple connectivity to the global primitive criterion.
  have hHull := hsc.filledHull_subset hD
  have hphaseKernel : AnalyticOnNhd ℂ (fun z => (A z ^ 2)⁻¹) D := fun z hz =>
    ((hA z hz).pow 2).inv (pow_ne_zero 2 (hAne z hz))
  obtain ⟨phase, hphase0, hphase⟩ :=
    (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
      hphaseKernel.differentiableOn).with_val_at b 0
  let C := fun z => A z * deriv (deriv A) z - g z * A z ^ 2
  have hC : AnalyticOnNhd ℂ C D := fun z hz =>
    ((hA z hz).mul (hA.deriv.deriv z hz)).sub ((hg z hz).mul ((hA z hz).pow 2))
  obtain ⟨control, hcontrol0, hcontrol⟩ :=
    (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull hC.differentiableOn).with_val_at b 0
  have hphaseD : DifferentiableOn ℂ phase D := fun z hz =>
    (hphase z hz).differentiableAt.differentiableWithinAt
  have hcontrolD : DifferentiableOn ℂ control D := fun z hz =>
    (hcontrol z hz).differentiableAt.differentiableWithinAt
  have hphasea : AnalyticOnNhd ℂ phase D := hphaseD.analyticOnNhd hD
  have hcontrola : AnalyticOnNhd ℂ control D := hcontrolD.analyticOnNhd hD
  exact ⟨A, phase, control, ⟨hf, hg, hA, hphasea, hcontrola, hAroot,
    fun z hz => (hphase z hz).deriv, fun z hz => (hcontrol z hz).deriv⟩,
    hAb, hphase0, hcontrol0⟩

/-- Integrating the two linear combinations of the normalized error system gives
its propagator formulas along a piecewise smooth path. -/
private theorem normalized_error_integral_identities {D : Set ℂ} (hD : IsOpen D)
    {x y Θ F : ℂ → ℂ} {d : ℂ} (hdn : d ≠ 0)
    (hx : AnalyticOnNhd ℂ x D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hx' : ∀ z ∈ D, HasDerivAt x (deriv Θ z * y z / d) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    {γ : ℝ → ℂ} {a t : ℝ} (hγt : TauCeti.IsPiecewiseC1On γ a t)
    (hγD : MapsTo γ (uIcc a t) D) :
    let H := fun s => exp (Θ (γ s) - Θ (γ t))
    let P := fun s => F (γ s) * deriv γ s
    (∫ s in a..t, H s * P s) = H a * y (γ a) - y (γ t) ∧
      (∫ s in a..t, (1 - H s) * P s) =
        d * x (γ a) + (1 - H a) * y (γ a) - d * x (γ t) := by
  intro H P
  have hfI : IntervalIntegrable P volume a t :=
    hγt.intervalIntegrable_deriv.continuousOn_mul (hF.comp hγt.continuousOn hγD)
  have hHc : ContinuousOn H (uIcc a t) :=
    ((hΘ.continuousOn.comp hγt.continuousOn hγD).sub continuousOn_const).cexp
  let B := fun z => d * x z + y z
  have hB : AnalyticOnNhd ℂ B D := (analyticOnNhd_const.mul hx).add hy
  have hB' (z : ℂ) (hz : z ∈ D) : HasDerivAt B (-F z) z := by
    convert (((hx' z hz).const_mul d).fun_add (hy' z hz)) using 1
    field_simp [hdn]
    ring
  obtain ⟨hb, hyb⟩ := integral_primitive_and_damped_eq hD hB hy hΘ hB' hy' hγt hγD
  change (∫ s in a..t, P s) = _ at hb
  change (∫ s in a..t, H s * P s) = _ at hyb
  refine ⟨hyb, ?_⟩
  simp_rw [sub_mul, one_mul]
  rw [intervalIntegral.integral_sub hfI (hfI.continuousOn_mul hHc)]
  dsimp only [B] at hb
  linear_combination hb - hyb

/-- The normalized error and derivative are controlled by the same progressive
exponential kernels, with the initial discrepancy appearing additively. -/
private theorem normalized_error_kernel_estimate {D : Set ℂ} (hD : IsOpen D)
    {x y Θ F : ℂ → ℂ} {d : ℂ} (hd : ‖d‖ = 2)
    (hx : AnalyticOnNhd ℂ x D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hx' : ∀ z ∈ D, HasDerivAt x (deriv Θ z * y z / d) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    max ‖x (γ t)‖ ‖y (γ t)‖ ≤
      ‖x (γ a)‖ + ‖y (γ a)‖ + ∫ s in a..t, ‖F (γ s) * deriv γ s‖ := by
  have hdn : d ≠ 0 := by intro h; simp [h] at hd
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hγt : TauCeti.IsPiecewiseC1On γ a t := hγ.mono (by rwa [uIcc_of_le hab])
  have hγD : MapsTo γ (uIcc a t) D := himage.mono_left hsub
  have hfI : IntervalIntegrable (fun s => F (γ s) * deriv γ s) volume a t :=
    hγt.intervalIntegrable_deriv.continuousOn_mul (hF.comp hγt.continuousOn hγD)
  let H := fun s => exp (Θ (γ s) - Θ (γ t))
  have hHc : ContinuousOn H (uIcc a t) :=
    ((hΘ.continuousOn.comp hγt.continuousOn hγD).sub continuousOn_const).cexp
  have hP (s : ℝ) (hs : s ∈ Icc a t) : ‖H s‖ ≤ 1 :=
    norm_progressive_propagator_le_one hprog (Icc_subset_Icc_right ht.2 hs) ht hs.2
  obtain ⟨h₂, h₃⟩ := normalized_error_integral_identities hD hdn hx hy hΘ hF hx' hy' hγt hγD
  change (∫ s in a..t, H s * (F (γ s) * deriv γ s)) = H a * y (γ a) - y (γ t) at h₂
  change (∫ s in a..t, (1 - H s) * (F (γ s) * deriv γ s)) =
    d * x (γ a) + (1 - H a) * y (γ a) - d * x (γ t) at h₃
  have hHdiff (s : ℝ) (hs : s ∈ Icc a t) : ‖1 - H s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hP s hs]
  have hyb : ‖y (γ t)‖ ≤ ‖y (γ a)‖ + ∫ s in a..t, ‖F (γ s) * deriv γ s‖ := calc
    ‖y (γ t)‖ = ‖H a * y (γ a) - ∫ s in a..t, H s * (F (γ s) * deriv γ s)‖ := by
      congr 1
      linear_combination h₂
    _ ≤ ‖H a * y (γ a)‖ + ‖∫ s in a..t, H s * (F (γ s) * deriv γ s)‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      have hinit := mul_le_mul_of_nonneg_right (hP a ⟨le_rfl, ht.1⟩) (norm_nonneg (y (γ a)))
      simpa only [one_mul] using add_le_add hinit
        (norm_intervalIntegral_mul_le ht.1 hHc hfI hP)
  have hxb : ‖d * x (γ t)‖ ≤ 2 * ‖x (γ a)‖ + 2 * ‖y (γ a)‖ +
      2 * ∫ s in a..t, ‖F (γ s) * deriv γ s‖ := calc
    ‖d * x (γ t)‖ =
        ‖d * x (γ a) + (1 - H a) * y (γ a) -
          ∫ s in a..t, (1 - H s) * (F (γ s) * deriv γ s)‖ := by
      congr 1
      linear_combination h₃
    _ ≤ ‖d * x (γ a)‖ + ‖(1 - H a) * y (γ a)‖ +
        ‖∫ s in a..t, (1 - H s) * (F (γ s) * deriv γ s)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_mul, hd, norm_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (hHdiff a ⟨le_rfl, ht.1⟩) (norm_nonneg _)))
        (norm_intervalIntegral_mul_le ht.1 (continuousOn_const.sub hHc) hfI hHdiff)
  rw [norm_mul, hd] at hxb
  exact max_le (by linarith) (by linarith [norm_nonneg (x (γ a))])

/-- The progressive bound with an arbitrary initial error, an additive residual of
size controlled by `K`, and an analytic variation control. -/
private theorem normalized_error_variation_estimate {D : Set ℂ} (hD : IsOpen D)
    {x y Θ F control : ℂ → ℂ} {d : ℂ} (hd : ‖d‖ = 2) {u : ℂ}
    (hx : AnalyticOnNhd ℂ x D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D) (hcontrol : AnalyticOnNhd ℂ control D)
    (hx' : ∀ z ∈ D, HasDerivAt x (deriv Θ z * y z / d) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    {K : ℝ} (hFbound : ∀ z ∈ D, ‖F z‖ ≤ ‖deriv control z‖ / ‖u‖ * (K + ‖x z‖))
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Icc a b)) :
    max ‖x (γ b)‖ ‖y (γ b)‖ ≤
      (‖x (γ a)‖ + ‖y (γ a)‖ + K) *
        Real.exp ((eVariationOn (control ∘ γ) (Icc a b)).toReal / ‖u‖) - K := by
  let k := fun t => ‖deriv control (γ t) * deriv γ t‖ / ‖u‖
  let Φ := fun t => K + max ‖x (γ t)‖ ‖y (γ t)‖
  have hc : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hΦc : ContinuousOn Φ (Icc a b) := continuousOn_const.add
    ((hx.continuousOn.comp hc himage).norm.sup (hy.continuousOn.comp hc himage).norm)
  have hcD : MapsTo γ (uIcc a b) D := uIcc_of_le hab ▸ himage
  have hk : IntervalIntegrable k volume a b :=
    ((hγ.intervalIntegrable_deriv.continuousOn_mul
      (hcontrol.deriv.continuousOn.comp hγ.continuousOn hcD)).norm).div_const ‖u‖
  have hkΦ := hk.mul_continuousOn (uIcc_of_le hab ▸ hΦc)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hΦc
  have hle (t : ℝ) (ht : t ∈ Icc a b) :
      Φ t ≤ ‖x (γ a)‖ + ‖y (γ a)‖ + K + ∫ s in a..t, k s * Φ s := by
    have H := normalized_error_kernel_estimate hD hd hx hy hΘ hF hx' hy' hab
      hγ himage hprog ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have hFi := (hγ.intervalIntegrable_deriv.continuousOn_mul
      (hF.comp hγ.continuousOn hcD)).norm.mono_set hsub
    have hm := intervalIntegral.integral_mono_on ht.1 hFi (hkΦ.mono_set hsub) (fun s hs => by
      have h := hFbound _ (himage (Icc_subset_Icc_right ht.2 hs))
      dsimp only [k, Φ]
      rw [norm_mul, norm_mul]
      calc
        ‖F (γ s)‖ * ‖deriv γ s‖ ≤
            (‖deriv control (γ s)‖ / ‖u‖ * (K + ‖x (γ s)‖)) * ‖deriv γ s‖ :=
          mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = (‖deriv control (γ s)‖ * ‖deriv γ s‖ / ‖u‖) * (K + ‖x (γ s)‖) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _)
    dsimp only [Φ, Function.comp_apply] at hm ⊢
    linarith
  have H := intervalIntegral.le_mul_exp_integral_of_integrable hab hk hkΦ
    (ae_of_all _ fun t => div_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun t ht => hC (mem_image_of_mem Φ ht)) hle ⟨hab, le_rfl⟩
  have hki : (∫ t in a..b, k t) =
      (eVariationOn (control ∘ γ) (Icc a b)).toReal / ‖u‖ := by
    rw [show k = _ from rfl, intervalIntegral.integral_div,
      integral_norm_deriv_mul_path_eq_variation hcontrol hab hγ hcD]
  rw [hki] at H
  dsimp only [Φ] at H
  linarith

/-- The nonzero reference factor in the normalized Liouville–Green equation. -/
private def liouvilleGreenReference (amplitude phase : ℂ → ℂ) (u c : ℂ) (z : ℂ) : ℂ :=
  amplitude z * exp (c * u * phase z)

private theorem IsComplexLiouvilleGreenData.amplitude_ne_zero
    {D : Set ℂ} {f g A phase control : ℂ → ℂ}
    (hd : IsComplexLiouvilleGreenData f g A phase control D) {z : ℂ} (hz : z ∈ D) :
    A z ≠ 0 := by
  intro h
  simpa [h] using hd.amplitude_fourth_mul z hz

private theorem analyticOnNhd_liouvilleGreenReference {D : Set ℂ}
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (u c : ℂ) : AnalyticOnNhd ℂ (liouvilleGreenReference A phase u c) D :=
  hd.analytic_amplitude.mul ((analyticOnNhd_const.mul hd.analytic_phase).cexp)

private theorem hasDerivAt_liouvilleGreenReference {D : Set ℂ}
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (u c : ℂ) {z : ℂ} (hz : z ∈ D) :
    HasDerivAt (liouvilleGreenReference A phase u c)
      ((deriv A z + c * u / A z) * exp (c * u * phase z)) z := by
  have E := ((hd.analytic_phase z hz).differentiableAt.hasDerivAt.const_mul (c * u)).cexp
  change HasDerivAt (fun w => A w * exp (c * u * phase w)) _ z
  convert ((hd.analytic_amplitude z hz).differentiableAt.hasDerivAt.fun_mul E) using 1
  rw [hd.deriv_phase z hz]
  field_simp [hd.amplitude_ne_zero hz]

private theorem deriv_deriv_liouvilleGreenReference {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (u c : ℂ) (hc : c ^ 2 = 1) {z : ℂ} (hz : z ∈ D) :
    deriv (deriv (liouvilleGreenReference A phase u c)) z =
      (u ^ 2 * f z + deriv (deriv A) z / A z) * liouvilleGreenReference A phase u c z := by
  have hAz := hd.amplitude_ne_zero hz
  have he : deriv (liouvilleGreenReference A phase u c) =ᶠ[𝓝 z]
      fun w => (deriv A w + c * u / A w) * exp (c * u * phase w) :=
    eventually_of_mem (hD.mem_nhds hz) fun w hw =>
      (hasDerivAt_liouvilleGreenReference hd u c hw).deriv
  have hA' := (hd.analytic_amplitude z hz).differentiableAt.hasDerivAt
  have hA'' := (hd.analytic_amplitude.deriv z hz).differentiableAt.hasDerivAt
  have hquot := (hasDerivAt_const z (c * u)).fun_div hA' hAz
  have hE := ((hd.analytic_phase z hz).differentiableAt.hasDerivAt.const_mul (c * u)).cexp
  rw [he.deriv_eq, ((hA''.fun_add hquot).fun_mul hE).deriv, hd.deriv_phase z hz,
    liouvilleGreenReference]
  have hf : f z = (A z ^ 4)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (pow_ne_zero 4 hAz)).2
    simpa only [mul_comm] using hd.amplitude_fourth_mul z hz
  rw [hf]
  field_simp [hAz]
  linear_combination u ^ 2 * hc

set_option maxHeartbeats 600000 in
/-- Expressing the error as a ratio to the reference factor gives the first-order
system for the error and the amplitude-weighted derivative. -/
private theorem hasDerivAt_weighted_liouvilleGreen_error {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hW : AnalyticOnNhd ℂ W D) {u c : ℂ} (hu : u ≠ 0) (hc : c ^ 2 = 1) (r : ℂ)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z) {z : ℂ} (hz : z ∈ D) :
    let x := fun z => W z / liouvilleGreenReference A phase u c z - r
    let Y := fun z => A z ^ 2 * deriv x z / u
    HasDerivAt Y
      (-(2 * c * u * deriv phase z) * Y z - deriv control z / u * (r + x z)) z := by
  intro x Y
  let U := liouvilleGreenReference A phase u c
  let E := fun z => exp (c * u * phase z)
  have hU := analyticOnNhd_liouvilleGreenReference hd u c
  have hn (w : ℂ) (hw : w ∈ D) : U w ≠ 0 :=
    mul_ne_zero (hd.amplitude_ne_zero hw) (exp_ne_zero _)
  let N := fun z => U z * deriv W z - deriv U z * W z
  have hY (w : ℂ) (hw : w ∈ D) : Y w = N w / (u * E w ^ 2) := by
    have H := (((hW w hw).differentiableAt.hasDerivAt.fun_div
      ((hU w hw).differentiableAt.hasDerivAt) (hn w hw)).sub_const r).deriv
    change deriv x w = (deriv W w * U w - W w * deriv U w) / U w ^ 2 at H
    dsimp only [Y]
    rw [H]
    change A w ^ 2 * _ / u = _
    dsimp only [N, E]
    have hAz := hd.amplitude_ne_zero hw
    have hEz := exp_ne_zero (c * u * phase w)
    have hUeq : U w = A w * exp (c * u * phase w) := rfl
    rw [hUeq]
    field_simp [hAz, hEz, hu]
  have hYeq : Y =ᶠ[𝓝 z] fun w => N w / (u * E w ^ 2) :=
    eventually_of_mem (hD.mem_nhds hz) hY
  have hN : HasDerivAt N (U z * deriv (deriv W) z - deriv (deriv U) z * W z) z := by
    convert (((hU z hz).differentiableAt.hasDerivAt.fun_mul
      ((hW.deriv z hz).differentiableAt.hasDerivAt)).fun_sub
      ((hU.deriv z hz).differentiableAt.hasDerivAt.fun_mul
        ((hW z hz).differentiableAt.hasDerivAt))) using 1; ring
  have hE := ((hd.analytic_phase z hz).differentiableAt.hasDerivAt.const_mul (c * u)).cexp
  apply hYeq.hasDerivAt_iff.mpr
  convert hN.fun_div ((hE.fun_pow 2).const_mul u) (mul_ne_zero hu (pow_ne_zero _ (exp_ne_zero _)))
    using 1
  dsimp only [E, N] at *
  have hD₂ : deriv (deriv U) z = (u ^ 2 * f z + deriv (deriv A) z / A z) * U z :=
    deriv_deriv_liouvilleGreenReference hD hd u c hc hz
  have hAz := hd.amplitude_ne_zero hz
  have hEz := exp_ne_zero (c * u * phase z)
  rw [hODE z hz, hD₂, hY z hz, hd.deriv_control z hz, hd.deriv_phase z hz]
  have hUeq : U z = A z * exp (c * u * phase z) := rfl
  have hxeq : x z = W z / U z - r := rfl
  rw [hxeq, hUeq]
  norm_num
  field_simp [hAz, hEz, hu]
  ring

/-- A global Liouville–Green solution normalized to any prescribed relative value
and first derivative at an interior reference point. -/
private theorem exists_liouvilleGreen_solution_with_relative_jet {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {b : ℂ} (hb : b ∈ D)
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (u c a₀ a₁ : ℂ) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W D ∧
      (∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z) ∧
      let x := fun z => W z / liouvilleGreenReference A phase u c z
      x b = a₀ ∧ deriv x b = a₁ := by
  let U := liouvilleGreenReference A phase u c
  have hU := analyticOnNhd_liouvilleGreenReference hd u c
  have hUb : U b ≠ 0 := mul_ne_zero (hd.amplitude_ne_zero hb) (exp_ne_zero _)
  have hQ : AnalyticOnNhd ℂ (fun z => u ^ 2 * f z + g z) D :=
    (analyticOnNhd_const.mul hd.analytic_f).add hd.analytic_g
  obtain ⟨W, hW, hode, h₀, h₁⟩ :=
    ODE.exists_analytic_solution_linear_ode hD hsc
      (analyticOnNhd_const (v := (0 : ℂ))) hQ hb
      (U b * a₀) (deriv U b * a₀ + U b * a₁)
  refine ⟨W, hW, fun z hz => by simpa only [zero_mul, zero_add] using hode z hz, ?_, ?_⟩
  · change W b / U b = _
    rw [h₀]
    exact mul_div_cancel_left₀ _ hUb
  · have H := ((hW b hb).differentiableAt.hasDerivAt.fun_div
      ((hU b hb).differentiableAt.hasDerivAt) hUb).deriv
    change deriv (fun z => W z / U z) b =
      (deriv W b * U b - W b * deriv U b) / U b ^ 2 at H
    change deriv (fun z => W z / U z) b = a₁
    rw [H, h₀, h₁]
    field_simp [hUb]
    ring

/-- For an analytic Liouville–Green solution, the variation bound propagates the
relative error and its normalized first derivative along a progressive path. -/
private theorem liouvilleGreen_error_variation_estimate {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hW : AnalyticOnNhd ℂ W D)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    (r : ℂ) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Icc a b)) :
    let x := fun z => W z / liouvilleGreenReference A phase u σ z - r
    let y := fun z => A z ^ 2 * deriv x z / u
    max ‖x (γ b)‖ ‖y (γ b)‖ ≤
      (‖x (γ a)‖ + ‖y (γ a)‖ + ‖r‖) *
        Real.exp ((eVariationOn (control ∘ γ) (Icc a b)).toReal / ‖u‖) - ‖r‖ := by
  intro x y
  let d : ℂ := 2 * (σ : ℂ)
  let Θ := fun z => d * u * phase z
  let F := fun z => deriv control z / u * (r + x z)
  have hc : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hdnorm : ‖d‖ = 2 := by rcases hσ with rfl | rfl <;> simp [d]
  have hdn : d ≠ 0 := by intro h; simp [h] at hdnorm
  have hU := analyticOnNhd_liouvilleGreenReference hd u (σ : ℂ)
  have hx : AnalyticOnNhd ℂ x D :=
    (hW.div hU (fun z hz => mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero _))).sub
      analyticOnNhd_const
  have hy : AnalyticOnNhd ℂ y D := ((hd.analytic_amplitude.pow 2).mul hx.deriv).div
    analyticOnNhd_const (fun _ _ => hu)
  have hΘ : AnalyticOnNhd ℂ Θ D := analyticOnNhd_const.mul hd.analytic_phase
  have hF : AnalyticOnNhd ℂ F D := (hd.analytic_control.deriv.div analyticOnNhd_const
    (fun _ _ => hu)).mul (analyticOnNhd_const.add hx)
  have hΘ' (z : ℂ) (hz : z ∈ D) : deriv Θ z = d * u * deriv phase z :=
    ((hd.analytic_phase z hz).differentiableAt.hasDerivAt.const_mul (d * u)).deriv
  refine normalized_error_variation_estimate hD hdnorm hx hy hΘ hF.continuousOn
    hd.analytic_control ?_ ?_ ?_ hab hγ himage ?_
  · intro z hz
    have H := (hx z hz).differentiableAt.hasDerivAt
    convert H using 1
    rw [hΘ' z hz, hd.deriv_phase z hz]
    dsimp only [y]
    field_simp [hd.amplitude_ne_zero hz, hu, hdn]
  · intro z hz
    simpa only [hΘ' z hz, d, F] using
      hasDerivAt_weighted_liouvilleGreen_error hD hd hW hu hc r hODE hz
  · intro z _
    rw [show F z = _ from rfl, norm_mul, norm_div]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (div_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro s hs t ht hst
    have he (r : ℝ) : (Θ (γ r)).re = 2 * (σ * (u * phase (γ r)).re) := by
      simp only [Θ, d, mul_assoc, ← ofReal_ofNat, ← ofReal_mul, re_ofReal_mul]
    change (Θ (γ s)).re ≤ (Θ (γ t)).re
    rw [he, he]
    exact mul_le_mul_of_nonneg_left (hprog hs ht hst) (by norm_num)

/-- Recombining the reference factor and its relative error recovers the
analytic equation on the open domain. -/
private theorem liouvilleGreen_relative_error_ode {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (u c : ℂ)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z) (z : ℂ) (hz : z ∈ D) :
    let U := liouvilleGreenReference A phase u c
    let x := fun z => W z / U z - 1
    let w := fun z => U z * (1 + x z)
    deriv (deriv w) z = (u ^ 2 * f z + g z) * w z := by
  intro U x w
  have he : w =ᶠ[𝓝 z] W := by
    filter_upwards [hD.mem_nhds hz] with t ht
    have hn : U t ≠ 0 := mul_ne_zero (hd.amplitude_ne_zero ht) (exp_ne_zero _)
    change U t * (1 + (W t / U t - 1)) = W t
    rw [add_sub_cancel, mul_div_cancel₀ _ hn]
  rw [he.deriv.deriv_eq, he.eq_of_nhds]
  exact hODE z hz

/-- Olver, Chapter 6, Theorem 11.1, p. 222: the finite-reference complex LG
solution and its progressive-path error bound. Scaling by nonzero `u` gives the
equation `w″=(u²f+g)w`; both signs are included. -/
theorem exists_complexLiouvilleGreen_finite_reference
    {D : Set ℂ} {f g amplitude phase control : ℂ → ℂ} {b u : ℂ} {σ : ℝ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hb : b ∈ D) (hu : u ≠ 0)
    (hσ : σ = 1 ∨ σ = -1)
    (hd : IsComplexLiouvilleGreenData f g amplitude phase control D) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧ ε b = 0 ∧ deriv ε b = 0 ∧
      (∀ z ∈ D,
        let w := fun t => amplitude t * exp (σ * u * phase t) * (1 + ε t)
        deriv (deriv w) z = (u ^ 2 * f z + g z) * w z) ∧
      ∀ γ : ℝ → ℂ, TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = b →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Icc 0 1) →
        BoundedVariationOn (control ∘ γ) (Icc 0 1) →
        ‖ε (γ 1)‖ ≤ Real.exp ((eVariationOn (control ∘ γ) (Icc 0 1)).toReal / ‖u‖) - 1 ∧
        ‖amplitude (γ 1) ^ 2 * deriv ε (γ 1) / u‖ ≤
          Real.exp ((eVariationOn (control ∘ γ) (Icc 0 1)).toReal / ‖u‖) - 1 := by
  obtain ⟨W, hW, hode, h₀, h₁⟩ :=
    exists_liouvilleGreen_solution_with_relative_jet hD hsc hb hd u σ 1 0
  let U := liouvilleGreenReference amplitude phase u σ
  let ε := fun z => W z / U z - 1
  have hU := analyticOnNhd_liouvilleGreenReference hd u (σ : ℂ)
  have hn (z : ℂ) (hz : z ∈ D) : U z ≠ 0 :=
    mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero _)
  have hε : AnalyticOnNhd ℂ ε D := (hW.div hU hn).sub analyticOnNhd_const
  have hε₀ : ε b = 0 := by
    change W b / U b = 1 at h₀
    exact sub_eq_zero.mpr h₀
  have hε₁ : deriv ε b = 0 := by
    change deriv (fun z => W z / U z - 1) b = 0
    rw [deriv_sub_const]
    exact h₁
  refine ⟨ε, hε, hε₀, hε₁, ?_, ?_⟩
  · exact liouvilleGreen_relative_error_ode hD hd u σ hode
  · intro γ hγ hbase himage hprog _
    have H := liouvilleGreen_error_variation_estimate hD hd hu hσ hW hode 1
      (a := 0) (b := 1) (by norm_num) hγ (fun t ht => himage t ht) hprog
    change max ‖ε (γ 1)‖ ‖amplitude (γ 1) ^ 2 * deriv ε (γ 1) / u‖ ≤
      (‖ε (γ 0)‖ + ‖amplitude (γ 0) ^ 2 * deriv ε (γ 0) / u‖ + ‖(1 : ℂ)‖) *
        Real.exp ((eVariationOn (control ∘ γ) (Icc 0 1)).toReal / ‖u‖) - ‖(1 : ℂ)‖ at H
    simpa only [hbase, hε₀, hε₁, norm_zero, norm_one, mul_zero, zero_div, zero_add,
      one_mul, max_le_iff] using H

/-- The value and amplitude-weighted derivative of the ratio to the reference
factor, evaluated at the same point. -/
private def liouvilleGreenRelativeJet (A phase : ℂ → ℂ) (u c : ℂ) (W : ℂ → ℂ) (z : ℂ) :
    ℂ × ℂ :=
  let U := liouvilleGreenReference A phase u c
  (W z / U z, A z ^ 2 * deriv (fun z => W z / U z) z / u)

private theorem norm_liouvilleGreenRelativeJet_sub_le {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hW : AnalyticOnNhd ℂ W D)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    (r : ℂ) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Icc a b)) :
    let J := liouvilleGreenRelativeJet A phase u σ W
    ‖J (γ b) - (r, 0)‖ ≤ (‖(J (γ a)).1 - r‖ + ‖(J (γ a)).2‖ + ‖r‖) *
      Real.exp ((eVariationOn (control ∘ γ) (Icc a b)).toReal / ‖u‖) - ‖r‖ := by
  intro J
  have H := liouvilleGreen_error_variation_estimate hD hd hu hσ hW hODE r hab hγ himage hprog
  dsimp only [liouvilleGreenRelativeJet, J] at ⊢
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, deriv_sub_const] at H ⊢
  exact H

private theorem liouvilleGreenRelativeJet_apply_sub {D : Set ℂ}
    {f g A phase control W V : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hW : AnalyticOnNhd ℂ W D) (hV : AnalyticOnNhd ℂ V D)
    (u c : ℂ) {z : ℂ} (hz : z ∈ D) :
    liouvilleGreenRelativeJet A phase u c (fun w => W w - V w) z =
      liouvilleGreenRelativeJet A phase u c W z - liouvilleGreenRelativeJet A phase u c V z := by
  let U := liouvilleGreenReference A phase u c
  have hU := analyticOnNhd_liouvilleGreenReference hd u c
  have hn := mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero (c * u * phase z))
  have hdW := (hW z hz).differentiableAt.div (hU z hz).differentiableAt hn
  have hdV := (hV z hz).differentiableAt.div (hU z hz).differentiableAt hn
  change DifferentiableAt ℂ (fun w => W w / U w) z at hdW
  change DifferentiableAt ℂ (fun w => V w / U w) z at hdV
  have he : (fun w => (W w - V w) / U w) = fun w => W w / U w - V w / U w :=
    funext fun _ => sub_div _ _ _
  dsimp only [liouvilleGreenRelativeJet]
  change ((W z - V z) / U z, A z ^ 2 * deriv (fun w => (W w - V w) / U w) z / u) = _
  rw [he, deriv_fun_sub hdW hdV, sub_div]
  apply Prod.ext
  · rfl
  change _ = A z ^ 2 * deriv (fun w => W w / U w) z / u -
    A z ^ 2 * deriv (fun w => V w / U w) z / u
  ring

private theorem toReal_Icc_variation_le_of_Ioc {F : ℝ → ℂ}
    (hF : BoundedVariationOn F (Ioc (0 : ℝ) 1)) {a b c : ℝ}
    (ha : 0 < a) (hbc : b ≤ c) (hc : c ≤ 1) :
    (eVariationOn F (Icc a b)).toReal ≤ (eVariationOn F (Ioc 0 c)).toReal := by
  have hV : BoundedVariationOn F (Ioc 0 c) := hF.mono (Ioc_subset_Ioc_right hc)
  exact ENNReal.toReal_mono hV (eVariationOn.mono _ fun _ ht =>
    ⟨ha.trans_le ht.1, ht.2.trans hbc⟩)

private theorem liouvilleGreenRelativeJet_at_finite_tail {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hW : AnalyticOnNhd ℂ W D)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    {γ₀ : ℝ → ℂ} (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ₀ t)).re) (Ioc 0 1))
    (hV : BoundedVariationOn (control ∘ γ₀) (Ioc 0 1))
    {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hab : a ≤ b) (hb : b ≤ 1)
    (hn : liouvilleGreenRelativeJet A phase u σ W (γ₀ a) = (1, 0)) :
    ‖liouvilleGreenRelativeJet A phase u σ W (γ₀ b) - (1, 0)‖ ≤
      Real.exp ((eVariationOn (control ∘ γ₀) (Ioc 0 b)).toReal / ‖u‖) - 1 := by
  have hsub : Icc a b ⊆ Ioc (0 : ℝ) 1 := fun _ ht =>
    ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hγ : TauCeti.IsPiecewiseC1On γ₀ a b := (hregular a ha ha').mono (by
    rw [uIcc_of_le hab, uIcc_of_le ha'.le]
    exact Icc_subset_Icc_right hb)
  have H := norm_liouvilleGreenRelativeJet_sub_le hD hd hu hσ hW hODE 1 hab hγ
    (himage.mono_left hsub) (hprog.mono hsub)
  dsimp only at H
  simp only [hn, sub_self, norm_zero, zero_add, norm_one, one_mul] at H
  refine H.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _)
  exact div_le_div_of_nonneg_right (toReal_Icc_variation_le_of_Ioc hV ha le_rfl hb) (norm_nonneg _)

private theorem liouvilleGreenRelativeJet_difference_at_finite_tail
    {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W V : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hW : AnalyticOnNhd ℂ W D) (hV : AnalyticOnNhd ℂ V D)
    (hWODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = (u ^ 2 * f z + g z) * V z)
    {γ₀ : ℝ → ℂ} (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ₀ t)).re) (Ioc 0 1))
    (hVar : BoundedVariationOn (control ∘ γ₀) (Ioc 0 1))
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let J := fun W t => liouvilleGreenRelativeJet A phase u σ W (γ₀ t)
    ‖J W 1 - J V 1‖ ≤ 2 * ‖J W a - J V a‖ *
      Real.exp ((eVariationOn (control ∘ γ₀) (Ioc 0 1)).toReal / ‖u‖) := by
  intro J
  let S := fun z => W z - V z
  have hWODE' (z : ℂ) (hz : z ∈ D) :
      deriv (deriv W) z = (0 : ℂ) * deriv W z + (u ^ 2 * f z + g z) * W z := by
    simpa only [zero_mul, zero_add] using hWODE z hz
  have hVODE' (z : ℂ) (hz : z ∈ D) :
      deriv (deriv V) z = (0 : ℂ) * deriv V z + (u ^ 2 * f z + g z) * V z := by
    simpa only [zero_mul, zero_add] using hVODE z hz
  obtain ⟨_, _, hSODE⟩ :=
    ODE.analyticOnNhd_linearCombination_solution hD hW hV hWODE' hVODE' 1 (-1)
  have hSa : AnalyticOnNhd ℂ S D := hW.sub hV
  have hSODE' : ∀ z ∈ D, deriv (deriv S) z = (u ^ 2 * f z + g z) * S z := by
    simpa only [S, one_mul, neg_mul, one_mul, ← sub_eq_add_neg, zero_mul, zero_add] using hSODE
  have hsub : Icc a 1 ⊆ Ioc 0 1 := fun _ ht => ⟨ha.trans_le ht.1, ht.2⟩
  have H := norm_liouvilleGreenRelativeJet_sub_le hD hd hu hσ hSa hSODE' 0 ha'.le
    (hregular a ha ha') (himage.mono_left hsub) (hprog.mono hsub)
  dsimp only at H
  have he (t : ℝ) (ht : t ∈ Ioc 0 1) :
      liouvilleGreenRelativeJet A phase u σ S (γ₀ t) = J W t - J V t :=
    liouvilleGreenRelativeJet_apply_sub hd hW hV u σ (himage ht)
  rw [he _ ⟨zero_lt_one, le_rfl⟩, he _ ⟨ha, ha'.le⟩] at H
  simp only [Prod.mk_zero_zero, sub_zero, norm_zero, add_zero] at H
  refine H.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
  · rw [two_mul, Prod.norm_def]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (toReal_Icc_variation_le_of_Ioc hVar ha le_rfl le_rfl) (norm_nonneg _)


/-- The normalized jet is a linear function of the ordinary value and derivative. -/
private theorem liouvilleGreenRelativeJet_eq {D : Set ℂ}
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hW : AnalyticOnNhd ℂ W D) (u c : ℂ) {z : ℂ} (hz : z ∈ D) :
    let U := liouvilleGreenReference A phase u c
    liouvilleGreenRelativeJet A phase u c W z =
      (W z / U z, A z ^ 2 * ((deriv W z * U z - W z * deriv U z) / U z ^ 2) / u) := by
  intro U
  have hn : U z ≠ 0 := mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero _)
  have hU := analyticOnNhd_liouvilleGreenReference hd u c
  have he := ((hW z hz).differentiableAt.hasDerivAt.fun_div
    ((hU z hz).differentiableAt.hasDerivAt) hn).deriv
  change deriv (fun w => W w / U w) z = (deriv W z * U z - W z * deriv U z) / U z ^ 2 at he
  change (W z / U z, A z ^ 2 * deriv (fun z => W z / U z) z / u) = _
  rw [he]

private theorem liouvilleGreen_jet_eq {D : Set ℂ}
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hW : AnalyticOnNhd ℂ W D) {u : ℂ} (hu : u ≠ 0) (c : ℂ) {z : ℂ} (hz : z ∈ D) :
    let U := liouvilleGreenReference A phase u c
    let J := liouvilleGreenRelativeJet A phase u c W z
    W z = U z * J.1 ∧ deriv W z = deriv U z * J.1 + U z * u / A z ^ 2 * J.2 := by
  intro U J
  have hn : U z ≠ 0 := mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero _)
  have he := liouvilleGreenRelativeJet_eq hd hW u c hz
  change J = (W z / U z, A z ^ 2 * ((deriv W z * U z - W z * deriv U z) / U z ^ 2) / u) at he
  rw [he]
  refine ⟨(mul_div_cancel₀ _ hn).symm, ?_⟩
  dsimp only
  field_simp [hu, hn, hd.amplitude_ne_zero hz]
  ring

/-- A Cauchy sequence of relative jets at one point gives an analytic limiting
solution and convergence of the relative jets at every interior point. -/
private theorem exists_liouvilleGreenRelativeJet_limit {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D)
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) (c : ℂ) {b : ℂ} (hb : b ∈ D) {W : ℕ → ℂ → ℂ}
    (hW : ∀ n, AnalyticOnNhd ℂ (W n) D)
    (hODE : ∀ n z, z ∈ D → deriv (deriv (W n)) z = (u ^ 2 * f z + g z) * W n z)
    (hC : CauchySeq (fun n => liouvilleGreenRelativeJet A phase u c (W n) b)) :
    ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V D ∧
      (∀ z ∈ D, deriv (deriv V) z = (u ^ 2 * f z + g z) * V z) ∧
      ∀ z ∈ D, Tendsto (fun n => liouvilleGreenRelativeJet A phase u c (W n) z) atTop
        (𝓝 (liouvilleGreenRelativeJet A phase u c V z)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  let U := liouvilleGreenReference A phase u c
  let J := fun W z => liouvilleGreenRelativeJet A phase u c W z
  have hQ : AnalyticOnNhd ℂ (fun z => u ^ 2 * f z + g z) D :=
    (analyticOnNhd_const.mul hd.analytic_f).add hd.analytic_g
  let p := fun _ : ℂ => (0 : ℂ)
  have hp : AnalyticOnNhd ℂ p D := analyticOnNhd_const
  obtain ⟨V, hV, hVODE, hv₀, hv₁⟩ := ODE.exists_analytic_solution_linear_ode hD hsc hp hQ hb
    (U b * L.1) (deriv U b * L.1 + U b * u / A b ^ 2 * L.2)
  have hL₀ : Tendsto (fun n => (J (W n) b).1) atTop (𝓝 L.1) :=
    (continuous_fst.tendsto L).comp hL
  have hL₁ : Tendsto (fun n => (J (W n) b).2) atTop (𝓝 L.2) :=
    (continuous_snd.tendsto L).comp hL
  have h₀ : Tendsto (fun n => W n b) atTop (𝓝 (V b)) := by
    rw [hv₀]
    exact (hL₀.const_mul (U b)).congr (fun n => (liouvilleGreen_jet_eq hd (hW n) hu c hb).1.symm)
  have h₁ : Tendsto (fun n => deriv (W n) b) atTop (𝓝 (deriv V b)) := by
    rw [hv₁]
    exact ((hL₀.const_mul (deriv U b)).add (hL₁.const_mul (U b * u / A b ^ 2))).congr
      (fun n => (liouvilleGreen_jet_eq hd (hW n) hu c hb).2.symm)
  have hODE' (n : ℕ) (z : ℂ) (hz : z ∈ D) :
      deriv (deriv (W n)) z = p z * deriv (W n) z + (u ^ 2 * f z + g z) * W n z := by
    simpa only [p, zero_mul, zero_add] using hODE n z hz
  refine ⟨V, hV, fun z hz => by simpa only [p, zero_mul, zero_add] using hVODE z hz, ?_⟩
  intro z hz
  obtain ⟨hf, hf'⟩ := ODE.tendsto_solution_linear_ode_of_tendsto_jet hD hsc hp hQ hb
    hW hODE' hV hVODE h₀ h₁ z hz
  have h₁ := hf.div_const (U z)
  have h₂ := (((hf'.mul_const (U z)).sub (hf.mul_const (deriv U z))).div_const (U z ^ 2)).const_mul
    (A z ^ 2)
  have hJ (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G D) :
      J G z = (G z / U z, A z ^ 2 * ((deriv G z * U z - G z * deriv U z) / U z ^ 2) / u) :=
    liouvilleGreenRelativeJet_eq hd hG u c hz
  change Tendsto (fun n => J (W n) z) atTop (𝓝 (J V z))
  rw [hJ V hV]
  exact (h₁.prodMk_nhds (h₂.div_const u)).congr (fun n => (hJ (W n) (hW n)).symm)


/-- Moving a unit relative jet back along the initial progressive tail produces
a Cauchy family at its fixed terminal point. -/
private theorem cauchySeq_liouvilleGreenRelativeJet_at_tail {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {γ₀ : ℝ → ℂ} (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ₀ t)).re) (Ioc 0 1))
    (hV : BoundedVariationOn (control ∘ γ₀) (Ioc 0 1))
    {a : ℕ → ℝ} (hap : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1) (haanti : Antitone a)
    (haT : Tendsto a atTop (𝓝[>] 0)) {W : ℕ → ℂ → ℂ}
    (hW : ∀ n, AnalyticOnNhd ℂ (W n) D)
    (hODE : ∀ n z, z ∈ D → deriv (deriv (W n)) z = (u ^ 2 * f z + g z) * W n z)
    (hn : ∀ n, liouvilleGreenRelativeJet A phase u σ (W n) (γ₀ (a n)) = (1, 0)) :
    CauchySeq (fun n => liouvilleGreenRelativeJet A phase u σ (W n) (γ₀ 1)) := by
  let J := fun W t => liouvilleGreenRelativeJet A phase u σ W (γ₀ t)
  let V := fun t => (eVariationOn (control ∘ γ₀) (Ioc 0 t)).toReal
  let B := fun n => 2 * (Real.exp (V (a n) / ‖u‖) - 1) * Real.exp (V 1 / ‖u‖)
  have hB : Tendsto B atTop (𝓝 0) := by
    have H := (((hV.tendsto_toReal_eVariationOn_Ioc_zero_right zero_lt_one).comp haT).div_const
      ‖u‖).rexp
    simpa only [B, Function.comp_apply, V, zero_div, Real.exp_zero, sub_self, mul_zero, zero_mul]
      using ((H.sub_const 1).const_mul 2).mul_const (Real.exp (V 1 / ‖u‖))
  have hdist (i j : ℕ) (hij : i ≤ j) :
      dist (J (W j) 1) (J (W i) 1) ≤ B i := by
    rw [dist_eq_norm]
    have H := liouvilleGreenRelativeJet_difference_at_finite_tail hD hd hu hσ
      (hW j) (hW i) (hODE j) (hODE i) hregular himage hprog hV (hap i) (ha1 i)
    have H' := liouvilleGreenRelativeJet_at_finite_tail hD hd hu hσ
      (hW j) (hODE j) hregular himage hprog hV (hap j) (ha1 j) (haanti hij) (ha1 i).le (hn j)
    change ‖J (W j) 1 - J (W i) 1‖ ≤ 2 * ‖J (W j) (a i) - J (W i) (a i)‖ * _ at H
    rw [show J (W i) (a i) = (1, 0) from hn i] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H' (by norm_num)) (Real.exp_pos _).le)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds hε))
  refine ⟨N, ?_⟩
  intro i hi j hj
  change dist (J (W i) 1) (J (W j) 1) < ε
  rcases le_total j i with hji | hij
  · exact (hdist j i hji).trans_lt (hN j hj)
  · rw [dist_comm]
    exact (hdist i j hij).trans_lt (hN i hi)

/-- The finite-reference error bound on a path joined to the prescribed tail. -/
private theorem liouvilleGreenRelativeJet_at_finite_concat {D : Set ℂ} (hD : IsOpen D)
    {f g A phase control W : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hW : AnalyticOnNhd ℂ W D)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    {γ₀ : ℝ → ℂ} (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ₀ t)).re) (Ioc 0 1))
    (hV : BoundedVariationOn (control ∘ γ₀) (Ioc 0 1))
    {a s : ℝ} (ha : 0 < a) (ha1 : a < 1) (has : a ≤ s) (hs : s ≤ 1)
    (hn : liouvilleGreenRelativeJet A phase u σ W (γ₀ a) = (1, 0))
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (hbase : γ 0 = γ₀ s)
    (hi : MapsTo γ (Icc 0 1) D)
    (hp : MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Icc 0 1))
    (hVγ : BoundedVariationOn (control ∘ γ) (Icc 0 1)) :
    ‖liouvilleGreenRelativeJet A phase u σ W (γ 1) - (1, 0)‖ ≤
      Real.exp (((eVariationOn (control ∘ γ₀) (Ioc 0 s)).toReal +
        (eVariationOn (control ∘ γ) (Icc 0 1)).toReal) / ‖u‖) - 1 := by
  have hsub : Icc a s ⊆ Ioc (0 : ℝ) 1 := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hs⟩
  have hγ₀ : TauCeti.IsPiecewiseC1On γ₀ a s := (hregular a ha ha1).mono (by
    rw [uIcc_of_le has, uIcc_of_le ha1.le]
    exact Icc_subset_Icc_right hs)
  let G := fun z => σ * (u * phase z).re
  obtain ⟨Γ, hΓ, hΓa, hΓb, hΓim, hΓpr, _, _, hΓVar⟩ :=
    TauCeti.IsPiecewiseC1On.exists_concat_progressive_with_variation (F := ℂ) (g := G)
      has hγ₀ hγ hbase (himage.mono_left hsub) hi (hprog.mono hsub) hp
  have hΓV := hΓVar control
  have H := norm_liouvilleGreenRelativeJet_sub_le hD hd hu hσ hW hODE 1
    (by linarith : a ≤ s + 1) hΓ hΓim hΓpr
  dsimp only at H
  rw [hΓa, hΓb, hn, hΓV, ENNReal.toReal_add (hV.mono hsub) hVγ] at H
  simp only [sub_self, norm_zero, zero_add, norm_one, one_mul] at H
  apply H.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _)
  exact div_le_div_of_nonneg_right (add_le_add
    (toReal_Icc_variation_le_of_Ioc hV ha le_rfl hs) le_rfl) (norm_nonneg _)


/-- Move a unit relative jet to the initial end of the progressive tail and pass
the estimates on compact tails and joined paths to its analytic limit. -/
private theorem exists_liouvilleGreenRelativeJet_at_tail {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D)
    {f g A phase control : ℂ → ℂ} (hd : IsComplexLiouvilleGreenData f g A phase control D)
    {u : ℂ} (hu : u ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {γ₀ : ℝ → ℂ} (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : MapsTo γ₀ (Ioc 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ₀ t)).re) (Ioc 0 1))
    (hV : BoundedVariationOn (control ∘ γ₀) (Ioc 0 1)) :
    ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V D ∧
      (∀ z ∈ D, deriv (deriv V) z = (u ^ 2 * f z + g z) * V z) ∧
      let J := liouvilleGreenRelativeJet A phase u σ V
      (∀ t ∈ Ioc (0 : ℝ) 1, ‖J (γ₀ t) - (1, 0)‖ ≤
        Real.exp ((eVariationOn (control ∘ γ₀) (Ioc 0 t)).toReal / ‖u‖) - 1) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ γ : ℝ → ℂ, TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = γ₀ s →
        MapsTo γ (Icc 0 1) D → MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Icc 0 1) →
        BoundedVariationOn (control ∘ γ) (Icc 0 1) →
        ‖J (γ 1) - (1, 0)‖ ≤ Real.exp (((eVariationOn (control ∘ γ₀) (Ioc 0 s)).toReal +
          (eVariationOn (control ∘ γ) (Icc 0 1)).toReal) / ‖u‖) - 1 := by
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)
  have hap (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have ha1 (n : ℕ) : a n < 1 := by
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have haanti : Antitone a := by
    intro n m hnm
    change 1 / ((m : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1 + 1)
    gcongr
  have haT : Tendsto a atTop (𝓝 (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, a] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have haT' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨haT, Eventually.of_forall hap⟩
  let U := liouvilleGreenReference A phase u σ
  have hs (n : ℕ) := exists_liouvilleGreen_solution_with_relative_jet hD hsc
    (himage ⟨hap n, (ha1 n).le⟩) hd u σ 1 0
  choose W hW hODE h₀ h₁ using hs
  have hn (n : ℕ) : liouvilleGreenRelativeJet A phase u σ (W n) (γ₀ (a n)) = (1, 0) := by
    have H₀ : W n (γ₀ (a n)) / U (γ₀ (a n)) = 1 := h₀ n
    change (W n (γ₀ (a n)) / U (γ₀ (a n)),
      A (γ₀ (a n)) ^ 2 * deriv (fun z => W n z / U z) (γ₀ (a n)) / u) = _
    have H₁ : deriv (fun z => W n z / U z) (γ₀ (a n)) = 0 := h₁ n
    rw [H₀, H₁, mul_zero, zero_div]
  have hC := cauchySeq_liouvilleGreenRelativeJet_at_tail hD hd hu hσ
    hregular himage hprog hV hap ha1 haanti haT' hW hODE hn
  obtain ⟨V, hVa, hVe, hLim⟩ :=
    exists_liouvilleGreenRelativeJet_limit hD hsc hd hu σ (himage ⟨zero_lt_one, le_rfl⟩) hW hODE hC
  refine ⟨V, hVa, hVe, ?_, ?_⟩
  · intro t ht
    apply le_of_tendsto (((hLim _ (himage ht)).sub_const (1, 0)).norm)
    filter_upwards [haT.eventually (Iio_mem_nhds ht.1)] with n hn'
    exact liouvilleGreenRelativeJet_at_finite_tail hD hd hu hσ
      (hW n) (hODE n) hregular himage hprog hV (hap n) (ha1 n) hn'.le ht.2 (hn n)
  · intro s hs γ hγ hbase hi hp hVG
    apply le_of_tendsto (((hLim _ (hi ⟨zero_le_one, le_rfl⟩)).sub_const (1, 0)).norm)
    filter_upwards [haT.eventually (Iio_mem_nhds hs.1)] with n hn'
    exact liouvilleGreenRelativeJet_at_finite_concat hD hd hu hσ (hW n) (hODE n)
      hregular himage hprog hV (hap n) (ha1 n) hn'.le hs.2 (hn n) hγ hbase hi hp hVG

-- The compact-tail estimates imply the conclusion regardless of the initial endpoint's
-- location. The regularity of each compact subpath supplies the continuity used there.
set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
/-- Olver, Chapter 6, Theorem 11.1: an endpoint-reference solution normalized
along a prescribed initial arc. A finite boundary point or infinity is allowed.
All later progressive paths retain that initial tail in their variation bound. -/
theorem exists_complexLiouvilleGreen_endpoint_reference
    {D : Set ℂ} {f g amplitude phase control : ℂ → ℂ} {u : ℂ} {σ : ℝ}
    {γ₀ : ℝ → ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D) (hu : u ≠ 0)
    (hσ : σ = 1 ∨ σ = -1)
    (hd : IsComplexLiouvilleGreenData f g amplitude phase control D)
    (hγ₀ : ContinuousOn γ₀ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : ∀ t ∈ Ioc (0 : ℝ) 1, γ₀ t ∈ D)
    (hprogressive : MonotoneOn (fun t => σ * (u * phase (γ₀ t)).re) (Ioc 0 1))
    (hvariation : BoundedVariationOn (control ∘ γ₀) (Ioc 0 1))
    (hend : (∃ a : ℂ, a ∉ D ∧ Tendsto γ₀ (𝓝[>] 0) (𝓝 a)) ∨
      Tendsto (fun t => ‖γ₀ t‖) (𝓝[>] 0) atTop) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧
      (∀ z ∈ D,
        let w := fun t => amplitude t * exp (σ * u * phase t) * (1 + ε t)
        deriv (deriv w) z = (u ^ 2 * f z + g z) * w z) ∧
      Tendsto (ε ∘ γ₀) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => amplitude (γ₀ t) ^ 2 * deriv ε (γ₀ t) / u) (𝓝[>] 0) (𝓝 0) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ γ : ℝ → ℂ,
        TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = γ₀ s →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Icc 0 1) →
        BoundedVariationOn (control ∘ γ) (Icc 0 1) →
        let V := (eVariationOn (control ∘ γ₀) (Ioc 0 s)).toReal +
          (eVariationOn (control ∘ γ) (Icc 0 1)).toReal
        ‖ε (γ 1)‖ ≤ Real.exp (V / ‖u‖) - 1 ∧
          ‖amplitude (γ 1) ^ 2 * deriv ε (γ 1) / u‖ ≤ Real.exp (V / ‖u‖) - 1 := by
  obtain ⟨W, hW, hode, hTail, hPath⟩ :=
    exists_liouvilleGreenRelativeJet_at_tail hD hsc hd hu hσ hregular (fun _ ht => himage _ ht)
      hprogressive hvariation
  let U := liouvilleGreenReference amplitude phase u σ
  let ε := fun z => W z / U z - 1
  let η := fun z => amplitude z ^ 2 * deriv ε z / u
  have hU := analyticOnNhd_liouvilleGreenReference hd u (σ : ℂ)
  have hn (z : ℂ) (hz : z ∈ D) : U z ≠ 0 :=
    mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero _)
  have hε : AnalyticOnNhd ℂ ε D := (hW.div hU hn).sub analyticOnNhd_const
  have hJ (z : ℂ) : liouvilleGreenRelativeJet amplitude phase u σ W z - (1, 0) = (ε z, η z) := by
    dsimp only [liouvilleGreenRelativeJet, ε, η, Prod.mk_sub_mk]
    rw [deriv_sub_const, sub_zero]
  have htail0 : Tendsto (fun t => (ε (γ₀ t), η (γ₀ t))) (𝓝[>] 0) (𝓝 0) := by
    have H := ((hvariation.tendsto_toReal_eVariationOn_Ioc_zero_right zero_lt_one).div_const
      ‖u‖).rexp
    have H' := H.sub_const 1
    rw [zero_div, Real.exp_zero, sub_self] at H'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
      exact self_mem_nhdsWithin
    filter_upwards [he] with t ht
    simpa only [hJ] using hTail t ht
  refine ⟨ε, hε, ?_, (continuous_fst.tendsto (0 : ℂ × ℂ)).comp htail0,
    (continuous_snd.tendsto (0 : ℂ × ℂ)).comp htail0, ?_⟩
  · exact liouvilleGreen_relative_error_ode hD hd u σ hode
  · intro s hs γ hγ hbase hi hp hVG
    have H := hPath s hs γ hγ hbase (fun _ ht => hi _ ht) hp hVG
    simpa only [hJ, Prod.norm_def, max_le_iff] using H

set_option maxHeartbeats 800000 in
private theorem exists_liouvilleGreen_relative_solution_at_open_tail {D : Set ℂ}
    {f g A phase control : ℂ → ℂ} {u : ℂ} {σ : ℝ} {γ : ℝ → ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hu : u ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Ioo 0 1))
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1)) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W D ∧
      (∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z) ∧
      Tendsto (fun t => liouvilleGreenRelativeJet A phase u σ W (γ t))
        (𝓝[>] 0) (𝓝 (1, 0)) := by
  let c : ℝ := 1 / 2
  let T := fun s : ℝ => min s c
  let Γ := γ ∘ T
  have hc : 0 < c := by norm_num [c]
  have hc1 : c < 1 := by norm_num [c]
  have hT : MapsTo T (Ioc 0 1) (Ioo 0 1) := fun s hs =>
    ⟨lt_min hs.1 hc, (min_le_right s c).trans_lt hc1⟩
  have hTm : Monotone T := fun _ _ hst => min_le_min_right _ hst
  have hΓ (s : ℝ) (hs : 0 < s) (_ : s < 1) : TauCeti.IsPiecewiseC1On Γ s 1 := by
    by_cases hsc' : s < c
    · have h := (hregular s c hs hsc' hc1).if_le
        (δ := fun _ => γ c) (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)
        hsc'.le hc1.le rfl
      refine h.congr (fun t _ => ?_)
      by_cases ht : t ≤ c <;> simp [Γ, T, ht, min_def]
    · apply (TauCeti.IsPiecewiseC1On.of_contDiffOn
        (γ := fun _ => γ c) contDiffOn_const).congr
      intro t ht
      rw [uIcc_of_le (by linarith : s ≤ 1)] at ht
      simp only [Γ, T, Function.comp_apply, min_eq_right ((le_of_not_gt hsc').trans ht.1)]
  have hΓV : BoundedVariationOn (control ∘ Γ) (Ioc 0 1) :=
    ne_top_of_le_ne_top hV (eVariationOn.comp_le_of_monotoneOn (control ∘ γ) T
      (hTm.monotoneOn _) hT)
  obtain ⟨W, hW, hODE, htail, -⟩ := exists_liouvilleGreenRelativeJet_at_tail hD hsc hd
    hu hσ hΓ (himage.comp hT) (hprog.comp (hTm.monotoneOn _) hT) hΓV
  refine ⟨W, hW, hODE, ?_⟩
  have ht := ((hΓV.tendsto_toReal_eVariationOn_Ioc_zero_right zero_lt_one).div_const ‖u‖).rexp
  have ht' := ht.sub_const 1
  rw [zero_div, Real.exp_zero, sub_self] at ht'
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with t ht
  have he : Γ t = γ t := by simp only [Γ, T, Function.comp_apply, min_eq_left ht.2.le]
  simpa only [he] using htail t ⟨ht.1, ht.2.le.trans hc1.le⟩

private theorem tendsto_liouvilleGreen_errors_of_tendsto_relativeJet
    {A phase W : ℂ → ℂ} {u c : ℂ} {γ₀ : ℝ → ℂ}
    (hjet : Tendsto (fun t => liouvilleGreenRelativeJet A phase u c W (γ₀ t))
      (𝓝[>] 0) (𝓝 (1, 0))) :
    let x := fun z => W z / liouvilleGreenReference A phase u c z - 1
    let y := fun z => A z ^ 2 * deriv x z / u
    Tendsto (x ∘ γ₀) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (y ∘ γ₀) (𝓝[>] 0) (𝓝 0) := by
  intro x y
  constructor
  · have H := ((continuous_fst.tendsto ((1, 0) : ℂ × ℂ)).comp hjet).sub_const 1
    simpa only [Function.comp_def, liouvilleGreenRelativeJet, sub_self] using H
  · have H := (continuous_snd.tendsto ((1, 0) : ℂ × ℂ)).comp hjet
    simpa only [Function.comp_def, liouvilleGreenRelativeJet, y, x, deriv_sub_const] using H

private theorem norm_liouvilleGreen_error_le_max_projection
    (x y : ℂ) {d : ℂ} (hd : ‖d‖ = 2) : ‖x‖ ≤ max ‖d * x + y‖ ‖y‖ := by
  have h := norm_sub_le (d * x + y) y
  rw [add_sub_cancel_right, norm_mul, hd] at h
  have hm₁ := le_max_left (‖d * x + y‖) (‖y‖)
  have hm₂ := le_max_right (‖d * x + y‖) (‖y‖)
  linarith

private theorem tendsto_liouvilleGreen_error_of_projection {x y : ℂ → ℂ}
    {γ : ℝ → ℂ} {d L : ℂ} {M : ℝ} (hdnorm : ‖d‖ = 2)
    (hL : Tendsto (fun t => d * x (γ t) + y (γ t)) (𝓝[<] 1) (𝓝 L))
    (hy : Tendsto (y ∘ γ) (𝓝[<] 1) (𝓝 0)) (hbnd : ‖L‖ ≤ M) :
    ∃ C : ℂ, Tendsto (x ∘ γ) (𝓝[<] 1) (𝓝 C) ∧ ‖C‖ ≤ M / 2 := by
  have hdn : d ≠ 0 := by intro h; simp [h] at hdnorm
  refine ⟨L / d, ?_, ?_⟩
  · have H := (hL.sub hy).div_const d
    rw [sub_zero] at H
    exact H.congr (fun t => by
      simp only [Function.comp_def, add_sub_cancel_right, mul_div_cancel_left₀ _ hdn])
  · rw [norm_div, hdnorm]
    exact div_le_div_of_nonneg_right hbnd (by norm_num)

set_option maxHeartbeats 600000 in
private theorem tendsto_liouvilleGreen_relative_error_at_opposite_end {D : Set ℂ}
    {f g A phase control W : ℂ → ℂ} {u : ℂ} {σ : ℝ} {γ : ℝ → ℂ}
    (hD : IsOpen D) (hu : u ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hW : AnalyticOnNhd ℂ W D)
    (hODE : ∀ z ∈ D, deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Ioo 0 1))
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1))
    (hphase : Tendsto (fun t => σ * (u * phase (γ t)).re) (𝓝[<] 1) atTop)
    (hjet : Tendsto (fun t => liouvilleGreenRelativeJet A phase u σ W (γ t))
      (𝓝[>] 0) (𝓝 (1, 0))) :
    let x := fun z => W z / liouvilleGreenReference A phase u σ z - 1
    let y := fun z => A z ^ 2 * deriv x z / u
    AnalyticOnNhd ℂ x D ∧ Tendsto (x ∘ γ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (y ∘ γ) (𝓝[>] 0) (𝓝 0) ∧
      ∃ C : ℂ, Tendsto (x ∘ γ) (𝓝[<] 1) (𝓝 C) ∧ Tendsto (y ∘ γ) (𝓝[<] 1) (𝓝 0) ∧
        ‖C‖ ≤ (Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖) - 1) / 2 := by
  intro x y
  let d : ℂ := 2 * (σ : ℂ)
  let Θ := fun z => d * u * phase z
  let F := fun z => deriv control z / u * (1 + x z)
  let B := fun z => d * x z + y z
  have hc : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hdnorm : ‖d‖ = 2 := by rcases hσ with rfl | rfl <;> simp [d]
  have hU := analyticOnNhd_liouvilleGreenReference hd u (σ : ℂ)
  have hx : AnalyticOnNhd ℂ x D :=
    (hW.div hU (fun z hz => mul_ne_zero (hd.amplitude_ne_zero hz) (exp_ne_zero _))).sub
      analyticOnNhd_const
  have hy : AnalyticOnNhd ℂ y D := ((hd.analytic_amplitude.pow 2).mul hx.deriv).div
    analyticOnNhd_const (fun _ _ => hu)
  have hB : AnalyticOnNhd ℂ B D := (analyticOnNhd_const.mul hx).add hy
  have hΘ : AnalyticOnNhd ℂ Θ D := analyticOnNhd_const.mul hd.analytic_phase
  have hF : AnalyticOnNhd ℂ F D := (hd.analytic_control.deriv.div analyticOnNhd_const
    (fun _ _ => hu)).mul (analyticOnNhd_const.add hx)
  have hΘ' (z : ℂ) (hz : z ∈ D) : deriv Θ z = d * u * deriv phase z :=
    ((hd.analytic_phase z hz).differentiableAt.hasDerivAt.const_mul (d * u)).deriv
  have hy' (z : ℂ) (hz : z ∈ D) : HasDerivAt y (-deriv Θ z * y z - F z) z := by
    simpa only [hΘ' z hz, d, F] using
      hasDerivAt_weighted_liouvilleGreen_error hD hd hW hu hc 1 hODE hz
  have hB' (z : ℂ) (hz : z ∈ D) : HasDerivAt B (-F z) z := by
    convert (((hx z hz).differentiableAt.hasDerivAt.const_mul d).fun_add (hy' z hz)) using 1
    rw [hΘ' z hz, hd.deriv_phase z hz]
    dsimp only [y]
    field_simp [hd.amplitude_ne_zero hz, hu]
    ring
  have hFbound (z : ℂ) (_ : z ∈ D) :
      ‖F z‖ ≤ ‖deriv control z‖ / ‖u‖ * (1 + max ‖B z‖ ‖y z‖) := by
    rw [show F z = _ from rfl, norm_mul, norm_div]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    simpa only [norm_one, B] using add_le_add (show (1 : ℝ) ≤ 1 from le_rfl)
      (norm_liouvilleGreen_error_le_max_projection (x z) (y z) hdnorm)
  have hΘeq (t : ℝ) : (Θ (γ t)).re = 2 * (σ * (u * phase (γ t)).re) := by
    simp only [Θ, d, mul_assoc, ← ofReal_ofNat, ← ofReal_mul, re_ofReal_mul]
  have hΘprog : MonotoneOn (fun t => (Θ (γ t)).re) (Ioo 0 1) := by
    intro s hs t ht hst
    simpa only [hΘeq] using mul_le_mul_of_nonneg_left (hprog hs ht hst) (by norm_num : 0 ≤ (2 : ℝ))
  have hΘphase : Tendsto (fun t => (Θ (γ t)).re) (𝓝[<] 1) atTop :=
    (hphase.const_mul_atTop (by norm_num : 0 < (2 : ℝ))).congr (fun t => (hΘeq t).symm)
  obtain ⟨hx₀, hy₀⟩ := tendsto_liouvilleGreen_errors_of_tendsto_relativeJet hjet
  have hB₀ : Tendsto (B ∘ γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, B, mul_zero, add_zero] using (hx₀.const_mul d).add hy₀
  obtain ⟨L, hL, hy₁, hbnd⟩ := exists_tendsto_primitive_and_damped hD hB hy hΘ hF.continuousOn
    hB' hy' hd.analytic_control hFbound hregular himage hΘprog hV hΘphase hB₀ hy₀
  obtain ⟨C, hx₁, hC⟩ := tendsto_liouvilleGreen_error_of_projection hdnorm hL hy₁ hbnd
  exact ⟨hx, hx₀, hy₀, C, hx₁, hy₁, hC⟩

private theorem exists_liouvilleGreen_error_from_end_to_end {D : Set ℂ}
    {f g A phase control : ℂ → ℂ} {u : ℂ} {σ : ℝ} {γ : ℝ → ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hu : u ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hprog : MonotoneOn (fun t => σ * (u * phase (γ t)).re) (Ioo 0 1))
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1))
    (hphase : Tendsto (fun t => σ * (u * phase (γ t)).re) (𝓝[<] 1) atTop) :
    ∃ ε : ℂ → ℂ, ∃ C : ℂ, AnalyticOnNhd ℂ ε D ∧
      (∀ z ∈ D, let W := fun z => A z * exp (σ * u * phase z) * (1 + ε z)
        deriv (deriv W) z = (u ^ 2 * f z + g z) * W z) ∧
      Tendsto (ε ∘ γ) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (ε ∘ γ) (𝓝[<] 1) (𝓝 C) ∧
      Tendsto (fun t => A (γ t) ^ 2 * deriv ε (γ t) / u) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => A (γ t) ^ 2 * deriv ε (γ t) / u) (𝓝[<] 1) (𝓝 0) ∧
      ‖C‖ ≤ (Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖) - 1) / 2 := by
  obtain ⟨W, hW, hODE, hjet⟩ := exists_liouvilleGreen_relative_solution_at_open_tail
    hD hsc hu hσ hd hregular himage hprog hV
  obtain ⟨hx, hx₀, hy₀, C, hx₁, hy₁, hC⟩ := tendsto_liouvilleGreen_relative_error_at_opposite_end
    hD hu hσ hd hW hODE hregular himage hprog hV hphase hjet
  exact ⟨_, C, hx, liouvilleGreen_relative_error_ode hD hd u σ hODE, hx₀, hx₁, hy₀, hy₁, hC⟩

private theorem tendsto_reflect_unitInterval :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) ∧
      Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact sub_lt_self _ ht
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
    · filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ))] with t ht
      exact sub_pos.mpr ht

private theorem liouvilleGreen_wronskian_eq_normalized {D : Set ℂ}
    {f g A phase control xPlus xMinus : ℂ → ℂ} {u z : ℂ}
    (hd : IsComplexLiouvilleGreenData f g A phase control D) (hu : u ≠ 0)
    (hxPlus : AnalyticOnNhd ℂ xPlus D) (hxMinus : AnalyticOnNhd ℂ xMinus D) (hz : z ∈ D) :
    let WPlus := fun w => liouvilleGreenReference A phase u 1 w * (1 + xPlus w)
    let WMinus := fun w => liouvilleGreenReference A phase u (-1) w * (1 + xMinus w)
    let yPlus := A z ^ 2 * deriv xPlus z / u
    let yMinus := A z ^ 2 * deriv xMinus z / u
    ODE.wronskian WMinus WPlus z =
      u * (2 * (1 + xPlus z) * (1 + xMinus z) +
        (1 + xMinus z) * yPlus - (1 + xPlus z) * yMinus) := by
  intro WPlus WMinus yPlus yMinus
  have hp := ((hasDerivAt_liouvilleGreenReference hd u 1 hz).fun_mul
    ((hxPlus z hz).differentiableAt.hasDerivAt.const_add 1)).deriv
  have hm := ((hasDerivAt_liouvilleGreenReference hd u (-1) hz).fun_mul
    ((hxMinus z hz).differentiableAt.hasDerivAt.const_add 1)).deriv
  change deriv WPlus z = _ at hp
  change deriv WMinus z = _ at hm
  rw [ODE.wronskian_def, hp, hm]
  dsimp only [WPlus, WMinus, yPlus, yMinus, liouvilleGreenReference]
  simp only [one_mul, neg_mul, exp_neg]
  field_simp [hd.amplitude_ne_zero hz, hu, exp_ne_zero (u * phase z)]
  ring

private theorem liouvilleGreen_connection_constants_eq {D : Set ℂ}
    {f g A phase control xPlus xMinus : ℂ → ℂ} {u CPlus CMinus : ℂ} {γ : ℝ → ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hu : u ≠ 0)
    (hd : IsComplexLiouvilleGreenData f g A phase control D)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hxPlus : AnalyticOnNhd ℂ xPlus D) (hxMinus : AnalyticOnNhd ℂ xMinus D)
    (hWPlus : ∀ z ∈ D, let W := fun w => liouvilleGreenReference A phase u 1 w * (1 + xPlus w)
      deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    (hWMinus : ∀ z ∈ D, let W := fun w => liouvilleGreenReference A phase u (-1) w * (1 + xMinus w)
      deriv (deriv W) z = (u ^ 2 * f z + g z) * W z)
    (hxPlus₀ : Tendsto (xPlus ∘ γ) (𝓝[>] 0) (𝓝 0))
    (hxPlus₁ : Tendsto (xPlus ∘ γ) (𝓝[<] 1) (𝓝 CPlus))
    (hxMinus₀ : Tendsto (xMinus ∘ γ) (𝓝[>] 0) (𝓝 CMinus))
    (hxMinus₁ : Tendsto (xMinus ∘ γ) (𝓝[<] 1) (𝓝 0))
    (hyPlus₀ : Tendsto (fun t => A (γ t) ^ 2 * deriv xPlus (γ t) / u) (𝓝[>] 0) (𝓝 0))
    (hyPlus₁ : Tendsto (fun t => A (γ t) ^ 2 * deriv xPlus (γ t) / u) (𝓝[<] 1) (𝓝 0))
    (hyMinus₀ : Tendsto (fun t => A (γ t) ^ 2 * deriv xMinus (γ t) / u) (𝓝[>] 0) (𝓝 0))
    (hyMinus₁ : Tendsto (fun t => A (γ t) ^ 2 * deriv xMinus (γ t) / u) (𝓝[<] 1) (𝓝 0)) :
    CPlus = CMinus := by
  let WPlus := fun w => liouvilleGreenReference A phase u 1 w * (1 + xPlus w)
  let WMinus := fun w => liouvilleGreenReference A phase u (-1) w * (1 + xMinus w)
  have hAPlus : AnalyticOnNhd ℂ WPlus D :=
    (analyticOnNhd_liouvilleGreenReference hd u 1).mul (analyticOnNhd_const.add hxPlus)
  have hAMinus : AnalyticOnNhd ℂ WMinus D :=
    (analyticOnNhd_liouvilleGreenReference hd u (-1)).mul (analyticOnNhd_const.add hxMinus)
  have hder (z : ℂ) (hz : z ∈ D) : HasDerivAt (ODE.wronskian WMinus WPlus) 0 z := by
    refine (ODE.hasDerivAt_wronskian (hAMinus z hz).differentiableAt.hasDerivAt
      (hAPlus z hz).differentiableAt.hasDerivAt (hAMinus.deriv z hz).differentiableAt.hasDerivAt
      (hAPlus.deriv z hz).differentiableAt.hasDerivAt).congr_deriv ?_
    change WMinus z * deriv (deriv WPlus) z - WPlus z * deriv (deriv WMinus) z = _
    rw [show deriv (deriv WMinus) z = _ from hWMinus z hz,
      show deriv (deriv WPlus) z = _ from hWPlus z hz]
    ring
  obtain ⟨L, hL⟩ := hD.exists_is_const_of_deriv_eq_zero
    hsc.isPathConnected.isConnected.isPreconnected
    (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hder z hz).deriv)
  have hlim {l : Filter ℝ} {a b : ℂ} (hγ : ∀ᶠ t in l, t ∈ Ioo (0 : ℝ) 1)
      (hp : Tendsto (xPlus ∘ γ) l (𝓝 a)) (hm : Tendsto (xMinus ∘ γ) l (𝓝 b))
      (hYp : Tendsto (fun t => A (γ t) ^ 2 * deriv xPlus (γ t) / u) l (𝓝 0))
      (hYm : Tendsto (fun t => A (γ t) ^ 2 * deriv xMinus (γ t) / u) l (𝓝 0)) :
      Tendsto (fun _ : ℝ => L) l (𝓝 (u * (2 * (1 + a) * (1 + b)))) := by
    have H := ((((hp.const_add 1).const_mul 2).mul (hm.const_add 1)).add
      ((hm.const_add 1).mul hYp)).sub ((hp.const_add 1).mul hYm)
    simp only [mul_zero, add_zero, sub_zero] at H
    refine (H.const_mul u).congr' (hγ.mono fun t ht => ?_)
    exact (liouvilleGreen_wronskian_eq_normalized hd hu hxPlus hxMinus (himage ht)).symm.trans
      (hL _ (himage ht))
  have hzero := tendsto_nhds_unique
    (hlim (Ioo_mem_nhdsGT zero_lt_one) hxPlus₀ hxMinus₀ hyPlus₀ hyMinus₀) tendsto_const_nhds
  have hone := tendsto_nhds_unique
    (hlim (Ioo_mem_nhdsLT zero_lt_one) hxPlus₁ hxMinus₁ hyPlus₁ hyMinus₁) tendsto_const_nhds
  apply mul_left_cancel₀ (mul_ne_zero hu (show (2 : ℂ) ≠ 0 by norm_num))
  linear_combination hone - hzero

set_option linter.unusedVariables false in
/-- Olver, Chapter 6, Theorem 12.1, pp. 223–224: the two opposite endpoint
errors share the same connection multiplier, and their normalized derivatives tend
to zero at both ends of a progressive path of finite total error variation. -/
theorem exists_complexLiouvilleGreen_connection_multiplier
    {D : Set ℂ} {f g amplitude phase control : ℂ → ℂ} {u : ℂ} {γ : ℝ → ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hu : u ≠ 0)
    (hd : IsComplexLiouvilleGreenData f g amplitude phase control D)
    (hγ : ContinuousOn γ (Ioo 0 1))
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D)
    (hprogressive : MonotoneOn (fun t => (u * phase (γ t)).re) (Ioo 0 1))
    (hleft : Tendsto (fun t => (u * phase (γ t)).re) (𝓝[>] 0) atBot)
    (hright : Tendsto (fun t => (u * phase (γ t)).re) (𝓝[<] 1) atTop)
    (hvariation : BoundedVariationOn (control ∘ γ) (Ioo 0 1)) :
    ∃ εPlus εMinus : ℂ → ℂ, ∃ C : ℂ,
      AnalyticOnNhd ℂ εPlus D ∧ AnalyticOnNhd ℂ εMinus D ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z ∈ D,
        let ε := if σ = 1 then εPlus else εMinus
        let w := fun t => amplitude t * exp (σ * u * phase t) * (1 + ε t)
        deriv (deriv w) z = (u ^ 2 * f z + g z) * w z) ∧
      Tendsto (εPlus ∘ γ) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (εMinus ∘ γ) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (εPlus ∘ γ) (𝓝[<] 1) (𝓝 C) ∧ Tendsto (εMinus ∘ γ) (𝓝[>] 0) (𝓝 C) ∧
      Tendsto (fun t => amplitude (γ t) ^ 2 * deriv εPlus (γ t) / u)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => amplitude (γ t) ^ 2 * deriv εPlus (γ t) / u)
        (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun t => amplitude (γ t) ^ 2 * deriv εMinus (γ t) / u)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => amplitude (γ t) ^ 2 * deriv εMinus (γ t) / u)
        (𝓝[<] 1) (𝓝 0) ∧
      ‖C‖ ≤ (Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖) - 1) / 2 := by
  obtain ⟨εPlus, CPlus, hεPlus, hWPlus, hPlus₀, hPlus₁, hηPlus₀, hηPlus₁, hC⟩ :=
    exists_liouvilleGreen_error_from_end_to_end hD hsc hu (σ := 1) (Or.inl rfl) hd
      hregular (fun _ ht => himage _ ht) (by simpa only [one_mul] using hprogressive)
      hvariation (by simpa only [one_mul] using hright)
  let r := fun t : ℝ => 1 - t
  let Γ := γ ∘ r
  have hr : MapsTo r (Ioo (0 : ℝ) 1) (Ioo 0 1) := fun t ht =>
    ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  have hranti : Antitone r := fun a b hab => sub_le_sub_left hab 1
  have hΓ a b (ha : 0 < a) (hab : a < b) (hb : b < 1) :
      TauCeti.IsPiecewiseC1On Γ a b := by
    have H := (hregular (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)).comp_const_sub 1
    simpa only [Γ, r, Function.comp_def, sub_sub_cancel] using H.symm
  have hΓprog : MonotoneOn (fun t => (-1 : ℝ) * (u * phase (Γ t)).re) (Ioo 0 1) := by
    intro s hs t ht hst
    simpa only [Γ, Function.comp_apply, neg_one_mul, neg_le_neg_iff] using
      hprogressive (hr ht) (hr hs) (hranti hst)
  have hΓV : BoundedVariationOn (control ∘ Γ) (Ioo 0 1) :=
    ne_top_of_le_ne_top hvariation
      (eVariationOn.comp_le_of_antitoneOn (control ∘ γ) r (hranti.antitoneOn _) hr)
  have hΓphase : Tendsto (fun t => (-1 : ℝ) * (u * phase (Γ t)).re) (𝓝[<] 1) atTop := by
    simpa only [Γ, r, Function.comp_def, neg_one_mul] using
      tendsto_neg_atBot_atTop.comp (hleft.comp tendsto_reflect_unitInterval.2)
  obtain ⟨εMinus, CMinus, hεMinus, hWMinus, hMinus₁', hMinus₀', hηMinus₁', hηMinus₀', -⟩ :=
    exists_liouvilleGreen_error_from_end_to_end hD hsc hu (σ := -1) (Or.inr rfl) hd
      hΓ ((show MapsTo γ (Ioo 0 1) D from fun t ht => himage t ht).comp hr) hΓprog hΓV hΓphase
  have hMinus₀ : Tendsto (εMinus ∘ γ) (𝓝[>] 0) (𝓝 CMinus) := by
    simpa only [Γ, r, Function.comp_def, sub_sub_cancel] using
      hMinus₀'.comp tendsto_reflect_unitInterval.1
  have hMinus₁ : Tendsto (εMinus ∘ γ) (𝓝[<] 1) (𝓝 0) := by
    simpa only [Γ, r, Function.comp_def, sub_sub_cancel] using
      hMinus₁'.comp tendsto_reflect_unitInterval.2
  have hηMinus₀ : Tendsto (fun t => amplitude (γ t) ^ 2 * deriv εMinus (γ t) / u)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Γ, r, Function.comp_def, sub_sub_cancel] using
      hηMinus₀'.comp tendsto_reflect_unitInterval.1
  have hηMinus₁ : Tendsto (fun t => amplitude (γ t) ^ 2 * deriv εMinus (γ t) / u)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [Γ, r, Function.comp_def, sub_sub_cancel] using
      hηMinus₁'.comp tendsto_reflect_unitInterval.2
  have hCeq := liouvilleGreen_connection_constants_eq hD hsc hu hd
    (fun t ht => himage t ht) hεPlus hεMinus hWPlus
    (by simpa only [liouvilleGreenReference, ofReal_neg, ofReal_one] using hWMinus)
    hPlus₀ hPlus₁ hMinus₀ hMinus₁
    hηPlus₀ hηPlus₁ hηMinus₀ hηMinus₁
  refine ⟨εPlus, εMinus, CPlus, hεPlus, hεMinus, ?_, hPlus₀, hMinus₁,
    hPlus₁, hCeq.symm ▸ hMinus₀, hηPlus₀, hηPlus₁, hηMinus₀, hηMinus₁, hC⟩
  rintro σ (rfl | rfl) z hz
  · simpa only [ite_eq_left_iff, true_imp_iff, ite_true] using hWPlus z hz
  · simpa only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false] using hWMinus z hz

end Complex
