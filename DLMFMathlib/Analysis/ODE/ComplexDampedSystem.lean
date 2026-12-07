/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral
import DLMFMathlib.Analysis.ODE.IntegralGronwall
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous

/-!
# Primitive and damped component along a progressive path

A primitive and a first-order damped component share the same driving term.
After normalization at the initial endpoint, their magnitudes are controlled by
the variation of a prescribed analytic function along the path. Finite variation
gives a limit for the primitive at the other endpoint. If the real phase diverges
there, the damped component tends to zero.
Source: Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 12.1, pp. 223–224.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Complex

/-- The exponential propagator has norm at most one along a progressive path. -/
theorem norm_progressive_propagator_le_one {a b : ℝ} {γ : ℝ → ℂ} {Θ : ℂ → ℂ}
    (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Icc a b)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖exp (Θ (γ s) - Θ (γ t))‖ ≤ 1 := by
  rw [norm_exp, ← Real.exp_zero, Real.exp_le_exp, sub_re, sub_nonpos]
  exact hprog hs ht hst

/-- A pointwise bound on a continuous scalar kernel controls the norm of its
integral against an interval-integrable function. -/
theorem norm_intervalIntegral_mul_le {H P : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hH : ContinuousOn H (uIcc a b))
    (hP : IntervalIntegrable P volume a b) (hbound : ∀ s ∈ Icc a b, ‖H s‖ ≤ M) :
    ‖∫ s in a..b, H s * P s‖ ≤ M * ∫ s in a..b, ‖P s‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hP.continuousOn_mul hH).norm
    (hP.norm.const_mul _) fun s hs => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound s hs) (norm_nonneg _)

/-- Integrating the primitive and the damped first-order equation along a piecewise smooth
path gives their two forcing integrals. -/
theorem integral_primitive_and_damped_eq {D : Set ℂ} (hD : IsOpen D)
    {B y Θ F : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D)
    (hB' : ∀ z ∈ D, HasDerivAt B (-F z) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    {γ : ℝ → ℂ} {a t : ℝ} (hγt : TauCeti.IsPiecewiseC1On γ a t)
    (hγD : MapsTo γ (uIcc a t) D) :
    let H := fun s => exp (Θ (γ s) - Θ (γ t))
    let P := fun s => F (γ s) * deriv γ s
    (∫ s in a..t, P s) = B (γ a) - B (γ t) ∧
      (∫ s in a..t, H s * P s) = H a * y (γ a) - y (γ t) := by
  intro H P
  have h₁ : (∫ s in a..t, -P s) = B (γ t) - B (γ a) := by
    simpa only [P, neg_mul] using
      integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc hD hB hB' hγt hγD
  let G := fun z => exp (Θ z - Θ (γ t))
  have hG : AnalyticOnNhd ℂ G D := (hΘ.sub analyticOnNhd_const).cexp
  have hder (z : ℂ) (hz : z ∈ D) :
      HasDerivAt (fun z => G z * y z) (-G z * F z) z := by
    convert ((((hΘ z hz).differentiableAt.hasDerivAt.sub_const _).cexp).mul (hy' z hz)) using 1
    dsimp [G]
    ring
  have h₂ : (∫ s in a..t, -(H s * P s)) = y (γ t) - H a * y (γ a) := by
    simpa only [G, H, P, sub_self, exp_zero, one_mul, neg_mul, mul_assoc] using
      integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc hD (hG.mul hy) hder hγt hγD
  rw [intervalIntegral.integral_neg] at h₁ h₂
  exact ⟨by linear_combination -h₁, by linear_combination -h₂⟩

private theorem norm_primitive_and_damped_le {D : Set ℂ} (hD : IsOpen D)
    {B y Θ F : ℂ → ℂ} (hB : AnalyticOnNhd ℂ B D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hB' : ∀ z ∈ D, HasDerivAt B (-F z) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    {γ : ℝ → ℂ} {a t : ℝ} (hat : a ≤ t) (hγt : TauCeti.IsPiecewiseC1On γ a t)
    (hγD : MapsTo γ (uIcc a t) D) (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Icc a t)) :
    let H := exp (Θ (γ a) - Θ (γ t))
    let M := ∫ s in a..t, ‖F (γ s) * deriv γ s‖
    ‖B (γ t)‖ ≤ ‖B (γ a)‖ + M ∧ ‖y (γ t)‖ ≤ ‖H‖ * ‖y (γ a)‖ + M := by
  intro H M
  let K := fun s => exp (Θ (γ s) - Θ (γ t))
  let P := fun s => F (γ s) * deriv γ s
  have hK : ContinuousOn K (uIcc a t) :=
    ((hΘ.continuousOn.comp hγt.continuousOn hγD).sub continuousOn_const).cexp
  have hP : IntervalIntegrable P volume a t :=
    hγt.intervalIntegrable_deriv.continuousOn_mul (hF.comp hγt.continuousOn hγD)
  obtain ⟨h₁, h₂⟩ := integral_primitive_and_damped_eq hD hB hy hΘ hB' hy' hγt hγD
  change (∫ s in a..t, P s) = _ at h₁
  change (∫ s in a..t, K s * P s) = _ at h₂
  have h₁' : B (γ t) = B (γ a) - ∫ s in a..t, P s := by linear_combination h₁
  have h₂' : y (γ t) = H * y (γ a) - ∫ s in a..t, K s * P s := by
    dsimp only [H] at *
    linear_combination h₂
  refine ⟨?_, ?_⟩
  · rw [h₁']
    exact (norm_sub_le _ _).trans (add_le_add_right
      (intervalIntegral.norm_integral_le_integral_norm hat) _)
  · rw [h₂']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add_right (by simpa only [one_mul] using
      norm_intervalIntegral_mul_le hat hK hP (fun s hs =>
        norm_progressive_propagator_le_one hprog hs ⟨hat, le_rfl⟩ hs.2)) _

private theorem max_norm_primitive_and_damped_le_exp_variation {D : Set ℂ} (hD : IsOpen D)
    {B y Θ F control : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hB' : ∀ z ∈ D, HasDerivAt B (-F z) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    (hcontrol : AnalyticOnNhd ℂ control D) {u : ℂ}
    (hFbound : ∀ z ∈ D, ‖F z‖ ≤ ‖deriv control z‖ / ‖u‖ * (1 + max ‖B z‖ ‖y z‖))
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Icc a b)) :
    max ‖B (γ b)‖ ‖y (γ b)‖ ≤
      (1 + max ‖B (γ a)‖ ‖y (γ a)‖) *
        Real.exp ((eVariationOn (control ∘ γ) (Icc a b)).toReal / ‖u‖) - 1 := by
  let k := fun t => ‖deriv control (γ t) * deriv γ t‖ / ‖u‖
  let Φ := fun t => 1 + max ‖B (γ t)‖ ‖y (γ t)‖
  have hc : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hΦc : ContinuousOn Φ (Icc a b) := continuousOn_const.add
    ((hB.continuousOn.comp hc himage).norm.sup (hy.continuousOn.comp hc himage).norm)
  have hcD : MapsTo γ (uIcc a b) D := uIcc_of_le hab ▸ himage
  have hk : IntervalIntegrable k volume a b :=
    ((hγ.intervalIntegrable_deriv.continuousOn_mul
      (hcontrol.deriv.continuousOn.comp hγ.continuousOn hcD)).norm).div_const ‖u‖
  have hkΦ := hk.mul_continuousOn (uIcc_of_le hab ▸ hΦc)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hΦc
  have hle (t : ℝ) (ht : t ∈ Icc a b) : Φ t ≤ Φ a + ∫ s in a..t, k s * Φ s := by
    have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hsub : uIcc a t ⊆ uIcc a b := by rwa [uIcc_of_le ht.1, uIcc_of_le hab]
    have hγt := hγ.mono hsub
    have hbnd := norm_primitive_and_damped_le hD hB hy hΘ hF hB' hy' ht.1
      hγt (hcD.mono_left hsub) (hprog.mono hs)
    have hH := norm_progressive_propagator_le_one (hprog.mono hs) ⟨le_rfl, ht.1⟩
      ⟨ht.1, le_rfl⟩ ht.1
    have hFi := (hγ.intervalIntegrable_deriv.continuousOn_mul
      (hF.comp hγ.continuousOn hcD)).norm.mono_set hsub
    have hm := intervalIntegral.integral_mono_on ht.1 hFi (hkΦ.mono_set hsub) (fun s ht' => by
      have hh := hFbound _ (himage (hs ht'))
      dsimp only [k, Φ]
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by ring))
    dsimp only [Φ] at hm ⊢
    rcases hbnd with ⟨hbb, hyb⟩
    have hyb' := hyb.trans (add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (norm_nonneg (y (γ a)))) hm)
    have hBb := hbb.trans (add_le_add le_rfl hm)
    rw [add_assoc]
    exact add_le_add le_rfl (max_le
      (hBb.trans (add_le_add (le_max_left _ _) le_rfl))
      (hyb'.trans (add_le_add (le_max_right _ _) le_rfl)))
  have H := intervalIntegral.le_mul_exp_integral_of_integrable hab hk hkΦ
    (ae_of_all _ fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun t ht => hC (mem_image_of_mem Φ ht)) hle ⟨hab, le_rfl⟩
  have hki : (∫ t in a..b, k t) =
      (eVariationOn (control ∘ γ) (Icc a b)).toReal / ‖u‖ := by
    rw [show k = _ from rfl, intervalIntegral.integral_div,
      integral_norm_deriv_mul_path_eq_variation hcontrol hab hγ hcD]
  rw [hki] at H
  dsimp only [Φ] at H
  linarith

private theorem integral_norm_comp_mul_deriv_le_variation {D : Set ℂ}
    {F control : ℂ → ℂ} (hF : ContinuousOn F D) (hcontrol : AnalyticOnNhd ℂ control D)
    {γ : ℝ → ℂ} {a b K : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (uIcc a b) D)
    (hFbound : ∀ t ∈ Icc a b, ‖F (γ t)‖ ≤ K * ‖deriv control (γ t)‖) :
    (∫ t in a..b, ‖F (γ t) * deriv γ t‖) ≤
      K * (eVariationOn (control ∘ γ) (Icc a b)).toReal := by
  rw [← integral_norm_deriv_mul_path_eq_variation hcontrol hab hγ himage,
    ← intervalIntegral.integral_const_mul]
  have hI : IntervalIntegrable (fun t => ‖F (γ t) * deriv γ t‖) volume a b :=
    (hγ.intervalIntegrable_deriv.continuousOn_mul (hF.comp hγ.continuousOn himage)).norm
  have hG : IntervalIntegrable (fun t => K * ‖deriv control (γ t) * deriv γ t‖) volume a b :=
    (hγ.intervalIntegrable_deriv.continuousOn_mul
      (hcontrol.deriv.continuousOn.comp hγ.continuousOn himage)).norm.const_mul K
  refine intervalIntegral.integral_mono_on hab hI hG fun t ht => ?_
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hFbound t ht) (norm_nonneg _)

private theorem max_norm_primitive_and_damped_le_exp_variation_on_open_path
    {D : Set ℂ} (hD : IsOpen D)
    {B y Θ F control : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hB' : ∀ z ∈ D, HasDerivAt B (-F z) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    (hcontrol : AnalyticOnNhd ℂ control D) {u : ℂ}
    (hFbound : ∀ z ∈ D, ‖F z‖ ≤ ‖deriv control z‖ / ‖u‖ * (1 + max ‖B z‖ ‖y z‖))
    {γ : ℝ → ℂ}
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Ioo 0 1))
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1))
    (hB₀ : Tendsto (B ∘ γ) (𝓝[>] 0) (𝓝 0)) (hy₀ : Tendsto (y ∘ γ) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    max ‖B (γ t)‖ ‖y (γ t)‖ ≤
      Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖) - 1 := by
  let M := Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖)
  have hinit := hB₀.norm.max hy₀.norm
  simp only [norm_zero, max_self] at hinit
  have H := ((hinit.const_add 1).mul_const M).sub_const 1
  simp only [add_zero, one_mul] at H
  apply ge_of_tendsto H
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
  have h := max_norm_primitive_and_damped_le_exp_variation hD hB hy hΘ hF hB' hy' hcontrol hFbound
    hs.2.le (hregular s t hs.1 hs.2 ht.2) (himage.mono_left hsub) (hprog.mono hsub)
  have hvar := ENNReal.toReal_mono hV (eVariationOn.mono _ hsub)
  apply h.trans (sub_le_sub_right ?_ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hvar (norm_nonneg _))

private theorem boundedVariationOn_comp_of_norm_deriv_le {D : Set ℂ} {B control : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B D) (hcontrol : AnalyticOnNhd ℂ control D)
    {γ : ℝ → ℂ} (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1))
    {K : ℝ} (hK : 0 ≤ K) (hB' : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖deriv B (γ t)‖ ≤ K * ‖deriv control (γ t)‖) :
    BoundedVariationOn (B ∘ γ) (Ioo 0 1) := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r :=
    K * (eVariationOn (control ∘ γ) (Ioo 0 1)).toReal)) ?_
  rw [eVariationOn.eq_biSup_inter_Icc]
  apply iSup₂_le
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hb.2⟩
  rw [inter_eq_right.mpr hsub]
  change a ≤ b at hab
  rcases hab.eq_or_lt with rfl | hab
  · rw [Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact zero_le
  have hγ := hregular a b ha.1 hab hb.2
  have hγD := (uIcc_of_le hab.le).symm ▸ himage.mono_left hsub
  have hC : ContDiffOn ℝ 1 B D := fun z hz =>
    (((hB z hz).contDiffAt (n := (1 : ℕ∞))).restrict_scalars ℝ).contDiffWithinAt
  have hBV : BoundedVariationOn (B ∘ γ) (Icc a b) := uIcc_of_le hab.le ▸
    (hC.comp_isPiecewiseC1On hγ hγD).absolutelyContinuousOnInterval.boundedVariationOn
  rw [← ENNReal.ofReal_toReal hBV]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_norm_deriv_mul_path_eq_variation hB hab.le hγ hγD]
  refine (integral_norm_comp_mul_deriv_le_variation hB.deriv.continuousOn hcontrol
    hab.le hγ hγD (fun t ht => hB' t (hsub ht))).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hV (eVariationOn.mono _ hsub)) hK

private theorem tendsto_damped_at_open_tail {D : Set ℂ} (hD : IsOpen D)
    {B y Θ F control : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hB' : ∀ z ∈ D, HasDerivAt B (-F z) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    (hcontrol : AnalyticOnNhd ℂ control D)
    {γ : ℝ → ℂ}
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Ioo 0 1))
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1))
    (hphase : Tendsto (fun t => (Θ (γ t)).re) (𝓝[<] 1) atTop)
    {K : ℝ} (hK : 0 ≤ K) (hFbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖F (γ t)‖ ≤ K * ‖deriv control (γ t)‖) :
    Tendsto (y ∘ γ) (𝓝[<] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hVt := hV.tendsto_eVariationOn_Ico_zero 1
  rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at hVt
  have hVs := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hVt).const_mul K
  simp only [Function.comp_def, ENNReal.toReal_zero, mul_zero] at hVs
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s, hs, hsmall⟩ := (hIoo.and
    (hVs.eventually (Iio_mem_nhds (half_pos hε)))).exists
  have hnorm : Tendsto (fun t => ‖exp (Θ (γ s) - Θ (γ t))‖ * ‖y (γ s)‖) (𝓝[<] 1) (𝓝 0) := by
    have H₀ := tendsto_neg_atTop_atBot.comp hphase
    have H := (tendsto_atBot_add_const_left _ (Θ (γ s)).re H₀)
    have H₁ := (Real.tendsto_exp_atBot.comp H).mul_const ‖y (γ s)‖
    simpa only [Function.comp_def, norm_exp, sub_re, sub_eq_add_neg, add_re, neg_re, zero_mul]
      using H₁
  filter_upwards [Ioo_mem_nhdsLT hs.2, hnorm.eventually (Iio_mem_nhds (half_pos hε))]
    with t ht he
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) 1 ∩ Ico s 1 := fun _ hr =>
    ⟨⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩, hr.1, hr.2.trans_lt ht.2⟩
  have hγ := hregular s t hs.1 ht.1 ht.2
  have hγD := (uIcc_of_le ht.1.le).symm ▸ himage.mono_left (hsub.trans inter_subset_left)
  have hbnd := (norm_primitive_and_damped_le hD hB hy hΘ hF hB' hy' ht.1.le
    hγ hγD (hprog.mono (hsub.trans inter_subset_left))).2
  have hInt := integral_norm_comp_mul_deriv_le_variation hF hcontrol
    ht.1.le hγ hγD (fun r hr => hFbound r (hsub hr).1)
  have hvar := ENNReal.toReal_mono (hV.mono inter_subset_left) (eVariationOn.mono _ hsub)
  change K * (eVariationOn (control ∘ γ) (Ioo 0 1 ∩ Ico s 1)).toReal < ε / 2 at hsmall
  rw [dist_zero_right, Function.comp_apply]
  linarith [hbnd, hInt, mul_le_mul_of_nonneg_left hvar hK]

/-- For vanishing initial data, finite variation of the control and a forcing bound in
terms of the larger component give an exponential bound on the terminal primitive. If
the real phase increases to infinity, the damped component tends to zero there. -/
theorem exists_tendsto_primitive_and_damped {D : Set ℂ} (hD : IsOpen D)
    {B y Θ F control : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B D) (hy : AnalyticOnNhd ℂ y D)
    (hΘ : AnalyticOnNhd ℂ Θ D) (hF : ContinuousOn F D)
    (hB' : ∀ z ∈ D, HasDerivAt B (-F z) z)
    (hy' : ∀ z ∈ D, HasDerivAt y (-deriv Θ z * y z - F z) z)
    (hcontrol : AnalyticOnNhd ℂ control D) {u : ℂ}
    (hFbound : ∀ z ∈ D, ‖F z‖ ≤ ‖deriv control z‖ / ‖u‖ * (1 + max ‖B z‖ ‖y z‖))
    {γ : ℝ → ℂ}
    (hregular : ∀ a b : ℝ, 0 < a → a < b → b < 1 → TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Ioo 0 1) D)
    (hprog : MonotoneOn (fun t => (Θ (γ t)).re) (Ioo 0 1))
    (hV : BoundedVariationOn (control ∘ γ) (Ioo 0 1))
    (hphase : Tendsto (fun t => (Θ (γ t)).re) (𝓝[<] 1) atTop)
    (hB₀ : Tendsto (B ∘ γ) (𝓝[>] 0) (𝓝 0)) (hy₀ : Tendsto (y ∘ γ) (𝓝[>] 0) (𝓝 0)) :
    ∃ L : ℂ, Tendsto (B ∘ γ) (𝓝[<] 1) (𝓝 L) ∧ Tendsto (y ∘ γ) (𝓝[<] 1) (𝓝 0) ∧
      ‖L‖ ≤ Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖) - 1 := by
  let M := Real.exp ((eVariationOn (control ∘ γ) (Ioo 0 1)).toReal / ‖u‖)
  let K := M / ‖u‖
  have hK : 0 ≤ K := by positivity
  have hh (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    max_norm_primitive_and_damped_le_exp_variation_on_open_path hD hB hy hΘ hF hB' hy' hcontrol
      hFbound hregular himage hprog hV hB₀ hy₀ ht
  have hnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖F (γ t)‖ ≤ K * ‖deriv control (γ t)‖ := calc
    _ ≤ ‖deriv control (γ t)‖ / ‖u‖ * (1 + max ‖B (γ t)‖ ‖y (γ t)‖) :=
      hFbound _ (himage ht)
    _ ≤ ‖deriv control (γ t)‖ / ‖u‖ * M := by
      exact mul_le_mul_of_nonneg_left (by linarith [hh t ht]) (by positivity)
    _ = _ := by dsimp only [K]; ring
  have hBv := boundedVariationOn_comp_of_norm_deriv_le hB hcontrol hregular himage hV hK
    (fun t ht => by rw [(hB' _ (himage ht)).deriv, norm_neg]; exact hnorm t ht)
  obtain ⟨L, hL⟩ := hBv.exists_tendsto_left 1
  rw [inter_eq_left.mpr Ioo_subset_Iio_self, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at hL
  refine ⟨L, hL, tendsto_damped_at_open_tail hD hB hy hΘ hF hB' hy'
    hcontrol hregular himage hprog hV hphase hK hnorm, ?_⟩
  apply le_of_tendsto hL.norm
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact (le_max_left _ _).trans (hh t ht)

end Complex
