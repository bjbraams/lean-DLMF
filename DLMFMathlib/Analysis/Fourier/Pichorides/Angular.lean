/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The scalar Pichorides inequality

A Wronskian comparison proves the trigonometric inequality used in the sharp bound
for conjugate harmonic functions. The comparison is made on both sides of the
point of contact of the two functions.
-/

public noncomputable section

open Filter Set
open scoped Real Topology

namespace Real

private def angularWronskian (p : ℝ) (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  F' t * Real.cos (p * t) + p * F t * Real.sin (p * t)

private lemma hasDerivAt_angularWronskian {p t F₂ : ℝ} {F F' : ℝ → ℝ}
    (hF : HasDerivAt F (F' t) t) (hF' : HasDerivAt F' F₂ t) :
    HasDerivAt (angularWronskian p F F') ((F₂ + p^2 * F t) * Real.cos (p * t)) t := by
  have hcos := ((hasDerivAt_id t).const_mul p).cos
  have hsin := ((hasDerivAt_id t).const_mul p).sin
  have h := (hF'.mul hcos).add ((hF.const_mul p).mul hsin)
  change HasDerivAt (fun m => F' m * Real.cos (p * m) + p * F m * Real.sin (p * m)) _ t
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

private lemma continuousOn_angularWronskian {p : ℝ} {F F' : ℝ → ℝ} {s : Set ℝ}
    (hF : ContinuousOn F s) (hF' : ContinuousOn F' s) :
    ContinuousOn (angularWronskian p F F') s := by
  have hcos : Continuous (fun t : ℝ => Real.cos (p * t)) := Real.continuous_cos.comp
    (continuous_const.mul continuous_id)
  have hsin : Continuous (fun t : ℝ => Real.sin (p * t)) := Real.continuous_sin.comp
    (continuous_const.mul continuous_id)
  exact (hF'.mul hcos.continuousOn).add ((hF.const_mul p).mul hsin.continuousOn)

private lemma angularWronskian_antitoneOn {p a b : ℝ} {F F' F'' : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hF' : ContinuousOn F' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t)
    (hd' : ∀ t ∈ Ioo a b, HasDerivAt F' (F'' t) t)
    (hW : ∀ t ∈ Ioo a b, (F'' t + p^2 * F t) * Real.cos (p*t) ≤ 0) :
    AntitoneOn (angularWronskian p F F') (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (continuousOn_angularWronskian hF hF') ?_ ?_
  · rw [interior_Icc]
    exact fun t ht =>
      (hasDerivAt_angularWronskian (hd t ht) (hd' t ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_angularWronskian (hd t ht) (hd' t ht)).deriv]
    exact hW t ht

private lemma angularWronskian_monotoneOn {p a b : ℝ} {F F' F'' : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hF' : ContinuousOn F' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t)
    (hd' : ∀ t ∈ Ioo a b, HasDerivAt F' (F'' t) t)
    (hW : ∀ t ∈ Ioo a b, 0 ≤ (F'' t + p^2 * F t) * Real.cos (p*t)) :
    MonotoneOn (angularWronskian p F F') (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (continuousOn_angularWronskian hF hF') ?_ ?_
  · rw [interior_Icc]
    exact fun t ht =>
      (hasDerivAt_angularWronskian (hd t ht) (hd' t ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_angularWronskian (hd t ht) (hd' t ht)).deriv]
    exact hW t ht

private lemma tendsto_div_cos_at_contact {p c α : ℝ} {F : ℝ → ℝ} (hp : 0 < p)
    (hc : p * c = π / 2) (hFc : F c = 0) (hF : HasDerivAt F (-p * α) c) :
    Tendsto (fun t => F t / Real.cos (p*t)) (𝓝[≠] c) (𝓝 α) := by
  have hN := hasDerivAt_iff_tendsto_slope.mp hF
  have hHd : HasDerivAt (fun t : ℝ => Real.cos (p*t)) (-p) c := by
    simpa only [hc, Real.sin_pi_div_two, id_eq, neg_one_mul, mul_one] using
      ((hasDerivAt_id c).const_mul p).cos
  have hD := hasDerivAt_iff_tendsto_slope.mp hHd
  have h := hN.div hD (neg_ne_zero.mpr hp.ne')
  rw [mul_div_cancel_left₀ α (neg_ne_zero.mpr hp.ne')] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ c)
  change (slope F c t / slope (fun u : ℝ => Real.cos (p*u)) c t) = _
  rw [slope_def_field, slope_def_field, hFc, hc, Real.cos_pi_div_two, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr ht)]

private lemma antitoneOn_div_cos_of_angularWronskian_nonpos {p : ℝ} {F F' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hF : ContinuousOn F s)
    (hcos : ∀ t ∈ s, Real.cos (p*t) ≠ 0)
    (hd : ∀ t ∈ interior s, HasDerivAt F (F' t) t)
    (hW : ∀ t ∈ interior s, angularWronskian p F F' t ≤ 0) :
    AntitoneOn (fun t => F t / Real.cos (p*t)) s := by
  have hcd : Continuous (fun t : ℝ => Real.cos (p*t)) := Real.continuous_cos.comp
    (continuous_const.mul continuous_id)
  have hder (t : ℝ) (ht : t ∈ interior s) :
      HasDerivAt (fun t => F t / Real.cos (p*t))
        (angularWronskian p F F' t / (Real.cos (p*t))^2) t := by
    have h := (hd t ht).div ((hasDerivAt_id t).const_mul p).cos (hcos t (interior_subset ht))
    change HasDerivAt (fun t => F t / Real.cos (p*t)) _ t
    convert h using 1
    · rfl
    · simp only [angularWronskian, id_eq, mul_one]
      ring
  refine antitoneOn_of_deriv_nonpos hs (hF.div hcd.continuousOn hcos)
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hder t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (hW t ht) (sq_nonneg _)

private lemma cos_pos_before_contact {p c t : ℝ} (hp : 0 < p) (hpc : p*c = π/2)
    (ht : t ∈ Ico 0 c) : 0 < Real.cos (p*t) := by
  have hpt : 0 ≤ p*t := mul_nonneg hp.le ht.1
  have hlt : p*t < π/2 := by rw [← hpc]; exact mul_lt_mul_of_pos_left ht.2 hp
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩

private lemma cos_neg_after_contact {p c b t : ℝ} (hp : 0 < p) (hpc : p*c = π/2)
    (hb : p*b < π) (ht : t ∈ Ioc c b) : Real.cos (p*t) < 0 := by
  have hlt := mul_lt_mul_of_pos_left ht.1 hp
  rw [hpc] at hlt
  have hle : p*t < π := (mul_le_mul_of_nonneg_left ht.2 hp.le).trans_lt hb
  have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < p*t - π/2 by linarith)
    (show p*t - π/2 < π by linarith [Real.pi_pos])
  rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_sub] at h
  exact neg_pos.mp h

private lemma angularWronskian_nonpos_before_contact {p c m : ℝ} {F F' F'' : ℝ → ℝ}
    (hp : 0 < p) (hpc : p*c = π/2) (hm : m ∈ Ioo 0 c)
    (hF : ContinuousOn F (Icc 0 c)) (hF' : ContinuousOn F' (Icc 0 c))
    (hd : ∀ t ∈ Icc 0 c, HasDerivAt F (F' t) t)
    (hd' : ∀ t ∈ Ioo 0 c, HasDerivAt F' (F'' t) t)
    (h0 : F' 0 = 0) (hc : F c = 0)
    (hneg : ∀ t ∈ Ioo 0 m, F'' t + p^2 * F t ≤ 0)
    (hpos : ∀ t ∈ Ioo m c, 0 ≤ F'' t + p^2 * F t) :
    ∀ t ∈ Ico 0 c, angularWronskian p F F' t ≤ 0 := by
  have hW0 : angularWronskian p F F' 0 = 0 := by simp [angularWronskian, h0]
  have hWc : angularWronskian p F F' c = 0 := by simp [angularWronskian, hc, hpc]
  have hsub₁ : Icc (0 : ℝ) m ⊆ Icc 0 c := Icc_subset_Icc_right hm.2.le
  have hsub₂ : Icc m c ⊆ Icc 0 c := Icc_subset_Icc_left hm.1.le
  have hl := angularWronskian_antitoneOn (p := p) (hF.mono hsub₁) (hF'.mono hsub₁)
    (fun t ht => hd t (hsub₁ (Ioo_subset_Icc_self ht)))
    (fun t ht => hd' t ⟨ht.1, ht.2.trans hm.2⟩)
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (hneg t ht)
      (cos_pos_before_contact hp hpc ⟨ht.1.le, ht.2.trans hm.2⟩).le)
  have hr := angularWronskian_monotoneOn (p := p) (hF.mono hsub₂) (hF'.mono hsub₂)
    (fun t ht => hd t (hsub₂ (Ioo_subset_Icc_self ht)))
    (fun t ht => hd' t ⟨hm.1.trans ht.1, ht.2⟩)
    (fun t ht => mul_nonneg (hpos t ht)
      (cos_pos_before_contact hp hpc ⟨(hm.1.trans ht.1).le, ht.2⟩).le)
  intro t ht
  rcases le_total t m with htm | hmt
  · exact (hl ⟨le_rfl, hm.1.le⟩ ⟨ht.1, htm⟩ ht.1).trans_eq hW0
  · exact (hr ⟨hmt, ht.2.le⟩ ⟨hm.2.le, le_rfl⟩ ht.2.le).trans_eq hWc

private lemma left_cos_minorant_of_angularWronskian_nonpos {p c α : ℝ} {F F' : ℝ → ℝ}
    (hp : 0 < p) (hc : 0 < c) (hpc : p*c = π/2) (hFc : F c = 0)
    (hF : ContinuousOn F (Ico 0 c)) (hd : ∀ t ∈ Ico 0 c, HasDerivAt F (F' t) t)
    (hFc' : HasDerivAt F (-p*α) c) (hW : ∀ t ∈ Ico 0 c, angularWronskian p F F' t ≤ 0) :
    ∀ t ∈ Icc 0 c, α * Real.cos (p*t) ≤ F t := by
  have hm := antitoneOn_div_cos_of_angularWronskian_nonpos (convex_Ico 0 c) hF
    (fun t ht => (cos_pos_before_contact hp hpc ht).ne')
    (fun t ht => hd t (interior_subset ht)) (fun t ht => hW t (interior_subset ht))
  have hlim := (tendsto_div_cos_at_contact hp hpc hFc hFc').mono_left
    (nhdsWithin_mono _ (show Iio c ⊆ ({c} : Set ℝ)ᶜ from fun _ ht => (ne_of_lt ht)))
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | htc
  · simp [hpc, hFc]
  have hle : α ≤ F t / Real.cos (p*t) := le_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsLT htc] with u hu
    exact hm ⟨ht.1, htc⟩ ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1.le
  exact (le_div_iff₀ (cos_pos_before_contact hp hpc ⟨ht.1, htc⟩)).mp hle

private lemma right_cos_minorant_of_angularWronskian_nonpos {p c b α : ℝ} {F F' : ℝ → ℝ}
    (hp : 0 < p) (hpc : p*c = π/2) (hb : p*b < π) (hFc : F c = 0)
    (hF : ContinuousOn F (Ioc c b)) (hd : ∀ t ∈ Ioc c b, HasDerivAt F (F' t) t)
    (hFc' : HasDerivAt F (-p*α) c) (hW : ∀ t ∈ Ioc c b, angularWronskian p F F' t ≤ 0) :
    ∀ t ∈ Icc c b, α * Real.cos (p*t) ≤ F t := by
  have hm := antitoneOn_div_cos_of_angularWronskian_nonpos (convex_Ioc c b) hF
    (fun t ht => (cos_neg_after_contact hp hpc hb ht).ne)
    (fun t ht => hd t (interior_subset ht)) (fun t ht => hW t (interior_subset ht))
  have hlim := (tendsto_div_cos_at_contact hp hpc hFc hFc').mono_left
    (nhdsWithin_mono _ (show Ioi c ⊆ ({c} : Set ℝ)ᶜ from fun _ ht => (ne_of_gt ht)))
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hct | hct
  · subst t
    simp [hpc, hFc]
  have hle : F t / Real.cos (p*t) ≤ α := ge_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsGT hct] with u hu
    exact hm ⟨hu.1, hu.2.le.trans ht.2⟩ ⟨hct, ht.2⟩ hu.2.le
  exact (div_le_iff_of_neg (cos_neg_after_contact hp hpc hb ⟨hct, ht.2⟩)).mp hle

private def angularPower (p a b t : ℝ) : ℝ :=
  a * |Real.cos t| ^ p + b * |Real.sin t| ^ p

private def angularPowerDeriv (p a b t : ℝ) : ℝ :=
  p * (b * Real.sin t ^ (p - 1) * Real.cos t - a * Real.cos t ^ (p - 1) * Real.sin t)

private def angularPowerSecondDeriv (p a b t : ℝ) : ℝ :=
  p * (p - 1) * (a * Real.cos t ^ (p - 2) + b * Real.sin t ^ (p - 2)) -
    p^2 * angularPower p a b t

private lemma trig_nonneg_on_quadrant {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    0 ≤ Real.cos t ∧ 0 ≤ Real.sin t := by
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩,
    Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [Real.pi_pos, ht.2]⟩⟩

private lemma trig_pos_on_quadrant {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    0 < Real.cos t ∧ 0 < Real.sin t := by
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩,
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])⟩

private lemma rpow_sub_two_mul_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    x ^ (p - 2) * x = x ^ (p - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
  · rw [← Real.rpow_add_one hx'.ne']
    congr 1
    ring

private lemma hasDerivAt_angularPower {p a b t : ℝ} (hp : 1 < p) (ht : t ∈ Icc 0 (π / 2)) :
    HasDerivAt (angularPower p a b) (angularPowerDeriv p a b t) t := by
  have h := (((hasDerivAt_abs_rpow (Real.cos t) hp).comp t (Real.hasDerivAt_cos t)).const_mul a).add
    (((hasDerivAt_abs_rpow (Real.sin t) hp).comp t (Real.hasDerivAt_sin t)).const_mul b)
  have ⟨hc, hs⟩ := trig_nonneg_on_quadrant ht
  change HasDerivAt (fun m => a * |Real.cos m| ^ p + b * |Real.sin m| ^ p) _ t
  convert h using 1
  · rfl
  · rw [angularPowerDeriv, abs_of_nonneg hc, abs_of_nonneg hs,
      mul_assoc p _ (Real.cos t), mul_assoc p _ (Real.sin t),
      rpow_sub_two_mul_of_nonneg hp hc, rpow_sub_two_mul_of_nonneg hp hs]
    ring

private lemma continuous_angularPower {p a b : ℝ} (hp : 0 ≤ p) :
    Continuous (angularPower p a b) := by
  exact ((Real.continuous_cos.abs.rpow_const (fun _ => Or.inr hp)).const_mul a).add
    ((Real.continuous_sin.abs.rpow_const (fun _ => Or.inr hp)).const_mul b)

private lemma continuous_angularPowerDeriv {p a b : ℝ} (hp : 1 < p) :
    Continuous (angularPowerDeriv p a b) := by
  have hc := (Real.continuous_cos.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))).const_mul a
  have hs := (Real.continuous_sin.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))).const_mul b
  exact ((hs.mul Real.continuous_cos).sub (hc.mul Real.continuous_sin)).const_mul p

private lemma hasDerivAt_angularPowerDeriv {p a b t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    HasDerivAt (angularPowerDeriv p a b) (angularPowerSecondDeriv p a b t) t := by
  have ⟨hc, hs⟩ := trig_pos_on_quadrant ht
  have hcos := (Real.hasDerivAt_cos t).rpow_const (p := p - 1) (Or.inl hc.ne')
  have hsin := (Real.hasDerivAt_sin t).rpow_const (p := p - 1) (Or.inl hs.ne')
  have h := (((hsin.const_mul b).mul (Real.hasDerivAt_cos t)).sub
    ((hcos.const_mul a).mul (Real.hasDerivAt_sin t))).const_mul p
  change HasDerivAt (fun m => p * (b * Real.sin m ^ (p - 1) * Real.cos m -
    a * Real.cos m ^ (p - 1) * Real.sin m)) _ t
  convert h using 1
  unfold angularPowerSecondDeriv angularPower
  rw [abs_of_pos hc, abs_of_pos hs]
  simp only [show p - 1 - 1 = p - 2 by ring]
  have hcs : Real.cos t ^ (p - 2) * Real.cos t ^ 2 = Real.cos t ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc]; congr 1; push_cast; ring
  have hss : Real.sin t ^ (p - 2) * Real.sin t ^ 2 = Real.sin t ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]; congr 1; push_cast; ring
  have hc1 : Real.cos t ^ (p - 1) * Real.cos t = Real.cos t ^ p := by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  have hs1 : Real.sin t ^ (p - 1) * Real.sin t = Real.sin t ^ p := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  linear_combination
    -(p * (p - 1) * a * (Real.cos t ^ (p - 2))) * Real.sin_sq_add_cos_sq t -
    (p * (p - 1) * b * (Real.sin t ^ (p - 2))) * Real.sin_sq_add_cos_sq t +
    (p * (p - 1) * a) * hcs + (p * (p - 1) * b) * hss + p * a * hc1 + p * b * hs1

private lemma angularPowerDeriv_zero {p a b : ℝ} (hp : 1 < p) : angularPowerDeriv p a b 0 = 0 := by
  simp [angularPowerDeriv, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]

private lemma angularPower_contact_deriv {p a b c : ℝ} (hc : 0 < Real.cos c)
    (hs : 0 < Real.sin c) (h : a * Real.cos c ^ p + b * Real.sin c ^ p = 0) :
    angularPowerDeriv p a b c = p * b * Real.sin c ^ (p-1) / Real.cos c := by
  have hcos : Real.cos c ^ (p - 1) * Real.cos c = Real.cos c ^ p := by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  have hsin : Real.sin c ^ (p - 1) * Real.sin c = Real.sin c ^ p := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  rw [eq_div_iff hc.ne', angularPowerDeriv]
  linear_combination -(p * Real.sin c) * h + (p*b*Real.sin c ^ (p-1)) * Real.sin_sq_add_cos_sq c -
    (p*a*Real.sin c) * hcos - (p*b*Real.sin c) * hsin

private lemma strict_sin_cos_order {c : ℝ} (hc : c ∈ Ioo (π/4) (π/2)) :
    Real.cos c < Real.sin c := by
  have hπ := Real.pi_pos
  have h₁ := Real.strictAntiOn_cos (show π/4 ∈ Icc 0 π from ⟨by linarith, by linarith⟩)
    (show c ∈ Icc 0 π from ⟨by linarith [hc.1], by linarith [hc.2]⟩) hc.1
  have h₂ := Real.strictMonoOn_sin (show π/4 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
    (show c ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hc.1], hc.2.le⟩) hc.1
  rw [Real.cos_pi_div_four] at h₁
  rw [Real.sin_pi_div_four] at h₂
  exact h₁.trans h₂

private lemma monotoneOn_sinPower_sub_cosPower {q γ : ℝ} (hq : 0 ≤ q) (hγ : 0 ≤ γ) :
    MonotoneOn (fun t => γ * Real.sin t ^ q - Real.cos t ^ q) (Icc 0 (π/2)) := by
  intro x hx y hy hxy
  have hπ := Real.pi_pos
  have hs := Real.strictMonoOn_sin.monotoneOn
    (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hx.1], hx.2⟩)
    (show y ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hy.1], hy.2⟩) hxy
  have hc := Real.strictAntiOn_cos.antitoneOn (show x ∈ Icc 0 π from ⟨hx.1, by linarith [hx.2]⟩)
    (show y ∈ Icc 0 π from ⟨hy.1, by linarith [hy.2]⟩) hxy
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (trig_nonneg_on_quadrant hx).2 hs hq) hγ)
    (Real.rpow_le_rpow (trig_nonneg_on_quadrant hy).1 hc hq)

private lemma exists_zero_on_Ioo {K : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K (Icc a b)) (ha : K a < 0) (hb : 0 < K b) :
    ∃ m ∈ Ioo a b, K m = 0 := by
  obtain ⟨m, hm, he⟩ := intermediate_value_Icc hab hK ⟨ha.le, hb.le⟩
  refine ⟨m, ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩, he⟩
  · intro hm'
    exact ha.ne (hm'.symm ▸ he)
  · intro hm'
    exact hb.ne' (hm' ▸ he)

private lemma lowP_continuous_forcing_sign {p γ t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    (γ * Real.cos t ^ (p - 2) - Real.sin t ^ (p - 2)) *
      (Real.cos t ^ (2 - p) * Real.sin t ^ (2 - p)) =
        γ * Real.sin t ^ (2 - p) - Real.cos t ^ (2 - p) := by
  have ⟨hc, hs⟩ := trig_pos_on_quadrant ht
  have hc' : Real.cos t ^ (p - 2) * Real.cos t ^ (2 - p) = 1 := by
    rw [← Real.rpow_add hc, show p - 2 + (2-p) = 0 by ring, Real.rpow_zero]
  have hs' : Real.sin t ^ (p - 2) * Real.sin t ^ (2 - p) = 1 := by
    rw [← Real.rpow_add hs, show p - 2 + (2-p) = 0 by ring, Real.rpow_zero]
  calc
    _ = γ * (Real.cos t ^ (p-2) * Real.cos t ^ (2-p)) * Real.sin t ^ (2-p) -
        Real.cos t ^ (2-p) * (Real.sin t ^ (p-2) * Real.sin t ^ (2-p)) := by ring
    _ = _ := by rw [hc', hs', mul_one, mul_one]

private lemma lowP_angular_forcing_inequalities {p γ t : ℝ} (hp : 1 < p)
    (ht : t ∈ Ioo 0 (π / 2)) :
    (angularPowerSecondDeriv p γ (-1) t + p^2 * angularPower p γ (-1) t ≤ 0 ↔
      γ * Real.sin t ^ (2 - p) - Real.cos t ^ (2 - p) ≤ 0) ∧
    (0 ≤ angularPowerSecondDeriv p γ (-1) t + p^2 * angularPower p γ (-1) t ↔
      0 ≤ γ * Real.sin t ^ (2 - p) - Real.cos t ^ (2 - p)) := by
  have ⟨hc, hs⟩ := trig_pos_on_quadrant ht
  have hd : 0 < Real.cos t ^ (2 - p) * Real.sin t ^ (2 - p) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hs _)
  have hp' : 0 < p * (p - 1) := by positivity
  have he := lowP_continuous_forcing_sign (p := p) (γ := γ) ht
  rw [← he]
  simp only [angularPowerSecondDeriv, sub_add_cancel, neg_one_mul, ← sub_eq_add_neg]
  constructor
  · constructor
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt fun h' => not_lt_of_ge h (mul_pos hp' h')) hd.le
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hp'.le
        (le_of_not_gt fun h' => not_lt_of_ge h (mul_pos h' hd))
  · constructor
    · intro h
      exact mul_nonneg (le_of_not_gt fun h' => not_lt_of_ge h
        (mul_neg_of_pos_of_neg hp' h')) hd.le
    · intro h
      exact mul_nonneg hp'.le (le_of_not_gt fun h' => not_lt_of_ge h
        (mul_neg_of_neg_of_pos h' hd))

private lemma exists_lowP_angular_forcing_switch {p c γ : ℝ} (hp : p < 2)
    (hc : c ∈ Ioo (π/4) (π/2)) (hγ : 1 < γ) :
    ∃ m ∈ Ioo 0 c,
      (∀ t ∈ Ioo 0 m, γ * Real.sin t ^ (2-p) - Real.cos t ^ (2-p) ≤ 0) ∧
      ∀ t ∈ Ioo m (π/2), 0 ≤ γ * Real.sin t ^ (2-p) - Real.cos t ^ (2-p) := by
  let K (t : ℝ) := γ * Real.sin t ^ (2-p) - Real.cos t ^ (2-p)
  have hq : 0 < 2-p := sub_pos.mpr hp
  have hK : Continuous K :=
    ((Real.continuous_sin.rpow_const (fun _ => Or.inr hq.le)).const_mul γ).sub
      (Real.continuous_cos.rpow_const (fun _ => Or.inr hq.le))
  have hK₀ : K 0 < 0 := by simp [K, Real.zero_rpow hq.ne']
  have hc0 : c ∈ Ioo 0 (π/2) := ⟨by linarith [Real.pi_pos, hc.1], hc.2⟩
  have hKc : 0 < K c := by
    have hh := strict_sin_cos_order hc
    have hn := (trig_pos_on_quadrant hc0).1
    have h := Real.rpow_lt_rpow hn.le hh hq
    have he := mul_le_mul_of_nonneg_right hγ.le
      (Real.rpow_nonneg (trig_pos_on_quadrant hc0).2.le (2-p))
    dsimp only [K]
    linarith
  obtain ⟨m, hm, hKm⟩ := exists_zero_on_Ioo hc0.1.le hK.continuousOn hK₀ hKc
  have hKm' := monotoneOn_sinPower_sub_cosPower hq.le (zero_le_one.trans hγ.le)
  have hmb : m ∈ Icc 0 (π/2) := ⟨hm.1.le, (hm.2.trans hc.2).le⟩
  refine ⟨m, hm, fun t ht => ?_, fun t ht => ?_⟩
  · exact (hKm' ⟨ht.1.le, (ht.2.trans_le hmb.2).le⟩ hmb ht.2.le).trans_eq hKm
  · exact hKm.symm.trans_le (hKm' hmb ⟨hm.1.le.trans ht.1.le, ht.2.le⟩ ht.1.le)

private lemma tan_quadrant_contact {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) :
    π/(2*p) ∈ Ioo (π/4) (π/2) := by
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

private lemma angularPowerWronskian_nonpos {p c γ : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (hc : c ∈ Ioo (π/4) (π/2)) (hpc : p * c = π / 2) (hγ : 1 < γ)
    (hFc : angularPower p γ (-1) c = 0) :
    (∀ x ∈ Ico 0 c,
      angularWronskian p (angularPower p γ (-1)) (angularPowerDeriv p γ (-1)) x ≤ 0) ∧
    (∀ x ∈ Ioc c (π/2),
      angularWronskian p (angularPower p γ (-1)) (angularPowerDeriv p γ (-1)) x ≤ 0) := by
  let F := angularPower p γ (-1)
  let F' := angularPowerDeriv p γ (-1)
  let F'' := angularPowerSecondDeriv p γ (-1)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc₀ : 0 < c := by linarith [hc.1, Real.pi_pos]
  obtain ⟨m, hm, hneg, hpos⟩ := exists_lowP_angular_forcing_switch hp₂ hc hγ
  have hm₁ (x : ℝ) (hx : x ∈ Ioo 0 m) : F'' x + p^2 * F x ≤ 0 :=
    (lowP_angular_forcing_inequalities hp ⟨hx.1, hx.2.trans (hm.2.trans hc.2)⟩).1.mpr (hneg x hx)
  have hm₂ (x : ℝ) (hx : x ∈ Ioo m (π/2)) : 0 ≤ F'' x + p^2 * F x :=
    (lowP_angular_forcing_inequalities hp ⟨hm.1.trans hx.1, hx.2⟩).2.mpr (hpos x hx)
  have hWl := angularWronskian_nonpos_before_contact hp₀ hpc hm
    (continuous_angularPower hp₀.le).continuousOn (continuous_angularPowerDeriv hp).continuousOn
    (fun x hx => hasDerivAt_angularPower hp (Icc_subset_Icc_right hc.2.le hx))
    (fun x hx => hasDerivAt_angularPowerDeriv ⟨hx.1, hx.2.trans hc.2⟩)
    (angularPowerDeriv_zero hp) hFc hm₁ (fun x hx => hm₂ x ⟨hx.1, hx.2.trans hc.2⟩)
  have hπ : p * (π/2) < π := by nlinarith [Real.pi_pos]
  have hWr : ∀ x ∈ Ioc c (π/2), angularWronskian p F F' x ≤ 0 := by
    have hw := angularWronskian_antitoneOn (p := p) (continuous_angularPower hp₀.le).continuousOn
      (continuous_angularPowerDeriv hp).continuousOn
      (fun x hx => hasDerivAt_angularPower hp ⟨hc₀.le.trans hx.1.le, hx.2.le⟩)
      (fun x hx => hasDerivAt_angularPowerDeriv ⟨hc₀.trans hx.1, hx.2⟩)
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos (hm₂ x ⟨hm.2.trans hx.1, hx.2⟩)
        (cos_neg_after_contact hp₀ hpc hπ ⟨hx.1, hx.2.le⟩).le)
    intro x hx
    exact (hw ⟨le_rfl, hc.2.le⟩ ⟨hx.1.le, hx.2⟩ hx.1.le).trans_eq
      (by change angularWronskian p F F' c = 0; simp [angularWronskian, hpc, F, hFc])
  exact ⟨hWl, hWr⟩

/-- Pichorides' scalar trigonometric inequality in the range `1 < p < 2`. -/
theorem pichorides_angular_lower_bound {p t : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (ht : t ∈ Icc 0 (π/2)) :
    (Real.sin (π/(2*p)) ^ (p - 1) / Real.cos (π/(2*p))) * Real.cos (p*t) ≤
      Real.tan (π/(2*p)) ^ p * Real.cos t ^ p - Real.sin t ^ p := by
  let c := π/(2*p)
  let γ := Real.tan c ^ p
  let α := Real.sin c ^ (p - 1) / Real.cos c
  let F := angularPower p γ (-1)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc : c ∈ Ioo (π/4) (π/2) := tan_quadrant_contact hp hp₂
  have hc₀ : 0 < c := by linarith [hc.1, Real.pi_pos]
  have hpc : p*c = π/2 := by dsimp only [c]; field_simp [hp₀.ne']
  have hcq : c ∈ Ioo 0 (π/2) := ⟨hc₀, hc.2⟩
  have ⟨hcos, hsin⟩ := trig_pos_on_quadrant hcq
  have hγ : 1 < γ := by
    apply Real.one_lt_rpow _ hp₀
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos, one_mul]
    exact strict_sin_cos_order hc
  have hContact : γ * Real.cos c ^ p + (-1) * Real.sin c ^ p = 0 := by
    dsimp only [γ]
    rw [Real.tan_eq_sin_div_cos, Real.div_rpow hsin.le hcos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hcos _).ne', neg_one_mul, add_neg_cancel]
  have hFc : F c = 0 := by
    simpa only [F, angularPower, abs_of_pos hcos, abs_of_pos hsin] using hContact
  have hF'c : HasDerivAt F (-p * α) c := by
    have h := hasDerivAt_angularPower (a := γ) (b := -1) hp (Ioo_subset_Icc_self hcq)
    rw [angularPower_contact_deriv hcos hsin hContact] at h
    convert h using 1
    dsimp only [α]
    ring
  have ⟨hWl, hWr⟩ := angularPowerWronskian_nonpos hp hp₂ hc hpc hγ hFc
  have hπ : p * (π/2) < π := by nlinarith [Real.pi_pos]
  have H : α * Real.cos (p*t) ≤ F t := by
    rcases le_total t c with htc | hct
    · exact left_cos_minorant_of_angularWronskian_nonpos hp₀ hc₀ hpc hFc
        (continuous_angularPower hp₀.le).continuousOn
        (fun x hx => hasDerivAt_angularPower hp ⟨hx.1, hx.2.le.trans hc.2.le⟩) hF'c hWl
        _ ⟨ht.1, htc⟩
    · exact right_cos_minorant_of_angularWronskian_nonpos hp₀ hpc hπ hFc
        (continuous_angularPower hp₀.le).continuousOn
        (fun x hx => hasDerivAt_angularPower hp ⟨hc₀.le.trans hx.1.le, hx.2⟩)
        hF'c hWr _ ⟨hct, ht.2⟩
  have ⟨hct, hst⟩ := trig_nonneg_on_quadrant ht
  simpa only [F, angularPower, α, γ, c, abs_of_nonneg hct, abs_of_nonneg hst,
    neg_one_mul, sub_eq_add_neg] using H

end Real
