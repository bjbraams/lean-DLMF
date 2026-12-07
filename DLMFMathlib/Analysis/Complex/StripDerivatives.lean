/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivative bounds on horizontal half-strips

A complex differentiable function bounded at the infinite end of a closed horizontal
half-strip has bounded derivative on every strictly narrower half-strip. The center and
widths are arbitrary, and empty strips are allowed. The target is any complex normed
space; no completeness is needed for the first derivative.

The proof uses Mathlib's Cauchy derivative estimate on a fixed-radius disc contained in
the wider strip. Differentiability is needed only in the open wider half-strip.

The exponential version preserves a weight `exp (-k * Re z)` under differentiation
on every narrower strip. Integration along horizontal rays recovers the same weight
for a function tending to zero when its derivative satisfies that weight.
-/

public noncomputable section
open Filter Set Asymptotics Metric MeasureTheory
open scoped Topology
namespace Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A complex differentiable function which is eventually bounded on a horizontal
half-strip has an eventually bounded derivative on every strictly narrower half-strip.
No completeness of the target is required. Empty strips are allowed. -/
theorem isBigO_deriv_one_halfStrip {f : ℂ → E} {a b c R₀ : ℝ} (hba : b < a)
    (hf : DifferentiableOn ℂ f {z : ℂ | R₀ < z.re ∧ |z.im - c| < a})
    (hO : f =O[comap (fun z : ℂ => z.re) atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ a}]
      (fun _ : ℂ => (1 : ℝ))) :
    deriv f =O[comap (fun z : ℂ => z.re) atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}]
      (fun _ : ℂ => (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hO.isBigOWith
  have hb := hC.bound
  simp only [norm_one, mul_one] at hb
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_comap.mp (eventually_inf_principal.mp hb))
  let r := (a - b) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hmargin : b + r < a := by dsimp only [r]; linarith
  apply IsBigO.of_bound (C / r)
  rw [eventually_inf_principal, eventually_comap]
  filter_upwards [eventually_ge_atTop (max R₀ R + r + 1)] with x hx z hzx hzb
  rw [← hzx] at hx
  simp only [norm_one, mul_one]
  have hdisk (w : ℂ) (hw : w ∈ closedBall z r) :
      R₀ < w.re ∧ |w.im - c| < a ∧ R ≤ w.re := by
    have hdist : ‖w - z‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have hreal : |w.re - z.re| ≤ r := by
      simpa only [sub_re] using (abs_re_le_norm (w - z)).trans hdist
    have himag : |w.im - z.im| ≤ r := by
      simpa only [sub_im] using (abs_im_le_norm (w - z)).trans hdist
    have hreal' := abs_le.mp hreal
    have himag' := abs_le.mp himag
    have hz' := abs_le.mp hzb
    have him : |w.im - c| ≤ b + r := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith [le_max_left R₀ R], him.trans_lt hmargin,
      by linarith [le_max_right R₀ R]⟩
  apply norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball (fun w hw => ⟨(hdisk w hw).1, (hdisk w hw).2.1⟩))
  intro w hw
  have hw' := hdisk w (sphere_subset_closedBall hw)
  exact hR w.re hw'.2.2 w rfl hw'.2.1.le

/-- An exponential bound on a differentiable function at the infinite end of a horizontal
half-strip gives the same exponential bound on its derivative on every narrower strip. -/
theorem isBigO_deriv_exp_halfStrip {f : ℂ → ℂ} {a b c R₀ : ℝ} (hba : b < a) (k : ℝ)
    (hf : DifferentiableOn ℂ f {z : ℂ | R₀ < z.re ∧ |z.im - c| < a})
    (hO : f =O[comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ a}]
      (fun z : ℂ => Real.exp (-k * z.re))) :
    deriv f =O[comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}]
      (fun z : ℂ => Real.exp (-k * z.re)) := by
  let lA := comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ a}
  let lB := comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}
  let W := fun z : ℂ => exp ((k : ℂ) * z)
  let g := fun z => f z * W z
  have hw (z : ℂ) : ‖W z‖ = Real.exp (k * z.re) := by simp [W, norm_exp, mul_re]
  have he (z : ℂ) : Real.exp (-k * z.re) * ‖W z‖ = 1 := by
    rw [hw, ← Real.exp_add, show -k * z.re + k * z.re = 0 by ring, Real.exp_zero]
  obtain ⟨C, hC⟩ := hO.isBigOWith
  have hg : g =O[lA] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound C
    filter_upwards [hC.bound] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hz
    dsimp only [g]
    rw [norm_mul, norm_one, mul_one, ← mul_one C, ← he z, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hW (z : ℂ) : HasDerivAt W ((k : ℂ) * W z) z := by
    exact ((hasDerivAt_id z).const_mul (k : ℂ)).cexp.congr_deriv (by simp [W, mul_comm])
  have hgd : DifferentiableOn ℂ g {z : ℂ | R₀ < z.re ∧ |z.im - c| < a} :=
    hf.mul (fun z _ => (hW z).differentiableAt.differentiableWithinAt)
  have hdg : deriv g =O[lB] (fun _ => (1 : ℝ)) :=
    isBigO_deriv_one_halfStrip hba hgd hg
  obtain ⟨D, hD⟩ := hdg.isBigOWith
  have hweak : lB ≤ lA := inf_le_inf_left _ (Filter.principal_mono.mpr fun _ hz => hz.trans hba.le)
  have hRe : Tendsto Complex.re (comap Complex.re atTop) atTop := Filter.map_comap_le
  have here : ∀ᶠ z in lB, R₀ < z.re :=
    (hRe.eventually (eventually_gt_atTop R₀)).filter_mono inf_le_left
  have heim : ∀ᶠ z : ℂ in lB, |z.im - c| ≤ b :=
    (Filter.eventually_principal.mpr fun _ hz => hz).filter_mono inf_le_right
  have hopen : IsOpen {z : ℂ | R₀ < z.re ∧ |z.im - c| < a} :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt ((continuous_im.sub continuous_const).abs) continuous_const)
  apply IsBigO.of_bound (D + ‖(k : ℂ)‖ * C)
  filter_upwards [hD.bound, hC.bound.filter_mono hweak, here, heim] with z hDz hCz hz hz'
  have hfz := (hf z ⟨hz, hz'.trans_lt hba⟩).differentiableAt (hopen.mem_nhds ⟨hz, hz'.trans_lt hba⟩)
  have hd := (hfz.hasDerivAt.mul (hW z)).deriv
  have hderiv : deriv f z = deriv g z * exp (-(k : ℂ) * z) - (k : ℂ) * f z := by
    rw [show -(k : ℂ) * z = -((k : ℂ) * z) by ring, exp_neg]
    change _ = deriv g z * (W z)⁻¹ - _
    rw [show deriv g z = _ by exact hd]
    field_simp [show W z ≠ 0 from exp_ne_zero _]
    ring
  have hnorm : ‖exp (-(k : ℂ) * z)‖ = Real.exp (-k * z.re) := by simp [norm_exp, mul_re]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hCz ⊢
  simp only [norm_one, mul_one] at hDz
  rw [hderiv]
  calc
    _ ≤ ‖deriv g z * exp (-(k : ℂ) * z)‖ + ‖(k : ℂ) * f z‖ := norm_sub_le _ _
    _ ≤ D * Real.exp (-k * z.re) + ‖(k : ℂ)‖ * (C * Real.exp (-k * z.re)) := by
      rw [norm_mul, norm_mul, hnorm]
      gcongr
    _ = _ := by ring

/-- If a differentiable function tends to zero on a horizontal half-strip and its derivative is
exponentially small there, the function satisfies the same exponential bound. -/
theorem isBigO_exp_halfStrip_of_deriv {f : ℂ → ℂ} {b c R₀ k : ℝ} (hk : 0 < k)
    (hf : DifferentiableOn ℂ f {z : ℂ | R₀ < z.re})
    (hlim : Tendsto f (comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}) (𝓝 0))
    (hO : deriv f =O[comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}]
      (fun z : ℂ => Real.exp (-k * z.re))) :
    f =O[comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}]
      (fun z : ℂ => Real.exp (-k * z.re)) := by
  let l := comap Complex.re atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}
  obtain ⟨C, hC⟩ := hO.isBigOWith
  have hb := hC.bound
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_comap.mp (eventually_inf_principal.mp hb))
  apply IsBigO.of_bound (C / k)
  rw [eventually_inf_principal, eventually_comap]
  filter_upwards [eventually_gt_atTop (max R₀ R)] with x hx z hzx hz
  let p := fun t : ℝ => (t : ℂ) + z.im * I
  have hpre (t : ℝ) : (p t).re = t := by simp [p, mul_re]
  have hpim (t : ℝ) : (p t).im = z.im := by simp [p, mul_im]
  have hpx : p x = z := Complex.ext (by rw [hpre, hzx]) (hpim x)
  have hpcont : Continuous p := by dsimp [p]; fun_prop
  have hp : Tendsto p atTop l := by
    rw [tendsto_inf, tendsto_comap_iff, tendsto_principal]
    exact ⟨(tendsto_id : Tendsto (@id ℝ) atTop atTop).congr (fun t => (hpre t).symm),
      Filter.Eventually.of_forall fun t => by simpa only [mem_ofPred_eq, hpim] using hz⟩
  let F := f ∘ p
  let G := fun t => deriv f (p t)
  have hopen : IsOpen {w : ℂ | R₀ < w.re} := isOpen_lt continuous_const continuous_re
  have hF (t : ℝ) (ht : x ≤ t) : HasDerivAt F (G t) t := by
    have ht' : p t ∈ {w : ℂ | R₀ < w.re} := by
      change R₀ < (p t).re
      rw [hpre]
      linarith [le_max_left R₀ R]
    have hd := (hf _ ht').differentiableAt (hopen.mem_nhds ht')
    simpa [F, G, p, Function.comp_def] using
      (hd.hasDerivAt.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const ((z.im : ℂ) * I))).comp_ofReal
  have hGc (t : ℝ) (ht : x ≤ t) : ContinuousAt G t := by
    have ht' : p t ∈ {w : ℂ | R₀ < w.re} := by
      change R₀ < (p t).re
      rw [hpre]
      linarith [le_max_left R₀ R]
    exact (((hf.analyticOnNhd hopen).deriv _ ht').continuousAt).comp hpcont.continuousAt
  let E := fun t : ℝ => C * Real.exp (-k * t)
  let A := fun t : ℝ => (-C / k) * Real.exp (-k * t)
  have hA (t : ℝ) : HasDerivAt A (E t) t := by
    refine (((hasDerivAt_id t).const_mul (-k)).exp.const_mul (-C / k)).congr_deriv ?_
    dsimp [E]
    field_simp [hk.ne']
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hbound (y : ℝ) (hy : x ≤ y) : ‖F y - F x‖ ≤ A y - A x := by
    have hGcont : ContinuousOn G (uIcc x y) := fun t ht =>
      (hGc t ((uIcc_of_le hy ▸ ht).1)).continuousWithinAt
    have hGi : IntervalIntegrable G volume x y := hGcont.intervalIntegrable
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF t (uIcc_of_le hy ▸ ht).1) hGi,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hA t)
        (hE.intervalIntegrable x y)]
    refine (intervalIntegral.norm_integral_le_integral_norm hy).trans
      (intervalIntegral.integral_mono_on hy hGi.norm (hE.intervalIntegrable x y) ?_)
    intro t ht
    simpa only [G, E, hpre] using
      hR t (by linarith [ht.1, le_max_right R₀ R]) (p t) (hpre t)
        (by simpa only [mem_ofPred_eq, hpim] using hz)
  have hF0 : Tendsto F atTop (𝓝 0) := hlim.comp hp
  have hA0 : Tendsto A atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => k * t) atTop atTop := tendsto_id.const_mul_atTop hk
    simpa only [A, Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (-C / k)
  have h := le_of_tendsto_of_tendsto ((hF0.sub_const (F x)).norm) (hA0.sub_const (A x))
    ((eventually_ge_atTop x).mono fun y hy => hbound y hy)
  simpa only [zero_sub, norm_neg, F, Function.comp_apply, hpx, A, E,
    neg_div, neg_mul, neg_neg, hzx, Real.norm_of_nonneg (Real.exp_pos _).le] using h

end Complex
