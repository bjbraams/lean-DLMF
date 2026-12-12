/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Fourier.Pichorides.HalfPlaneIntegrals
import DLMFMathlib.Analysis.Fourier.Pichorides.Angular
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# The sharp bound for real conjugate Poisson integrals

The folded complex power gives a homogeneous subharmonic minorant. Comparing it with
the Poisson integral of its boundary values shows that its integral on a horizontal
line is nonnegative. Combined with the scalar Pichorides inequality, this yields
the sharp bound for real data when `1 < p < 2`.
-/

public noncomputable section

set_option maxHeartbeats 1500000

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Pointwise Real Topology

namespace Complex

private def reflectIntoRightHalfPlane (z : ℂ) : ℂ := ⟨|z.re|, z.im⟩

private lemma norm_reflectIntoRightHalfPlane (z : ℂ) : ‖reflectIntoRightHalfPlane z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, reflectIntoRightHalfPlane, abs_mul_abs_self]

private def pichoridesMinorant (p : ℝ) (z : ℂ) : ℝ :=
  ((reflectIntoRightHalfPlane z) ^ (p : ℂ)).re

private lemma continuous_pichoridesMinorant {p : ℝ} (hp : 0 < p) :
    Continuous (pichoridesMinorant p) := by
  have he (z : ℂ) : reflectIntoRightHalfPlane z = ((|z.re| : ℝ) : ℂ) + (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [reflectIntoRightHalfPlane, Complex.mul_re, Complex.mul_im]
  have h : Continuous reflectIntoRightHalfPlane := by
    rw [show reflectIntoRightHalfPlane = fun z : ℂ =>
      ((|z.re| : ℝ) : ℂ) + (z.im : ℂ) * I from funext he]
    fun_prop
  rw [continuous_iff_continuousAt]
  intro z
  have he : 0 ≤ (reflectIntoRightHalfPlane z).re := abs_nonneg _
  have hc := Complex.continuousAt_cpow_const_of_re_pos (w := (p : ℂ)) (Or.inl he)
    (by simpa only [Complex.ofReal_re] using hp)
  exact (Complex.continuous_re.continuousAt.comp hc).comp (h.continuousAt (x := z))

private lemma re_cpow_real_eq_polar {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    (z ^ (p : ℂ)).re = ‖z‖ ^ p * Real.cos (p * |z.arg|) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_zero, zero_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1
  rcases le_total 0 z.arg with h | h
  · rw [abs_of_nonneg h, mul_comm z.arg]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg, mul_comm z.arg]

private lemma abs_arg_eq_of_re_eq_of_norm_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hre : z.re = w.re) (hnorm : ‖z‖ = ‖w‖) : |z.arg| = |w.arg| := by
  apply Real.strictAntiOn_cos.injOn
    (show |z.arg| ∈ Icc 0 π from ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩)
    (show |w.arg| ∈ Icc 0 π from ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩)
  rw [Real.cos_abs, Real.cos_abs, Complex.cos_arg hz, Complex.cos_arg hw, hre, hnorm]

private lemma abs_arg_neg_eq_pi_sub_abs_arg {z : ℂ} (hz : z ≠ 0) :
    |(-z).arg| = π - |z.arg| := by
  apply Real.strictAntiOn_cos.injOn
    (show |(-z).arg| ∈ Icc 0 π from ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩)
    (show π - |z.arg| ∈ Icc 0 π from
      ⟨sub_nonneg.mpr (Complex.abs_arg_le_pi _), sub_le_self _ (abs_nonneg _)⟩)
  rw [Real.cos_abs, Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg (neg_ne_zero.mpr hz),
    Complex.cos_arg hz, norm_neg, Complex.neg_re, neg_div]

private lemma pichoridesMinorant_eq_re_cpow_of_nonneg_re {p : ℝ} {z : ℂ} (hz : 0 ≤ z.re) :
    pichoridesMinorant p z = (z ^ (p : ℂ)).re := by
  have he : reflectIntoRightHalfPlane z = z := by
    apply Complex.ext <;> simp [reflectIntoRightHalfPlane, abs_of_nonneg hz]
  rw [pichoridesMinorant, he]

private lemma pichoridesMinorant_eq_re_neg_cpow_of_nonpos_re {p : ℝ} {z : ℂ} (hz : z.re ≤ 0) :
    pichoridesMinorant p z = ((-z) ^ (p : ℂ)).re := by
  by_cases h : z = 0
  · subst z
    simpa using pichoridesMinorant_eq_re_cpow_of_nonneg_re (p := p) (z := 0) (by simp)
  have hn := norm_reflectIntoRightHalfPlane z
  have hF : reflectIntoRightHalfPlane z ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hn
    exact h (norm_eq_zero.mp hn.symm)
  have harg := abs_arg_eq_of_re_eq_of_norm_eq hF (neg_ne_zero.mpr h)
    (by simp [reflectIntoRightHalfPlane, abs_of_nonpos hz]) (hn.trans (norm_neg z).symm)
  rw [pichoridesMinorant, re_cpow_real_eq_polar hF, re_cpow_real_eq_polar (neg_ne_zero.mpr h),
    harg, hn, norm_neg]

private lemma cos_mul_angle_sub_reflection_nonneg {p t : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (ht : t ∈ Icc 0 (π/2)) : Real.cos (p*(π-t)) ≤ Real.cos (p*t) := by
  let center := p*(π/2)
  let d := p*(π/2-t)
  have hd : 0 ≤ d := mul_nonneg hp.le (sub_nonneg.mpr ht.2)
  have hc : center < π := by dsimp only [center]; nlinarith [Real.pi_pos]
  have hdc : d ≤ center := by dsimp only [d, center]; gcongr; linarith [ht.1]
  have hs : 0 ≤ Real.sin center :=
    Real.sin_nonneg_of_mem_Icc ⟨by dsimp only [center]; positivity, hc.le⟩
  have hd' : 0 ≤ Real.sin d := Real.sin_nonneg_of_mem_Icc ⟨hd, hdc.trans hc.le⟩
  rw [show p*(π-t) = center + d by dsimp only [center, d]; ring,
    show p*t = center - d by dsimp only [center, d]; ring, Real.cos_add, Real.cos_sub]
  linarith [mul_nonneg hs hd']

private lemma re_neg_cpow_le_re_cpow_of_nonneg_re {p : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    {z : ℂ} (h : 0 ≤ z.re) : ((-z) ^ (p : ℂ)).re ≤ (z ^ (p : ℂ)).re := by
  by_cases hz : z = 0
  · simp [hz]
  have harg : |z.arg| ∈ Icc 0 (π/2) := ⟨abs_nonneg _, Complex.abs_arg_le_pi_div_two_iff.mpr h⟩
  rw [re_cpow_real_eq_polar (neg_ne_zero.mpr hz), re_cpow_real_eq_polar hz,
    norm_neg, abs_arg_neg_eq_pi_sub_abs_arg hz]
  exact mul_le_mul_of_nonneg_left (cos_mul_angle_sub_reflection_nonneg hp hp₂ harg) (by positivity)

private lemma le_pichoridesMinorant_left {p : ℝ} (hp : 0 < p) (hp₂ : p < 2) (z : ℂ) :
    (z ^ (p : ℂ)).re ≤ pichoridesMinorant p z := by
  rcases le_total 0 z.re with hz | hz
  · rw [pichoridesMinorant_eq_re_cpow_of_nonneg_re hz]
  · rw [pichoridesMinorant_eq_re_neg_cpow_of_nonpos_re hz]
    simpa only [neg_neg] using re_neg_cpow_le_re_cpow_of_nonneg_re hp hp₂ (z := -z)
      (by simpa only [Complex.neg_re, neg_nonneg] using hz)

private lemma le_pichoridesMinorant_right {p : ℝ} (hp : 0 < p) (hp₂ : p < 2) (z : ℂ) :
    ((-z) ^ (p : ℂ)).re ≤ pichoridesMinorant p z := by
  rcases le_total 0 z.re with hz | hz
  · rw [pichoridesMinorant_eq_re_cpow_of_nonneg_re hz]
    exact re_neg_cpow_le_re_cpow_of_nonneg_re hp hp₂ hz
  · rw [pichoridesMinorant_eq_re_neg_cpow_of_nonpos_re hz]

private lemma pichoridesMinorant_zero {p : ℝ} (hp : 0 < p) : pichoridesMinorant p 0 = 0 := by
  rw [pichoridesMinorant_eq_re_cpow_of_nonneg_re (by simp), zero_cpow]
  · simp
  · exact ofReal_ne_zero.mpr hp.ne'

private lemma pichoridesMinorant_pos_ofReal {p t : ℝ} (ht : 0 < t) :
    0 < pichoridesMinorant p (t : ℂ) := by
  rw [pichoridesMinorant_eq_re_cpow_of_nonneg_re (by simpa only [ofReal_re] using ht.le),
    ← Complex.ofReal_cpow ht.le, ofReal_re]
  exact Real.rpow_pos_of_pos ht _

private lemma pichoridesMinorant_pos_neg_ofReal {p t : ℝ} (ht : 0 < t) :
    0 < pichoridesMinorant p (-(t : ℂ)) := by
  rw [pichoridesMinorant_eq_re_neg_cpow_of_nonpos_re (by simpa only [neg_re, ofReal_re,
    neg_nonpos] using ht.le), neg_neg, ← Complex.ofReal_cpow ht.le, ofReal_re]
  exact Real.rpow_pos_of_pos ht _

private lemma mem_slitPlane_of_nonneg_re_of_ne_zero {z : ℂ} (hre : 0 ≤ z.re) (hz : z ≠ 0) :
    z ∈ slitPlane := by
  by_cases h : 0 < z.re
  · exact Or.inl h
  · exact Or.inr fun hi => hz (Complex.ext
      (by simpa only [zero_re] using le_antisymm (le_of_not_gt h) hre)
      (by simpa only [zero_im] using hi))

private lemma lowP_re_cpow_harmonic_subdomain {F : ℂ → ℂ} {s : Set ℂ} {x : ℂ} {p : ℝ}
    (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s) (hx : x ∈ s) (hslit : F x ∈ slitPlane) :
    ∃ V ⊆ s, IsOpen V ∧ x ∈ V ∧ HarmonicOnNhd (fun w => ((F w) ^ (p : ℂ)).re) V := by
  let V := s ∩ F ⁻¹' slitPlane
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun w hw =>
    inter_mem (hs.mem_nhds hw.1) ((hF w hw.1).continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds hw.2))
  have hd : DifferentiableOn ℂ (fun w => (F w) ^ (p : ℂ)) V :=
    (hF.differentiableOn.mono inter_subset_left).cpow_const fun w hw => hw.2
  exact ⟨V, inter_subset_left, hV, ⟨hx, hslit⟩, fun w hw =>
    (hd.analyticAt (hV.mem_nhds hw)).harmonicAt_re⟩

private lemma lowP_subharmonic_support_of_ne_zero {F : ℂ → ℂ} {s : Set ℂ} {x : ℂ} {p : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s) (hx : x ∈ s)
    (h0 : F x ≠ 0) : ∃ V ⊆ s, IsOpen V ∧ x ∈ V ∧ ∃ v : ℂ → ℝ,
      TauCeti.SubharmonicOn v V ∧ v x = pichoridesMinorant p (F x) ∧
        ∀ w ∈ V, v w ≤ pichoridesMinorant p (F w) := by
  rcases le_total 0 (F x).re with hre | hre
  · obtain ⟨V, hVs, hV, hxV, hv⟩ := lowP_re_cpow_harmonic_subdomain (p := p) hs hF hx
      (mem_slitPlane_of_nonneg_re_of_ne_zero hre h0)
    exact ⟨V, hVs, hV, hxV, _, hv.subharmonicOn,
      (pichoridesMinorant_eq_re_cpow_of_nonneg_re hre).symm,
      fun w _ => le_pichoridesMinorant_left hp hp₂ (F w)⟩
  · have hs' : -F x ∈ slitPlane := mem_slitPlane_of_nonneg_re_of_ne_zero
      (by simpa only [neg_re, neg_nonneg] using hre) (neg_ne_zero.mpr h0)
    obtain ⟨V, hVs, hV, hxV, hv⟩ := lowP_re_cpow_harmonic_subdomain (p := p) hs hF.neg hx hs'
    exact ⟨V, hVs, hV, hxV, _, hv.subharmonicOn,
      (pichoridesMinorant_eq_re_neg_cpow_of_nonpos_re hre).symm,
      fun w _ => le_pichoridesMinorant_right hp hp₂ (F w)⟩

private lemma lowP_subharmonicOn_max_shifted {F : ℂ → ℂ} {s : Set ℂ} {p ε : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hε : 0 < ε) (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s) :
    TauCeti.SubharmonicOn (fun w => max (pichoridesMinorant p (F w + ε))
      (pichoridesMinorant p (F w - ε))) s := by
  let F₁ : ℂ → ℂ := fun w => F w + ε
  let F₂ : ℂ → ℂ := fun w => F w - ε
  let v : ℂ → ℝ := fun w => max (pichoridesMinorant p (F₁ w)) (pichoridesMinorant p (F₂ w))
  have hF₁ : AnalyticOnNhd ℂ F₁ s := hF.add analyticOnNhd_const
  have hF₂ : AnalyticOnNhd ℂ F₂ s := hF.sub analyticOnNhd_const
  have hC := continuous_pichoridesMinorant hp
  have hv : ContinuousOn v s := by
    change ContinuousOn (fun w => max (pichoridesMinorant p (F₁ w))
      (pichoridesMinorant p (F₂ w))) s
    apply ContinuousOn.sup
    · exact hC.comp_continuousOn hF₁.continuousOn
    · exact hC.comp_continuousOn hF₂.continuousOn
  refine ⟨hv, fun x hx => ?_⟩
  rcases le_total (pichoridesMinorant p (F₂ x)) (pichoridesMinorant p (F₁ x)) with h | h
  · have hn : F₁ x ≠ 0 := by
      intro h₁
      have he : F₂ x = -((2 * ε : ℝ) : ℂ) := by
        change F x + (ε : ℂ) = 0 at h₁
        change F x - (ε : ℂ) = _
        push_cast
        linear_combination h₁
      rw [h₁, pichoridesMinorant_zero hp, he] at h
      exact (not_lt_of_ge h) (pichoridesMinorant_pos_neg_ofReal (by positivity))
    obtain ⟨V, hVs, hV, hxV, u, hu, hux, huv⟩ := lowP_subharmonic_support_of_ne_zero
      hp hp₂ hs hF₁ hx hn
    exact hu.frequently_le_setAverage_of_le hV (hv.mono hVs)
      (fun w hw => (huv w hw).trans (le_max_left _ _)) hxV ((max_eq_left h).trans hux.symm)
  · have hn : F₂ x ≠ 0 := by
      intro h₂
      have he : F₁ x = ((2 * ε : ℝ) : ℂ) := by
        change F x - (ε : ℂ) = 0 at h₂
        change F x + (ε : ℂ) = _
        push_cast
        linear_combination h₂
      rw [h₂, pichoridesMinorant_zero hp, he] at h
      exact (not_lt_of_ge h) (pichoridesMinorant_pos_ofReal (by positivity))
    obtain ⟨V, hVs, hV, hxV, u, hu, hux, huv⟩ := lowP_subharmonic_support_of_ne_zero
      hp hp₂ hs hF₂ hx hn
    exact hu.frequently_le_setAverage_of_le hV (hv.mono hVs)
      (fun w hw => (huv w hw).trans (le_max_right _ _)) hxV ((max_eq_right h).trans hux.symm)

private lemma abs_pichoridesMinorant_le {p : ℝ} (hp : 0 < p) (z : ℂ) :
    |pichoridesMinorant p z| ≤ ‖z‖ ^ p := by
  by_cases hz : z = 0
  · rw [hz, pichoridesMinorant_zero hp, abs_zero]
    positivity
  have hn := norm_reflectIntoRightHalfPlane z
  have hF : reflectIntoRightHalfPlane z ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact hz (norm_eq_zero.mp hn.symm)
  rw [pichoridesMinorant, re_cpow_real_eq_polar hF, hn, abs_mul, abs_of_nonneg (by positivity)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)

private def closedHalfPlane : Set ℂ := {z | 0 ≤ z.im}

private lemma continuousOn_of_analyticOnNhd_closedHalfPlane {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F closedHalfPlane) : ContinuousOn F closedHalfPlane := hF.continuousOn

private lemma abs_sub_shiftedMinorant_le {F : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    {K : Set ℂ} (hK : IsCompact K) (hF : ContinuousOn F K) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K,
      |max (pichoridesMinorant p (F z + (ε : ℂ))) (pichoridesMinorant p (F z - (ε : ℂ))) -
        pichoridesMinorant p (F z)| ≤ η := by
  let L : Set ℂ := F '' K + closedBall (0 : ℂ) 1
  have hL : IsCompact L := (hK.image_of_continuousOn hF).add (isCompact_closedBall _ _)
  have hc := hL.uniformContinuousOn_of_continuous (continuous_pichoridesMinorant hp).continuousOn
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp hc η hη
  let ε := min δ 1 / 2
  have hε : 0 < ε := half_pos (lt_min hδ zero_lt_one)
  have hεδ : ε < δ := by dsimp [ε]; linarith [min_le_left δ (1 : ℝ)]
  have hε₁ : ε ≤ 1 := by dsimp [ε]; linarith [min_le_right δ (1 : ℝ)]
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hzL : F z ∈ L := by
    refine ⟨F z, mem_image_of_mem F hz, 0, mem_closedBall_self zero_le_one, add_zero _⟩
  have ha : F z + (ε : ℂ) ∈ L := by
    refine ⟨F z, mem_image_of_mem F hz, (ε : ℂ), ?_, rfl⟩
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε] using hε₁
  have hb : F z - (ε : ℂ) ∈ L := by
    refine ⟨F z, mem_image_of_mem F hz, -(ε : ℂ), ?_, sub_eq_add_neg _ _ |>.symm⟩
    simpa only [mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε] using hε₁
  have hda : dist (F z + (ε : ℂ)) (F z) < δ := by
    rwa [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hdb : dist (F z - (ε : ℂ)) (F z) < δ := by
    rw [dist_eq_norm, show F z - (ε : ℂ) - F z = -(ε : ℂ) by abel,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact hεδ
  have h₁ := hnear _ ha _ hzL hda
  have h₂ := hnear _ hb _ hzL hdb
  rw [Real.dist_eq] at h₁ h₂
  rw [abs_le]
  refine ⟨(abs_lt.mp h₁).1.le.trans (sub_le_sub_right (le_max_left _ _) _), ?_⟩
  rw [sub_le_iff_le_add, max_le_iff]
  exact ⟨by linarith [(abs_lt.mp h₁).2], by linarith [(abs_lt.mp h₂).2]⟩

private lemma pichoridesMinorant_le_halfPlanePoisson_of_radius {F : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hF : AnalyticOnNhd ℂ F closedHalfPlane)
    {v : ℝ → ℝ} (hv : ∀ t : ℝ, v t = pichoridesMinorant p (F t))
    (hvcont : Continuous v) {B : ℝ} (hB : ∀ t, |v t| ≤ B) (hvi : Integrable v)
    {η R : ℝ} (hη' : 0 < η / 4)
    (hM : ∀ w, 0 ≤ w.im → R ≤ ‖w‖ → |pichoridesMinorant p (F w)| ≤ η / 4)
    (hP : ∀ w, 0 ≤ w.im → R ≤ ‖w‖ → |halfPlanePoisson v w| ≤ η / 4)
    {z : ℂ} (hz : 0 < z.im) (hzR : ‖z‖ < R) :
    pichoridesMinorant p (F z) ≤ halfPlanePoisson v z + η := by
  let U := ball (0 : ℂ) R ∩ {w : ℂ | 0 < w.im}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hhalf : closure U ⊆ closedHalfPlane :=
    closure_minimal (fun w hw => show 0 ≤ w.im from (show 0 < w.im from hw.2).le)
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨ε, hε, he⟩ := abs_sub_shiftedMinorant_le hp hK (hF.continuousOn.mono hhalf) hη'
  let u (w : ℂ) := max (pichoridesMinorant p (F w + (ε : ℂ)))
    (pichoridesMinorant p (F w - (ε : ℂ)))
  let H (w : ℂ) := halfPlanePoisson v w + 3 * η / 4
  have hu : TauCeti.SubharmonicOn u U :=
    lowP_subharmonicOn_max_shifted hp hp₂ hε hU (hF.mono (subset_closure.trans hhalf))
  have huc : ContinuousOn u (closure U) := by
    apply ContinuousOn.sup
    · exact (continuous_pichoridesMinorant hp).comp_continuousOn
        ((hF.continuousOn.mono hhalf).add continuousOn_const)
    · exact (continuous_pichoridesMinorant hp).comp_continuousOn
        ((hF.continuousOn.mono hhalf).sub continuousOn_const)
  have hH : HarmonicOnNhd H U := ((halfPlanePoisson_harmonic hvi).mono inter_subset_right).add
    (harmonicOnNhd_const _)
  have hHc : ContinuousOn H (closure U) :=
    ((continuous_halfPlanePoisson hvcont hB).add continuous_const).continuousOn
  have hboundary (w : ℂ) (hw : w ∈ frontier U) : u w ≤ H w := by
    have hc : w ∈ closure U := frontier_subset_closure hw
    have hi : 0 ≤ w.im := hhalf hc
    have hwe := abs_le.mp (he w hc)
    by_cases hw₀ : w.im = 0
    · have hreal : (w.re : ℂ) = w := Complex.ext (by simp) (by simpa using hw₀.symm)
      have hr : halfPlanePoisson v w = pichoridesMinorant p (F w) := by
        rw [halfPlanePoisson_on_real v hw₀, hv, hreal]
      dsimp [H, u] at *
      linarith
    have hwR : R ≤ ‖w‖ := by
      by_contra! h
      have hwu : w ∈ U := ⟨by simpa only [mem_ball, dist_zero_right] using h,
        hi.lt_of_ne (Ne.symm hw₀)⟩
      exact hw.2 (by simpa only [hU.interior_eq] using hwu)
    obtain ⟨_, hm⟩ := abs_le.mp (hM w hi hwR)
    obtain ⟨hPmin, _⟩ := abs_le.mp (hP w hi hwR)
    dsimp [H, u] at *
    -- The shifted value differs from the original by at most η/4.
    linarith
  have hzU : z ∈ U := ⟨by simpa only [mem_ball, dist_zero_right] using hzR, hz⟩
  have hcomp := hu.le_of_le_frontier hU hUb huc hH hHc hboundary z (subset_closure hzU)
  have hze := (abs_le.mp (he z (subset_closure hzU))).1
  dsimp only [u, H] at *
  linarith

private lemma pichoridesMinorant_le_halfPlanePoisson {F : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hF : AnalyticOnNhd ℂ F closedHalfPlane)
    {v : ℝ → ℝ} (hv : ∀ t : ℝ, v t = pichoridesMinorant p (F t))
    (hvcont : Continuous v) {B : ℝ} (hB : ∀ t, |v t| ≤ B) (hvi : Integrable v)
    (hvan : ∀ η > (0 : ℝ), ∃ R > 0, ∀ z, 0 ≤ z.im → R ≤ ‖z‖ →
      |pichoridesMinorant p (F z)| ≤ η) {z : ℂ} (hz : 0 < z.im) :
    pichoridesMinorant p (F z) ≤ halfPlanePoisson v z := by
  apply le_of_forall_pos_le_add
  intro η hη
  have hη' : 0 < η / 4 := by positivity
  obtain ⟨R₁, hR₁, hM⟩ := hvan (η / 4) hη'
  obtain ⟨R₂, hR₂, hP⟩ := halfPlanePoisson_decay hvi
    (fun δ hδ => by
      obtain ⟨S, hS, hbound⟩ := hvan δ hδ
      refine ⟨S, hS, fun t ht => ?_⟩
      rw [hv]
      exact hbound (t : ℂ) (by simp) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht))
    hη'
  obtain ⟨R, hR⟩ := exists_gt (max (max R₁ R₂) ‖z‖)
  have hR₁' : R₁ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR.le)
  have hR₂' : R₂ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR.le)
  exact pichoridesMinorant_le_halfPlanePoisson_of_radius hp hp₂ hF hv hvcont hB hvi hη'
    (fun w hw hr => hM w hw (hR₁'.trans hr)) (fun w hw hr => hP w hw (hR₂'.trans hr))
    hz ((le_max_right _ _).trans_lt hR)


private lemma tendsto_scaled_halfPlanePoisson {v : ℝ → ℝ} (hv : Integrable v) :
    Tendsto (fun Y : ℝ => π * Y * halfPlanePoisson v ((Y : ℂ) * I)) atTop
      (𝓝 (∫ t, v t)) := by
  let G (Y t : ℝ) := (1 + (t * Y⁻¹)^2)⁻¹ * v t
  have hm : ∀ Y, AEStronglyMeasurable (G Y) volume := fun Y =>
    (show Continuous (fun t : ℝ => (1 + (t * Y⁻¹)^2)⁻¹) from
      (by fun_prop : Continuous (fun t : ℝ => 1 + (t * Y⁻¹)^2)).inv₀
        (fun t => (by positivity : 0 < 1 + (t * Y⁻¹)^2).ne')).aestronglyMeasurable.mul
      hv.aestronglyMeasurable
  have hb (Y t : ℝ) : ‖G Y t‖ ≤ ‖v t‖ := by
    have hc : 0 < 1 + (t * Y⁻¹)^2 := by positivity
    dsimp only [G]
    rw [norm_mul, Real.norm_eq_abs ((1 + (t * Y⁻¹) ^ 2)⁻¹), abs_of_pos (inv_pos.mpr hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by nlinarith))
  have hl (t : ℝ) : Tendsto (fun Y : ℝ => G Y t) atTop (𝓝 (v t)) := by
    have h := (tendsto_inv_atTop_zero.const_mul t).pow 2 |>.const_add 1
    have ht := (h.inv₀ (by norm_num)).mul_const (v t)
    simpa [G] using ht
  apply (tendsto_integral_filter_of_dominated_convergence (fun t => ‖v t‖)
    (Filter.Eventually.of_forall hm) (Filter.Eventually.of_forall fun Y => ae_of_all _ (hb Y))
    hv.norm
    (ae_of_all _ hl)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  have hy : 0 < (((Y : ℂ) * I)).im := by simpa [Complex.mul_im] using hY
  rw [halfPlanePoisson_eq_integral hy, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [G, Real.poissonKernelLine]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, mul_one]
  rw [show (1 + (t * Y⁻¹)^2)⁻¹ = Y^2 / (t^2 + Y^2) by
    rw [← div_eq_mul_inv, div_pow]
    have hn : 0 < t^2 + Y^2 := by positivity
    have hn' : 0 < 1 + t^2 / Y^2 := by positivity
    field_simp [hY.ne', hn.ne', hn'.ne']
    ring]
  have hn : 0 < t^2 + Y^2 := by positivity
  field_simp [Real.pi_ne_zero, hn.ne']

private lemma integral_pichoridesMinorant_nonneg {F : ℂ → ℂ} {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hF : AnalyticOnNhd ℂ F closedHalfPlane)
    {v : ℝ → ℝ} (hv : ∀ t : ℝ, v t = pichoridesMinorant p (F t))
    (hvcont : Continuous v) {B C : ℝ} (hB : ∀ t, |v t| ≤ B) (hvi : Integrable v)
    (hC : ∀ z, 0 ≤ z.im → 1 ≤ ‖z‖ → |pichoridesMinorant p (F z)| ≤ C * ‖z‖ ^ (-p)) :
    0 ≤ ∫ t, v t := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hvan (η : ℝ) (hη : 0 < η) :
      ∃ R > 0, ∀ z, 0 ≤ z.im → R ≤ ‖z‖ → |pichoridesMinorant p (F z)| ≤ η := by
    have ht : Tendsto (fun r : ℝ => C * r ^ (-p)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp₀).const_mul C
    obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
    refine ⟨max 1 R, zero_lt_one.trans_le (le_max_left _ _), fun z hz hzn => ?_⟩
    exact (hC z hz ((le_max_left _ _).trans hzn)).trans
      ((hR ‖z‖ ((le_max_right _ _).trans hzn)).le)
  have htLeft : Tendsto (fun Y : ℝ => π * Y * pichoridesMinorant p (F ((Y : ℂ) * I)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have ht : Tendsto (fun Y : ℝ => (π * C) * Y ^ (-(p - 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul (π * C)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hY₀ := zero_lt_one.trans_le hY
    have hy : 0 ≤ (((Y : ℂ) * I)).im := by simpa [Complex.mul_im] using hY₀.le
    have hn : ‖(Y : ℂ) * I‖ = Y := by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY₀]
    have hb := hC ((Y : ℂ) * I) hy (by rwa [hn])
    rw [hn] at hb
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * Y)]
    calc (π * Y) * |pichoridesMinorant p (F ((Y : ℂ) * I))| ≤ (π * Y) * (C * Y ^ (-p)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (π * C) * (Y * Y ^ (-p)) := by ring
      _ = _ := by
        have hy' : Y * Y ^ (-p) = Y ^ (-(p - 1)) := by
          calc Y * Y ^ (-p) = Y ^ (1 : ℝ) * Y ^ (-p) := by rw [Real.rpow_one]
            _ = Y ^ (1 + -p) := (Real.rpow_add hY₀ _ _).symm
            _ = _ := by congr 1; ring
        rw [hy']
  refine le_of_tendsto_of_tendsto htLeft (tendsto_scaled_halfPlanePoisson hvi) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  have hy : 0 < (((Y : ℂ) * I)).im := by simpa [Complex.mul_im] using hY
  exact mul_le_mul_of_nonneg_left
    (pichoridesMinorant_le_halfPlanePoisson hp₀ hp₂ hF hv hvcont hB hvi hvan hy) (by positivity)

private lemma abs_sin_arg (z : ℂ) : Real.sin |z.arg| = |z.im| / ‖z‖ := by
  have hn : 0 ≤ ‖z‖ := norm_nonneg _
  rw [← abs_of_nonneg hn, ← abs_div, ← Complex.sin_arg]
  rcases le_total 0 z.arg with hz | hz
  · rw [abs_of_nonneg hz, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hz, arg_le_pi _⟩)]
  · rw [abs_of_nonpos hz, Real.sin_neg, abs_of_nonpos
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hz (neg_pi_lt_arg _).le)]

private lemma pichorides_minorant_inequality {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) (z : ℂ) :
    |z.im| ^ p ≤ Real.tan (π / (2 * p)) ^ p * |z.re| ^ p -
      (Real.sin (π / (2 * p)) ^ (p - 1) / Real.cos (π / (2 * p))) *
        pichoridesMinorant p z := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  by_cases hz : z = 0
  · simp [hz, pichoridesMinorant_zero hp₀, Real.zero_rpow hp₀.ne']
  let w := reflectIntoRightHalfPlane z
  have hn : ‖w‖ = ‖z‖ := norm_reflectIntoRightHalfPlane z
  have hw : w ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact hz (norm_eq_zero.mp hn.symm)
  have hnorm := norm_pos_iff.mpr hw
  have hre : w.re = |z.re| := rfl
  have him : w.im = z.im := rfl
  have ht : |w.arg| ∈ Icc 0 (π/2) := ⟨abs_nonneg _, Complex.abs_arg_le_pi_div_two_iff.mpr
    (by rw [hre]; exact abs_nonneg _)⟩
  have hc : ‖w‖ * Real.cos |w.arg| = |z.re| := by
    rw [Real.cos_abs, Complex.cos_arg hw, hre, mul_div_cancel₀ _ hnorm.ne']
  have hs : ‖w‖ * Real.sin |w.arg| = |z.im| := by
    rw [abs_sin_arg, him, mul_div_cancel₀ _ hnorm.ne']
  have hcos : 0 ≤ Real.cos |w.arg| := by
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hsin : 0 ≤ Real.sin |w.arg| := Real.sin_nonneg_of_mem_Icc
    ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
  have H := mul_le_mul_of_nonneg_left (Real.pichorides_angular_lower_bound hp hp₂ ht)
    (show 0 ≤ ‖w‖ ^ p from by positivity)
  have hM : pichoridesMinorant p z = ‖w‖ ^ p * Real.cos (p * |w.arg|) :=
    re_cpow_real_eq_polar hw p
  rw [← hc, ← hs, hM, Real.mul_rpow hnorm.le hsin, Real.mul_rpow hnorm.le hcos]
  linarith only [H]

private lemma norm_sub_ofReal_le_vertical_shift {z : ℂ} {y : ℝ} (hz : 0 ≤ z.im)
    (hy : 0 ≤ y) (t : ℝ) : ‖z - (t : ℂ)‖ ≤ ‖z + (y : ℂ) * I - (t : ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, sub_zero]
  nlinarith [mul_nonneg hy hz]

private lemma exists_halfPlaneCauchy_decay {f : ℝ → ℝ} (hf : Integrable f)
    (hc : HasCompactSupport f) {y : ℝ} (hy : 0 < y) :
    ∃ C ≥ 0, ∀ z : ℂ, 0 ≤ z.im →
      ‖halfPlaneCauchy f (z + (y : ℂ) * I)‖ ≤ C / max 1 ‖z‖ := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let L := max 1 R
  let M := (1 / π) * ∫ t, |f t|
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun t => abs_nonneg _)
  let C := (2 + 2 * L / y) * M
  refine ⟨C, by dsimp [C]; positivity, fun z hz => ?_⟩
  have hzia : y ≤ (z + (y : ℂ) * I).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero]
    linarith
  have hR₁ : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hR₁
  by_cases hzlarge : 2 * L ≤ ‖z‖
  · have hb : ∀ t, f t ≠ 0 → ‖z‖ / 2 ≤ ‖z + (y : ℂ) * I - (t : ℂ)‖ := by
      intro t ht
      have hRt : ‖t‖ ≤ L :=
        (hR t (subset_tsupport _ (Function.mem_support.mpr ht))).trans (le_max_right 1 R)
      have hd := norm_sub_ofReal_le_vertical_shift hz hy.le t
      have htri := norm_add_le (z - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, Complex.norm_real] at htri
      linarith [hd]
    have hn : 0 < ‖z‖ := by linarith
    have H := halfPlaneCauchy_norm_le hf (by positivity : 0 < ‖z‖ / 2) hb
    rw [max_eq_right (by linarith : 1 ≤ ‖z‖)]
    refine H.trans ?_
    have he : (1 / (π * (‖z‖ / 2))) * (∫ t, |f t|) = 2 * M / ‖z‖ := by
      dsimp [M]
      field_simp [Real.pi_ne_zero, hn.ne']
    rw [he]
    gcongr
    dsimp [C]
    exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg (by positivity : 0 ≤ 2 * L) hy.le]) hM
  · have hd : ∀ t, f t ≠ 0 → y ≤ ‖z + (y : ℂ) * I - (t : ℂ)‖ :=
      fun t _ => hzia.trans (im_le_norm_sub_ofReal _ t)
    have H := halfPlaneCauchy_norm_le hf hy hd
    have hs : max 1 ‖z‖ ≤ 2 * L := max_le (by linarith) (le_of_not_ge hzlarge)
    have he : (1 / (π * y)) * (∫ t, |f t|) = M / y := by dsimp [M]; ring
    rw [he] at H
    calc ‖halfPlaneCauchy f (z + (y : ℂ) * I)‖ ≤ M / y := H
      _ ≤ C / (2 * L) := by
        rw [div_le_div_iff₀ hy (by positivity)]
        change M * (2 * L) ≤ ((2 + 2 * L / y) * M) * y
        rw [mul_right_comm (2 + 2 * L / y) M y, add_mul, div_mul_cancel₀ _ hy.ne']
        nlinarith [mul_nonneg hy.le hM]
      _ ≤ C / max 1 ‖z‖ := div_le_div_of_nonneg_left (by dsimp [C]; positivity)
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs

private lemma integrable_rpow_neg_max_one_norm {p : ℝ} (hp : 1 < p) :
    Integrable (fun x : ℝ => (max 1 ‖x‖) ^ (-p)) := by
  have H : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-p)) :=
    integrable_one_add_norm (by simpa using hp)
  have hM : Continuous (fun x : ℝ => max 1 ‖x‖) :=
    continuous_const.sup continuous_norm
  have hcont : Continuous (fun x : ℝ => (max 1 ‖x‖) ^ (-p)) :=
    hM.rpow_const (fun x => Or.inl (zero_lt_one.trans_le (le_max_left 1 ‖x‖)).ne')
  refine (H.const_mul ((2 : ℝ)⁻¹ ^ (-p))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]

private lemma cauchy_horizontal_real_rpow_bound {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hfi : Integrable f) (hf : Continuous f) (hcf : HasCompactSupport f)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => |(halfPlaneCauchy f ((x : ℂ) + (y : ℂ) * I)).re| ^ p) ∧
      (∫ x : ℝ, |(halfPlaneCauchy f ((x : ℂ) + (y : ℂ) * I)).re| ^ p) ≤ ∫ t, |f t| ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hfpi : Integrable (fun t => |f t| ^ p) :=
    ((Real.continuous_rpow_const hp₀.le).comp hf.abs).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact hcf (fun t ht => by
        by_contra hn
        have hzt : f t = 0 := Function.notMem_support.mp (fun h => hn (subset_tsupport _ h))
        exact ht (by simp [hzt, Real.zero_rpow hp₀.ne']))
  obtain ⟨B, hB⟩ := hcf.exists_bound_of_continuousOn hf.continuousOn
  have hB' (t : ℝ) : |f t| ≤ max 0 B := by
    by_cases ht : t ∈ tsupport f
    · have hft : |f t| ≤ B := by simpa only [Real.norm_eq_abs] using hB t ht
      exact hft.trans (le_max_right _ _)
    · have hzt : f t = 0 := Function.notMem_support.mp (fun h => ht (subset_tsupport _ h))
      simp only [hzt, abs_zero, le_max_left]
  have he (x : ℝ) :
      (halfPlaneCauchy f ((x : ℂ) + (y : ℂ) * I)).re =
        ∫ u, Real.poissonKernelLine 0 1 u * f (x + y * u) := by
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hre : z.re = x := by simp [z, Complex.mul_re]
    have him : z.im = y := by simp [z, Complex.mul_im]
    have H := (halfPlaneCauchy_re hfi (him.symm ▸ hy)).trans
      (halfPlanePoisson_eq_integral (f := f) (him.symm ▸ hy)).symm
    simpa only [halfPlanePoisson, hre, him] using H
  simpa only [he] using (Real.integrable_rpow_poissonMean_and_le hp.le hf hB' hfpi y)

private lemma horizontal_power_integrability {F : ℂ → ℂ} {p C : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hFa : AnalyticOnNhd ℂ F closedHalfPlane)
    (hC₀ : 0 ≤ C) (hhorizontal : ∀ z, 0 ≤ z.im → ‖F z‖ ^ p ≤ C ^ p * (max 1 ‖z‖) ^ (-p)) :
    Integrable (fun x : ℝ => |(F x).im| ^ p) ∧
      Integrable (fun x : ℝ => pichoridesMinorant p (F x)) ∧
      0 ≤ ∫ x : ℝ, pichoridesMinorant p (F x) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let W (x : ℝ) := F (x : ℂ)
  have hW : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hFa (x : ℂ) (by simp [closedHalfPlane])).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hWbound (x : ℝ) : ‖W x‖ ^ p ≤ C ^ p * (max 1 ‖x‖) ^ (-p) := by
    simpa only [W, Complex.norm_real] using hhorizontal (x : ℂ) (by simp)
  have hmajor := (integrable_rpow_neg_max_one_norm hp).const_mul (C ^ p)
  let v (x : ℝ) := pichoridesMinorant p (W x)
  have hvc : Continuous v := (continuous_pichoridesMinorant hp₀).comp hW
  have hvb (x : ℝ) : |v x| ≤ C ^ p := by
    refine ((abs_pichoridesMinorant_le hp₀ (W x)).trans (hWbound x)).trans ?_
    have hpow : (max 1 ‖x‖) ^ (-p) ≤ 1 := by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_of_nonpos zero_lt_one (le_max_left 1 ‖x‖) (by linarith : -p ≤ 0))
    exact mul_le_of_le_one_right (Real.rpow_nonneg hC₀ _) hpow
  have hvi : Integrable v :=
    hmajor.mono' hvc.aestronglyMeasurable (ae_of_all _ fun x =>
      (abs_pichoridesMinorant_le hp₀ (W x)).trans (hWbound x))
  have hvpos : 0 ≤ ∫ x, v x :=
    integral_pichoridesMinorant_nonneg hp hp₂ hFa (fun _ => rfl) hvc hvb hvi fun z hz hzn => by
      exact (abs_pichoridesMinorant_le hp₀ (F z)).trans <|
        (max_eq_right hzn ▸ hhorizontal z hz)
  let g (x : ℝ) := |(W x).im| ^ p
  have hgc : Continuous g := (Real.continuous_rpow_const hp₀.le).comp
    (Complex.continuous_im.comp hW).abs
  have hgi : Integrable g := hmajor.mono' hgc.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) hp₀.le).trans (hWbound x))
  exact ⟨hgi, hvi, hvpos⟩

/-- The imaginary part of the Cauchy integral on a horizontal line satisfies
the sharp power bound for real compactly supported continuous data and `1 < p < 2`. -/
theorem cauchy_horizontal_rpow_bound {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => |(halfPlaneCauchy f ((x : ℂ) + (y : ℂ) * I)).im| ^ p) ∧
      (∫ x : ℝ, |(halfPlaneCauchy f ((x : ℂ) + (y : ℂ) * I)).im| ^ p) ≤
        Real.tan (π / (2 * p)) ^ p * ∫ t, |f t| ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hfi : Integrable f (volume : Measure ℝ) := hf.integrable_of_hasCompactSupport hcf
  obtain ⟨C, hC₀, hC⟩ := exists_halfPlaneCauchy_decay hfi hcf hy
  let F (z : ℂ) := halfPlaneCauchy f (z + (y : ℂ) * I)
  have hFa : AnalyticOnNhd ℂ F closedHalfPlane := by
    refine fun z hz => (halfPlaneCauchy_analyticOnNhd hfi _ ?_).comp
      (analyticAt_id.add analyticAt_const)
    change 0 ≤ z.im at hz
    simp only [mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith
  have hhorizontal (z : ℂ) (hz : 0 ≤ z.im) : ‖F z‖ ^ p ≤ C ^ p * (max 1 ‖z‖) ^ (-p) := by
    have H := Real.rpow_le_rpow (norm_nonneg _) (hC z hz) hp₀.le
    rw [Real.div_rpow hC₀ (le_trans zero_le_one (le_max_left _ _)),
      div_eq_mul_inv, ← Real.rpow_neg (le_trans zero_le_one (le_max_left _ _))] at H
    exact H
  let W (x : ℝ) := F (x : ℂ)
  let v (x : ℝ) := pichoridesMinorant p (W x)
  let g (x : ℝ) := |(W x).im| ^ p
  let j (x : ℝ) := |(W x).re| ^ p
  obtain ⟨hgi, hvi, hvpos⟩ := horizontal_power_integrability hp hp₂ hFa hC₀ hhorizontal
  obtain ⟨hji, hj⟩ := cauchy_horizontal_real_rpow_bound hp hfi hf hcf hy
  let A := Real.tan (π / (2 * p)) ^ p
  let c := π / (2 * p)
  let α := Real.sin c ^ (p - 1) / Real.cos c
  have hc : c ∈ Ioo (0 : ℝ) (π / 2) := by
    refine ⟨by dsimp [c]; positivity, ?_⟩
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hα : 0 ≤ α := div_nonneg (Real.rpow_nonneg
      (Real.sin_nonneg_of_mem_Icc ⟨hc.1.le, hc.2.le.trans (by linarith [Real.pi_pos])⟩) _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], hc.2⟩).le
  have hA : 0 ≤ A := Real.rpow_nonneg
    (Real.tan_pos_of_pos_of_lt_pi_div_two hc.1 hc.2).le _
  refine ⟨hgi, ?_⟩
  change (∫ x, g x) ≤ A * ∫ t, |f t| ^ p
  calc (∫ x, g x) ≤ ∫ x, A * j x - α * v x :=
      integral_mono hgi ((hji.const_mul A).sub (hvi.const_mul α)) (fun x =>
        pichorides_minorant_inequality hp hp₂ (W x))
    _ = A * (∫ x, j x) - α * (∫ x, v x) := by
      rw [integral_sub (hji.const_mul A) (hvi.const_mul α), integral_const_mul, integral_const_mul]
    _ ≤ A * ∫ t, |f t| ^ p := (sub_le_self _ (mul_nonneg hα hvpos)).trans
      (mul_le_mul_of_nonneg_left hj hA)

end Complex
