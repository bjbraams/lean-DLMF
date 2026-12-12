/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Complex.Basic

import DLMFMathlib.Analysis.Complex.RectifiableBoundary
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Primitive
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.EMetricSpace.CurveLength
import TauCeti.Topology.JordanCurve.Interval
import TauCeti.Topology.Order.Interval

/-!
# Cauchy's theorem for a Jordan contour

For a piecewise continuously differentiable simple closed contour, a function
holomorphic in the interior and continuous on the filled hull has contour integral
zero. A conformal map of the disk extends to the Jordan boundary by Carathéodory's
theorem. The radial curves have uniformly bounded length, so their vanishing
integrals pass to the boundary through finite chord sums.
-/

public noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal Real Topology Interval

namespace DLMF.AlgebraicAnalytic

/-- The lift of the boundary parametrization spans at most one full turn. -/
private lemma norm_angle_difference_le {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    {g : ℂ → ℂ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hγ : InjOn γ (Ico a b)) (heq : ∀ t ∈ Icc a b, γ t = g (circleMap 0 1 (θ t))) :
    |θ b - θ a| ≤ 2 * π := by
  by_contra! h
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  suffices ∃ t ∈ Icc a b, θ t ≠ θ a ∧ θ t ≠ θ b ∧
      circleMap 0 1 (θ t) = circleMap 0 1 (θ a) by
    obtain ⟨t, ht, hta, htb, hcircle⟩ := this
    have ht' : t ∈ Ico a b := ⟨ht.1, lt_of_le_of_ne ht.2 (fun h => htb (congrArg θ h))⟩
    have hget : γ t = γ a := by rw [heq t ht, heq a ha, hcircle]
    exact hta (congrArg θ (hγ ht' ⟨le_rfl, hab⟩ hget))
  rcases le_total (θ a) (θ b) with hθab | hθba
  · rw [abs_of_nonneg (sub_nonneg.mpr hθab)] at h
    obtain ⟨t, ht, htθ⟩ := intermediate_value_Icc hab.le hθ
      (show θ a + 2 * π ∈ Icc (θ a) (θ b) from
        ⟨by linarith [Real.two_pi_pos], by linarith⟩)
    exact ⟨t, ht, by rw [htθ]; linarith [Real.two_pi_pos], by rw [htθ]; linarith,
      by rw [htθ]; exact periodic_circleMap 0 1 (θ a)⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hθba)] at h
    obtain ⟨t, ht, htθ⟩ := intermediate_value_Icc' hab.le hθ
      (show θ a - 2 * π ∈ Icc (θ b) (θ a) from
        ⟨by linarith, by linarith [Real.two_pi_pos]⟩)
    have hper := periodic_circleMap 0 1 (θ a - 2 * π)
    rw [sub_add_cancel] at hper
    exact ⟨t, ht, by rw [htθ]; linarith [Real.two_pi_pos], by rw [htθ]; linarith,
      by rw [htθ]; exact hper.symm⟩

/-- The inverse of the closed-disk homeomorphism pulls a Jordan trace back to the circle. -/
private lemma exists_continuous_circle_preimage {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγc : ContinuousOn γ (Icc a b)) (hγclosed : γ a = γ b)
    {g : ℂ → ℂ} (hg : BijOn g (sphere 0 1) (γ '' Icc a b))
    (e : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull (γ '' Icc a b))
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z) :
    ∃ χ : ℝ → ℂ, ContinuousOn χ (Icc a b) ∧ χ a = χ b ∧
      ∀ t ∈ Icc a b, χ t ∈ sphere (0 : ℂ) 1 ∧ g (χ t) = γ t := by
  classical
  let C := γ '' Icc a b
  let Γ (t : Icc a b) : TauCeti.filledHull C :=
    ⟨γ t, TauCeti.subset_filledHull (mem_image_of_mem γ t.property)⟩
  have hΓ : Continuous Γ :=
    (continuousOn_iff_continuous_domRestrict.mp hγc).subtype_mk _
  let χ (t : ℝ) : ℂ := if h : t ∈ Icc a b then (e.symm (Γ ⟨t, h⟩) : ℂ) else 1
  have hχc : ContinuousOn χ (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcon : Continuous (fun t : Icc a b => (e.symm (Γ t) : ℂ)) :=
      continuous_subtype_val.comp (e.symm.continuous.comp hΓ)
    convert hcon using 1
    funext t
    change χ (t : ℝ) = _
    simp only [χ, dite_eq_left t.property]
  have hχclosed : χ a = χ b := by
    simp only [χ, dite_eq_left (left_mem_Icc.mpr hab), dite_eq_left (right_mem_Icc.mpr hab)]
    congr 2
    exact Subtype.ext hγclosed
  have hχ (t : ℝ) (ht : t ∈ Icc a b) : χ t ∈ sphere (0 : ℂ) 1 ∧ g (χ t) = γ t := by
    obtain ⟨z, hz, hzγ⟩ := hg.surjOn (mem_image_of_mem γ ht)
    let z' : closedBall (0 : ℂ) 1 := ⟨z, sphere_subset_closedBall hz⟩
    have hzg : e z' = Γ ⟨t, ht⟩ := Subtype.ext ((he z').trans hzγ)
    simp only [χ, dite_eq_left ht, ← hzg, Homeomorph.symm_apply_apply]
    exact ⟨hz, hzγ⟩
  exact ⟨χ, hχc, hχclosed, hχ⟩

/-- A simple closed trace lifts to a monotone or antitone angular parameter. -/
private lemma jordan_trace_angles {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγc : ContinuousOn γ (Icc a b)) (hγclosed : γ a = γ b) (hγinj : InjOn γ (Ico a b))
    {g : ℂ → ℂ} (hg : BijOn g (sphere 0 1) (γ '' Icc a b))
    (e : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull (γ '' Icc a b))
    (he : ∀ z : closedBall (0 : ℂ) 1, (e z : ℂ) = g z) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
      (MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) ∧ |θ b - θ a| ≤ 2 * π ∧
      circleMap 0 1 (θ a) = circleMap 0 1 (θ b) ∧
      ∀ t ∈ Icc a b, γ t = g (circleMap 0 1 (θ t)) := by
  obtain ⟨χ, hχc, hχclosed, hχ⟩ := exists_continuous_circle_preimage hab.le hγc hγclosed hg e he
  obtain ⟨N, u, _, _, _, _, _, _, _, hθc, hθ⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition (w := 0) hab.le hχc
      (fun t ht => norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (hχ t ht).1]; norm_num))
  let θ (t : ℝ) : ℝ :=
    Complex.arg (χ a - 0) +
      ∑ j ∈ Finset.range N, (Complex.log (TauCeti.Contour.segRatio χ 0 (u j) (u (j + 1)) t)).im
  have hθc' : ContinuousOn θ (Icc a b) := hθc
  have hangle (t : ℝ) (ht : t ∈ Icc a b) : χ t = circleMap 0 1 (θ t) := by
    have hh := hθ t ht
    simpa [θ, circleMap_zero, mem_sphere_zero_iff_norm.mp (hχ t ht).1, mul_comm Complex.I] using hh
  have heq (t : ℝ) (ht : t ∈ Icc a b) : γ t = g (circleMap 0 1 (θ t)) := by
    rw [← hangle t ht]
    exact (hχ t ht).2.symm
  have hθinj : InjOn θ (Ioo a b) := by
    intro x hx y hy hexy
    exact hγinj (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) (by
      rw [heq x (Ioo_subset_Icc_self hx), heq y (Ioo_subset_Icc_self hy), hexy])
  have hmono : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b) := by
    rcases (hθc'.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo hab hθinj with hm | hm
    · exact Or.inl (hθc'.strictMonoOn_Icc_of_strictMonoOn_Ioo hm).monotoneOn
    · exact Or.inr (hθc'.strictAntiOn_Icc_of_strictAntiOn_Ioo hm).antitoneOn
  exact ⟨θ, hθc', hmono, norm_angle_difference_le hab hθc' hγinj heq,
    (hangle a (left_mem_Icc.mpr hab.le)).symm.trans
      (hχclosed.trans (hangle b (right_mem_Icc.mpr hab.le))), heq⟩

/-- Holomorphy in the disk and continuity on the closed disk give `DiffContOnCl`. -/
private lemma diffContOnCl_of_closedUnitBall {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall 0 1)) (hgd : DifferentiableOn ℂ g (ball 0 1)) :
    DiffContOnCl ℂ g (ball 0 1) :=
  ⟨hgd, by simpa [closure_ball _ one_ne_zero] using hg⟩

/-- The pullback of a holomorphic integrand has a primitive on the disk. -/
private lemma integral_radial_trace_eq_zero {g f : ℂ → ℂ} {U : Set ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hgm : MapsTo g (ball 0 1) U)
    (hf : DifferentiableOn ℂ f U) {r : ℝ} (hr : r ∈ Ico 0 1) {s t : ℝ}
    (ht : circleMap 0 1 s = circleMap 0 1 t) :
    ∫ θ in s..t,
      f (g (circleMap 0 r θ)) * deriv (fun v : ℝ => g (circleMap 0 r v)) θ = 0 := by
  let k : ℂ → ℂ := fun z => f (g z) * deriv g z
  have hk : DifferentiableOn ℂ k (ball 0 1) := (hf.comp hg hgm).mul (hg.deriv isOpen_ball)
  obtain ⟨P, hP⟩ := TauCeti.Contour.isExactOn_of_starConvex isOpen_ball
    ((convex_ball (0 : ℂ) 1).starConvex (mem_ball_self one_pos)) hk
  let trace : ℝ → ℂ := fun θ => g (circleMap 0 r θ)
  have hc (θ : ℝ) := hasDerivAt_circleMap 0 r θ
  have hm (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := circleMap_mem_unitBall hr θ
  have htrace (θ : ℝ) :=
    ((hg.differentiableAt (isOpen_ball.mem_nhds (hm θ))).hasDerivAt.complexToReal_fderiv)
      |>.comp_hasDerivAt θ (hc θ)
  have hderiv (θ : ℝ) :
      HasDerivAt (fun θ : ℝ => P (circleMap 0 r θ)) (f (trace θ) * deriv trace θ) θ := by
    have h := (hP _ (hm θ)).complexToReal_fderiv.comp_hasDerivAt θ (hc θ)
    change HasDerivAt _ (f (trace θ) * deriv (g ∘ circleMap 0 r) θ) θ
    rw [(htrace θ).deriv]
    simpa [k, trace, Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using! h
  have hint : IntervalIntegrable (fun θ => f (trace θ) * deriv trace θ) volume s t := by
    have hcont : Continuous fun θ => f (trace θ) * deriv trace θ := by
      have htC : ContDiff ℝ 1 trace := contDiff_radial_trace hg hr
      have hfc : Continuous (fun θ => f (trace θ)) :=
        hf.continuousOn.comp_continuous htC.continuous (fun θ => hgm (hm θ))
      exact hfc.mul (htC.continuous_deriv le_rfl)
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint]
  rw [circleMap_eq_radius_mul r t, ← ht, ← circleMap_eq_radius_mul, sub_self]

/-- Weighted finite chord sums converge when the radial trace tends uniformly to the boundary. -/
private lemma tendsto_radial_chordSum {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall 0 1))
    (v : ℕ → ℝ) (w : ℕ → ℂ) (N : ℕ) :
    let S (r : ℝ) := ∑ i ∈ Finset.range N, w i *
      (g (circleMap 0 r (v (i + 1))) - g (circleMap 0 r (v i)))
    Tendsto S (𝓝[<] 1) (𝓝 (S 1)) := by
  let X (r s : ℝ) := g (circleMap 0 r s)
  have hv (s : ℝ) : Tendsto (fun r : ℝ => X r s) (𝓝[<] 1) (𝓝 (X 1 s)) := by
    refine Metric.tendsto_nhds.mpr fun ε' hε' => ?_
    filter_upwards [eventually_norm_radial_trace_sub_lt hgc hε'] with r hr
    simpa only [X, dist_eq_norm] using hr.2 s
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((hv _).sub (hv _))

/-- Control the boundary chord sum by the oscillation of the integrand and the curve length. -/
private lemma norm_radial_chordSum_le {g f : ℂ → ℂ} {U C : Set ℂ} {γ : ℝ → ℂ}
    {a b ε : ℝ} (hε : 0 < ε)
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hginj : InjOn g (sphere 0 1))
    (hL : μH[1] (g '' sphere (0 : ℂ) 1) ≠ ⊤)
    (hgm : MapsTo g (ball 0 1) U) (hgcm : MapsTo g (closedBall 0 1) (U ∪ C))
    (hf : DifferentiableOn ℂ f U) (hfc : ContinuousOn f (U ∪ C))
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hθm : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hwidth : |θ b - θ a| ≤ 2 * π) (hclosed : circleMap 0 1 (θ a) = circleMap 0 1 (θ b))
    (heq : ∀ t ∈ Icc a b, γ t = g (circleMap 0 1 (θ t)))
    {N : ℕ} {u : ℕ → ℝ} (h0 : u 0 = a) (hN : u N = b)
    (hu : MonotoneOn u (Iic N)) (hus : ∀ i ≤ N, u i ∈ Icc a b)
    (hosc : ∀ i < N, ∀ t ∈ Icc (u i) (u (i + 1)), ‖f (γ t) - f (γ (u i))‖ ≤ ε) :
    ‖∑ i ∈ Finset.range N, f (γ (u i)) * (γ (u (i + 1)) - γ (u i))‖ ≤
      2 * ε * (μH[1] (g '' sphere (0 : ℂ) 1)).toReal := by
  let L := (μH[1] (g '' sphere (0 : ℂ) 1)).toReal
  let X (r s : ℝ) : ℂ := g (circleMap 0 r s)
  let v : ℕ → ℝ := θ ∘ u
  let w : ℕ → ℂ := fun i => f (γ (u i))
  let S (r : ℝ) := ∑ i ∈ Finset.range N, w i * (X r (v (i + 1)) - X r (v i))
  have hgc : ContinuousOn g (closedBall 0 1) := by
    simpa [closure_ball _ one_ne_zero] using hg.continuousOn
  have hS : Tendsto S (𝓝[<] 1) (𝓝 (S 1)) := tendsto_radial_chordSum hgc v w N
  have hS1 : S 1 = ∑ i ∈ Finset.range N, f (γ (u i)) * (γ (u (i + 1)) - γ (u i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [v, w, X, Function.comp_apply, ← heq _ (hus _ hi'.le), ← heq _ (hus _ hi')]
  rw [← hS1]
  apply le_of_tendsto hS.norm
  have hfg := hfc.comp hgc hgcm
  filter_upwards [eventually_norm_radial_trace_sub_lt hfg hε] with r hr
  have hvm : MonotoneOn v (Iic N) ∨ AntitoneOn v (Iic N) := by
    rcases hθm with hm | hm
    · exact Or.inl (hm.comp hu fun _ hi => hus _ hi)
    · exact Or.inr fun i hi j hj hij => hm (hus i hi) (hus j hj) (hu hi hj hij)
  have hc : ContinuousOn (fun s => f (X r s)) (uIcc (θ a) (θ b)) :=
    hf.continuousOn.comp (contDiff_radial_trace hg.differentiableOn hr.1).continuous.continuousOn
      (fun t _ => hgm (circleMap_mem_unitBall hr.1 t))
  have hbound (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ uIcc (v i) (v (i + 1))) :
      ‖f (X r t) - w i‖ ≤ 2 * ε := by
    have hu' : u i ≤ u (i + 1) := hu hi.le hi (Nat.le_succ i)
    have hsub : uIcc (u i) (u (i + 1)) ⊆ Icc a b := by
      rw [uIcc_of_le hu']
      exact Icc_subset_Icc (hus _ hi.le).1 (hus _ hi).2
    obtain ⟨x, hx, hxt⟩ := intermediate_value_uIcc (hθ.mono hsub) ht
    have hdiff : ‖f (X r t) - f (γ x)‖ ≤ ε := by
      rw [heq x (hsub hx), hxt]
      exact (hr.2 t).le
    have hosc' : ‖f (γ x) - w i‖ ≤ ε := hosc i hi x (by rwa [← uIcc_of_le hu'])
    have ht := norm_sub_le_norm_sub_add_norm_sub (f (X r t)) (f (γ x)) (w i)
    linarith
  have hAC : AbsolutelyContinuousOnInterval (X r) (θ a) (θ b) :=
    (contDiff_radial_trace hg.differentiableOn hr.1).contDiffOn.absolutelyContinuousOnInterval
  have he := norm_weightedIntegral_sub_partition_le hAC hc
    (show v 0 = θ a by simp [v, h0]) (show v N = θ b by simp [v, hN]) hvm w hbound
  have hz : (∫ t in θ a..θ b, f (X r t) * deriv (X r) t) = 0 :=
    integral_radial_trace_eq_zero hg.differentiableOn hgm hf hr.1 hclosed
  rw [hz, zero_sub, norm_neg] at he
  refine he.trans (mul_le_mul_of_nonneg_left (norm_integral_deriv_radial_le hg hginj hL hr.1
    (min_le_max (a := θ a) (b := θ b)) ?_) (by positivity))
  rcases le_total (θ a) (θ b) with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)] at *
    linarith
  · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)] at *
    linarith

/-- Radial approximation makes the contour integral around the Jordan boundary vanish. -/
private lemma integral_eq_zero_of_radial_approximation {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) {g f : ℂ → ℂ} {U C : Set ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 1)) (hgs : BijOn g (sphere 0 1) C)
    (hgC : g '' sphere (0 : ℂ) 1 = γ '' Icc a b)
    (hgm : MapsTo g (ball 0 1) U)
    (hf : DifferentiableOn ℂ f U) (hfc : ContinuousOn f (U ∪ C))
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hθm : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hwidth : |θ b - θ a| ≤ 2 * π) (hclosed : circleMap 0 1 (θ a) = circleMap 0 1 (θ b))
    (heq : ∀ t ∈ Icc a b, γ t = g (circleMap 0 1 (θ t))) (hγinj : InjOn γ (Ico a b)) :
    ∫ t in a..b, f (γ t) * deriv γ t = 0 := by
  have hγc : ContinuousOn γ (Icc a b) := by simpa [uIcc_of_le hab.le] using hγ.continuousOn
  have hlen := hγc.eVariationOn_eq_hausdorffMeasure_image (hγinj.mono Ioo_subset_Ico_self)
  have hL : μH[1] (g '' sphere (0 : ℂ) 1) ≠ ⊤ := by
    rw [hgC, ← hlen, ← uIcc_of_le hab.le]
    exact hγ.boundedVariationOn
  let L := (μH[1] (g '' sphere (0 : ℂ) 1)).toReal
  have hγlen : (∫ t in a..b, ‖deriv γ t‖) = L := by
    rw [hγ.integral_norm_deriv_eq_eVariationOn_toReal hab.le, uIcc_of_le hab.le, hlen, ← hgC]
  have hgcm : MapsTo g (closedBall 0 1) (U ∪ C) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rcases hz.eq_or_lt with he | hl
    · exact Or.inr (hgs.mapsTo (mem_sphere_zero_iff_norm.mpr he))
    · exact Or.inl (hgm (mem_ball_zero_iff.mpr hl))
  have hqc : ContinuousOn (f ∘ γ) (Icc a b) := by
    refine hfc.comp hγc fun t ht => Or.inr ?_
    rw [← hgs.image_eq, hgC]
    exact mem_image_of_mem γ ht
  by_contra hn
  let Iγ := ∫ t in a..b, f (γ t) * deriv γ t
  have hnorm : 0 < ‖Iγ‖ := norm_pos_iff.mpr hn
  let ε := ‖Iγ‖ / (4 * (L + 1))
  have hdene : 0 < 4 * (L + 1) := by dsimp [L]; positivity
  have hε : 0 < ε := div_pos hnorm hdene
  obtain ⟨N, u, h0, hN, hu, hus, hosc⟩ := exists_partition_with_small_oscillation hab.le hqc hε
  let S := ∑ i ∈ Finset.range N, f (γ (u i)) * (γ (u (i + 1)) - γ (u i))
  have hS : ‖S‖ ≤ 2 * ε * L :=
    norm_radial_chordSum_le hε hg hgs.injOn hL hgm hgcm hf hfc hθ hθm hwidth hclosed
      heq h0 hN hu hus hosc
  have he : ‖Iγ - S‖ ≤ ε * L := by
    have hosc' (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ uIcc (u i) (u (i + 1))) :
        ‖(f ∘ γ) t - (f ∘ γ) (u i)‖ ≤ ε := by
      rw [uIcc_of_le (hu hi.le hi (Nat.le_succ i))] at ht
      exact hosc i hi t ht
    have he := norm_weightedIntegral_sub_partition_le hγ (by simpa [uIcc_of_le hab.le] using hqc)
      h0 hN (Or.inl hu) (fun i => f (γ (u i))) hosc'
    simpa only [Iγ, S, Function.comp_apply, min_eq_left hab.le, max_eq_right hab.le, hγlen] using he
  have htriangle := norm_add_le (Iγ - S) S
  rw [sub_add_cancel] at htriangle
  have hle : ‖Iγ‖ ≤ 3 * ε * L := by linarith
  have hεid : ε * (4 * (L + 1)) = ‖Iγ‖ := div_mul_cancel₀ _ hdene.ne'
  nlinarith [ENNReal.toReal_nonneg (a := μH[1] (g '' sphere (0 : ℂ) 1))]

/-- DLMF 1.9.29 (Cauchy's theorem): if `f` is continuous within and on a simple closed contour
`C` and analytic within `C`, then `∫_C f(z) dz = 0`. (Tau Ceti's
`TauCeti.Contour.homologyCauchyTheorem` assumes holomorphy on an open set containing `C`.) -/
@[dlmf 1.9.E29]
theorem IsSimpleClosedContour.contourIntegral_eq_zero {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hγ : IsSimpleClosedContour γ a b)
    (hc : ContinuousOn f (contourInterior γ a b ∪ γ '' Icc a b))
    (hd : DifferentiableOn ℂ f (contourInterior γ a b)) :
    contourIntegral γ a b f = 0 := by
  obtain ⟨hab, hγC, hγclosed, hγinj⟩ := hγ
  have hγac := hγC.absolutelyContinuousOnInterval
  have hγc : ContinuousOn γ (Icc a b) := by simpa [uIcc_of_le hab.le] using hγac.continuousOn
  let C := γ '' Icc a b
  let U := TauCeti.filledHull C \ C
  have hC := TauCeti.isJordanCurve_image_Icc hab hγc hγclosed hγinj
  obtain ⟨p, hp⟩ := hC.nonempty_filledHull_sdiff
  obtain ⟨g, hg, hgd, hgin, hgS, -, e, he⟩ := hC.exists_homeomorph_closedBall_filledHull hp
  obtain ⟨θ, hθ, hθm, hwidth, hclosed, hθeq⟩ :=
    jordan_trace_angles hab hγc hγclosed hγinj hgS e he
  rw [contourIntegral_def]
  simp only [smul_eq_mul, mul_comm (deriv γ _)]
  exact integral_eq_zero_of_radial_approximation hab hγac (U := U) (C := C)
    (diffContOnCl_of_closedUnitBall hg hgd)
    hgS hgS.image_eq hgin.mapsTo hd hc hθ hθm hwidth hclosed hθeq hγinj

end DLMF.AlgebraicAnalytic
