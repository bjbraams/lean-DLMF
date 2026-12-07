/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic

import DLMFMathlib.Analysis.Complex.AhlforsSchwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.LogOneAddNormSq

/-!
# The punctured-disk form of Great Picard's theorem

Robinson's metric on `ℂ \ {0, 1}` has a strictly negative curvature bound. Applying the
Ahlfors–Schwarz estimate on the logarithmic lift gives a derivative bound that tends to zero
on circles approaching the puncture. Bounded values arbitrarily near the puncture give
bounded values on entire approaching circles, and the maximum modulus principle then gives
the removable singularity. If there are no bounded values near the puncture, the reciprocal
has a removable singularity.

## Reference

* B. Simon, *Advanced Complex Analysis*, §12.4, for Robinson's metric.
-/

public noncomputable section

open Complex Filter Gradient InnerProductSpace Laplacian Metric Set
open scoped Real Topology

namespace Complex

private def sixthRoot (s : ℝ) : ℝ := s ^ (1 / 6 : ℝ)

private lemma sixthRoot_pos {s : ℝ} (hs : 0 < s) : 0 < sixthRoot s := Real.rpow_pos_of_pos hs _

private lemma sixthRoot_pow_six {s : ℝ} (hs : 0 ≤ s) : sixthRoot s ^ 6 = s := by
  rw [sixthRoot, ← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

private lemma hasDerivAt_sixthRoot {s : ℝ} (hs : 0 < s) :
    HasDerivAt sixthRoot (sixthRoot s / (6 * s)) s := by
  have h := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 6 : ℝ)) (Or.inl hs.ne')
  have he : (1 / 6 : ℝ) * s ^ ((1 / 6 : ℝ) - 1) = sixthRoot s / (6 * s) := by
    rw [sixthRoot, Real.rpow_sub hs, Real.rpow_one]
    ring
  exact he ▸ h

private def robinsonRadialLog (s : ℝ) : ℝ :=
  (Real.log (1 + sixthRoot s) - 5 / 6 * Real.log s) / 2

private def robinsonRadialRatio (s : ℝ) : ℝ := sixthRoot s / (1 + sixthRoot s)

private lemma contDiffAt_robinsonRadialLog {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 robinsonRadialLog s := by
  have ha : ContDiffAt ℝ 2 sixthRoot s := Real.contDiffAt_rpow_const_of_ne hs.ne'
  have ha' : 0 < 1 + sixthRoot s := by linarith [sixthRoot_pos hs]
  have hl : ContDiffAt ℝ 2 Real.log s := (contDiffAt_id : ContDiffAt ℝ 2 id s).log hs.ne'
  have hh : ContDiffAt ℝ 2 (fun t => (5 / 6 : ℝ) * Real.log t) s := contDiffAt_const.mul hl
  exact (((contDiffAt_const.add ha).log ha'.ne').sub hh).div_const _

private lemma hasDerivAt_robinsonRadialRatio {s : ℝ} (hs : 0 < s) :
    HasDerivAt robinsonRadialRatio (sixthRoot s / (6 * s * (1 + sixthRoot s)^2)) s := by
  have ha := hasDerivAt_sixthRoot hs
  have ha' : 0 < 1 + sixthRoot s := by linarith [sixthRoot_pos hs]
  have h := ha.div (ha.const_add 1) ha'.ne'
  change HasDerivAt (fun t => sixthRoot t / (1 + sixthRoot t)) _ s
  convert h using 1
  field_simp [hs.ne', ha'.ne']
  ring

private lemma hasDerivAt_robinsonRadialLog {s : ℝ} (hs : 0 < s) :
    HasDerivAt robinsonRadialLog ((robinsonRadialRatio s - 5) / (12 * s)) s := by
  have ha' : 0 < 1 + sixthRoot s := by linarith [sixthRoot_pos hs]
  have hd := (((hasDerivAt_sixthRoot hs).const_add 1).log ha'.ne').sub
    ((Real.hasDerivAt_log hs.ne').const_mul (5 / 6))
  change HasDerivAt (fun t => (Real.log (1 + sixthRoot t) - 5 / 6 * Real.log t) / 2) _ s
  convert hd.div_const (2 : ℝ) using 1
  unfold robinsonRadialRatio
  field_simp [hs.ne', ha'.ne']
  ring

private lemma robinsonRadialLog_derivs {s : ℝ} (hs : 0 < s) :
    deriv (deriv robinsonRadialLog) s * s + deriv robinsonRadialLog s =
      sixthRoot s / (72 * s * (1 + sixthRoot s)^2) := by
  have he : deriv robinsonRadialLog =ᶠ[𝓝 s] fun t => (robinsonRadialRatio t - 5) / (12 * t) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact (hasDerivAt_robinsonRadialLog ht).deriv
  have ha' : 0 < 1 + sixthRoot s := by linarith [sixthRoot_pos hs]
  have h := ((hasDerivAt_robinsonRadialRatio hs).sub_const 5 |>.div
    ((hasDerivAt_id s).const_mul 12) (mul_ne_zero (by norm_num) hs.ne')).deriv
  change deriv (fun t => (robinsonRadialRatio t - 5) / (12 * t)) s = _ at h
  rw [he.deriv_eq, h, (hasDerivAt_robinsonRadialLog hs).deriv]
  simp only [id_eq]
  field_simp [hs.ne', ha'.ne']
  ring

private lemma laplacian_robinsonRadialLog_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    Δ (fun w => robinsonRadialLog (‖f w‖ ^ 2)) z =
      ‖deriv f z‖ ^ 2 / (18 * sixthRoot (‖f z‖ ^ 2)^5 * (1 + sixthRoot (‖f z‖ ^ 2))^2) := by
  let q : ℂ → ℝ := fun w => ‖f w‖ ^ 2
  have hq : ContDiffAt ℝ 2 q z := (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hz' : 0 < q z := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have h := (contDiffAt_robinsonRadialLog hz').laplacian_comp hq
  change Δ (fun w => robinsonRadialLog (‖f w‖ ^ 2)) z = _ at h
  rw [h, TauCeti.norm_gradient_norm_sq_sq_of_differentiableAt hf.differentiableAt,
    TauCeti.laplacian_norm_sq_of_analyticAt hf]
  change deriv (deriv robinsonRadialLog) (q z) * (4 * q z * ‖deriv f z‖ ^ 2) +
    deriv robinsonRadialLog (q z) * (4 * ‖deriv f z‖ ^ 2) = _
  rw [show deriv (deriv robinsonRadialLog) (q z) * (4 * q z * ‖deriv f z‖ ^ 2) +
      deriv robinsonRadialLog (q z) * (4 * ‖deriv f z‖ ^ 2) =
      4 * ‖deriv f z‖ ^ 2 * (deriv (deriv robinsonRadialLog) (q z) * q z +
        deriv robinsonRadialLog (q z)) by ring,
    robinsonRadialLog_derivs hz']
  let a := sixthRoot (q z)
  change 4 * ‖deriv f z‖ ^ 2 * (a / (72 * q z * (1 + a)^2)) =
    ‖deriv f z‖ ^ 2 / (18 * a^5 * (1 + a)^2)
  have ha : 0 < a := sixthRoot_pos hz'
  have hq6 : a^6 = q z := sixthRoot_pow_six hz'.le
  rw [← hq6]
  field_simp [ha.ne', (by positivity : 0 < 1 + a).ne']
  ring

private def robinsonLogDensity (w : ℂ) : ℝ :=
  robinsonRadialLog (‖w‖ ^ 2) + robinsonRadialLog (‖w - 1‖ ^ 2)

private def robinsonDensity (w : ℂ) : ℝ := Real.exp (robinsonLogDensity w)

private lemma robinsonDensity_pos (w : ℂ) : 0 < robinsonDensity w := Real.exp_pos _

private lemma contDiffAt_robinsonLogDensity {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ContDiffAt ℝ 2 robinsonLogDensity w := by
  have hq : ContDiffAt ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) w := contDiffAt_id.norm_sq ℝ
  have hq' : ContDiffAt ℝ 2 (fun z : ℂ => ‖z - 1‖ ^ 2) w :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact ((contDiffAt_robinsonRadialLog (sq_pos_of_pos (norm_pos_iff.mpr h0))).comp w hq).add
    ((contDiffAt_robinsonRadialLog
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)))).comp w hq')

private lemma exp_twice_robinsonRadialLog {s : ℝ} (hs : 0 < s) :
    Real.exp (2 * robinsonRadialLog s) = (1 + sixthRoot s) / sixthRoot s ^ 5 := by
  have ha := sixthRoot_pos hs
  have he : Real.log s = 6 * Real.log (sixthRoot s) := by
    nth_rw 1 [← sixthRoot_pow_six hs.le]
    rw [Real.log_pow]
    norm_num
  rw [show 2 * robinsonRadialLog s = Real.log (1 + sixthRoot s) -
      5 * Real.log (sixthRoot s) by unfold robinsonRadialLog; rw [he]; ring,
    Real.exp_sub, Real.exp_log (by linarith),
    show Real.exp (5 * Real.log (sixthRoot s)) = Real.exp (Real.log (sixthRoot s)) ^ 5 by
      simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log (sixthRoot s)) 5,
    Real.exp_log ha]

private lemma robinsonDensity_sq {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    robinsonDensity w ^ 2 =
      (1 + sixthRoot (‖w‖ ^ 2)) * (1 + sixthRoot (‖w - 1‖ ^ 2)) /
        (sixthRoot (‖w‖ ^ 2)^5 * sixthRoot (‖w - 1‖ ^ 2)^5) := by
  rw [robinsonDensity, ← Real.exp_nat_mul, robinsonLogDensity, Nat.cast_ofNat, mul_add,
    Real.exp_add, exp_twice_robinsonRadialLog (sq_pos_of_pos (norm_pos_iff.mpr h0)),
    exp_twice_robinsonRadialLog (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1))),
    div_mul_div_comm]

private lemma half_le_max_sixthRoots (w : ℂ) :
    1 / 2 ≤ max (sixthRoot (‖w‖ ^ 2)) (sixthRoot (‖w - 1‖ ^ 2)) := by
  have htriangle := norm_sub_le w (w - 1)
  rw [sub_sub_cancel, norm_one] at htriangle
  let a := sixthRoot (‖w‖ ^ 2)
  let b := sixthRoot (‖w - 1‖ ^ 2)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (sq_nonneg _) _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (sq_nonneg _) _
  have ha6 : a^6 = ‖w‖ ^ 2 := sixthRoot_pow_six (sq_nonneg _)
  have hb6 : b^6 = ‖w - 1‖ ^ 2 := sixthRoot_pow_six (sq_nonneg _)
  by_contra! h
  have ha : a < 1 / 2 := (le_max_left a b).trans_lt h
  have hb : b < 1 / 2 := (le_max_right a b).trans_lt h
  have ha' : a^6 ≤ (1 / 2 : ℝ)^6 := by gcongr
  have hb' : b^6 ≤ (1 / 2 : ℝ)^6 := by gcongr
  rw [ha6] at ha'
  rw [hb6] at hb'
  norm_num at ha' hb'
  nlinarith [sq_nonneg (‖w‖ - ‖w - 1‖), norm_nonneg w, norm_nonneg (w - 1)]

private lemma robinson_curvature_algebra_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (hb' : 1 / 2 ≤ b) :
    (1 + a) * (1 + b) / (a^5 * b^5) / 2916 ≤ 1 / (18 * a^5 * (1 + a)^2) := by
  have h : (1 + a)^3 * (1 + b) ≤ 162 * b^5 := by
    calc
      _ ≤ (1 + b)^3 * (1 + b) := by gcongr
      _ = (1 + b)^4 := by ring
      _ ≤ (3 * b)^4 := by gcongr; linarith
      _ = 81 * b^4 := by ring
      _ ≤ 162 * b^5 := by
        have he := mul_le_mul_of_nonneg_right (show (81 : ℝ) ≤ 162 * b by linarith)
          (pow_nonneg hb.le 4)
        nlinarith [he]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ 18 * a^5 by positivity)
  nlinarith only [he]

private lemma robinson_curvature_algebra {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmax : 1 / 2 ≤ max a b) :
    (1 + a) * (1 + b) / (a^5 * b^5) / 2916 ≤
      1 / (18 * a^5 * (1 + a)^2) + 1 / (18 * b^5 * (1 + b)^2) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at hmax
    exact (robinson_curvature_algebra_right ha hb hab hmax).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [max_eq_left hba] at hmax
    have he := (robinson_curvature_algebra_right hb ha hba hmax).trans
      (le_add_of_nonneg_left (show 0 ≤ 1 / (18 * a^5 * (1 + a)^2) by positivity))
    simpa only [mul_comm (1 + b), mul_comm (b^5)] using he

private lemma laplacian_robinsonLogDensity_comp_le {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (h0 : f z ≠ 0) (h1 : f z ≠ 1) :
    (robinsonDensity (f z) * ‖deriv f z‖) ^ 2 / 2916 ≤
      Δ (fun w => robinsonLogDensity (f w)) z := by
  let g : ℂ → ℂ := fun w => f w - 1
  have hg : AnalyticAt ℂ g z := hf.sub analyticAt_const
  have hgz : g z ≠ 0 := sub_ne_zero.mpr h1
  have hgd : deriv g z = deriv f z := by simp only [g, deriv_sub_const]
  have hqf : ContDiffAt ℝ 2 (fun w => ‖f w‖ ^ 2) z :=
    (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hqg : ContDiffAt ℝ 2 (fun w => ‖g w‖ ^ 2) z :=
    (hg.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hfR := (contDiffAt_robinsonRadialLog (sq_pos_of_pos (norm_pos_iff.mpr h0))).comp z hqf
  have hgR := (contDiffAt_robinsonRadialLog (sq_pos_of_pos (norm_pos_iff.mpr hgz))).comp z hqg
  change _ ≤ Δ ((robinsonRadialLog ∘ fun w => ‖f w‖ ^ 2) +
    (robinsonRadialLog ∘ fun w => ‖g w‖ ^ 2)) z
  rw [hfR.laplacian_add hgR]
  change _ ≤ Δ (fun w => robinsonRadialLog (‖f w‖ ^ 2)) z +
    Δ (fun w => robinsonRadialLog (‖g w‖ ^ 2)) z
  rw [laplacian_robinsonRadialLog_norm_sq hf h0,
    laplacian_robinsonRadialLog_norm_sq hg hgz, hgd, mul_pow, robinsonDensity_sq h0 h1]
  have hb := robinson_curvature_algebra (sixthRoot_pos (sq_pos_of_pos (norm_pos_iff.mpr h0)))
    (sixthRoot_pos (sq_pos_of_pos (norm_pos_iff.mpr hgz))) (half_le_max_sixthRoots (f z))
  have he := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖deriv f z‖)
  dsimp only [g] at *
  simpa only [one_mul, mul_add, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using he

private lemma inv_one_add_norm_sq_le_robinsonDensity {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ((1 + ‖w‖) ^ 2)⁻¹ ≤ robinsonDensity w := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have hs : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hle : ‖w - 1‖ ≤ 1 + ‖w‖ := by simpa only [norm_one, add_comm] using norm_sub_le w 1
  have hp : 0 < 1 + ‖w‖ := by positivity
  have hlr := Real.log_le_log hr (show ‖w‖ ≤ 1 + ‖w‖ by linarith)
  have hls := Real.log_le_log hs hle
  have hl : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
  have hq (s : ℝ) (hs : 0 < s) : 0 ≤ Real.log (1 + sixthRoot s) :=
    Real.log_nonneg (by linarith [sixthRoot_pos hs])
  have h : -(2 * Real.log (1 + ‖w‖)) ≤ robinsonLogDensity w := by
    unfold robinsonLogDensity robinsonRadialLog
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith [hq _ (sq_pos_of_pos hr), hq _ (sq_pos_of_pos hs)]
  have hh := Real.exp_le_exp.mpr h
  rw [show 2 * Real.log (1 + ‖w‖) = Real.log ((1 + ‖w‖)^2) by rw [Real.log_pow]; norm_num,
    Real.exp_neg, Real.exp_log (pow_pos hp _)] at hh
  exact hh

private lemma meromorphicAt_of_puncturedBall_norm_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hb : ∀ z ∈ ball c R \ {c}, ‖f z‖ ≤ M) : MeromorphicAt f c := by
  let g := Function.update f c (limUnder (𝓝[≠] c) f)
  have hg : DifferentiableOn ℂ g (ball c R) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hR) hf
      ⟨M, fun _ ⟨z, hz, he⟩ => he ▸ hb z hz⟩
  have hga : AnalyticAt ℂ g c := hg.analyticAt (ball_mem_nhds _ hR)
  refine hga.meromorphicAt.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ c)
  exact Function.update_of_ne hz _ _

private lemma frequently_norm_le_one_of_not_meromorphicAt {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (h0 : ∀ z ∈ ball c R \ {c}, f z ≠ 0) (hne : ¬ MeromorphicAt f c) :
    ∃ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ 1 := by
  by_contra! h
  have he : ∀ᶠ z in 𝓝[≠] c, 1 < ‖f z‖ := by simpa only [not_frequently, not_le] using h
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp he
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  have hs : ball c r \ {c} ⊆ ball c R \ {c} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have hinv : DifferentiableOn ℂ (fun z => (f z)⁻¹) (ball c r \ {c}) :=
    (hf.mono hs).inv fun z hz => h0 z (hs hz)
  have hm := meromorphicAt_of_puncturedBall_norm_bound hr hinv (M := 1) fun z hz => by
    have hzδ : dist z c < δ := (show dist z c < r from hz.1).trans_le (min_le_right _ _)
    have hz0 : z ≠ c := hz.2
    rw [norm_inv, ← inv_one]
    exact inv_anti₀ zero_lt_one (he hzδ hz0).le
  have hi := hm.inv
  exact hne (hi.congr (Eventually.of_forall fun z => inv_inv (f z)))

private lemma frontier_annulus_subset_spheres (c : ℂ) (r R : ℝ) :
    frontier (ball c R \ closedBall c r) ⊆ sphere c r ∪ sphere c R := by
  let U := ball c R \ closedBall c r
  let K := closedBall c R ∩ (ball c r)ᶜ
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hK : IsClosed K := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hsub : U ⊆ K := fun z hz => ⟨ball_subset_closedBall hz.1,
    fun hy => hz.2 (ball_subset_closedBall hy)⟩
  intro z hz
  have hzK := closure_minimal hsub hK (frontier_subset_closure hz)
  have hu : z ∉ U := fun hzU => hz.2 (hU.interior_eq.symm ▸ hzU)
  have hl : r ≤ dist z c := le_of_not_gt hzK.2
  have hh : dist z c ≤ R := hzK.1
  change dist z c = r ∨ dist z c = R
  by_contra! h
  exact hu ⟨lt_of_le_of_ne hh h.2, not_le_of_gt (lt_of_le_of_ne hl (Ne.symm h.1))⟩

private lemma norm_le_between_bounded_spheres {f : ℂ → ℂ} {c z : ℂ} {R r₁ r₂ M : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : r₂ < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (h₁ : ∀ t ∈ sphere c r₁, ‖f t‖ ≤ M) (h₂ : ∀ t ∈ sphere c r₂, ‖f t‖ ≤ M)
    (hz₁ : r₁ < dist z c) (hz₂ : dist z c < r₂) : ‖f z‖ ≤ M := by
  let U := ball c r₂ \ closedBall c r₁
  let K := closedBall c r₂ ∩ (ball c r₁)ᶜ
  have hK : IsClosed K := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hsub : U ⊆ K := fun w hw => ⟨ball_subset_closedBall hw.1,
    fun hy => hw.2 (ball_subset_closedBall hy)⟩
  have hd : DifferentiableOn ℂ f (closure U) := hf.mono fun w hw => by
    have hwK := closure_minimal hsub hK hw
    refine ⟨lt_of_le_of_lt (show dist w c ≤ r₂ from hwK.1) hr₂, ?_⟩
    rintro (rfl : w = c)
    exact hwK.2 (mem_ball_self hr₁)
  have hdc : DiffContOnCl ℂ f U := ⟨hd.mono subset_closure, hd.continuousOn⟩
  have hz : z ∈ U := ⟨hz₂, not_le_of_gt hz₁⟩
  refine norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset sdiff_subset) hdc (fun w hw => ?_) (subset_closure hz)
  rcases frontier_annulus_subset_spheres c r₁ r₂ hw with h | h
  · exact h₁ w h
  · exact h₂ w h

private lemma meromorphicAt_of_bounded_arbitrarily_small_spheres {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hb : ∀ δ > 0, ∃ r ∈ Ioo (0 : ℝ) δ, ∀ z ∈ sphere c r, ‖f z‖ ≤ M) :
    MeromorphicAt f c := by
  obtain ⟨r₂, hr₂, h₂⟩ := hb R hR
  refine meromorphicAt_of_puncturedBall_norm_bound (M := M) hr₂.1
    (hf.mono (sdiff_subset_sdiff_left (ball_subset_ball hr₂.2.le))) fun z hz => ?_
  have hd : 0 < dist z c := dist_pos.mpr hz.2
  obtain ⟨r₁, hr₁, h₁⟩ := hb (dist z c) hd
  exact norm_le_between_bounded_spheres hr₁.1 hr₂.2 hf h₁ h₂ hr₁.2 hz.1

private lemma robinsonDensity_mul_norm_deriv_le_on_disc {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (h0 : ∀ z ∈ closedBall c R, f z ≠ 0) (h1 : ∀ z ∈ closedBall c R, f z ≠ 1) :
    robinsonDensity (f c) * ‖deriv f c‖ ≤ 108 / R := by
  have hu (z : ℂ) (hz : z ∈ closedBall c R) :
      ContDiffAt ℝ 2 (fun w => robinsonLogDensity (f w)) z :=
    (contDiffAt_robinsonLogDensity (h0 z hz) (h1 z hz)).comp z
      ((hf z hz).contDiffAt.restrict_scalars ℝ)
  have hv := exp_mul_norm_deriv_le_of_laplacian (C := 54) hR (by norm_num) hf hu (by
    intro z hz
    have hl := laplacian_robinsonLogDensity_comp_le (hf z (ball_subset_closedBall hz))
      (h0 z (ball_subset_closedBall hz)) (h1 z (ball_subset_closedBall hz))
    simpa only [robinsonDensity, div_pow, show (54 : ℝ)^2 = 2916 by norm_num] using hl)
  simpa only [robinsonDensity, show (2 : ℝ) * 54 = 108 by norm_num] using hv

private def puncturedDiscLift (f : ℂ → ℂ) (c w : ℂ) : ℂ := f (c + Complex.exp w)

private lemma center_add_exp_mem_puncturedBall {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w.re < Real.log R) : c + Complex.exp w ∈ ball c R \ {c} := by
  constructor
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, ← Real.exp_log hR]
    exact Real.exp_lt_exp.mpr hw
  · simp [Complex.exp_ne_zero]

private lemma analyticAt_puncturedDiscLift {f : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c})) (hw : w.re < Real.log R) :
    AnalyticAt ℂ (puncturedDiscLift f c) w := by
  have hmem := center_add_exp_mem_puncturedBall (c := c) hR hw
  have ha := hf.analyticAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hmem)
  have hb : AnalyticAt ℂ (fun u : ℂ => c + Complex.exp u) w := analyticAt_const.add analyticAt_cexp
  exact AnalyticAt.comp (g := f) (f := fun u : ℂ => c + Complex.exp u) ha hb

private lemma robinsonDensity_mul_norm_deriv_puncturedDiscLift_le {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (h0 : ∀ z ∈ ball c R \ {c}, f z ≠ 0) (h1 : ∀ z ∈ ball c R \ {c}, f z ≠ 1)
    (hw : w.re < Real.log R) :
    robinsonDensity (puncturedDiscLift f c w) * ‖deriv (puncturedDiscLift f c) w‖ ≤
      216 / (Real.log R - w.re) := by
  let r := (Real.log R - w.re) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hw)
  have hsub (z : ℂ) (hz : z ∈ closedBall w r) : z.re < Real.log R := by
    have hd : ‖z - w‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have he := re_le_norm (z - w)
    rw [sub_re] at he
    dsimp only [r] at hd
    linarith
  have h := robinsonDensity_mul_norm_deriv_le_on_disc hr
    (fun z hz => analyticAt_puncturedDiscLift hR hf (hsub z hz))
    (fun z hz => h0 _ (center_add_exp_mem_puncturedBall hR (hsub z hz)))
    (fun z hz => h1 _ (center_add_exp_mem_puncturedBall hR (hsub z hz)))
  refine h.trans_eq ?_
  dsimp only [r]
  rw [div_div_eq_mul_div]
  norm_num

private def boundedSquaredRadius (w : ℂ) : ℝ := ‖w‖^2 / (1 + ‖w‖^2)

private lemma hasDerivAt_boundedSquaredRadius_comp {F : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hF : HasDerivAt F v t) : HasDerivAt (fun s => boundedSquaredRadius (F s))
      (2 * inner ℝ (F t) v / (1 + ‖F t‖^2)^2) t := by
  have h := hF.norm_sq.div (hF.norm_sq.const_add 1) (by positivity)
  change HasDerivAt (fun s => ‖F s‖^2 / (1 + ‖F s‖^2)) _ t
  convert h using 1
  ring

private lemma norm_boundedSquaredRadius_deriv_le {w v : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ‖2 * inner ℝ w v / (1 + ‖w‖^2)^2‖ ≤ 2 * robinsonDensity w * ‖v‖ := by
  let r := ‖w‖
  have hr : 0 ≤ r := norm_nonneg _
  have hp : 0 < 1 + r^2 := by positivity
  have h₁ : (1 + r)^2 ≤ 2 * (1 + r^2) := by nlinarith [sq_nonneg (r - 1)]
  have h₂ : 2 * r ≤ 1 + r^2 := by nlinarith [sq_nonneg (r - 1)]
  have h₃ : (2 * r) / (1 + r^2)^2 ≤ 2 * ((1 + r)^2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hp) (by positivity)]
    have he := mul_le_mul h₂ h₁ (by positivity) (by positivity : 0 ≤ 1 + r^2)
    nlinarith only [he]
  calc
    _ = (2 * |inner ℝ w v| / (1 + r^2)^2) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hp), abs_mul,
        abs_of_nonneg (by norm_num)]
    _ ≤ 2 * (r * ‖v‖) / (1 + r^2)^2 := by
      gcongr
      exact abs_real_inner_le_norm w v
    _ = (2 * r / (1 + r^2)^2) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h₃.trans
      (mul_le_mul_of_nonneg_left (inv_one_add_norm_sq_le_robinsonDensity h0 h1) (by norm_num)))
      (norm_nonneg _)

private def verticalLine (s t : ℝ) : ℂ := (s : ℂ) + (t : ℂ) * I

private lemma hasDerivAt_verticalLine (s t : ℝ) : HasDerivAt (verticalLine s) I t := by
  have h : HasDerivAt (fun q : ℝ => (q : ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  change HasDerivAt (fun q : ℝ => (s : ℂ) + (q : ℂ) * I) I t
  simpa only [one_mul] using (h.mul_const I).const_add (s : ℂ)

private lemma norm_deriv_boundedSquaredRadius_puncturedDiscLift_le {f : ℂ → ℂ} {c : ℂ} {R s : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (h0 : ∀ z ∈ ball c R \ {c}, f z ≠ 0) (h1 : ∀ z ∈ ball c R \ {c}, f z ≠ 1)
    (hs : s < Real.log R) (t : ℝ) :
    HasDerivAt (fun q => boundedSquaredRadius (puncturedDiscLift f c (verticalLine s q)))
      (2 * inner ℝ (puncturedDiscLift f c (verticalLine s t))
        (deriv (puncturedDiscLift f c) (verticalLine s t) * I) /
        (1 + ‖puncturedDiscLift f c (verticalLine s t)‖^2)^2) t ∧
      ‖2 * inner ℝ (puncturedDiscLift f c (verticalLine s t))
        (deriv (puncturedDiscLift f c) (verticalLine s t) * I) /
        (1 + ‖puncturedDiscLift f c (verticalLine s t)‖^2)^2‖ ≤ 432 / (Real.log R - s) := by
  let w := verticalLine s t
  have hw : w.re = s := by simp [w, verticalLine, mul_re]
  have hw' : w.re < Real.log R := hw ▸ hs
  have hfd := (analyticAt_puncturedDiscLift hR hf hw').differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun q => puncturedDiscLift f c (verticalLine s q))
      (deriv (puncturedDiscLift f c) w * I) t :=
    hfd.comp (h₂ := puncturedDiscLift f c) t (hasDerivAt_verticalLine s t)
  refine ⟨hasDerivAt_boundedSquaredRadius_comp hcomp, ?_⟩
  have hmem := center_add_exp_mem_puncturedBall (c := c) hR hw'
  have h := norm_boundedSquaredRadius_deriv_le (v := deriv (puncturedDiscLift f c) w * I)
    (h0 _ hmem) (h1 _ hmem)
  have hb := robinsonDensity_mul_norm_deriv_puncturedDiscLift_le hR hf h0 h1 hw'
  rw [hw] at hb
  rw [norm_mul, norm_I, mul_one, mul_assoc] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

private lemma puncturedDiscLift_verticalLine_arg {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ sphere c r) :
    puncturedDiscLift f c (verticalLine (Real.log r) (Complex.arg (z - c))) = f z := by
  have he : ‖z-c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hw : Complex.exp (verticalLine (Real.log r) (Complex.arg (z - c))) = z - c := by
    rw [verticalLine, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, ← he,
      Complex.norm_mul_exp_arg_mul_I]
  rw [puncturedDiscLift, hw, add_sub_cancel]

private lemma boundedSquaredRadius_le_half {w : ℂ} (hw : ‖w‖ ≤ 1) :
    boundedSquaredRadius w ≤ 1 / 2 := by
  have h := (sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hw
  rw [boundedSquaredRadius, div_le_iff₀ (by positivity)]
  nlinarith

private lemma norm_le_two_of_boundedSquaredRadius {w : ℂ} (hw : boundedSquaredRadius w ≤ 4 / 5) :
    ‖w‖ ≤ 2 := by
  rw [boundedSquaredRadius, div_le_iff₀ (by positivity)] at hw
  apply (sq_le_sq₀ (norm_nonneg w) (by norm_num)).mp
  nlinarith

private lemma norm_le_two_on_bounded_sphere {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (h0 : ∀ z ∈ ball c R \ {c}, f z ≠ 0) (h1 : ∀ z ∈ ball c R \ {c}, f z ≠ 1)
    (hgap : 5000 * π < Real.log R - Real.log r) {z₀ : ℂ}
    (hz₀ : z₀ ∈ sphere c r) (hz₀' : ‖f z₀‖ ≤ 1) (z : ℂ) (hz : z ∈ sphere c r) : ‖f z‖ ≤ 2 := by
  let s := Real.log r
  let P (t : ℝ) := boundedSquaredRadius (puncturedDiscLift f c (verticalLine s t))
  have hs : s < Real.log R := by dsimp only [s]; linarith [Real.pi_pos]
  have h (t : ℝ) := norm_deriv_boundedSquaredRadius_puncturedDiscLift_le hR hf h0 h1 hs t
  have hd (t : ℝ) : DifferentiableAt ℝ P t := (h t).1.differentiableAt
  have hdb (t : ℝ) : ‖deriv P t‖ ≤ 432 / (Real.log R - s) := by
    rw [(h t).1.deriv]
    exact (h t).2
  let t := Complex.arg (z - c)
  let t₀ := Complex.arg (z₀ - c)
  have hdist : ‖t - t₀‖ ≤ 2 * π := by
    rw [Real.norm_eq_abs]
    have he : |t - t₀| ≤ |t| + |t₀| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le t (-t₀)
    exact he.trans (by dsimp only [t, t₀]; linarith [Complex.abs_arg_le_pi (z - c),
      Complex.abs_arg_le_pi (z₀ - c)])
  have hb := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun q _ => hd q) (fun q _ => hdb q) (mem_univ t₀) (mem_univ t)
  have hδ : 0 < Real.log R - s := sub_pos.mpr hs
  have hvar : ‖P t - P t₀‖ ≤ 3 / 10 := by
    refine hb.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans ?_)
    rw [show 432 / (Real.log R - s) * (2 * π) = (864 * π) / (Real.log R - s) by ring,
      div_le_iff₀ hδ]
    dsimp only [s]
    nlinarith [Real.pi_pos]
  have hP : P t₀ ≤ 1 / 2 := by
    dsimp only [P, s, t₀]
    rw [puncturedDiscLift_verticalLine_arg hr hz₀]
    exact boundedSquaredRadius_le_half hz₀'
  have he : P t ≤ 4 / 5 := by
    rw [Real.norm_eq_abs] at hvar
    linarith [le_abs_self (P t - P t₀)]
  dsimp only [P, s, t] at he
  rw [puncturedDiscLift_verticalLine_arg hr hz] at he
  exact norm_le_two_of_boundedSquaredRadius he

/-- A function holomorphic in a punctured disk and omitting `0` and `1` there is meromorphic
at the center. The derivative estimate on the logarithmic lift controls the oscillation of
`‖f‖² / (1 + ‖f‖²)` on small circles. -/
theorem meromorphicAt_of_omits_zero_one {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (h0 : ∀ z ∈ ball c R \ {c}, f z ≠ 0) (h1 : ∀ z ∈ ball c R \ {c}, f z ≠ 1) :
    MeromorphicAt f c := by
  by_contra hne
  have hfreq := frequently_norm_le_one_of_not_meromorphicAt hR hf h0 hne
  refine hne (meromorphicAt_of_bounded_arbitrarily_small_spheres (M := 2) hR hf ?_)
  intro δ hδ
  let b := min δ (R * Real.exp (-(5000 * π)))
  have hb : 0 < b := lt_min hδ (mul_pos hR (Real.exp_pos _))
  have hball : ∀ᶠ z : ℂ in 𝓝[≠] c, z ∈ ball c b :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hb)
  obtain ⟨z, ⟨hz, hzball⟩, hzc⟩ :=
    ((hfreq.and_eventually hball).and_eventually self_mem_nhdsWithin).exists
  let r := dist z c
  have hr : 0 < r := dist_pos.mpr hzc
  have hrδ : r < δ := (show r < b from hzball).trans_le (min_le_left _ _)
  have hr' : r < R * Real.exp (-(5000 * π)) := (show r < b from hzball).trans_le (min_le_right _ _)
  have hlog := Real.log_lt_log hr hr'
  rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hgap : 5000 * π < Real.log R - Real.log r := by linarith
  refine ⟨r, ⟨hr, hrδ⟩,
    norm_le_two_on_bounded_sphere hr hR hf h0 h1 hgap (show z ∈ sphere c r from rfl) hz⟩

end Complex
