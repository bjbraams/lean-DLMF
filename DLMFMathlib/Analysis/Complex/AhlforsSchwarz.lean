/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Ahlfors–Schwarz estimate at the center of a disk

A pullback density of the form `exp u * ‖f′‖` is compared with the disk metric by maximizing
its product with the quadratic disk cutoff. At a positive local maximum, the logarithm of
`‖f′‖` is harmonic and the Laplacian of the log cutoff is explicit.
-/

public noncomputable section

open Complex Filter Gradient InnerProductSpace Laplacian Metric Set
open scoped Real Topology

namespace Complex

private lemma laplacian_log_ball_cutoff (c z : ℂ) {R : ℝ} (h : 0 < R^2 - ‖z - c‖^2) :
    Δ (fun w : ℂ => Real.log (R^2 - ‖w - c‖^2)) z = -4 * R^2 / (R^2 - ‖z - c‖^2)^2 := by
  let g : ℂ → ℂ := fun w => w - c
  let u : ℂ → ℝ := fun w => ‖g w‖^2
  let l : ℝ → ℝ := fun s => Real.log (R^2 - s)
  have hg : AnalyticAt ℂ g z := analyticAt_id.sub analyticAt_const
  have hu : ContDiffAt ℝ 2 u z := (hg.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hc : ContDiffAt ℝ 2 (fun s : ℝ => R^2 - s) (u z) := contDiffAt_const.sub contDiffAt_id
  have hl : ContDiffAt ℝ 2 l (u z) := hc.log h.ne'
  have hd (s : ℝ) (hs : 0 < R ^ 2 - s) : HasDerivAt l (-(R ^ 2 - s)⁻¹) s := by
    have h := ((hasDerivAt_id s).const_sub (R^2)).log hs.ne'
    simpa only [l, id_eq, neg_div, one_div] using h
  have he : deriv l =ᶠ[𝓝 (u z)] fun s => -(R ^ 2 - s)⁻¹ := by
    filter_upwards [gt_mem_nhds (sub_pos.mp h)] with s hs
    exact (hd s (sub_pos.mpr hs)).deriv
  have hdd : deriv (deriv l) (u z) = -(R^2 - u z)⁻¹ ^ 2 := by
    rw [he.deriv_eq]
    have he := (((hasDerivAt_id (u z)).const_sub (R^2)).inv h.ne').neg
    have he' : deriv (fun s => -(R ^ 2 - s)⁻¹) (u z) =
        -(- -1 / (R ^ 2 - u z) ^ 2) := he.deriv
    rw [he']
    simp [div_eq_mul_inv, inv_pow]
  have hgd : deriv g z = 1 := by simp [g]
  change Δ (l ∘ u) z = -4 * R ^ 2 / (R ^ 2 - u z) ^ 2
  rw [hl.laplacian_comp hu, hdd, (hd _ h).deriv]
  rw [show (‖∇ u z‖ ^ 2) = 4 * (u z) * ‖deriv g z‖ ^ 2 from
    TauCeti.norm_gradient_norm_sq_sq_of_differentiableAt hg.differentiableAt,
    show Δ u z = 4 * ‖deriv g z‖ ^ 2 from TauCeti.laplacian_norm_sq_of_analyticAt hg,
    hgd, norm_one]
  have hU : R^2 - u z ≠ 0 := h.ne'
  field_simp [hU]
  ring

private lemma pos_ball_cutoff {c z : ℂ} {R : ℝ} (hz : z ∈ ball c R) : 0 < R^2 - ‖z-c‖^2 := by
  have hz' : ‖z-c‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hz'.le)).mpr hz')

private lemma isLocalMax_log_ball_weight {u : ℂ → ℝ} {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hz : z ∈ ball c R) (hne : deriv f z ≠ 0) (hf : AnalyticAt ℂ f z)
    (hmax : IsMaxOn (fun w : ℂ => (R^2 - ‖w-c‖^2) * (Real.exp (u w) * ‖deriv f w‖))
      (closedBall c R) z) :
    IsLocalMax (fun w : ℂ => Real.log (R^2 - ‖w-c‖^2) + u w + Real.log ‖deriv f w‖) z := by
  let Q : ℂ → ℝ := fun w => (R^2 - ‖w-c‖^2) * (Real.exp (u w) * ‖deriv f w‖)
  have hpos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hne
  have hv : ∀ᶠ w in 𝓝 z, 0 < ‖deriv f w‖ :=
    hf.deriv.continuousAt.norm.eventually (lt_mem_nhds hpos)
  have he (w : ℂ) (hw : w ∈ ball c R) (hwp : 0 < ‖deriv f w‖) :
      Real.log (Q w) = Real.log (R^2 - ‖w-c‖^2) + u w + Real.log ‖deriv f w‖ := by
    unfold Q
    rw [Real.log_mul (pos_ball_cutoff hw).ne' (mul_pos (Real.exp_pos _) hwp).ne',
      Real.log_mul (Real.exp_pos _).ne' hwp.ne', Real.log_exp]
    ring
  change ∀ᶠ w in 𝓝 z, _ ≤ _
  filter_upwards [isOpen_ball.mem_nhds hz, hv] with w hw hwp
  rw [← he w hw hwp, ← he z hz hpos]
  exact Real.log_le_log (mul_pos (pos_ball_cutoff hw) (mul_pos (Real.exp_pos _) hwp))
    (hmax (ball_subset_closedBall hw))

private lemma ball_weight_le_of_maximum {f : ℂ → ℂ} {u : ℂ → ℝ} {c z : ℂ} {R C : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hz : z ∈ ball c R) (hn : deriv f z ≠ 0)
    (hA : AnalyticAt ℂ f z) (hu : ContDiffAt ℝ 2 u z)
    (hcurv : (Real.exp (u z) * ‖deriv f z‖ / C)^2 ≤ Δ u z)
    (hmax : IsMaxOn (fun w : ℂ => (R^2 - ‖w-c‖^2) * (Real.exp (u w) * ‖deriv f w‖))
      (closedBall c R) z) :
    (R^2 - ‖z-c‖^2) * (Real.exp (u z) * ‖deriv f z‖) ≤ 2 * C * R := by
  let P := Real.exp (u z) * ‖deriv f z‖
  have hcut := pos_ball_cutoff hz
  have hQz : 0 ≤ (R^2 - ‖z-c‖^2) * P :=
    mul_nonneg hcut.le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hloc := isLocalMax_log_ball_weight hz hn hA hmax
  have hl₁ : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (R ^ 2 - ‖w-c‖^2)) z :=
    (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)).log hcut.ne'
  have hl₂ := hA.deriv.harmonicAt_log_norm hn
  have hlap := TauCeti.laplacian_nonpos_of_isLocalMax ((hl₁.add hu).add hl₂.1) hloc
  have hsum := (hl₁.add hu).laplacian_add hl₂.1
  change Δ (fun w : ℂ => Real.log (R^2 - ‖w-c‖^2) + u w + Real.log ‖deriv f w‖) z = _ at hsum
  rw [hsum] at hlap
  have hsum' := hl₁.laplacian_add hu
  change Δ (fun w : ℂ => Real.log (R^2 - ‖w-c‖^2) + u w) z = _ at hsum'
  rw [hsum', laplacian_log_ball_cutoff c z hcut, hl₂.2.self_of_nhds] at hlap
  simp only [Pi.zero_apply, add_zero] at hlap
  have hb : (P / C)^2 ≤ 4 * R^2 / (R^2 - ‖z-c‖^2)^2 := by
    apply hcurv.trans
    have he : -4 * R^2 / (R^2 - ‖z-c‖^2)^2 = -(4 * R^2 / (R^2 - ‖z-c‖^2)^2) := by ring
    rw [he] at hlap
    linarith only [hlap]
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hC) (sq_pos_of_pos hcut)] at hb
  change (R^2 - ‖z-c‖^2) * P ≤ _
  apply (sq_le_sq₀ hQz (by positivity)).mp
  rw [mul_pow]
  nlinarith only [hb]

/-- The center estimate from the Ahlfors–Schwarz lemma. The log weight `u` and the holomorphic
map `f` have pullback density `exp u * ‖f′‖` with curvature at most `-1 / C²` on the disk. -/
theorem exp_mul_norm_deriv_le_of_laplacian {f : ℂ → ℂ} {u : ℂ → ℝ} {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hu : ∀ z ∈ closedBall c R, ContDiffAt ℝ 2 u z)
    (hcurv : ∀ z ∈ ball c R, (Real.exp (u z) * ‖deriv f z‖ / C)^2 ≤ Δ u z) :
    Real.exp (u c) * ‖deriv f c‖ ≤ 2 * C / R := by
  let P : ℂ → ℝ := fun z => Real.exp (u z) * ‖deriv f z‖
  let Q : ℂ → ℝ := fun z => (R^2 - ‖z-c‖^2) * P z
  have hc : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hQ : ContinuousOn Q (closedBall c R) := by
    have hu' : ContinuousOn u (closedBall c R) := fun w hw =>
      (hu w hw).continuousAt.continuousWithinAt
    have hf' : ContinuousOn (deriv f) (closedBall c R) := fun w hw =>
      (hf w hw).deriv.continuousAt.continuousWithinAt
    exact (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn.mul
      ((Real.continuous_exp.comp_continuousOn hu').mul hf'.norm)
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨c, hc⟩ hQ
  have hcenter : Q c = R^2 * P c := by simp [Q]
  by_cases hpc : P c = 0
  · change P c ≤ _
    simp [hpc, (by positivity : 0 ≤ 2 * C / R)]
  have hQz : 0 < Q z := by
    have hQ0 : 0 < Q c := by
      rw [hcenter]
      exact mul_pos (sq_pos_of_pos hR)
        ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).lt_of_ne' hpc)
    exact hQ0.trans_le (hzmax hc)
  have hpz : 0 < P z := by
    have hp : 0 ≤ P z := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    exact hp.lt_of_ne' (fun hp' => hQz.ne' (by simp [Q, hp']))
  have hcut : 0 < R^2 - ‖z-c‖^2 := pos_of_mul_pos_left hQz hpz.le
  have hz' : z ∈ ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp (sub_pos.mp hcut)
  have hn : deriv f z ≠ 0 := fun h => hpz.ne' (by simp [P, h])
  have hQbound : Q z ≤ 2 * C * R :=
    ball_weight_le_of_maximum hR hC hz' hn (hf z hz) (hu z hz) (hcurv z hz') hzmax
  have hQboundc := (hzmax hc).trans hQbound
  rw [hcenter] at hQboundc
  change P c ≤ _
  rw [le_div_iff₀ hR]
  apply le_of_mul_le_mul_left _ hR
  nlinarith only [hQboundc]

end Complex
