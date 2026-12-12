/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Core.Basic
import DLMF.Core.ImproperIntegrals
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Legendre.SecondKind
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Hypergeometric.IntegralRepresentations
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fractional Legendre integrals and infinite Laplace moments

Fractional integral continuation, iterated tail primitives and Heine's infinite
Laplace moments supply the tools for DLMF §§14.6(ii) and 14.12. Principal
complex powers retain their slit-plane domains.

## Main results

* `LaplaceIntegrals.primitive`.
* `LaplaceIntegrals.heineKernel`.
* `LaplaceIntegrals.heine`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core
open DLMF.OrthogonalPolynomials

namespace DLMF.Legendre

open DLMF.OrthogonalPolynomials

/-! ### A fractional integral on the cut plane -/

/-- `z s` lies in the cut plane for `z` in the cut plane and `s ∈ [0,1]`. -/
theorem LaplaceIntegrals.mul_mem_cutPlane {z : ℂ} (hz : z ∈ cutPlane) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    z * s ∈ cutPlane := by
  have h := starConvex_zero_cutPlane hz (by linarith [hs.2] : (0:ℝ) ≤ 1 - s) hs.1 (by ring)
  simpa [Complex.real_smul, mul_comm] using h

/-- `z ↦ ∫_0^1 w(s) F(z s) ds` is analytic on the cut plane when `F` is and `w` is integrable. -/
theorem LaplaceIntegrals.analyticOnNhd_integral {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F cutPlane) {w : ℝ → ℂ}
    (hw : IntervalIntegrable w volume 0 1) :
    AnalyticOnNhd ℂ (fun z => ∫ s : ℝ in (0:ℝ)..1, w s * F (z * s)) cutPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z0 hz0 => ?_) isOpen_cutPlane
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_cutPlane z0 hz0
  set ε := r/2 with hε
  have hεpos : 0 < ε := by positivity
  have hcb : Metric.closedBall z0 ε ⊆ cutPlane := fun z hz =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))
  set K := (fun p : ℂ × ℝ => p.1 * p.2) '' (Metric.closedBall z0 ε ×ˢ Icc (0:ℝ) 1)
  have hK : IsCompact K := ((isCompact_closedBall z0 ε).prod isCompact_Icc).image (by fun_prop)
  have hKsub : K ⊆ cutPlane := by
    rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    exact LaplaceIntegrals.mul_mem_cutPlane (hcb hz) hs
  have hdF : ContinuousOn (deriv F) cutPlane := (hF.deriv).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hdF.mono hKsub)
  have hIcc : ∀ s ∈ uIoc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
  have hcont : ∀ z ∈ cutPlane, ContinuousOn (fun s : ℝ => F (z * s)) (uIcc 0 1) := by
    intro z hz s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact (ContinuousAt.comp (g := F) (f := fun s : ℝ => z * (s:ℂ))
      (hF _ (LaplaceIntegrals.mul_mem_cutPlane hz hs)).continuousAt
          (by fun_prop)).continuousWithinAt
  have hcont' : ContinuousOn (fun s : ℝ => deriv F (z0 * s) * s) (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact ((ContinuousAt.comp (g := deriv F) (f := fun s : ℝ => z0 * (s:ℂ))
      (hF.deriv _ (LaplaceIntegrals.mul_mem_cutPlane hz0 hs)).continuousAt (by fun_prop)).mul
      (continuous_ofReal.continuousAt)).continuousWithinAt
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => w s * F (z * s)) (F' := fun z s => w s * (deriv F (z * s) * s))
    (x₀ := z0) (bound := fun s => ‖w s‖ * C) (μ := volume) (a := 0) (b := 1)
        (Metric.ball_mem_nhds z0 hεpos)
    (by
      filter_upwards [isOpen_cutPlane.mem_nhds hz0] with z hz
      exact (hw.mul_continuousOn (hcont z hz)).def'.aestronglyMeasurable)
    (hw.mul_continuousOn (hcont z0 hz0))
    ((hw.mul_continuousOn hcont').def'.aestronglyMeasurable)
    (Eventually.of_forall fun s hs z hz => by
      have hs' := hIcc s hs
      have hzK : z * s ∈ K := ⟨⟨z, s⟩, ⟨Metric.ball_subset_closedBall hz, hs'⟩, rfl⟩
      rw [norm_mul, norm_mul]
      gcongr
      calc ‖deriv F (z * s)‖ * ‖(s:ℂ)‖ ≤ C * 1 := by
            gcongr
            · exact le_trans (norm_nonneg _) (hC _ hzK)
            · exact hC _ hzK
            · rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hs'.1]; exact hs'.2
        _ = C := mul_one C)
    (hw.norm.mul_const C)
    (Eventually.of_forall fun s hs z hz => by
      have hs' := hIcc s hs
      have hzc : z * s ∈ cutPlane :=
          LaplaceIntegrals.mul_mem_cutPlane (hcb (Metric.ball_subset_closedBall hz)) hs'
      have hd := ((hF _ hzc).differentiableAt.hasDerivAt).comp z (hasDerivAt_mul_const (s:ℂ))
      exact hd.const_mul (w s))
  exact h.2.differentiableAt

/-- DLMF 15.6.8 with `d = 1` on the cut plane:
`Γ(μ) 𝐅(a,b;1+μ;z) = ∫_0^1 (1-s)^{μ-1} 𝐅(a,b;1;zs) ds`. -/
theorem LaplaceIntegrals.fractional_cutPlane (a b : ℂ) {μ : ℂ} (hμ : 0 < μ.re) {z : ℂ}
    (hz : z ∈ cutPlane) :
    Gamma μ * regularizedGaussHypergeometric a b (1+μ) z =
      ∫ s : ℝ in (0:ℝ)..1, (1-(s:ℂ))^(μ-1) * regularizedGaussHypergeometric a b 1 (z * s) := by
  have hw : IntervalIntegrable (fun s : ℝ => (1-(s:ℂ))^(μ-1)) volume 0 1 := by
    simpa using betaIntegral_convergent (u := 1) (by norm_num) hμ
  refine eqOn_cutPlane_of_eqOn_disk
      (f := fun z => Gamma μ * regularizedGaussHypergeometric a b (1+μ) z)
    (fun z hz => analyticAt_const.mul (analyticOnNhd_regularizedGaussHypergeometric a b _ z hz))
    (LaplaceIntegrals.analyticOnNhd_integral
        (analyticOnNhd_regularizedGaussHypergeometric a b 1) hw)
        (fun z hz => ?_) hz
  have hfr := fractional_integral (a := a) (b := b) (c := 1+μ) (d := 1) (by norm_num)
    (by simpa using hμ) hz
  rw [show 1+μ-1 = μ by ring] at hfr
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz,
      hfr, ← mul_assoc,
    mul_one_div_cancel (Gamma_ne_zero_of_re_pos hμ), one_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hzs : ‖z*s‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc ‖z‖*s ≤ ‖z‖*1 := by gcongr; exact hs.2
      _ < 1 := by rw [mul_one]; exact hz
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hzs, sub_self,
      cpow_zero, mul_one, mul_comm]

/-- Order-derivative relation `(1-z²) 𝑸' + μ z 𝑸^μ_ν = (ν+μ+1) (z²-1)^{1/2} 𝑸^{μ+1}_ν`. -/
theorem LaplaceIntegrals.olverQ_order_deriv (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    (1-z^2)*deriv (olverQ ν μ) z + μ*z*olverQ ν μ z =
      (ν+μ+1)*legendreBranchPower 1 z*olverQ ν (μ+1) z := by
  have h7 := olverQ_order_degree_recurrence ν μ hz
  have h4 := deriv_olverQ_recurrence_degree_add_one ν μ hz
  linear_combination h4 + (ν+μ+1)*h7

/-- `g_k(z) = (z²-1)^{k/2} Q^{-k}_ν(z)`. -/
@[expose]
noncomputable def LaplaceIntegrals.primitive (ν : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  legendreBranchPower k z * associatedQ ν (-k) z

/-- The defining equation of `primitive`. -/
theorem LaplaceIntegrals.primitive_def (ν : ℂ) (k : ℕ) (z : ℂ) :
    primitive ν k z = legendreBranchPower k z * associatedQ ν (-k) z := rfl

/-- `g_0 = Q_ν`. -/
theorem LaplaceIntegrals.primitive_zero (ν z : ℂ) : LaplaceIntegrals.primitive ν 0 z =
    associatedQ ν 0 z := by
  simp [LaplaceIntegrals.primitive, legendreBranchPower]

/-- `g_{k+1}' = g_k` on the principal sheet, for `ν ≠ k`. -/
theorem LaplaceIntegrals.hasDerivAt_primitive (ν : ℂ) (k : ℕ) (hk : ν ≠ k) {z : ℂ}
    (hz : z-1 ∈ slitPlane) :
    HasDerivAt (LaplaceIntegrals.primitive ν (k+1)) (LaplaceIntegrals.primitive ν k z) z := by
  set C : ℂ := exp (-((k+1:ℕ):ℂ)*π*I)*Gamma (ν+-((k+1:ℕ):ℂ)+1)
  have hQ := ((olverQ_analytic ν (-((k+1:ℕ):ℂ)) z hz).differentiableAt.hasDerivAt).const_mul C
  have h := (hasDerivAt_legendreBranchPower ((k+1:ℕ):ℂ) hz).mul hQ
  have e : LaplaceIntegrals.primitive ν (k+1) = fun w => legendreBranchPower ((k+1:ℕ):ℂ) w *
      (C * olverQ ν (-((k+1:ℕ):ℂ)) w) := by
    funext w; simp only [LaplaceIntegrals.primitive, associatedQ, C]
  rw [e]
  refine h.congr_deriv ?_
  have L := LaplaceIntegrals.olverQ_order_deriv ν (-((k+1:ℕ):ℂ)) hz
  rw [show -((k+1:ℕ):ℂ)+1 = -(k:ℂ) by push_cast; ring] at L
  have hz2 := sq_sub_one_ne_zero_of_sub_one_mem_slitPlane hz
  have hb : legendreBranchPower ((k+1:ℕ):ℂ) z = legendreBranchPower k z *
      legendreBranchPower 1 z := by
    rw [legendreBranchPower_mul]; push_cast; ring_nf
  have hb2 : legendreBranchPower 1 z * legendreBranchPower 1 z = z^2-1 := by
    rw [legendreBranchPower_mul, show (1:ℂ)+1 = 2 by norm_num, legendreBranchPower_two hz]
  have hνk : ν - k ≠ 0 := sub_ne_zero.mpr hk
  have hG : Gamma (ν + -(k:ℂ) + 1) = (ν-k) * Gamma (ν-(k+1)+1) := by
    rw [show ν-(k+1)+1 = ν-k by ring, show ν + -(k:ℂ) + 1 = (ν-k)+1 by ring, Gamma_add_one _ hνk]
  have hE : exp (-((k+1:ℕ):ℂ)*π*I) = -exp (-(k:ℂ)*π*I) := by
    rw [show -((k+1:ℕ):ℂ)*π*I = -(k:ℂ)*π*I + (-(π*I)) by push_cast; ring, exp_add, exp_neg,
      exp_pi_mul_I]; ring
  simp only [LaplaceIntegrals.primitive, associatedQ, C, hE, hb]
  push_cast at hG L ⊢
  have hD : deriv (olverQ ν (-((k:ℂ)+1))) z = -((ν-k)*legendreBranchPower 1 z*olverQ ν (-k) z
      + ((k:ℂ)+1)*z*olverQ ν (-((k:ℂ)+1)) z)/(z^2-1) := by
    field_simp; linear_combination -L
  rw [hG, hD]
  field_simp
  rw [show ν + -((k:ℂ)+1) + 1 = ν - (k+1) + 1 by ring]
  linear_combination (legendreBranchPower k z * (ν-k) * olverQ ν (-k) z * Gamma (ν-(k+1)+1)) * hb2

/-- Continuity of `g_k` on the principal sheet. -/
theorem LaplaceIntegrals.continuousAt_primitive (ν : ℂ) (k : ℕ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ContinuousAt (LaplaceIntegrals.primitive ν k) z := by
  have h1 := (hasDerivAt_legendreBranchPower (k:ℂ) hz).continuousAt
  have h2 := ((olverQ_analytic ν (-(k:ℂ)) z hz).continuousAt).const_mul
    (exp (-(k:ℂ)*π*I)*Gamma (ν+-(k:ℂ)+1))
  have e : LaplaceIntegrals.primitive ν k = fun w => legendreBranchPower (k:ℂ) w *
      (exp (-(k:ℂ)*π*I)*Gamma (ν+-(k:ℂ)+1) * olverQ ν (-(k:ℂ)) w) := by
    funext w; simp only [LaplaceIntegrals.primitive, associatedQ]
  rw [e]; exact h1.mul h2

/-- `g_{k+1}(R) → 0` as `R → ∞` when `k < Re ν`. -/
theorem LaplaceIntegrals.tendsto_primitive (ν : ℂ) (k : ℕ) (hk : (k:ℝ) < ν.re) :
    Tendsto (fun R : ℝ => LaplaceIntegrals.primitive ν (k+1) R) atTop (𝓝 0) := by
  set w : ℂ := ν + -((k+1:ℕ):ℂ) + 1 with hw
  have hwre : 0 < w.re := by rw [hw]; simp; linarith
  set K : ℂ := exp (-((k+1:ℕ):ℂ)*π*I)*Gamma w*(Real.sqrt π/(2^(ν+1)))
  set A := (ν+-((k+1:ℕ):ℂ)+2)/2
  set B := (ν+-((k+1:ℕ):ℂ)+1)/2
  have e : ∀ R : ℝ, LaplaceIntegrals.primitive ν (k+1) R =
      K * ((R:ℂ)^w)⁻¹ * regularizedGaussHypergeometric A B (ν+3/2) (1/(R:ℂ)^2) := by
    intro R
    have hb : legendreBranchPower ((k+1:ℕ):ℂ) R * legendreBranchPower (-((k+1:ℕ):ℂ)) R = 1 := by
      rw [legendreBranchPower_mul, add_neg_cancel]; simp [legendreBranchPower]
    simp only [LaplaceIntegrals.primitive, associatedQ, olverQ, K, A, B, hw]
    rw [div_eq_mul_inv (Real.sqrt π * legendreBranchPower _ _), mul_inv]
    linear_combination (exp (-((k+1:ℕ):ℂ)*π*I)*Gamma (ν+-((k+1:ℕ):ℂ)+1)*Real.sqrt π *
      (2^(ν+1))⁻¹ * ((R:ℂ)^(ν+-((k+1:ℕ):ℂ)+1))⁻¹ *
      regularizedGaussHypergeometric ((ν+-((k+1:ℕ):ℂ)+2)/2) ((ν+-((k+1:ℕ):ℂ)+1)/2) (ν+3/2)
          (1/(R:ℂ)^2)) * hb
  simp_rw [e]
  have h1 : Tendsto (fun R : ℝ => ((R:ℂ)^w)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_atTop hwre).inv_tendsto_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [norm_inv, norm_cpow_eq_rpow_re_of_pos hR]; rfl
  have h2 : Tendsto (fun R : ℝ => regularizedGaussHypergeometric A B (ν+3/2) (1/(R:ℂ)^2)) atTop
      (𝓝 (regularizedGaussHypergeometric A B (ν+3/2) 0)) := by
    have hc := (analyticAt_regularizedGaussHypergeometric A B (ν+3/2)
        zero_mem_cutPlane).continuousAt
    have ht : Tendsto (fun R : ℝ => 1/(R:ℂ)^2) atTop (𝓝 0) := by
      have := ((continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (two_ne_zero (α := ℕ)))))
      simp only [ofReal_zero] at this
      refine this.congr fun R => ?_
      simp [Function.comp]
    exact hc.tendsto.comp ht
  simpa using (tendsto_const_nhds (x := K)).mul h1 |>.mul h2

/-- Real points `t > 1` give `t - 1` in the slit plane. -/
theorem LaplaceIntegrals.one_lt_mem {t : ℝ} (ht : 1 < t) : (t:ℂ)-1 ∈ slitPlane :=
  Or.inl (by simp; linarith)

/-- `∫_x^∞ g_j = -g_{j+1}(x)` for `x > 1` and `j < Re ν`. -/
theorem LaplaceIntegrals.hasIntegralAtTop_primitive (ν : ℂ) (j : ℕ) (hj : (j:ℝ) < ν.re)
    {x : ℝ} (hx : 1 < x) :
    HasIntegralAtTop (fun t : ℝ => LaplaceIntegrals.primitive ν j t) x
        (-LaplaceIntegrals.primitive ν (j+1) x) := by
  have hne : ν ≠ j := fun h => by rw [h] at hj; simp at hj
  have hmem {R : ℝ} (hR : x ≤ R) (t : ℝ) (ht : t ∈ uIcc x R) : 1 < t := by
    rw [uIcc_of_le hR] at ht
    exact hx.trans_le ht.1
  have hfinite (R : ℝ) (hR : x ≤ R) :
      IntervalIntegrable (fun t : ℝ => LaplaceIntegrals.primitive ν j t) volume x R :=
    ContinuousOn.intervalIntegrable fun t ht =>
      ((LaplaceIntegrals.continuousAt_primitive ν j
        (LaplaceIntegrals.one_lt_mem (hmem hR t ht))).comp
        continuous_ofReal.continuousAt).continuousWithinAt
  have hFTC : ∀ R, x ≤ R → ∫ t in x..R, LaplaceIntegrals.primitive ν j t =
      LaplaceIntegrals.primitive ν (j+1) R -
      LaplaceIntegrals.primitive ν (j+1) x := by
    intro R hR
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => LaplaceIntegrals.primitive ν (j+1) t)
      (fun t ht => (LaplaceIntegrals.hasDerivAt_primitive ν j hne
          (LaplaceIntegrals.one_lt_mem (hmem hR t ht))).comp_ofReal)
      (hfinite R hR)
  have h := (LaplaceIntegrals.tendsto_primitive ν j hj).sub_const
      (LaplaceIntegrals.primitive ν (j+1) x)
  rw [zero_sub] at h
  refine ⟨hfinite, h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop x] with R hR
  exact (hFTC R hR).symm

/-- Iterated tails of `Q_ν`. -/
theorem LaplaceIntegrals.iterate_improperAtTop_associatedQ (ν : ℂ) (k : ℕ) (hk : (k:ℝ)-1 < ν.re)
    {x : ℝ} (hx : 1 < x) :
    ((fun f : ℝ → ℂ => fun x => improperAtTop f x)^[k]) (fun x : ℝ => associatedQ ν 0 x) x =
      (-1)^k * LaplaceIntegrals.primitive ν k x := by
  induction k generalizing x with
  | zero => simp [LaplaceIntegrals.primitive_zero]
  | succ k ih =>
    have hk' : (k:ℝ) < ν.re := by push_cast at hk; linarith
    rw [Function.iterate_succ_apply']
    show improperAtTop _ x = _
    have h := (LaplaceIntegrals.hasIntegralAtTop_primitive ν k hk' hx).const_mul ((-1:ℂ)^k)
    have h' : HasIntegralAtTop (((fun f : ℝ → ℂ => fun x => improperAtTop f x)^[k])
        (fun x : ℝ => associatedQ ν 0 x)) x ((-1)^k * -LaplaceIntegrals.primitive ν (k+1) x) := by
      exact h.congr fun t ht => (ih (by linarith) (hx.trans_le ht)).symm
    rw [h'.limUnder_eq]
    ring

/-- Points of the segment from `z` to `2` stay on the principal sheet. -/
theorem LaplaceIntegrals.segment_two_mem {z : ℂ} (hz : z-1 ∈ slitPlane) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    (z + t*(2-z)) - 1 ∈ slitPlane := by
  have h := starConvex_one_slitPlane hz ht.1 (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) (by ring)
  convert h using 1
  simp only [Complex.real_smul, mul_one, ofReal_sub, ofReal_one]
  ring

/-- Iterated segment-plus-tail integrals of `Q_ν`. -/
theorem LaplaceIntegrals.iterate_Q_segment (ν : ℂ) (k : ℕ) (hk : (k:ℝ)-1 < ν.re) {z : ℂ}
    (hz : z-1 ∈ slitPlane) :
    ((fun f : ℂ → ℂ => fun z => segmentIntegral f z 2+improperAtTop (fun t : ℝ => f t) 2)^[k])
      (associatedQ ν 0) z = (-1)^k * LaplaceIntegrals.primitive ν k z := by
  induction k generalizing z with
  | zero => simp [LaplaceIntegrals.primitive_zero]
  | succ k ih =>
    have hk' : (k:ℝ) < ν.re := by push_cast at hk; linarith
    have hne : ν ≠ k := fun h => by rw [h] at hk'; simp at hk'
    have ih' := fun {w : ℂ} (hw : w-1 ∈ slitPlane) => ih (by linarith) (z := w) hw
    rw [Function.iterate_succ_apply']
    show segmentIntegral _ z 2 + improperAtTop _ 2 = _
    -- the tail
    have htail : improperAtTop (fun t : ℝ => ((fun f : ℂ → ℂ => fun z =>
        segmentIntegral f z 2+improperAtTop (fun t : ℝ => f t) 2)^[k]) (associatedQ ν 0) t) 2 =
        (-1)^k * -LaplaceIntegrals.primitive ν (k+1) 2 := by
      have h := (LaplaceIntegrals.hasIntegralAtTop_primitive ν k hk'
          (by norm_num : (1:ℝ) < 2)).const_mul ((-1:ℂ)^k)
      refine (h.congr fun t ht => ?_).limUnder_eq
      exact (ih' (LaplaceIntegrals.one_lt_mem (by linarith))).symm
    -- the segment
    have hseg : segmentIntegral (((fun f : ℂ → ℂ => fun z =>
        segmentIntegral f z 2+improperAtTop (fun t : ℝ => f t) 2)^[k]) (associatedQ ν 0)) z 2 =
        (-1)^k * (LaplaceIntegrals.primitive ν (k+1) 2 - LaplaceIntegrals.primitive ν (k+1) z) := by
      rw [segmentIntegral]
      have hc : (∫ t : ℝ in (0:ℝ)..1, ((fun f : ℂ → ℂ => fun z =>
          segmentIntegral f z 2+improperAtTop (fun t : ℝ => f t) 2)^[k]) (associatedQ ν 0)
            (z + t*(2-z))) = ∫ t : ℝ in (0:ℝ)..1, (-1)^k *
                LaplaceIntegrals.primitive ν k (z + t*(2-z)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact ih' (LaplaceIntegrals.segment_two_mem hz ht)
      rw [hc, intervalIntegral.integral_const_mul, mul_left_comm]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ uIcc (0:ℝ) 1,
          HasDerivAt (fun t : ℝ => LaplaceIntegrals.primitive ν (k+1) (z + t*(2-z)))
          ((2-z) * LaplaceIntegrals.primitive ν k (z + t*(2-z))) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hl : HasDerivAt (fun t : ℝ => z + (t:ℂ)*(2-z)) (1*(2-z)) t :=
          ((hasDerivAt_id t).ofReal_comp.mul_const (2-z)).const_add z
        rw [one_mul] at hl
        exact ((LaplaceIntegrals.hasDerivAt_primitive ν k hne
            (LaplaceIntegrals.segment_two_mem hz ht)).comp t hl).congr_deriv
          (mul_comm _ _)
      have hco : ContinuousOn
          (fun t : ℝ => (2-z) * LaplaceIntegrals.primitive ν k (z + t*(2-z))) (uIcc 0 1) :=
        fun t ht => by
          have ht' := ht; rw [uIcc_of_le zero_le_one] at ht'
          refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
          exact ContinuousAt.comp (g := LaplaceIntegrals.primitive ν k)
            (LaplaceIntegrals.continuousAt_primitive ν k
                (LaplaceIntegrals.segment_two_mem hz ht')) (by fun_prop)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hco.intervalIntegrable]
      simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, add_sub_cancel]
    rw [htail, hseg]
    ring

/-- The Laplace kernel `w(θ) = x + √(x²-1) cos θ`, positive for `x > 1`. -/
theorem LaplaceIntegrals.laplace_pos {x : ℝ} (hx : 1 < x) (θ : ℝ) :
    0 < x + Real.sqrt (x^2-1) * Real.cos θ := by
  have hs : Real.sqrt (x^2-1) < x := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  have hs0 := Real.sqrt_nonneg (x^2-1)
  nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

/-- Fourier moments of powers of the Laplace kernel. -/
@[expose]
noncomputable def LaplaceIntegrals.fourierMoment (ν : ℂ) (x : ℝ) (m : ℕ) : ℂ :=
  ∫ θ : ℝ in (0:ℝ)..π, (((x + Real.sqrt (x^2-1) * Real.cos θ : ℝ)) : ℂ)^ν * Real.cos (m*θ)

/-- The defining equation of `fourierMoment`. -/
theorem LaplaceIntegrals.fourierMoment_def (ν : ℂ) (x : ℝ) (m : ℕ) :
    fourierMoment ν x m =
      ∫ θ : ℝ in (0:ℝ)..π, (((x + Real.sqrt (x^2-1) * Real.cos θ : ℝ)) : ℂ)^ν * Real.cos (m*θ) :=
  rfl

/-- Continuity of the integrand of `LaplaceIntegrals.fourierMoment`. -/
theorem LaplaceIntegrals.continuous_fourierMoment (ν : ℂ) {x : ℝ} (hx : 1 < x) (c : ℝ) :
    Continuous fun θ : ℝ => (((x + Real.sqrt (x^2-1) * Real.cos θ : ℝ)) : ℂ)^ν *
        Real.cos (c*θ) := by
  refine Continuous.mul ?_ (by fun_prop)
  refine continuous_iff_continuousAt.2 fun θ => ?_
  refine ContinuousAt.cpow (by fun_prop) continuousAt_const ( ?_)
  exact ofReal_mem_slitPlane.2 (LaplaceIntegrals.laplace_pos hx θ)

/-- The integration-by-parts recurrence
`(ν+m+2) s L_{m+2} + 2(m+1) x L_{m+1} + (m-ν) s L_m = 0`, `s = √(x²-1)`. -/
theorem LaplaceIntegrals.fourierMoment_recurrence (ν : ℂ) {x : ℝ} (hx : 1 < x) (m : ℕ) :
    (ν+m+2) * Real.sqrt (x^2-1) * LaplaceIntegrals.fourierMoment ν x (m+2) +
        2*(m+1)*x*LaplaceIntegrals.fourierMoment ν x (m+1) +
      (m-ν) * Real.sqrt (x^2-1) * LaplaceIntegrals.fourierMoment ν x m = 0 := by
  set s := Real.sqrt (x^2-1)
  set w : ℝ → ℝ := fun θ => x + s * Real.cos θ with hw
  have hwpos : ∀ θ, 0 < w θ := LaplaceIntegrals.laplace_pos hx
  -- derivative of `w^{ν+1} sin((m+1)θ)`
  have hd : ∀ θ ∈ uIcc (0:ℝ) π, HasDerivAt (fun θ : ℝ => ((w θ : ℝ):ℂ)^(ν+1) * Real.sin ((m+1)*θ))
      ((ν+1) * ((w θ:ℝ):ℂ)^ν * (-(s * Real.sin θ)) * Real.sin ((m+1)*θ) +
        ((w θ:ℝ):ℂ)^(ν+1) * (((m:ℝ)+1) * Real.cos ((m+1)*θ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => ((w θ:ℝ):ℂ)) (((-(s * Real.sin θ)):ℝ):ℂ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul s).const_add x
      simpa [hw] using this.ofReal_comp
    have h2 := (hasStrictDerivAt_cpow_const (c := ν+1)
      (ofReal_mem_slitPlane.2 (hwpos θ))).hasDerivAt.comp θ h1
    have h3 : HasDerivAt (fun θ : ℝ => ((Real.sin ((m+1)*θ) : ℝ):ℂ))
        ((((m:ℝ)+1) * Real.cos ((m+1)*θ) : ℝ):ℂ) θ := by
      have := (Real.hasDerivAt_sin ((m+1)*θ)).comp θ ((hasDerivAt_id θ).const_mul ((m:ℝ)+1))
      simpa [mul_comm] using this.ofReal_comp
    rw [add_sub_cancel_right] at h2
    exact (h2.mul h3).congr_deriv (by simp only [Function.comp_apply]; push_cast; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    refine (Continuous.intervalIntegrable ?_ _ _)
    refine Continuous.add (Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_)
      (by fun_prop)) (by fun_prop)) (Continuous.mul ?_ (by fun_prop))
    · refine continuous_iff_continuousAt.2 fun θ => ?_
      exact ContinuousAt.cpow (by fun_prop) continuousAt_const ( (ofReal_mem_slitPlane.2 (hwpos θ)))
    · refine continuous_iff_continuousAt.2 fun θ => ?_
      exact ContinuousAt.cpow (by fun_prop) continuousAt_const
          ( (ofReal_mem_slitPlane.2 (hwpos θ))))
  have hsin0 : Real.sin ((m+1)*π) = 0 := by
    rw [show ((m:ℝ)+1)*π = ((m+1:ℕ):ℝ)*π by push_cast; ring]; exact Real.sin_nat_mul_pi _
  simp only [mul_zero, Real.sin_zero, ofReal_zero, hsin0, mul_zero, sub_zero] at hint
  -- pointwise identity
  have hpt : ∀ θ : ℝ, (ν+1) * ((w θ:ℝ):ℂ)^ν * (-(s * Real.sin θ)) * Real.sin ((m+1)*θ) +
        ((w θ:ℝ):ℂ)^(ν+1) * (((m:ℝ)+1) * Real.cos ((m+1)*θ)) =
      (1/2:ℂ) * ((ν+m+2) * s * (((w θ:ℝ):ℂ)^ν * Real.cos (((m+2:ℕ):ℝ)*θ)) +
        2*(m+1)*x*(((w θ:ℝ):ℂ)^ν * Real.cos (((m+1:ℕ):ℝ)*θ)) +
        (m-ν) * s * (((w θ:ℝ):ℂ)^ν * Real.cos (((m:ℕ):ℝ)*θ))) := by
    intro θ
    have hp : ((w θ:ℝ):ℂ)^(ν+1) = ((w θ:ℝ):ℂ)^ν * (x + s * Real.cos θ) := by
      rw [cpow_add _ _ (ofReal_ne_zero.2 (hwpos θ).ne'), cpow_one]; simp [hw]
    have e1 : Real.cos (((m+2:ℕ):ℝ)*θ) = Real.cos ((m+1)*θ) * Real.cos θ -
        Real.sin ((m+1)*θ) * Real.sin θ := by
      rw [← Real.cos_add]; push_cast; ring_nf
    have e2 : Real.cos (((m:ℕ):ℝ)*θ) = Real.cos ((m+1)*θ) * Real.cos θ +
        Real.sin ((m+1)*θ) * Real.sin θ := by
      rw [← Real.cos_sub]; ring_nf
    rw [hp, e1, e2]; push_cast; ring
  rw [intervalIntegral.integral_congr (fun θ _ => hpt θ),
      intervalIntegral.integral_const_mul] at hint
  have hc := fun k : ℕ =>
      (LaplaceIntegrals.continuous_fourierMoment ν hx (k:ℝ)).intervalIntegrable (μ := volume) 0 π
  rw [intervalIntegral.integral_add ((((hc _).const_mul _)).add ((hc _).const_mul _))
    ((hc _).const_mul _), intervalIntegral.integral_add ((hc _).const_mul _) ((hc _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  simp only [LaplaceIntegrals.fourierMoment] at hint ⊢
  push_cast at hint ⊢
  linear_combination 2 * hint

/-- The Heine kernel `W(t) = x + √(x²-1) cosh t`. -/
@[expose]
noncomputable def LaplaceIntegrals.heineKernel (x t : ℝ) : ℝ := x + Real.sqrt (x^2-1) * Real.cosh t

/-- The defining equation of `heineKernel`. -/
theorem LaplaceIntegrals.heineKernel_def (x t : ℝ) :
    heineKernel x t = x + Real.sqrt (x^2-1) * Real.cosh t := rfl

/-- Positivity of the Heine kernel. -/
theorem LaplaceIntegrals.heineKernel_pos {x : ℝ} (hx : 1 < x) (t : ℝ) : 0 <
    LaplaceIntegrals.heineKernel x t := by
  unfold LaplaceIntegrals.heineKernel
  have := Real.sqrt_nonneg (x^2-1); have := Real.one_le_cosh t
  nlinarith

/-- Continuity of `1/W^n`. -/
theorem LaplaceIntegrals.continuous_heineKernel_pow {x : ℝ} (hx : 1 < x) (n : ℕ) :
    Continuous fun t => 1 / LaplaceIntegrals.heineKernel x t ^ n := by
  unfold LaplaceIntegrals.heineKernel
  exact Continuous.div continuous_const (by fun_prop)
    (fun t => pow_ne_zero _ (LaplaceIntegrals.heineKernel_pos hx t).ne')

/-- `W(t) → ∞` as `t → ∞`. -/
theorem LaplaceIntegrals.heineKernel_tendsto {x : ℝ} (hx : 1 < x) : Tendsto
    (LaplaceIntegrals.heineKernel x) atTop atTop := by
  have hs : 0 < Real.sqrt (x^2-1) := Real.sqrt_pos.2 (by nlinarith)
  refine tendsto_atTop_mono (fun t => ?_)
    ((Real.tendsto_exp_atTop.const_mul_atTop (by positivity : 0 < Real.sqrt (x^2-1)/2)))
  unfold LaplaceIntegrals.heineKernel
  rw [Real.cosh_eq]
  have := Real.exp_pos (-t)
  nlinarith

/-- The `n = 0` Heine integral: `∫_0^∞ dt/W = ½ log((x+1)/(x-1))`. -/
theorem LaplaceIntegrals.heine_zero {x : ℝ} (hx : 1 < x) :
    Tendsto (fun R => ∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ 1) atTop
      (𝓝 (Real.log ((x+1)/(x-1)) / 2)) := by
  set s := Real.sqrt (x^2-1) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hss : s^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  set F : ℝ → ℝ := fun t => Real.log (s * Real.exp t + x - 1) - Real.log (s * Real.exp t + x + 1)
  have hA : ∀ t, 0 < s * Real.exp t + x - 1 := fun t => by
    have := Real.exp_pos t; nlinarith
  have hB : ∀ t, 0 < s * Real.exp t + x + 1 := fun t => by linarith [hA t]
  have hd : ∀ t, HasDerivAt F (1 / LaplaceIntegrals.heineKernel x t ^ 1) t := by
    intro t
    have he := Real.hasDerivAt_exp t
    have h1 := ((((he.const_mul s).add_const x).sub_const 1).log (hA t).ne')
    have h2 := ((((he.const_mul s).add_const x).add_const 1).log (hB t).ne')
    refine (h1.sub h2).congr_deriv ?_
    have hW := LaplaceIntegrals.heineKernel_pos hx t
    have hAt := hA t; have hBt := hB t
    unfold LaplaceIntegrals.heineKernel at hW ⊢
    rw [Real.cosh_eq] at hW ⊢
    have hee : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    nlinarith [hee, hss]
  have hint : ∀ R, ∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ 1 = F R - F 0 := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((LaplaceIntegrals.continuous_heineKernel_pow hx 1).intervalIntegrable _ _)
  simp_rw [hint]
  have hF0 : -F 0 = Real.log ((x+1)/(x-1)) / 2 := by
    simp only [F, Real.exp_zero, mul_one]
    have hq : ((s+x+1)/(s+x-1))^2 = (x+1)/(x-1) := by
      have h1 : s + x - 1 ≠ 0 := by linarith [hA 0, Real.exp_zero]
      have h2 : x - 1 ≠ 0 := by linarith
      field_simp
      nlinarith [hss]
    rw [← hq, Real.log_pow, Real.log_div (by linarith [hB 0, Real.exp_zero])
      (by linarith [hA 0, Real.exp_zero])]
    push_cast; ring
  rw [← hF0, show -F 0 = 0 - F 0 by ring]
  refine Tendsto.sub_const ?_ _
  have hBt : Tendsto (fun R => s * Real.exp R + x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.const_mul_atTop hs))
  have h2 : Tendsto (fun R => 1 - 2 / (s * Real.exp R + x + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hBt.const_div_atTop (2:ℝ))
  have h3 := ((Real.continuousAt_log one_ne_zero).tendsto).comp h2
  rw [Real.log_one] at h3
  refine h3.congr fun R => ?_
  simp only [Function.comp_apply, F]
  rw [← Real.log_div (hA R).ne' (hB R).ne']
  congr 1
  field_simp
  ring

/-- Integration by parts for the Heine integrals:
`∫_0^R (-n/W^n + (2n+1)x/W^{n+1} - (n+1)/W^{n+2}) = s sinh R / W(R)^{n+1}`. -/
theorem LaplaceIntegrals.heine_byParts {x : ℝ} (hx : 1 < x) (n : ℕ) (R : ℝ) :
    ∫ t in (0:ℝ)..R, (-(n:ℝ) * (1 / LaplaceIntegrals.heineKernel x t ^ n) + (2*n+1)*x *
        (1 / LaplaceIntegrals.heineKernel x t ^ (n+1)) -
      (n+1) * (1 / LaplaceIntegrals.heineKernel x t ^ (n+2))) =
      Real.sqrt (x^2-1) * Real.sinh R / LaplaceIntegrals.heineKernel x R ^ (n+1) := by
  set s := Real.sqrt (x^2-1) with hs_def
  have hss : s^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have hd : ∀ t, HasDerivAt (fun t => s * Real.sinh t / LaplaceIntegrals.heineKernel x t ^ (n+1))
      (-(n:ℝ) * (1 / LaplaceIntegrals.heineKernel x t ^ n) + (2*n+1)*x *
          (1 / LaplaceIntegrals.heineKernel x t ^ (n+1)) -
        (n+1) * (1 / LaplaceIntegrals.heineKernel x t ^ (n+2))) t := by
    intro t
    have hW := LaplaceIntegrals.heineKernel_pos hx t
    have hWd : HasDerivAt (LaplaceIntegrals.heineKernel x) (s * Real.sinh t) t := by
      unfold LaplaceIntegrals.heineKernel
      simpa using ((Real.hasDerivAt_cosh t).const_mul s).const_add x
    have h := ((Real.hasDerivAt_sinh t).const_mul s).div (hWd.pow (n+1)) (pow_ne_zero _ hW.ne')
    refine h.congr_deriv ?_
    have hc : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := by
      rw [Real.cosh_sq, Real.sinh_sq]; ring
    have hWe : LaplaceIntegrals.heineKernel x t = x + s * Real.cosh t := rfl
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    generalize LaplaceIntegrals.heineKernel x t = w at hW hWe ⊢
    have hw : w ≠ 0 := hW.ne'
    rw [show s * Real.cosh t * w^(n+1) - s * Real.sinh t * (((n+1:ℕ):ℝ) * w^n * (s * Real.sinh t)) =
        w^n * (s * Real.cosh t * w - (n+1) * s^2 * Real.sinh t^2) by push_cast; ring,
      show (w^(n+1))^2 = w^n * w^(n+2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ hw)]
    rw [show -(n:ℝ) * (1 / w ^ n) + (2*n+1)*x * (1 / w ^ (n+1)) - (n+1) * (1 / w ^ (n+2)) =
        (-(n:ℝ) * w^2 + (2*n+1)*x*w - (n+1)) / w^(n+2) by field_simp; ring]
    congr 1
    rw [hWe]
    linear_combination (↑n + 1) * s ^ 2 * hc + (↑n + 1) * hss
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((continuous_const.mul (LaplaceIntegrals.continuous_heineKernel_pow hx n)).add
      (continuous_const.mul (LaplaceIntegrals.continuous_heineKernel_pow hx (n+1)))).sub
      (continuous_const.mul (LaplaceIntegrals.continuous_heineKernel_pow hx (n+2)))

/-- The Heine recurrence for truncated integrals. -/
theorem LaplaceIntegrals.heine_recurrence {x : ℝ} (hx : 1 < x) (n : ℕ) (R : ℝ) :
    (n+1) * (∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ (n+2)) =
      -(n:ℝ) * (∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ n) +
        (2*n+1)*x * (∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ (n+1)) -
        Real.sqrt (x^2-1) * Real.sinh R / LaplaceIntegrals.heineKernel x R ^ (n+1) := by
  rw [← LaplaceIntegrals.heine_byParts hx n R]
  have hc := fun k : ℕ =>
      (LaplaceIntegrals.continuous_heineKernel_pow hx k).intervalIntegrable (μ := volume) 0 R
  rw [intervalIntegral.integral_sub (((hc n).const_mul _).add ((hc _).const_mul _))
    ((hc _).const_mul _), intervalIntegral.integral_add ((hc n).const_mul _) ((hc _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- `s sinh R / W(R) → 1`. -/
theorem LaplaceIntegrals.heine_boundary_one {x : ℝ} (hx : 1 < x) :
    Tendsto (fun R => Real.sqrt (x^2-1) * Real.sinh R / LaplaceIntegrals.heineKernel x R ^ (0+1))
        atTop (𝓝 1) := by
  set s := Real.sqrt (x^2-1)
  have h1 : Tendsto (fun R => x + s * Real.exp (-R)) atTop (𝓝 (x + s*0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul s)
  have h2 := (h1.div_atTop (LaplaceIntegrals.heineKernel_tendsto hx))
  have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
  rw [sub_zero] at h3
  refine h3.congr fun R => ?_
  have hW := (LaplaceIntegrals.heineKernel_pos hx R).ne'
  simp only [zero_add, pow_one]
  field_simp
  unfold LaplaceIntegrals.heineKernel
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- `s sinh R / W(R)^{n+2} → 0`. -/
theorem LaplaceIntegrals.heine_boundary {x : ℝ} (hx : 1 < x) (n : ℕ) :
    Tendsto (fun R => Real.sqrt (x^2-1) * Real.sinh R / LaplaceIntegrals.heineKernel x R ^ (n+2))
        atTop (𝓝 0) := by
  have h1 := LaplaceIntegrals.heine_boundary_one hx
  have h2 : Tendsto (fun R => (LaplaceIntegrals.heineKernel x R)⁻¹ ^ (n+1)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (LaplaceIntegrals.heineKernel_tendsto hx)).pow (n+1)
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr fun R => ?_
  rw [inv_pow, zero_add, pow_one, ← div_eq_mul_inv, div_div, ← pow_succ']

/-- Heine's integral for `Q_n` on `(1,∞)`, unnormalized. -/
theorem LaplaceIntegrals.heine (x : ℝ) (hx : 1 < x) (n : ℕ) :
    Tendsto (fun R => ((∫ t in (0:ℝ)..R, 1 /
        LaplaceIntegrals.heineKernel x t ^ (n+1) : ℝ) : ℂ)) atTop
      (𝓝 (legendreQ n x)) := by
  have hx1 : (x:ℂ)-1 ∈ slitPlane := LaplaceIntegrals.one_lt_mem hx
  have hc : Continuous (fun r : ℝ => (r:ℂ)) := continuous_ofReal
  have h0 : Tendsto (fun R =>
      ((∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ (0+1) : ℝ) : ℂ)) atTop
      (𝓝 (legendreQ (0:ℕ) x)) := by
    have h := (hc.tendsto _).comp (LaplaceIntegrals.heine_zero hx)
    have hv : legendreQ (0:ℕ) x = ((Real.log ((x+1)/(x-1)) / 2 : ℝ) : ℂ) := by
      rw [Nat.cast_zero, legendreQ_zero hx1, ofReal_div,
        ofReal_log (div_pos (by linarith) (by linarith)).le]
      push_cast; ring
    rw [hv]; exact h
  have key : ∀ n : ℕ, Tendsto
      (fun R => ((∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ (n+1) : ℝ) : ℂ))
      atTop (𝓝 (legendreQ n x)) ∧
      Tendsto (fun R => ((∫ t in (0:ℝ)..R, 1 / LaplaceIntegrals.heineKernel x t ^ (n+1+1) : ℝ) : ℂ))
      atTop (𝓝 (legendreQ (n+1:ℕ) x)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      have hr := fun R => LaplaceIntegrals.heine_recurrence hx 0 R
      have hb := (hc.tendsto _).comp (LaplaceIntegrals.heine_boundary_one hx)
      have h := (h0.const_mul (x:ℂ)).sub hb
      have hQ1 : legendreQ ((0+1:ℕ):ℂ) x = x * legendreQ (0:ℕ) x - 1 := by
        rw [legendreQ_nat _ hx1]
        have := legendreP_nat 1 (one_add_mem_slitPlane_of_sub_one hx1)
        simp only [Nat.cast_zero, zero_add, Nat.cast_one] at this ⊢
        rw [this]
        simp [legendreQPoly, DLMF.OrthogonalPolynomials.legendrePolynomialP_one]
      rw [hQ1]
      convert h using 2 with R
      simp only [Function.comp_apply]
      have := hr R
      simp only [CharP.cast_eq_zero, zero_add, one_mul, neg_zero, zero_mul, mul_zero,
        pow_zero] at this ⊢
      rw [this]; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr := fun R => LaplaceIntegrals.heine_recurrence hx (k+1) R
      have hb := (hc.tendsto _).comp (LaplaceIntegrals.heine_boundary hx k)
      have h := ((((ih.1.const_mul (-((k:ℂ)+1))).add (ih.2.const_mul ((2*((k:ℂ)+1)+1)*x))).sub
        hb).div_const ((k:ℂ)+2))
      have hrec := olverQ_degree_recurrence (k:ℂ) 0 hx1
      rw [show (k:ℂ)+2 = ((k+1+1:ℕ):ℂ) by push_cast; ring,
        show (k:ℂ)+1 = ((k+1:ℕ):ℂ) by push_cast; ring, olverQ_nat_zero_order _,
        olverQ_nat_zero_order _, olverQ_nat_zero_order _] at hrec
      have hQ : legendreQ ((k+1+1:ℕ):ℂ) x = (-((k:ℂ)+1) * legendreQ k x +
          (2*((k:ℂ)+1)+1)*x * legendreQ ((k+1:ℕ):ℂ) x - 0) / ((k:ℂ)+2) := by
        have hf : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
        simp only [Nat.factorial_succ] at hrec
        push_cast at hrec ⊢
        have hk2 : (k:ℂ)+2 ≠ 0 := by norm_cast
        have hk1 : (k:ℂ)+1 ≠ 0 := by norm_cast
        field_simp at hrec
        rw [show (k:ℂ)+1+1 = k+2 by ring] at hrec ⊢
        have e : ((k:ℂ)+0+2)*((k:ℂ)-0+2)*legendreQ ((k:ℂ)+2) x/((k:ℂ)+2) =
            ((k:ℂ)+2)*legendreQ ((k:ℂ)+2) x := by field_simp; ring
        rw [eq_div_iff hk2]
        linear_combination hrec - e
      rw [hQ]
      convert h using 2 with R
      simp only [Function.comp_apply]
      have := hr R
      have hk2 : (k:ℝ)+1+1 ≠ 0 := by positivity
      push_cast at this ⊢
      rw [eq_div_iff (by norm_cast)]
      rw [show k+1+1+1 = k+1+2 by ring]
      apply_fun ((↑) : ℝ → ℂ) at this
      push_cast at this
      linear_combination this
  exact (key n).1

end DLMF.Legendre
