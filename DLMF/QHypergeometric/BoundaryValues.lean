/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.Series
import DLMF.QSeries.ProductApproximation
import DLMF.QHypergeometric.BasicSummations.Heine.Transformations
import DLMF.QHypergeometric.BilateralContinuity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import DLMF.QSeries.Heine
import DLMF.QSeries.Pochhammer
import DLMF.QHypergeometric.Basic.SeriesProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Boundary values of the q-Gauss generating series

Subtracting the limiting coefficient of a Gauss-type basic hypergeometric series leaves
an absolutely summable error sequence. Its boundary series, plus the geometric pole term,
gives every continuous continuation at a unit argument different from one. Mathlib’s
summable-majorant theorem supplies continuity of the error series on the closed disk.

Heine’s transformation and the q-binomial theorem identify this boundary expression with
the q-Gauss product for upper parameters inside the open unit disk. This is the boundary
continuation of DLMF 17.6.1; no assertion is made that the ordinary two-phi-one series
converges there. The base may be zero and either upper parameter may be zero.
The joint-continuity API for a cleared three-phi-two is reused after cancellation of its
common base parameter; the zero-upper case follows directly from the q-binomial theorem.
-/

public noncomputable section
open Complex Filter DLMF.QSeries
open scoped Topology

namespace DLMF.QHypergeometric
/-- The boundary value of a two-phi-one continuation is its pole term plus the
absolutely convergent coefficient-error series, at a unit argument different from one. -/
theorem qPhi_two_one_boundary_coefficient_error_sum_eq {a b c q w : ℂ} {G : ℂ → ℂ} (hq : ‖q‖ < 1)
    (hcInf : qPochhammerInf c q ≠ 0) (hw : ‖w‖ = 1) (hw1 : w ≠ 1)
    (hGw : ContinuousAt G w)
    (hEQ : (fun t => qPhi [a, b] [c] q t) =ᶠ[𝓝[Metric.ball 0 1] w] G) :
    let K := qPochhammerInf a q * qPochhammerInf b q /
      (qPochhammerInf c q * qPochhammerInf q q)
    K / (1 - w) + ∑' k : ℕ,
      (qPochhammer a q k * qPochhammer b q k /
        (qPochhammer c q k * qPochhammer q q k) - K) * w ^ k = G w := by
  let K := qPochhammerInf a q * qPochhammerInf b q /
    (qPochhammerInf c q * qPochhammerInf q q)
  let e : ℕ → ℂ := fun k => qPochhammer a q k * qPochhammer b q k /
    (qPochhammer c q k * qPochhammer q q k) - K
  have hs : Summable (fun k => ‖e k‖) := summable_norm_qPochhammer_mul_div_sub hq hcInf
  have hcont : ContinuousOn (fun t : ℂ => ∑' k : ℕ, e k * t ^ k) (Metric.closedBall 0 1) := by
    apply continuousOn_tsum (fun _ => by fun_prop) hs
    intro k t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  let F : ℂ → ℂ := fun t => K / (1 - t) + ∑' k : ℕ, e k * t ^ k
  have hwmem : w ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Metric.mem_closedBall, hw]
  have hFw : ContinuousWithinAt F (Metric.closedBall 0 1) w := by
    exact (continuousAt_const.div (by fun_prop) (sub_ne_zero.mpr hw1.symm)).continuousWithinAt.add
      (hcont w hwmem)
  have hFc {t : ℂ} (ht : ‖t‖ < 1) : F t = qPhi [a, b] [c] q t := by
    have he : Summable (fun k => e k * t ^ k) := by
      apply Summable.of_norm
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) ht.le)) hs
    have hsum := ((hasSum_geometric_of_norm_lt_one ht).mul_left K).add he.hasSum
    have heq : HasSum (fun k : ℕ => qPochhammer a q k * qPochhammer b q k /
        (qPochhammer c q k * qPochhammer q q k) * t ^ k)
        (K * (1 - t)⁻¹ + ∑' k : ℕ, e k * t ^ k) :=
      hsum.congr_fun (fun k => by dsimp only [e]; ring)
    rw [qPhi_eq_basicHypergeometric (by simp)]
    simpa only [F, div_eq_mul_inv, basicHypergeometric, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using heq.tsum_eq.symm
  have hnb : (𝓝[Metric.ball (0 : ℂ) 1] w).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact hwmem
  have hlimF : Tendsto F (𝓝[Metric.ball 0 1] w) (𝓝 (F w)) :=
    hFw.tendsto.mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have hlimG : Tendsto G (𝓝[Metric.ball 0 1] w) (𝓝 (G w)) :=
    hGw.tendsto.mono_left nhdsWithin_le_nhds
  have heq : F =ᶠ[𝓝[Metric.ball 0 1] w] G := by
    filter_upwards [self_mem_nhdsWithin, hEQ] with t ht heq
    exact (hFc (by simpa using ht)).trans heq
  have hvalue : F w = G w := tendsto_nhds_unique hlimF (hlimG.congr' heq.symm)
  exact hvalue
/-- The convergent coefficient-error boundary form of the q-Gauss sum. -/
theorem qGauss_boundary_coefficient_error_sum_eq {a b q w : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    let K := qPochhammerInf a q * qPochhammerInf b q /
      (qPochhammerInf (a * b * w) q * qPochhammerInf q q)
    K / (1 - w) + ∑' k : ℕ,
      (qPochhammer a q k * qPochhammer b q k /
        (qPochhammer (a * b * w) q k * qPochhammer q q k) - K) * w ^ k =
      qPochhammerInf (a * w) q * qPochhammerInf (b * w) q /
        (qPochhammerInf (a * b * w) q * qPochhammerInf w q) := by
  let c := a * b * w
  have hc : ‖c‖ < 1 := by
    dsimp only [c]
    rw [norm_mul, norm_mul, hw, mul_one]
    exact (mul_le_mul_of_nonneg_left hb.le (norm_nonneg a)).trans_lt (by simpa using ha)
  have hcInf := qPochhammerInf_ne_zero_of_norm_lt_one hc hq
  have hreg {x : ℂ} (hx : ‖x‖ < 1) : ∀ j : ℕ, x * q ^ j ≠ 1 := by
    intro j hj
    have ht := norm_mul_pow_lt_one hx hq j
    rw [hj, norm_one] at ht
    exact lt_irrefl _ ht
  have hWreg : ∀ j : ℕ, w * q ^ j ≠ 1 := by
    intro j hj
    cases j with
    | zero => simp only [pow_zero, mul_one] at hj; exact hw1 hj
    | succ j =>
      have hnorm := congrArg norm hj
      rw [norm_mul, hw, one_mul, norm_pow, norm_one] at hnorm
      have hp : ‖q‖ ^ (j + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
      linarith
  have hWInf : qPochhammerInf w q ≠ 0 :=
    qPochhammerInf_ne_zero hq (fun j hj => hWreg j (sub_eq_zero.mp hj).symm)
  by_cases hb0 : b = 0
  · subst b
    let G₀ : ℂ → ℂ := fun t => qPochhammerInf (a * t) q / qPochhammerInf t q
    have hPcont := (differentiable_qPochhammerInf_left hq).continuous
    have hG₀ : ContinuousAt G₀ w :=
      (hPcont.continuousAt.comp (by fun_prop)).div hPcont.continuousAt hWInf
    have heq : (fun t => qPhi [a, 0] [0] q t) =ᶠ[𝓝[Metric.ball 0 1] w] G₀ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : ‖t‖ < 1 := by simpa using ht
      rw [qPhi_eq_basicHypergeometric (by simp), basicHypergeometric_swap a 0 0 q t,
        basicHypergeometric_cancel (d := 0) (w := a)
          (fun k => by rw [qPochhammer_zero_param]; exact (one_ne_zero : (1 : ℂ) ≠ 0)),
        ← q_binomial_theorem hq ht']
    have hvalue := qPhi_two_one_boundary_coefficient_error_sum_eq
      (a := a) (b := 0) (c := 0)
      hq (by simpa only [qPochhammerInf_zero_param] using
        (one_ne_zero : (1 : ℂ) ≠ 0)) hw hw1 hG₀ heq
    simpa only [mul_zero, zero_mul, qPochhammerInf_zero_param, mul_one, one_mul] using hvalue
  ·
    let G : ℂ → ℂ := fun t =>
      (qPochhammerInf b q * qPochhammerInf (a * t) q /
        (qPochhammerInf c q * qPochhammerInf t q)) * qPhi [c / b, t] [a * t] q b
    have hEQ : (fun t => qPhi [a, b] [c] q t) =ᶠ[𝓝[Metric.ball 0 1] w] G := by
      have hnear : ∀ᶠ t : ℂ in 𝓝 w, ‖a * t‖ < 1 :=
        ((by fun_prop : ContinuousAt (fun t : ℂ => a * t) w).tendsto.norm).eventually
          (gt_mem_nhds (by simpa only [norm_mul, hw, mul_one] using ha))
      filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hat
      have ht' : ‖t‖ < 1 := by simpa using ht
      rw [heine_first hq ht' hb hb0]
      · simp only [G, qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
      · intro x hx j
        rcases List.mem_cons.mp hx with h | h
        · subst x; exact hreg hc j
        · have hx : x = a * t := List.mem_singleton.mp h
          subst x; exact hreg hat j
    have haw : ‖a * w‖ < 1 := by simpa only [norm_mul, hw, mul_one] using ha
    have hphi : ContinuousAt (fun t : ℂ => qPhi [c / b, t] [a * t] q b) w := by
      have hcancel (A B C Z : ℂ) :
          qPhi [A, B, q] [C, q] q Z = qPhi [A, B] [C] q Z := by
        rw [qPhi, qPhi]
        apply tsum_congr
        intro k
        have hqk := qPochhammer_self_ne_zero hq k
        simp only [qPhiTerm, qPhiExponent, qPochhammerList, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, List.length_cons, List.length_nil]
        norm_num only
        simp only [zpow_zero, mul_one]
        field_simp
      have hthree := BilateralContinuity.continuousAt_qPhi_three hq
        (a := fun _ : ℂ => c / b) (b := fun t : ℂ => t)
        (c := fun t : ℂ => a * t) (d := fun _ : ℂ => q) (z := fun _ : ℂ => b)
        (x := w) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hb
        (by
          intro x hx j
          rcases List.mem_cons.mp hx with h | h
          · subst x; exact hreg haw j
          · have hx : x = q := List.mem_singleton.mp h
            subst x; exact hreg hq j)
      apply hthree.congr
      exact Filter.Eventually.of_forall fun t => hcancel _ _ _ _
    have hPcont := (differentiable_qPochhammerInf_left hq).continuous
    have hGw : ContinuousAt G w := by
      dsimp only [G]
      exact ((continuousAt_const.mul (hPcont.continuousAt.comp (by fun_prop))).div
        (continuousAt_const.mul hPcont.continuousAt) (mul_ne_zero hcInf hWInf)).mul hphi
    have hvalueG : G w = qPochhammerInf (a * w) q * qPochhammerInf (b * w) q /
        (qPochhammerInf c q * qPochhammerInf w q) := by
      have hcb : c / b = a * w := by dsimp only [c]; field_simp
      dsimp only [G]
      rw [hcb, qPhi_eq_basicHypergeometric (by simp), basicHypergeometric_cancel
        (fun k => qPochhammer_ne_zero_of_factors hq
          (one_sub_mul_pow_ne_zero_of_norm haw hq) k), ← q_binomial_theorem hq hb]
      have hBInf := qPochhammerInf_ne_zero_of_norm_lt_one hb hq
      rw [mul_comm w b]
      field_simp
    have hvalue := qPhi_two_one_boundary_coefficient_error_sum_eq
      (a := a) (b := b) (c := c)
      hq hcInf hw hw1 hGw hEQ
    rw [hvalueG] at hvalue
    exact hvalue
end DLMF.QHypergeometric
