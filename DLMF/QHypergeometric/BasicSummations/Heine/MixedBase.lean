/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Pochhammer
import DLMF.QSeries.RamanujanPsi
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Convex.Contractible

/-!
# Heine's transformation in bases `q` and `q²`

The two series of DLMF 17.6.14 admit a common double series after multiplying by
their infinite lower shifted factorials. Two applications of the q-binomial
theorem and the even and odd product split give the identity on the initial
bidisc. Analytic continuation in the upper parameter and argument then covers
all summable points, including terminating series outside the unit disk.

## Main result

* `tsum_eq_mul_tsum`: the transformation in terms of the two defining sums.
-/

public noncomputable section

open Complex Filter Finset Set
open scoped Topology
open DLMF.QSeries

namespace DLMF.QHypergeometric.MixedBaseHeine

/-- A bibasic summand after the variable lower shifted factorial has been multiplied in. -/
private def clearedTerm (q Q a b c z : ℂ) (n : ℕ) : ℂ :=
  qPochhammer a q n / qPochhammer q q n * qPochhammer b Q n * z ^ n *
    qPochhammerInf (c * Q ^ n) Q

/-- Multiplying by the infinite lower factorial clears all finite denominators in this base. -/
private theorem tsum_clearedTerm_eq {q Q a b c z : ℂ} (hQ : ‖Q‖ < 1)
    (hc : qPochhammerInf c Q ≠ 0) :
    (∑' n, clearedTerm q Q a b c z n) = qPochhammerInf c Q *
      ∑' n, qPochhammer a q n * qPochhammer b Q n * z ^ n /
        (qPochhammer q q n * qPochhammer c Q n) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hs := qPochhammerInf_mul_qPochhammer hQ (a := c) n
  have hn : qPochhammer c Q n ≠ 0 := fun e => hc (by rw [hs, e, zero_mul])
  rw [hs]
  simp only [clearedTerm, div_eq_mul_inv, mul_inv_rev]
  generalize qPochhammer c Q n = x at hn ⊢
  have he := mul_inv_cancel₀ hn
  linear_combination (norm := ring) -(qPochhammer a q n * (qPochhammer q q n)⁻¹ *
    qPochhammer b Q n * z ^ n * qPochhammerInf (c * Q ^ n) Q) * he

/-- Two applications of the q-binomial theorem exchange the two indices of the
absolutely convergent bibasic sum. -/
private theorem tsum_clearedTerm_eq_shifted {q Q a b c z : ℂ} (hq : ‖q‖ < 1) (hQ : ‖Q‖ < 1)
    (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n, clearedTerm q Q a b (c * b) z n) = qPochhammerInf b Q *
      ∑' k, qPochhammer c Q k / qPochhammer Q Q k * b ^ k *
        (qPochhammerInf (a * (z * Q ^ k)) q / qPochhammerInf (z * Q ^ k) q) := by
  let A (n : ℕ) := qPochhammer a q n / qPochhammer q q n * z ^ n
  let B (k : ℕ) := qPochhammer c Q k / qPochhammer Q Q k * b ^ k
  let F (n k : ℕ) := A n * B k * Q ^ (n * k)
  have hsA : Summable (fun n => ‖A n‖) :=
    (summable_q_binomial_series (a := a) hq hz).norm
  have hsB : Summable (fun k => ‖B k‖) :=
    (summable_q_binomial_series (a := c) hQ hb).norm
  have hsF : Summable (Function.uncurry F) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun nk => ?_) (hsA.mul_norm hsB)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have hrow (n : ℕ) : (∑' k, F n k) = A n *
      (qPochhammerInf ((c * b) * Q ^ n) Q / qPochhammerInf (b * Q ^ n) Q) := by
    rw [mul_assoc c b, q_binomial_theorem hQ (norm_mul_pow_lt_one hb hQ n), ← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [F, B, mul_pow, ← pow_mul]
    ring
  have hcol (k : ℕ) : (∑' n, F n k) = B k *
      (qPochhammerInf (a * (z * Q ^ k)) q / qPochhammerInf (z * Q ^ k) q) := by
    rw [q_binomial_theorem hq (norm_mul_pow_lt_one hz hQ k), ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [F, A, mul_pow, ← pow_mul, Nat.mul_comm n k]
    ring
  have hleft (n : ℕ) : clearedTerm q Q a b (c * b) z n =
      qPochhammerInf b Q * (∑' k, F n k) := by
    rw [hrow, qPochhammerInf_mul_qPochhammer hQ (a := b) n]
    have hb' : qPochhammerInf (b * Q ^ n) Q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hb hQ n) hQ
    simp only [clearedTerm, A]
    generalize qPochhammerInf (b * Q ^ n) Q = X at hb' ⊢
    field_simp
  rw [tsum_congr hleft, tsum_mul_left, ← hsF.tsum_comm, tsum_congr hcol]

/-- The even and odd product split gives the mixed-base identity in the initial bidisc. -/
private theorem cleared_eq_on_bidisc {a b q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb : ‖b‖ < 1) :
    qPochhammerInf z (q ^ 2) * (∑' n, clearedTerm q (q ^ 2) a b (a * z * b) z n) =
      qPochhammerInf (a * z) (q ^ 2) *
        (∑' n, clearedTerm (q ^ 2) (q ^ 2) a b (b * z) (z * q) n) := by
  let Q := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp only [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hzq : ‖z * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hq.le).trans_lt hz
  rw [tsum_clearedTerm_eq_shifted hq hQ hb hz, mul_comm b z,
    tsum_clearedTerm_eq_shifted hQ hQ hb hzq]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hZ := qPochhammerInf_mul_qPochhammer hQ (a := z) k
  have hAZ := qPochhammerInf_mul_qPochhammer hQ (a := a * z) k
  have hsplit (x : ℂ) : qPochhammerInf (x * Q ^ k) q =
      qPochhammerInf (x * Q ^ k) Q * qPochhammerInf (x * q * Q ^ k) Q := by
    rw [qPochhammerInf_eq_mul_sq_base hq, mul_right_comm x]
  have hZn := qPochhammerInf_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hz hQ k) hQ
  have hZqn := qPochhammerInf_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hzq hQ k) hQ
  change qPochhammerInf z Q * (qPochhammerInf b Q * _) =
    qPochhammerInf (a * z) Q * (qPochhammerInf b Q * _)
  rw [← mul_assoc a z, hsplit, hsplit, hZ, hAZ]
  simp only [mul_assoc]
  generalize qPochhammerInf (z * Q ^ k) Q = U at hZn ⊢
  generalize qPochhammerInf (z * q * Q ^ k) Q = V at hZqn ⊢
  field_simp

/-- With entire parameter maps, a cleared sum is analytic inside the unit disk of convergence
and wherever its upper factors vanish eventually for all parameter values. -/
private theorem analyticAt_tsum_clearedTerm {q Q a : ℂ} (hq : ‖q‖ < 1) (hQ : ‖Q‖ < 1)
    {b c z : ℂ → ℂ} (hb : Differentiable ℂ b) (hc : Differentiable ℂ c) (hz : Differentiable ℂ z)
    {x : ℂ} (hx : ‖z x‖ < 1 ∨ ∃ N : ℕ, ∀ n ≥ N, ∀ v, qPochhammer a q n *
      qPochhammer (b v) Q n = 0) :
    AnalyticAt ℂ (fun v => ∑' n, clearedTerm q Q a (b v) (c v) (z v) n) x := by
  have hT (n : ℕ) : Differentiable ℂ (fun v => clearedTerm q Q a (b v) (c v) (z v) n) := by
    have hB : Differentiable ℂ (fun v => qPochhammer (b v) Q n) := by
      intro v
      have hv : DifferentiableAt ℂ (fun w => (b w, Q)) v := (hb v).prodMk (differentiableAt_const Q)
      exact ((analyticOnNhd_qPochhammer_uncurry n (b v, Q) (mem_univ _)).differentiableAt.comp v hv)
    have hC : Differentiable ℂ (fun v => qPochhammerInf (c v * Q ^ n) Q) :=
      (differentiable_qPochhammerInf_left hQ).comp (hc.mul_const _)
    exact ((hB.const_mul _).mul (hz.pow n)).mul hC
  rcases hx with hx | ⟨N, hN⟩
  · obtain ⟨ρ, hxρ, hρ⟩ := exists_between hx
    let B := ‖b x‖ + 1
    let C := ‖c x‖ + 1
    let V := {v : ℂ | ‖b v‖ < B ∧ ‖c v‖ < C ∧ ‖z v‖ < ρ}
    have hV : IsOpen V := (isOpen_lt hb.continuous.norm continuous_const).inter
      ((isOpen_lt hc.continuous.norm continuous_const).inter
        (isOpen_lt hz.continuous.norm continuous_const))
    have hxV : x ∈ V := ⟨lt_add_one _, lt_add_one _, hxρ⟩
    let A (n : ℕ) := qPochhammer a q n / qPochhammer q q n
    have hA : Tendsto A atTop (𝓝 (qPochhammerInf a q / qPochhammerInf q q)) :=
      (tendsto_qPochhammer hq).div (tendsto_qPochhammer hq)
        (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    obtain ⟨M, hM⟩ := hA.norm.bddAbove_range
    have hM0 : 0 ≤ M := (norm_nonneg (A 0)).trans (hM ⟨0, rfl⟩)
    have hle (n : ℕ) (v : ℂ) (hv : v ∈ V) :
        ‖clearedTerm q Q a (b v) (c v) (z v) n‖ ≤
          (M * Real.exp (B / (1 - ‖Q‖)) * Real.exp (C / (1 - ‖Q‖))) * ρ ^ n := by
      have hv' : ‖b v‖ < B ∧ ‖c v‖ < C ∧ ‖z v‖ < ρ := hv
      have hP : ‖qPochhammer (b v) Q n‖ ≤ Real.exp (B / (1 - ‖Q‖)) := by
        refine (norm_qPochhammer_le_exp hQ n).trans (Real.exp_le_exp.mpr ?_)
        exact div_le_div_of_nonneg_right hv'.1.le (sub_nonneg.mpr hQ.le)
      have hInf : ‖qPochhammerInf (c v * Q ^ n) Q‖ ≤ Real.exp (C / (1 - ‖Q‖)) := by
        refine (norm_qPochhammerInf_le_exp hQ).trans (Real.exp_le_exp.mpr ?_)
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hQ.le)
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le))
          |>.trans hv'.2.1.le
      change ‖A n * qPochhammer (b v) Q n * (z v) ^ n *
        qPochhammerInf (c v * Q ^ n) Q‖ ≤ _
      simp only [norm_mul, norm_pow]
      rw [mul_right_comm (‖A n‖ * ‖qPochhammer (b v) Q n‖)]
      have hF := mul_le_mul (hM ⟨n, rfl⟩) hP (norm_nonneg _) hM0
      have hIF := mul_le_mul hF hInf (norm_nonneg _) (by positivity)
      exact mul_le_mul hIF (pow_le_pow_left₀ (norm_nonneg _) hv'.2.2.le n) (by positivity)
        (by positivity)
    have hD := differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one ((norm_nonneg _).trans hxρ.le) hρ).mul_left
        (M * Real.exp (B / (1 - ‖Q‖)) * Real.exp (C / (1 - ‖Q‖))))
      (fun n => (hT n).differentiableOn) hV hle
    exact hD.analyticAt (hV.mem_nhds hxV)
  · have he : (fun v => ∑' n, clearedTerm q Q a (b v) (c v) (z v) n) =
        fun v => ∑ n ∈ range N, clearedTerm q Q a (b v) (c v) (z v) n := by
      funext v
      refine tsum_eq_sum fun n hn => ?_
      rcases mul_eq_zero.mp (hN n (Nat.le_of_not_gt (mem_range.not.mp hn)) v) with h | h
      · simp [clearedTerm, h]
      · simp [clearedTerm, h]
    rw [he]
    exact (Differentiable.fun_sum fun n _ => hT n).analyticAt x

/-- Holomorphic dependence on the upper parameter removes the initial bound on its norm. -/
private theorem cleared_eq_of_norm_lt_one {a b q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qPochhammerInf z (q ^ 2) * (∑' n, clearedTerm q (q ^ 2) a b (a * z * b) z n) =
      qPochhammerInf (a * z) (q ^ 2) *
        (∑' n, clearedTerm (q ^ 2) (q ^ 2) a b (b * z) (z * q) n) := by
  let Q := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp only [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hzq : ‖z * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hq.le).trans_lt hz
  let L (v : ℂ) := qPochhammerInf z Q * (∑' n, clearedTerm q Q a v (a * z * v) z n)
  let R (v : ℂ) := qPochhammerInf (a * z) Q * (∑' n, clearedTerm Q Q a v (v * z) (z * q) n)
  have hL : AnalyticOnNhd ℂ L univ := fun v _ => analyticAt_const.fun_mul
    (analyticAt_tsum_clearedTerm hq hQ differentiable_id (by fun_prop) (differentiable_const z)
      (Or.inl hz))
  have hR : AnalyticOnNhd ℂ R univ := fun v _ => analyticAt_const.fun_mul
    (analyticAt_tsum_clearedTerm hQ hQ differentiable_id (by fun_prop)
      (differentiable_const (z * q)) (Or.inl hzq))
  have hEq : L =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with v hv
    exact cleared_eq_on_bidisc hq hz (mem_ball_zero_iff.mp hv)
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ (mem_univ 0) hEq (mem_univ b)

/-- A summable bibasic series outside the unit disk must have a terminating upper factor. -/
private theorem eventually_upper_eq_zero {q Q a b c z : ℂ} (hq : ‖q‖ < 1) (hQ : ‖Q‖ < 1)
    (hc : qPochhammerInf c Q ≠ 0) (hz : 1 ≤ ‖z‖)
    (hs : Summable (fun n => qPochhammer a q n * qPochhammer b Q n * z ^ n /
      (qPochhammer q q n * qPochhammer c Q n))) :
    ∃ N : ℕ, ∀ n ≥ N, qPochhammer a q n * qPochhammer b Q n = 0 := by
  let u (n : ℕ) := qPochhammer a q n * qPochhammer b Q n /
      (qPochhammer q q n * qPochhammer c Q n)
  let U := qPochhammerInf a q * qPochhammerInf b Q /
      (qPochhammerInf q q * qPochhammerInf c Q)
  have h0 := mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq hq) hc
  have hu : Tendsto u atTop (𝓝 U) :=
    (((tendsto_qPochhammer hq).mul (tendsto_qPochhammer hQ)).div
      ((tendsto_qPochhammer hq).mul (tendsto_qPochhammer hQ)) h0)
  have ht : Tendsto (fun n : ℕ => ‖u n * z ^ n‖) atTop (𝓝 0) := by
    simpa only [u, div_mul_eq_mul_div, norm_zero] using hs.tendsto_atTop_zero.norm
  have he : ‖U‖ ≤ 0 := le_of_tendsto_of_tendsto' hu.norm ht fun n => by
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz)
  have hP : qPochhammerInf a q * qPochhammerInf b Q = 0 :=
    (div_eq_zero_iff.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)) : U = 0)).resolve_right h0
  have htail {x v : ℂ} (hv : ‖v‖ < 1) (h : qPochhammerInf x v = 0) :
      ∃ N : ℕ, ∀ n ≥ N, qPochhammer x v n = 0 := by
    obtain ⟨k, hk⟩ := (qPochhammerInf_eq_zero_iff hv).mp h
    refine ⟨k + 1, fun n hn => ?_⟩
    rw [qPochhammer_eq_prod]
    exact Finset.prod_eq_zero (mem_range.mpr (by omega : k < n)) (by rw [hk, sub_self])
  rcases mul_eq_zero.mp hP with h | h
  · obtain ⟨N, hN⟩ := htail hq h
    exact ⟨N, fun n hn => by rw [hN n hn, zero_mul]⟩
  · obtain ⟨N, hN⟩ := htail hQ h
    exact ⟨N, fun n hn => by rw [hN n hn, mul_zero]⟩

/-- The cleared identity extends to every summable point of the two series. -/
private theorem cleared_eq_of_summable {a b q z : ℂ} (hq : ‖q‖ < 1)
    (hI : qPochhammerInf (a * z * b) (q ^ 2) ≠ 0) (hJ : qPochhammerInf (b * z) (q ^ 2) ≠ 0)
    (hL : Summable (fun n => qPochhammer a q n * qPochhammer b (q ^ 2) n * z ^ n /
      (qPochhammer q q n * qPochhammer (a * z * b) (q ^ 2) n)))
    (hR : Summable (fun n => qPochhammer a (q ^ 2) n * qPochhammer b (q ^ 2) n * (z * q) ^ n /
      (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (b * z) (q ^ 2) n))) :
    qPochhammerInf z (q ^ 2) * (∑' n, clearedTerm q (q ^ 2) a b (a * z * b) z n) =
      qPochhammerInf (a * z) (q ^ 2) *
        (∑' n, clearedTerm (q ^ 2) (q ^ 2) a b (b * z) (z * q) n) := by
  by_cases hz : ‖z‖ < 1
  · exact cleared_eq_of_norm_lt_one hq hz
  let Q := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp only [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨N, hN⟩ := eventually_upper_eq_zero hq hQ hI (le_of_not_gt hz) hL
  let T := ∃ N : ℕ, ∀ n ≥ N, qPochhammer a Q n * qPochhammer b Q n = 0
  let E : Set ℂ := {w | ‖w * q‖ < 1 ∨ T}
  have hE : IsPreconnected E := by
    by_cases hT : T
    · have he : E = univ := by ext w; simp [E, hT]
      rw [he]
      exact isPreconnected_univ
    by_cases hq0 : q = 0
    · have he : E = univ := by ext w; simp [E, hq0]
      rw [he]
      exact isPreconnected_univ
    have hn := norm_pos_iff.mpr hq0
    have he : E = Metric.ball 0 ‖q‖⁻¹ := by
      ext w
      simp only [E, mem_ofPred_eq, hT, or_false, mem_ball_zero_iff, norm_mul,
        ← one_div, lt_div_iff₀ hn]
    rw [he]
    exact (convex_ball _ _).isPreconnected
  let L (w : ℂ) := qPochhammerInf w Q * (∑' n, clearedTerm q Q a b (a * w * b) w n)
  let R (w : ℂ) := qPochhammerInf (a * w) Q * (∑' n, clearedTerm Q Q a b (b * w) (w * q) n)
  have hLA : AnalyticOnNhd ℂ L E := by
    intro w _
    exact (analyticOnNhd_qPochhammerInf hQ w (mem_univ _)).fun_mul
      (analyticAt_tsum_clearedTerm hq hQ (differentiable_const b) (by fun_prop) differentiable_id
        (Or.inr ⟨N, fun n hn _ => hN n hn⟩))
  have hRA : AnalyticOnNhd ℂ R E := by
    intro w hw
    have hw' : ‖w * q‖ < 1 ∨ T := hw
    refine ((analyticOnNhd_qPochhammerInf hQ _ (mem_univ _)).comp (by fun_prop)).fun_mul
      (analyticAt_tsum_clearedTerm hQ hQ (differentiable_const b) (by fun_prop) (by fun_prop) ?_)
    rcases hw' with h | ⟨m, hm⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, fun n hn _ => hm n hn⟩
  have hE0 : 0 ∈ E := Or.inl (by simp)
  have hEz : z ∈ E := by
    change ‖z * q‖ < 1 ∨ T
    by_cases h : ‖z * q‖ < 1
    · exact Or.inl h
    · exact Or.inr (eventually_upper_eq_zero hQ hQ hJ (le_of_not_gt h) hR)
  have heq : L =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with w hw
    exact cleared_eq_of_norm_lt_one hq (mem_ball_zero_iff.mp hw)
  exact hLA.eqOn_of_preconnected_of_eventuallyEq hRA hE hE0 heq hEz

/-- The mixed-base transformation as an equality of the two defining sums. -/
theorem tsum_eq_mul_tsum {a b q z : ℂ} (hq : ‖q‖ < 1)
    (hz : qPochhammerInf z (q ^ 2) ≠ 0)
    (hI : qPochhammerInf (a * z * b) (q ^ 2) ≠ 0) (hJ : qPochhammerInf (b * z) (q ^ 2) ≠ 0)
    (hL : Summable (fun n => qPochhammer a q n * qPochhammer b (q ^ 2) n * z ^ n /
      (qPochhammer q q n * qPochhammer (a * z * b) (q ^ 2) n)))
    (hR : Summable (fun n => qPochhammer a (q ^ 2) n * qPochhammer b (q ^ 2) n * (z * q) ^ n /
      (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (b * z) (q ^ 2) n))) :
    (∑' n, qPochhammer a q n * qPochhammer b (q ^ 2) n * z ^ n /
      (qPochhammer q q n * qPochhammer (a * z * b) (q ^ 2) n)) =
      qPochhammerInf (a * z) (q ^ 2) * qPochhammerInf (b * z) (q ^ 2) /
        (qPochhammerInf z (q ^ 2) * qPochhammerInf (a * z * b) (q ^ 2)) *
        ∑' n, qPochhammer a (q ^ 2) n * qPochhammer b (q ^ 2) n * (z * q) ^ n /
          (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (b * z) (q ^ 2) n) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_pow q 2 ▸ pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have he := cleared_eq_of_summable hq hI hJ hL hR
  rw [tsum_clearedTerm_eq hQ hI, tsum_clearedTerm_eq hQ hJ] at he
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hz hI)]
  linear_combination he

end DLMF.QHypergeometric.MixedBaseHeine
