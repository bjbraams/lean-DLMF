/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Zeros of locally absolutely convergent analytic products

Andrews, Askey and Roy, *Special Functions*, Corollary A.1.6, pp. 597–598.
These statements concern arbitrary analytic factors. TauCeti's canonical-product
zero-order theorem covers only its particular Weierstrass factors.
-/

public section

open Filter Metric Finset
open scoped Topology

namespace Complex

/-- The analytic order of a finite product is the sum of the orders. -/
theorem analyticOrderAt_prod_range {f : ℕ → ℂ → ℂ} {z : ℂ} (hf : ∀ n, AnalyticAt ℂ (f n) z)
    (N : ℕ) :
    analyticOrderAt (fun w => ∏ n ∈ range N, f n w) z = ∑ n ∈ range N, analyticOrderAt (f n) z := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : (fun w => ∏ n ∈ range (N + 1), f n w) =
        (fun w => ∏ n ∈ range N, f n w) * f N := by
      funext w; simp [prod_range_succ]
    rw [h, analyticOrderAt_mul (Finset.analyticAt_fun_prod _ fun n _ => hf n) (hf N), ih,
      sum_range_succ]

/-- Partial products with absolutely summable defects converge to the infinite product. -/
theorem tendsto_prod_range_tprod {g : ℕ → ℂ} (hg : Summable fun n => ‖g n - 1‖) :
    Tendsto (fun M => ∏ n ∈ range M, g n) atTop (𝓝 (∏' n, g n)) := by
  have h := (multipliable_one_add_of_summable hg).tendsto_prod_tprod_nat
  simpa only [add_sub_cancel] using h

/-- An absolutely convergent product of nonzero factors is nonzero. -/
theorem tprod_ne_zero_of_summable {g : ℕ → ℂ} (hg : Summable fun n => ‖g n - 1‖)
    (hne : ∀ n, g n ≠ 0) : ∏' n, g n ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun n => g n - 1)
    (fun n => by simpa using hne n) hg
  simpa only [add_sub_cancel] using h

/-- A tail of a locally uniformly convergent product is analytic near a point where the
head does not vanish on a small circle; the proof uses the maximum modulus principle. -/
theorem exists_analyticAt_tail {U : Set ℂ} (hU : IsOpen U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (F : ℂ → ℂ)
    (hF : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∏ n ∈ Finset.range N, f n z) F atTop U)
    (habs : ∀ z ∈ U, Summable fun n : ℕ => ‖f n z - 1‖) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hrU : closedBall z r ⊆ U) (N : ℕ)
    (hP : ∀ w ∈ sphere z r, ∏ n ∈ range N, f n w ≠ 0) :
    AnalyticAt ℂ (fun w => ∏' n, f (N + n) w) z := by
  set P := fun w => ∏ n ∈ range N, f n w
  set T := fun (M : ℕ) (w : ℂ) => ∏ n ∈ range M, f (N + n) w
  have hPT (M : ℕ) (w : ℂ) : P w * T M w = ∏ n ∈ range (N + M), f n w := by
    simp only [P, T, prod_range_add]
  have hSU : sphere z r ⊆ U := sphere_subset_closedBall.trans hrU
  have hPcont : ContinuousOn P (sphere z r) :=
    (Finset.analyticOnNhd_fun_prod _ fun n _ => hf n).continuousOn.mono hSU
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) hPcont.norm
  set m₀ := ‖P w₀‖
  have hm₀ : 0 < m₀ := norm_pos_iff.2 (hP w₀ hw₀)
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hF _ hSU
    (isCompact_sphere z r)
  have hcauchyS := Metric.uniformCauchySeqOn_iff.1 hunif.uniformCauchySeqOn
  have hTdiff (M : ℕ) : DifferentiableOn ℂ (T M) U :=
    (Finset.analyticOnNhd_fun_prod _ fun n _ => hf (N + n)).differentiableOn
  have hcauchy : UniformCauchySeqOn T atTop (closedBall z r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hcauchyS (ε * m₀ / 2) (by positivity)
    refine ⟨K, fun M hM M' hM' w hw => ?_⟩
    have hmax : ‖(T M - T M') w‖ ≤ ε / 2 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (((hTdiff M).sub (hTdiff M')).diffContOnCl_ball hrU) (fun u hu => ?_)
        (by rwa [closure_ball z hr.ne'])
      rw [frontier_ball z hr.ne'] at hu
      have hlt := hK (N + M) (by omega) (N + M') (by omega) u hu
      rw [dist_eq_norm, ← hPT, ← hPT, ← mul_sub, norm_mul] at hlt
      have hmu : m₀ ≤ ‖P u‖ := hmin hu
      simp only [Pi.sub_apply]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [norm_nonneg (T M u - T M' u)]
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hmax (by linarith)
  have hlim : ∀ w ∈ closedBall z r, Tendsto (fun M => T M w) atTop (𝓝 (∏' n, f (N + n) w)) := by
    intro w hw
    have hs : Summable fun n => ‖f (N + n) w - 1‖ :=
      (habs w (hrU hw)).comp_injective (add_right_injective N)
    exact tendsto_prod_range_tprod hs
  have hTU := hcauchy.tendstoUniformlyOn_of_tendsto hlim
  have hdiff : DifferentiableOn ℂ (fun w => ∏' n, f (N + n) w) (ball z r) :=
    (hTU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun M => (hTdiff M).mono (ball_subset_closedBall.trans hrU))
      isOpen_ball
  exact hdiff.analyticAt (ball_mem_nhds z hr)

/-- Where the head of the product vanishes only at the point itself nearby, the product and
its head have the same analytic order. -/
theorem analyticOrderAt_eq_head_of_eventually_ne {U : Set ℂ} (hU : IsOpen U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (F : ℂ → ℂ)
    (hF : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∏ n ∈ Finset.range N, f n z) F atTop U)
    (habs : ∀ z ∈ U, Summable fun n : ℕ => ‖f n z - 1‖) {z : ℂ} (hz : z ∈ U) (N : ℕ)
    (hN : ∀ n ≥ N, f n z ≠ 0) (hne : ∀ᶠ w in 𝓝[≠] z, ∏ n ∈ range N, f n w ≠ 0) :
    analyticOrderAt F z = analyticOrderAt (fun w => ∏ n ∈ range N, f n w) z := by
  set P := fun w => ∏ n ∈ range N, f n w
  have hPT (M : ℕ) (w : ℂ) : P w * ∏ n ∈ range M, f (N + n) w = ∏ n ∈ range (N + M), f n w := by
    simp only [P, prod_range_add]
  have hshift (w : ℂ) (hw : w ∈ U) :
      Tendsto (fun M => ∏ n ∈ range (N + M), f n w) atTop (𝓝 (F w)) :=
    (hF.tendsto_at hw).comp ((tendsto_add_atTop_nat N).congr fun M => add_comm M N)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  obtain ⟨ε', hε', hε'U⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr, hrε, hrε'⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < ε' :=
    ⟨min ε ε' / 2, by positivity, by linarith [min_le_left ε ε', lt_min hε hε'],
      by linarith [min_le_right ε ε', lt_min hε hε']⟩
  have hrU : closedBall z r ⊆ U := fun w hw =>
    hε'U (lt_of_le_of_lt (mem_closedBall.1 hw) hrε')
  have hPs : ∀ w ∈ sphere z r, P w ≠ 0 := fun w hw => by
    refine hεP (lt_of_le_of_lt (mem_sphere.1 hw).le hrε) ?_
    intro hwz
    rw [Set.mem_singleton_iff.1 hwz, mem_sphere, dist_self] at hw
    exact hr.ne hw
  have hG := exists_analyticAt_tail hU f hf F hF habs hr hrU N hPs
  have hGz : ∏' n, f (N + n) z ≠ 0 :=
    tprod_ne_zero_of_summable ((habs z hz).comp_injective (add_right_injective N))
      fun n => hN (N + n) (by omega)
  have heq : F =ᶠ[𝓝 z] P * fun w => ∏' n, f (N + n) w := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    have hwU := hrU (ball_subset_closedBall hw)
    have hs : Summable fun n => ‖f (N + n) w - 1‖ :=
      (habs w hwU).comp_injective (add_right_injective N)
    refine tendsto_nhds_unique (hshift w hwU) ?_
    simp only [Pi.mul_apply, ← hPT]
    exact (tendsto_prod_range_tprod hs).const_mul (P w)
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul
    (Finset.analyticAt_fun_prod _ fun n _ => hf n z hz) hG,
    (analyticOrderAt_eq_zero (f := fun w => ∏' n, f (N + n) w) (z₀ := z)).2 (Or.inr hGz),
    add_zero]

/-- A locally uniformly convergent product of analytic factors is analytic, and under
absolute convergence its zeros and their orders come exactly from the factors.
Andrews–Askey–Roy, *Special Functions*, Corollary A.1.6, pp. 597–598.
The order sum is finite except for a possible
identically zero factor, whose analytic order is infinity. -/
theorem analyticOnNhd_product_zero_order {U : Set ℂ} (hU : IsOpen U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (F : ℂ → ℂ)
    (hF : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∏ n ∈ Finset.range N, f n z) F atTop U)
    (habs : ∀ z ∈ U, Summable fun n : ℕ => ‖f n z - 1‖) :
    AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U,
      (F z = 0 ↔ ∃ n : ℕ, f n z = 0) ∧
      analyticOrderAt F z = ∑ᶠ n : ℕ, analyticOrderAt (f n) z := by
  have hPan (M : ℕ) : AnalyticOnNhd ℂ (fun w => ∏ n ∈ range M, f n w) U :=
    Finset.analyticOnNhd_fun_prod _ fun n _ => hf n
  have hFan : AnalyticOnNhd ℂ F U :=
    (hF.differentiableOn (Eventually.of_forall fun M => (hPan M).differentiableOn) hU
      ).analyticOnNhd hU
  have hpt (w : ℂ) (hw : w ∈ U) :
      Tendsto (fun M => ∏ n ∈ range M, f n w) atTop (𝓝 (F w)) := hF.tendsto_at hw
  refine ⟨hFan, fun z hz => ⟨⟨fun h0 => ?_, fun ⟨n, hn⟩ => ?_⟩, ?_⟩⟩
  · by_contra hne
    have hF' := tendsto_nhds_unique (hpt z hz) (tendsto_prod_range_tprod (habs z hz))
    exact tprod_ne_zero_of_summable (habs z hz) (fun n h => hne ⟨n, h⟩) (hF' ▸ h0)
  · refine tendsto_nhds_unique (hpt z hz) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop n] with M hM
    exact (prod_eq_zero (mem_range.2 hM) hn).symm
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, f n z ≠ 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((habs z hz).tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨N, fun n hn h0 => ?_⟩
    have := hN n hn
    simp [h0] at this
  have hsupp : ∑ᶠ n : ℕ, analyticOrderAt (f n) z = ∑ n ∈ range N, analyticOrderAt (f n) z := by
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    by_contra hnN
    simp only [coe_range, Set.mem_Iio, not_lt] at hnN
    exact hn (analyticOrderAt_eq_zero.2 (Or.inr (hN n hnN)))
  rw [hsupp, ← analyticOrderAt_prod_range (fun n => hf n z hz)]
  set P := fun w => ∏ n ∈ range N, f n w
  have hPT (M : ℕ) (w : ℂ) : P w * ∏ n ∈ range M, f (N + n) w = ∏ n ∈ range (N + M), f n w := by
    simp only [P, prod_range_add]
  have hshift (w : ℂ) (hw : w ∈ U) :
      Tendsto (fun M => ∏ n ∈ range (N + M), f n w) atTop (𝓝 (F w)) :=
    (hpt w hw).comp ((tendsto_add_atTop_nat N).congr fun M => add_comm M N)
  rcases (hPan N z hz).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · rw [analyticOrderAt_eq_top.2 h0, analyticOrderAt_eq_top]
    filter_upwards [h0, hU.mem_nhds hz] with w hw hwU
    refine tendsto_nhds_unique (hshift w hwU) (tendsto_const_nhds.congr fun M => ?_)
    rw [← hPT]
    simp [P, hw]
  · exact analyticOrderAt_eq_head_of_eventually_ne hU f hf F hF habs hz N hN hne

end Complex
