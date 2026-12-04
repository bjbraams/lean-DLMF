/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor

/-!
# A real analytic derivative criterion and a flat example

Duverney, *An Introduction to Hypergeometric Functions*, Appendix B,
Theorem B.10 and Remark B.9. The criterion uses uniform factorial bounds on every
compact interval contained in an open domain. The flat example is `exp(-1/x²)`,
extended by zero at the origin.
-/

public noncomputable section

open Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace Real

/-- Local uniform factorial bounds for the derivatives of a real analytic function. -/
theorem exists_iteratedDeriv_bound_of_analyticAt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ y, |y - x| < ε → ∀ n : ℕ,
      |iteratedDeriv n f y| ≤ C * n.factorial * δ ^ n := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨s, hs0, hsr⟩ : ∃ s : ℝ≥0, 0 < s ∧ ((s + s : ℝ≥0) : ℝ≥0∞) < r := by
    obtain ⟨t, ht0, htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
    have ht : 0 < t := ENNReal.coe_pos.1 ht0
    refine ⟨t / 2, by positivity, ?_⟩
    rw [add_halves]; exact htr
  have hsrad : ((s : ℝ≥0∞) + s) < p.radius := by
    exact_mod_cast hsr.trans_le hp.r_le
  have hsum := (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ hsrad)).2
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ k, (∑' y : Σ l : ℕ, { t : Finset (Fin (k + l)) // t.card = l },
      ‖p (k + y.1)‖₊ * s ^ y.1 * s ^ k) ≤ M :=
    ⟨_, fun k => hsum.le_tsum' k⟩
  have hs1 : (s : ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt (by simp) hsrad
  refine ⟨s, by exact_mod_cast hs0, M + 1, by positivity, (s : ℝ)⁻¹, by positivity, ?_⟩
  intro y hy n
  set z := y - x
  have hz : ‖z‖₊ < s := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]; exact hy
  have hzr : (‖z‖₊ : ℝ≥0∞) < r :=
    (ENNReal.coe_lt_coe.2 hz).trans (lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_add_self) hsr)
  have hq := hp.changeOrigin hzr
  rw [show x + z = y by simp [z]] at hq
  have hfac := hq.factorial_smul (1 : ℝ) n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac]
  have hnorm : ‖p.changeOrigin z n‖₊ ≤ M * (s⁻¹) ^ n := by
    have h1 := p.nnNorm_changeOrigin_le n ((ENNReal.coe_lt_coe.2 hz).trans hs1)
    have h2 : (∑' t : Σ l : ℕ, { t : Finset (Fin (n + l)) // t.card = l },
        ‖p (n + t.1)‖₊ * ‖z‖₊ ^ t.1) ≤
        ∑' t : Σ l : ℕ, { t : Finset (Fin (n + l)) // t.card = l },
          ‖p (n + t.1)‖₊ * s ^ t.1 :=
      Summable.tsum_le_tsum (fun t => by gcongr) (NNReal.summable_of_le
        (fun t => by gcongr) (p.changeOriginSeries_summable_aux₂ hs1 n))
        (p.changeOriginSeries_summable_aux₂ hs1 n)
    have h3 := hM n
    rw [NNReal.tsum_mul_right] at h3
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖p.changeOrigin z n‖₊ * s ^ n ≤ _ := by gcongr; exact h1.trans h2
      _ ≤ M := h3
  have hnorm' : ‖p.changeOrigin z n‖ ≤ M * ((s : ℝ)⁻¹) ^ n := by
    exact_mod_cast hnorm
  rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
  have happ : |(p.changeOrigin z n) fun _ => (1 : ℝ)| ≤ ‖p.changeOrigin z n‖ := by
    simp
  calc (n.factorial : ℝ) * |(p.changeOrigin z n) fun _ => (1 : ℝ)|
      ≤ n.factorial * (M * ((s : ℝ)⁻¹) ^ n) := by gcongr; exact happ.trans hnorm'
    _ ≤ (M + 1) * n.factorial * ((s : ℝ)⁻¹) ^ n := by
      have : (0 : ℝ) ≤ n.factorial * ((s : ℝ)⁻¹) ^ n := by positivity
      nlinarith

/-- Taylor's remainder under factorial derivative bounds on an interval around the centre. -/
theorem abs_sub_sum_taylor_le {f : ℝ → ℝ} {x₀ η C δ y : ℝ} (hη : 0 < η)
    (hf : ContDiffOn ℝ ∞ f (Icc (x₀ - η) (x₀ + η)))
    (hbound : ∀ n : ℕ, ∀ x ∈ Icc (x₀ - η) (x₀ + η),
      |iteratedDeriv n f x| ≤ C * n.factorial * δ ^ n)
    (hy0 : y ≠ 0) (hy : |y| ≤ η) (n : ℕ) :
    |f (x₀ + y) - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / k.factorial * y ^ k| ≤
      C * (δ * |y|) ^ (n + 1) := by
  have hx₀ : x₀ ∈ Icc (x₀ - η) (x₀ + η) :=
    ⟨(sub_lt_self _ hη).le, (lt_add_of_pos_right _ hη).le⟩
  have hne : x₀ ≠ x₀ + y := by simpa using hy0
  have hsub : uIcc x₀ (x₀ + y) ⊆ Icc (x₀ - η) (x₀ + η) := by
    rw [abs_le] at hy
    exact uIcc_subset_Icc hx₀ ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    ((hf.mono hsub).of_le (by exact_mod_cast le_top))
  have htay : taylorWithinEval f n (uIcc x₀ (x₀ + y)) x₀ (x₀ + y) =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / k.factorial * y ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) _ left_mem_uIcc]
    · simp only [add_sub_cancel_left, smul_eq_mul]
      ring
    · exact (hf.contDiffAt (Icc_mem_nhds (sub_lt_self _ hη) (lt_add_of_pos_right _ hη))).of_le
        (by exact_mod_cast le_top)
  rw [← htay, heq, abs_div, abs_mul, abs_pow, Nat.abs_cast, add_sub_cancel_left,
    div_le_iff₀ (by positivity)]
  have hb := hbound (n + 1) x' (hsub (uIoo_subset_uIcc_self hx'))
  calc |iteratedDeriv (n + 1) f x'| * |y| ^ (n + 1)
      ≤ C * (n + 1).factorial * δ ^ (n + 1) * |y| ^ (n + 1) := by gcongr
    _ = C * (δ * |y|) ^ (n + 1) * (n + 1).factorial := by ring

/-- Factorial derivative bounds near a point give a convergent Taylor expansion there. -/
theorem hasFPowerSeriesOnBall_of_iteratedDeriv_bound {f : ℝ → ℝ} {x₀ η C δ : ℝ}
    (hη : 0 < η) (hC : 0 < C) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ ∞ f (Icc (x₀ - η) (x₀ + η)))
    (hbound : ∀ n : ℕ, ∀ x ∈ Icc (x₀ - η) (x₀ + η),
      |iteratedDeriv n f x| ≤ C * n.factorial * δ ^ n) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ
        (fun n => iteratedDeriv n f x₀ / n.factorial))
      x₀ (ENNReal.ofReal (min η (1 / (2 * δ)))) := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min η (1 / (2 * δ)) := ⟨_, rfl⟩
  rw [← hρdef]
  have hρ : 0 < ρ := hρdef ▸ lt_min hη (by positivity)
  have hρη : ρ ≤ η := hρdef ▸ min_le_left _ _
  have hρδ : δ * ρ ≤ 1 / 2 := by
    have : ρ ≤ 1 / (2 * δ) := hρdef ▸ min_le_right η (1 / (2 * δ))
    calc δ * ρ ≤ δ * (1 / (2 * δ)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hx₀ : x₀ ∈ Icc (x₀ - η) (x₀ + η) :=
    ⟨(sub_lt_self _ hη).le, (lt_add_of_pos_right _ hη).le⟩
  have hcoeff (n : ℕ) : |iteratedDeriv n f x₀ / n.factorial| ≤ C * δ ^ n := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
    exact (hbound n x₀ hx₀).trans_eq (by ring)
  refine ⟨?_, by simpa using hρ, ?_⟩
  · refine (FormalMultilinearSeries.le_radius_of_bound _ C (r := ρ.toNNReal) fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hρ.le]
    calc |iteratedDeriv n f x₀ / n.factorial| * ρ ^ n ≤ C * δ ^ n * ρ ^ n := by
          gcongr; exact hcoeff n
      _ = C * (δ * ρ) ^ n := by ring
      _ ≤ C * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) (hρδ.trans (by norm_num))
      _ = C := mul_one C
  · intro y hy
    have hy' : |y| < ρ := by
      simpa [Metric.eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hρ] using hy
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hterm (n : ℕ) : ‖iteratedDeriv n f x₀ / n.factorial * y ^ n‖ ≤ C * (1 / 2) ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |iteratedDeriv n f x₀ / n.factorial| * |y| ^ n ≤ C * δ ^ n * ρ ^ n := by
            gcongr
            · exact hcoeff n
      _ = C * (δ * ρ) ^ n := by ring
      _ ≤ C * (1 / 2) ^ n := by gcongr
    have hsum : Summable fun n => ‖iteratedDeriv n f x₀ / n.factorial * y ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum, ← tendsto_add_atTop_iff_nat 1]
    rcases eq_or_ne y 0 with rfl | hy0
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
      simp
    have hrem (n : ℕ) : |f (x₀ + y) - ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x₀ / k.factorial * y ^ k| ≤ C * (1 / 2) ^ (n + 1) := by
      refine (abs_sub_sum_taylor_le hη hf hbound hy0 (hy'.le.trans hρη) n).trans ?_
      have : δ * |y| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hy'.le hδ.le).trans hρδ
      gcongr
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => C * (1 / 2) ^ (n + 1)) (fun _ => norm_nonneg _)
      (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]; exact hrem n
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul C

/-- Uniform factorial derivative bounds characterize real analyticity of a smooth function.
Duverney Appendix B, Theorem B.10, equation (B.4). -/
theorem analyticOnNhd_iff_iteratedDeriv_bound {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    AnalyticOnNhd ℝ f U ↔ ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      ∃ C > 0, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ Icc a b,
        |iteratedDeriv n f x| ≤ C * n.factorial * δ ^ n := by
  constructor
  · intro hA a b _ hsub
    choose! ε hε C hC δ hδ hb using fun x (hx : x ∈ Icc a b) =>
      exists_iteratedDeriv_bound_of_analyticAt (hA x (hsub hx))
    obtain ⟨t, ht, hcover⟩ := isCompact_Icc.elim_nhds_subcover (fun x => Metric.ball x (ε x))
      fun x hx => Metric.ball_mem_nhds x (hε x hx)
    refine ⟨1 + ∑ x ∈ t, C x, by positivity [Finset.sum_nonneg fun x hx => (hC x (ht x hx)).le],
      1 + ∑ x ∈ t, δ x, ?_, fun n y hy => ?_⟩
    · have := Finset.sum_nonneg fun x hx => (hδ x (ht x hx)).le
      linarith
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hcover hy)
    have hx := ht x hxt
    have hCx : C x ≤ 1 + ∑ x ∈ t, C x := by
      have := Finset.single_le_sum (fun x hx => (hC x (ht x hx)).le) hxt
      linarith
    have hδx : δ x ≤ 1 + ∑ x ∈ t, δ x := by
      have := Finset.single_le_sum (fun x hx => (hδ x (ht x hx)).le) hxt
      linarith
    refine (hb x hx y (by simpa [Real.dist_eq] using hyx) n).trans ?_
    have := (hδ x hx).le
    have := (hC x hx).le
    have : 0 ≤ (1 + ∑ x ∈ t, C x) * n.factorial :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    gcongr
  · intro hB x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    have hsub : Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hy.1, hy.2, hε]
    obtain ⟨C, hC, δ, hδ, hb⟩ := hB _ _ (by linarith only [hε]) hsub
    exact (hasFPowerSeriesOnBall_of_iteratedDeriv_bound (by positivity) hC hδ (hf.mono hsub)
      hb).analyticAt

/-- Smoothness of the flat function `exp(-1/x²)` extended by zero.
Duverney Appendix B, Remark B.9. -/
theorem contDiff_exp_neg_inv_sq :
    ContDiff ℝ ∞ (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) := by
  convert expNegInvGlue.contDiff.comp (contDiff_id.pow 2) using 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · simp [expNegInvGlue, hx, (sq_pos_of_ne_zero hx).not_ge]

/-- Every derivative of the flat exponential is zero at the origin.
Duverney Appendix B, Remark B.9. -/
theorem iteratedDeriv_exp_neg_inv_sq_zero (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) 0 = 0 := by
  have hf : (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) =
      expNegInvGlue ∘ fun x => x ^ 2 := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [expNegInvGlue, hx, (sq_pos_of_ne_zero hx).not_ge]
  have hg (k : ℕ) : iteratedDeriv k expNegInvGlue 0 = 0 := by
    have hc : Continuous (iteratedDeriv k expNegInvGlue) :=
      (expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
    have hIio : Iio (0 : ℝ) ⊆ {x | iteratedDeriv k expNegInvGlue x = 0} := by
      intro x hx
      have hev : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds (show x < 0 from hx))
          fun y hy => expNegInvGlue.zero_of_nonpos (le_of_lt hy)
      simp [hev.iteratedDeriv_eq]
    have hcl := closure_minimal hIio (isClosed_eq hc continuous_const)
    rw [closure_Iio] at hcl
    exact hcl (mem_Iic.2 le_rfl)
  rw [hf, iteratedDeriv_comp_eq_sum_orderedFinpartition (n := n)
    (expNegInvGlue.contDiff.contDiffAt)
    (by fun_prop : ContDiff ℝ n fun x : ℝ => x ^ 2).contDiffAt le_rfl]
  simp [hg]

/-- The smooth flat exponential is not analytic at the origin.
Duverney Appendix B, Remark B.9. -/
theorem not_analyticAt_exp_neg_inv_sq_zero :
    ¬ AnalyticAt ℝ (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) 0 := by
  intro h
  have htop : analyticOrderAt (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.2 fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).2 fun i _ =>
        iteratedDeriv_exp_neg_inv_sq_zero i
  obtain ⟨x, hx, hx0⟩ := ((analyticOrderAt_eq_top.1 htop).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  simp [(ne_of_gt hx0)] at hx

end Real
