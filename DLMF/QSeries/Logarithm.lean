/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Logarithm
public import DLMF.QHypergeometric.Elementary
public import DLMF.QSeries.QExponential
import DLMF.QSeries.Basic.ProductAnalyticity
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The unscaled q-logarithm

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 10,
equations (10.30)–(10.32), defines the logarithmic derivative of the unscaled
little q-exponential. Here its convergent partial-fraction series is the definition.
The DLMF exponential `DLMF.QHypergeometric.qExp` is scaled by `1-q`.

## Main results

* `summable_qLogarithm`: convergence of the partial fractions off the poles for `|q| < 1`.
* `qLogarithm_eq_logarithmicDeriv`, `qLogarithm_mul`: the product derivative and shift equation.
* `hasSum_qLogarithm`: the Lambert series on the unit disk.
* `tendsto_qLogarithm`: the limit of `(1-q) L_q(z)` as real `q` tends to `1` from below.
-/

public noncomputable section

open Complex Filter
open scoped Topology Real

namespace DLMF.QSeries

/-- The partial-fraction coefficients have a summable geometric bound in the tail. -/
private theorem summable_qLogarithm_coefficients {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ∀ n : ℕ, 1 - q ^ n * z ≠ 0) :
    Summable (fun k : ℕ => q ^ k / (1 - q ^ k * z)) := by
  have ht : Tendsto (fun k : ℕ => q ^ k * z) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z
  have hd : Tendsto (fun k : ℕ => ‖1 - q ^ k * z‖) atTop (𝓝 1) := by
    simpa only [sub_zero, norm_one] using (tendsto_const_nhds (x := (1 : ℂ)).sub ht).norm
  exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    |>.of_norm_bounded_eventually_nat (by
      filter_upwards [hd.eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num)] with k hk
      rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr (hz k))]
      nlinarith [pow_nonneg (norm_nonneg q) k])

/-- Convergence away from the poles. Duverney (10.30), synopsis DU-10.08. -/
theorem summable_qLogarithm {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ∀ n : ℕ, 1 - q ^ n * z ≠ 0) :
    Summable (fun k : ℕ => q ^ k * z / (1 - q ^ k * z)) := by
  simpa only [div_mul_eq_mul_div] using (summable_qLogarithm_coefficients hq hz).mul_right z

/-- The q-logarithm is the logarithmic derivative of the unscaled little exponential.
Duverney (10.30), synopsis DU-10.08. -/
theorem qLogarithm_eq_logarithmicDeriv {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ∀ n : ℕ, 1 - q ^ n * z ≠ 0) :
    qLogarithm q z = z * deriv (fun w => (qPochhammerInf w q)⁻¹) z /
      (qPochhammerInf z q)⁻¹ := by
  let R := ‖z‖ + 1
  let U := Metric.ball (0 : ℂ) R
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := mem_ball_zero_iff.mpr (lt_add_one ‖z‖)
  have hfactor : ∀ k : ℕ, logDeriv (fun w : ℂ => 1 - q ^ k * w) z =
      -(q ^ k / (1 - q ^ k * z)) := by
    intro k
    rw [logDeriv_apply, show deriv (fun w : ℂ => 1 - q ^ k * w) z = -q ^ k by
      simp, neg_div]
  have hloc := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (k : ℕ) (w : ℂ) => -(q ^ k * w)) (u := fun k => R * ‖q‖ ^ k) hU
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left R)
    (Filter.Eventually.of_forall fun k w hw => by
      rw [norm_neg, norm_mul, norm_pow, mul_comm R]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (by positivity))
    (fun _ => by fun_prop)
  have hne : qPochhammerInf z q ≠ 0 := qPochhammerInf_ne_zero hq fun k => by
    rw [mul_comm z]
    exact hz k
  have hp : (fun w : ℂ => qPochhammerInf w q) = fun w => ∏' k : ℕ, (1 - q ^ k * w) := by
    funext w
    simp only [qPochhammerInf, mul_comm w]
  have hl : logDeriv (fun w : ℂ => qPochhammerInf w q) z =
      -(∑' k : ℕ, q ^ k / (1 - q ^ k * z)) := by
    rw [hp, ← tsum_neg]
    refine (logDeriv_tprod_eq_tsum hU hzU hz (fun _ => by fun_prop) ?_ ?_ ?_).trans ?_
    · simpa only [hfactor] using (summable_qLogarithm_coefficients hq hz).neg
    · simpa only [← sub_eq_add_neg] using hloc.multipliableLocallyUniformlyOn
    · exact congrFun hp z ▸ hne
    · exact tsum_congr hfactor
  have hi := logDeriv_comp (f := fun x : ℂ => x⁻¹) (g := fun w => qPochhammerInf w q)
    (differentiableAt_inv hne) (differentiable_qPochhammerInf_left hq z)
  change logDeriv (fun w => (qPochhammerInf w q)⁻¹) z = _ at hi
  rw [logDeriv_inv, neg_div, neg_mul, div_mul_eq_mul_div, one_mul, ← logDeriv_apply, hl,
    neg_neg] at hi
  rw [mul_div_assoc, ← logDeriv_apply, hi, ← tsum_mul_left, qLogarithm_def]
  apply tsum_congr
  intro k
  rw [← mul_div_assoc, mul_comm z]

/-- The q-logarithm shift equation. Duverney (10.31), synopsis DU-10.08. -/
theorem qLogarithm_mul {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ∀ n : ℕ, 1 - q ^ n * z ≠ 0) :
    qLogarithm q (q * z) = qLogarithm q z - z / (1 - z) := by
  rw [qLogarithm_def, qLogarithm_def, eq_sub_iff_add_eq, add_comm]
  simpa only [Finset.sum_range_one, pow_zero, one_mul, pow_succ, mul_assoc] using
    (summable_qLogarithm hq hz).sum_add_tsum_nat_add 1

/-- The Lambert series expansion of the q-logarithm.
Duverney (10.32), synopsis DU-10.06 and DU-10.08. -/
theorem hasSum_qLogarithm {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / (1 - q ^ (k + 1))) (qLogarithm q z) := by
  let F : ℕ × ℕ → ℂ := fun p => (q ^ p.1 * z) ^ (p.2 + 1)
  have hsQ := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hsZ : Summable (fun j : ℕ => ‖z‖ ^ (j + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
  have hF : Summable F := by
    refine (hsQ.mul_of_nonneg hsZ (fun _ => by positivity) (fun _ => by positivity))
      |>.of_norm_bounded ?_
    intro ⟨k, j⟩
    dsimp only [F]
    rw [norm_pow, norm_mul, norm_pow, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (Nat.le_mul_of_pos_right k (Nat.succ_pos j))) (by positivity)
  have hrow (k : ℕ) :
      HasSum (fun j : ℕ => F (k, j)) (q ^ k * z / (1 - q ^ k * z)) := by
    have hn : ‖q ^ k * z‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg z)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
    simpa only [F, pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hn).mul_left (q ^ k * z)
  have hcol (j : ℕ) :
      HasSum (fun k : ℕ => (F ∘ Prod.swap) (j, k)) (z ^ (j + 1) / (1 - q ^ (j + 1))) := by
    have hn : ‖q ^ (j + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
    convert (hasSum_geometric_of_norm_lt_one hn).mul_left (z ^ (j + 1)) using 1
    · funext k
      simp only [F, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_pow, ← pow_mul]
      rw [Nat.mul_comm k, mul_comm]
    · rw [div_eq_mul_inv]
  have heq : (∑' p, F p) = qLogarithm q z :=
    (hF.hasSum.prod_fiberwise hrow).tsum_eq.symm
  have hF' : HasSum (F ∘ Prod.swap) (∑' p, F p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum
  exact heq ▸ hF'.prod_fiberwise hcol

/-- The classical limit of the q-logarithm.
Duverney (10.32), synopsis DU-10.08. -/
theorem tendsto_qLogarithm {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun q : ℝ => (1 - (q : ℂ)) * qLogarithm q z)
      (𝓝[<] 1) (𝓝 (-log (1 - z))) := by
  let S (q : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), q ^ j
  have hS (q : ℝ) (hq : 0 ≤ q) (k : ℕ) : 1 ≤ S q k := by
    dsimp only [S]
    rw [← pow_zero q]
    exact Finset.single_le_sum (f := fun j => q ^ j) (fun j _ => pow_nonneg hq j)
      (Finset.mem_range.mpr (Nat.succ_pos k))
  have hs (k : ℕ) : S 1 k = k + 1 := by simp [S]
  have hcs (k : ℕ) : Continuous (fun q : ℝ => (S q k : ℂ)) := by
    dsimp only [S]
    fun_prop
  have ht (k : ℕ) :
      Tendsto (fun q : ℝ => z ^ (k + 1) / (S q k : ℂ)) (𝓝[<] 1)
        (𝓝 (z ^ (k + 1) / (k + 1))) := by
    have hn : (S 1 k : ℂ) ≠ 0 := by rw [hs]; push_cast; exact_mod_cast Nat.succ_ne_zero k
    have hc : ContinuousAt (fun q : ℝ => z ^ (k + 1) / (S q k : ℂ)) 1 :=
      continuousAt_const.div (hcs k).continuousAt hn
    simpa only [hs, ofReal_add, ofReal_natCast, ofReal_one] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : Summable (fun k : ℕ => ‖z‖ ^ (k + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
  have hq : ∀ᶠ q : ℝ in 𝓝[<] 1, q ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  rw [← (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence hbound ht
    (hq.mono fun q hq k => ?_)).congr' ?_
  · rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · exact div_le_self (by positivity) (hS q hq.1.le k)
    · exact zero_le_one.trans (hS q hq.1.le k)
  · filter_upwards [hq] with q hq
    have hqn : ‖(q : ℂ)‖ < 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hq.1]
      exact hq.2
    rw [← (hasSum_qLogarithm hqn hz).tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro k
    have hq1 := one_sub_ne_zero_of_norm_lt_one hqn
    have hgeom : (S q k : ℂ) * (1 - (q : ℂ)) = 1 - (q : ℂ) ^ (k + 1) := by
      simpa only [S, ofReal_sum, ofReal_pow] using geom_sum_mul_neg (q : ℂ) (k + 1)
    rw [← hgeom, mul_comm (S q k : ℂ), ← mul_div_assoc, mul_div_mul_left _ _ hq1]

end DLMF.QSeries
