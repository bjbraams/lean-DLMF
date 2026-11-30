/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Order
public import DLMF.QSeries.Basic.Series
public import Mathlib.Analysis.InnerProductSpace.Basic
import DLMF.QSeries.Identities
import DLMF.QSeries.Pochhammer
import DLMF.QSeries.Basic.SeriesProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Local uniform convergence and zeros of shifted-factorial products

Andrews, Askey and Roy, *Special Functions*, §§10.1 and 10.4, pp. 481–499.
All product zero sets are stated through their actual factors, including `q = 0`.
The simple-zero proof uses Mathlib's additive analytic order for products. The series
limit uses Mathlib's uniform convergence for dominated sums on neighborhoods
where the argument stays between two positive norm bounds.
-/

public noncomputable section

open Filter Metric Set
open scoped Classical Topology

namespace DLMF.QSeries

/-- Exactly one factor vanishes at each zero of the infinite shifted factorial, so its
analytic order is one there and zero elsewhere. Andrews–Askey–Roy,
*Special Functions*, §10.1, pp. 481–485.
For nonzero `q` these zeros are precisely `q^(-j)`; for `q = 0` only `a = 1` remains. -/
theorem analyticOrderAt_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    analyticOrderAt (fun z : ℂ => qPochhammerInf z q) a =
      if ∃ j : ℕ, a * q ^ j = 1 then 1 else 0 := by
  split_ifs with hz
  · obtain ⟨n, hn⟩ := hz
    have hunique (m : ℕ) (hm : a * q ^ m = 1) : m = n := by
      by_cases hq₀ : q = 0
      · have hz (i : ℕ) (hi : a * q ^ i = 1) : i = 0 := by
          by_contra h
          simp [hq₀, zero_pow h] at hi
        exact (hz m hm).trans (hz n hn).symm
      · have ha : a ≠ 0 := left_ne_zero_of_mul (hn ▸ one_ne_zero)
        have hp := mul_left_cancel₀ ha (hm.trans hn.symm)
        apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hq₀) hq).injective
        simpa only [norm_pow] using congrArg norm hp
    have hqₙ : q ^ n ≠ 0 := right_ne_zero_of_mul (hn ▸ one_ne_zero)
    let F (z : ℂ) := 1 - z * q ^ n
    let G (z : ℂ) := qPochhammer z q n * qPochhammerInf (z * q ^ (n + 1)) q
    have hsplit : (fun z : ℂ => qPochhammerInf z q) = F * G := by
      funext z
      rw [qPochhammerInf_mul_qPochhammer hq (n + 1), qPochhammer_succ]
      simp only [F, G, Pi.mul_apply]
      ring
    have hf : AnalyticAt ℂ F a := by dsimp only [F]; fun_prop
    have hg : AnalyticAt ℂ G a := by
      have hfinite (k : ℕ) : AnalyticAt ℂ (fun z => qPochhammer z q k) a := by
        induction k with
        | zero => simp only [qPochhammer_zero]; exact analyticAt_const
        | succ k hk =>
          simp only [qPochhammer_succ]
          exact hk.mul (by fun_prop)
      exact (hfinite n).mul ((differentiable_qPochhammerInf_left hq).analyticAt _ |>.comp
        (by fun_prop))
    have hbase : qPochhammer a q n ≠ 0 := by
      rw [qPochhammer_eq_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun h => ?_
      exact (Nat.ne_of_lt (Finset.mem_range.mp hi)) (hunique i h.symm)
    have htail : qPochhammerInf (a * q ^ (n + 1)) q ≠ 0 := by
      refine qPochhammerInf_ne_zero hq fun i h => ?_
      have hd := (sub_eq_zero.mp h).symm
      rw [mul_assoc, ← pow_add] at hd
      have he := hunique _ hd
      omega
    have hd : HasDerivAt F (-q ^ n) a := by
      simpa only [one_mul, id] using ((hasDerivAt_id a).mul_const (q ^ n)).const_sub 1
    rw [hsplit, analyticOrderAt_mul hf hg,
      hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [F, hn])
        (by rw [hd.deriv]; exact neg_ne_zero.mpr hqₙ),
      hg.analyticOrderAt_eq_zero.mpr (mul_ne_zero hbase htail), add_zero]
  · exact (analyticOrderAt_eq_zero).mpr (Or.inr fun h => hz
      ((qPochhammerInf_eq_zero_iff hq).mp h))

/-- The triple-product series converges locally uniformly on the punctured plane.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.4.1, pp. 496–498. The integer triangular exponent
avoids any
unnecessary branch choice in the base `q`. -/
theorem tendstoLocallyUniformlyOn_jacobi_triple_product {q : ℂ} (hq : ‖q‖ < 1) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        TripleProduct.term q z k)
      (fun z : ℂ => qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q)
      Filter.atTop {z : ℂ | z ≠ 0} := by
  rw [tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  let r := ‖x‖ / 2
  let R := ‖x‖ + 1
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let U : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R}
  have hu : U ∈ 𝓝[{z : ℂ | z ≠ 0}] x := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds
        (show x ∈ U from ⟨by dsimp [r]; linarith, by dsimp [R]; linarith⟩)
  have hs (y : ℂ) (hy : y ≠ 0) : Summable fun n : ℤ => ‖TripleProduct.term q y n‖ := by
    by_cases hq₀ : q = 0
    · refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hq₀, TripleProduct.term, zero_zpow _ (TripleProduct.tri_ne_zero hn.1 hn.2)]
    · exact TripleProduct.summable_norm_term hq hq₀ hy
  have hsum := (hs r (Complex.ofReal_ne_zero.mpr hr.ne')).add
    (hs R (Complex.ofReal_ne_zero.mpr hR.ne'))
  have hbound (n : ℤ) (z : ℂ) (hz : z ∈ U) :
      ‖TripleProduct.term q z n‖ ≤ ‖TripleProduct.term q (r : ℂ) n‖ +
        ‖TripleProduct.term q (R : ℂ) n‖ := by
    obtain ⟨hlo, hhi⟩ := hz
    have hnorm (y : ℂ) :
        ‖TripleProduct.term q y n‖ = ‖q‖ ^ TripleProduct.tri n * ‖y‖ ^ n := by
      simp [TripleProduct.term, norm_zpow]
    simp only [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hR]
    by_cases hn : 0 ≤ n
    · exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ hn (norm_nonneg _) hhi.le)
        (zpow_nonneg (norm_nonneg _) _)).trans (le_add_of_nonneg_left (by positivity))
    · have hp := zpow_le_zpow_left₀ (show 0 ≤ -n by omega) hr.le hlo.le
      have hzinv := (inv_le_inv₀ (zpow_pos (hr.trans hlo) (-n)) (zpow_pos hr (-n))).2 hp
      have hle : ‖z‖ ^ n ≤ r ^ n := by
        simpa only [← zpow_neg, neg_neg] using hzinv
      exact (mul_le_mul_of_nonneg_left hle
        (zpow_nonneg (norm_nonneg _) _)).trans (le_add_of_nonneg_right (by positivity))
  have hfin : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ))
      atTop (atTop : Filter (Finset ℤ)) := by
    refine (tendsto_atTop_atTop.mpr fun s => ⟨s.sup Int.natAbs, fun N hN n hn => ?_⟩)
    have hle : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
    simp only [Finset.mem_Icc]
    omega
  have hT := tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hsum hbound) ε hε
  refine ⟨U, hu, (hfin.eventually hT).mono fun N hN z hz => ?_⟩
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hr.trans hz.1)
  have hprod := jacobi_triple_product hq hz₀
  simp_rw [TripleProduct.cpow_tri] at hprod
  rw [show qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q =
      ∑' n : ℤ, TripleProduct.term q z n from hprod]
  exact hN z hz

end DLMF.QSeries
