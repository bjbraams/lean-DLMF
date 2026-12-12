/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.BaileyIdentities
import DLMF.QHypergeometric.BaileyPairs
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The weak Bailey transform under its double-series hypothesis

Andrews, Askey and Roy, *Special Functions*, Lemma 12.2.1, pp. 582–583. Only the actual triangular
absolute sum is
assumed; separate summability of the transformed sequences is a conclusion.
-/

public noncomputable section
open Complex Filter Set Finset DLMF.QSeries
open scoped Topology
namespace DLMF.QHypergeometric

/-- The weak Bailey transform with exactly the absolute triangular Fubini hypothesis.
Andrews–Askey–Roy, Lemma 12.2.1. -/
theorem limiting_bailey_transform_of_summable_double {a q : ℂ} {alpha beta : ℕ → ℂ}
    (hq : ‖q‖ < 1) (hpair : DLMF.QSeries.Bailey.IsBaileyPair a q alpha beta)
    (hden : ∀ n, qPochhammer (a * q) q n ≠ 0)
    (hdouble : Summable (fun p : ℕ × ℕ => if p.2 ≤ p.1 then
      a ^ p.1 * q ^ (p.1 * p.1) * alpha p.2 /
        (qPochhammer q q (p.1 - p.2) * qPochhammer (a * q) q (p.1 + p.2)) else 0)) :
    Summable (fun n => a ^ n * q ^ (n * n) * alpha n) ∧
    Summable (fun n => a ^ n * q ^ (n * n) * beta n) ∧
      (∑' n, a ^ n * q ^ (n * n) * beta n) =
        (qPochhammerInf (a * q) q)⁻¹ * ∑' n, a ^ n * q ^ (n * n) * alpha n := by
  have hdiag : Summable (fun n : ℕ =>
      a ^ n * q ^ (n * n) * alpha n / qPochhammer (a * q) q (n + n)) := by
    have hd := hdouble.comp_injective (i := fun n : ℕ => (n, n))
      (fun i j hij => congrArg Prod.fst hij)
    simpa only [Function.comp_def, le_refl, ↓reduceIte, Nat.sub_self,
      qPochhammer_zero, one_mul] using hd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n : ℕ => qPochhammer (a * q) q n)
      (tendsto_qPochhammer hq))
  have hα : Summable (fun n : ℕ => a ^ n * q ^ (n * n) * alpha n) := by
    refine Summable.of_norm_bounded (hdiag.norm.mul_right C) fun n => ?_
    calc ‖a ^ n * q ^ (n * n) * alpha n‖ =
        ‖a ^ n * q ^ (n * n) * alpha n / qPochhammer (a * q) q (n + n)‖ *
          ‖qPochhammer (a * q) q (n + n)‖ := by
            rw [← norm_mul, div_mul_cancel₀ _ (hden _)]
      _ ≤ ‖a ^ n * q ^ (n * n) * alpha n / qPochhammer (a * q) q (n + n)‖ * C :=
        mul_le_mul_of_nonneg_left (hC _ ⟨n + n, rfl⟩) (norm_nonneg _)
  have hrow (n : ℕ) : (∑' j : ℕ, if j ≤ n then
      a ^ n * q ^ (n * n) * alpha j /
        (qPochhammer q q (n - j) * qPochhammer (a * q) q (n + j)) else 0) =
      a ^ n * q ^ (n * n) * beta n := by
    rw [tsum_eq_sum (s := range (n + 1))]
    · rw [hpair n, mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [ite_eq_left hjn]
      ring
    · intro j hj
      have hjn : ¬j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [ite_eq_right hjn]
  have hβ : Summable (fun n : ℕ => a ^ n * q ^ (n * n) * beta n) :=
    hdouble.prod.congr hrow
  refine ⟨hα, hβ, ?_⟩
  have hα' : Summable (fun n : ℕ => q ^ (n * n) * a ^ n * alpha n) :=
    hα.congr fun n => by ring
  have hβ' : Summable (fun n : ℕ => q ^ (n * n) * a ^ n * beta n) :=
    hβ.congr fun n => by ring
  have heq := limiting_bailey_transform hq hpair hden hα' hβ'
  simpa only [mul_comm (q ^ (_ * _)) (a ^ _), div_eq_mul_inv,
    mul_comm _ ((qPochhammerInf (a * q) q)⁻¹)] using heq

end DLMF.QHypergeometric
