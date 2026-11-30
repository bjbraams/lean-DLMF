/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import DLMF.Hypergeometric.Basic.GaussCoefficients
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import Mathlib.Topology.Algebra.Polynomial
import DLMF.Hypergeometric.Solutions.Equation

/-!
# The inverse square-root quadratic transformation as a coherent germ

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
(8.25)–(8.26), p. 8-8. The germ at zero avoids choosing
incompatible square roots on the two sides. The finite form retains only
nonzero lower factors through the actual terminating degree.
The analytic germ combines DLMF 15.8.13 and 15.8.15 on a common neighborhood.
Its power factors use the explicit logarithm normalized at zero, so their principal
branches agree before applying the transformations. The finite identity follows
by clearing the rational argument, applying the analytic identity principle, and
extending in the lower parameter away from the finitely many retained poles.

## Main results

* `eventuallyEq_quadratic_inverse_sqrt`: The inverse quadratic identity on a full complex
  neighborhood of zero, with principal powers continued from the value one there
* `mul_ordinaryHypergeometric_eq_sum`: Clearing the rational quadratic argument leaves a finite
  polynomial sum
* `sum_eq_sum_of_regular`: Under regular lower parameters the cleared quadratic identity holds
  globally
* `generalizedHypergeometricTruncated_quadratic_inverse_sqrt`: The finite inverse quadratic identity
  after clearing its argument denominator
-/

public noncomputable section

open Complex Filter Set Finset Polynomial
open scoped Topology

namespace DLMF.Hypergeometric

/-- The inverse quadratic identity on a full complex neighborhood of zero, with
principal powers continued from the value one there.
Rao–Lakshminarayanan (8.25). -/
theorem eventuallyEq_quadratic_inverse_sqrt (a b : ℂ)
    (hC : ∀ k : ℕ, 2 * b ≠ -(k : ℂ))
    (hC' : ∀ k : ℕ, b + 1 / 2 ≠ -(k : ℂ)) :
    ∀ᶠ t : ℂ in 𝓝 0,
      ordinaryHypergeometric a b (2 * b) (-4 * t / (1 - t) ^ 2) =
        (1 - t) ^ (2 * a) *
          ordinaryHypergeometric a (a + 1 / 2 - b) (b + 1 / 2) (t ^ 2) := by
  let φ : ℂ → ℂ := fun t => -4 * t / (1 - t) ^ 2
  let ψ : ℂ → ℂ := fun t => 4 * t ^ 2 / (1 + t ^ 2) ^ 2
  let L : ℂ → ℂ := fun t => log (1 + t ^ 2) - 2 * log (1 - t)
  have hφ : ContinuousAt φ 0 :=
    (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
  have hψ : ContinuousAt ψ 0 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).div
      ((continuousAt_const.add (continuousAt_id.pow 2)).pow 2) (by norm_num)
  have hL : ContinuousAt L 0 := by
    exact ((continuousAt_const.add (continuousAt_id.pow 2)).clog (by simp)).sub
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).clog (by simp)))
  have hφ' : ∀ᶠ t in 𝓝 (0 : ℂ), ‖φ t‖ < 1 := by
    have ht := hφ.norm.tendsto.eventually (gt_mem_nhds (by norm_num : ‖φ 0‖ < 1))
    exact ht
  have hψ' : ∀ᶠ t in 𝓝 (0 : ℂ), ‖ψ t‖ < 1 :=
    hψ.norm.tendsto.eventually (gt_mem_nhds (by norm_num [ψ]))
  have hu : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t ^ 2‖ < 1 :=
    ((continuousAt_id.pow 2).norm.tendsto).eventually (gt_mem_nhds (by norm_num))
  have hx : ∀ᶠ t in 𝓝 (0 : ℂ), 1 - t ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (by norm_num)
  have hy : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ^ 2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2)).eventually_ne (by norm_num)
  have hLi : ∀ᶠ t in 𝓝 (0 : ℂ), -(Real.pi) < (L t).im ∧ (L t).im < Real.pi := by
    have hi : ContinuousAt (fun t => (L t).im) 0 :=
      continuous_im.continuousAt.comp hL
    have hzero : (L 0).im = 0 := by norm_num [L]
    have hneigh : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 ((L 0).im) := by
      rw [hzero]
      exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    exact hi.tendsto.eventually hneigh
  filter_upwards [hφ', hψ', hu, hx, hy, hLi] with t hφt hψt hut hxt hyt hLit
  have hden : 2 - φ t = 2 * (1 + t ^ 2) / (1 - t) ^ 2 := by
    dsimp only [φ]
    field_simp
    ring
  have harg : (φ t / (2 - φ t)) ^ 2 = ψ t := by
    rw [hden]
    dsimp only [φ, ψ]
    field_simp
    ring
  have he : exp (L t) = 1 - φ t / 2 := by
    dsimp only [L]
    rw [exp_sub, show (2 : ℂ) * log (1 - t) =
      ((2 : ℕ) : ℂ) * log (1 - t) by norm_num, exp_nat_mul, exp_log hyt, exp_log hxt]
    dsimp only [φ]
    field_simp
    ring
  have hphase : (1 - φ t / 2) ^ (-a) = (1 - t) ^ (2 * a) *
      (1 + t ^ 2) ^ (-a) := by
    rw [cpow_eq_exp_of_exp_eq he hLit.1 hLit.2.le,
      cpow_def_of_ne_zero hxt, cpow_def_of_ne_zero hyt, ← exp_add]
    congr 1
    dsimp only [L]
    ring
  have hc : ∀ k : ℕ, a - (a + 1 / 2 - b) + 1 ≠ -(k : ℂ) := by
    simpa only [show a - (a + 1 / 2 - b) + 1 = b + 1 / 2 by ring] using hC'
  have hd := quadratic_double_denominator (a := a) hC hC' hφt
  have hw := quadratic_well_poised_plus (a := a) (b := a + 1 / 2 - b) hc hut hψt
  rw [harg, hphase] at hd
  rw [show a - (a + 1 / 2 - b) + 1 = b + 1 / 2 by ring] at hw
  rw [hd, hw]
  ring

namespace QuadraticTermination

/-- Clearing the rational quadratic argument leaves a finite polynomial sum. -/
theorem mul_ordinaryHypergeometric_eq_sum (N : ℕ) (b : ℂ) {t : ℂ} (ht : t ≠ 1) :
    (1 - t) ^ (2 * N) * ordinaryHypergeometric (-(N : ℂ)) b (2 * b)
        (-4 * t / (1 - t) ^ 2) =
      ∑ k ∈ range (N + 1), gaussHypergeometricCoeff (-(N : ℂ)) b (2 * b) k *
        (-4 * t) ^ k * (1 - t) ^ (2 * (N - k)) := by
  rw [ordinaryHypergeometric_eq_sum_neg_nat, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hx : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hn : 2 * N = 2 * (N - k) + 2 * k := by omega
  rw [div_pow, ← pow_mul, hn, pow_add]
  field_simp [hx]

/-- Under regular lower parameters the cleared quadratic identity holds globally. -/
theorem sum_eq_sum_of_regular (N : ℕ) (b : ℂ)
    (hC : ∀ k : ℕ, 2 * b ≠ -(k : ℂ))
    (hC' : ∀ k : ℕ, b + 1 / 2 ≠ -(k : ℂ)) (t : ℂ) :
    (∑ k ∈ range (N + 1), gaussHypergeometricCoeff (-(N : ℂ)) b (2 * b) k *
      (-4 * t) ^ k * (1 - t) ^ (2 * (N - k))) =
      ∑ k ∈ range (N + 1), gaussHypergeometricCoeff (-(N : ℂ))
        (-(N : ℂ) + 1 / 2 - b) (b + 1 / 2) k * t ^ (2 * k) := by
  let F : ℂ → ℂ := fun z => ∑ k ∈ range (N + 1),
    gaussHypergeometricCoeff (-(N : ℂ)) b (2 * b) k *
      (-4 * z) ^ k * (1 - z) ^ (2 * (N - k))
  let G : ℂ → ℂ := fun z => ∑ k ∈ range (N + 1),
    gaussHypergeometricCoeff (-(N : ℂ)) (-(N : ℂ) + 1 / 2 - b) (b + 1 / 2) k * z ^ (2 * k)
  have hF : AnalyticOnNhd ℂ F univ := by intro z _; dsimp only [F]; fun_prop
  have hG : AnalyticOnNhd ℂ G univ := by intro z _; dsimp only [G]; fun_prop
  have he : F =ᶠ[𝓝 0] G := by
    filter_upwards [eventuallyEq_quadratic_inverse_sqrt (-(N : ℂ)) b hC hC',
      (continuousAt_id : ContinuousAt (fun z : ℂ => z) 0).eventually_ne
        (by norm_num : (0 : ℂ) ≠ 1)] with z hz hz1
    simp only [id_eq] at hz1
    dsimp only [F, G]
    rw [← mul_ordinaryHypergeometric_eq_sum N b hz1, hz]
    rw [show (2 : ℂ) * -(N : ℂ) = -((2 * N : ℕ) : ℂ) by push_cast; ring,
      cpow_neg, cpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _
        (sub_ne_zero.mpr hz1.symm)), one_mul, ordinaryHypergeometric_eq_sum_neg_nat]
    simp only [pow_mul]
  exact congrFun (hF.eq_of_eventuallyEq hG he) t
end QuadraticTermination

/-- The finite inverse quadratic identity after clearing its argument denominator.
Only the retained lower factors must be nonzero. The exclusion of `t=1` belongs
to the displayed rational argument, not to a branch of a power.
Rao–Lakshminarayanan (8.25)–(8.26). -/
theorem generalizedHypergeometricTruncated_quadratic_inverse_sqrt (N : ℕ) (b : ℂ)
    (hC : ∀ k ≤ N, pochhammer (2 * b) k * pochhammer (b + 1 / 2) k ≠ 0)
    {t : ℂ} (ht : t ≠ 1) :
    (1 - t) ^ (2 * N) * generalizedHypergeometricTruncated N {-(N : ℂ), b} {2 * b}
        (-4 * t / (1 - t) ^ 2) =
      generalizedHypergeometricTruncated N {-(N : ℂ), -(N : ℂ) + 1 / 2 - b}
        {b + 1 / 2} (t ^ 2) := by
  classical
  let F : ℂ → ℂ := fun w => ∑ k ∈ range (N + 1),
    gaussHypergeometricCoeff (-(N : ℂ)) w (2 * w) k *
      (-4 * t) ^ k * (1 - t) ^ (2 * (N - k))
  let G : ℂ → ℂ := fun w => ∑ k ∈ range (N + 1),
    gaussHypergeometricCoeff (-(N : ℂ)) (-(N : ℂ) + 1 / 2 - w) (w + 1 / 2) k * t ^ (2 * k)
  let S : Set ℂ := Set.range (fun k : ℕ => -(k : ℂ) / 2) ∪
    Set.range (fun k : ℕ => -(k : ℂ) - 1 / 2)
  have hS : S.Countable := (countable_range _).union (countable_range _)
  have hD : Dense Sᶜ := hS.dense_compl ℂ
  have he (w : ℂ) (hw : w ∈ Sᶜ) : F w = G w := by
    apply QuadraticTermination.sum_eq_sum_of_regular
    · intro k hk
      apply hw
      exact Or.inl ⟨k, by linear_combination -hk / 2⟩
    · intro k hk
      apply hw
      exact Or.inr ⟨k, by linear_combination -hk⟩
  have hF : ContinuousAt F b := by
    apply tendsto_finsetSum
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.mul _ continuousAt_const
    dsimp only [gaussHypergeometricCoeff]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (mul_ne_zero_iff.mp (hC k hkN)).1
        (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have hG : ContinuousAt G b := by
    apply tendsto_finsetSum
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    apply ContinuousAt.mul _ continuousAt_const
    dsimp only [gaussHypergeometricCoeff]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (mul_ne_zero_iff.mp (hC k hkN)).2
        (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have hFG : F b = G b := by
    have : NeBot (𝓝[Sᶜ] b) := mem_closure_iff_nhdsWithin_neBot.mp (hD b)
    have hev : F =ᶠ[𝓝[Sᶜ] b] G := by
      filter_upwards [self_mem_nhdsWithin] with w hw using he w hw
    exact tendsto_nhds_unique (hF.mono_left nhdsWithin_le_nhds)
      ((hG.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  rw [generalizedHypergeometricTruncated_neg_nat_pair_eq_ordinaryHypergeometric,
    generalizedHypergeometricTruncated_neg_nat_pair_eq_ordinaryHypergeometric,
    QuadraticTermination.mul_ordinaryHypergeometric_eq_sum N b ht,
    ordinaryHypergeometric_eq_sum_neg_nat]
  simpa only [F, G, pow_mul] using hFG

end DLMF.Hypergeometric
