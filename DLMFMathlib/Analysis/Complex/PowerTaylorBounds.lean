/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# Taylor bounds for principal complex powers

The principal binomial kernel `(1 - z*t)^(-a)` has explicit iterated derivatives
where its base avoids the nonpositive real axis. On compact families of such segments,
Mathlib's vector-valued Taylor theorem gives a uniform bound by `t^N` for the remainder
of its first `N` binomial terms. The exponent is any complex number, and `N = 0` is included.

## Main results

* `Complex.iteratedDerivWithin_one_sub_mul_cpow`: derivatives along real parameters.
* `Complex.exists_pos_norm_one_sub_mul_cpow_sub_sum_le`: uniform compact Taylor bounds.
-/

public noncomputable section

open Complex Set Finset
open scoped Topology
namespace Complex
/-- The derivatives of the principal binomial kernel on a set avoiding its cut. -/
theorem iteratedDerivWithin_one_sub_mul_cpow (a z : ℂ) (k : ℕ) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hcut : ∀ t ∈ s, 1 - z * (t : ℂ) ∈ slitPlane)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDerivWithin k (fun u : ℝ => (1 - z * (u : ℂ)) ^ (-a)) s t =
      (ascPochhammer ℂ k).eval a * z ^ k * (1 - z * (t : ℂ)) ^ (-a - k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    rw [derivWithin_congr (fun u hu => ih hu) (ih ht)]
    have hd : HasDerivAt (fun u : ℂ => (1 - z * u) ^ (-a - k))
        ((-a - k) * (1 - z * (t : ℂ)) ^ (-a - k - 1) * (-z)) (t : ℂ) := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (t : ℂ)).const_mul z).const_sub 1).cpow_const
          (c := -a - k) (hcut t ht)
    rw [((hd.comp_ofReal).const_mul ((ascPochhammer ℂ k).eval a * z ^ k)).hasDerivWithinAt.derivWithin
      (hs t ht)]
    simp only [ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show -a - ((k : ℂ) + 1) = -a - k - 1 by ring]
    ring
/-- Binomial Taylor remainders are uniformly bounded along compact families of
segments which avoid the principal-power cut. -/
theorem exists_pos_norm_one_sub_mul_cpow_sub_sum_le (a : ℂ) (N : ℕ) {K : Set ℂ}
    (hK : IsCompact K)
    (hcut : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, 1 - z * (t : ℂ) ∈ slitPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - z * (t : ℂ)) ^ (-a) - ∑ k ∈ range N,
        (ascPochhammer ℂ k).eval a / (k.factorial : ℂ) * (z * (t : ℂ)) ^ k‖ ≤ C * t ^ N := by
  have hb (k : ℕ) : ∃ B : ℝ, ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ascPochhammer ℂ k).eval a * z ^ k *
        (1 - z * (t : ℂ)) ^ (-a - k)‖ ≤ B := by
    have hd : ContinuousOn (fun p : ℂ × ℝ => (ascPochhammer ℂ k).eval a * p.1 ^ k *
        (1 - p.1 * (p.2 : ℂ)) ^ (-a - k)) (K ×ˢ Icc (0 : ℝ) 1) := by
      intro p hp
      exact ((continuousAt_const.mul (continuousAt_fst.pow k)).mul
        ((continuousAt_const.sub (continuousAt_fst.mul
          (continuous_ofReal.continuousAt.comp continuousAt_snd))).cpow
            continuousAt_const (hcut p.1 hp.1 p.2 hp.2))).continuousWithinAt
    obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hd
    exact ⟨B, fun z hz t ht => hB (z, t) ⟨hz, ht⟩⟩
  cases N with
  | zero =>
    obtain ⟨B, hB⟩ := hb 0
    refine ⟨max B 0 + 1, by positivity, fun z hz t ht => ?_⟩
    simpa only [range_zero, sum_empty, sub_zero, pow_zero, mul_one,
      ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, sub_zero] using
      (hB z hz t ht).trans (by linarith [le_max_left B 0])
  | succ n =>
    obtain ⟨B, hB⟩ := hb (n + 1)
    refine ⟨(max B 0 + 1) / (n.factorial : ℝ), by positivity, fun z hz t ht => ?_⟩
    have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        ContDiffAt ℝ (n + 1) (fun v : ℝ => (1 - z * (v : ℂ)) ^ (-a)) u := by
      have ha : AnalyticAt ℂ (fun v : ℂ => (1 - z * v) ^ (-a)) (u : ℂ) :=
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
          (hcut z hz u hu)
      have hr := (ha.restrictScalars (𝕜 := ℝ)).comp
        (f := fun v : ℝ => (v : ℂ)) (ofRealCLM.analyticAt u)
      simpa only [Function.comp_def] using hr.contDiffAt
    have hTaylor := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1)
      (n := n) zero_le_one (fun u hu => (hf u hu).contDiffWithinAt) ht
      (C := max B 0 + 1) (fun u hu => by
        rw [iteratedDerivWithin_one_sub_mul_cpow a z (n + 1)
          (uniqueDiffOn_Icc zero_lt_one) (hcut z hz) hu]
        exact (hB z hz u hu).trans (by linarith [le_max_left B 0]))
    have hpoly : taylorWithinEval (fun v : ℝ => (1 - z * (v : ℂ)) ^ (-a)) n
        (Icc (0 : ℝ) 1) 0 t = ∑ k ∈ range (n + 1),
          (ascPochhammer ℂ k).eval a / (k.factorial : ℂ) * (z * (t : ℂ)) ^ k := by
      rw [taylor_within_apply]
      apply sum_congr rfl
      intro k _
      rw [iteratedDerivWithin_one_sub_mul_cpow a z k
        (uniqueDiffOn_Icc zero_lt_one) (hcut z hz) (by simp)]
      simp only [ofReal_zero, mul_zero, sub_zero, one_cpow, mul_one, sub_zero,
        Complex.real_smul, ofReal_mul, ofReal_inv, ofReal_natCast, ofReal_pow, mul_pow]
      ring
    rw [hpoly] at hTaylor
    simpa only [sub_zero, div_mul_eq_mul_div] using hTaylor
end Complex
