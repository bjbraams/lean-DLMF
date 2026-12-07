/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic factors and binomial estimates for Darboux's method

Differentiating a product of an affine complex power and an analytic factor lowers
the power and preserves the analyticity of the remaining factor, even at the root.
The binomial expansion has an analytic remainder after taking out the first omitted
power. The binomial coefficients of fixed half-integer powers have power decay in
their index.
-/

public noncomputable section

open Set Filter Asymptotics
open scoped Topology Real NNReal ENNReal

namespace Complex

/-- Iterated derivatives of `(1 - z u)^a A(z)` keep the form `(1 - z u)^{a-k} A_k(z)`. -/
theorem exists_iteratedDeriv_affine_cpow_mul_analytic {u a : ℂ} {A : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U)
    (hA : AnalyticOnNhd ℂ A U) (k : ℕ) :
    ∃ Ak : ℂ → ℂ, AnalyticOnNhd ℂ Ak U ∧ ∀ z ∈ U, 1 - z * u ∈ slitPlane →
      iteratedDeriv k (fun z => (1 - z * u) ^ a * A z) z = (1 - z * u) ^ (a - k) * Ak z := by
  induction k with
  | zero => exact ⟨A, hA, fun z _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨Ak, hAk, heq⟩ := ih
    refine ⟨fun z => -u * (a - k) * Ak z + (1 - z * u) * deriv Ak z, ?_, fun z hz hslit => ?_⟩
    · intro z hz
      exact ((analyticAt_const.mul (hAk z hz)).add ((analyticAt_const.sub
        (analyticAt_id.mul analyticAt_const)).mul ((hAk.deriv) z hz)))
    have hev : iteratedDeriv k (fun z => (1 - z * u) ^ a * A z) =ᶠ[𝓝 z]
        fun z => (1 - z * u) ^ (a - k) * Ak z :=
      by
        have hslitE : ∀ᶠ w in 𝓝 z, 1 - w * u ∈ slitPlane :=
          (by fun_prop : Continuous fun w => 1 - w * u).continuousAt
            (isOpen_slitPlane.mem_nhds hslit)
        filter_upwards [hslitE, hU.mem_nhds hz] with w hw hwU
        exact heq w hwU hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1 : HasDerivAt (fun z => 1 - z * u) (-u) z := by
      simpa using ((hasDerivAt_id z).mul_const u).const_sub 1
    have h2 : HasDerivAt (fun z => (1 - z * u) ^ (a - k) * Ak z) _ z :=
      (h1.cpow_const (c := a - k) hslit).mul ((hAk z hz).differentiableAt.hasDerivAt)
    rw [h2.deriv]
    have hne : 1 - z * u ≠ 0 := slitPlane_ne_zero hslit
    have hsplit : (1 - z * u) ^ (a - k) = (1 - z * u) ^ (a - ↑(k + 1)) * (1 - z * u) := by
      have := cpow_add (a - ↑(k + 1)) 1 hne
      rw [cpow_one] at this
      rw [← this]
      congr 1; push_cast; ring
    rw [hsplit, show a - k - 1 = a - ↑(k + 1) by push_cast; ring]
    ring

/-- A unit-circle point different from one has real part strictly less than one. -/
theorem one_sub_re_pos_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    0 < (1 - z).re := by
  rw [sub_re, one_re, sub_pos]
  have h := z.re_le_norm.trans_eq hz
  refine lt_of_le_of_ne h ?_
  intro he
  have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [he, hz, abs_one])
  exact hne (Complex.ext he him)

/-- The binomial series remaining after removing its first `N` terms and factoring out
`w ^ N`. -/
def binomialSeriesTail (a : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑' s, Ring.choose a (s + N) * w ^ s

/-- The coefficient norms in the binomial tail are summable at each smaller radius. -/
private lemma summable_norm_binomialSeriesTail (a : ℂ) (N : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun s => ‖Ring.choose a (s + N)‖ * r ^ s := by
  let R : ℝ≥0 := ⟨r, hr0⟩
  have hp := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)
  have hR : (R : ℝ≥0∞) < 1 := by exact_mod_cast hr1
  have hmaj : Summable fun s => ‖Ring.choose a s‖ * r ^ s := by
    simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_norm,
      show (R : ℝ) = r from rfl] using
      (binomialSeries ℂ a).summable_norm_mul_pow (hR.trans_le hp.r_le)
  rcases hr0.eq_or_lt with h | h
  · subst h
    refine summable_of_ne_finset_zero (s := {0}) fun s hs => ?_
    rw [Finset.mem_singleton] at hs
    simp [hs]
  · have hs := ((summable_nat_add_iff N).mpr hmaj).mul_left (r ^ N)⁻¹
    have hrN : r ^ N ≠ 0 := pow_ne_zero _ h.ne'
    refine hs.congr fun s => ?_
    rw [pow_add]
    field_simp

/-- The factored tail is analytic throughout the unit disk. -/
theorem analyticOnNhd_binomialSeriesTail (a : ℂ) (N : ℕ) :
    AnalyticOnNhd ℂ (binomialSeriesTail a N) (Metric.ball 0 1) :=
  FormalMultilinearSeries.analyticOnNhd_tsum_mul_pow_of_summable_norm _
    fun _ hr0 hr1 => summable_norm_binomialSeriesTail a N hr0 hr1

/-- The first omitted power factors out of the binomial remainder. -/
theorem one_add_cpow_eq_sum_add_binomialSeriesTail (a : ℂ) (N : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 + w) ^ a = ∑ s ∈ Finset.range N, Ring.choose a s * w ^ s +
      w ^ N * binomialSeriesTail a N w := by
  have hb := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum
    (y := w) (by
      simp only [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hw)
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add] at hb
  rw [← hb.tsum_eq, ← hb.summable.sum_add_tsum_nat_add N, binomialSeriesTail, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun s => ?_
  ring

end Complex

namespace Asymptotics

/-- One step of the descending-factorial recurrence for generalized binomial coefficients. -/
private lemma choose_succ_real (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  have H := Ring.choose_smul_choose a (n := n + 1) (k := n) (by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul] at H
  simp only [Nat.add_sub_cancel_left, Ring.choose_one_right] at H
  exact (eq_div_iff (by positivity)).mpr
    (by simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using H)

/-- The square-root binomial coefficients have a squared inverse-degree bound. -/
private lemma sq_norm_choose_neg_half_le (n : ℕ) :
    ‖Ring.choose (-1 / 2 : ℝ) n‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_real, norm_div, norm_mul, div_pow, mul_pow]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Real.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity),
      Real.norm_of_nonpos (by linarith : -1 / 2 - (n : ℝ) ≤ 0)]
    calc
      _ ≤ ((1 / ((n : ℝ) + 1)) * (-(-1 / 2 - (n : ℝ))) ^ 2) / ((n : ℝ) + 1) ^ 2 := by gcongr
      _ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        field_simp
        nlinarith

/-- Each fixed half-integer power has binomial coefficients decaying with its power index. -/
theorem isBigO_choose_natCast_sub_half (s : ℕ) :
    (fun n : ℕ => Ring.choose ((s : ℝ) - 1 / 2) n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(s : ℝ) - 1 / 2) := by
  induction s with
  | zero =>
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [Nat.cast_zero, neg_zero, zero_sub, ← neg_div, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hn'.le _)).mp ?_
    calc
      _ ≤ 1 / ((n : ℝ) + 1) := sq_norm_choose_neg_half_le n
      _ ≤ 1 / (n : ℝ) := by gcongr; linarith
      _ = ((n : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
        norm_num [Real.rpow_neg_one]
  | succ s ih =>
    obtain ⟨C, hCpos, hC⟩ := ih.exists_pos
    let a : ℝ := s - 1 / 2
    refine IsBigO.of_bound (2 * ‖a + 1‖ * C) ?_
    filter_upwards [hC.bound, eventually_ge_atTop (2 * (s + 1)), eventually_gt_atTop (0 : ℕ)]
      with n h hn hn0
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hN : 2 * ((s : ℝ) + 1) ≤ n := by exact_mod_cast hn
    have ha_lt : a + 1 < (n : ℝ) := by dsimp [a]; linarith
    have hrec : Ring.choose (a + 1) n = (a + 1) / (a + 1 - n) * Ring.choose a n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      rw [Ring.choose_succ_succ, choose_succ_real a k]
      push_cast at ha_lt ⊢
      have hne : a - (k : ℝ) ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hdist : (n : ℝ) / 2 ≤ ‖a + 1 - n‖ := by
      rw [Real.norm_of_nonpos (sub_nonpos.mpr ha_lt.le)]
      dsimp [a]
      linarith
    have he : ((s + 1 : ℕ) : ℝ) - 1 / 2 = a + 1 := by dsimp [a]; push_cast; ring
    rw [he, hrec, norm_mul, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)]
    have h' : ‖Ring.choose a n‖ ≤ C * (n : ℝ) ^ (-(s : ℝ) - 1 / 2) := by
      simpa only [a, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] using h
    calc
      _ ≤ (‖a + 1‖ / ((n : ℝ) / 2)) * (C * (n : ℝ) ^ (-(s : ℝ) - 1 / 2)) := by gcongr
      _ = _ := by
        rw [show -((s + 1 : ℕ) : ℝ) - 1 / 2 = (-(s : ℝ) - 1 / 2) + (-1) by push_cast; ring,
          Real.rpow_add hn', Real.rpow_neg_one]
        ring

end Asymptotics
