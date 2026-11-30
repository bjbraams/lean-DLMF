/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elliptic.Basic.Integrals
import DLMF.EllipticIntegrals.Expansions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Series comparisons for the first complete elliptic integral

For real `0 < m < 1`, write `K(√m)` for `DLMF.Elliptic.Real.completeEllipticKOfParameter m`
and `L(m) = log 4 - log(1 - m)/2`. This module compares their power-series coefficients
using Mathlib's Wallis product recurrence and limit.

* `Real.strictAntiOn_completeEllipticKOfParameter_sub_log_div_sq` gives the monotonicity of
  `(K(√m) - (1 + (1 - m)/8)L(m))/m²`.
* `Real.strictMonoOn_completeEllipticKOfParameter_sub_log` gives the monotonicity of
  `K(√m) - (1 + (1 - m)/4)L(m)`.
* `Real.mul_completeEllipticKOfParameter_lt_mul_log` bounds `(8 + m)K(√m)` by `9.096 L(m)`.

These results support the logarithmic inequalities in DLMF 19.9.2 and 19.9.3.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.EllipticIntegrals

open DLMF.Hypergeometric (pochhammer)

/-- The coefficient of `m^n` in `K(√m)`, expressed by the Wallis product. -/
private def completeEllipticKCoefficient (n : ℕ) : ℝ :=
  (π / 2) / (Real.Wallis.W n * (2 * (n : ℝ) + 1))

/-- The complete first-kind coefficients are positive. -/
private lemma completeEllipticKCoefficient_pos (n : ℕ) : 0 < completeEllipticKCoefficient n := by
  unfold completeEllipticKCoefficient
  exact div_pos Real.pi_div_two_pos (mul_pos (Real.Wallis.W_pos n) (by positivity))

/-- The ratio of successive coefficients of the first-kind complete integral. -/
private lemma completeEllipticKCoefficient_succ (n : ℕ) :
    completeEllipticKCoefficient (n + 1) =
      completeEllipticKCoefficient n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) ^ 2 := by
  simp only [completeEllipticKCoefficient, Real.Wallis.W_succ, Nat.cast_succ]
  have hW := (Real.Wallis.W_pos n).ne'
  have h1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have h3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have h3' : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 1 := by positivity
  field_simp [hW, h1.ne', h2.ne', h3.ne', h3'.ne']
  ring

/-- The Wallis expression equals the Pochhammer coefficient of DLMF 19.5.1. -/
private lemma ofReal_completeEllipticKCoefficient (n : ℕ) :
    (completeEllipticKCoefficient n : ℂ) = (π / 2 : ℂ) *
      (pochhammer (1 / 2) n * pochhammer (1 / 2) n / (Nat.factorial n * Nat.factorial n : ℂ)) := by
  induction n with
  | zero => simp [completeEllipticKCoefficient, Real.Wallis.W, DLMF.Hypergeometric.pochhammer_zero]
  | succ n ih =>
    rw [completeEllipticKCoefficient_succ, ofReal_mul, ih, DLMF.Hypergeometric.pochhammer_succ]
    simp only [Nat.factorial_succ, ofReal_pow, ofReal_div, ofReal_add, ofReal_mul, ofReal_one,
      ofReal_ofNat, ofReal_natCast, Nat.cast_mul, Nat.cast_succ]
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    have hn2 : (2 : ℂ) * (n : ℂ) + 2 ≠ 0 := by
      rw [show (2 : ℂ) * (n : ℂ) + 2 = 2 * ((n : ℂ) + 1) by ring]
      exact mul_ne_zero two_ne_zero hn
    have hfn : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp [hn, hn2, hfn]
    ring

/-- The first-kind complete integral has its Wallis-coefficient power series for `0 ≤ m < 1`. -/
private lemma hasSum_completeEllipticKCoefficient {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    HasSum (fun n => completeEllipticKCoefficient n * m ^ n)
      (DLMF.Elliptic.Real.completeEllipticKOfParameter m) := by
  have hnorm : ‖((√m : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hm0 hm1
  have hm : ((√m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by exact_mod_cast Real.sq_sqrt hm0
  have H := (completeEllipticK_hasSum hnorm).1
  rw [completeEllipticK_eq_ofReal hm hm1.le] at H
  apply Complex.hasSum_ofReal.mp
  simpa only [ofReal_mul, ofReal_pow, ofReal_completeEllipticKCoefficient, pow_mul, hm] using H

/-- Coefficients of `log 4 - log(1-m)/2`. -/
private def completeEllipticKLogSeries : ℕ → ℝ
  | 0 => Real.log 4
  | n + 1 => 1 / (2 * ((n : ℝ) + 1))

/-- Coefficients of `(1 + w - wm)(log 4 - log(1-m)/2)`. -/
private def completeEllipticKLogCoefficient (w : ℝ) : ℕ → ℝ
  | 0 => (1 + w) * Real.log 4
  | n + 1 => (1 + w) * completeEllipticKLogSeries (n + 1) - w * completeEllipticKLogSeries n

/-- The logarithmic comparison function has its coefficient expansion on the unit disk. -/
private lemma hasSum_completeEllipticKLogCoefficient (w : ℝ) {m : ℝ} (hm : |m| < 1) :
    HasSum (fun n => completeEllipticKLogCoefficient w n * m ^ n)
      ((1 + w - w * m) * (Real.log 4 - Real.log (1 - m) / 2)) := by
  let L := Real.log 4 - Real.log (1 - m) / 2
  let shifted : ℕ → ℝ
    | 0 => 0
    | n + 1 => completeEllipticKLogSeries n * m ^ (n + 1)
  have hlog : HasSum (fun n => completeEllipticKLogSeries n * m ^ n) L := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, completeEllipticKLogSeries, pow_zero, mul_one]
    convert (Real.hasSum_pow_div_log_of_abs_lt_one hm).mul_left (1 / 2) using 1
    · funext n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hn.ne']
    · dsimp only [L]
      ring
  have hshift : HasSum shifted (m * L) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, shifted, sub_zero]
    convert hlog.mul_left m using 1
    funext n
    rw [pow_succ]
    ring
  convert (hlog.mul_left (1 + w)).sub (hshift.mul_left w) using 1
  · funext n
    cases n <;> simp only [completeEllipticKLogCoefficient, completeEllipticKLogSeries, shifted]
    all_goals ring
  · dsimp only [L]
    ring

/-- The first five complete first-kind coefficients, obtained from the Wallis recurrence. -/
private lemma completeEllipticKCoefficient_initial :
    completeEllipticKCoefficient 0 = π / 2 ∧
    completeEllipticKCoefficient 1 = π / 8 ∧
    completeEllipticKCoefficient 2 = 9 * π / 128 ∧
    completeEllipticKCoefficient 3 = 25 * π / 512 ∧
    completeEllipticKCoefficient 4 = 1225 * π / 32768 := by
  have h0 : completeEllipticKCoefficient 0 = π / 2 := by
    simp [completeEllipticKCoefficient, Real.Wallis.W]
  have h1 : completeEllipticKCoefficient 1 = π / 8 := by
    rw [completeEllipticKCoefficient_succ 0, h0]
    norm_num
    ring
  have h2 : completeEllipticKCoefficient 2 = 9 * π / 128 := by
    rw [completeEllipticKCoefficient_succ 1, h1]
    norm_num
    ring
  have h3 : completeEllipticKCoefficient 3 = 25 * π / 512 := by
    rw [completeEllipticKCoefficient_succ 2, h2]
    norm_num
    ring
  have h4 : completeEllipticKCoefficient 4 = 1225 * π / 32768 := by
    rw [completeEllipticKCoefficient_succ 3, h3]
    norm_num
    ring
  exact ⟨h0, h1, h2, h3, h4⟩

/-- The logarithmic comparison coefficient away from its first two terms. -/
private lemma completeEllipticKLogCoefficient_of_two_le (w : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    completeEllipticKLogCoefficient w n =
      (1 + w) / (2 * (n : ℝ)) - w / (2 * ((n : ℝ) - 1)) := by
  rcases n with _ | _ | n
  · omega
  · omega
  · simp only [completeEllipticKLogCoefficient, completeEllipticKLogSeries, Nat.cast_succ,
      add_sub_cancel_right, mul_one_div]

/-- Positivity of the logarithmic comparison coefficients past the linear term. -/
private lemma completeEllipticKLogCoefficient_pos {w : ℝ} (hw : w < 1) {n : ℕ} (hn : 2 ≤ n) :
    0 < completeEllipticKLogCoefficient w n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [completeEllipticKLogCoefficient_of_two_le w hn]
  rw [show (1 + w) / (2 * (n : ℝ)) - w / (2 * ((n : ℝ) - 1)) =
      ((n : ℝ) - 1 - w) / (2 * n * ((n : ℝ) - 1)) by field_simp; ring]
  exact div_pos (by linarith) (by positivity)

/-- The higher logarithmic comparison coefficients relative to the Wallis recurrence. -/
private lemma completeEllipticKLogCoefficient_succ_sub (w : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    completeEllipticKLogCoefficient w (n + 1) -
      ((2 * (n : ℝ) + 1) / (2 * n + 2)) ^ 2 * completeEllipticKLogCoefficient w n =
        (4 * n * w - n + 5 * w + 1) / (8 * n * ((n : ℝ) - 1) * ((n : ℝ) + 1) ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  rw [completeEllipticKLogCoefficient_of_two_le w (by omega : 2 ≤ n + 1),
    completeEllipticKLogCoefficient_of_two_le w hn]
  simp only [Nat.cast_succ, add_sub_cancel_right]
  field_simp [h0.ne', h1.ne', h2.ne', h3.ne']
  ring

/-- The Wallis coefficients rescaled by `2n + 1` tend to one. -/
private lemma tendsto_two_mul_add_one_mul_completeEllipticKCoefficient :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * completeEllipticKCoefficient n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := π / 2)).div Real.Wallis.tendsto_W_nhds_pi_div_two
    Real.pi_div_two_pos.ne'
  rw [div_self Real.pi_div_two_pos.ne'] at h
  refine h.congr fun n => ?_
  have hW := (Real.Wallis.W_pos n).ne'
  have h0 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  simp only [completeEllipticKCoefficient, Pi.div_apply]
  field_simp [hW, h0.ne']

/-- The ratio of integral and logarithmic comparison coefficients tends to one. -/
private lemma tendsto_completeEllipticKCoefficient_div_logCoefficient (w : ℝ) :
    Tendsto (fun n : ℕ => completeEllipticKCoefficient n / completeEllipticKLogCoefficient w n)
      atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hN
  have h1 := (tendsto_const_nhds (x := 1 + w)).div_atTop (hN.const_mul_atTop two_pos)
  have h2 := (tendsto_const_nhds (x := 3 * w)).div_atTop (hN'.const_mul_atTop two_pos)
  have hL : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * completeEllipticKLogCoefficient w n)
      atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).sub h2
    simp only [add_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ) < n := by linarith
    have h1' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    simp only [completeEllipticKLogCoefficient_of_two_le w hn]
    field_simp [h0.ne', h1'.ne']
    ring
  have h := tendsto_two_mul_add_one_mul_completeEllipticKCoefficient.div hL one_ne_zero
  rw [div_one] at h
  refine h.congr fun n => ?_
  have hn : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  simp only [Pi.div_apply, mul_div_mul_left _ _ hn.ne']

/-- Beyond the quadratic term, the lower logarithmic comparison has larger coefficients. -/
private lemma completeEllipticKCoefficient_le_logCoefficient_eighth {n : ℕ} (hn : 3 ≤ n) :
    completeEllipticKCoefficient n ≤ completeEllipticKLogCoefficient (1 / 8) n := by
  rcases eq_or_lt_of_le hn with rfl | hn'
  · rw [completeEllipticKCoefficient_initial.2.2.2.1,
      completeEllipticKLogCoefficient_of_two_le _ (by decide : 2 ≤ (3 : ℕ))]
    norm_num
    linarith [Real.pi_lt_d2]
  · let f (j : ℕ) := completeEllipticKCoefficient (j + 4) /
      completeEllipticKLogCoefficient (1 / 8) (j + 4)
    have hm : Monotone f := by
      apply monotone_nat_of_le_succ
      intro j
      let k := j + 4
      have hk : 4 ≤ k := by omega
      have hK : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have h := completeEllipticKLogCoefficient_succ_sub (1 / 8) (n := k) (by omega)
      have hden : (0 : ℝ) < 8 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by
        have : 0 < (k : ℝ) - 1 := by linarith
        have : 0 < (k : ℝ) := by linarith
        positivity
      have hd : completeEllipticKLogCoefficient (1 / 8) (k + 1) ≤
          ((2 * (k : ℝ) + 1) / (2 * k + 2)) ^ 2 * completeEllipticKLogCoefficient (1 / 8) k := by
        apply sub_nonpos.mp
        rw [h]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      have hb := completeEllipticKLogCoefficient_pos (by norm_num : (1 / 8 : ℝ) < 1)
        (n := k) (by omega)
      have hb' := completeEllipticKLogCoefficient_pos (by norm_num : (1 / 8 : ℝ) < 1)
        (n := k + 1) (by omega)
      have H := mul_le_mul_of_nonneg_left hd (completeEllipticKCoefficient_pos k).le
      rw [← mul_assoc, ← completeEllipticKCoefficient_succ] at H
      exact (div_le_div_iff₀ hb hb').2 H
    have hlim : Tendsto f atTop (𝓝 1) :=
      (tendsto_completeEllipticKCoefficient_div_logCoefficient (1 / 8)).comp
        (tendsto_add_atTop_nat 4)
    have hn4 : 4 ≤ n := hn'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn4
    have hb := completeEllipticKLogCoefficient_pos (by norm_num : (1 / 8 : ℝ) < 1)
      (n := j + 4) (by omega)
    have H := (div_le_one hb).1 (hm.ge_of_tendsto hlim j)
    simpa only [Nat.add_comm] using H

/-- Beyond the linear term, the upper logarithmic comparison has smaller coefficients. -/
private lemma logCoefficient_quarter_le_completeEllipticKCoefficient {n : ℕ} (hn : 2 ≤ n) :
    completeEllipticKLogCoefficient (1 / 4) n ≤ completeEllipticKCoefficient n := by
  let f (j : ℕ) := completeEllipticKCoefficient (j + 2) /
    completeEllipticKLogCoefficient (1 / 4) (j + 2)
  have hm : Antitone f := by
    apply antitone_nat_of_succ_le
    intro j
    let k := j + 2
    have hk : 2 ≤ k := by omega
    have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h := completeEllipticKLogCoefficient_succ_sub (1 / 4) hk
    have hden : (0 : ℝ) < 8 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by
      have : 0 < (k : ℝ) - 1 := by linarith
      have : 0 < (k : ℝ) := by linarith
      positivity
    have hd : ((2 * (k : ℝ) + 1) / (2 * k + 2)) ^ 2 * completeEllipticKLogCoefficient (1 / 4) k ≤
        completeEllipticKLogCoefficient (1 / 4) (k + 1) := by
      apply sub_nonneg.mp
      rw [h]
      exact div_nonneg (by linarith) hden.le
    have hb := completeEllipticKLogCoefficient_pos (by norm_num : (1 / 4 : ℝ) < 1) hk
    have hb' := completeEllipticKLogCoefficient_pos (by norm_num : (1 / 4 : ℝ) < 1)
      (n := k + 1) (by omega)
    have H := mul_le_mul_of_nonneg_left hd (completeEllipticKCoefficient_pos k).le
    rw [← mul_assoc, ← completeEllipticKCoefficient_succ] at H
    exact (div_le_div_iff₀ hb' hb).2 H
  have hlim : Tendsto f atTop (𝓝 1) :=
    (tendsto_completeEllipticKCoefficient_div_logCoefficient (1 / 4)).comp (tendsto_add_atTop_nat 2)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb := completeEllipticKLogCoefficient_pos (by norm_num : (1 / 4 : ℝ) < 1)
    (n := j + 2) (by omega)
  have H := (le_div_iff₀ hb).1 (hm.le_of_tendsto hlim j)
  simpa only [one_mul, Nat.add_comm] using H

/-- The difference between the complete first-kind integral and its logarithmic comparison. -/
private def completeEllipticKLogDifference (w m : ℝ) : ℝ :=
  DLMF.Elliptic.Real.completeEllipticKOfParameter m -
    (1 + (1 - m) * w) * (Real.log 4 - Real.log (1 - m) / 2)

/-- The first-kind logarithmic difference as a series of coefficient differences. -/
private lemma hasSum_completeEllipticKLogDifference (w : ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    HasSum (fun n => (completeEllipticKCoefficient n - completeEllipticKLogCoefficient w n) * m ^ n)
      (completeEllipticKLogDifference w m) := by
  have hlog := hasSum_completeEllipticKLogCoefficient w (by rwa [abs_of_nonneg hm0])
  convert (hasSum_completeEllipticKCoefficient hm0 hm1).sub hlog using 1
  · funext n
    ring
  · dsimp only [completeEllipticKLogDifference]
    ring

/-- Dividing the first-kind difference from the logarithmic coefficient `1/8` by `m²` gives a
strictly decreasing function on `0 < m < 1`. -/
theorem Real.strictAntiOn_completeEllipticKOfParameter_sub_log_div_sq :
    StrictAntiOn (fun m : ℝ => (DLMF.Elliptic.Real.completeEllipticKOfParameter m -
      (1 + (1 - m) / 8) * (Real.log 4 - Real.log (1 - m) / 2)) / m ^ 2) (Ioo 0 1) := by
  let c (n : ℕ) := completeEllipticKCoefficient n - completeEllipticKLogCoefficient (1 / 8) n
  have hc0 : 0 < c 0 := by
    simp only [c, completeEllipticKCoefficient_initial.1, completeEllipticKLogCoefficient,
      Real.log_four_eq]
    linarith [Real.pi_gt_d2, Real.log_two_lt_d9]
  have hc1 : 0 ≤ c 1 := by
    simp only [c, completeEllipticKCoefficient_initial.2.1, completeEllipticKLogCoefficient,
      completeEllipticKLogSeries, Nat.cast_zero, zero_add, Real.log_four_eq]
    linarith [Real.pi_gt_d2, Real.log_two_gt_d9]
  intro x hx y hy hxy
  have Hx := (hasSum_completeEllipticKLogDifference (1 / 8) hx.1.le hx.2).div_const (x ^ 2)
  have Hy := (hasSum_completeEllipticKLogDifference (1 / 8) hy.1.le hy.2).div_const (y ^ 2)
  have hxy2 : x ^ 2 < y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (add_pos hx.1 hy.1)]
  have hstrict : c 0 * y ^ 0 / y ^ 2 < c 0 * x ^ 0 / x ^ 2 := by
    simp only [pow_zero, mul_one]
    exact div_lt_div_of_pos_left hc0 (sq_pos_of_pos hx.1) hxy2
  have hpow {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n) :
      c n * t ^ n / t ^ 2 = c n * t ^ (n - 2) := by
    rw [← Nat.sub_add_cancel hn, pow_add]
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]
  have hMono (n : ℕ) : c n * y ^ n / y ^ 2 ≤ c n * x ^ n / x ^ 2 := by
    by_cases hn0 : n = 0
    · subst n
      exact hstrict.le
    by_cases hn1 : n = 1
    · subst n
      have hcancel (t : ℝ) (ht : 0 < t) : c 1 * t ^ 1 / t ^ 2 = c 1 / t := by
        field_simp [ht.ne']
      rw [hcancel y hy.1, hcancel x hx.1]
      exact div_le_div_of_nonneg_left hc1 hx.1 hxy.le
    have hn2 : 2 ≤ n := by omega
    rw [hpow hy.1 hn2, hpow hx.1 hn2]
    rcases eq_or_lt_of_le hn2 with hn | hn
    · have : n - 2 = 0 := by omega
      simp only [this, pow_zero, mul_one]
      exact le_rfl
    · have hc : c n ≤ 0 := sub_nonpos.mpr
        (completeEllipticKCoefficient_le_logCoefficient_eighth (by omega))
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1.le hxy.le _) hc
  have H := Summable.tsum_lt_tsum hMono hstrict Hy.summable Hx.summable
  rw [Hy.tsum_eq, Hx.tsum_eq] at H
  simpa only [completeEllipticKLogDifference, div_eq_mul_inv, one_mul] using H

/-- The first-kind difference from the logarithmic comparison with coefficient `1/4` is
strictly increasing on `0 < m < 1`. -/
theorem Real.strictMonoOn_completeEllipticKOfParameter_sub_log :
    StrictMonoOn (fun m : ℝ => DLMF.Elliptic.Real.completeEllipticKOfParameter m -
      (1 + (1 - m) / 4) * (Real.log 4 - Real.log (1 - m) / 2)) (Ioo 0 1) := by
  let c (n : ℕ) := completeEllipticKCoefficient n - completeEllipticKLogCoefficient (1 / 4) n
  have hc1 : 0 < c 1 := by
    simp only [c, completeEllipticKCoefficient_initial.2.1, completeEllipticKLogCoefficient,
      completeEllipticKLogSeries, Nat.cast_zero, zero_add, Real.log_four_eq]
    linarith [Real.pi_gt_d2, Real.log_two_gt_d9]
  intro x hx y hy hxy
  have Hx := hasSum_completeEllipticKLogDifference (1 / 4) hx.1.le hx.2
  have Hy := hasSum_completeEllipticKLogDifference (1 / 4) hy.1.le hy.2
  have hstrict : c 1 * x ^ 1 < c 1 * y ^ 1 := by
    simp only [pow_one]
    exact mul_lt_mul_of_pos_left hxy hc1
  have hMono (n : ℕ) : c n * x ^ n ≤ c n * y ^ n := by
    rcases n with _ | _ | n
    · rw [pow_zero, pow_zero]
    · exact hstrict.le
    · have hc : 0 ≤ c (n + 1 + 1) := sub_nonneg.mpr
        (logCoefficient_quarter_le_completeEllipticKCoefficient (by omega))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le _) hc
  have H := Summable.tsum_lt_tsum hMono hstrict Hx.summable Hy.summable
  rw [Hx.tsum_eq, Hy.tsum_eq] at H
  simpa only [completeEllipticKLogDifference, div_eq_mul_inv, one_mul] using H

/-- An upper bound for the Wallis coefficient adapted to the factor `8 + m`. -/
private def completeEllipticKPairBound (n : ℕ) : ℝ :=
  9 * (2 * (n : ℝ) - 1) ^ 2 /
    (2 * (n : ℝ) * (8 * (2 * (n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) ^ 2))

/-- The pair bound is positive past its first two terms. -/
private lemma completeEllipticKPairBound_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < completeEllipticKPairBound n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < n := by linarith
  have : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  simp only [completeEllipticKPairBound]
  positivity

/-- The pair bound grows relatively more slowly than the Wallis coefficients. -/
private lemma completeEllipticKPairBound_succ_le {n : ℕ} (hn : 2 ≤ n) :
    completeEllipticKPairBound (n + 1) ≤
      ((2 * (n : ℝ) + 1) / (2 * n + 2)) ^ 2 * completeEllipticKPairBound n := by
  let d (x : ℝ) := 8 * (2 * x - 1) ^ 2 + 4 * x ^ 2
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hd0 : 0 < d n := by dsimp only [d]; positivity
  have hd1 : 0 < d ((n : ℝ) + 1) := by dsimp only [d]; positivity
  have h : completeEllipticKPairBound (n + 1) -
      ((2 * (n : ℝ) + 1) / (2 * n + 2)) ^ 2 * completeEllipticKPairBound n =
        -(9 * (2 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) * ((n : ℝ) - 2) + 3)) /
          (2 * (n : ℝ) * ((n : ℝ) + 1) ^ 2 * d n * d ((n : ℝ) + 1)) := by
    simp only [completeEllipticKPairBound, Nat.cast_succ]
    dsimp only [d] at hd0 hd1 ⊢
    field_simp [hn0.ne', hn1.ne', h2.ne', hd0.ne', hd1.ne']
    ring
  apply sub_nonpos.mp
  rw [h]
  have hnr : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

/-- The pair bound has the same first-order coefficient asymptotics as the Wallis expression. -/
private lemma tendsto_completeEllipticKCoefficient_div_pairBound :
    Tendsto (fun n : ℕ => completeEllipticKCoefficient n / completeEllipticKPairBound n)
      atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ha := (tendsto_const_nhds (x := (2 : ℝ))).add hi
  have hb := ((tendsto_const_nhds (x := (2 : ℝ))).sub hi).pow 2
  have h := ((ha.mul hb).const_mul 9).div
    (((hb.const_mul 8).add_const 4).const_mul 2) (by norm_num)
  norm_num at h
  have hB : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * completeEllipticKPairBound n)
      atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hd0 : (0 : ℝ) < 8 * (2 * (n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) ^ 2 := by positivity
    have hd1 : (0 : ℝ) < 8 * (2 - (n : ℝ)⁻¹) ^ 2 + 4 := by positivity
    simp only [Pi.div_apply, completeEllipticKPairBound]
    field_simp [hn0.ne', hd0.ne', hd1.ne']
  have H := tendsto_two_mul_add_one_mul_completeEllipticKCoefficient.div hB one_ne_zero
  rw [div_one] at H
  refine H.congr fun n => ?_
  have hp : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  simp only [Pi.div_apply, mul_div_mul_left _ _ hp.ne']

/-- Wallis coefficients lie below the pair bound for `n ≥ 2`. -/
private lemma completeEllipticKCoefficient_le_pairBound {n : ℕ} (hn : 2 ≤ n) :
    completeEllipticKCoefficient n ≤ completeEllipticKPairBound n := by
  let f (j : ℕ) := completeEllipticKCoefficient (j + 2) / completeEllipticKPairBound (j + 2)
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro j
    let k := j + 2
    have hk : 2 ≤ k := by omega
    have h := completeEllipticKPairBound_succ_le hk
    have hb := completeEllipticKPairBound_pos hk
    have hb' := completeEllipticKPairBound_pos (by omega : 2 ≤ k + 1)
    have H := mul_le_mul_of_nonneg_left h (completeEllipticKCoefficient_pos k).le
    rw [← mul_assoc, ← completeEllipticKCoefficient_succ] at H
    exact (div_le_div_iff₀ hb hb').2 H
  have hlim : Tendsto f atTop (𝓝 1) :=
    tendsto_completeEllipticKCoefficient_div_pairBound.comp (tendsto_add_atTop_nat 2)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb := completeEllipticKPairBound_pos (by omega : 2 ≤ j + 2)
  have H := (div_le_one hb).1 (hm.ge_of_tendsto hlim j)
  simpa only [Nat.add_comm] using H

/-- The coefficients of `(8 + m)K(√m)` past the linear term are at most `9/(2n)`. -/
private lemma completeEllipticKCoefficient_pair_le {n : ℕ} (hn : 2 ≤ n) :
    8 * completeEllipticKCoefficient n + completeEllipticKCoefficient (n - 1) ≤
      9 / (2 * (n : ℝ)) := by
  let r := 2 * (n : ℝ) - 1
  let t := 4 * (n : ℝ) ^ 2 / r ^ 2
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have he : completeEllipticKCoefficient (n - 1) = completeEllipticKCoefficient n * t := by
    have h := completeEllipticKCoefficient_succ (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at h
    rw [show 2 * ((n : ℝ) - 1) + 1 = r by dsimp only [r]; ring,
      show 2 * ((n : ℝ) - 1) + 2 = 2 * n by ring] at h
    rw [h]
    dsimp only [t]
    field_simp [hn0.ne', hr0.ne']
    ring
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  calc
    _ = (8 + t) * completeEllipticKCoefficient n := by rw [he]; ring
    _ ≤ (8 + t) * completeEllipticKPairBound n :=
      mul_le_mul_of_nonneg_left (completeEllipticKCoefficient_le_pairBound hn) (by positivity)
    _ = _ := by
      have hd : 0 < 8 * r ^ 2 + 4 * (n : ℝ) ^ 2 := by positivity
      have hnum : (8 + t) * r ^ 2 = 8 * r ^ 2 + 4 * (n : ℝ) ^ 2 := by
        dsimp only [t]
        field_simp [hr0.ne']
      rw [show completeEllipticKPairBound n = 9 * r ^ 2 /
          (2 * (n : ℝ) * (8 * r ^ 2 + 4 * (n : ℝ) ^ 2)) from rfl,
        ← mul_div_assoc, show (8 + t) * (9 * r ^ 2) = 9 * ((8 + t) * r ^ 2) by ring, hnum]
      field_simp [hn0.ne', hd.ne']

/-- The coefficient comparison with the rational ceiling `9.096` for `(8 + m)K(√m)/L(m)`. -/
theorem Real.mul_completeEllipticKOfParameter_lt_mul_log {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (8 + m) * DLMF.Elliptic.Real.completeEllipticKOfParameter m <
      9.096 * (Real.log 4 - Real.log (1 - m) / 2) := by
  let L := Real.log 4 - Real.log (1 - m) / 2
  let K := DLMF.Elliptic.Real.completeEllipticKOfParameter m
  let s : ℕ → ℝ
    | 0 => 0
    | n + 1 => completeEllipticKCoefficient n
  let c (n : ℕ) := 9.096 * completeEllipticKLogSeries n - (8 * completeEllipticKCoefficient n + s n)
  have hmAbs : |m| < 1 := by rwa [abs_of_pos hm0]
  have hL : HasSum (fun n => completeEllipticKLogSeries n * m ^ n) L := by
    have he (n : ℕ) : completeEllipticKLogCoefficient 0 n = completeEllipticKLogSeries n := by
      cases n <;> simp only [completeEllipticKLogCoefficient, add_zero, one_mul, zero_mul, sub_zero]
      rfl
    simpa only [he, add_zero, zero_mul, sub_zero, one_mul] using
      hasSum_completeEllipticKLogCoefficient 0 hmAbs
  have hK : HasSum (fun n => completeEllipticKCoefficient n * m ^ n) K :=
    hasSum_completeEllipticKCoefficient hm0.le hm1
  have hShift : HasSum (fun n => s n * m ^ n) (m * K) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, s, pow_zero, zero_mul, sub_zero]
    convert hK.mul_left m using 1
    funext n
    rw [pow_succ]
    ring
  have H : HasSum (fun n => c n * m ^ n) (9.096 * L - (8 + m) * K) := by
    convert (hL.mul_left 9.096).sub ((hK.mul_left 8).add hShift) using 1
    · funext n
      dsimp only [c]
      ring
    · ring
  have hc (n : ℕ) (hn : 2 ≤ n) : 0 ≤ c n := by
    have he : s n = completeEllipticKCoefficient (n - 1) := by
      cases n
      · omega
      · rfl
    have hl : completeEllipticKLogSeries n = 1 / (2 * (n : ℝ)) := by
      cases n
      · omega
      · simp only [completeEllipticKLogSeries, Nat.cast_succ]
    dsimp only [c]
    rw [he, hl]
    have hj := completeEllipticKCoefficient_pair_le hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h := div_le_div_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 9.096)
      (show 0 ≤ 2 * (n : ℝ) by positivity)
    rw [mul_one_div]
    exact sub_nonneg.mpr (hj.trans h)
  obtain ⟨h0, h1, h2, h3, h4⟩ := completeEllipticKCoefficient_initial
  have hc0 : (0.04336 : ℝ) ≤ c 0 := by
    simp only [c, h0, s, completeEllipticKLogSeries, add_zero, Real.log_four_eq]
    linarith [Real.log_two_gt_d9, Real.pi_lt_d6]
  have hc1 : (-0.16439 : ℝ) ≤ c 1 := by
    norm_num [c, h1, h0, s, completeEllipticKLogSeries]
    linarith [Real.pi_lt_d6]
  have hc2 : (0.11415 : ℝ) ≤ c 2 := by
    norm_num [c, h2, h1, s, completeEllipticKLogSeries]
    linarith [Real.pi_lt_d6]
  have hc3 : (0.06792 : ℝ) ≤ c 3 := by
    norm_num [c, h3, h2, s, completeEllipticKLogSeries]
    linarith [Real.pi_lt_d6]
  have hc4 : (0.04403 : ℝ) ≤ c 4 := by
    norm_num [c, h4, h3, s, completeEllipticKLogSeries]
    linarith [Real.pi_lt_d6]
  have hpoly : 0 < 0.04336 - 0.16439 * m + 0.11415 * m ^ 2 + 0.06792 * m ^ 3 + 0.04403 * m ^ 4 := by
    have h₃ : 0 ≤ (m - 23 / 50) ^ 2 * (m + 2 * (23 / 50)) := by positivity
    have h₄ : 0 ≤ (m - 23 / 50) ^ 2 * (m ^ 2 + 2 * (23 / 50) * m + 3 * (23 / 50) ^ 2) := by
      positivity
    nlinarith only [h₃, h₄, sq_nonneg (m - 108470383 / 237812500)]
  have hpartial : 0 < ∑ n ∈ Finset.range 5, c n * m ^ n := by
    have h1' := mul_le_mul_of_nonneg_right hc1 hm0.le
    have h2' := mul_le_mul_of_nonneg_right hc2 (pow_nonneg hm0.le 2)
    have h3' := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hm0.le 3)
    have h4' := mul_le_mul_of_nonneg_right hc4 (pow_nonneg hm0.le 4)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    nlinarith only [hpoly, hc0, h1', h2', h3', h4']
  have htail : 0 ≤ ∑' n : ℕ, c (n + 5) * m ^ (n + 5) :=
    tsum_nonneg fun n => mul_nonneg (hc _ (by omega)) (pow_nonneg hm0.le _)
  have hsum := H.summable.sum_add_tsum_nat_add 5
  rw [H.tsum_eq] at hsum
  exact sub_pos.mp (hsum ▸ add_pos_of_pos_of_nonneg hpartial htail)


end DLMF.EllipticIntegrals
