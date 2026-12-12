/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Bell
public import DLMF.Combinatorics.BellSaddle.SharpError
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exact Bell saddle and its first logarithmic approximation

Olver, *Asymptotics and Special Functions*, Chapter 9, §3, pp. 329–331.
-/

public noncomputable section

open Filter Asymptotics Set Real
open scoped Topology

namespace DLMF.Combinatorics.BellSaddle

/-- Quadratic upper estimate for the logarithm of one minus a displacement. -/
private theorem log_one_sub_le_quadratic {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    log (1 - t) ≤ -t - t ^ 2 / 2 := by
  let f (x : ℝ) := log (1 - x) + x + x ^ 2 / 2
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt f (-(1 - x)⁻¹ + 1 + x) x := by
    have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      (hasDerivAt_id x).const_sub 1
    have hlog := (Real.hasDerivAt_log (x := 1 - x) (by linarith [hx.2])).comp x hlin
    have hquad := (((hasDerivAt_id x).pow 2).div_const 2)
    convert (hlog.add (hasDerivAt_id x)).add hquad using 1
    · funext y
      simp only [f, Function.comp_apply, Pi.add_apply, id_eq, Pi.pow_apply]
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
  have hn : AntitoneOn f (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : 0 < 1 - x := by linarith [(interior_subset hx).2]
    rw [(hd x (interior_subset hx)).deriv]
    have H : 1 + x ≤ (1 - x)⁻¹ := by
      rw [← one_div, le_div_iff₀ hx']
      nlinarith [sq_nonneg x]
    linarith
  have H := hn (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp only [f] at H
  simp only [sub_zero, log_one, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, add_zero] at H
  linarith

/-- The saddle gap dominates a quadratic relative displacement. -/
private theorem saddle_gap_lower {n r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (hn : exp r * r = n) :
    n * ((r - s) / r) ^ 2 / 2 ≤ exp s - exp r + n * log (r / s) := by
  let t := (r - s) / r
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsr) hr.le
  have ht' : t < 1 := (div_lt_one hr).mpr (by linarith)
  have hLog : log (r / s) = -log (1 - t) := by
    have H : 1 - t = (r / s)⁻¹ := by dsimp only [t]; field_simp; ring
    rw [H, log_inv, neg_neg]
  have hExp : exp r * (1 - (r - s)) ≤ exp s := by
    calc
      exp r * (1 - (r - s)) ≤ exp r * exp (s - r) := by
        apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
        linarith [Real.add_one_le_exp (s - r)]
      _ = exp s := by rw [← exp_add]; congr 1; ring
  have hN0 : 0 ≤ n := by rw [← hn]; positivity
  have hNt : n * t = exp r * (r - s) := by
    rw [← hn]
    dsimp only [t]
    field_simp
  have h1 := mul_le_mul_of_nonneg_left (log_one_sub_le_quadratic ht ht') hN0
  rw [hLog]
  nlinarith [hNt]

/-- The index divided by twice the fourth power of its logarithm tends to infinity. -/
private theorem tendsto_nat_div_two_log_pow_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) / (2 * log n ^ 4)) atTop atTop := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun n : ℕ => 2 * log (n : ℝ) ^ 4 / n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, one_mul, add_zero, mul_div_assoc, mul_zero] using
      h.const_mul 2
  have hs' : Tendsto (fun n : ℕ => 2 * log (n : ℝ) ^ 4 / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    exact div_pos (mul_pos (zero_lt_two : (0 : ℝ) < 2) (pow_pos (Real.log_pos hn') 4))
      (zero_lt_one.trans hn')
  exact (tendsto_inv_nhdsGT_zero.comp hs').congr fun n => by simp [Function.comp_apply, inv_div]

/-- Even the first inverse-log saddle substitute destroys the leading relative
asymptotic. Olver, Chapter 9, §3, pp. 329–331. -/
theorem tendsto_first_log_substitute_main_div_main :
    Tendsto (fun n : ℕ =>
      (Real.exp ((n : ℝ) / Real.log n) /
        (Real.sqrt (2 * Real.pi * (n + (n : ℝ) / Real.log n)) *
          Real.log ((n : ℝ) / Real.log n) ^ ((n : ℝ) + 1 / 2))) /
      (Real.exp (value n) / (Real.sqrt (2 * Real.pi * (n + value n)) *
        Real.log (value n) ^ ((n : ℝ) + 1 / 2)))) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp tendsto_nat_div_two_log_pow_atTop)
  filter_upwards [tendsto_log_value_atTop.eventually (eventually_ge_atTop (exp 1))] with n hr
  let N := value n
  let r := log N
  let L := log (n : ℝ)
  let N₀ := (n : ℝ) / L
  let s := log N₀
  let t := (r - s) / r
  have hN : 0 < N := zero_lt_one.trans_le (value_spec n).1
  have hr0 : 0 < r := (exp_pos 1).trans_le hr
  have hn : N * r = n := (value_spec n).2
  have hn0 : 0 < (n : ℝ) := hn ▸ mul_pos hN hr0
  have hL : L = r + log r := by
    change log (n : ℝ) = _
    rw [← hn, log_mul hN.ne' hr0.ne']
  have hlr : 1 ≤ log r := (Real.le_log_iff_exp_le hr0).mpr hr
  have hRL : r ≤ L := by linarith
  have hL0 : 0 < L := hr0.trans_le hRL
  have hN₀ : 0 < N₀ := div_pos hn0 hL0
  have hN₀N : N₀ ≤ N := by
    change (n : ℝ) / L ≤ N
    rw [← hn]
    calc N * r / L ≤ N * L / L := by gcongr
      _ = N := by field_simp
  have hs : s = L - log L := log_div hn0.ne' hL0.ne'
  have hs0 : 0 < s := by linarith [Real.log_le_sub_one_of_pos hL0]
  have hsr : s ≤ r := Real.log_le_log hN₀ hN₀N
  have hrL : r - s = -log (r / L) := by rw [hs, log_div hr0.ne' hL0.ne']; linarith
  have hgap : 1 / L ≤ r - s := by
    have H := Real.log_le_sub_one_of_pos (div_pos hr0 hL0)
    rw [hrL]
    calc 1 / L ≤ (L - r) / L := by gcongr; linarith
      _ = 1 - r / L := by rw [sub_div, div_self hL0.ne']
      _ ≤ -log (r / L) := by linarith
  have ht : 1 / L ^ 2 ≤ t := by
    calc 1 / L ^ 2 = (1 / L) / L := by field_simp
      _ ≤ (1 / L) / r := div_le_div_of_nonneg_left (by positivity) hr0 hRL
      _ ≤ (r - s) / r := div_le_div_of_nonneg_right hgap hr0.le
  have hA : (n : ℝ) / (2 * L ^ 4) ≤ n * t ^ 2 / 2 := by
    calc (n : ℝ) / (2 * L ^ 4) = n * (1 / L ^ 2) ^ 2 / 2 := by field_simp
      _ ≤ _ := by gcongr
  have hExact : exp r = N := exp_log hN
  have hSub : exp s = N₀ := exp_log hN₀
  have hE := hA.trans (saddle_gap_lower hr0 hs0 hsr (by rwa [hExact]))
  rw [hExact, hSub] at hE
  have hsqrt : 1 ≤ sqrt (2 * π * (n + N)) / sqrt (2 * π * (n + N₀)) := by
    rw [one_le_div (by positivity)]
    gcongr
  have hpow : (r / s) ^ (n : ℝ) ≤ (r / s) ^ ((n : ℝ) + 1 / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (le_div_iff₀ hs0 |>.mpr (by simpa using hsr))
    linarith
  change exp ((n : ℝ) / (2 * L ^ 4)) ≤
    (exp N₀ / (sqrt (2 * π * (n + N₀)) * s ^ ((n : ℝ) + 1 / 2))) /
      (exp N / (sqrt (2 * π * (n + N)) * r ^ ((n : ℝ) + 1 / 2)))
  calc exp ((n : ℝ) / (2 * L ^ 4)) ≤ exp (N₀ - N + n * log (r / s)) := exp_le_exp.mpr hE
    _ = exp (N₀ - N) * (r / s) ^ (n : ℝ) := by
      rw [exp_add, Real.rpow_def_of_pos (div_pos hr0 hs0), mul_comm (n : ℝ)]
    _ ≤ exp (N₀ - N) * (sqrt (2 * π * (n + N)) / sqrt (2 * π * (n + N₀)) *
        (r / s) ^ ((n : ℝ) + 1 / 2)) := by
      gcongr
      calc (r / s) ^ (n : ℝ) ≤ (r / s) ^ ((n : ℝ) + 1 / 2) := hpow
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hsqrt
    _ = _ := by
      rw [Real.div_rpow hr0.le hs0.le, Real.exp_sub]
      field_simp

end DLMF.Combinatorics.BellSaddle
