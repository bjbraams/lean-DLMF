/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# BBP series with polynomial numerators

The general integral algorithm and root-of-unity evaluation in Duverney,
*An Introduction to Hypergeometric Functions*, Chapter 8, equations
(8.79) and (8.92)–(8.95). Coefficients may be complex; the real-coefficient formulas in the
source follow by inclusion. The polylogarithm evaluation (8.98)–(8.99) is
`DLMF.Zeta.bbpSeries_eq_sum_polylog` in `DLMF.Zeta.Polylog.BBP`.
-/

public noncomputable section

open Complex Finset Set Filter MeasureTheory
open scoped Real

namespace DLMF.Constants

/-- The BBP series `Σ_{k ≥ 0} a^{-k} Σ_{l=1}^{h-1} b_l / (hk + l)^n` with radix `a`, length `h`,
order `n` and complex numerator coefficients `b_l`. It converges absolutely for `|a| ≥ 2`,
`h ≥ 2`, `n ≥ 1` (`summable_bbpSeries`); outside that domain the value is Lean's totalized
`tsum` (`0` when the series does not converge). Duverney (8.79). -/
@[expose]
def bbpSeries (a : ℤ) (h n : ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, (a : ℂ) ^ (-(k : ℤ)) *
    ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n

/-- The BBP series as a `tsum` of grouped arithmetic-progression blocks. Duverney (8.79). -/
theorem bbpSeries_def (a : ℤ) (h n : ℕ) (b : ℕ → ℂ) :
    bbpSeries a h n b = ∑' k : ℕ, (a : ℂ) ^ (-(k : ℤ)) *
      ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n := rfl

/-- Control the absolute radix by its complex norm. -/
private theorem abs_radix_bound {a : ℤ} (ha : 2 ≤ |a|) : 2 ≤ ‖(a : ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast ha

/-- The reciprocal of an admissible radix lies in the open unit disk. -/
private theorem norm_inv_radix_lt_one {a : ℤ} (ha : 2 ≤ |a|) : ‖(a : ℂ)⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le one_lt_two (abs_radix_bound ha))

/-- For `|a| ≥ 2`, `h ≥ 2` and `n ≥ 1` the grouped terms of the BBP series are summable: the
`k`-th block is `O(|a|^{-k})`. Duverney (8.79). -/
theorem summable_bbpSeries {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (hn : 1 ≤ n) (b : ℕ → ℂ) :
    Summable (fun k : ℕ => (a : ℂ) ^ (-(k : ℤ)) *
      ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n) := by
  let r := ‖(a : ℂ)⁻¹‖
  let M := ∑ l ∈ Finset.Icc 1 (h - 1), ‖b l‖
  have hr : r < 1 := norm_inv_radix_lt_one ha
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hs : Summable (fun k : ℕ => r ^ k * M) :=
    (summable_geometric_of_lt_one hr₀ hr).mul_right M
  refine Summable.of_norm_bounded hs fun k => ?_
  rw [norm_mul, zpow_neg, zpow_natCast, ← inv_pow, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr₀ _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  have hl' : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hhk : k ≤ h * k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k ((by decide : 1 ≤ 2).trans hh)
  have hc : ((k + 1 : ℕ) : ℝ) ≤ ((h * k + l : ℕ) : ℝ) := by
    exact_mod_cast (show k + 1 ≤ h * k + l by omega)
  have hm : (1 : ℝ) ≤ ((h * k + l : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hc
  have hp : ((h * k + l : ℕ) : ℝ) ≤ ((h * k + l : ℕ) : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hm hn
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (hm.trans hp)

/-- Evaluate a logarithmic moment by a factorial divided by a power. -/
private theorem logarithmicMoment {m : ℕ} (hm : 0 < m) (p : ℕ) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (m - 1) * (Real.log x : ℂ) ^ p)
      volume 0 1 ∧
    (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (m - 1) * (Real.log x : ℂ) ^ p) =
      (-1 : ℂ) ^ p * (p.factorial : ℂ) / (m : ℂ) ^ (p + 1) := by
  let F (x : ℝ) := x ^ (m - 1) * (Real.log x) ^ p
  let G (t : ℝ) := t ^ p * Real.exp (-(m : ℝ) * t)
  have he (t : ℝ) : Real.exp (-t) • F (Real.exp (-t)) = (-1 : ℝ) ^ p * G t := by
    simp only [F, G, smul_eq_mul, Real.log_exp]
    rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, neg_pow]
    have hn : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (show 1 ≤ m by omega)
    rw [hn, show -t + ((m : ℝ) - 1) * -t = -(m : ℝ) * t by ring]
    ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (-1 : ℝ) < p := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hg : IntegrableOn G (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, G] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (p : ℝ)) hp one_pos hm')
  have hFI : IntervalIntegrable F volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) zero_le_one]
    have h := integrableOn_comp_exp_neg_Ioi F 0
    simp only [neg_zero, Real.exp_zero, he] at h
    exact h.mp (hg.const_mul _)
  have hG : (∫ t in Ioi (0 : ℝ), G t) = (p.factorial : ℝ) / (m : ℝ) ^ (p + 1) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (p : ℝ))
      one_pos hp hm'
    simp only [Real.rpow_natCast, Real.rpow_one, div_one, mul_one] at h
    rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg hm'.le,
      ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast] at h
    rw [div_eq_mul_inv, mul_comm]
    exact h
  have hF : (∫ x in (0 : ℝ)..1, F x) =
      (-1 : ℝ) ^ p * ((p.factorial : ℝ) / (m : ℝ) ^ (p + 1)) := by
    have h := integral_comp_exp_neg_Ioi F 0
    simp only [neg_zero, Real.exp_zero, he] at h
    rw [integral_const_mul, hG] at h
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← h]
  have hi : IntervalIntegrable (fun x : ℝ => ((F x : ℝ) : ℂ)) volume 0 1 := hFI.ofReal
  constructor
  · simpa only [F, ofReal_mul, ofReal_pow] using hi
  · have h := congrArg Complex.ofReal hF
    rw [← intervalIntegral.integral_ofReal] at h
    simpa only [F, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_natCast, ofReal_div,
      mul_div_assoc] using h

/-- The integral representation of a BBP series: for `|a| ≥ 2`, `h ≥ 2`, `n ≥ 1`,
`S = (-1)^{n-1}/(n-1)! ∫₀¹ a (Σ_l b_l x^{l-1}) (log x)^{n-1} / (a - x^h) dx`, from
`∫₀¹ x^{m-1} (log x)^{n-1} dx = (-1)^{n-1} (n-1)!/m^n` and the geometric series in `x^h/a`.
Duverney (8.92)–(8.95). -/
theorem bbpSeries_eq_integral {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (hn : 1 ≤ n) (b : ℕ → ℂ) :
    bbpSeries a h n b = (-1 : ℂ) ^ (n - 1) / (n - 1).factorial *
      ∫ x in (0 : ℝ)..1, (a : ℂ) *
        (∑ l ∈ Icc 1 (h - 1), b l * (x : ℂ) ^ (l - 1)) *
          (Real.log x : ℂ) ^ (n - 1) / ((a : ℂ) - (x : ℂ) ^ h) := by
  let p := n - 1
  let r : ℂ := (a : ℂ)⁻¹
  let M := ∑ l ∈ Finset.Icc 1 (h - 1), ‖b l‖
  let P (x : ℝ) : ℂ := ∑ l ∈ Finset.Icc 1 (h - 1), b l * (x : ℂ) ^ (l - 1)
  let F (k : ℕ) (x : ℝ) : ℂ := (r * (x : ℂ) ^ h) ^ k * (P x * (Real.log x : ℂ) ^ p)
  let f (x : ℝ) : ℂ := (a : ℂ) * P x * (Real.log x : ℂ) ^ p / ((a : ℂ) - (x : ℂ) ^ h)
  let B (k : ℕ) (x : ℝ) := (‖r‖ ^ k * M) * |Real.log x| ^ p
  have hr : ‖r‖ < 1 := norm_inv_radix_lt_one ha
  have hr₀ : 0 ≤ ‖r‖ := norm_nonneg _
  have hM : 0 ≤ M := sum_nonneg fun l _ => norm_nonneg _
  have hs : Summable (fun k : ℕ => ‖r‖ ^ k * M) :=
    (summable_geometric_of_lt_one hr₀ hr).mul_right M
  have hxNorm {x : ℝ} (hx : x ∈ uIoc (0 : ℝ) 1) : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Set.uIoc_of_le zero_le_one] at hx
    simpa [Complex.norm_real, abs_of_nonneg hx.1.le] using hx.2
  have hxPow {x : ℝ} (hx : x ∈ uIoc (0 : ℝ) 1) (k : ℕ) : ‖(x : ℂ) ^ k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hxNorm hx)
  have hF (k : ℕ) : Measurable (F k) := by
    unfold F P
    fun_prop
  have hBound (k : ℕ) (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) : ‖F k x‖ ≤ B k x := by
    have hP : ‖P x‖ ≤ M := by
      unfold P M
      refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hxPow hx _)
    have hR : ‖r * (x : ℂ) ^ h‖ ≤ ‖r‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right hr₀ (hxPow hx _)
    calc
      ‖F k x‖ = (‖r * (x : ℂ) ^ h‖ ^ k * ‖P x‖) * |Real.log x| ^ p := by
        simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      _ ≤ B k x := mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hR _) hP
          (norm_nonneg _) (pow_nonneg hr₀ _)) (pow_nonneg (abs_nonneg _) _)
  have hLog : IntervalIntegrable (fun x : ℝ => |Real.log x| ^ p) volume 0 1 := by
    have hi := (logarithmicMoment (m := 1) (by decide) p).1.norm
    simpa only [Nat.sub_self, pow_zero, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      using hi
  have hBI : IntervalIntegrable (fun x => ∑' k, B k x) volume 0 1 := by
    have he : (fun x : ℝ => ∑' k, B k x) =
        fun x => (∑' k, ‖r‖ ^ k * M) * |Real.log x| ^ p := by
      funext x
      simp only [B, tsum_mul_right]
    rw [he]
    exact hLog.const_mul _
  have ha0 : (a : ℂ) ≠ 0 := by
    have ha' := abs_radix_bound ha
    intro he
    rw [he, norm_zero] at ha'
    norm_num at ha'
  have hlim (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) : HasSum (fun k : ℕ => F k x) (f x) := by
    have hR : ‖r * (x : ℂ) ^ h‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right hr₀ (hxPow hx _)).trans_lt hr
    have hGeo := (hasSum_geometric_of_norm_lt_one hR).mul_right (P x * (Real.log x : ℂ) ^ p)
    have he : 1 - r * (x : ℂ) ^ h = ((a : ℂ) - (x : ℂ) ^ h) / (a : ℂ) := by
      rw [sub_div, div_self ha0]
      unfold r
      ring
    rw [he, inv_div] at hGeo
    convert hGeo using 1
    unfold f
    ring
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := F) (f := f) B
    (fun k => (hF k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x hx => hBound k x hx)
    (Eventually.of_forall fun x _ => hs.mul_right (|Real.log x| ^ p))
    hBI (Eventually.of_forall fun x hx => hlim x hx)
  let term (k : ℕ) : ℂ := (a : ℂ) ^ (-(k : ℤ)) *
    ∑ l ∈ Finset.Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n
  let C : ℂ := (-1 : ℂ) ^ p * (p.factorial : ℂ)
  have hNat (l : ℕ) (hl : l ∈ Finset.Icc 1 (h - 1)) : 0 < l :=
    (Finset.mem_Icc.mp hl).1
  have hEq (k : ℕ) : (∫ x in (0 : ℝ)..1, F k x) = C * term k := by
    have he (x : ℝ) :
        F k x = ∑ l ∈ Finset.Icc 1 (h - 1), (r ^ k * b l) *
          ((x : ℂ) ^ (h * k + l - 1) * (Real.log x : ℂ) ^ p) := by
      unfold F P
      simp only [mul_pow, ← pow_mul, sum_mul, mul_sum]
      apply sum_congr rfl
      intro l hl
      rw [show h * k + l - 1 = h * k + (l - 1) by have := hNat l hl; omega, pow_add]
      ring
    have hm (l : ℕ) (hl : l ∈ Finset.Icc 1 (h - 1)) : 0 < h * k + l :=
      (hNat l hl).trans_le (Nat.le_add_left _ _)
    rw [intervalIntegral.integral_congr (fun x _ => he x),
      intervalIntegral.integral_finsetSum (fun l hl =>
        ((logarithmicMoment (hm l hl) p).1).const_mul _)]
    simp only [term, zpow_neg, zpow_natCast, ← inv_pow, mul_sum]
    apply sum_congr rfl
    intro l hl
    rw [intervalIntegral.integral_const_mul, (logarithmicMoment (hm l hl) p).2,
      show p + 1 = n by exact Nat.sub_add_cancel hn]
    unfold C r
    ring
  have hTerms : HasSum (fun k => C * term k) (C * bbpSeries a h n b) :=
    (summable_bbpSeries ha hh hn b).hasSum.mul_left C
  have hSum := (hTerms.congr_fun hEq).unique hint
  change bbpSeries a h n b = (-1 : ℂ) ^ p / (p.factorial : ℂ) * ∫ x in (0 : ℝ)..1, f x
  rw [← hSum, ← mul_assoc]
  have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by rw [← mul_pow]; norm_num
  have hfac : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have hC : (-1 : ℂ) ^ p / (p.factorial : ℂ) * C = 1 := by
    unfold C
    rw [div_mul_eq_mul_div, ← mul_assoc, hsign, one_mul, div_self hfac]
  rw [hC, one_mul]

end DLMF.Constants
