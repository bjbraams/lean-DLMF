/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.LargeA.OscillatorComparison
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Confluent.Basic.Tricomi
public import DLMF.Bessel.Basic.Definitions
import DLMF.Confluent.LargeA.AsymptoticLimits
import DLMF.Bessel.Asymptotics
import DLMF.Gamma.Asymptotics.ShiftedStirling
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.Regularized
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Bessel.Basic.SecondKind
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Tannery estimates and data rates for large negative `a`

The two quantitative ingredients behind the sharp large-`a` rates of
`DLMF.Confluent.LargeASharp`, for the Liouville form
`u_κ(s) = s^{c-1/2} e^{-s²/(8κ)} 𝐌(c/2 - κ, c, s²/(4κ))`, which solves `u'' + u = g_κ u` with
`g_κ = ((c-1)² - 1/4)/s² + s²/(16κ²)`, and its Bessel limit `u₀(s) = 2^{c-1} √s J_{c-1}(s)`,
which solves `u₀'' + u₀ = g₀ u₀` with `g₀ = ((c-1)² - 1/4)/s²`:

* a **quantitative Tannery estimate** `𝐌(d - κ, b, w/κ) = ₀F̃₁(;b;-w) + O(κ⁻¹)`, which gives the
  data of `u_κ` at `s = 1` to within `O(κ⁻¹)`;
* a **comparison estimate** on `[s₀, S]`: the difference `w = u_κ - u₀` solves
  `w'' + w = g₀ w + (s²/(16κ²)) u_κ`, so the Volterra equation and Gronwall's inequality bound
  `‖w(S)‖` by the data difference plus `sup ‖u_κ‖ · S³/(16κ²)`, times `exp (∫|g₀|)`. Only the
  *difference* `g_κ - g₀` enters, so the `1/s²` term costs a fixed factor
  `exp(|(c-1)² - 1/4|/s₀)` rather than an error.

## Main results

* `isBigO_regularizedConfluent_sub_div`: the quantitative Tannery estimate
  `𝐌(d - κ, b, w/κ) - ₀F̃₁(;b;-w) = O(κ⁻¹)`.
* `norm_largeAU_sub_largeAU0_le_sharp`: the Gronwall bound for `u_κ - u₀` on `[s₀, S]`.
* `largeAU_sub_largeAU0_isBigO`: `u_κ(2√(κx)) - u₀(2√(κx)) = O(κ^{-1/2})`.
* `regularizedConfluent_atBot_besselJ_isBigO` (DLMF 13.8.9): with `S = √(2x(c - 2a))`,
  `((c/2 - a)x)^{(c-1)/2} e^{-x/2} 𝐌(a, c, x) - J_{c-1}(S) = O(S^{-1/2} |a|^{-1/2})`.

-/

public section

open Complex Filter Set DLMF.Hypergeometric Asymptotics
open scoped Real Nat Topology

noncomputable section

namespace DLMF.Confluent

/-! ### A quantitative Tannery estimate -/

/-- For `x ≥ 1`, `(x)_n ≥ 1`. -/
theorem one_le_ascPochhammer_eval {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    have : 1 ≤ x + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    nlinarith

/-- `‖(d - κ)_n / κⁿ - (-1)ⁿ‖ ≤ n (1 + |d|)_n / κ` for `κ ≥ 1`. -/
theorem norm_pochhammer_sub_div_pow_sub_le (d : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) (n : ℕ) :
    ‖pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n - (-1 : ℂ) ^ n‖ ≤
      n * (ascPochhammer ℝ n).eval (1 + |d|) / κ := by
  have hκ0 : 0 < κ := by linarith
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    set P := pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n
    set r : ℂ := (((d - κ : ℝ) : ℂ) + n) / κ
    have hsplit : pochhammer ((d - κ : ℝ) : ℂ) (n + 1) / (κ : ℂ) ^ (n + 1) = P * r := by
      simp only [P, r]
      rw [pochhammer_succ, pow_succ]
      field_simp
    have hr1 : r + 1 = (((d + n) / κ : ℝ) : ℂ) := by
      simp only [r]
      push_cast
      field_simp
      ring
    have hid : P * r - (-1 : ℂ) ^ (n + 1) =
        (P - (-1 : ℂ) ^ n) * r + (-1 : ℂ) ^ n * (((d + n) / κ : ℝ) : ℂ) := by
      rw [← hr1, pow_succ]
      ring
    have hfac : ‖r‖ ≤ 1 + |d| + n := by
      simp only [r]
      rw [show (((d - κ : ℝ) : ℂ) + n) / κ = (((d - κ + n) / κ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]
      have h1 : |d - κ + n| ≤ |d| + κ + n := by
        have := abs_add_le (d + n) (-κ)
        rw [show d + n + -κ = d - κ + n by ring, abs_neg, abs_of_pos hκ0] at this
        have h2 : |d + n| ≤ |d| + n := by
          have := abs_add_le d (n : ℝ)
          rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
        linarith
      have hdn : 0 ≤ |d| + n := by positivity
      nlinarith
    have hdn : ‖(-1 : ℂ) ^ n * (((d + n) / κ : ℝ) : ℂ)‖ ≤ (|d| + n) / κ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hκ0]
      gcongr
      have := abs_add_le d (n : ℝ)
      rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
    set A := (ascPochhammer ℝ n).eval (1 + |d|)
    have hA1 : 1 ≤ A := one_le_ascPochhammer_eval (by linarith [abs_nonneg d]) n
    have hA' : (ascPochhammer ℝ (n + 1)).eval (1 + |d|) = A * (1 + |d| + n) := by
      rw [ascPochhammer_succ_eval]
    rw [hsplit, hid, hA']
    calc ‖(P - (-1 : ℂ) ^ n) * r + (-1 : ℂ) ^ n * (((d + n) / κ : ℝ) : ℂ)‖
        ≤ ‖P - (-1 : ℂ) ^ n‖ * ‖r‖ + (|d| + n) / κ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ hdn)
          rw [norm_mul]
      _ ≤ n * A / κ * (1 + |d| + n) + (|d| + n) / κ := by
          gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) * (A * (1 + |d| + n)) / κ := by
          rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hκ0]
          push_cast
          have h0 : 0 ≤ |d| := abs_nonneg d
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith

/-- **Quantitative Tannery estimate**: `𝐌(d - κ, b, w/κ) = ₀F̃₁(;b;-w) + O(κ⁻¹)` as
`κ → +∞`. -/
theorem isBigO_regularizedConfluent_sub_div (d : ℝ) (b w : ℂ) :
    (fun κ : ℝ => regularizedHGFun {((d - κ : ℝ) : ℂ)} {b} (w / κ) -
      regularizedHGFun (∅ : Multiset ℂ) {b} (-w)) =O[atTop] (fun κ : ℝ => κ⁻¹) := by
  set T : ℕ → ℂ := fun n => w ^ n / n ! * (Gamma (b + n))⁻¹ with hT
  set x : ℝ := 1 + |d| with hx
  have hx1 : 1 ≤ x := by simp only [hx]; linarith [abs_nonneg d]
  have hL : ∀ κ : ℝ, κ ≠ 0 → regularizedHGFun {((d - κ : ℝ) : ℂ)} {b} (w / κ) =
      ∑' n : ℕ, pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n * T n := by
    intro κ hκ
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    rw [regularizedConfluent_eq_tsum]
    refine tsum_congr fun n => ?_
    simp only [hT, div_pow]
    field_simp
  have hR : regularizedHGFun (∅ : Multiset ℂ) {b} (-w) = ∑' n : ℕ, (-1 : ℂ) ^ n * T n := by
    rw [regularizedHGFun_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [DLMF.Bessel.regularizedHGFunCoeff_empty, hT, neg_pow]
    field_simp
  -- the majorant `n (x)_n ‖T n‖ ≤ x (x+1)_n ‖T n‖`
  have hsumB : Summable fun n : ℕ => (ascPochhammer ℝ n).eval (x + 1) * ‖T n‖ := by
    have hs := summable_norm_iff.mpr
      (summable_regularizedConfluent_term (((x + 1 : ℝ)) : ℂ) b (‖w‖ : ℂ))
    refine hs.congr fun n => ?_
    rw [pochhammer_ofReal]
    simp only [hT, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_inv, Complex.norm_natCast, abs_norm]
    rw [abs_of_nonneg ((ascPochhammer_pos n _ (by linarith)).le)]
    ring
  have hmaj : ∀ n : ℕ, (n : ℝ) * (ascPochhammer ℝ n).eval x ≤
      x * (ascPochhammer ℝ n).eval (x + 1) := by
    intro n
    have h1 : (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [← h1, ascPochhammer_succ_eval]
    have hp := (ascPochhammer_pos n x (by linarith)).le
    have : (n : ℝ) ≤ x + n := by linarith
    nlinarith
  have hsum : Summable fun n : ℕ => (n : ℝ) * (ascPochhammer ℝ n).eval x * ‖T n‖ := by
    refine Summable.of_nonneg_of_le (fun n => by
      have := (ascPochhammer_pos n x (by linarith)).le
      positivity) (fun n => ?_) (hsumB.mul_left x)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmaj n) (norm_nonneg _)
  set K := ∑' n : ℕ, (n : ℝ) * (ascPochhammer ℝ n).eval x * ‖T n‖
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hκ0 : 0 < κ := by linarith
  have hsκ : Summable fun n : ℕ => pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n * T n := by
    refine Summable.of_norm_bounded (g := fun n => (ascPochhammer ℝ n).eval x * ‖T n‖) ?_
      fun n => ?_
    · have hs := summable_norm_iff.mpr
        (summable_regularizedConfluent_term (((x : ℝ)) : ℂ) b (‖w‖ : ℂ))
      refine hs.congr fun n => ?_
      rw [pochhammer_ofReal]
      simp only [hT, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_inv, Complex.norm_natCast, abs_norm]
      rw [abs_of_nonneg ((ascPochhammer_pos n _ (by linarith)).le)]
      ring
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_pochhammer_sub_div_pow_le d hκ n) (norm_nonneg _)
  have hs1 : Summable fun n : ℕ => (-1 : ℂ) ^ n * T n := by
    refine Summable.of_norm_bounded (g := fun n => ‖T n‖) ?_ fun n => ?_
    · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsumB
      exact le_mul_of_one_le_left (norm_nonneg _)
        (one_le_ascPochhammer_eval (by linarith) n)
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hL κ hκ0.ne', hR, ← hsκ.tsum_sub hs1, Real.norm_eq_abs, abs_inv, abs_of_pos hκ0]
  have hb : ∀ n : ℕ, ‖pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n * T n - (-1 : ℂ) ^ n * T n‖ ≤
      (n : ℝ) * (ascPochhammer ℝ n).eval x * ‖T n‖ * κ⁻¹ := by
    intro n
    rw [← sub_mul, norm_mul]
    have := norm_pochhammer_sub_div_pow_sub_le d hκ n
    calc _ ≤ (n * (ascPochhammer ℝ n).eval (1 + |d|) / κ) * ‖T n‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by rw [hx]; field_simp
  calc ‖∑' n : ℕ, (pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n * T n - (-1 : ℂ) ^ n * T n)‖
      ≤ ∑' n : ℕ, (n : ℝ) * (ascPochhammer ℝ n).eval x * ‖T n‖ * κ⁻¹ :=
        tsum_of_norm_bounded (hsum.mul_right κ⁻¹).hasSum hb
    _ = K * κ⁻¹ := tsum_mul_right

/-! ### Rates for the data at a fixed point -/

/-- A product of two convergent families converges at the rate of its factors. -/
theorem isBigO_mul_sub_mul {f g : ℝ → ℂ} {f₀ g₀ : ℂ}
    (hf : (fun κ => f κ - f₀) =O[atTop] (fun κ : ℝ => κ⁻¹))
    (hg : (fun κ => g κ - g₀) =O[atTop] (fun κ : ℝ => κ⁻¹)) :
    (fun κ => f κ * g κ - f₀ * g₀) =O[atTop] (fun κ : ℝ => κ⁻¹) := by
  have hinv : (fun κ : ℝ => κ⁻¹) =O[atTop] (fun _ => (1 : ℝ)) :=
    tendsto_inv_atTop_zero.isBigO_one ℝ
  have hgb : g =O[atTop] (fun _ => (1 : ℝ)) :=
    ((hg.trans hinv).add (isBigO_const_const g₀ one_ne_zero atTop)).congr_left
      fun κ => by ring
  have h1 := (hf.mul hgb).congr_right (fun κ => mul_one κ⁻¹)
  have h2 := hg.const_mul_left f₀
  exact (h1.add h2).congr_left fun κ => by ring

/-- If `f - f₀` and `g - g₀` are `O(1/κ)`, so is `f + g - (f₀ + g₀)`. -/
theorem isBigO_add_sub_add {f g : ℝ → ℂ} {f₀ g₀ : ℂ}
    (hf : (fun κ => f κ - f₀) =O[atTop] (fun κ : ℝ => κ⁻¹))
    (hg : (fun κ => g κ - g₀) =O[atTop] (fun κ : ℝ => κ⁻¹)) :
    (fun κ => f κ + g κ - (f₀ + g₀)) =O[atTop] (fun κ : ℝ => κ⁻¹) :=
  (hf.add hg).congr_left fun κ => by ring

/-- `M̃(c/2-κ, c, s²/(4κ)) - ₀F̃₁(;c;-s²/4) = O(1/κ)` as `κ → ∞`. -/
theorem largeAW_sub_isBigO (c s : ℝ) :
    (fun κ : ℝ => largeAW c κ s - largeAV c s) =O[atTop] (fun κ : ℝ => κ⁻¹) := by
  have h := isBigO_regularizedConfluent_sub_div (c / 2) (c : ℂ) ((s ^ 2 / 4 : ℝ) : ℂ)
  have hV : largeAV c s =
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (-((s ^ 2 / 4 : ℝ) : ℂ)) := by
    simp only [largeAV]
    push_cast
    ring_nf
  rw [hV]
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  simp only [largeAW, largeAParam]
  congr 2
  push_cast
  field_simp

/-- `largeAW1 - largeAV1 = O(1/κ)` as `κ → ∞`. -/
lemma largeAW1_sub_isBigO (c s : ℝ) :
    (fun κ : ℝ => largeAW1 c κ s - largeAV1 c s) =O[atTop] (fun κ : ℝ => κ⁻¹) := by
  have hX := isBigO_regularizedConfluent_sub_div (c / 2 + 1) ((c : ℂ) + 1) ((s ^ 2 / 4 : ℝ) : ℂ)
  have hA : (fun κ : ℝ => (((c / 2) / κ - 1 : ℝ) : ℂ) - (-1 : ℂ)) =O[atTop]
      (fun κ : ℝ => κ⁻¹) := by
    refine Asymptotics.IsBigO.of_bound |c / 2| ?_
    filter_upwards with κ
    rw [show (((c / 2) / κ - 1 : ℝ) : ℂ) - (-1 : ℂ) = ((c / 2 * κ⁻¹ : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hP := isBigO_mul_sub_mul (isBigO_mul_sub_mul hA hX)
    (g := fun _ => ((s / 2 : ℝ) : ℂ)) (g₀ := ((s / 2 : ℝ) : ℂ))
    (by simp only [sub_self]; exact isBigO_zero _ _)
  have hV : largeAV1 c s = (-1 : ℂ) *
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} (-((s ^ 2 / 4 : ℝ) : ℂ)) *
        ((s / 2 : ℝ) : ℂ) := by
    simp only [largeAV1]
    push_cast
    ring_nf
  rw [hV]
  refine hP.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  simp only [largeAW1, largeAParam]
  have harg : (((s ^ 2 / 4 : ℝ) : ℂ) / κ) = ((s ^ 2 / (4 * κ) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hpar : (((c / 2 + 1 - κ : ℝ)) : ℂ) = ((c / 2 - κ : ℝ) : ℂ) + 1 := by push_cast; ring
  rw [harg, hpar]
  push_cast
  field_simp

/-- The gauge factor satisfies `s^{c-1/2} e^{-s²/(8κ)} - s^{c-1/2} = O(1/κ)` as `κ → ∞`. -/
theorem largeAP_sub_isBigO (c s : ℝ) :
    (fun κ : ℝ => ((largeAP c κ s : ℝ) : ℂ) - ((largeAQ c s : ℝ) : ℂ)) =O[atTop]
      (fun κ : ℝ => κ⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (|s ^ (c - 1 / 2)| * (s ^ 2 / 8)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos hκ]
  simp only [largeAP, largeAQ]
  rw [← mul_sub_one, abs_mul]
  have hy : 0 ≤ s ^ 2 / (8 * κ) := by positivity
  have h1 : |Real.exp (-(s ^ 2 / (8 * κ))) - 1| ≤ s ^ 2 / (8 * κ) := by
    have h2 := Real.add_one_le_exp (-(s ^ 2 / (8 * κ)))
    have h3 : Real.exp (-(s ^ 2 / (8 * κ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  calc |s ^ (c - 1 / 2)| * |Real.exp (-(s ^ 2 / (8 * κ))) - 1|
      ≤ |s ^ (c - 1 / 2)| * (s ^ 2 / (8 * κ)) := by gcongr
    _ = |s ^ (c - 1 / 2)| * (s ^ 2 / 8) * κ⁻¹ := by field_simp

/-- `largeAH - largeAH0 = -s/(4κ) = O(1/κ)` as `κ → ∞`. -/
theorem largeAH_sub_isBigO (c s : ℝ) :
    (fun κ : ℝ => ((largeAH c κ s : ℝ) : ℂ) - ((largeAH0 c s : ℝ) : ℂ)) =O[atTop]
      (fun κ : ℝ => κ⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (|s| / 4) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos hκ]
  simp only [largeAH, largeAH0]
  rw [show (c - 1 / 2) / s - s / (4 * κ) - (c - 1 / 2) / s = -(s / 4) * κ⁻¹ by
    ring, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_inv, abs_of_pos hκ]

/-- The data of `u_κ` at a fixed point converge at the rate `O(κ⁻¹)`. -/
theorem largeAU_sub_largeAU0_isBigO_const (c s : ℝ) :
    (fun κ : ℝ => largeAU c κ s - largeAU0 c s) =O[atTop] (fun κ : ℝ => κ⁻¹) :=
  isBigO_mul_sub_mul (largeAP_sub_isBigO c s) (largeAW_sub_isBigO c s)

/-- `u' - u₀' = O(1/κ)` as `κ → ∞`, at fixed `s`. -/
theorem largeAU'_sub_largeAU0'_isBigO_const (c s : ℝ) :
    (fun κ : ℝ => largeAU' c κ s - largeAU0' c s) =O[atTop] (fun κ : ℝ => κ⁻¹) :=
  isBigO_mul_sub_mul (largeAP_sub_isBigO c s)
    (isBigO_add_sub_add (isBigO_mul_sub_mul (largeAH_sub_isBigO c s) (largeAW_sub_isBigO c s))
      (largeAW1_sub_isBigO c s))

/-! ### The comparison estimate -/

/-- `g - g₀ = t²/(16κ²)`. -/
theorem largeAG_sub_largeAG0 (c κ t : ℝ) : largeAG c κ t - largeAG0 c t = t ^ 2 / (16 * κ ^ 2) := by
  simp only [largeAG, largeAG0]
  ring

/-- A priori bound for `u_κ` on `[s₀, S]`: by the Volterra equation for `u_κ'' + u_κ = g u_κ` and
Gronwall's inequality, `‖u_κ(t)‖ ≤ (‖u_κ(s₀)‖ + ‖u_κ'(s₀)‖) exp(|(c-1)² - 1/4|/s₀ + S³/(16κ²))`. -/
private lemma norm_largeAU_le_of_mem_Icc (c : ℝ) {κ s₀ S : ℝ} (hκ : 0 < κ) (hs₀ : 0 < s₀)
    {t : ℝ} (ht : t ∈ Icc s₀ S) :
    ‖largeAU c κ t‖ ≤ (‖largeAU c κ s₀‖ + ‖largeAU' c κ s₀‖) *
      Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀ + S ^ 3 / (16 * κ ^ 2)) := by
  set N := ‖largeAU c κ s₀‖ + ‖largeAU' c κ s₀‖
  have hpos : ∀ τ ∈ Icc s₀ t, 0 < τ := fun τ hτ => lt_of_lt_of_le hs₀ hτ.1
  have hu' : ∀ τ ∈ Icc s₀ t, HasDerivAt (largeAU' c κ)
      ((largeAG c κ τ - (1 : ℝ) ^ 2) • largeAU c κ τ) τ :=
    fun τ hτ => by simpa using hasDerivAt_largeAU' c hκ (hpos τ hτ)
  have h1 := ODE.norm_sub_oscFree_le' (E := ℂ) (ω := 1) one_ne_zero
    (continuousOn_largeAG c κ hs₀) (fun τ hτ => hasDerivAt_largeAU c κ (hpos τ hτ)) hu'
    (b := t) ⟨ht.1, le_rfl⟩
  have h2 := ODE.norm_oscFree_le 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) t
  simp only [abs_one, div_one] at h1 h2
  have hI := integral_abs_largeAG_le c hκ hs₀ ht.1
  have ht0 : 0 ≤ t := (lt_of_lt_of_le hs₀ ht.1).le
  have ht3 : t ^ 3 / (16 * κ ^ 2) ≤ S ^ 3 / (16 * κ ^ 2) := by
    gcongr
    exact ht.2
  have hexp : Real.exp (∫ τ in s₀..t, |largeAG c κ τ|) ≤
      Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀ + S ^ 3 / (16 * κ ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc ‖largeAU c κ t‖ ≤ ‖ODE.oscFree 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) t‖ +
        ‖largeAU c κ t - ODE.oscFree 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) t‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ N + N * (Real.exp (∫ τ in s₀..t, |largeAG c κ τ|) - 1) := add_le_add h2 h1
    _ = N * Real.exp (∫ τ in s₀..t, |largeAG c κ τ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Pointwise bound for the integrand of the Volterra equation of `w = u_κ - u₀`: the kernel
difference is `sin(t - τ)(g₀ w + (τ²/(16κ²)) u_κ)` and `τ ≤ S`, `‖u_κ(τ)‖ ≤ U`. -/
private lemma norm_volterra_integrand_sub_le (c : ℝ) {κ S U t τ : ℝ} (hU0 : 0 ≤ U)
    (hτ0 : 0 ≤ τ) (hτS : τ ≤ S) (hUb : ‖largeAU c κ τ‖ ≤ U) :
    ‖(Real.sin (t - τ) * largeAG c κ τ) • largeAU c κ τ -
        (Real.sin (t - τ) * largeAG0 c τ) • largeAU0 c τ‖ ≤
      |largeAG0 c τ| * ‖largeAU c κ τ - largeAU0 c τ‖ + U * (S ^ 2 / (16 * κ ^ 2)) := by
  set g := largeAG c κ
  set g0 := largeAG0 c
  have heq : (Real.sin (t - τ) * g τ) • largeAU c κ τ - (Real.sin (t - τ) * g0 τ) • largeAU0 c τ =
      (Real.sin (t - τ) : ℂ) * ((g0 τ : ℂ) * (largeAU c κ τ - largeAU0 c τ) +
        ((g τ - g0 τ : ℝ) : ℂ) * largeAU c κ τ) := by
    simp only [real_smul]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hd : g τ - g0 τ = τ ^ 2 / (16 * κ ^ 2) := largeAG_sub_largeAG0 c κ τ
  have hτ2 : τ ^ 2 / (16 * κ ^ 2) ≤ S ^ 2 / (16 * κ ^ 2) := by
    gcongr
  calc |Real.sin (t - τ)| * ‖(g0 τ : ℂ) * (largeAU c κ τ - largeAU0 c τ) +
        ((g τ - g0 τ : ℝ) : ℂ) * largeAU c κ τ‖
      ≤ 1 * (|g0 τ| * ‖largeAU c κ τ - largeAU0 c τ‖ + τ ^ 2 / (16 * κ ^ 2) * U) := by
        gcongr
        · exact Real.abs_sin_le_one _
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hd,
              abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hUb (by positivity)
    _ ≤ |g0 τ| * ‖largeAU c κ τ - largeAU0 c τ‖ + U * (S ^ 2 / (16 * κ ^ 2)) := by
        rw [one_mul]
        nlinarith

/-- The integral inequality for `w = u_κ - u₀` on `[s₀, S]`: subtracting the Volterra equations
of `u_κ` and `u₀` gives `‖w(t)‖ ≤ (δ + U S³/(16κ²)) + ∫_{s₀}^t |g₀| ‖w‖`, where `δ` is the data
difference at `s₀` and `U` bounds `‖u_κ‖` on `[s₀, S]`. -/
private lemma norm_largeAU_sub_largeAU0_le_integral (c : ℝ) {κ s₀ S U : ℝ} (hκ : 0 < κ)
    (hs₀ : 0 < s₀) (hU0 : 0 ≤ U) (hUb : ∀ t ∈ Icc s₀ S, ‖largeAU c κ t‖ ≤ U) {t : ℝ}
    (ht : t ∈ Icc s₀ S) :
    ‖largeAU c κ t - largeAU0 c t‖ ≤
      ((‖largeAU c κ s₀ - largeAU0 c s₀‖ + ‖largeAU' c κ s₀ - largeAU0' c s₀‖) +
        U * (S ^ 3 / (16 * κ ^ 2))) +
        ∫ τ in s₀..t, |largeAG0 c τ| * ‖largeAU c κ τ - largeAU0 c τ‖ := by
  set B := S ^ 3 / (16 * κ ^ 2) with hB
  set δ := ‖largeAU c κ s₀ - largeAU0 c s₀‖ + ‖largeAU' c κ s₀ - largeAU0' c s₀‖
  set u := largeAU c κ
  set u0 := largeAU0 c
  set w : ℝ → ℂ := fun t => u t - u0 t with hw
  set g := largeAG c κ
  set g0 := largeAG0 c
  have hsub : Icc s₀ t ⊆ Icc s₀ S := Icc_subset_Icc le_rfl ht.2
  have hst : s₀ ≤ t := ht.1
  have hpos : ∀ τ ∈ Icc s₀ t, 0 < τ := fun τ hτ => lt_of_lt_of_le hs₀ hτ.1
  have hu : ∀ τ ∈ Icc s₀ t, HasDerivAt u (largeAU' c κ τ) τ :=
    fun τ hτ => hasDerivAt_largeAU c κ (hpos τ hτ)
  have hv : ∀ τ ∈ Icc s₀ t, HasDerivAt u0 (largeAU0' c τ) τ :=
    fun τ hτ => hasDerivAt_largeAU0 c (hpos τ hτ)
  have hgc : ContinuousOn g (Icc s₀ t) := continuousOn_largeAG c κ hs₀
  have hg0c : ContinuousOn g0 (Icc s₀ t) := continuousOn_largeAG0 c hs₀
  have huc : ContinuousOn u (Icc s₀ t) := fun τ hτ => (hu τ hτ).continuousAt.continuousWithinAt
  have hvc : ContinuousOn u0 (Icc s₀ t) := fun τ hτ => (hv τ hτ).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Icc s₀ t) := huc.sub hvc
  have hu' : ∀ τ ∈ Icc s₀ t, HasDerivAt (largeAU' c κ) ((g τ - (1 : ℝ) ^ 2) • u τ) τ :=
    fun τ hτ => by simpa using hasDerivAt_largeAU' c hκ (hpos τ hτ)
  have hv' : ∀ τ ∈ Icc s₀ t, HasDerivAt (largeAU0' c) ((g0 τ - (1 : ℝ) ^ 2) • u0 τ) τ :=
    fun τ hτ => by simpa using hasDerivAt_largeAU0' c (hpos τ hτ)
  have hV1 := ODE.eq_oscFree_add_integral (E := ℂ) one_ne_zero hgc hu hu' ⟨hst, le_rfl⟩
  have hV0 := ODE.eq_oscFree_add_integral (E := ℂ) one_ne_zero hg0c hv hv' ⟨hst, le_rfl⟩
  simp only [inv_one, one_smul, one_mul] at hV1 hV0
  have hsin : Continuous fun τ : ℝ => Real.sin (t - τ) := by fun_prop
  have hi1 : IntervalIntegrable (fun τ => (Real.sin (t - τ) * g τ) • u τ) MeasureTheory.volume
      s₀ t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (hsin.continuousOn.mul hgc).smul huc
  have hi0 : IntervalIntegrable (fun τ => (Real.sin (t - τ) * g0 τ) • u0 τ)
      MeasureTheory.volume s₀ t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (hsin.continuousOn.mul hg0c).smul hvc
  have hwt : w t = ODE.oscFree 1 s₀ (u s₀ - u0 s₀) (largeAU' c κ s₀ - largeAU0' c s₀) t +
      ∫ τ in s₀..t, ((Real.sin (t - τ) * g τ) • u τ - (Real.sin (t - τ) * g0 τ) • u0 τ) := by
    rw [intervalIntegral.integral_sub hi1 hi0, ← oscFree_sub]
    simp only [hw]
    rw [hV1, hV0]
    abel
  have hrc : ContinuousOn (fun τ => |g0 τ| * ‖w τ‖ + U * (S ^ 2 / (16 * κ ^ 2)))
      (Icc s₀ t) := (hg0c.abs.mul hwc.norm).add continuousOn_const
  have hint : ‖∫ τ in s₀..t, ((Real.sin (t - τ) * g τ) • u τ -
      (Real.sin (t - τ) * g0 τ) • u0 τ)‖ ≤
      ∫ τ in s₀..t, (|g0 τ| * ‖w τ‖ + U * (S ^ 2 / (16 * κ ^ 2))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
    refine intervalIntegral.integral_mono_on hst (hi1.sub hi0).norm
      (hrc.intervalIntegrable_of_Icc hst) fun τ hτ => ?_
    exact norm_volterra_integrand_sub_le c hU0 (hpos τ hτ).le (hsub hτ).2 (hUb τ (hsub hτ))
  have hsplit : ∫ τ in s₀..t, (|g0 τ| * ‖w τ‖ + U * (S ^ 2 / (16 * κ ^ 2))) =
      (∫ τ in s₀..t, |g0 τ| * ‖w τ‖) + (t - s₀) * (U * (S ^ 2 / (16 * κ ^ 2))) := by
    rw [intervalIntegral.integral_add (f := fun τ => |g0 τ| * ‖w τ‖)
      (g := fun _ => U * (S ^ 2 / (16 * κ ^ 2)))
      ((hg0c.abs.mul hwc.norm).intervalIntegrable_of_Icc hst)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have hlen : (t - s₀) * (U * (S ^ 2 / (16 * κ ^ 2))) ≤ U * B := by
    rw [hB, show S ^ 3 / (16 * κ ^ 2) = S * (S ^ 2 / (16 * κ ^ 2)) by ring]
    have h1 : t - s₀ ≤ S := by linarith [ht.2]
    have h2 : 0 ≤ U * (S ^ 2 / (16 * κ ^ 2)) := by positivity
    nlinarith
  have hosc := ODE.norm_oscFree_le 1 s₀ (u s₀ - u0 s₀) (largeAU' c κ s₀ - largeAU0' c s₀) t
  simp only [abs_one, div_one] at hosc
  rw [show u t - u0 t = w t from rfl, hwt]
  calc _ ≤ ‖ODE.oscFree 1 s₀ (u s₀ - u0 s₀) (largeAU' c κ s₀ - largeAU0' c s₀) t‖ +
        ‖∫ τ in s₀..t, ((Real.sin (t - τ) * g τ) • u τ - (Real.sin (t - τ) * g0 τ) • u0 τ)‖ :=
        norm_add_le _ _
    _ ≤ δ + ((∫ τ in s₀..t, |g0 τ| * ‖w τ‖) + U * B) := by
        refine add_le_add hosc ?_
        rw [hsplit] at hint
        linarith
    _ = (δ + U * B) + ∫ τ in s₀..t, |g0 τ| * ‖w τ‖ := by ring

/-- **Comparison of `u_κ` with its Bessel limit `u₀` on `[s₀, S]`.** The difference solves
`w'' + w = g₀ w + (s²/(16κ²)) u_κ`; the Volterra equation and Gronwall's inequality give
`‖w(S)‖ ≤ (δ + U · S³/(16κ²)) exp(|(c-1)² - 1/4|/s₀)`, where `δ` is the data difference at
`s₀` and `U = (‖u_κ(s₀)‖ + ‖u_κ'(s₀)‖) exp(|(c-1)² - 1/4|/s₀ + S³/(16κ²))` bounds `u_κ`. -/
theorem norm_largeAU_sub_largeAU0_le_sharp (c : ℝ) {κ s₀ S : ℝ} (hκ : 0 < κ) (hs₀ : 0 < s₀)
    (hS : s₀ ≤ S) :
    ‖largeAU c κ S - largeAU0 c S‖ ≤
      ((‖largeAU c κ s₀ - largeAU0 c s₀‖ + ‖largeAU' c κ s₀ - largeAU0' c s₀‖) +
        (‖largeAU c κ s₀‖ + ‖largeAU' c κ s₀‖) *
          Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀ + S ^ 3 / (16 * κ ^ 2)) *
            (S ^ 3 / (16 * κ ^ 2))) * Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀) := by
  set U := (‖largeAU c κ s₀‖ + ‖largeAU' c κ s₀‖) *
    Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀ + S ^ 3 / (16 * κ ^ 2)) with hU
  set δ := ‖largeAU c κ s₀ - largeAU0 c s₀‖ + ‖largeAU' c κ s₀ - largeAU0' c s₀‖
  have hpos : ∀ t ∈ Icc s₀ S, 0 < t := fun t ht => lt_of_lt_of_le hs₀ ht.1
  have hg0c : ContinuousOn (largeAG0 c) (Icc s₀ S) := continuousOn_largeAG0 c hs₀
  have hwc : ContinuousOn (fun t => largeAU c κ t - largeAU0 c t) (Icc s₀ S) := fun t ht =>
    ((hasDerivAt_largeAU c κ (hpos t ht)).continuousAt.sub
      (hasDerivAt_largeAU0 c (hpos t ht)).continuousAt).continuousWithinAt
  have hU0 : 0 ≤ U := by positivity
  have hSpos : 0 < S := lt_of_lt_of_le hs₀ hS
  have hB0 : 0 ≤ S ^ 3 / (16 * κ ^ 2) := div_nonneg (pow_nonneg hSpos.le 3) (by positivity)
  have key := fun t (ht : t ∈ Icc s₀ S) => norm_largeAU_sub_largeAU0_le_integral c hκ hs₀ hU0
    (fun t ht => norm_largeAU_le_of_mem_Icc c hκ hs₀ ht) ht
  -- Gronwall
  have hS' : S ∈ Icc s₀ S := ⟨hS, le_rfl⟩
  have hgr := ODE.add_integral_le_mul_exp_integral hwc.norm hg0c.abs
    (fun t _ => abs_nonneg _) key hS'
  have hI0 := integral_abs_largeAG0_le c hs₀ hS
  have hδU : 0 ≤ δ + U * (S ^ 3 / (16 * κ ^ 2)) := by positivity
  have hexp : Real.exp (∫ τ in s₀..S, |largeAG0 c τ|) ≤ Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀) :=
    Real.exp_le_exp.mpr hI0
  calc ‖largeAU c κ S - largeAU0 c S‖
      ≤ (δ + U * (S ^ 3 / (16 * κ ^ 2))) +
          ∫ τ in s₀..S, |largeAG0 c τ| * ‖largeAU c κ τ - largeAU0 c τ‖ := key S hS'
    _ ≤ (δ + U * (S ^ 3 / (16 * κ ^ 2))) * Real.exp (∫ τ in s₀..S, |largeAG0 c τ|) := hgr
    _ ≤ (δ + U * (S ^ 3 / (16 * κ ^ 2))) * Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀) :=
        mul_le_mul_of_nonneg_left hexp hδU
    _ = _ := by rw [hU]

/-! ### The rate along `S = 2√(κx)` -/

/-- For `x, κ > 0`, `(2√(κx))³/(16κ²) = x√x/(2√κ)`. -/
theorem cube_div_eq (x : ℝ) (hx : 0 < x) {κ : ℝ} (hκ : 0 < κ) :
    (2 * Real.sqrt (κ * x)) ^ 3 / (16 * κ ^ 2) = x * Real.sqrt x / (2 * Real.sqrt κ) := by
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [Real.sqrt_mul hκ.le]
  set a := Real.sqrt κ
  set b := Real.sqrt x
  rw [← hk, ← hxx]
  field_simp
  ring

/-- **The sharp matching rate**: `u_κ(2√(κx)) - u₀(2√(κx)) = O(κ^{-1/2})` as `κ → +∞`. -/
theorem largeAU_sub_largeAU0_isBigO (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun κ : ℝ => largeAU c κ (2 * Real.sqrt (κ * x)) - largeAU0 c (2 * Real.sqrt (κ * x)))
      =O[atTop] (fun κ : ℝ => (Real.sqrt κ)⁻¹) := by
  set A := |(c - 1) ^ 2 - 1 / 4|
  set N0 := ‖largeAU0 c 1‖ + ‖largeAU0' c 1‖
  set X := x * Real.sqrt x / 2
  obtain ⟨C0, hC0⟩ := (largeAU_sub_largeAU0_isBigO_const c 1).bound
  obtain ⟨C1, hC1⟩ := (largeAU'_sub_largeAU0'_isBigO_const c 1).bound
  set Cδ := |C0| + |C1|
  have hX0 : 0 ≤ X := by positivity
  refine Asymptotics.IsBigO.of_bound
    ((Cδ + (N0 + Cδ) * Real.exp (A + X) * X) * Real.exp A) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hC0, hC1,
    (tendsto_two_sqrt_mul x hx).eventually_ge_atTop 1] with κ hκ1 h0 h1 hS1
  have hκ : 0 < κ := by linarith
  have hsk : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ1
  have hsk0 : 0 < Real.sqrt κ := by linarith
  set S := 2 * Real.sqrt (κ * x)
  have hb := norm_largeAU_sub_largeAU0_le_sharp c hκ one_pos hS1
  simp only [div_one] at hb
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos hκ] at h0 h1
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos hsk0]
  set δ := ‖largeAU c κ 1 - largeAU0 c 1‖ + ‖largeAU' c κ 1 - largeAU0' c 1‖
  have hinv : κ⁻¹ ≤ (Real.sqrt κ)⁻¹ := by
    calc κ⁻¹ = (Real.sqrt κ)⁻¹ * (Real.sqrt κ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hκ.le]
      _ ≤ (Real.sqrt κ)⁻¹ :=
          mul_le_of_le_one_left (inv_nonneg.mpr hsk0.le) (inv_le_one_of_one_le₀ hsk)
  have hδ : δ ≤ Cδ * (Real.sqrt κ)⁻¹ := by
    have : δ ≤ Cδ * κ⁻¹ := by
      have := le_abs_self C0
      have := le_abs_self C1
      have hk0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
      simp only [δ, Cδ]
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  have hδ1 : δ ≤ Cδ := hδ.trans (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ hsk))
  have hN : ‖largeAU c κ 1‖ + ‖largeAU' c κ 1‖ ≤ N0 + Cδ := by
    have h1 := norm_le_norm_add_norm_sub' (largeAU c κ 1) (largeAU0 c 1)
    have h2 := norm_le_norm_add_norm_sub' (largeAU' c κ 1) (largeAU0' c 1)
    simp only [N0]
    linarith
  have hBeq : S ^ 3 / (16 * κ ^ 2) = X * (Real.sqrt κ)⁻¹ := by
    rw [cube_div_eq x hx hκ]
    simp only [X]
    field_simp
  have hBX : S ^ 3 / (16 * κ ^ 2) ≤ X := by
    rw [hBeq]
    exact mul_le_of_le_one_right hX0 (inv_le_one_of_one_le₀ hsk)
  have hE : Real.exp (A + S ^ 3 / (16 * κ ^ 2)) ≤ Real.exp (A + X) :=
    Real.exp_le_exp.mpr (by linarith)
  have hA0 : 0 ≤ A := abs_nonneg _
  have hN0 : 0 ≤ N0 := by positivity
  have hCδ : 0 ≤ Cδ := by positivity
  have hsi : 0 ≤ (Real.sqrt κ)⁻¹ := by positivity
  refine hb.trans ?_
  have h2 : (‖largeAU c κ 1‖ + ‖largeAU' c κ 1‖) * Real.exp (A + S ^ 3 / (16 * κ ^ 2)) *
      (S ^ 3 / (16 * κ ^ 2)) ≤ (N0 + Cδ) * Real.exp (A + X) * X * (Real.sqrt κ)⁻¹ := by
    calc (‖largeAU c κ 1‖ + ‖largeAU' c κ 1‖) * Real.exp (A + S ^ 3 / (16 * κ ^ 2)) *
          (S ^ 3 / (16 * κ ^ 2)) ≤ (N0 + Cδ) * Real.exp (A + X) * (S ^ 3 / (16 * κ ^ 2)) := by
          have hB0 : 0 ≤ S ^ 3 / (16 * κ ^ 2) := by rw [hBeq]; positivity
          gcongr
      _ = (N0 + Cδ) * Real.exp (A + X) * X * (Real.sqrt κ)⁻¹ := by rw [hBeq]; ring
  calc (δ + (‖largeAU c κ 1‖ + ‖largeAU' c κ 1‖) * Real.exp (A + S ^ 3 / (16 * κ ^ 2)) *
        (S ^ 3 / (16 * κ ^ 2))) * Real.exp A
      ≤ (Cδ * (Real.sqrt κ)⁻¹ + (N0 + Cδ) * Real.exp (A + X) * X * (Real.sqrt κ)⁻¹) *
          Real.exp A := by gcongr
    _ = (Cδ + (N0 + Cδ) * Real.exp (A + X) * X) * Real.exp A * (Real.sqrt κ)⁻¹ := by ring

/-! ### DLMF 13.8.9 -/

/-- The prefactor identity behind the Bessel form:
`√S (κx)^{(c-1)/2} e^{-x/2} 𝐌(c/2 - κ, c, x) - √S J_{c-1}(S) = 2^{1-c} (u_κ(S) - u₀(S))` with
`S = 2√(κx)`. -/
theorem largeA_besselJ_identity (c : ℝ) {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    ((Real.sqrt (2 * Real.sqrt (κ * x)) * (κ * x) ^ ((c - 1) / 2) *
          Real.exp (-(x / 2)) : ℝ) : ℂ) *
        regularizedHGFun {((c / 2 - κ : ℝ) : ℂ)} {(c : ℂ)} (x : ℂ) -
      ((Real.sqrt (2 * Real.sqrt (κ * x)) : ℝ) : ℂ) *
        besselJ ((c - 1 : ℝ) : ℂ) ((2 * Real.sqrt (κ * x) : ℝ) : ℂ) =
      ((((2 : ℝ) ^ (1 - c) : ℝ)) : ℂ) *
        (largeAU c κ (2 * Real.sqrt (κ * x)) - largeAU0 c (2 * Real.sqrt (κ * x))) := by
  have hkx : 0 < κ * x := by positivity
  have hS : 0 < 2 * Real.sqrt (κ * x) := by positivity
  have hS2 : (2 * Real.sqrt (κ * x)) ^ 2 = 4 * (κ * x) := by
    rw [mul_pow, Real.sq_sqrt hkx.le]
    norm_num
  have harg : (2 * Real.sqrt (κ * x)) ^ 2 / (4 * κ) = x := by
    rw [hS2]
    field_simp
  have hexp : (2 * Real.sqrt (κ * x)) ^ 2 / (8 * κ) = x / 2 := by
    rw [hS2]
    field_simp
    ring
  rw [largeAU0_eq c hS]
  simp only [largeAU, largeAP, largeAW, largeAParam]
  rw [harg, hexp]
  have hpre : (2 : ℝ) ^ (1 - c) * (2 * Real.sqrt (κ * x)) ^ (c - 1 / 2) =
      Real.sqrt (2 * Real.sqrt (κ * x)) * (κ * x) ^ ((c - 1) / 2) := by
    have h1 : (2 * Real.sqrt (κ * x)) ^ (c - 1 / 2) =
        Real.sqrt (2 * Real.sqrt (κ * x)) * (2 * Real.sqrt (κ * x)) ^ (c - 1) := by
      rw [show Real.sqrt (2 * Real.sqrt (κ * x)) = (2 * Real.sqrt (κ * x)) ^ (1 / 2 : ℝ) from
        Real.sqrt_eq_rpow _, ← Real.rpow_add hS]
      congr 1
      ring
    have h2 : (2 * Real.sqrt (κ * x)) ^ (c - 1) =
        (2 : ℝ) ^ (c - 1) * (κ * x) ^ ((c - 1) / 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hkx.le]
      congr 2
      ring
    have h3 : (2 : ℝ) ^ (1 - c) * (2 : ℝ) ^ (c - 1) = 1 := by
      rw [← Real.rpow_add two_pos]
      simp
    rw [h1, h2]
    linear_combination Real.sqrt (2 * Real.sqrt (κ * x)) * (κ * x) ^ ((c - 1) / 2) * h3
  have h3 : (2 : ℝ) ^ (1 - c) * (2 : ℝ) ^ (c - 1) = 1 := by
    rw [← Real.rpow_add two_pos]
    simp
  have hprec := congrArg (fun r : ℝ => (r : ℂ)) hpre
  have h3c := congrArg (fun r : ℝ => (r : ℂ)) h3
  simp only [ofReal_mul, ofReal_one] at hprec h3c ⊢
  linear_combination -((Real.exp (-(x / 2)) : ℂ) *
      regularizedHGFun {((c / 2 - κ : ℝ) : ℂ)} {(c : ℂ)} (x : ℂ) * hprec) +
    (Real.sqrt (2 * Real.sqrt (κ * x)) : ℂ) *
      besselJ ((c - 1 : ℝ) : ℂ) (((2 : ℝ) : ℂ) * (Real.sqrt (κ * x) : ℂ)) * h3c

/-- `c/2 - a → +∞` as `a → -∞`. -/
theorem tendsto_half_sub_atBot (c : ℝ) : Tendsto (fun a : ℝ => c / 2 - a) atBot atTop :=
  (tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := c / 2))).congr fun a => by ring

/-- `(c/2 - a)^{-1/2} = O(|a|^{-1/2})` as `a → -∞`. -/
theorem recip_sqrt_half_sub_isBigO (c : ℝ) :
    (fun a : ℝ => (Real.sqrt (c / 2 - a))⁻¹) =O[atBot] (fun a : ℝ => |a| ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 2) ?_
  filter_upwards [eventually_le_atBot (-|c| - 1)] with a ha
  have ha0 : a < 0 := by linarith [abs_nonneg c]
  have habs : |a| = -a := abs_of_neg ha0
  have hκ : |a| / 2 ≤ c / 2 - a := by
    rw [habs]
    have := neg_abs_le c
    linarith
  have hapos : 0 < |a| := by rw [habs]; linarith
  have hκpos : 0 < c / 2 - a := lt_of_lt_of_le (by positivity) hκ
  have hinv : (c / 2 - a)⁻¹ ≤ 2 * |a|⁻¹ :=
    calc (c / 2 - a)⁻¹ ≤ (|a| / 2)⁻¹ := inv_anti₀ (by positivity) hκ
      _ = 2 * |a|⁻¹ := by field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hκpos),
    abs_of_pos (Real.rpow_pos_of_pos hapos _), Real.rpow_neg hapos.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hinv

/-- **DLMF 13.8.9**: as `a → -∞` with `c` fixed and fixed `x > 0`,
`𝐌(a, c, x) = e^{x/2} ((c/2 - a)x)^{1/2 - c/2} (J_{c-1}(S) + env J_{c-1}(S) O(|a|^{-1/2}))`
with `S = √(2x(c - 2a))`. This is stronger than DLMF, which assumes `b ≥ 1`: here
`𝐌 = M/Γ(c)` is the regularized function and `c` is any real number. Since
`env J_{c-1}(S) ≍ S^{-1/2}` as `S → ∞`, the error term is written as `O(S^{-1/2} |a|^{-1/2})`. -/
@[dlmf 13.8.E9]
theorem regularizedConfluent_atBot_besselJ_isBigO (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ => ((((c / 2 - a) * x) ^ ((c - 1) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
          regularizedHGFun {(a : ℂ)} {(c : ℂ)} (x : ℂ) -
        besselJ ((c - 1 : ℝ) : ℂ) ((Real.sqrt (2 * x * (c - 2 * a)) : ℝ) : ℂ))
      =O[atBot] (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) *
        |a| ^ (-(1 / 2 : ℝ))) := by
  have hκ := tendsto_half_sub_atBot c
  have h := ((largeAU_sub_largeAU0_isBigO c hx).comp_tendsto hκ).const_mul_left
    ((((2 : ℝ) ^ (1 - c) : ℝ)) : ℂ)
  have hr : (fun a : ℝ => ((Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      =O[atBot] (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ))) :=
    Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards with a
      rw [Complex.norm_real, one_mul])
  have h2 := hr.mul (h.trans (recip_sqrt_half_sub_isBigO c))
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [hκ.eventually (eventually_gt_atTop 0)] with a ha
  obtain ⟨κ, rfl⟩ : ∃ κ, a = c / 2 - κ := ⟨c / 2 - a, by ring⟩
  have hk : c / 2 - (c / 2 - κ) = κ := by ring
  simp only [Function.comp_apply, hk] at ha ⊢
  have hkx : 0 < κ * x := by positivity
  have hSeq : Real.sqrt (2 * x * (c - 2 * (c / 2 - κ))) = 2 * Real.sqrt (κ * x) := by
    rw [show 2 * x * (c - 2 * (c / 2 - κ)) = 2 ^ 2 * (κ * x) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hSeq]
  have hid := largeA_besselJ_identity c ha hx
  set S := 2 * Real.sqrt (κ * x)
  have hS : 0 < S := by positivity
  have hsS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hrp : S ^ (-(1 / 2 : ℝ)) = (Real.sqrt S)⁻¹ := by
    rw [Real.rpow_neg hS.le, Real.sqrt_eq_rpow]
  have key : (((κ * x) ^ ((c - 1) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
        regularizedHGFun {((c / 2 - κ : ℝ) : ℂ)} {(c : ℂ)} (x : ℂ) -
      besselJ ((c - 1 : ℝ) : ℂ) (S : ℂ) =
      (((Real.sqrt S)⁻¹ : ℝ) : ℂ) * (((((2 : ℝ) ^ (1 - c) : ℝ)) : ℂ) *
        (largeAU c κ S - largeAU0 c S)) := by
    rw [← hid]
    have hs' : ((Real.sqrt S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsS.ne'
    push_cast
    field_simp
  rw [hrp, key]

end DLMF.Confluent
