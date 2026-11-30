/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.ExponentialIntegrals
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.ExponentialIntegral.RealBoundsAndIntegrals
import DLMF.Confluent.ExpIntegral
import DLMF.Confluent.IncompleteGamma

/-!
# The enveloping exponential-integral expansion

Temme, *Special Functions* (1996), Chapter 2, equation (2.4), pages 31–32. The factorial expansion
is divergent at every fixed positive
argument, although every finite truncation has a signed first-omitted-term bound.
The divergence argument uses Mathlib's `FloorSemiring.tendsto_pow_div_factorial_atTop`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology

namespace DLMF.Confluent.Real

/-- The real scaled exponential integral `x exp(x) E₁(x)` for positive `x`.
Temme (2.4). -/
@[expose]
def envelopingExpIntegral (x : ℝ) : ℝ :=
  x * _root_.Real.exp x * (expIntegralE 1 x).re

/-- The exact ordinary integral remainder in the factorial expansion.
Temme (2.4). -/
@[expose]
def envelopingExpIntegralRemainder (N : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ N * N.factorial * x * _root_.Real.exp x *
    ∫ t : ℝ in Ioi x, _root_.Real.exp (-t) * t ^ (-((N : ℝ) + 1))

/-- The defining scaled exponential integral. -/
theorem envelopingExpIntegral_def (x : ℝ) :
    envelopingExpIntegral x = x * _root_.Real.exp x * (expIntegralE 1 x).re := rfl

/-- The defining actual integral remainder. -/
theorem envelopingExpIntegralRemainder_def (N : ℕ) (x : ℝ) :
    envelopingExpIntegralRemainder N x =
      (-1 : ℝ) ^ N * N.factorial * x * _root_.Real.exp x *
        ∫ t : ℝ in Ioi x, _root_.Real.exp (-t) * t ^ (-((N : ℝ) + 1)) := rfl

/-- The book's improper integral is the existing exponential integral.
Temme (2.4). -/
theorem envelopingExpIntegral_eq_integral {x : ℝ} (hx : 0 < x) :
    envelopingExpIntegral x = x * _root_.Real.exp x *
      ∫ t : ℝ in Ioi x, _root_.Real.exp (-t) / t := by
  rw [envelopingExpIntegral, expIntegralE_one_eq_integral hx, ofReal_re]

/-- The integral in the factorial remainder is a real generalized exponential integral. -/
theorem envelopingExpIntegralRemainder_eq_expIntegralE (N : ℕ) {x : ℝ} (hx : 0 < x) :
    envelopingExpIntegralRemainder N x =
      (-1 : ℝ) ^ N * N.factorial / x ^ N *
        (x * _root_.Real.exp x * (expIntegralE (N + 1) x).re) := by
  have hg : upperIncompleteGamma (-(N : ℂ)) x =
      ((∫ t : ℝ in Ioi x, _root_.Real.exp (-t) * t ^ (-((N : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [upperIncompleteGamma_eq_integral _ hx, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    have ht0 : 0 ≤ t := (hx.trans ht).le
    rw [show -(N : ℂ) - 1 = ((-((N : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow ht0]
    push_cast
    ring
  have he : (expIntegralE (N + 1) x).re =
      x ^ N * ∫ t : ℝ in Ioi x, _root_.Real.exp (-t) * t ^ (-((N : ℝ) + 1)) := by
    rw [expIntegralE, add_sub_cancel_right, cpow_natCast,
      show (1 - ((N : ℂ) + 1)) = -(N : ℂ) by ring, hg]
    simp only [← ofReal_pow, ← ofReal_mul, ofReal_re]
  rw [he, envelopingExpIntegralRemainder]
  field_simp

/-- The exact finite factorial expansion with its ordinary integral remainder.
Temme (2.4). -/
theorem envelopingExpIntegral_eq_sum_add_remainder (N : ℕ) {x : ℝ} (hx : 0 < x) :
    envelopingExpIntegral x =
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * n.factorial / x ^ n) +
        envelopingExpIntegralRemainder N x := by
  have h := expIntegralE_exact_remainder 1 (ofReal_ne_zero.mpr hx.ne') N
  have hsum : (∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * DLMF.Hypergeometric.pochhammer 1 k / (x : ℂ) ^ k) =
      ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * k.factorial / x ^ k : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _hk
    rw [DLMF.Hypergeometric.pochhammer_nat_one]
  rw [hsum, DLMF.Hypergeometric.pochhammer_nat_one] at h
  have hcoeff : (-1 : ℂ) ^ N * (N.factorial : ℂ) / (x : ℂ) ^ N =
      (((-1 : ℝ) ^ N * N.factorial / x ^ N : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff] at h
  have hr := congrArg Complex.re h
  simp only [← ofReal_neg, ← ofReal_exp, ← ofReal_div, ← ofReal_mul,
    add_re, mul_re, ofReal_re, ofReal_im] at hr
  rw [envelopingExpIntegral, envelopingExpIntegralRemainder_eq_expIntegralE N hx]
  have hex : _root_.Real.exp x * _root_.Real.exp (-x) = 1 := by
    rw [← _root_.Real.exp_add]
    simp
  field_simp at hr ⊢
  linear_combination _root_.Real.exp x * hr +
    (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * n.factorial / x ^ n) * x ^ N * hex

/-- Every finite remainder has the sign of its first omitted term, strictly.
Temme (2.4). -/
theorem envelopingExpIntegralRemainder_sign (N : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ N * envelopingExpIntegralRemainder N x := by
  rw [envelopingExpIntegralRemainder_eq_expIntegralE N hx]
  have he := GeneralizedExpIntegral.expIntegralE_re_pos (p := (N : ℝ) + 1)
    (by positivity) hx
  push_cast at he
  have hs : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * (N.factorial / x ^ N *
        (x * _root_.Real.exp x * (expIntegralE (N + 1) x).re)) := by ring
    _ = N.factorial / x ^ N * (x * _root_.Real.exp x *
        (expIntegralE (N + 1) x).re) := by rw [hs, one_mul]
    _ > 0 := by positivity

/-- The absolute remainder is at most the first omitted term.
Temme (2.4). -/
theorem abs_envelopingExpIntegralRemainder_le (N : ℕ) {x : ℝ} (hx : 0 < x) :
    |envelopingExpIntegralRemainder N x| ≤ N.factorial / x ^ N := by
  have he := GeneralizedExpIntegral.expIntegralE_re_pos (p := (N : ℝ) + 1)
    (by positivity) hx
  push_cast at he
  have hu := (GeneralizedExpIntegral.expIntegralE_rational_bounds
    (n := N + 1) (by omega) hx).2
  have hden : x + ((N + 1 : ℕ) : ℝ) - 1 = x + N := by push_cast; ring
  rw [hden] at hu
  have hb : x * _root_.Real.exp x * (expIntegralE (N + 1) x).re ≤ 1 := by
    have hq : 1 / (x + N) ≤ 1 / x :=
      one_div_le_one_div_of_le hx (le_add_of_nonneg_right N.cast_nonneg)
    have hu' := mul_le_mul_of_nonneg_left (hu.trans hq) hx.le
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div_cancel hx.ne', mul_assoc] using hu'
  rw [envelopingExpIntegralRemainder_eq_expIntegralE N hx, abs_mul, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Nat.cast_pos.mpr N.factorial_pos), abs_of_pos (pow_pos hx N),
    abs_of_pos (by positivity : 0 < x * _root_.Real.exp x * (expIntegralE (N + 1) x).re)]
  exact mul_le_of_le_one_right (by positivity) hb

/-- The factorial series is a complete asymptotic expansion at positive infinity.
Temme (2.4). -/
theorem hasAsymptoticExpansion_envelopingExpIntegral :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => x ^ (-(n : ℝ)))
      (fun n : ℕ => (-1 : ℝ) ^ n * n.factorial) envelopingExpIntegral := by
  intro N
  have hsum (x : ℝ) (hx : 0 < x) :
      (∑ n ∈ Finset.range N, x ^ (-(n : ℝ)) •
        ((-1 : ℝ) ^ n * n.factorial)) =
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * n.factorial / x ^ n := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [smul_eq_mul, _root_.Real.rpow_neg hx.le, _root_.Real.rpow_natCast]
    ring
  apply IsBigO.of_bound (N.factorial : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [hsum x hx, envelopingExpIntegral_eq_sum_add_remainder N hx, add_sub_cancel_left]
  simpa only [_root_.Real.norm_eq_abs, _root_.Real.rpow_neg hx.le, _root_.Real.rpow_natCast,
    abs_inv, abs_pow, abs_of_pos hx, div_eq_mul_inv] using
      abs_envelopingExpIntegralRemainder_le N hx

/-- At every fixed positive argument the factorial terms fail to tend to zero;
consequently their natural ordered series diverges. Temme (2.4). -/
theorem not_tendsto_envelopingExpIntegral_terms {x : ℝ} (hx : 0 < x) :
    ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * n.factorial / x ^ n) atTop (𝓝 0) := by
  intro h
  have hz := h.norm.mul (FloorSemiring.tendsto_pow_div_factorial_atTop x)
  have he : ∀ n : ℕ, ‖(-1 : ℝ) ^ n * n.factorial / x ^ n‖ *
      (x ^ n / n.factorial) = 1 := by
    intro n
    simp only [_root_.Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ _),
      abs_of_pos hx]
    field_simp
  simp only [norm_zero, zero_mul, he] at hz
  exact zero_ne_one (tendsto_nhds_unique hz tendsto_const_nhds)

end DLMF.Confluent.Real
