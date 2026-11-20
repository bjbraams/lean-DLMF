/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.Filter.AtTopBot.Interval
import DLMFMathlib.Algebra.BigOperators
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Alternating Gaussian Poisson summation

The symmetric alternating Gaussian sums with positive real rate or complex rate
in the right half-plane are bounded by the terminal term and the total variation
of the Gaussian. Their limit is the sum over the half-integer frequencies, with
the principal square-root prefactor.

The half-integer Gaussian with positive real rate has each finite sum bounded
by the square-root scale. The proof uses Mathlib's Jacobi theta transformation
`Complex.tsum_exp_neg_quadratic` and the exact pairing of the frequencies.
-/

public noncomputable section

open Complex Filter Finset Set
open scoped Topology

namespace Complex

/-- An alternating Gaussian partial sum is bounded by its terminal term and total variation. -/
theorem norm_sum_alternating_gaussian_le {a : ℂ} (ha : 0 < a.re) (N : ℕ) :
    ‖∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ j *
      exp (-a * (j : ℂ) ^ 2)‖ ≤ 1 + ‖a‖ / a.re := by
  let F : ℝ → ℂ := fun x => exp (-a * (x : ℂ) ^ 2)
  let M : ℝ → ℝ := fun x => Real.exp (-a.re * x ^ 2)
  let c := ‖a‖ / a.re
  have hnorm (x : ℝ) : ‖F x‖ = M x := by
    dsimp only [F, M]
    rw [show -a * (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) * (-a) by push_cast; ring,
      Complex.norm_exp, re_ofReal_mul, neg_re]
    congr 1
    ring
  have hbound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      ‖F y - F x‖ ≤ c * (M x - M y) := by
    let f : ℝ → ℂ := fun t => (-2 * a * (t : ℂ)) * F t
    let g : ℝ → ℝ := fun t => (2 * ‖a‖ * t) * M t
    have hd (t : ℝ) : HasDerivAt F (f t) t := by
      have h := (((hasDerivAt_id (t : ℂ)).pow 2).const_mul (-a)).cexp.comp_ofReal
      have hfun : (fun x : ℝ => exp (-a * (id ^ 2) (x : ℂ))) = F := by
        funext x
        simp only [F, Pi.pow_apply, id_eq]
      rw [hfun] at h
      convert h using 1
      simp only [f, F, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply]
      ring
    have hm (t : ℝ) : HasDerivAt (fun t => -(c * M t)) (g t) t := by
      have h := (((hasDerivAt_id t).pow 2).const_mul (-a.re)).exp.const_mul (-c)
      convert h using 1
      · simp [M, neg_mul]
      · simp only [g, M, c, id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        field_simp [ha.ne']
    have hf : Continuous f := by unfold f F; fun_prop
    have hg : Continuous g := by unfold g M; fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hf.intervalIntegrable x y)]
    calc
      _ ≤ ∫ t in x..y, g t := by
        apply intervalIntegral.norm_integral_le_of_norm_le hxy _ (hg.intervalIntegrable x y)
        apply Eventually.of_forall
        intro t ht
        have ht₀ : 0 ≤ t := hx.trans ht.1.le
        simp [f, g, hnorm, norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hm t)
          (hg.intervalIntegrable x y)]
        ring
  have hsym (N : ℕ) :
      (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ j * exp (-a * (j : ℂ) ^ 2)) =
      (-1 : ℂ) ^ N * F N + ∑ j ∈ range N, (-1 : ℂ) ^ j * (F j - F (j + 1)) := by
    rw [sum_Icc_neg_natCast_eq_sum_range]
    have hsign (j : ℤ) : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
      rcases Int.even_or_odd j with hj | hj
      · rw [hj.neg.neg_one_zpow, hj.neg_one_zpow]
      · rw [hj.neg.neg_one_zpow, hj.neg_one_zpow]
    simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, exp_zero, zpow_zero,
      one_mul, Int.cast_neg, neg_sq, hsign, Int.cast_add, Int.cast_one, Int.cast_natCast]
    induction N with
    | zero => simp [F]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, ← add_assoc, ih, pow_succ]
      have hpow : (-1 : ℂ) ^ ((N : ℤ) + 1) = (-1 : ℂ) ^ N * -1 := by
        rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
      rw [hpow]
      simp only [Nat.cast_succ, F, ofReal_add, ofReal_one, ofReal_natCast]
      ring_nf
  have hnorm1 (x : ℝ) : M x ≤ 1 := by
    dsimp only [M]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (sq_nonneg x))
  have htel : (∑ j ∈ range N, c * (M (j : ℝ) - M (j + 1))) = c * (1 - M N) := by
    rw [← Finset.mul_sum]
    have hh : (∑ j ∈ range N, (M (j : ℝ) - M (j + 1))) = M 0 - M N := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        Finset.sum_range_sub' (fun n : ℕ => M (n : ℝ)) N
    rw [hh]
    simp [M]
  rw [hsym]
  calc
    _ ≤ M N + ∑ j ∈ range N, ‖(-1 : ℂ) ^ j * (F j - F (j + 1))‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm]
      exact add_le_add_right (norm_sum_le _ _) _
    _ ≤ M N + ∑ j ∈ range N, c * (M (j : ℝ) - M (j + 1)) := by
      gcongr with j _
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_sub_rev]
      exact hbound j (j + 1) (Nat.cast_nonneg j) (le_add_of_nonneg_right zero_le_one)
    _ ≤ 1 + c := by
      rw [htel]
      have hm : 0 ≤ M N := (Real.exp_pos _).le
      have hc : 0 ≤ c := div_nonneg (norm_nonneg _) ha.le
      nlinarith only [hnorm1 (N : ℝ), mul_nonneg hc hm]


/-- Shifted Gaussians at nonnegative integer samples have summable norms. -/
theorem summable_norm_gaussian_nat {a : ℂ} (ha : 0 < a.re) (b : ℝ) :
    Summable (fun n : ℕ => ‖Complex.exp (-a * ((n : ℂ) + b) ^ 2)‖) := by
  have hs : Summable (fun n : ℕ => Real.exp (-(a.re / 4) * n)) := by
    simpa only [mul_comm] using
      (Real.summable_exp_nat_mul_iff (a := -(a.re / 4))).mpr (by linarith)
  refine hs.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1 : ℝ) (2 * |b|))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : max (1 : ℝ) (2 * |b|) ≤ n := hN.trans (Nat.cast_le.mpr hn)
  have hnl : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn0
  have hn' : -(n : ℝ) / 2 ≤ b := by
    linarith [(le_max_right (1 : ℝ) (2 * |b|)).trans hn0, neg_abs_le b]
  rw [norm_norm, ← ofReal_natCast, ← ofReal_add, ← ofReal_pow,
    mul_comm, Complex.norm_exp, re_ofReal_mul, neg_re]
  refine Real.exp_le_exp.mpr ?_
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (n : ℝ) / 2)
      (by linarith : 0 ≤ (n : ℝ) + b)).mpr (by linarith : (n : ℝ) / 2 ≤ n + b)
  have hnp : (n : ℝ) ≤ n ^ 2 := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hnl)]
  have hnp' : (n : ℝ) / 4 ≤ ((n : ℝ) + b) ^ 2 := by nlinarith only [hsq, hnp]
  nlinarith only [mul_le_mul_of_nonneg_left hnp' ha.le]

/-- Poisson summation exchanges a Gaussian with alternating sign for the half-shifted Gaussian. -/
theorem tsum_alternating_gaussian_eq {a : ℂ} (ha : 0 < a.re) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * exp (-a * (j : ℂ) ^ 2)) =
      2 / (a / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) *
        ∑' k : ℕ, exp (-(Real.pi : ℂ) ^ 2 / a * ((k : ℂ) + 1 / 2) ^ 2) := by
  let a' : ℂ := a / (Real.pi : ℂ)
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha0 : a ≠ 0 := fun h => by simp only [h, zero_re, lt_self_iff_false] at ha
  have ha' : 0 < a'.re := by
    dsimp only [a']
    rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, re_ofReal_mul]
    exact mul_pos (inv_pos.mpr Real.pi_pos) ha
  have he := Complex.tsum_exp_neg_quadratic ha' (-I / 2)
  have hl (j : ℤ) : exp (-(Real.pi : ℂ) * a' * (j : ℂ) ^ 2 +
      2 * Real.pi * (-I / 2) * j) = (-1 : ℂ) ^ j * exp (-a * (j : ℂ) ^ 2) := by
    have he' : exp (2 * (Real.pi : ℂ) * (-I / 2) * j) = (-1 : ℂ) ^ j := by
      rw [show 2 * (Real.pi : ℂ) * (-I / 2) * j = (j : ℂ) * -(Real.pi * I) by ring,
        exp_int_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
    rw [exp_add, he', mul_comm]
    congr 2
    dsimp only [a']
    field_simp
  have hshift : I * (-I / 2) = (1 / 2 : ℂ) := by
    rw [← mul_div_assoc, mul_neg, ← pow_two, I_sq, neg_neg]
  have haform : -(Real.pi : ℂ) / a' = -(Real.pi : ℂ) ^ 2 / a := by
    dsimp only [a']
    field_simp
  simp only [hl, hshift, haform] at he
  let d : ℂ := (Real.pi : ℂ) ^ 2 / a
  let f : ℤ → ℂ := fun j => exp (-d * ((j : ℂ) + 1 / 2) ^ 2)
  have hd : 0 < d.re := by
    rw [show d = ((Real.pi ^ 2 : ℝ) : ℂ) * a⁻¹ by dsimp only [d]; push_cast; ring,
      re_ofReal_mul, inv_re]
    exact mul_pos (sq_pos_of_pos Real.pi_pos) (div_pos ha (normSq_pos.mpr ha0))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · have hs := (summable_norm_gaussian_nat hd (1 / 2)).of_norm
      simpa only [f, Int.cast_natCast, ofReal_div, ofReal_one, ofReal_ofNat] using hs
    · have hn (j : ℕ) : f (-(j : ℤ)) = exp (-d * ((j : ℂ) + (- (1 / 2 : ℝ) : ℝ)) ^ 2) := by
        dsimp only [f]
        push_cast
        rw [show -(j : ℂ) + 1 / 2 = -((j : ℂ) + -(1 / 2)) by ring, neg_sq]
      simp_rw [hn]
      exact (summable_norm_gaussian_nat hd (-(1 / 2))).of_norm
  have hpair (k : ℕ) : f (-(k : ℤ) - 1) = f k := by
    dsimp only [f]
    push_cast
    rw [show -(k : ℂ) - 1 + 1 / 2 = -((k : ℂ) + 1 / 2) by ring, neg_sq]
  have hts : (∑' j : ℤ, f j) = 2 * ∑' k : ℕ, f k := by
    rw [← tsum_nat_add_neg_add_one hf]
    have hn (k : ℕ) : -(↑k + 1 : ℤ) = -(k : ℤ) - 1 := by omega
    simp_rw [hn, hpair, ← two_mul, tsum_mul_left]
  rw [show (∑' j : ℤ, exp (-(Real.pi : ℂ) ^ 2 / a * ((j : ℂ) + 1 / 2) ^ 2)) =
      ∑' j : ℤ, f j by simp only [f, d, neg_div], hts] at he
  rw [he]
  have hfun : (fun k : ℕ => f k) =
      fun k : ℕ => exp (-(Real.pi : ℂ) ^ 2 / a * ((k : ℂ) + 1 / 2) ^ 2) := by
    funext k
    simp only [f, d, Int.cast_natCast, neg_div]
  rw [hfun]
  ring


/-- The symmetric alternating Gaussian sums converge to the absolutely convergent sum. -/
theorem tendsto_sum_alternating_gaussian {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun N : ℕ => ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ j *
      exp (-a * (j : ℂ) ^ 2)) atTop
      (𝓝 (∑' j : ℤ, (-1 : ℂ) ^ j * exp (-a * (j : ℂ) ^ 2))) := by
  have hn (j : ℤ) : ‖(-1 : ℂ) ^ j‖ = 1 := by simp [norm_zpow]
  have h : Summable (fun j : ℤ => (-1 : ℂ) ^ j * exp (-a * (j : ℂ) ^ 2)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have hg := summable_norm_gaussian_nat ha 0
    constructor <;> apply Summable.of_norm <;> simpa only [norm_mul, hn, one_mul, Int.cast_natCast,
      Int.cast_neg, neg_sq, ofReal_zero, add_zero] using hg
  exact h.hasSum.comp (Finset.tendsto_Icc_neg (R := ℤ))

end Complex

namespace Real

/-- The positive half-shifted Gaussian sum is bounded by the square-root Poisson scale. -/
theorem sum_gaussian_half_shift_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ k ∈ range N, Real.exp (-Real.pi ^ 2 / a * ((k : ℝ) + 1 / 2) ^ 2)) ≤
      Real.sqrt (a / Real.pi) := by
  let S : ℂ := ∑' j : ℤ, (-1 : ℂ) ^ j * Complex.exp (-(a : ℂ) * (j : ℂ) ^ 2)
  let F : ℕ → ℝ := fun k => Real.exp (-Real.pi ^ 2 / a * ((k : ℝ) + 1 / 2) ^ 2)
  have hac : 0 < (a : ℂ).re := by simpa only [ofReal_re] using ha
  have hb : ‖S‖ ≤ 2 := by
    apply le_of_tendsto (tendsto_sum_alternating_gaussian hac).norm
    apply Eventually.of_forall
    intro n
    have h := norm_sum_alternating_gaussian_le hac n
    simpa only [norm_real, Real.norm_of_nonneg ha.le, ofReal_re, div_self ha.ne',
      one_add_one_eq_two] using h
  have he := tsum_alternating_gaussian_eq hac
  have hd : 0 < ((Real.pi ^ 2 / a : ℝ) : ℂ).re := by
    rw [ofReal_re]; positivity
  have hnorm (k : ℕ) :
      ‖Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * ((k : ℂ) + (1 / 2 : ℝ)) ^ 2)‖ = F k := by
    rw [← ofReal_natCast, ← ofReal_add, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul,
      ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [F]
    rw [neg_div]
  have hs : Summable F := (summable_norm_gaussian_nat hd (1 / 2)).congr hnorm
  have hroot : (0 : ℝ) < Real.sqrt (a / Real.pi) := by positivity
  have hcast : ((Real.sqrt (a / Real.pi) : ℝ) : ℂ) = ((a : ℂ) / Real.pi) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity), ofReal_div, ofReal_div,
      ofReal_one, ofReal_ofNat]
  have hval : ∑' k : ℕ, Complex.exp (-(Real.pi : ℂ) ^ 2 / (a : ℂ) * ((k : ℂ) + 1 / 2) ^ 2) =
      ((∑' k : ℕ, F k) : ℝ) := by
    rw [ofReal_tsum]
    congr 1
    funext k
    dsimp only [F]
    push_cast
    rfl
  rw [← hcast, hval] at he
  have hsum0 : 0 ≤ ∑' k : ℕ, F k := tsum_nonneg fun _ => (Real.exp_pos _).le
  have he' : S = (((2 / Real.sqrt (a / Real.pi)) * ∑' k : ℕ, F k : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_div, ofReal_ofNat]
    exact he
  rw [he', norm_real, Real.norm_of_nonneg (by positivity)] at hb
  exact (hs.sum_le_tsum _ (fun k _ => (Real.exp_pos _).le)).trans
    (by rwa [← mul_div_right_comm, div_le_iff₀ hroot, mul_le_mul_iff_right₀ two_pos] at hb)


end Real
