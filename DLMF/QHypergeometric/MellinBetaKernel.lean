/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.QSeries.Basic.ProductAnalyticity
public import Mathlib.Analysis.MellinTransform
public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Pochhammer
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.BetaHalfLine
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Mellin transform of the shifted-factorial quotient

For a real base `0 < q < 1`, the kernel of DLMF 17.13.3 is the quotient
`(-t q^s;q)_∞ / (-t;q)_∞`. Its partial fractions follow by summing a geometric
series and a q-binomial series in either order, then extending to the open
right half-plane. Vanishing q-binomial moments give the decay required for
Mellin convergence on `0 < Re a < Re s`.

## Main results

* `mellinConvergent_and_analyticAt_kernel`: convergence and holomorphy on the open strip.
* `sin_mul_mellin_kernel`: the Mellin product formula multiplied by `sin (π a)`.
  The formula is first obtained on `0 < a < 1` using Euler's beta integral,
  then continued on the strip by the identity theorem.
-/

public noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped Topology Asymptotics
open DLMF.QSeries

namespace DLMF.QHypergeometric.MellinBeta

/-- The shifted-factorial ratio in the ordinary Mellin q-beta integral. -/
@[expose]
def kernel (q : ℝ) (p : ℂ) (t : ℝ) : ℂ :=
  qPochhammerInf (-(p * (t : ℂ))) q / qPochhammerInf (-(t : ℂ)) q

/-- The defining formula of `kernel`. -/
theorem kernel_def (q : ℝ) (p : ℂ) (t : ℝ) :
    kernel q p t = qPochhammerInf (-(p * (t : ℂ))) q / qPochhammerInf (-(t : ℂ)) q := rfl

/-- The coefficients of the partial fractions of the shifted-factorial ratio. -/
private def coefficient (q p : ℂ) (n : ℕ) : ℂ :=
  qPochhammer (q / p) q n / qPochhammer q q n * p ^ n

/-- The ratio of finite shifted factorials is bounded. -/
private theorem norm_coefficientFactor_le {q p : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖qPochhammer (q / p) q n / qPochhammer q q n‖ ≤ C := by
  let f (n : ℕ) := qPochhammer (q / p) q n / qPochhammer q q n
  have ht : Tendsto f atTop (𝓝 (qPochhammerInf (q / p) q / qPochhammerInf q q)) :=
    (tendsto_qPochhammer hq).div (tendsto_qPochhammer hq)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
  exact ⟨max C 0, le_max_right _ _, fun n => (hC ⟨n, rfl⟩).trans (le_max_left _ _)⟩

/-- The partial-fraction coefficients have a geometric bound. -/
private theorem norm_coefficient_le {q p : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coefficient q p n‖ ≤ C * ‖p‖ ^ n := by
  obtain ⟨C, hC, h⟩ := norm_coefficientFactor_le (p := p) hq
  refine ⟨C, hC, fun n => ?_⟩
  rw [coefficient, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

/-- The denominator of each partial fraction has norm at least one on the right half-plane. -/
private theorem one_le_norm_add_mul_pow {q : ℝ} (hq0 : 0 ≤ q) {t : ℂ} (ht : 0 ≤ t.re)
    (n : ℕ) : 1 ≤ ‖1 + t * (q : ℂ) ^ n‖ := by
  have h : 1 ≤ (1 + t * (q : ℂ) ^ n).re := by
    rw [← ofReal_pow, add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linarith [mul_nonneg ht (pow_nonneg hq0 n)]
  exact h.trans (Complex.re_le_norm _)

/-- Summing geometric rows and q-binomial columns gives the partial fractions near zero. -/
private theorem ratio_eq_tsum_div_of_norm_lt_one {q p t : ℂ} (hq : ‖q‖ < 1)
    (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (ht : ‖t‖ < 1) :
    qPochhammerInf (-(p * t)) q / qPochhammerInf (-t) q =
      qPochhammerInf p q / qPochhammerInf q q *
        ∑' n : ℕ, coefficient q p n / (1 + t * q ^ n) := by
  let F : ℕ × ℕ → ℂ := fun ij => coefficient q p ij.1 * ((-t) * q ^ ij.1) ^ ij.2
  obtain ⟨C, hC, hcoeff⟩ := norm_coefficient_le (p := p) hq
  have hF : Summable F := by
    have hbound := ((summable_geometric_of_lt_one (norm_nonneg p) hp).mul_left C).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg t) ht) (fun n => by positivity)
      (fun n => by positivity)
    refine hbound.of_norm_bounded fun ⟨i, j⟩ => ?_
    dsimp only [F]
    rw [norm_mul, norm_pow, norm_mul, norm_neg, norm_pow]
    refine mul_le_mul (hcoeff i) (pow_le_pow_left₀ (by positivity) ?_ j) (by positivity)
      (by positivity)
    simpa only [mul_comm ‖t‖] using mul_le_of_le_one_left (norm_nonneg t)
      (pow_le_one₀ (norm_nonneg q) hq.le : ‖q‖ ^ i ≤ 1)
  have hrow (i : ℕ) : HasSum (fun j : ℕ => F (i, j))
      (coefficient q p i / (1 + t * q ^ i)) := by
    have hnorm := norm_mul_pow_lt_one (norm_neg t ▸ ht) hq i
    simpa only [F, neg_mul, sub_neg_eq_add, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hnorm).mul_left (coefficient q p i)
  have hcol (j : ℕ) : HasSum (fun i : ℕ => (F ∘ Prod.swap) (j, i))
      ((-t) ^ j * (qPochhammerInf (q * q ^ j) q / qPochhammerInf (p * q ^ j) q)) := by
    have hnorm := norm_mul_pow_lt_one hp hq j
    have hqB : (q / p) * (p * q ^ j) = q * q ^ j := by field_simp
    have h := (summable_q_binomial_series (a := q / p) hq hnorm).hasSum
    rw [← q_binomial_theorem hq hnorm, hqB] at h
    refine (h.mul_left ((-t) ^ j)).congr_fun fun i => ?_
    simp only [F, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, coefficient,
      mul_pow, ← pow_mul, Nat.mul_comm i j]
    ring
  have he := (hF.hasSum.prod_fiberwise hrow).tsum_eq
  have he' : HasSum (F ∘ Prod.swap) (∑' ij, F ij) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum
  rw [he, ← (he'.prod_fiberwise hcol).tsum_eq, ← tsum_mul_left]
  rw [show -(p * t) = p * (-t) by ring, q_binomial_theorem hq (norm_neg t ▸ ht)]
  apply tsum_congr
  intro j
  have hqJ := qPochhammerInf_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hq hq j) hq
  have hpJ := qPochhammerInf_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hp hq j) hq
  have hfq := qPochhammer_self_ne_zero hq j
  have eQ := qPochhammerInf_mul_qPochhammer hq (a := q) j
  have eP := qPochhammerInf_mul_qPochhammer hq (a := p) j
  rw [eP, eQ] at *
  generalize qPochhammerInf (q * q ^ j) q = A at *
  generalize qPochhammerInf (p * q ^ j) q = B at *
  generalize qPochhammer q q j = a at *
  generalize qPochhammer p q j = b at *
  field_simp

/-- The partial fractions converge normally on the right half-plane, extending the identity
from its intersection with the unit disk. -/
private theorem ratio_eq_tsum_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {p t : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (ht : 0 < t.re) :
    qPochhammerInf (-(p * t)) q / qPochhammerInf (-t) q =
      qPochhammerInf p q / qPochhammerInf (q : ℂ) q *
        ∑' n : ℕ, coefficient q p n / (1 + t * (q : ℂ) ^ n) := by
  have hq : ‖(q : ℂ)‖ < 1 := by simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  let U : Set ℂ := {z | 0 < z.re}
  let L (z : ℂ) := qPochhammerInf (-(p * z)) q / qPochhammerInf (-z) q
  let R (z : ℂ) := qPochhammerInf p q / qPochhammerInf (q : ℂ) q *
    ∑' n : ℕ, coefficient q p n / (1 + z * (q : ℂ) ^ n)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ L U := by
    intro z hz
    have hP := analyticOnNhd_qPochhammerInf hq
    have hn : qPochhammerInf (-z) q ≠ 0 := qPochhammerInf_ne_zero hq fun n => by
      simp only [neg_mul, sub_neg_eq_add]
      exact norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_add_mul_pow hq0.le hz.le n))
    exact ((hP _ (mem_univ _)).comp (by fun_prop)).div
      ((hP _ (mem_univ _)).comp (by fun_prop)) hn
  have hR : AnalyticOnNhd ℂ R U := by
    obtain ⟨C, _, hc⟩ := norm_coefficient_le (p := p) hq
    refine (DifferentiableOn.const_mul ?_ _).analyticOnNhd hU
    refine differentiableOn_tsum_of_summable_norm (F := fun n z =>
      coefficient q p n / (1 + z * (q : ℂ) ^ n))
      ((summable_geometric_of_lt_one (norm_nonneg p) hp).mul_left C) ?_ hU ?_
    · intro n z hz
      have hn : 1 + z * (q : ℂ) ^ n ≠ 0 :=
        norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_add_mul_pow hq0.le hz.le n))
      exact (show DifferentiableAt ℂ (fun z => coefficient q p n / (1 + z * (q : ℂ) ^ n)) z by
        fun_prop).differentiableWithinAt
    · intro n z hz
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) (one_le_norm_add_mul_pow hq0.le hz.le n)).trans (hc n)
  have hx : (1 / 2 : ℂ) ∈ U := by change 0 < ((1 / 2 : ℂ)).re; norm_num [Complex.div_re]
  have hxn : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]
  have hEq : L =ᶠ[𝓝 (1 / 2 : ℂ)] R := by
    filter_upwards [(continuous_norm.continuousAt.eventually_lt continuousAt_const hxn)] with z hz
    exact ratio_eq_tsum_div_of_norm_lt_one hq hp hp0 hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    hx hEq ht

/-- Coefficients after subtracting the first `m` reciprocal powers of each fraction. -/
private def shiftedCoefficient (q p : ℂ) (m n : ℕ) : ℂ :=
  qPochhammer (q / p) q n / qPochhammer q q n * (p / q ^ m) ^ n

/-- The shifted coefficients still give a convergent q-binomial series. -/
private theorem summable_shiftedCoefficient {q p : ℂ} {m : ℕ} (hq : ‖q‖ < 1)
    (hm : ‖p / q ^ m‖ < 1) : Summable (shiftedCoefficient q p m) :=
  summable_q_binomial_series hq hm

/-- The shifted fraction series converges on the closed right half-plane. -/
private theorem summable_shifted_div {q : ℝ} (hq : ‖(q : ℂ)‖ < 1) (hq0 : 0 ≤ q)
    {p t : ℂ} {m : ℕ} (hm : ‖p / (q : ℂ) ^ m‖ < 1) (ht : 0 ≤ t.re) :
    Summable (fun n => shiftedCoefficient (q : ℂ) p m n / (1 + t * (q : ℂ) ^ n)) := by
  obtain ⟨C, _, hC⟩ := norm_coefficientFactor_le (p := p) hq
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hm).mul_left C).of_norm_bounded fun n => ?_
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) (one_le_norm_add_mul_pow hq0 ht n)).trans ?_
  rw [shiftedCoefficient, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n) (by positivity)

/-- Positive shifted moments vanish by q-binomial summation. -/
private theorem tsum_shiftedCoefficient_succ {q p : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hp0 : p ≠ 0) (m : ℕ) (hm : ‖p / q ^ (m + 1)‖ < 1) :
    (∑' n, shiftedCoefficient q p (m + 1) n) = 0 := by
  simp only [shiftedCoefficient, ← q_binomial_theorem hq hm]
  rw [show q / p * (p / q ^ (m + 1)) = (q ^ m)⁻¹ by rw [pow_succ]; field_simp]
  rw [(qPochhammerInf_eq_zero_iff hq).mpr ⟨m, inv_mul_cancel₀ (pow_ne_zero m hq0)⟩,
    zero_div]

/-- Multiplying the kernel by a power cancels the matching moments of its fractions. -/
private theorem pow_mul_kernel_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {p : ℂ} (hp0 : p ≠ 0) {t : ℝ} (ht : 0 < t) (m : ℕ) (hm : ‖p / (q : ℂ) ^ m‖ < 1) :
    (t : ℂ) ^ m * kernel q p t = (-1 : ℂ) ^ m * (qPochhammerInf p q / qPochhammerInf q q) *
      ∑' n : ℕ, shiftedCoefficient q p m n / (1 + (t : ℂ) * (q : ℂ) ^ n) := by
  have hq : ‖(q : ℂ)‖ < 1 := by simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hqc : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have ht' : 0 < (t : ℂ).re := by simpa only [ofReal_re] using ht
  induction m with
  | zero =>
    have hp : ‖p‖ < 1 := by simpa only [pow_zero, div_one] using hm
    simpa only [pow_zero, div_one, one_mul, kernel, shiftedCoefficient, coefficient] using
      ratio_eq_tsum_div hq0 hq1 hp hp0 ht'
  | succ m ih =>
    have hz : p / (q : ℂ) ^ m = (p / (q : ℂ) ^ (m + 1)) * q := by
      rw [pow_succ]
      field_simp
    have hm' : ‖p / (q : ℂ) ^ m‖ < 1 := by
      rw [hz, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt hm
    have hmul : (t : ℂ) * (∑' n : ℕ, shiftedCoefficient q p m n /
        (1 + (t : ℂ) * (q : ℂ) ^ n)) =
        -(∑' n : ℕ, shiftedCoefficient q p (m + 1) n / (1 + (t : ℂ) * (q : ℂ) ^ n)) := by
      have hs := (summable_shiftedCoefficient hq hm).tsum_sub
        (summable_shifted_div hq hq0.le hm ht'.le)
      rw [tsum_shiftedCoefficient_succ hq hqc hp0 m hm, zero_sub] at hs
      rw [← hs, ← tsum_mul_left]
      apply tsum_congr
      intro n
      have hpow : shiftedCoefficient q p m n = shiftedCoefficient q p (m + 1) n * (q : ℂ) ^ n := by
        unfold shiftedCoefficient
        rw [hz, mul_pow, mul_assoc]
      have hden : 1 + (t : ℂ) * (q : ℂ) ^ n ≠ 0 :=
        norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_add_mul_pow hq0.le ht'.le n))
      rw [hpow]
      field_simp
      ring
    rw [show (t : ℂ) ^ (m + 1) * kernel q p t =
      (t : ℂ) * ((t : ℂ) ^ m * kernel q p t) by rw [pow_succ]; ring, ih hm']
    rw [mul_left_comm (t : ℂ), hmul, pow_succ]
    ring

/-- The inverse of `1+x` is bounded above by each fractional reciprocal power of `x`. -/
private theorem inv_one_add_le_rpow_neg {x θ : ℝ} (hx : 0 < x) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : (1 + x)⁻¹ ≤ x ^ (-θ) := by
  have h : x ^ θ ≤ 1 + x := by
    rcases le_or_gt x 1 with h | h
    · exact (Real.rpow_le_one hx.le h hθ0).trans (by linarith)
    · exact (Real.rpow_le_self_of_one_le h.le hθ1).trans (by linarith)
  rw [Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) h

/-- Subtracting integer moments and bounding the last fractional power gives decay of
any order strictly below the real part of the product parameter. -/
private theorem norm_kernel_le_rpow_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a < s.re) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → ‖kernel q ((q : ℂ) ^ s) t‖ ≤ M * t ^ (-a) := by
  let Q : ℂ := q
  let p := Q ^ s
  let ν := ⌊a⌋₊
  let θ := a - ν
  let ρ := q ^ (s.re - a)
  let K := qPochhammerInf p Q / qPochhammerInf Q Q
  have hq : ‖Q‖ < 1 := by simpa only [Q, norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hp0 : p ≠ 0 := fun h => hq0.ne' (ofReal_eq_zero.mp ((cpow_eq_zero_iff _ _).mp h).1)
  have hν : (ν : ℝ) ≤ a := Nat.floor_le ha0
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hν
  have hθ1 : θ ≤ 1 := by dsimp only [θ, ν]; linarith [Nat.lt_floor_add_one a]
  have hn : ‖p / Q ^ ν‖ = q ^ (s.re - ν) := by
    dsimp only [p, Q]
    rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    rw [norm_cpow_eq_rpow_re_of_pos hq0, Real.rpow_sub_natCast hq0.ne']
  have hm : ‖p / Q ^ ν‖ < 1 := by
    rw [hn]
    exact Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr (hν.trans_lt ha))
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr ha)
  obtain ⟨C, hC, hc⟩ := norm_coefficientFactor_le (p := p) hq
  refine ⟨‖K‖ * C * (1 - ρ)⁻¹, fun t ht => ?_⟩
  let F (n : ℕ) := shiftedCoefficient Q p ν n / (1 + (t : ℂ) * Q ^ n)
  have hF (n : ℕ) : ‖F n‖ ≤ C * t ^ (-θ) * ρ ^ n := by
    have hn0 : 0 < t * q ^ n := mul_pos ht (pow_pos hq0 _)
    have hnD : ‖1 + (t : ℂ) * Q ^ n‖ = 1 + t * q ^ n := by
      dsimp only [Q]
      rw [← ofReal_pow, ← ofReal_mul, ← ofReal_one, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hθ : (q ^ n) ^ (-θ) = (q ^ (-θ)) ^ n := by
      rw [← Real.rpow_natCast_mul hq0.le, mul_comm (n : ℝ), Real.rpow_mul_natCast hq0.le]
    have ha' : (q ^ (s.re - ν)) ^ n * (q ^ (-θ)) ^ n = ρ ^ n := by
      rw [← mul_pow, ← Real.rpow_add hq0]
      congr 2
      dsimp only [θ]
      ring
    dsimp only [F, shiftedCoefficient]
    rw [norm_div, norm_mul, norm_pow, hn, hnD, div_eq_mul_inv]
    calc
      _ ≤ C * (q ^ (s.re - ν)) ^ n * (t * q ^ n) ^ (-θ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hc n) (by positivity))
          (inv_one_add_le_rpow_neg hn0 hθ0 hθ1) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow ht.le (pow_nonneg hq0.le _), hθ]
        linear_combination C * t ^ (-θ) * ha'
  have hs := ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * t ^ (-θ)))
  have hFsum : Summable (fun n => ‖F n‖) :=
    hs.of_norm_bounded (by simpa only [norm_norm] using hF)
  have hsum : ‖∑' n, F n‖ ≤ C * t ^ (-θ) * (1 - ρ)⁻¹ := by
    refine (norm_tsum_le_tsum_norm hFsum).trans ?_
    have h := hFsum.tsum_le_tsum hF hs
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1] at h
  have he := congrArg norm (pow_mul_kernel_eq_tsum hq0 hq1 hp0 ht ν hm)
  change ‖(t : ℂ) ^ ν * kernel q p t‖ = ‖(-1 : ℂ) ^ ν * K * ∑' n, F n‖ at he
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_neg,
    norm_one, one_pow, one_mul] at he
  have ht' : t ^ (-a) * t ^ ν = t ^ (-θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    dsimp only [θ]
    ring
  apply (le_of_mul_le_mul_right ?_ (pow_pos ht ν))
  rw [mul_comm ‖kernel q p t‖, he, mul_assoc, ht']
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg K)).trans_eq (by ring)

/-- The kernel is continuous at every nonnegative point. -/
private theorem continuousAt_kernel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {p : ℂ}
    {t : ℝ} (ht : 0 ≤ t) : ContinuousAt (kernel q p) t := by
  have hq : ‖(q : ℂ)‖ < 1 := by simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hP := (differentiable_qPochhammerInf_left hq).continuous
  have hD : qPochhammerInf (-(t : ℂ)) q ≠ 0 := qPochhammerInf_ne_zero hq fun n => by
    simp only [neg_mul, sub_neg_eq_add]
    exact norm_pos_iff.mp (zero_lt_one.trans_le
      (one_le_norm_add_mul_pow hq0.le (by simpa only [ofReal_re] using ht) n))
  exact (hP.continuousAt.comp (by fun_prop)).div (hP.continuousAt.comp (by fun_prop)) hD

/-- The Mellin transform converges and is holomorphic in its natural open strip. -/
theorem mellinConvergent_and_analyticAt_kernel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {s a : ℂ} (ha0 : 0 < a.re) (ha : a.re < s.re) :
    MellinConvergent (kernel q ((q : ℂ) ^ s)) a ∧
      AnalyticAt ℂ (mellin (kernel q ((q : ℂ) ^ s))) a := by
  let f := kernel q ((q : ℂ) ^ s)
  obtain ⟨σ, hσa, hσs⟩ := exists_between ha
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    intro t ht
    exact (continuousAt_kernel hq0 hq1 ht.le).continuousWithinAt
  have hloc : LocallyIntegrableOn f (Set.Ioi 0) := hcont.locallyIntegrableOn measurableSet_Ioi
  have htop : f =O[atTop] (fun t : ℝ => t ^ (-σ)) := by
    obtain ⟨M, hM⟩ := norm_kernel_le_rpow_neg hq0 hq1 (ha0.trans hσa).le hσs
    apply Asymptotics.IsBigO.of_bound M
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hM t ht
  have hbottom : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (‖f 0‖ + 1)
    have hc := (continuousAt_kernel (p := (q : ℂ) ^ s) hq0 hq1 (t := 0) le_rfl).norm
    have hle := hc.eventually_lt continuousAt_const (lt_add_one ‖f 0‖)
    filter_upwards [nhdsWithin_le_nhds hle] with t ht
    simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using ht.le
  have hconv := mellinConvergent_of_isBigO_rpow hloc htop hσa hbottom ha0
  refine ⟨hconv, ?_⟩
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < σ} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hd : DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re ∧ z.re < σ} := fun z hz =>
    (mellin_differentiableAt_of_isBigO_rpow hloc htop hz.2 hbottom hz.1).differentiableWithinAt
  exact hd.analyticAt (hU.mem_nhds ⟨ha0, hσa⟩)

/-- Termwise Mellin integration in the initial real strip (0<a<1) gives the beta product. -/
private theorem mellin_kernel_eq_of_real {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (ha0 : 0 < a) (ha1 : a < 1) (ha : a < s.re) :
    mellin (kernel q ((q : ℂ) ^ s)) (a : ℂ) =
      Gamma (a : ℂ) * Gamma (1 - (a : ℂ)) *
        (qPochhammerInf ((q : ℂ) ^ s) q * qPochhammerInf ((q : ℂ) ^ (1 - (a : ℂ))) q) /
        (qPochhammerInf q q * qPochhammerInf ((q : ℂ) ^ (s - (a : ℂ))) q) := by
  let Q : ℂ := q
  let α : ℂ := a
  let p := Q ^ s
  let w := Q ^ (-α)
  let B := Gamma α * Gamma (1 - α)
  let K := qPochhammerInf p Q / qPochhammerInf Q Q
  let f (t : ℝ) : ℂ := 1 / (1 + (t : ℂ))
  let h (n : ℕ) (t : ℝ) := (t : ℂ) ^ (α - 1) * f (q ^ n * t)
  let F (n : ℕ) (t : ℝ) := coefficient Q p n * h n t
  have hq : ‖Q‖ < 1 := by simpa only [Q, norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hqc : Q ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hp0 : p ≠ 0 := fun e => hqc ((cpow_eq_zero_iff _ _).mp e).1
  have hp : ‖p‖ < 1 := by
    dsimp only [p, Q]
    rw [norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one hq0.le hq1 (ha0.trans ha)
  have hα : 0 < α.re := by simpa only [α, ofReal_re] using ha0
  have hs : 0 < (1 - α).re := by simp only [α, sub_re, one_re, ofReal_re]; linarith
  have hB1 : α + (1 - α) = 1 := by ring
  have hf : MellinConvergent f α := by
    simpa only [MellinConvergent, f, smul_eq_mul, hB1, cpow_one, div_eq_mul_inv, one_mul] using
      integrableOn_cpow_div_one_add_cpow hα hs
  have hval : mellin f α = B := by
    have Hv := integral_cpow_div_one_add_cpow α (1 - α)
    rw [betaIntegral_eq_Gamma_mul_div _ _ hα hs] at Hv
    simpa only [mellin, B, f, smul_eq_mul, div_eq_mul_inv, one_mul, hB1,
      cpow_one, Gamma_one, inv_one, mul_one] using Hv
  have hHI (n : ℕ) : IntegrableOn (h n) (Ioi 0) :=
    (MellinConvergent.comp_mul_left (pow_pos hq0 _)).mpr hf
  have hH (n : ℕ) : (∫ t in Ioi (0 : ℝ), h n t) = w ^ n * B := by
    have Hv := mellin_comp_mul_left f α (pow_pos hq0 n)
    rw [hval, ofReal_pow, TauCeti.ofReal_pow_cpow hq0.le, cpow_nat_mul] at Hv
    exact Hv
  have hnorm (n : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F n t‖) =
      ‖coefficient Q p n‖ * (w ^ n * B).re := by
    have hr : (∫ t in Ioi (0 : ℝ), h n t).re = ∫ t in Ioi (0 : ℝ), (h n t).re :=
      (integral_re (hHI n)).symm
    rw [← hH n, hr]
    simp only [F, norm_mul, integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have he : h n t = ((t ^ (a - 1) / (1 + q ^ n * t) : ℝ) : ℂ) := by
      dsimp only [h, f, α]
      have hpow : ((t ^ (a - 1) : ℝ) : ℂ) = (t : ℂ) ^ ((a : ℂ) - 1) := by
        rw [ofReal_cpow ht0.le, ofReal_sub, ofReal_one]
      rw [ofReal_div, ofReal_add, ofReal_one, hpow, mul_one_div]
    change ‖h n t‖ = (h n t).re
    rw [he, norm_real, Real.norm_of_nonneg (by positivity), ofReal_re]
  have hwz : p * w = Q ^ (s - α) := by
    dsimp only [p, w]
    rw [← cpow_add _ _ hqc, sub_eq_add_neg]
  have hw : ‖p * w‖ < 1 := by
    rw [hwz]
    dsimp only [Q]
    dsimp only [α]
    rw [norm_cpow_eq_rpow_re_of_pos hq0, sub_re, ofReal_re]
    exact Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr ha)
  have hsm : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    obtain ⟨C, _, hc⟩ := norm_coefficient_le (p := p) hq
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left (C * ‖B‖))
      |>.of_norm_bounded (fun n => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm]
    calc
      _ ≤ ‖coefficient Q p n‖ * ‖w ^ n * B‖ :=
        mul_le_mul_of_nonneg_left (re_le_norm _) (norm_nonneg _)
      _ ≤ C * ‖p‖ ^ n * (‖w‖ ^ n * ‖B‖) := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = _ := by rw [norm_mul p w, mul_pow]; ring
  have hI (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (hHI n).const_mul _
  have he (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      (t : ℂ) ^ (α - 1) * kernel q p t = K * (∑' n, F n t) := by
    have hr := ratio_eq_tsum_div hq0 hq1 hp hp0 (t := (t : ℂ)) (by simpa using ht)
    simp only [kernel, hr, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [F, h, f, ofReal_mul, ofReal_pow]
    ring
  have hS : (∑' n, (∫ t in Ioi (0 : ℝ), F n t)) =
      qPochhammerInf (Q ^ (1 - α)) Q / qPochhammerInf (Q ^ (s - α)) Q * B := by
    have ht (n : ℕ) : (∫ t in Ioi (0 : ℝ), F n t) =
        qPochhammer (Q / p) Q n / qPochhammer Q Q n * (p * w) ^ n * B := by
      simp only [F, integral_const_mul, hH, coefficient, mul_pow]
      ring
    simp only [ht, tsum_mul_right, ← q_binomial_theorem hq hw]
    have hh : (Q / p) * (p * w) = Q ^ (1 - α) := by
      calc
        _ = Q * w := by rw [← mul_assoc, div_mul_cancel₀ _ hp0]
        _ = Q ^ (1 : ℂ) * Q ^ (-α) := by rw [cpow_one]
        _ = _ := by rw [← cpow_add _ _ hqc, sub_eq_add_neg]
    rw [hh, hwz]
  change (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * kernel q p t) = _
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    ← integral_tsum_of_summable_integral_norm hI hsm, hS]
  change K * (qPochhammerInf (Q ^ (1 - α)) Q / qPochhammerInf (Q ^ (s - α)) Q * B) =
    B * (qPochhammerInf p Q * qPochhammerInf (Q ^ (1 - α)) Q) /
      (qPochhammerInf Q Q * qPochhammerInf (Q ^ (s - α)) Q)
  simp only [K, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The Mellin transform of the shifted-factorial ratio satisfies the continued q-beta product
on its convergence strip. Multiplication by the sine also gives the equality at its zeros. -/
theorem sin_mul_mellin_kernel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s a : ℂ}
    (ha0 : 0 < a.re) (ha : a.re < s.re) :
    sin (Real.pi * a) * mellin (kernel q ((q : ℂ) ^ s)) a =
      (Real.pi : ℂ) * (qPochhammerInf ((q : ℂ) ^ s) q * qPochhammerInf ((q : ℂ) ^ (1 - a)) q) /
        (qPochhammerInf q q * qPochhammerInf ((q : ℂ) ^ (s - a)) q) := by
  let Q : ℂ := q
  let U : Set ℂ := {x | 0 < x.re ∧ x.re < s.re}
  let L (x : ℂ) := sin (Real.pi * x) * mellin (kernel q (Q ^ s)) x
  let R (x : ℂ) := (Real.pi : ℂ) * (qPochhammerInf (Q ^ s) Q *
    qPochhammerInf (Q ^ (1 - x)) Q) / (qPochhammerInf Q Q * qPochhammerInf (Q ^ (s - x)) Q)
  have hq : ‖Q‖ < 1 := by simpa only [Q, norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hqc : Q ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hL : AnalyticOnNhd ℂ L U := by
    intro x hx
    have hx' : 0 < x.re ∧ x.re < s.re := hx
    exact (show AnalyticAt ℂ (fun z : ℂ => sin (Real.pi * z)) x by fun_prop).fun_mul
      (mellinConvergent_and_analyticAt_kernel hq0 hq1 hx'.1 hx'.2).2
  have hR : AnalyticOnNhd ℂ R U := by
    intro x hx
    have hx' : x.re < s.re := hx.2
    have hP (b : ℂ) : AnalyticAt ℂ (fun z : ℂ => qPochhammerInf (Q ^ (b - z)) Q) x := by
      refine (analyticOnNhd_qPochhammerInf hq _ (mem_univ _)).comp ?_
      simp only [cpow_def_of_ne_zero hqc]
      fun_prop
    have hn : ‖Q ^ (s - x)‖ < 1 := by
      dsimp only [Q]
      rw [norm_cpow_eq_rpow_re_of_pos hq0, sub_re]
      exact Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hx')
    exact (analyticAt_const.fun_mul (analyticAt_const.fun_mul (hP 1))).div
      (analyticAt_const.fun_mul (hP s))
      (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
        (qPochhammerInf_ne_zero_of_norm_lt_one hn hq))
  let x₀ := min 1 s.re / 2
  have hs : 0 < s.re := ha0.trans ha
  have hx0 : 0 < x₀ := by dsimp only [x₀]; exact half_pos (lt_min zero_lt_one hs)
  have hx1 : x₀ < 1 := (half_lt_self (lt_min zero_lt_one hs)).trans_le (min_le_left _ _)
  have hxs : x₀ < s.re := (half_lt_self (lt_min zero_lt_one hs)).trans_le (min_le_right _ _)
  have hF : ∃ᶠ x : ℂ in 𝓝[≠] (x₀ : ℂ), L x = R x := by
    have hcast := Complex.tendsto_ofReal_nhdsNE x₀
    refine hcast.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx0 hx1),
      nhdsWithin_le_nhds (Iio_mem_nhds hxs)] with x hx hxs'
    have hxs'' : x < s.re := hxs'
    have hsin : sin (Real.pi * (x : ℂ)) ≠ 0 := by
      rw [← ofReal_mul, ← ofReal_sin]
      exact ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (by nlinarith [Real.pi_pos, hx.2])).ne'
    dsimp only [Function.comp_apply, L, R]
    have hc : sin (Real.pi * (x : ℂ)) * ((Real.pi : ℂ) / sin (Real.pi * (x : ℂ))) =
        (Real.pi : ℂ) := by field_simp
    rw [mellin_kernel_eq_of_real hq0 hq1 hx.1 hx.2 hxs'', Gamma_mul_Gamma_one_sub,
      ← mul_div_assoc, ← mul_assoc, hc]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt s.re)).isPreconnected
    (by simpa only [U, mem_ofPred_eq, ofReal_re] using And.intro hx0 hxs) hF ⟨ha0, ha⟩

end DLMF.QHypergeometric.MellinBeta
