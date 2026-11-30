/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.EulerMaclaurin
import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
import DLMFMathlib.Analysis.Calculus.MonotoneDerivativeChain
import DLMFMathlib.Analysis.EulerMaclaurin.IntegerInterval
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Strict signs of periodic Bernoulli remainders

Signed odd Bernoulli polynomials are positive on the open first half interval,
by strict concavity and their endpoint values. Their derivatives make the signed
even polynomials strictly monotone. Hence the even endpoint-minus-periodic kernel
has a strict alternating sign off the integer lattice.

A nonnegative integrable weight that is positive on the first unit interval gives
a strictly signed kernel integral. Strict alternation at two successive remainder
orders then yields a first-omitted-term factor in `(0,1)`. Continuity and positivity
at the start of the ray suffice for the strict integral sign. Finite and infinite
even-kernel identities hold for complete real normed target spaces. Decaying
monotone real derivative chains have strict finite and infinite enveloping factors,
including the case in which all relevant jets vanish.

## Main results

* `negOnePow_mul_bernoulli_sub_periodicBernoulli_pos`: strict kernel sign.
* `sign_mul_integral_bernoulli_sub_periodicBernoulli_mul_pos`: strict integral sign.
* `exists_remainder_factor_of_successive_alternation`: strict enveloping factors.
* `Real.EulerMaclaurin.sum_range_eq_even_kernel_of_derivative_chain`: finite kernel identity.
* `Real.EulerMaclaurin.sum_eq_integral_add_even_kernel_of_tendsto`:
  infinite kernel identity.
* `Real.EulerMaclaurin.exists_finite_remainder_factor_of_nonneg_derivative_chain` and
  `Real.EulerMaclaurin.exists_tail_remainder_factor_of_nonneg_derivative_chain`:
  strict envelopes for nonnegative decaying monotone derivative chains.

The proofs use Mathlib's Bernoulli calculus, strict concavity criterion and integral
positivity criterion, together with the non-strict periodic Bernoulli API. The endpoint
identities use
the proved closed-interval Euler–Maclaurin formula and Mathlib's fundamental theorem
and convergence theorems for interval and improper integrals.
-/

public noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology

/-- Signed odd Bernoulli polynomials are positive on the open first half interval. -/
theorem bernoulliFun_odd_mul_negOnePow_pos (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < (-1 : ℝ) ^ (n + 1) * bernoulliFun (2 * n + 1) x := by
  induction n generalizing x with
  | zero => simpa [bernoulliFun_one] using hx.2
  | succ n ih =>
    let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ (n + 1 + 1) * bernoulliFun (2 * (n + 1) + 1) t
    have hd (t : ℝ) : HasDerivAt f
        ((-1 : ℝ) ^ (n + 1 + 1) *
          ((2 * (n + 1) + 1 : ℕ) * bernoulliFun (2 * (n + 1)) t)) t := by
      simpa only [Nat.add_sub_cancel] using
        (hasDerivAt_bernoulliFun (2 * (n + 1) + 1) t).const_mul ((-1 : ℝ) ^ (n + 1 + 1))
    have hdd (t : ℝ) : HasDerivAt (deriv f)
        (-((2 * (n + 1) + 1 : ℕ) : ℝ) * (2 * (n + 1) : ℕ) *
          ((-1 : ℝ) ^ (n + 1) * bernoulliFun (2 * n + 1) t)) t := by
      have e : deriv f = fun t => (-1 : ℝ) ^ (n + 1 + 1) *
          ((2 * (n + 1) + 1 : ℕ) * bernoulliFun (2 * (n + 1)) t) :=
        funext fun t => (hd t).deriv
      rw [e]
      convert ((hasDerivAt_bernoulliFun (2 * (n + 1)) t).const_mul
        ((2 * (n + 1) + 1 : ℕ) : ℝ)).const_mul ((-1 : ℝ) ^ (n + 1 + 1)) using 1
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ]
      ring
    have hc : StrictConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) f := by
      apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_one, (hdd t).deriv]
      rw [interior_Icc] at ht
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)) (ih ht)
    have h0 : f 0 = 0 := by
      simp only [f, bernoulliFun_eval_zero,
        bernoulli_eq_zero_of_odd (show Odd (2 * (n + 1) + 1) from ⟨n + 1, rfl⟩)
          (by omega), Rat.cast_zero, mul_zero]
    have hhalf : f (1 / 2) = 0 := by
      simp only [one_div, f, bernoulliFun_eval_half_eq_zero, mul_zero]
    have h := hc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num)
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num)
      (by norm_num : (0 : ℝ) ≠ 1 / 2)
      (show 0 < 1 - 2 * x by linarith [hx.2]) (by linarith [hx.1] : 0 < 2 * x)
      (by ring : 1 - 2 * x + 2 * x = 1)
    simpa only [h0, hhalf, smul_eq_mul, mul_zero, add_zero, zero_add,
      show 2 * x * (1 / 2) = x by ring, f] using h

/-- Strict monotonicity of signed even Bernoulli polynomials on the first half interval. -/
theorem strictMonoOn_negOnePow_mul_bernoulliFun_even {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun x : ℝ => (-1 : ℝ) ^ m * bernoulliFun (2 * m) x)
      (Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuous_const.mul (continuous_bernoulliFun _)).continuousOn)
  intro x hx
  dsimp only [Pi.mul_def]
  rw [deriv_const_mul _ (hasDerivAt_bernoulliFun _ x).differentiableAt,
    (hasDerivAt_bernoulliFun _ x).deriv]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [interior_Icc] at hx
  have hp := bernoulliFun_odd_mul_negOnePow_pos n hx
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 * (n + 1) : ℕ)) hp]

/-- The even Bernoulli difference kernel is strictly signed away from the period endpoints. -/
theorem negOnePow_mul_bernoulli_sub_bernoulliFun_pos {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < (-1 : ℝ) ^ (m + 1) *
      ((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) x) := by
  have hsign {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
      0 < (-1 : ℝ) ^ (m + 1) * ((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) t) := by
    have h := strictMonoOn_negOnePow_mul_bernoulliFun_even hm
      (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num)
      ⟨ht.1.le, ht.2⟩ ht.1
    simp only [bernoulliFun_eval_zero] at h
    rw [pow_succ]
    nlinarith
  by_cases hxhalf : x ≤ 1 / 2
  · exact hsign ⟨hx.1, hxhalf⟩
  · have h := hsign (t := 1 - x) ⟨by linarith [hx.2], by linarith⟩
    rwa [bernoulliFun_eval_one_sub, pow_mul, neg_one_sq, one_pow, one_mul] at h

/-- The periodic Bernoulli difference kernel is strictly signed off the integer lattice. -/
theorem negOnePow_mul_bernoulli_sub_periodicBernoulli_pos {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : 0 < Int.fract x) :
    0 < (-1 : ℝ) ^ (m + 1) *
      ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) :=
  negOnePow_mul_bernoulli_sub_bernoulliFun_pos hm ⟨hx, Int.fract_lt_one x⟩


/-- A positive integrable weight makes the signed Bernoulli remainder strictly positive. -/
theorem sign_mul_integral_bernoulli_sub_periodicBernoulli_mul_pos {m : ℕ} (hm : 1 ≤ m)
    {F : ℝ → ℝ} (hi : IntegrableOn F (Ioi (0 : ℝ)))
    (hnonneg : ∀ x > 0, 0 ≤ F x) (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < F x) :
    0 < (-1 : ℝ) ^ (m + 1) * ∫ x in Ioi (0 : ℝ),
      ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) * F x := by
  let K := fun x => (bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x
  let σ := (-1 : ℝ) ^ (m + 1)
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le (2 * m)
  have hK : Continuous K := continuous_const.sub (continuous_periodicBernoulli (by omega))
  have hbound (x : ℝ) : ‖K x‖ ≤ |(bernoulli (2 * m) : ℝ)| + M := by
    calc
      _ ≤ ‖(bernoulli (2 * m) : ℝ)‖ + ‖periodicBernoulli (2 * m) x‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Real.norm_eq_abs]; exact add_le_add le_rfl (hM x)
  have hki : IntegrableOn (fun x => K x * F x) (Ioi (0 : ℝ)) :=
    hi.bdd_mul hK.aestronglyMeasurable (ae_of_all _ hbound)
  rw [← MeasureTheory.integral_const_mul]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_) (hki.const_mul σ)).mpr
  · have hs : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun x => σ * (K x * F x)) ∩ Ioi 0 := by
      intro x hx
      have hkernel := negOnePow_mul_bernoulli_sub_periodicBernoulli_pos hm
        (x := x) (by rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]; exact hx.1)
      refine ⟨?_, hx.1⟩
      apply Function.mem_support.mpr
      have hp := mul_pos hkernel (hpos x hx)
      dsimp only [σ, K, Pi.zero_apply]
      nlinarith
    exact (by simp : 0 < volume (Ioo (0 : ℝ) 1)).trans_le (measure_mono hs)
  · have hkernel := negOnePow_mul_bernoulli_sub_periodicBernoulli_nonneg hm x
    have hp := mul_nonneg hkernel (hnonneg x hx)
    dsimp only [σ, K, Pi.zero_apply]
    nlinarith

/-- Strictly opposite signs at successive omitted orders give a factor in `(0,1)`. -/
theorem exists_remainder_factor_of_strict_signed_remainders {𝕜 : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {σ R T : 𝕜}
    (hσ : σ ≠ 0) (hR : 0 < σ * R) (hnext : 0 < (-σ) * (R - T)) :
    ∃ θ ∈ Ioo (0 : 𝕜) 1, R = θ * T := by
  have hlt : σ * R < σ * T := by nlinarith
  have hT : 0 < σ * T := hR.trans hlt
  have hT0 : T ≠ 0 := by intro h; rw [h, mul_zero] at hT; exact (lt_irrefl 0) hT
  refine ⟨(σ * R) / (σ * T), ⟨div_pos hR hT, (div_lt_one hT).mpr hlt⟩, ?_⟩
  field_simp


/-- A strictly alternating sequence of successive remainders is strictly enveloping. -/
theorem exists_remainder_factor_of_successive_alternation {𝕜 : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {R T : ℕ → 𝕜}
    (hpositive : ∀ n : ℕ, 1 ≤ n → 0 < (-1 : 𝕜) ^ (n + 1) * R n)
    (hrec : ∀ n : ℕ, 1 ≤ n → R n = T n + R (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ θ ∈ Ioo (0 : 𝕜) 1, R m = θ * T m := by
  apply exists_remainder_factor_of_strict_signed_remainders
    (pow_ne_zero (m + 1) (by norm_num)) (hpositive m hm)
  have hp := hpositive (m + 1) (by omega)
  rw [pow_succ] at hp
  rw [hrec m hm]
  nlinarith

open MeasureTheory Finset
/-- A continuous nonnegative weight positive at zero gives a strict finite Bernoulli remainder. -/
theorem sign_mul_intervalIntegral_bernoulli_sub_periodicBernoulli_mul_pos {m : ℕ}
    (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 b)) (hn : ∀ x ∈ Icc 0 b, 0 ≤ F x) (hp : 0 < F 0) :
    0 < (-1 : ℝ) ^ (m + 1) * ∫ x in (0 : ℝ)..b,
      ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) * F x := by
  let K := fun x => (bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x
  let σ := (-1 : ℝ) ^ (m + 1)
  have hK : Continuous K := continuous_const.sub (continuous_periodicBernoulli (by omega))
  have hci : ContinuousOn (fun x => σ * (K x * F x)) (Icc 0 b) := by
    apply ContinuousOn.congr ((continuous_const : Continuous (fun _ : ℝ => σ)).continuousOn.mul
      (hK.continuousOn.mul hc))
    intro x _
    simp only [Pi.mul_apply]
  have hi : IntervalIntegrable (fun x => σ * (K x * F x)) volume 0 b :=
    hci.intervalIntegrable_of_Icc hb.le
  have hnonneg : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) b)] (fun x => σ * (K x * F x)) := by
    rw [uIoc_of_le hb.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h := mul_nonneg (negOnePow_mul_bernoulli_sub_periodicBernoulli_nonneg hm x)
      (hn x ⟨hx.1.le, hx.2⟩)
    dsimp only [σ, K, Pi.zero_apply]
    nlinarith only [h]
  have hnear : {x | 0 < F x} ∈ 𝓝[Icc (0 : ℝ) b] 0 :=
    (hc 0 ⟨le_rfl, hb.le⟩).tendsto.eventually (lt_mem_nhds hp)
  obtain ⟨δ, hδ, hδF⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let r := min δ (min 1 b)
  have hr : 0 < r := lt_min hδ (lt_min zero_lt_one hb)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hs : Ioo (0 : ℝ) r ⊆ Function.support (fun x => σ * (K x * F x)) ∩ Ioc 0 b := by
    intro x hx
    have hxb : x ∈ Icc 0 b := ⟨hx.1.le, hx.2.le.trans hrb⟩
    have hxδ : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le hrδ
    have hpos := hδF ⟨hxδ, hxb⟩
    have hfrac : 0 < Int.fract x := by
      rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2.trans_le hr1⟩]
      exact hx.1
    have hker := negOnePow_mul_bernoulli_sub_periodicBernoulli_pos hm hfrac
    refine ⟨Function.mem_support.mpr ?_, hx.1, hxb.2⟩
    have h := mul_pos hker hpos
    dsimp only [σ, K, Pi.zero_apply]
    nlinarith only [h]
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hi).mpr
    ⟨hb, ((Measure.measure_Ioo_pos volume).mpr hr).trans_le (measure_mono hs)⟩

namespace Real.EulerMaclaurin
/-- The even omitted-endpoint kernel formula for a continuous highest derivative jet. -/
theorem sum_range_eq_even_kernel_of_derivative_chain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → ℝ → E) (n k : ℕ)
    (hc : ContinuousOn (F (2 * k + 2)) (Icc 0 n))
    (hd : ∀ j < 2 * k + 2, ∀ x ∈ Icc (0 : ℝ) n,
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc 0 n) x) :
    (∑ j ∈ range (n + 1), F 0 j) = (∫ t : ℝ in (0 : ℝ)..n, F 0 t) +
      (1 / 2 : ℝ) • (F 0 0 + F 0 n) +
      (∑ r ∈ range k, ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) •
        (F (2 * r + 1) n - F (2 * r + 1) 0)) +
      ((2 * k + 2).factorial : ℝ)⁻¹ • ∫ t : ℝ in (0 : ℝ)..n,
        ((bernoulli (2 * k + 2) : ℝ) - periodicBernoulli (2 * k + 2) t) • F (2 * k + 2) t := by
  have hcall (j : ℕ) (hj : j ≤ 2 * k + 2) : ContinuousOn (F j) (Icc (0 : ℝ) n) := by
    rcases hj.eq_or_lt with rfl | hj
    · exact hc
    · exact fun x hx => (hd j hj x hx).continuousWithinAt
  have H := sum_range_eq_integral_add_bernoulli_of_derivative_chain (0 : ℤ) n
    (2 * k + 2) (by omega) F
    (by simpa only [Int.cast_zero, zero_add] using hcall)
    (by simpa only [Int.cast_zero, zero_add] using hd)
  simp only [Int.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at H
  have hEven : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
    norm_num
  let d := fun j => F j n - F j 0
  have hb : (∑ j ∈ Icc 1 (2 * k + 2),
      ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / j.factorial) • d (j - 1)) =
      (1 / 2 : ℝ) • d 0 +
        (∑ r ∈ range k, ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) •
          d (2 * r + 1)) + ((bernoulli (2 * k + 2) : ℝ) / (2 * k + 2).factorial) •
          d (2 * k + 1) := by
    have ho := sum_bernoulli_boundary_odd_eq (𝕜 := ℝ) (m := k + 1) (by omega) d
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at ho
    rw [Finset.sum_Icc_succ_top (by omega), ho, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega, hEven, one_mul,
      show ∀ r : ℕ, 2 * (1 + r) = 2 * r + 2 by intro r; omega,
      show ∀ r : ℕ, 2 * r + 2 - 1 = 2 * r + 1 by intro r; omega,
      Nat.add_sub_cancel_right, one_div]
  have hftc : (∫ t : ℝ in (0 : ℝ)..n, F (2 * k + 2) t) = d (2 * k + 1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg n)
      (hcall (2 * k + 1) (by omega)) _ (hc.intervalIntegrable_of_Icc (Nat.cast_nonneg n))
    intro x hx
    exact (hd (2 * k + 1) (by omega) x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hpi : IntervalIntegrable (fun t => periodicBernoulli (2 * k + 2) t •
      F (2 * k + 2) t) volume (0 : ℝ) n :=
    ((continuous_periodicBernoulli (by omega)).continuousOn.smul hc).intervalIntegrable_of_Icc
      (Nat.cast_nonneg n)
  have hbI : IntervalIntegrable (fun t => (bernoulli (2 * k + 2) : ℝ) •
      F (2 * k + 2) t) volume (0 : ℝ) n :=
    ((hc.intervalIntegrable_of_Icc (Nat.cast_nonneg n)).smul
      (bernoulli (2 * k + 2) : ℝ)).congr (fun t _ => by simp only [Pi.smul_apply])
  have hki : (∫ t : ℝ in (0 : ℝ)..n,
      ((bernoulli (2 * k + 2) : ℝ) - periodicBernoulli (2 * k + 2) t) • F (2 * k + 2) t) =
      (bernoulli (2 * k + 2) : ℝ) • d (2 * k + 1) -
        ∫ t : ℝ in (0 : ℝ)..n, periodicBernoulli (2 * k + 2) t • F (2 * k + 2) t := by
    simp_rw [sub_smul]
    rw [intervalIntegral.integral_sub hbI hpi, intervalIntegral.integral_smul, hftc]
  rw [hki]
  rw [show (-1 : ℝ) ^ (2 * k + 2 + 1) = -1 by rw [pow_succ, hEven]; norm_num] at H
  rw [hb] at H
  rw [sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  rw [H]
  dsimp only [d]
  module
end Real.EulerMaclaurin


open scoped BigOperators
namespace Real.EulerMaclaurin
/-- A nonnegative monotone derivative chain gives a strict finite remainder factor. -/
theorem exists_finite_remainder_factor_of_nonneg_derivative_chain (F : ℕ → ℝ → ℝ)
    (hd : ∀ j, ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (F j) (F (j + 1) x) (Ici 0) x)
    (hm : ∀ j, MonotoneOn (F j) (Ici 0) ∨ AntitoneOn (F j) (Ici 0))
    (hl : ∀ j, Tendsto (F j) atTop (𝓝 0))
    (hf : ∀ x ∈ Ici (0 : ℝ), 0 ≤ F 0 x) (k n : ℕ) (hn : 0 < n) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      (∑ j ∈ range (n + 1), F 0 j) - (∫ t : ℝ in (0 : ℝ)..n, F 0 t) -
        (F 0 0 + F 0 n) / 2 -
        (∑ r ∈ range k, (bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial *
          (F (2 * r + 1) n - F (2 * r + 1) 0)) =
      θ * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2).factorial *
        (F (2 * k + 1) n - F (2 * k + 1) 0) := by
  have hc (j : ℕ) : ContinuousOn (F j) (Ici 0) :=
    fun x hx => (hd j x hx).continuousWithinAt
  let R := fun q => ((2 * q + 2).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..n,
    ((bernoulli (2 * q + 2) : ℝ) - periodicBernoulli (2 * q + 2) t) * F (2 * q + 2) t
  let T := fun q => (bernoulli (2 * q + 2) : ℝ) / (2 * q + 2).factorial *
    (F (2 * q + 1) n - F (2 * q + 1) 0)
  have he (q : ℕ) := sum_range_eq_even_kernel_of_derivative_chain F n q
    ((hc _).mono fun _ hx => hx.1)
    (fun j _ x hx => (hd j x hx.1).mono fun _ hy => hy.1)
  simp only [smul_eq_mul] at he
  have heq (q : ℕ) :
      (∑ j ∈ range (n + 1), F 0 j) - (∫ t : ℝ in (0 : ℝ)..n, F 0 t) -
        (F 0 0 + F 0 n) / 2 - (∑ r ∈ range q, T r) = R q := by
    dsimp only [T, R]
    linarith only [he q]
  have hrec : R k - T k = R (k + 1) := by
    have h₀ := heq k
    have h₁ := heq (k + 1)
    rw [sum_range_succ (f := T)] at h₁
    linarith only [h₀, h₁]
  rw [heq k]
  have heven := Real.even_nonneg_of_monotone_derivative_chain F hd hm hl hf
  by_cases hz : F (2 * k + 2) 0 = 0
  · have hz₀ := Real.eq_zero_of_monotone_tendsto_zero (hm (2 * k + 2)) (hl (2 * k + 2)) hz
    have hz₁ : ∀ x ∈ Ici (0 : ℝ), F (2 * k + 1) x = 0 := by
      apply Real.eq_zero_of_hasDerivWithinAt_eq_zero_tendsto _ (hl (2 * k + 1))
      intro x hx
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hz₀ x hx] using hd (2 * k + 1) x hx
    have hR : R k = 0 := by
      dsimp only [R]
      have hi : (∫ t in (0 : ℝ)..n,
          ((bernoulli (2 * k + 2) : ℝ) - periodicBernoulli (2 * k + 2) t) *
            F (2 * k + 2) t) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with x hx
        rw [uIoc_of_le (Nat.cast_nonneg n)] at hx
        rw [hz₀ x hx.1.le, mul_zero]
      rw [hi, mul_zero]
    refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    rw [hR, hz₁ n (Nat.cast_nonneg n), hz₁ 0 le_rfl]
    ring
  have hp : 0 < F (2 * k + 2) 0 := by
    apply lt_of_le_of_ne _ (Ne.symm hz)
    simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using heven (k + 1) 0 le_rfl
  have hpnext : 0 < F (2 * (k + 1) + 2) 0 := by
    have h := Real.even_jet_pos_of_monotone_derivative_chain F hd hm hl hf
      (k := k + 1) (by simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using hp)
    simpa only [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega] using h
  have hsign (q : ℕ) (hpos : 0 < F (2 * q + 2) 0) :
      0 < (-1 : ℝ) ^ (q + 2) * R q := by
    have hnonneg : ∀ x ∈ Icc (0 : ℝ) n, 0 ≤ F (2 * q + 2) x := by
      intro x hx
      simpa only [show 2 * (q + 1) = 2 * q + 2 by omega] using (heven (q + 1) x hx.1)
    have H := sign_mul_intervalIntegral_bernoulli_sub_periodicBernoulli_mul_pos
      (m := q + 1) (by omega) (Nat.cast_pos.mpr hn)
      ((hc (2 * q + 2)).mono fun _ hx => hx.1) hnonneg hpos
    simp only [show 2 * (q + 1) = 2 * q + 2 by omega] at H
    have hh := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (2 * q + 2)))) H
    dsimp only [R]
    nlinarith only [hh]
  obtain ⟨θ, hθ, hθeq⟩ := exists_remainder_factor_of_strict_signed_remainders
    (pow_ne_zero (k + 2) (by norm_num : (-1 : ℝ) ≠ 0)) (hsign k hp)
    (by rw [hrec]; have h := hsign (k + 1) hpnext; rw [show k + 1 + 2 = k + 2 + 1 by omega,
        pow_succ] at h; nlinarith only [h])
  refine ⟨θ, hθ, ?_⟩
  calc
    R k = θ * T k := hθeq
    _ = _ := by dsimp only [T]; ring
end Real.EulerMaclaurin


/-- The Bernoulli difference kernel preserves absolute integrability of a weight. -/
theorem integrableOn_bernoulli_sub_periodicBernoulli_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    {μ : Measure ℝ} {s : Set ℝ} {F : ℝ → E} (hi : IntegrableOn F s μ) :
    IntegrableOn (fun x => ((bernoulli n : ℝ) - periodicBernoulli n x) • F x)
      s μ := by
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le n
  exact (hi.bdd_smul (‖(bernoulli n : ℝ)‖ + M)
    (measurable_const.sub (measurable_periodicBernoulli n)).aestronglyMeasurable
    (ae_of_all _ (fun x => (norm_sub_le _ _).trans (add_le_add le_rfl (hM x))))).congr
    (ae_of_all _ fun _ => by simp only [Pi.smul_apply', Pi.sub_apply])

/-- An integrable nonnegative weight continuous and positive at zero gives a strict tail sign. -/
theorem sign_mul_integral_bernoulli_sub_periodicBernoulli_mul_pos_of_continuousWithinAt
    {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ} (hi : IntegrableOn F (Ioi (0 : ℝ)))
    (hc : ContinuousWithinAt F (Ici 0) 0) (hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F x)
    (hp : 0 < F 0) :
    0 < (-1 : ℝ) ^ (m + 1) * ∫ x in Ioi (0 : ℝ),
      ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) * F x := by
  let K := fun x => (bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x
  let σ := (-1 : ℝ) ^ (m + 1)
  have hki : IntegrableOn (fun x => K x * F x) (Ioi (0 : ℝ)) := by
    simpa only [smul_eq_mul] using integrableOn_bernoulli_sub_periodicBernoulli_smul (2 * m) hi
  have hnear : {x | 0 < F x} ∈ 𝓝[Ici (0 : ℝ)] 0 := hc.eventually (lt_mem_nhds hp)
  obtain ⟨δ, hδ, hδF⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  rw [← MeasureTheory.integral_const_mul]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_) (hki.const_mul σ)).mpr
  · have hs : Ioo (0 : ℝ) r ⊆
        Function.support (fun x => σ * (K x * F x)) ∩ Ioi 0 := by
      intro x hx
      have hxδ : x ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2.trans_le (min_le_left _ _)
      have hpos := hδF ⟨hxδ, hx.1.le⟩
      have hfrac : 0 < Int.fract x := by
        rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2.trans_le (min_le_right _ _)⟩]
        exact hx.1
      have hkernel := negOnePow_mul_bernoulli_sub_periodicBernoulli_pos hm hfrac
      refine ⟨Function.mem_support.mpr ?_, hx.1⟩
      have h := mul_pos hkernel hpos
      dsimp only [σ, K, Pi.zero_apply]
      nlinarith only [h]
    exact ((Measure.measure_Ioo_pos volume).mpr hr).trans_le (measure_mono hs)
  · have h := mul_nonneg (negOnePow_mul_bernoulli_sub_periodicBernoulli_nonneg hm x) (hn x hx)
    dsimp only [σ, K, Pi.zero_apply]
    nlinarith only [h]

namespace Real.EulerMaclaurin
/-- The infinite even-kernel formula follows from convergence of the sums and integrals. -/
theorem sum_eq_integral_add_even_kernel_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → ℝ → E) (k : ℕ)
    (hc : ContinuousOn (F (2 * k + 2)) (Ici 0))
    (hd : ∀ j < 2 * k + 2, ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (F j) (F (j + 1) x) (Ici 0) x)
    (hl : ∀ j ≤ 2 * k + 1, Tendsto (F j) atTop (𝓝 0))
    (hi : IntegrableOn (F (2 * k + 2)) (Ioi (0 : ℝ))) (I S : E)
    (hI : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, F 0 t) atTop (𝓝 I))
    (hS : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), F 0 j) atTop (𝓝 S)) :
    S = I + (1 / 2 : ℝ) • F 0 0 -
      (∑ r ∈ range k, ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) • F (2 * r + 1) 0) +
      ((2 * k + 2).factorial : ℝ)⁻¹ • ∫ t in Ioi (0 : ℝ),
        ((bernoulli (2 * k + 2) : ℝ) - periodicBernoulli (2 * k + 2) t) • F (2 * k + 2) t := by
  have hzero := (hl 0 (by omega)).comp tendsto_natCast_atTop_atTop
  have hboundary : Tendsto (fun n : ℕ => ∑ r ∈ range k,
      ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) •
        (F (2 * r + 1) n - F (2 * r + 1) 0)) atTop
      (𝓝 (-∑ r ∈ range k,
        ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) • F (2 * r + 1) 0)) := by
    rw [← Finset.sum_neg_distrib]
    apply tendsto_finsetSum (range k)
    intro r hr
    have h := (((hl (2 * r + 1) (by have := mem_range.mp hr; omega)).comp
      tendsto_natCast_atTop_atTop).sub_const (F (2 * r + 1) 0)).const_smul
      ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial)
    simpa only [zero_sub, smul_neg, Function.comp_def] using h
  have hki := integrableOn_bernoulli_sub_periodicBernoulli_smul (2 * k + 2) hi
  have hR := (intervalIntegral_tendsto_integral_Ioi 0 hki tendsto_natCast_atTop_atTop).const_smul
    ((2 * k + 2).factorial : ℝ)⁻¹
  have H := (((hI.comp tendsto_natCast_atTop_atTop).add
    ((hzero.const_add (F 0 0)).const_smul (1 / 2 : ℝ))).add hboundary).add hR
  simp only [add_zero, ← sub_eq_add_neg] at H
  apply tendsto_nhds_unique hS
  apply H.congr'
  apply Eventually.of_forall
  intro n
  exact (sum_range_eq_even_kernel_of_derivative_chain F n k
    (hc.mono fun _ hx => hx.1)
    (fun j hj x hx => (hd j hj x hx.1).mono fun _ hy => hy.1)).symm
end Real.EulerMaclaurin

namespace Real.EulerMaclaurin
/-- A nonnegative decaying monotone derivative chain gives a strict infinite envelope. -/
theorem exists_tail_remainder_factor_of_nonneg_derivative_chain (F : ℕ → ℝ → ℝ)
    (hd : ∀ j, ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (F j) (F (j + 1) x) (Ici 0) x)
    (hm : ∀ j, MonotoneOn (F j) (Ici 0) ∨ AntitoneOn (F j) (Ici 0))
    (hl : ∀ j, Tendsto (F j) atTop (𝓝 0))
    (hf : ∀ x ∈ Ici (0 : ℝ), 0 ≤ F 0 x) (I S : ℝ)
    (hI : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, F 0 t) atTop (𝓝 I))
    (hS : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), F 0 j) atTop (𝓝 S)) (k : ℕ) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      S - I - F 0 0 / 2 +
        (∑ r ∈ range k, (bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial * F (2 * r + 1) 0) =
      -θ * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2).factorial * F (2 * k + 1) 0 := by
  let R := fun q => ((2 * q + 2).factorial : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ),
    ((bernoulli (2 * q + 2) : ℝ) - periodicBernoulli (2 * q + 2) t) * F (2 * q + 2) t
  let T := fun q => -(bernoulli (2 * q + 2) : ℝ) / (2 * q + 2).factorial * F (2 * q + 1) 0
  have hi (q : ℕ) : IntegrableOn (F (2 * q + 2)) (Ioi (0 : ℝ)) :=
    Real.integrableOn_of_monotone_derivative_tendsto_zero
      (by simpa only [show 2 * q + 1 + 1 = 2 * q + 2 by omega] using hd (2 * q + 1))
      (hm (2 * q + 2)) (hl (2 * q + 1)) (hl (2 * q + 2))
  have he (q : ℕ) := sum_eq_integral_add_even_kernel_of_tendsto F q
    (fun x hx => (hd (2 * q + 2) x hx).continuousWithinAt)
    (fun j _ x hx => hd j x hx) (fun j _ => hl j) (hi q) I S hI hS
  simp only [smul_eq_mul] at he
  have heq (q : ℕ) : S - I - F 0 0 / 2 + (∑ r ∈ range q, -T r) = R q := by
    dsimp only [T, R]
    simp only [neg_mul, neg_div, neg_neg]
    linarith only [he q]
  have hrec : R k - T k = R (k + 1) := by
    have h₀ := heq k
    have h₁ := heq (k + 1)
    rw [sum_range_succ (f := fun r => -T r)] at h₁
    linarith only [h₀, h₁]
  have heqk : S - I - F 0 0 / 2 +
      (∑ r ∈ range k, (bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial * F (2 * r + 1) 0) =
        R k := by simpa only [T, neg_mul, neg_div, neg_neg] using heq k
  rw [heqk]
  have heven := Real.even_nonneg_of_monotone_derivative_chain F hd hm hl hf
  by_cases hz : F (2 * k + 2) 0 = 0
  · have hz₀ := Real.eq_zero_of_monotone_tendsto_zero (hm (2 * k + 2)) (hl (2 * k + 2)) hz
    have hz₁ : ∀ x ∈ Ici (0 : ℝ), F (2 * k + 1) x = 0 := by
      apply Real.eq_zero_of_hasDerivWithinAt_eq_zero_tendsto _ (hl (2 * k + 1))
      intro x hx
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hz₀ x hx] using hd (2 * k + 1) x hx
    have hR : R k = 0 := by
      dsimp only [R]
      have hi₀ : (∫ t in Ioi (0 : ℝ),
          ((bernoulli (2 * k + 2) : ℝ) - periodicBernoulli (2 * k + 2) t) *
            F (2 * k + 2) t) = 0 := by
        apply setIntegral_eq_zero_of_ae_eq_zero
        exact Eventually.of_forall fun x hx => by rw [hz₀ x hx.le, mul_zero]
      rw [hi₀, mul_zero]
    refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    rw [hR, hz₁ 0 le_rfl]
    ring
  have hp : 0 < F (2 * k + 2) 0 := by
    apply lt_of_le_of_ne _ (Ne.symm hz)
    simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using heven (k + 1) 0 le_rfl
  have hpnext : 0 < F (2 * (k + 1) + 2) 0 := by
    have h := Real.even_jet_pos_of_monotone_derivative_chain F hd hm hl hf
      (k := k + 1) (by simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using hp)
    simpa only [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega] using h
  have hsign (q : ℕ) (hpos : 0 < F (2 * q + 2) 0) :
      0 < (-1 : ℝ) ^ (q + 2) * R q := by
    have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F (2 * q + 2) x := by
      intro x hx
      simpa only [show 2 * (q + 1) = 2 * q + 2 by omega] using (heven (q + 1) x hx.le)
    have H := sign_mul_integral_bernoulli_sub_periodicBernoulli_mul_pos_of_continuousWithinAt
      (m := q + 1) (by omega) (hi q) (hd (2 * q + 2) 0 le_rfl).continuousWithinAt hnonneg hpos
    simp only [show 2 * (q + 1) = 2 * q + 2 by omega] at H
    have hh := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (2 * q + 2)))) H
    dsimp only [R]
    nlinarith only [hh]
  obtain ⟨θ, hθ, hθeq⟩ := exists_remainder_factor_of_strict_signed_remainders
    (pow_ne_zero (k + 2) (by norm_num : (-1 : ℝ) ≠ 0)) (hsign k hp)
    (by rw [hrec]; have h := hsign (k + 1) hpnext; rw [show k + 1 + 2 = k + 2 + 1 by omega,
        pow_succ] at h; nlinarith only [h])
  refine ⟨θ, hθ, ?_⟩
  calc
    R k = θ * T k := hθeq
    _ = _ := by dsimp only [T]; ring
end Real.EulerMaclaurin
