/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Strict signs of periodic Bernoulli remainders

Signed odd Bernoulli polynomials are positive on the open first half interval,
by strict concavity and their endpoint values. Their derivatives make the signed
even polynomials strictly monotone. Hence the even endpoint-minus-periodic kernel
has a strict alternating sign off the integer lattice.

A nonnegative integrable weight that is positive on the first unit interval gives
a strictly signed kernel integral. Strict alternation at two successive remainder
orders then yields a first-omitted-term factor in `(0,1)`.

## Main results

* `negOnePow_mul_bernoulli_sub_periodicBernoulli_pos`: strict kernel sign.
* `sign_mul_integral_bernoulli_sub_periodicBernoulli_mul_pos`: strict integral sign.
* `exists_remainder_factor_of_successive_alternation`: strict enveloping factors.

The proofs use Mathlib's Bernoulli calculus, strict concavity criterion and integral
positivity criterion, together with the non-strict periodic Bernoulli API.
-/

public noncomputable section
open Set Real MeasureTheory Filter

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

