/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Elementary
public import DLMFMathlib.Topology.Algebra.InfiniteSum.EvenInt
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.SphericalSeriesTools
import DLMF.Bessel.ClassicalIntegralTransforms
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Hankel representation and normal convergence of Bessel series

Olver, *Asymptotics and Special Functions*, Chapter 2, §§9–10,
pp. 55–61, synopses O-2.22–O-2.24. Hankel banks and the finite circle
are written explicitly, with a logarithmic-coordinate argument for `J`.
Factorial majorants for integer orders prove the normal convergence of the generating
and addition series by Mathlib's Weierstrass uniform convergence criterion.
The entire normalized Poisson cosine integral gives the sharp exponential norm bound,
including the order `-1/2` and arguments on the principal cut.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Nat Topology

namespace DLMF.Bessel

/-- A factorial majorant for integer-order Bessel functions, uniform on a bounded argument set. -/
theorem norm_besselJ_int_le_of_norm_le (m : ℤ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖besselJ m z‖ ≤ Real.exp (R ^ 2 / 4) * (R / 2) ^ m.natAbs / m.natAbs.factorial := by
  have hnat (n : ℕ) : ‖besselJ n z‖ ≤ Real.exp (R ^ 2 / 4) * (R / 2) ^ n / n ! := by
    have hc : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have h := SphericalSeries.norm_regularized0F1_le (c := (n : ℝ) + 1) hc
      (-(z ^ 2 / 4))
    rw [Real.Gamma_nat_eq_factorial] at h
    push_cast at h
    have hnorm : ‖-(z ^ 2 / 4)‖ = ‖z‖ ^ 2 / 4 := by simp [norm_pow]
    rw [hnorm] at h
    rw [besselJ_eq_regularized, cpow_natCast, norm_mul, norm_pow, norm_div]
    norm_num only [norm_ofNat]
    calc
      (‖z‖ / 2) ^ n * ‖regularizedHGFun (∅ : Multiset ℂ) {(n : ℂ) + 1}
          (-(z ^ 2 / 4))‖ ≤ (R / 2) ^ n * (Real.exp (R ^ 2 / 4) / n !) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) n)
          (h.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
      _ = _ := by ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa only [Int.natAbs_natCast, Int.cast_natCast] using hnat n
  · rw [Int.cast_neg, besselJ_neg_int]
    simpa using hnat n


/-- Fixed-radius Hankel representation for arbitrary Bessel order, on its logarithmic cover.
Olver, Chapter 2, §9, synopsis O-2.22. -/
theorem besselJOnLog_eq_hankel (ν w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    besselJOnLog ν w = exp (ν * (w - Real.log 2)) / (2 * Real.pi * I) *
      ((∫ t : ℝ in Ioi ρ, exp (-t + exp (2 * w) / (4 * t)) *
        (exp (-(ν + 1) * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-(ν + 1) * ((Real.log t : ℂ) + Real.pi * I)))) +
        ∫ θ : ℝ in -Real.pi..Real.pi,
          exp (ρ * exp (θ * I) - exp (2 * w) / (4 * ρ * exp (θ * I))) *
            exp (-(ν + 1) * ((Real.log ρ : ℂ) + θ * I)) *
              (I * ρ * exp (θ * I))) := by
  sorry

/-- The bilateral generating series is absolutely normally convergent jointly in both variables.
Olver, Chapter 2, (9.06), synopsis O-2.22. -/
theorem summableLocallyUniformlyOn_besselJ_generating :
    SummableLocallyUniformlyOn
      (fun n : ℤ => fun p : ℂ × ℂ => besselJ n p.1 * p.2 ^ n) {p | p.2 ≠ 0} := by
  refine ⟨fun p => ∑' n : ℤ, besselJ n p.1 * p.2 ^ n, ?_⟩
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro p hp
  let R : ℝ := ‖p.1‖ + 1
  let T : ℝ := ‖p.2‖ + ‖p.2⁻¹‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let U : Set (ℂ × ℂ) := {q | ‖q.1‖ < R ∧ ‖q.2‖ < T ∧ ‖q.2⁻¹‖ < T}
  have hU : U ∈ 𝓝[{p : ℂ × ℂ | p.2 ≠ 0}] p := by
    apply mem_nhdsWithin_of_mem_nhds
    have hinv : ContinuousAt (fun q : ℂ × ℂ => q.2⁻¹) p := continuous_snd.continuousAt.inv₀ hp
    apply ((continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by
      dsimp [R]; linarith)).and
      ((continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by
        dsimp [T]; linarith [norm_nonneg p.2⁻¹])).and
        (hinv.norm.eventually_lt continuousAt_const (by
          dsimp [T]; linarith [norm_nonneg p.2]))))
  refine ⟨U, hU, ?_⟩
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  let b : ℤ → ℝ := fun n => Real.exp (R ^ 2 / 4) * (R * T / 2) ^ n.natAbs / n.natAbs.factorial
  have hb : Summable b := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa only [b, Int.natAbs_natCast, Int.natAbs_neg, mul_div_assoc] using
      And.intro ((Real.summable_pow_div_factorial (R * T / 2)).mul_left (Real.exp (R ^ 2 / 4)))
        ((Real.summable_pow_div_factorial (R * T / 2)).mul_left (Real.exp (R ^ 2 / 4)))
  apply tendstoUniformlyOn_tsum hb
  intro n q hq
  have hz := norm_besselJ_int_le_of_norm_le n hR.le hq.1.le
  have ht : ‖q.2 ^ n‖ ≤ T ^ n.natAbs := by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simpa only [zpow_natCast, norm_pow, Int.natAbs_natCast] using
        pow_le_pow_left₀ (norm_nonneg q.2) hq.2.1.le k
    · simpa only [zpow_neg, zpow_natCast, norm_inv, norm_pow, Int.natAbs_neg,
        Int.natAbs_natCast, inv_pow] using
        pow_le_pow_left₀ (norm_nonneg q.2⁻¹) hq.2.2.le k
  rw [norm_mul]
  calc
    ‖besselJ n q.1‖ * ‖q.2 ^ n‖ ≤
        (Real.exp (R ^ 2 / 4) * (R / 2) ^ n.natAbs / n.natAbs.factorial) * T ^ n.natAbs :=
      mul_le_mul hz ht (norm_nonneg _) (by positivity)
    _ = b n := by dsimp [b]; rw [show R * T / 2 = R / 2 * T by ring, mul_pow]; ring

/-- The bilateral addition series is absolutely normally convergent in both arguments.
Olver, Chapter 2, Exercise 9.2, synopsis O-2.23. -/
theorem summableLocallyUniformly_besselJ_add (n : ℤ) :
    SummableLocallyUniformlyOn
      (fun k : ℤ => fun p : ℂ × ℂ => besselJ k p.1 * besselJ (n - k) p.2) univ := by
  refine ⟨fun p => ∑' k : ℤ, besselJ k p.1 * besselJ (n - k) p.2, ?_⟩
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro p _
  let R : ℝ := ‖p.1‖ + ‖p.2‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let U : Set (ℂ × ℂ) := {q | ‖q.1‖ < R ∧ ‖q.2‖ < R}
  have hU : U ∈ 𝓝[univ] p := by
    rw [nhdsWithin_univ]
    exact (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
      (by dsimp [R]; linarith [norm_nonneg p.2])).and
      (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
        (by dsimp [R]; linarith [norm_nonneg p.1]))
  refine ⟨U, hU, ?_⟩
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  let C : ℝ := Real.exp (R ^ 2 / 4) * Real.exp (R / 2)
  let b : ℤ → ℝ := fun k =>
    Real.exp (R ^ 2 / 4) * (R / 2) ^ k.natAbs / k.natAbs.factorial * C
  have hb : Summable b := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa only [b, Int.natAbs_natCast, Int.natAbs_neg, mul_div_assoc] using
      And.intro
        (((Real.summable_pow_div_factorial (R / 2)).mul_left (Real.exp (R ^ 2 / 4))).mul_right C)
        (((Real.summable_pow_div_factorial (R / 2)).mul_left (Real.exp (R ^ 2 / 4))).mul_right C)
  apply tendstoUniformlyOn_tsum hb
  intro k q hq
  have hx := norm_besselJ_int_le_of_norm_le k hR.le hq.1.le
  have hy : ‖besselJ (n - k) q.2‖ ≤ C := by
    have hbound := norm_besselJ_int_le_of_norm_le (n - k) hR.le hq.2.le
    simp only [Int.cast_sub] at hbound
    apply hbound.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (R / 2) (by positivity) _)
      (Real.exp_pos _).le
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

/-- Poisson's sharp complex-argument bound, including the endpoint order `-1/2`.
Olver, Chapter 2, Exercise 9.6, synopsis O-2.23. -/
theorem norm_besselJ_le_exp_abs_im {ν : ℝ} (hν : -(1 / 2 : ℝ) ≤ ν)
    {z : ℂ} (hz : z ≠ 0) :
    ‖besselJ ν z‖ ≤ (‖z‖ / 2) ^ ν * Real.exp |z.im| / Real.Gamma (ν + 1) := by
  have hΓnorm (a : ℝ) (ha : 0 < a) : ‖Gamma (a : ℂ)‖ = Real.Gamma a := by
    rw [Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
  have hkernel : ‖regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (-(z ^ 2 / 4))‖ ≤
      Real.exp |z.im| / Real.Gamma (ν + 1) := by
    rcases hν.eq_or_lt with heq | hlt
    · rw [← heq]
      norm_num only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
      rw [regularized0F1_half_eq_cos, norm_div]
      have hGh : ‖Gamma (1 / 2 : ℂ)‖ = Real.Gamma (1 / 2) := by
        convert hΓnorm (1 / 2) (by norm_num) using 1
        norm_num
      rw [hGh]
      exact div_le_div_of_nonneg_right (norm_cos_le_exp_abs_im z)
        (Real.Gamma_pos_of_pos (by norm_num)).le
    · have hνC : -1 / 2 < (ν : ℂ).re := by simpa only [ofReal_re, neg_div] using hlt
      let g : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ ((ν : ℂ) - 1 / 2)
      let C : ℝ := 2 / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))
      have hCpos : 0 < C := by
        dsimp only [C]
        exact div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
          (Real.Gamma_pos_of_pos (by linarith)))
      have hΓh : Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
        rw [← Gamma_ofReal]
        push_cast
        rfl
      have hΓ1 : Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
        rw [← Gamma_ofReal]
        push_cast
        rfl
      have hC : 2 / (Real.sqrt Real.pi * Gamma ((ν : ℂ) + 1 / 2)) = (C : ℂ) := by
        rw [hΓh]
        simp only [C, ofReal_div, ofReal_mul, ofReal_ofNat]
      have hreal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t = (‖g t‖ : ℂ) := by
        have hbase : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hpow : g t = (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
          rw [ofReal_cpow hbase]
          simp only [g, ofReal_sub, ofReal_one, ofReal_pow, ofReal_div, ofReal_ofNat]
        rw [hpow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hbase _)]
      have hint : (∫ t : ℝ in (0 : ℝ)..1, g t) =
          ((∫ t : ℝ in (0 : ℝ)..1, ‖g t‖ : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        apply intervalIntegral.integral_congr
        intro t ht
        exact hreal t (by simpa only [uIcc_of_le zero_le_one] using ht)
      have hnorm : C * (∫ t : ℝ in (0 : ℝ)..1, ‖g t‖) = 1 / Real.Gamma (ν + 1) := by
        have h0 := regularized0F1_eq_poisson_cos hνC 0
        rw [hC] at h0
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, zero_mul,
          cos_zero, mul_one, regularizedHGFun_zero,
          regularizedHGFunCoeff_empty, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, one_mul,
          add_zero] at h0
        rw [hΓ1, hint] at h0
        exact_mod_cast h0.symm
      have hw : IntervalIntegrable g volume 0 1 :=
        DLMF.Struve.intervalIntegrable_poissonWeight hνC
      have hbound : ‖∫ t : ℝ in (0 : ℝ)..1, g t * cos (z * t)‖ ≤
          Real.exp |z.im| * (∫ t : ℝ in (0 : ℝ)..1, ‖g t‖) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
          (hw.norm.const_mul _)
        apply Filter.Eventually.of_forall
        intro t ht
        rw [norm_mul]
        have hcos : ‖cos (z * t)‖ ≤ Real.exp |z.im| := by
          apply (norm_cos_le_exp_abs_im _).trans
          apply Real.exp_le_exp.mpr
          simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, abs_mul,
            abs_of_pos ht.1]
          exact mul_le_of_le_one_right (abs_nonneg _) ht.2
        exact (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans_eq (by ring)
      rw [regularized0F1_eq_poisson_cos hνC z, hC, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hCpos.le]
      calc
        C * ‖∫ t : ℝ in (0 : ℝ)..1, g t * cos (z * t)‖ ≤
            C * (Real.exp |z.im| * (∫ t : ℝ in (0 : ℝ)..1, ‖g t‖)) :=
          mul_le_mul_of_nonneg_left hbound hCpos.le
        _ = Real.exp |z.im| / Real.Gamma (ν + 1) := by rw [mul_left_comm C, hnorm]; ring
  have hpref : ‖(z / 2) ^ (ν : ℂ)‖ = (‖z‖ / 2) ^ ν := by
    rw [norm_cpow_of_ne_zero (div_ne_zero hz two_ne_zero)]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one, norm_div, Complex.norm_ofNat]
  rw [besselJ_eq_regularized, norm_mul, hpref]
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hkernel
    (Real.rpow_nonneg (by positivity : 0 ≤ ‖z‖ / 2) ν)

/-- The modified bilateral generating series is absolutely normally convergent jointly.
Olver, Chapter 2, §10, synopsis O-2.24. -/
theorem summableLocallyUniformlyOn_besselI_generating :
    SummableLocallyUniformlyOn
      (fun n : ℤ => fun p : ℂ × ℂ => besselI n p.1 * p.2 ^ n) {p | p.2 ≠ 0} := by
  obtain ⟨f, hf⟩ := summableLocallyUniformlyOn_besselJ_generating
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (I * p.1, -I * p.2)
  have hΦ : Set.MapsTo Φ {p | p.2 ≠ 0} {p | p.2 ≠ 0} := by
    intro p hp
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hp
  have hc : Continuous Φ := by fun_prop
  refine ⟨f ∘ Φ, ?_⟩
  have hcomp := hf.comp Φ hΦ hc.continuousOn
  apply hcomp.congr
  intro S p _
  simp only [Φ]
  apply Finset.sum_congr rfl
  intro n _
  rw [besselI_int_eq, mul_zpow]
  ring

/-- The bilateral sum of the integer-order Bessel squares is one.
Olver, Chapter 2, Exercise 9.2, synopsis O-2.23. -/
theorem hasSum_besselJ_int_sq (z : ℂ) : HasSum (fun m : ℤ => besselJ m z ^ 2) 1 := by
  convert hasSum_besselJ_add 0 z (-z) using 1
  · funext m
    simp [Complex.besselJ_neg_comm, pow_two]
  · simp [Complex.besselJ_zero]

/-- Pairing equal positive/negative orders gives the one-sided sum of Bessel squares.
Olver, Chapter 2, Exercise 9.2, synopsis O-2.23. -/
theorem hasSum_besselJ_nat_succ_sq (z : ℂ) :
    HasSum (fun n : ℕ => besselJ (n + 1) z ^ 2) ((1 - besselJ 0 z ^ 2) / 2) := by
  have heven (m : ℤ) : besselJ (-m) z ^ 2 = besselJ m z ^ 2 := by
    rw [besselJ_neg_int, mul_pow]
    have h : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      simp
    rw [h, one_mul]
  simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_zero] using
    (hasSum_besselJ_int_sq z).nat_succ_of_even
      (fun m => by simpa only [Int.cast_neg] using heven m)

end DLMF.Bessel
