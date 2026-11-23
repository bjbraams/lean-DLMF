/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import DLMF.Gamma.Asymptotics.Stirling
public import DLMFMathlib.Analysis.EulerMaclaurin
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import DLMFMathlib.Analysis.Integral.BoundedPowerKernel
import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
import DLMFMathlib.Analysis.Complex.ShiftedNorm

/-!
# Stieltjes's remainder for the logarithmic Stirling expansion

The exact periodic-Bernoulli integral, sharp angular majorant and positive-axis
first-omitted-term bound of Olver, *Asymptotics and Special Functions*,
Chapter 8, §4, pp. 293–295. The logarithm is TauCeti's analytic `logGamma`, real
on the positive axis, rather than the principal logarithm of a Gamma value.
Absolute convergence uses boundedness of periodic Bernoulli functions and the
bounded-weight power-kernel criterion in `DLMFMathlib`, based on TauCeti's slit-plane bounds.
The strict positive-axis sign and first-omitted-term bound use Binet's positive partial
fractions and their Laplace integrals. The sharp angular bound combines the even periodic-
Bernoulli endpoint bound with the half-angle lower bound for `‖t + z‖`.
-/

public noncomputable section

open Complex MeasureTheory Set Finset
open scoped Real Nat

namespace DLMF.Gamma

/-- The logarithmic Stirling remainder after the terms with indices `1 <= k < m`.
Its integral formula is used only for `m >= 1` on the principal slit plane.
Olver, Chapter 8, §4, p. 293. -/
@[expose]
def logGammaStieltjesRemainder (m : ℕ) (z : ℂ) : ℂ :=
  TauCeti.logGamma z - ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) -
    ∑ k ∈ Icc 1 (m - 1), (bernoulli (2 * k) : ℂ) /
      ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1))

/-- The defining residual of the logarithmic Stirling expansion. -/
theorem logGammaStieltjesRemainder_def (m : ℕ) (z : ℂ) :
    logGammaStieltjesRemainder m z =
      TauCeti.logGamma z - ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) -
        ∑ k ∈ Icc 1 (m - 1), (bernoulli (2 * k) : ℂ) /
          ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1)) := rfl

/-- On the positive real axis, the logarithmic Stirling remainder is the real Laplace
integral of Binet's Bernoulli remainder. The formula also holds at index zero. -/
theorem logGammaStieltjesRemainder_ofReal (m : ℕ) {x : ℝ} (hx : 0 < x) :
    logGammaStieltjesRemainder m x = ((∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * (binetBeta t / t - binetPoly (m - 1) t) : ℝ) : ℂ) := by
  rw [logGammaStieltjesRemainder, TauCeti.logGamma_ofReal hx, ← Complex.ofReal_log hx.le]
  have he := congrArg Complex.ofReal (log_Gamma_sub_stirling_eq_integral (m - 1) hx)
  push_cast at he ⊢
  linear_combination (norm := ring_nf) he

/-- Passing to the next truncation subtracts the next Bernoulli term. This identity
also holds at index zero and at totalized exceptional complex arguments. -/
theorem logGammaStieltjesRemainder_succ (m : ℕ) (z : ℂ) :
    logGammaStieltjesRemainder (m + 1) z = logGammaStieltjesRemainder m z -
      (bernoulli (2 * m) : ℂ) / ((2 * m : ℂ) * (2 * m - 1) * z ^ (2 * m - 1)) := by
  cases m with
  | zero => simp [logGammaStieltjesRemainder]
  | succ m =>
    simp only [logGammaStieltjesRemainder, Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring

/-- The periodic-Bernoulli integrand is absolutely integrable on the principal cut
for every positive remainder index. Olver, Chapter 8, §4, p. 293. -/
theorem integrableOn_logGammaStieltjesRemainder {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ =>
      ((bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t) /
        ((2 * m : ℂ) * ((t : ℂ) + z) ^ (2 * m))) (Ioi 0) := by
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le (2 * m)
  have hg : AEStronglyMeasurable (fun t : ℝ =>
      (bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t)
      (volume.restrict (Ioi 0)) :=
    (measurable_const.sub (Complex.measurable_ofReal.comp
      (measurable_periodicBernoulli (2 * m)))).aestronglyMeasurable
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖(bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t‖ ≤
        ‖(bernoulli (2 * m) : ℂ)‖ + M := by
    apply ae_of_all
    intro t
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (by simpa only [Complex.norm_real] using hM t))
  have hs : (-((2 * m : ℕ) : ℂ)).re < -1 := by
    simp only [neg_re, natCast_re]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    linarith
  have hi := integrableOn_ofReal_add_cpow_smul_of_bounded hz hs hg hb
  refine IntegrableOn.congr_fun (hi.div_const (2 * m : ℂ)) (fun t ht => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, cpow_neg, cpow_natCast, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Stieltjes's exact integral remainder on the principal slit plane.
Olver, Chapter 8, §4, p. 293. -/
theorem logGammaStieltjesRemainder_eq_integral {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : z ∈ slitPlane) :
    logGammaStieltjesRemainder m z =
      ∫ t in Ioi (0 : ℝ),
        ((bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t) /
          ((2 * m : ℂ) * ((t : ℂ) + z) ^ (2 * m)) := by
  have hbase :
    logGammaStieltjesRemainder 1 z =
      (∫ t in Ioi (0 : ℝ),
        ((bernoulli 2 : ℂ) - periodicBernoulli 2 t) / (2 * ((t : ℂ) + z) ^ 2)) := by
    have hweight (t : ℝ) :
      (binetWeight t : ℂ) = ((bernoulli 2 : ℂ) - periodicBernoulli 2 t) / 2 := by
      simp only [binetWeight, periodicBernoulli, bernoulliFun_two, bernoulli_two]
      push_cast
      ring
    have hR : logGammaStieltjesRemainder 1 z = binetMu z := by
      rw [logGammaStieltjesRemainder, logGamma_eq_binetExponent hz, binetExponent]
      simp only [Finset.Icc_eq_empty_of_lt (by omega : (1 : ℕ) - 1 < 1),
        Finset.sum_empty, sub_zero]
      have hl := Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)
      push_cast at hl ⊢
      rw [← hl]
      ring
    rw [hR, binetMu]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [hweight, div_div, add_comm z]
  have hperiodic (n : ℕ) (hn : 1 ≤ n) :
      logGammaStieltjesRemainder (n + 1) z = -(2 * n : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (periodicBernoulli (2 * n) t : ℂ) /
          ((t : ℂ) + z) ^ (2 * n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hs := integral_bernoulli_sub_periodicBernoulli_div_pow (p := 2) (by omega) hz
      have hb := hbase
      have hr := logGammaStieltjesRemainder_succ 1 z
      norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat,
        mul_one, pow_one] at hs hr ⊢
      rw [hb] at hr
      linear_combination hr + hs
    | succ n hn ih =>
      have hs := integral_periodicBernoulli_div_pow_two_mul hn hz
      rw [logGammaStieltjesRemainder_succ (n + 1), ih]
      push_cast
      linear_combination -hs
  have he := hperiodic m hm
  rw [logGammaStieltjesRemainder_succ] at he
  have hs := integral_bernoulli_sub_periodicBernoulli_div_pow (p := 2 * m) (by omega) hz
  push_cast at hs
  linear_combination he - hs

/-- On the positive axis Stieltjes's remainder has the strict sign and smaller
magnitude of the first omitted Bernoulli term. Olver, Chapter 8, §4, p. 294. -/
theorem logGammaStieltjesRemainder_sign_and_norm_lt {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : 0 < x) :
    (logGammaStieltjesRemainder m x).im = 0 ∧
      0 < (bernoulli (2 * m) : ℝ) * (logGammaStieltjesRemainder m x).re ∧
      ‖logGammaStieltjesRemainder m x‖ <
        |(bernoulli (2 * m) : ℝ)| /
          ((2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1)) := by
  have hr := logGammaStieltjesRemainder_ofReal m hx
  have hn := logGammaStieltjesRemainder_ofReal (m + 1) hx
  have hmi : m - 1 + 1 = m := by omega
  have hpos : 0 < (-1 : ℝ) ^ (m - 1) * (logGammaStieltjesRemainder m x).re := by
    rw [hr, ofReal_re]
    exact mul_integral_exp_mul_binetBeta_div_sub_binetPoly_pos (m - 1) hx
  have hneg : 0 < -((-1 : ℝ) ^ (m - 1)) * (logGammaStieltjesRemainder (m + 1) x).re := by
    have h := mul_integral_exp_mul_binetBeta_div_sub_binetPoly_pos m hx
    rw [hn, ofReal_re, Nat.add_sub_cancel]
    have he : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      conv_lhs => rw [← hmi, pow_succ]
      ring
    rwa [he] at h
  have hd : 0 < (2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1) := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_pos (mul_pos (by positivity) (by linarith)) (pow_pos hx _)
  have he := congrArg Complex.re (logGammaStieltjesRemainder_succ m x)
  have hcast : (bernoulli (2 * m) : ℂ) /
      ((2 * m : ℂ) * (2 * m - 1) * (x : ℂ) ^ (2 * m - 1)) =
      (((bernoulli (2 * m) : ℝ) /
        ((2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, sub_re, ofReal_re] at he
  have him : (logGammaStieltjesRemainder m x).im = 0 := by rw [hr, ofReal_im]
  have hnorm : ‖logGammaStieltjesRemainder m x‖ = |(logGammaStieltjesRemainder m x).re| := by
    rw [hr, ofReal_re, norm_real, Real.norm_eq_abs]
  refine ⟨him, ?_, ?_⟩
  · rcases neg_one_pow_eq_or ℝ (m - 1) with hs | hs
    · simp only [hs, one_mul, neg_one_mul] at hpos hneg
      have hbr : 0 < (bernoulli (2 * m) : ℝ) /
          ((2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1)) := by nlinarith
      exact mul_pos ((div_pos_iff_of_pos_right hd).mp hbr) hpos
    · rw [hs, neg_neg, one_mul] at hneg
      rw [hs, neg_one_mul] at hpos
      have hbr : (bernoulli (2 * m) : ℝ) /
          ((2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1)) < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg
        (by simpa only [zero_mul] using (div_lt_iff₀ hd).mp hbr) (by linarith)
  · rw [hnorm]
    rcases neg_one_pow_eq_or ℝ (m - 1) with hs | hs
    · simp only [hs, one_mul, neg_one_mul] at hpos hneg
      have hbr : 0 < (bernoulli (2 * m) : ℝ) /
          ((2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1)) := by nlinarith
      rw [abs_of_pos hpos, abs_of_pos ((div_pos_iff_of_pos_right hd).mp hbr)]
      nlinarith
    · rw [hs, neg_neg, one_mul] at hneg
      rw [hs, neg_one_mul] at hpos
      have hbr : (bernoulli (2 * m) : ℝ) /
          ((2 * m : ℝ) * (2 * m - 1) * x ^ (2 * m - 1)) < 0 := by nlinarith
      rw [abs_of_neg (by linarith : (logGammaStieltjesRemainder m x).re < 0),
        abs_of_neg (by simpa only [zero_mul] using (div_lt_iff₀ hd).mp hbr), neg_div]
      nlinarith

/-- The sharp angular Stieltjes bound, retaining its explicit secant power.
Olver, Chapter 8, §4, pp. 293–294. -/
theorem norm_logGammaStieltjesRemainder_le {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : z ∈ slitPlane) :
    ‖logGammaStieltjesRemainder m z‖ ≤
      |(bernoulli (2 * m) : ℝ)| * (Real.cos (arg z / 2))⁻¹ ^ (2 * m) /
        ((2 * m : ℝ) * (2 * m - 1) * ‖z‖ ^ (2 * m - 1)) := by
  let r : ℝ := ‖z‖
  let c : ℝ := Real.cos (arg z / 2)
  let b : ℝ := bernoulli (2 * m)
  let g : ℝ → ℝ := fun t => (b - periodicBernoulli (2 * m) t) /
    ((2 * m : ℝ) * (t + r) ^ (2 * m))
  have hr : 0 < r := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hp : 0 < (2 * m : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have ha : arg z < Real.pi := arg_lt_pi_iff.mpr (hz.imp le_of_lt id)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_pi_lt_arg z], by linarith⟩
  have hcast (t : ℝ) : (g t : ℂ) =
      ((bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t) /
        ((2 * m : ℂ) * ((t : ℂ) + (r : ℂ)) ^ (2 * m)) := by
    dsimp only [g, b]
    push_cast
    rfl
  have hg : IntegrableOn g (Ioi 0) := by
    have hi := (integrableOn_logGammaStieltjesRemainder hm (ofReal_mem_slitPlane.mpr hr)).re
    refine IntegrableOn.congr_fun hi (fun t _ => ?_) measurableSet_Ioi
    rw [← hcast]
    exact RCLike.ofReal_re _
  have hreal : logGammaStieltjesRemainder m r = ((∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ) := by
    rw [logGammaStieltjesRemainder_eq_integral hm (ofReal_mem_slitPlane.mpr hr),
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => (hcast t).symm)
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ t ∈ Ioi (0 : ℝ), |g t| = ε * g t := by
    rcases le_total 0 b with hb | hb
    · refine ⟨1, by norm_num, fun t ht => ?_⟩
      have ht0 : (0 : ℝ) < t := ht
      have hP := abs_periodicBernoulli_two_mul_le hm t
      have hn : 0 ≤ b - periodicBernoulli (2 * m) t := by
        rw [abs_of_nonneg hb] at hP
        exact sub_nonneg.mpr ((le_abs_self _).trans hP)
      rw [one_mul, abs_of_nonneg (div_nonneg hn (mul_nonneg hp.le (pow_nonneg (by linarith) _)))]
    · refine ⟨-1, by norm_num, fun t ht => ?_⟩
      have ht0 : (0 : ℝ) < t := ht
      have hP := abs_periodicBernoulli_two_mul_le hm t
      have hn : b - periodicBernoulli (2 * m) t ≤ 0 := by
        rw [abs_of_nonpos hb] at hP
        have hh := (neg_le_abs (periodicBernoulli (2 * m) t)).trans hP
        linarith
      rw [neg_one_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn
        (mul_nonneg hp.le (pow_nonneg (by linarith) _)))]
  have habs : (∫ t in Ioi (0 : ℝ), |g t|) = ‖logGammaStieltjesRemainder m r‖ := by
    have he : (∫ t in Ioi (0 : ℝ), |g t|) = ε * ∫ t in Ioi (0 : ℝ), g t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi hsign
    have hn : 0 ≤ ε * ∫ t in Ioi (0 : ℝ), g t := by
      rw [← he]
      exact integral_nonneg (fun t => abs_nonneg _)
    rw [hreal, norm_real, Real.norm_eq_abs, he]
    calc
      _ = |ε * ∫ t in Ioi (0 : ℝ), g t| := (abs_of_nonneg hn).symm
      _ = _ := by rw [abs_mul, hε, one_mul]
  have hbound (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      ‖((bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t) /
          ((2 * m : ℂ) * ((t : ℂ) + z) ^ (2 * m))‖ ≤ c⁻¹ ^ (2 * m) * |g t| := by
    have hnum : ‖(bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t‖ =
        |b - periodicBernoulli (2 * m) t| := by
      have he : (bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t =
          ((b - periodicBernoulli (2 * m) t : ℝ) : ℂ) := by
        dsimp only [b]
        push_cast
        rfl
      rw [he, norm_real, Real.norm_eq_abs]
    have hden := norm_add_mul_cos_arg_div_two_le_norm_ofReal_add z t
    have hl : 0 < (r + t) * c := mul_pos (by linarith [ht.out]) hc
    have hpow := pow_le_pow_left₀ hl.le hden (2 * m)
    rw [norm_div, norm_mul, norm_pow, norm_mul, norm_ofNat, Complex.norm_natCast, hnum]
    calc
      _ ≤ |b - periodicBernoulli (2 * m) t| / ((2 * m : ℝ) * ((r + t) * c) ^ (2 * m)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hp (pow_pos hl _))
          (mul_le_mul_of_nonneg_left hpow hp.le)
      _ = _ := by
        dsimp only [g]
        rw [abs_div, abs_of_pos (mul_pos hp (pow_pos (by linarith [ht.out]) _)), mul_pow]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
        rw [add_comm r t]
        ring
  calc
    _ = ‖∫ t in Ioi (0 : ℝ), ((bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t) /
        ((2 * m : ℂ) * ((t : ℂ) + z) ^ (2 * m))‖ := by
      rw [logGammaStieltjesRemainder_eq_integral hm hz]
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖((bernoulli (2 * m) : ℂ) - periodicBernoulli (2 * m) t) /
        ((2 * m : ℂ) * ((t : ℂ) + z) ^ (2 * m))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), c⁻¹ ^ (2 * m) * |g t| :=
      setIntegral_mono_on (integrableOn_logGammaStieltjesRemainder hm hz).norm
        (hg.abs.const_mul _) measurableSet_Ioi hbound
    _ = c⁻¹ ^ (2 * m) * ‖logGammaStieltjesRemainder m r‖ := by
      rw [integral_const_mul, habs]
    _ ≤ c⁻¹ ^ (2 * m) * (|b| / ((2 * m : ℝ) * (2 * m - 1) * r ^ (2 * m - 1))) :=
      mul_le_mul_of_nonneg_left
        (logGammaStieltjesRemainder_sign_and_norm_lt hm hr).2.2.le (by positivity)
    _ = _ := by dsimp only [b, c, r]; ring

end DLMF.Gamma
