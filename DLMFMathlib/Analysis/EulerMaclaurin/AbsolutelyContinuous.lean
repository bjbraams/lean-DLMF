/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.EulerMaclaurin
import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
import DLMFMathlib.Analysis.EulerMaclaurin.IntegerInterval
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Euler–Maclaurin with absolutely continuous highest antiderivative

Olver, *Asymptotics and Special Functions*, Chapter 8, §2,
pp. 284–287, synopsis O-8.03. Derivatives within the closed interval
retain endpoint data; the last derivative need only be integrable.

`evenRemainder` omits the final even endpoint term. The finite summation identity,
sharp L¹ bound, constant-sign endpoint bound and refined two-even-derivative bound
use absolute continuity of the highest antiderivative. Integrability on a half-line
gives the limiting constant in the improper summation formula.

Mathlib's absolutely continuous fundamental theorem and integration by parts,
within-derivative calculus and improper-integral convergence supply the analysis.
Periodic Bernoulli primitives are Lipschitz by the right-derivative mean value bound;
the finite formula follows from the continuous closed-interval derivative-chain API.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
/-- Absolute continuity gives the fundamental theorem for successive within derivatives. -/
theorem AbsolutelyContinuousOnInterval.integral_iteratedDerivWithin_succ_eq_sub
    {a b : ℝ} (hab : a < b) {k : ℕ}
    {f : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin k f (Icc a b)) a b) :
    ∫ x in a..b, iteratedDerivWithin (k + 1) f (Icc a b) x =
      iteratedDerivWithin k f (Icc a b) b - iteratedDerivWithin k f (Icc a b) a := by
  rw [← hac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne b)] with x hx hxb
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds]
  exact Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxb)

namespace Real.EulerMaclaurin

/-- The even periodic-Bernoulli remainder, with Olver's omitted-endpoint-term
normalization. Olver, Chapter 8, §2, pp. 284–287. -/
def evenRemainder (f : ℝ → ℝ) (m : ℕ) (a n : ℤ) : ℝ :=
  ∫ x in (a : ℝ)..(n : ℝ),
    ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
      (2 * m).factorial * iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) x

/-- The defining integral remainder. -/
theorem evenRemainder_def (f : ℝ → ℝ) (m : ℕ) (a n : ℤ) : evenRemainder f m a n =
    ∫ x in (a : ℝ)..(n : ℝ),
      ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
        (2 * m).factorial * iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) x := rfl

/-- Absolute continuity converts the odd periodic integral into the even remainder. -/
theorem evenRemainder_eq_integral_odd {a n : ℤ} (han : a < n)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n)) a n)
    (hi : IntervalIntegrable
      (iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)) volume a n) :
    evenRemainder f m a n = ((2 * m - 1).factorial : ℝ)⁻¹ *
      ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m - 1) x *
        iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) x := by
  let g := iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n)
  let h := iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)
  have hanR : (a : ℝ) < (n : ℝ) := by exact_mod_cast han
  have hj : 2 * m - 1 + 1 = 2 * m := by omega
  have hjet (x : ℝ) : h x = derivWithin g (Icc (a : ℝ) n) x := by
    simpa only [g, h, hj] using
      congrFun (iteratedDerivWithin_succ (n := 2 * m - 1) (f := f)
        (s := Icc (a : ℝ) n)) x
  have hJ : (∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m) x * deriv g x) =
      ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m) x * h x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (n : ℝ)] with x hxn hx
    rw [Set.uIoc_of_le hanR.le] at hx
    have hn : Icc (a : ℝ) n ∈ 𝓝 x :=
      Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxn)
    rw [hjet, derivWithin_of_mem_nhds hn]
  have hI := integral_periodicBernoulli_mul_eq_sub a n (by omega : 1 ≤ 2 * m - 1) hac
  simp only [hj] at hI
  have hcast : ((2 * m - 1 : ℕ) : ℝ) + 1 = (2 * m : ℕ) := by
    exact_mod_cast hj
  rw [hcast, hJ] at hI
  have hftc : ∫ x in (a : ℝ)..(n : ℝ), h x = g n - g a := by
    simpa only [g, h, hj] using hac.integral_iteratedDerivWithin_succ_eq_sub hanR
  have hPI : IntervalIntegrable (fun x => periodicBernoulli (2 * m) x * h x)
      volume (a : ℝ) n := hi.continuousOn_mul
        (continuous_periodicBernoulli (by omega)).continuousOn
  have hR : evenRemainder f m a n = ((2 * m).factorial : ℝ)⁻¹ *
      ((bernoulli (2 * m) : ℝ) * (g n - g a) -
        ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m) x * h x) := by
    rw [evenRemainder_def]
    have he : (fun x => ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
        (2 * m).factorial * h x) =
        fun x => ((2 * m).factorial : ℝ)⁻¹ *
          ((bernoulli (2 * m) : ℝ) * h x - periodicBernoulli (2 * m) x * h x) := by
      funext x
      ring
    rw [he, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi.const_mul _) hPI,
      intervalIntegral.integral_const_mul, hftc]
  rw [hR, hI]
  have hfacNat : (2 * m).factorial = (2 * m) * (2 * m - 1).factorial := by
    simpa only [hj] using Nat.factorial_succ (2 * m - 1)
  have hfac : ((2 * m).factorial : ℝ) =
      (2 * m : ℝ) * ((2 * m - 1).factorial : ℝ) := by exact_mod_cast hfacNat
  have hm0 : (2 * m : ℝ) ≠ 0 := by positivity
  have hfact : ((2 * m - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac]
  dsimp only [g]
  push_cast
  field_simp [hm0, hfact]

/-- The exact finite Euler–Maclaurin identity under absolute continuity of the
last antiderivative. Olver, Chapter 8, §2, pp. 284–287. -/
theorem sum_Ico_eq_integral_add_evenRemainder {a n : ℤ} (han : a < n)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * m - 1) f (Icc (a : ℝ) n))
    (hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n)) a n)
    (hi : IntervalIntegrable
      (iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)) volume a n) :
    (∑ j ∈ Finset.Ico a n, f j) = (∫ x in (a : ℝ)..(n : ℝ), f x) +
      (f a - f n) / 2 + ∑ s ∈ Finset.Ico 1 m,
        ((bernoulli (2 * s) : ℝ) / (2 * s).factorial) *
          (iteratedDerivWithin (2 * s - 1) f (Icc (a : ℝ) n) n -
            iteratedDerivWithin (2 * s - 1) f (Icc (a : ℝ) n) a) +
              evenRemainder f m a n := by
  have hs : 1 ≤ 2 * m - 1 := by omega
  have hreg : ContDiffOn ℝ (2 * m - 1 : ℕ) f (Icc (a : ℝ) n) := hf.of_le (by norm_cast)
  have H := sum_Ioc_eq_integral_add_bernoulli han hs hreg
  dsimp only at H
  have hb := sum_bernoulli_boundary_odd_eq (𝕜 := ℝ) (V := ℝ) hm
    (fun j => iteratedDerivWithin j f (Icc (a : ℝ) n) n -
      iteratedDerivWithin j f (Icc (a : ℝ) n) a)
  rw [hb] at H
  have hj : 2 * m - 1 + 1 = 2 * m := by omega
  simp only [hj, pow_mul, neg_one_sq, one_pow, one_div, smul_eq_mul,
    iteratedDerivWithin_zero, inv_mul_eq_div] at H
  have hR := evenRemainder_eq_integral_odd han hm hac hi
  have H' : (∑ j ∈ Finset.Ioc a n, f j) =
      (∫ x in (a : ℝ)..(n : ℝ), f x) + (f n - f a) / 2 +
      (∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / (2 * s).factorial) *
        (iteratedDerivWithin (2 * s - 1) f (Icc (a : ℝ) n) n -
          iteratedDerivWithin (2 * s - 1) f (Icc (a : ℝ) n) a)) + evenRemainder f m a n := by
    rw [hR]
    simpa only [inv_mul_eq_div, add_assoc] using H
  have hsum : (∑ j ∈ Finset.Ico a n, f j) =
      (∑ j ∈ Finset.Ioc a n, f j) + f a - f n := by
    have h₁ := Finset.sum_Ico_add_eq_sum_Icc (f := fun j : ℤ => f j) han.le
    have h₂ := Finset.add_sum_Ioc_eq_sum_Icc (f := fun j : ℤ => f j) han.le
    linarith
  rw [hsum, H']
  ring

/-- The sharp periodic-Bernoulli supremum bounds the L¹ remainder.
Olver, Chapter 8, §2, pp. 284–287. -/
theorem abs_evenRemainder_le_integral {a n : ℤ} (han : a < n)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hi : IntervalIntegrable
      (iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)) volume a n) :
    |evenRemainder f m a n| ≤
      (2 - (2 : ℝ) ^ (1 - 2 * (m : ℝ))) * |(bernoulli (2 * m) : ℝ)| /
        (2 * m).factorial * ∫ x in (a : ℝ)..(n : ℝ),
          |iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) x| := by
  let C := (2 - (2 : ℝ) ^ (1 - 2 * (m : ℝ))) * |(bernoulli (2 * m) : ℝ)| /
    (2 * m).factorial
  let g := iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)
  let w := fun x => ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
    (2 * m).factorial
  have hbound (x : ℝ) : |w x| ≤ C := by
    have h := abs_bernoulliFun_two_mul_sub_le hm (Int.fract_nonneg x)
      (Int.fract_lt_one x).le
    have he : (2 : ℝ) ^ (1 - 2 * (m : ℝ)) = (2 : ℝ) ^ (1 - 2 * (m : ℤ)) := by
      norm_cast
    dsimp only [w, C]
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (2 * m).factorial :
      (0 : ℝ) ≤ (2 * m).factorial), abs_sub_comm, he]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  have hw : Continuous w :=
    (continuous_const.sub (continuous_periodicBernoulli (by omega))).div_const _
  have hint : IntervalIntegrable (fun x => w x * g x) volume (a : ℝ) n := by
    exact ⟨hi.1.bdd_mul hw.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hbound x),
      hi.2.bdd_mul hw.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using hbound x)⟩
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han.le
  calc
    |evenRemainder f m a n| ≤ ∫ x in (a : ℝ)..(n : ℝ), |w x * g x| :=
      intervalIntegral.abs_integral_le_integral_abs han'
    _ ≤ ∫ x in (a : ℝ)..(n : ℝ), C * |g x| :=
      intervalIntegral.integral_mono han' hint.abs (hi.abs.const_mul C) (fun x => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _))
    _ = _ := intervalIntegral.integral_const_mul _ _

set_option linter.unusedVariables.analyzeTactics true in
/-- A constant-sign highest derivative gives the remainder's sign and its
omitted-term bound. Olver, Chapter 8, §2, pp. 284–287. -/
theorem sign_and_abs_evenRemainder_le_endpoint {a n : ℤ} (han : a < n)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * m - 1) f (Icc (a : ℝ) n))
    (hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n)) a n)
    (hi : IntervalIntegrable
      (iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)) volume a n)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hsign : ∀ᵐ x ∂volume.restrict (Icc (a : ℝ) n),
      0 ≤ ε * iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) x) :
    0 ≤ (-1 : ℝ) ^ (m + 1) * ε * evenRemainder f m a n ∧
      |evenRemainder f m a n| ≤ (2 - (2 : ℝ) ^ (1 - 2 * (m : ℝ))) *
        |(bernoulli (2 * m) : ℝ) / (2 * m).factorial *
          (iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) n -
            iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) a)| := by
  clear hf
  let g := iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n)
  have han' : (a : ℝ) < n := by exact_mod_cast han
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs : ∫ x in (a : ℝ)..(n : ℝ), |g x| =
      |∫ x in (a : ℝ)..(n : ℝ), g x| := by
    have heq : ∫ x in (a : ℝ)..(n : ℝ), |g x| =
        ∫ x in (a : ℝ)..(n : ℝ), ε * g x := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le han'.le]
      filter_upwards [hsign.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self
        le_rfl))] with x hx
      rw [← abs_of_nonneg hx, abs_mul, hεabs, one_mul]
    have hpos : 0 ≤ ε * ∫ x in (a : ℝ)..(n : ℝ), g x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_nonneg_of_ae_restrict han'.le hsign
    rw [heq, intervalIntegral.integral_const_mul, ← abs_of_nonneg hpos,
      abs_mul, hεabs, one_mul]
  have hftc : ∫ x in (a : ℝ)..(n : ℝ), g x =
      iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) n -
        iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) a := by
    simpa only [show 2 * m - 1 + 1 = 2 * m by omega] using
      AbsolutelyContinuousOnInterval.integral_iteratedDerivWithin_succ_eq_sub han' hac
  constructor
  · rw [evenRemainder_def, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_nonneg_of_ae_restrict han'.le
    filter_upwards [hsign] with x hx
    have hb := negOnePow_mul_bernoulli_sub_periodicBernoulli_nonneg hm x
    have hp := mul_nonneg (div_nonneg hb
      (Nat.cast_nonneg (2 * m).factorial : (0 : ℝ) ≤ (2 * m).factorial)) hx
    dsimp only [Pi.zero_apply, Pi.mul_apply]
    convert hp using 1; ring

  · have hb := abs_evenRemainder_le_integral han hm hi
    rw [habs, hftc] at hb
    simpa only [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (2 * m).factorial :
      (0 : ℝ) ≤ (2 * m).factorial),
      mul_assoc, div_mul_eq_mul_div, mul_div_assoc] using hb

/-- Successive omitted-term Euler–Maclaurin remainders differ by the next endpoint term. -/
theorem evenRemainder_eq_add_succ {a n : ℤ} (han : a < n) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * m + 1) f (Icc (a : ℝ) n))
    (hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m + 1) f (Icc (a : ℝ) n)) a n)
    (hi : IntervalIntegrable
      (iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) n)) volume a n) :
    evenRemainder f m a n = (bernoulli (2 * m) : ℝ) / (2 * m).factorial *
      (∫ x in (a : ℝ)..(n : ℝ), iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) x) +
        evenRemainder f (m + 1) a n := by
  let J := Icc (a : ℝ) (n : ℝ)
  let g := iteratedDerivWithin (2 * m) f J
  let g1 := iteratedDerivWithin (2 * m + 1) f J
  let g2 := iteratedDerivWithin (2 * m + 2) f J
  have han' : (a : ℝ) < n := by exact_mod_cast han
  have hJ := uniqueDiffOn_Icc han'
  have hgc : ContinuousOn g J := hf.continuousOn_iteratedDerivWithin (by norm_cast; omega) hJ
  have hgd : ContDiffOn ℝ 1 g J :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ).mp hf |>.2
  have hgac : AbsolutelyContinuousOnInterval g a n := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le han'.le] using hgd
  have hdg : deriv g =ᵐ[volume.restrict (Ioc (a : ℝ) n)] g1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (n : ℝ))] with x hx hxn
    dsimp only [g, g1]
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds
      (Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxn))]
  have hdg1 : deriv g1 =ᵐ[volume.restrict (Ioc (a : ℝ) n)] g2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (n : ℝ))] with x hx hxn
    dsimp only [g1, g2]
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      iteratedDerivWithin_succ (n := 2 * m + 1),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxn))]
  have h1 := integral_periodicBernoulli_mul_eq_sub a n (by omega : 1 ≤ 2 * m) hgac
  have h2 := integral_periodicBernoulli_mul_eq_sub a n (by omega : 1 ≤ 2 * m + 1) hac
  have hodd : bernoulli (2 * m + 1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
  simp only [hodd, Rat.cast_zero, zero_div, zero_mul, zero_sub] at h1
  have he1 : (∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m + 1) x * deriv g x) =
      ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m + 1) x * g1 x := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le han'.le]
    filter_upwards [hdg] with x hx
    rw [hx]
  have he2 : (∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m + 1 + 1) x * deriv g1 x) =
      ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m + 2) x * g2 x := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le han'.le]
    filter_upwards [hdg1] with x hx
    rw [hx]
  rw [he1] at h1
  rw [he2] at h2
  have hftc : ∫ x in (a : ℝ)..(n : ℝ), g2 x = g1 n - g1 a := by
    simpa only [g1, g2, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using
      AbsolutelyContinuousOnInterval.integral_iteratedDerivWithin_succ_eq_sub han' hac
  have hR (k : ℕ) (hkc : ContinuousOn (iteratedDerivWithin (2 * k) f J) J)
      (hk : 2 * k ≠ 1) : evenRemainder f k a n =
      ((bernoulli (2 * k) : ℝ) * (∫ x in (a : ℝ)..(n : ℝ),
          iteratedDerivWithin (2 * k) f J x) -
        ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * k) x *
          iteratedDerivWithin (2 * k) f J x) / (2 * k).factorial := by
    rw [evenRemainder_def]
    simp_rw [div_mul_eq_mul_div, sub_mul]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · exact hkc.const_mul _ |>.intervalIntegrable_of_Icc han'.le
    · exact ((continuous_periodicBernoulli hk).continuousOn.mul hkc).intervalIntegrable_of_Icc
        han'.le
  rw [hR m hgc (by omega)]
  have hRnext : evenRemainder f (m + 1) a n =
      ((bernoulli (2 * m + 2) : ℝ) * (g1 n - g1 a) -
        ∫ x in (a : ℝ)..(n : ℝ), periodicBernoulli (2 * m + 2) x * g2 x) /
          (2 * m + 2).factorial := by
    rw [evenRemainder_def, show 2 * (m + 1) = 2 * m + 2 by omega]
    simp_rw [div_mul_eq_mul_div, sub_mul]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, hftc]
    · exact hi.const_mul _
    · exact hi.continuousOn_mul (continuous_periodicBernoulli (by omega)).continuousOn
  rw [hRnext]
  have hfac : ((2 * m + 2).factorial : ℝ) =
      (2 * m + 2 : ℝ) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    ring
  have hfac0 : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac]
  dsimp only [g] at h1
  dsimp only [g1, J] at h1 h2 ⊢
  push_cast at h1 h2
  field_simp at h1 h2 ⊢
  linear_combination -(2 * (m : ℝ) + 2) * h1 + h2


/-- Two same-sign successive even derivatives improve the factor to one.
Olver, Chapter 8, §2, pp. 284–287. Absolute continuity is retained at the
highest antiderivative instead of assuming a continuous highest derivative. -/
theorem abs_evenRemainder_le_endpoint_of_two_even_signs {a n : ℤ} (han : a < n)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * m + 1) f (Icc (a : ℝ) n))
    (hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m + 1) f (Icc (a : ℝ) n)) a n)
    (hi : IntervalIntegrable
      (iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) n)) volume a n)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hsign : ∀ x ∈ Icc (a : ℝ) n,
      0 ≤ ε * iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) x)
    (hsign' : ∀ᵐ x ∂volume.restrict (Icc (a : ℝ) n),
      0 ≤ ε * iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) n) x) :
    |evenRemainder f m a n| ≤ |(bernoulli (2 * m) : ℝ) / (2 * m).factorial *
      (iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) n -
        iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n) a)| := by
  let J := Icc (a : ℝ) (n : ℝ)
  have han' : (a : ℝ) < n := by exact_mod_cast han
  have hJ := uniqueDiffOn_Icc han'
  have hf2 : ContDiffOn ℝ (2 * m : ℕ) f J := hf.of_le (by norm_cast; omega)
  have hgc : ContinuousOn (iteratedDerivWithin (2 * m) f J) J :=
    hf2.continuousOn_iteratedDerivWithin le_rfl hJ
  have hgi : IntervalIntegrable (iteratedDerivWithin (2 * m) f J) volume
      (a : ℝ) n := hgc.intervalIntegrable_of_Icc han'.le
  have hfone : ContDiffOn ℝ 1 (iteratedDerivWithin (2 * m - 1) f J) J := by
    have hff : ContDiffOn ℝ (2 * m - 1 + 1 : ℕ) f J := by
      simpa only [show 2 * m - 1 + 1 = 2 * m by omega] using hf2
    exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ).mp hff |>.2
  have haclower : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m - 1) f J) a n := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le han'.le] using hfone
  have hftc : (∫ x in (a : ℝ)..(n : ℝ), iteratedDerivWithin (2 * m) f J x) =
      iteratedDerivWithin (2 * m - 1) f J n - iteratedDerivWithin (2 * m - 1) f J a := by
    simpa only [show 2 * m - 1 + 1 = 2 * m by omega] using
      AbsolutelyContinuousOnInterval.integral_iteratedDerivWithin_succ_eq_sub han' haclower
  have hsignae : ∀ᵐ x ∂volume.restrict J,
      0 ≤ ε * iteratedDerivWithin (2 * m) f J x :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => hsign x hx
  have hR := (sign_and_abs_evenRemainder_le_endpoint han hm
    (hf.of_le (tsub_le_self.trans (le_add_of_nonneg_right zero_le_one)))
      haclower hgi hε hsignae).1
  have hRnext : 0 ≤ (-1 : ℝ) ^ (m + 1 + 1) * ε * evenRemainder f (m + 1) a n := by
    have h := (sign_and_abs_evenRemainder_le_endpoint han (m := m + 1) (by omega)
      (by
        have he : (2 : ℕ∞ω) * ((m : ℕ∞ω) + 1) - 1 = 2 * m + 1 := by
          norm_cast
        simpa only [Nat.cast_add, Nat.cast_one, he] using hf)
      (by simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hac)
      (by simpa only [show 2 * (m + 1) = 2 * m + 2 by omega] using hi) hε
      (by simpa only [show 2 * (m + 1) = 2 * m + 2 by omega] using hsign')).1
    exact h
  have hrec := evenRemainder_eq_add_succ han hm hf hac hi
  rw [hftc] at hrec
  let s := (-1 : ℝ) ^ (m + 1) * ε
  have hsabs : |s| = 1 := by
    rcases hε with rfl | rfl <;> simp [s, abs_pow]
  have hRabs : |evenRemainder f m a n| = s * evenRemainder f m a n := by
    rw [← abs_of_nonneg hR, abs_mul, hsabs, one_mul]
  have hn : s * evenRemainder f (m + 1) a n ≤ 0 := by
    rw [pow_succ] at hRnext
    dsimp only [s]
    nlinarith
  rw [hRabs, hrec, mul_add]
  calc
    _ ≤ s * ((bernoulli (2 * m) : ℝ) / (2 * m).factorial *
        (iteratedDerivWithin (2 * m - 1) f J n -
          iteratedDerivWithin (2 * m - 1) f J a)) := by linarith
    _ ≤ _ := by
      have h := le_abs_self (s * ((bernoulli (2 * m) : ℝ) / (2 * m).factorial *
        (iteratedDerivWithin (2 * m - 1) f J n -
          iteratedDerivWithin (2 * m - 1) f J a)))
      simpa only [abs_mul, hsabs, one_mul] using h

set_option maxHeartbeats 1000000 in
/-- Absolute integrability of the final even derivative supplies the exact
constant in the improper Euler–Maclaurin expansion. Olver, Chapter 8, §2. -/
theorem tendsto_sum_sub_integral_sub_endpoint_terms {a : ℤ} {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * m - 1) f (Ici (a : ℝ)))
    (hac : ∀ n : ℤ, a < n → AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m - 1) f (Ici (a : ℝ))) a n)
    (hi : IntegrableOn (iteratedDerivWithin (2 * m) f (Ici (a : ℝ))) (Ioi (a : ℝ))) :
    Tendsto (fun n : ℤ => (∑ j ∈ Finset.Ico a n, f j) -
      (∫ x in (a : ℝ)..(n : ℝ), f x) + f n / 2 -
        ∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / (2 * s).factorial) *
          iteratedDerivWithin (2 * s - 1) f (Ici (a : ℝ)) n) atTop
      (𝓝 (f a / 2 - ∑ s ∈ Finset.Ico 1 m,
        ((bernoulli (2 * s) : ℝ) / (2 * s).factorial) *
          iteratedDerivWithin (2 * s - 1) f (Ici (a : ℝ)) a +
            ∫ x in Ioi (a : ℝ),
              ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
                (2 * m).factorial * iteratedDerivWithin (2 * m) f (Ici (a : ℝ)) x)) := by
  let g := iteratedDerivWithin (2 * m) f (Ici (a : ℝ))
  let w := fun x => ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
    (2 * m).factorial
  have hfN : ContDiffOn ℝ (2 * m - 1 : ℕ) f (Ici (a : ℝ)) := by
    convert hf using 1
    norm_cast
  have hjets (n : ℤ) (han : a < n) (k : ℕ) (hk : k ≤ 2 * m - 1) :
      EqOn (iteratedDerivWithin k f (Icc (a : ℝ) n))
        (iteratedDerivWithin k f (Ici (a : ℝ))) (Icc (a : ℝ) n) := by
    intro x hx
    dsimp only [iteratedDerivWithin]
    rw [iteratedFDerivWithin_subset Icc_subset_Ici_self
      (uniqueDiffOn_Icc (by exact_mod_cast han)) (uniqueDiffOn_Ici (a : ℝ))
      (hfN.of_le (by exact_mod_cast hk)) hx]
  have hhigh (n : ℤ) :
      iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n) =ᵐ[
        volume.restrict (Ioc (a : ℝ) n)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (n : ℝ))] with x hx hxn
    have hxlt : x < n := lt_of_le_of_ne hx.2 hxn
    have heq : Icc (a : ℝ) (n : ℝ) =ᶠ[𝓝 x] Ici (a : ℝ) := by
      filter_upwards [Iio_mem_nhds hxlt] with y hy
      simp only [mem_Icc, mem_Ici]
      exact propext ⟨And.left, fun h => ⟨h, hy.le⟩⟩
    dsimp only [g, iteratedDerivWithin]
    rw [iteratedFDerivWithin_congr_set heq]
  have hfinite (n : ℤ) (han : a < n) :
      (∑ j ∈ Finset.Ico a n, f j) - (∫ x in (a : ℝ)..(n : ℝ), f x) + f n / 2 -
        ∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / (2 * s).factorial) *
          iteratedDerivWithin (2 * s - 1) f (Ici (a : ℝ)) n =
      f a / 2 - ∑ s ∈ Finset.Ico 1 m,
        ((bernoulli (2 * s) : ℝ) / (2 * s).factorial) *
          iteratedDerivWithin (2 * s - 1) f (Ici (a : ℝ)) a +
        ∫ x in (a : ℝ)..(n : ℝ), w x * g x := by
    have han' : (a : ℝ) < n := by exact_mod_cast han
    have hfint : ContDiffOn ℝ (2 * m - 1) f (Icc (a : ℝ) n) := hf.mono Icc_subset_Ici_self
    have hacint : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin (2 * m - 1) f (Icc (a : ℝ) n)) a n :=
      (hac n han).congr (by
        rw [uIcc_of_le han'.le]
        exact (hjets n han _ le_rfl).symm)
    have hint : IntervalIntegrable (iteratedDerivWithin (2 * m) f (Icc (a : ℝ) n))
        volume a n := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le han'.le]
      exact (hi.mono_set Ioc_subset_Ioi_self).congr_fun_ae (hhigh n).symm
    have h := sum_Ico_eq_integral_add_evenRemainder han hm hfint hacint hint
    have hterms : (∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s).factorial *
        (iteratedDerivWithin (2 * s - 1) f (Icc (a : ℝ) n) n -
          iteratedDerivWithin (2 * s - 1) f (Icc (a : ℝ) n) a)) =
        (∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s).factorial *
          iteratedDerivWithin (2 * s - 1) f (Ici (a : ℝ)) n) -
        ∑ s ∈ Finset.Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s).factorial *
          iteratedDerivWithin (2 * s - 1) f (Ici (a : ℝ)) a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hslt := (Finset.mem_Ico.mp hs).2
      rw [hjets n han _ (by omega) ⟨han'.le, le_rfl⟩,
        hjets n han _ (by omega) ⟨le_rfl, han'.le⟩]
      ring
    have hR : evenRemainder f m a n = ∫ x in (a : ℝ)..(n : ℝ), w x * g x := by
      rw [evenRemainder_def]
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le han'.le]
      filter_upwards [hhigh n] with x hx
      rw [hx]
    rw [hterms, hR] at h
    linear_combination h
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le (2 * m)
  have hw : Continuous w :=
    (continuous_const.sub (continuous_periodicBernoulli (by omega))).div_const _
  have hwbound (x : ℝ) : ‖w x‖ ≤
      (|(bernoulli (2 * m) : ℝ)| + M) / (2 * m).factorial := by
    dsimp only [w]
    rw [norm_div, Real.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ‖(bernoulli (2 * m) : ℝ)‖ + ‖periodicBernoulli (2 * m) x‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [Real.norm_eq_abs]
        exact add_le_add le_rfl (hM x)
  have hwi : IntegrableOn (fun x => w x * g x) (Ioi (a : ℝ)) :=
    hi.bdd_mul hw.aestronglyMeasurable (ae_of_all _ hwbound)
  have ht := intervalIntegral_tendsto_integral_Ioi (a : ℝ) hwi
    (tendsto_intCast_atTop_atTop (R := ℝ))
  refine ((tendsto_const_nhds.add ht).congr' ?_)
  filter_upwards [eventually_gt_atTop a] with n hn
  exact (hfinite n hn).symm

end Real.EulerMaclaurin
