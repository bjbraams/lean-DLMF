/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Scorer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import DLMF.Airy.Scorer.Representations
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shifted Scorer moments

Olver, *Asymptotics and Special Functions*, Chapter 9, §§11–13,
pp. 351–360, synopses O-9.13–O-9.14. The even moments give positive error
majorants, and the first two moments bridge the canonical Scorer Hi function.
-/

public noncomputable section
open MeasureTheory Set Complex Filter
open scoped Real Topology
namespace DLMF.Airy.ShiftedScorerMoment

/-- The centered cubic moment Qi_s(y), for nonnegative real y.
Olver, Chapter 9, §§12–13, pp. 352–360. -/
@[expose]
def value (s : ℕ) (y : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ v in Ioi (0 : ℝ),
    Real.exp (-v ^ 3 / 3 + y * v) * (v - Real.sqrt y) ^ s

/-- The defining convergent real moment integral. -/
theorem value_def (s : ℕ) (y : ℝ) : value s y = Real.pi⁻¹ * ∫ v in Ioi (0 : ℝ),
    Real.exp (-v ^ 3 / 3 + y * v) * (v - Real.sqrt y) ^ s := rfl

/-- Every centered moment is absolutely convergent. Olver, Chapter 9, §12. -/
theorem integrableOn_value (s : ℕ) (y : ℝ) :
    IntegrableOn (fun v : ℝ =>
      Real.exp (-v ^ 3 / 3 + y * v) * (v - Real.sqrt y) ^ s) (Ioi 0) := by
  let E : ℝ → ℝ := fun v => Real.exp (-v ^ 3 / 3 + y * v)
  have hE (v : ℝ) : (E v : ℂ) = exp (-(v : ℂ) ^ 3 / 3 + (y : ℂ) * v) := by
    dsimp only [E]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hraw (k : ℕ) : IntegrableOn (fun v : ℝ => v ^ k * E v) (Ioi 0) := by
    have hi := integrableOn_pow_mul_exp_cubic k (y : ℂ)
    have he : (fun v : ℝ => (v : ℂ) ^ k * exp (-(v : ℂ) ^ 3 / 3 + (y : ℂ) * v)) =
        fun v : ℝ => ((v ^ k * E v : ℝ) : ℂ) := by
      funext v
      rw [← hE, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [he] at hi
    exact hi.re
  have hfun : (fun v : ℝ => Real.exp (-v ^ 3 / 3 + y * v) * (v - Real.sqrt y) ^ s) =
      fun v => ∑ k ∈ Finset.range (s + 1),
        ((s.choose k : ℝ) * (-Real.sqrt y) ^ (s - k)) * (v ^ k * E v) := by
    funext v
    dsimp only [E]
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  dsimp only [IntegrableOn]
  rw [hfun]
  exact integrable_finsetSum (Finset.range (s + 1)) fun k _ =>
    (hraw k).const_mul ((s.choose k : ℝ) * (-Real.sqrt y) ^ (s - k))

/-- The zeroth centered moment is the canonical Scorer Hi function.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem value_zero (y : ℝ) : (value 0 y : ℂ) = scorerHi y := by
  have hfun : (fun v : ℝ => (Real.exp (-v ^ 3 / 3 + y * v) : ℂ)) =
      fun v : ℝ => exp (-(v : ℂ) ^ 3 / 3 + (y : ℂ) * v) := by
    funext v
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [value]
  simp only [pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [← integral_complex_ofReal, hfun, (scorerHi_exp_integral (y : ℂ)).2]
  ring

/-- The first centered moment is Hi' minus its square-root multiple.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem value_one (y : ℝ) : (value 1 y : ℂ) =
    scorerHiDeriv y - (Real.sqrt y : ℂ) * scorerHi y := by
  have hE (v : ℝ) : (Real.exp (-v ^ 3 / 3 + y * v) : ℂ) =
      exp (-(v : ℂ) ^ 3 / 3 + (y : ℂ) * v) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hfun : (fun v : ℝ => ((Real.exp (-v ^ 3 / 3 + y * v) * (v - Real.sqrt y) : ℝ) : ℂ)) =
      fun v : ℝ => (v : ℂ) * exp (-(v : ℂ) ^ 3 / 3 + (y : ℂ) * v) -
        (Real.sqrt y : ℂ) * exp (-(v : ℂ) ^ 3 / 3 + (y : ℂ) * v) := by
    funext v
    rw [Complex.ofReal_mul, Complex.ofReal_sub, hE]
    ring
  have hI0 := (scorerHi_exp_integral (y : ℂ)).1
  have hI1 := integrableOn_pow_mul_exp_cubic 1 (y : ℂ)
  simp only [pow_one] at hI1
  rw [value]
  simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [← integral_complex_ofReal, hfun, integral_sub hI1 (hI0.const_mul (Real.sqrt y : ℂ)),
    integral_const_mul, scorerHiDeriv_exp_integral, (scorerHi_exp_integral (y : ℂ)).2]
  ring

/-- Integration by parts gives every higher centered moment, including the
inhomogeneous endpoint term at s=0. Olver, Chapter 9, §12, pp. 352–354. -/
theorem value_add_two (s : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    value (s + 2) y + 2 * Real.sqrt y * value (s + 1) y =
      (s : ℝ) * value (s - 1) y + (-Real.sqrt y) ^ s / Real.pi := by
  have htail : Tendsto (fun v : ℝ => Real.exp (-v ^ 3 / 3 + y * v) *
      (v - Real.sqrt y) ^ s) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero s)
    filter_upwards [eventually_ge_atTop (max (Real.sqrt y) (3 * (|y| + 1) + 1))] with v hv
    have ha : Real.sqrt y ≤ v := le_trans (le_max_left _ _) hv
    have hb : 3 * (|y| + 1) + 1 ≤ v := le_trans (le_max_right _ _) hv
    have hv0 : 0 ≤ v := le_trans (Real.sqrt_nonneg y) ha
    have hs : |v - Real.sqrt y| ^ s ≤ v ^ s := by
      apply pow_le_pow_left₀
      · exact abs_nonneg _
      · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
        linarith [Real.sqrt_nonneg y]
    have he : -v ^ 3 / 3 + y * v ≤ -v := by
      have hy : y ≤ |y| := le_abs_self y
      have hv1 : 1 ≤ v := by linarith [abs_nonneg y]
      have hv2 : 3 * (y + 1) ≤ v ^ 2 := by nlinarith [sq_nonneg (v - 1)]
      nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv2)]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-v ^ 3 / 3 + y * v) * |v - Real.sqrt y| ^ s ≤
          Real.exp (-v) * v ^ s :=
        mul_le_mul (Real.exp_le_exp.mpr he) hs (by positivity) (by positivity)
      _ = v ^ s * Real.exp (-v) := mul_comm _ _
  let a := Real.sqrt y
  let K : ℕ → ℝ → ℝ := fun n v => Real.exp (-v ^ 3 / 3 + y * v) * (v - a) ^ n
  let D : ℝ → ℝ := fun v => -(K (s + 2) v + 2 * a * K (s + 1) v) +
    (s : ℝ) * K (s - 1) v
  have hd (v : ℝ) : HasDerivAt (K s) (D v) v := by
    have he0 : HasDerivAt (fun v : ℝ => -v ^ 3 / 3 + y * v) (-v ^ 2 + y) v := by
      convert (((hasDerivAt_id v).pow 3).neg.div_const 3).add
        ((hasDerivAt_id v).const_mul y) using 1
      · ext x
        dsimp
      · dsimp
        ring
    have hp : HasDerivAt (fun v : ℝ => (v - a) ^ s)
        ((s : ℝ) * (v - a) ^ (s - 1)) v := by
      exact (((hasDerivAt_id v).sub_const a).pow s).congr_deriv (by simp)
    apply (he0.exp.mul hp).congr_deriv
    dsimp only [K, D]
    have ha : a ^ 2 = y := Real.sq_sqrt hy
    rw [← ha]
    cases s with
    | zero => norm_num; ring
    | succ n =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
  have hIK (n : ℕ) : IntegrableOn (K n) (Ioi 0) := integrableOn_value n y
  have hI : IntegrableOn D (Ioi 0) :=
    ((hIK (s + 2)).add ((hIK (s + 1)).const_mul (2 * a))).neg.add
      ((hIK (s - 1)).const_mul (s : ℝ))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hd v) hI
    htail
  have hD : (∫ v in Ioi (0 : ℝ), D v) =
      -((∫ v in Ioi (0 : ℝ), K (s + 2) v) +
        2 * a * ∫ v in Ioi (0 : ℝ), K (s + 1) v) +
      (s : ℝ) * ∫ v in Ioi (0 : ℝ), K (s - 1) v := by
    dsimp only [D]
    have hD0 := integral_add
      ((hIK (s + 2)).add ((hIK (s + 1)).const_mul (2 * a))).neg
      ((hIK (s - 1)).const_mul (s : ℝ))
    have hD1 := integral_add (hIK (s + 2)) ((hIK (s + 1)).const_mul (2 * a))
    simp only [Pi.add_apply, Pi.neg_apply] at hD0 hD1
    rw [hD0, integral_neg, hD1, integral_const_mul, integral_const_mul]
  have h0 : K s 0 = (-a) ^ s := by simp [K]
  rw [hD, h0] at hFTC
  dsimp only [value]
  dsimp only [K, a] at hFTC
  rw [div_eq_mul_inv]
  linear_combination -Real.pi⁻¹ * hFTC

/-- Every even centered Scorer moment is strictly positive.
Olver, Chapter 9, §§12–13, pp. 352–360. -/
theorem value_even_pos (s : ℕ) (y : ℝ) : 0 < value (2 * s) y := by
  let f : ℝ → ℝ := fun v => Real.exp (-v ^ 3 / 3 + y * v) *
    (v - Real.sqrt y) ^ (2 * s)
  have hn : 0 ≤ f := by
    intro v
    exact mul_nonneg (Real.exp_pos _).le (by rw [pow_mul]; positivity)
  have hsub : Ioo (Real.sqrt y + 1) (Real.sqrt y + 2) ⊆ Function.support f ∩ Ioi 0 := by
    intro v hv
    refine ⟨?_, lt_trans ?_ hv.1⟩
    · exact ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos (by linarith [hv.1]) _))
    · linarith [Real.sqrt_nonneg y]
  have hp : 0 < (volume.restrict (Ioi (0 : ℝ))) (Function.support f) := by
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hi : 0 < ∫ v in Ioi (0 : ℝ), f v :=
    (integral_pos_iff_support_of_nonneg hn (integrableOn_value (2 * s) y)).2 hp
  exact mul_pos (inv_pos.mpr Real.pi_pos) hi

/-- The canonical cubic endpoint contour integral is a scaled Scorer Hi.
Olver, Chapter 9, §11, pp. 351–352. Complex arguments are allowed because
the cubic decay dominates the linear complex perturbation. -/
theorem integral_exp_cubic_eq_scorerHi {u : ℝ} (hu : 0 < u) (ζ : ℂ) :
    (∫ w in Ioi (0 : ℝ), exp (-(u : ℂ) * ((w : ℂ) ^ 3 / 3 - ζ * w))) =
      ((Real.pi * u ^ (-1 / 3 : ℝ) : ℝ) : ℂ) *
        scorerHi ((u ^ (2 / 3 : ℝ) : ℝ) * ζ) := by
  let c := u ^ (1 / 3 : ℝ)
  let b := u ^ (2 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hu _
  have hcub : c ^ 3 = u := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  have hbc : b * c = u := by
    dsimp only [b, c]
    rw [← Real.rpow_add hu]
    norm_num
  have hinv : c⁻¹ = u ^ (-1 / 3 : ℝ) := by
    dsimp only [c]
    rw [← Real.rpow_neg hu.le]
    norm_num
  let g : ℝ → ℂ := fun v => exp (-(v : ℂ) ^ 3 / 3 + (b : ℂ) * ζ * v)
  have hfun : (fun w : ℝ => g (c * w)) =
      fun w : ℝ => exp (-(u : ℂ) * ((w : ℂ) ^ 3 / 3 - ζ * w)) := by
    funext w
    dsimp only [g]
    congr 1
    push_cast
    calc
      -((c : ℂ) * w) ^ 3 / 3 + (b : ℂ) * ζ * ((c : ℂ) * w) =
          -((c : ℂ) ^ 3) * (w : ℂ) ^ 3 / 3 + ((b * c : ℝ) : ℂ) * ζ * w := by
        push_cast
        ring
      _ = -(u : ℂ) * ((w : ℂ) ^ 3 / 3 - ζ * w) := by
        rw [← Complex.ofReal_pow, hcub, hbc]
        ring
  have hsub := integral_comp_mul_left_Ioi g 0 hc
  rw [hfun, mul_zero] at hsub
  rw [hsub, RCLike.real_smul_eq_coe_mul, hinv]
  have hHi := (scorerHi_exp_integral ((b : ℂ) * ζ)).2
  have hJ := (div_eq_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mp hHi.symm
  dsimp only [g]
  rw [hJ]
  dsimp only [b]
  push_cast
  simp only [mul_assoc, mul_comm]
  congr 1
  exact mul_comm _ _

end DLMF.Airy.ShiftedScorerMoment
