/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Lipschitz summation on a vertical arithmetic progression

Andrews, Askey and Roy, *Special Functions*, Appendix D, Exercise 6. Both
series converge absolutely; the powers use the right-half-plane logarithm.
-/

public section

open scoped Real FourierTransform
open MeasureTheory Set Filter Asymptotics

namespace Complex

/-- The one-sided kernel of Lipschitz's formula. -/
noncomputable def lipschitzKernel (x s : ℂ) (a : ℝ) (t : ℝ) : ℂ :=
  ((max (t + a) 0 : ℝ) : ℂ) ^ (s - 1) * exp (-(2 * π * x) * ((max (t + a) 0 : ℝ) : ℂ))

theorem lipschitzKernel_of_le {x s : ℂ} (hs : 1 < s.re) {a t : ℝ} (ht : t + a ≤ 0) :
    lipschitzKernel x s a t = 0 := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  simp [lipschitzKernel, max_eq_right ht, zero_cpow hs1]

theorem integral_exp_mul_lipschitzKernel {x s : ℂ} (hx : 0 < x.re) (hs : 1 < s.re) (a ξ : ℝ) :
    ∫ v : ℝ, exp (↑(-2 * π * v * ξ) * I) * lipschitzKernel x s a v =
      exp (2 * π * I * ξ * a) * (Gamma s * (2 * π * (x + I * ξ)) ^ (-s)) := by
  rw [← integral_sub_right_eq_self _ a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun u hu => by
    rw [lipschitzKernel_of_le hs (by simp at hu; linarith), mul_zero]]
  have hz : 0 < (2 * π * (x + I * ξ)).re := by simp; positivity
  rw [← integral_cpow_mul_cexp_neg_mul_Ioi (by linarith) hz, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [lipschitzKernel, sub_add_cancel, max_eq_left hu'.le]
  have h1 : exp (↑(-2 * π * (u - a) * ξ) * I) =
      exp (2 * π * I * ξ * a) * exp (-(2 * π * I * ξ * u)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have h2 : exp (-(2 * π * (x + I * ξ) * u)) =
      exp (-(2 * π * x) * u) * exp (-(2 * π * I * ξ * u)) := by
    rw [← exp_add]; congr 1; ring
  rw [h1, h2]
  ring

theorem continuous_lipschitzKernel {x s : ℂ} (hs : 1 < s.re) (a : ℝ) :
    Continuous (lipschitzKernel x s a) := by
  have hc : Continuous fun u : ℝ => (u : ℂ) ^ (s - 1) * exp (-(2 * π * x) * u) :=
    (continuous_ofReal_cpow_const (by simp; linarith)).mul (by fun_prop)
  exact hc.comp (by fun_prop : Continuous fun t : ℝ => max (t + a) 0)

/-- A power is dominated by an exponential: `u^p ≤ (p/b)^p e^{b u}` for `u ≥ 0`. -/
theorem rpow_le_mul_exp {p b u : ℝ} (hp : 0 < p) (hb : 0 < b) (hu : 0 ≤ u) :
    u ^ p ≤ (p / b) ^ p * Real.exp (b * u) := by
  have h1 : b * u / p ≤ Real.exp (b * u / p) := by
    linarith [Real.add_one_le_exp (b * u / p)]
  have h2 : (b * u / p) ^ p ≤ Real.exp (b * u / p) ^ p :=
    Real.rpow_le_rpow (by positivity) h1 hp.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne', Real.div_rpow (by positivity) hp.le,
    Real.mul_rpow hb.le hu] at h2
  rw [Real.div_rpow hp.le hb.le]
  have hbp : 0 < b ^ p := by positivity
  rw [div_le_iff₀ (by positivity)] at h2
  calc u ^ p = (b ^ p * u ^ p) / b ^ p := by field_simp
    _ ≤ (p ^ p * Real.exp (b * u)) / b ^ p :=
      div_le_div_of_nonneg_right (by linarith [h2]) hbp.le
    _ = _ := by ring

theorem norm_lipschitzKernel_le {x s : ℂ} (hx : 0 < x.re) (hs : 1 < s.re) (a t : ℝ) :
    ‖lipschitzKernel x s a t‖ ≤
      ((s.re - 1) / (π * x.re)) ^ (s.re - 1) * Real.exp (-(π * x.re) * (t + a)) := by
  rcases le_or_gt (t + a) 0 with h | h
  · rw [lipschitzKernel_of_le hs h, norm_zero]; positivity
  simp only [lipschitzKernel, max_eq_left h.le, norm_mul, norm_cpow_eq_rpow_re_of_pos h,
    norm_exp]
  have hb := rpow_le_mul_exp (p := s.re - 1) (b := π * x.re) (u := t + a) (by linarith)
    (by positivity) h.le
  have he : (-(2 * π * x) * ((t + a : ℝ) : ℂ)).re = -(2 * π * x.re) * (t + a) := by simp
  rw [sub_re, one_re, he]
  calc (t + a) ^ (s.re - 1) * Real.exp (-(2 * π * x.re) * (t + a))
      ≤ ((s.re - 1) / (π * x.re)) ^ (s.re - 1) * Real.exp (π * x.re * (t + a)) *
        Real.exp (-(2 * π * x.re) * (t + a)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem lipschitzKernel_isBigO {x s : ℂ} (hx : 0 < x.re) (hs : 1 < s.re) (a : ℝ) :
    lipschitzKernel x s a =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop]
  refine IsBigO.sup ?_ ?_
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_le_atBot (-a)] with t ht
    exact (lipschitzKernel_of_le hs (by linarith)).symm
  · have hc : 0 < π * x.re := by positivity
    have h1 := (isLittleO_exp_neg_mul_rpow_atTop hc (-2)).isBigO
    have h2 : (fun t : ℝ => Real.exp (-(π * x.re) * (t + a))) =O[atTop]
        fun t => Real.exp (-(π * x.re) * t) := by
      refine IsBigO.of_bound (Real.exp (-(π * x.re) * a)) (Eventually.of_forall fun t => ?_)
      simp only [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
      exact le_of_eq (by ring_nf)
    have h3 : (fun t : ℝ => t ^ (-2 : ℝ)) =O[atTop] (|·| ^ (-2 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [abs_of_nonneg ht, one_mul]
    refine IsBigO.trans ?_ ((h2.trans h1).trans h3)
    refine IsBigO.of_bound (((s.re - 1) / (π * x.re)) ^ (s.re - 1))
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact norm_lipschitzKernel_le hx hs a t

/-- The powers `(x + i n)^(-s)` are absolutely summable over the integers for `Re s > 1`. -/
theorem summable_norm_cpow_neg {x s : ℂ} (hx : 0 < x.re) (hs : 1 < s.re) :
    Summable fun n : ℤ => ‖(x + I * n) ^ (-s)‖ := by
  refine summable_of_isBigO (Real.summable_abs_int_rpow hs) ?_
  refine IsBigO.of_bound (Real.exp (π * |s.im|) * 2 ^ s.re) ?_
  have hfin : {n : ℤ | |(n : ℝ)| < 2 * ‖x‖}.Finite := by
    refine (Set.finite_Ioo (-(⌈2 * ‖x‖⌉ : ℤ)) ⌈2 * ‖x‖⌉).subset fun n hn => ?_
    have h := abs_lt.1 (show |(n : ℝ)| < 2 * ‖x‖ from hn)
    have hc := Int.le_ceil (2 * ‖x‖)
    constructor <;> [skip; skip] <;> (rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith)
  filter_upwards [hfin.compl_mem_cofinite] with n hn
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hn
  have hz : x + I * n ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hlow : |(n : ℝ)| / 2 ≤ ‖x + I * n‖ := by
    have h1 : ‖(I * n : ℂ)‖ ≤ ‖x + I * n‖ + ‖x‖ := by
      simpa using norm_sub_le (x + I * n) x
    have h2 : ‖(I * n : ℂ)‖ = |(n : ℝ)| := by simp
    linarith
  have hn0 : 0 < |(n : ℝ)| / 2 := by
    have : 0 < ‖x‖ := norm_pos_iff.2 fun h => by simp [h] at hx
    linarith
  rw [norm_norm, norm_cpow_of_ne_zero hz, Real.norm_of_nonneg (by positivity), neg_re, neg_im]
  have harg : |arg (x + I * n)| ≤ π := abs_arg_le_pi _
  have hexp : (Real.exp (arg (x + I * n) * -s.im))⁻¹ ≤ Real.exp (π * |s.im|) := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.2
    have := abs_mul (arg (x + I * n)) s.im
    have h2 := mul_le_mul_of_nonneg_right harg (abs_nonneg s.im)
    linarith [le_abs_self (arg (x + I * n) * s.im)]
  have hpow : ‖x + I * n‖ ^ (-s.re) ≤ 2 ^ s.re * |(n : ℝ)| ^ (-s.re) := by
    calc ‖x + I * n‖ ^ (-s.re) ≤ (|(n : ℝ)| / 2) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hn0 hlow (by linarith)
      _ = 2 ^ s.re * |(n : ℝ)| ^ (-s.re) := by
          rw [Real.div_rpow (abs_nonneg _) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
  rw [div_eq_mul_inv, mul_comm]
  calc (Real.exp (arg (x + I * n) * -s.im))⁻¹ * ‖x + I * n‖ ^ (-s.re)
      ≤ Real.exp (π * |s.im|) * (2 ^ s.re * |(n : ℝ)| ^ (-s.re)) := by gcongr
    _ = _ := by ring

/-- Lipschitz's bilateral-to-unilateral summation formula.
Andrews–Askey–Roy, *Special Functions*, Appendix D, Exercise 6, p. 627.
-/
theorem lipschitz_summation {x s : ℂ} (hx : 0 < x.re) (hs : 1 < s.re)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    Summable (fun n : ℤ => exp (2 * Real.pi * I * n * a) / (x + I * n) ^ s) ∧
      Summable (fun k : ℕ => ((k + a : ℝ) : ℂ) ^ (s - 1) *
        exp (-2 * Real.pi * (k + a) * x)) ∧
      (∑' n : ℤ, exp (2 * Real.pi * I * n * a) / (x + I * n) ^ s) =
        (2 * Real.pi : ℂ) ^ s / Gamma s *
          ∑' k : ℕ, ((k + a : ℝ) : ℂ) ^ (s - 1) *
            exp (-2 * Real.pi * (k + a) * x) := by
  set h := lipschitzKernel x s a
  have hs0 : 0 < s.re := by linarith
  -- the integer series
  have hterm (n : ℤ) : ‖exp (2 * Real.pi * I * n * a) / (x + I * n) ^ s‖ =
      ‖(x + I * n) ^ (-s)‖ := by
    rw [norm_div, cpow_neg, norm_inv, div_eq_mul_inv]
    have : ‖exp (2 * Real.pi * I * n * a)‖ = 1 := by
      rw [norm_exp]; simp
    rw [this, one_mul]
  have hS1 : Summable (fun n : ℤ => exp (2 * Real.pi * I * n * a) / (x + I * n) ^ s) :=
    Summable.of_norm ((summable_norm_cpow_neg hx hs).congr fun n => (hterm n).symm)
  -- the kernel at integers
  have hhk (k : ℕ) : h k = ((k + a : ℝ) : ℂ) ^ (s - 1) * exp (-2 * Real.pi * (k + a) * x) := by
    simp only [h, lipschitzKernel, max_eq_left (by positivity : (0 : ℝ) ≤ k + a)]
    congr 2
    push_cast
    ring
  have hhZ : Summable fun n : ℤ => h n :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((lipschitzKernel_isBigO hx hs a).comp_tendsto Int.tendsto_coe_cofinite)
  have hS2 : Summable (fun k : ℕ => ((k + a : ℝ) : ℂ) ^ (s - 1) *
      exp (-2 * Real.pi * (k + a) * x)) :=
    ((hhZ.comp_injective Nat.cast_injective).congr fun k => by simpa using hhk k)
  refine ⟨hS1, hS2, ?_⟩
  -- the Fourier transform at integers
  have hF (n : ℤ) : 𝓕 h n = Gamma s * (2 * π : ℂ) ^ (-s) *
      (exp (2 * Real.pi * I * n * a) / (x + I * n) ^ s) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    rw [integral_exp_mul_lipschitzKernel hx hs a n]
    have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hx) :
      0 < (x + I * n).re ∨ _))
    have hmul : (2 * π * (x + I * n) : ℂ) ^ (-s) = (2 * π : ℂ) ^ (-s) * (x + I * n) ^ (-s) := by
      refine mul_cpow ?_ _
      have h2 : ((2 * π : ℝ) : ℂ).arg = 0 := arg_ofReal_of_nonneg (by positivity)
      push_cast at h2
      rw [h2, zero_add]
      exact ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
    push_cast
    rw [hmul, cpow_neg (x + I * n), div_eq_mul_inv]
    ring
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_lipschitzKernel hs a) (by norm_num : (1 : ℝ) < 2) (lipschitzKernel_isBigO hx hs a)
    ((hS1.mul_left (Gamma s * (2 * π : ℂ) ^ (-s))).congr fun n => (hF n).symm) 0
  have hP' : ∑' n : ℤ, h n = ∑' n : ℤ, 𝓕 h n := by simpa [fourier_coe_apply] using hP
  rw [tsum_congr hF, tsum_mul_left] at hP'
  clear hP
  have hneg : (fun k : ℕ => h ((-((k : ℤ) + 1) : ℤ) : ℝ)) = fun _ => 0 := funext fun k =>
    lipschitzKernel_of_le hs (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => h n)
    (hhZ.comp_injective Nat.cast_injective) (by rw [hneg]; exact summable_zero), hneg,
    tsum_zero, add_zero] at hP'
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs0
  have h2π : (2 * π : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)))
  simp only [Int.cast_natCast] at hP'
  have h1 : (2 * π : ℂ) ^ s / Gamma s * (Gamma s * ((2 * π : ℂ) ^ s)⁻¹) = 1 := by
    field_simp
  rw [← tsum_congr hhk, hP', cpow_neg, ← mul_assoc, h1, one_mul]

end Complex
