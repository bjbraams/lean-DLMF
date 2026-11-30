/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.RayIntegrals
import DLMF.Bessel.KIntegralRep
import DLMFMathlib.Analysis.Asymptotics.Watson
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Fourier.AlternatingGaussianPoisson
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Alternating quadratic sums and Macdonald functions

Olver, *Asymptotics and Special Functions*, Chapter 8, §7, pp. 302–304.
The left series is an ordinary symmetric limit, which includes conditionally
convergent orders. The right series converges absolutely and locally uniformly in
the right half-plane. Its finite truncations have exponentially small tails on
proper closed right subsectors. Every power is principal, continued from positive `z`.

The complex-rate Gamma integral with rate `z + j² / z` stays in the right
half-plane. Alternating Gaussian Poisson summation and two dominated limits
give the Macdonald series by the Schläfli integral.
-/

public noncomputable section

open Complex Filter Finset Set MeasureTheory
open scoped Real Topology Asymptotics

namespace DLMF.Bessel

/-- The Macdonald series for the alternating quadratic sum converges normally,
locally uniformly in both complex parameters in their right half-planes.
Olver, Chapter 8, §7, pp. 302–304. -/
theorem summableLocallyUniformlyOn_norm_alternatingQuadratic_macdonald :
    SummableLocallyUniformlyOn
      (fun k : ℕ => fun p : ℂ × ℂ =>
        ‖((k : ℂ) + 1 / 2) ^ (p.1 - 1 / 2) *
          besselK (p.1 - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * p.2)‖)
      {p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re} := by
  refine ⟨fun p => ∑' k : ℕ, ‖((k : ℂ) + 1 / 2) ^ (p.1 - 1 / 2) *
    besselK (p.1 - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * p.2)‖, ?_⟩
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro p hp
  let σ : ℝ := |p.1.re - 1 / 2| + 1
  let ε : ℝ := p.2.re / 2
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hε : 0 < ε := div_pos hp.2 two_pos
  obtain ⟨m, hm⟩ := exists_nat_ge σ
  let U : Set (ℂ × ℂ) := {q | |q.1.re - 1 / 2| < σ ∧ ε < q.2.re}
  have hU : U ∈ 𝓝[{p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re}] p := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ((continuous_re.comp continuous_fst).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by dsimp only [σ, Function.comp_apply, Pi.sub_apply]; linarith) |>.and
      (continuous_const.continuousAt.eventually_lt (continuous_re.comp continuous_snd).continuousAt
        (by dsimp only [ε]; linarith [hp.2]))
  let C : ℝ := Real.Gamma σ * ((2 * Real.pi * ε) / 4) ^ (-σ)
  have hC : 0 ≤ C := mul_nonneg (Real.Gamma_pos_of_pos hσ).le
    (Real.rpow_nonneg (by positivity) _)
  have hc : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have hb : Summable (fun k : ℕ => (C * 2 ^ m) *
      ((k : ℝ) ^ m * Real.exp (-(Real.pi * ε) * k))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul m hc).mul_left _
  refine ⟨U, hU, HasSumUniformlyOn.of_norm_le_summable_eventually hb ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk q hq
  let r : ℝ := (k : ℝ) + 1 / 2
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ r := by dsimp only [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have horder : |(q.1 - 1 / 2).re| ≤ σ := by
    have he : (q.1 - (1 / 2 : ℂ)).re = q.1.re - 1 / 2 := by simp
    simpa only [he] using hq.1.le
  have harg : 2 * Real.pi * ((k : ℂ) + 1 / 2) * q.2 =
      (2 * Real.pi * q.2) * (r : ℂ) := by dsimp only [r]; push_cast; ring
  have hargRe : 2 * Real.pi * ε ≤ (2 * Real.pi * q.2).re := by
    have he : (2 * (Real.pi : ℂ) * q.2).re = 2 * Real.pi * q.2.re := by simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hq.2.le (mul_nonneg two_pos.le Real.pi_pos.le)
  have hK := norm_besselK_mul_ofReal_le_exp (μ := q.1 - 1 / 2)
    (a := 2 * Real.pi * q.2) hσ horder (by positivity : 0 < 2 * Real.pi * ε) hargRe hr
  have hpower : ‖((k : ℂ) + 1 / 2) ^ (q.1 - 1 / 2)‖ ≤ 2 ^ m * (k : ℝ) ^ m := by
    have hbase : (k : ℂ) + 1 / 2 = (r : ℂ) := by dsimp only [r]; push_cast; rfl
    rw [hbase, norm_cpow_eq_rpow_re_of_pos hr0]
    have he : (q.1 - 1 / 2).re ≤ (m : ℝ) :=
      (le_abs_self _).trans (horder.trans hm)
    calc
      r ^ (q.1 - 1 / 2).re ≤ r ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hr he
      _ = r ^ m := Real.rpow_natCast r m
      _ ≤ (2 * (k : ℝ)) ^ m := pow_le_pow_left₀ hr0.le (by dsimp only [r]; linarith) m
      _ = _ := by rw [mul_pow]
  have hexp : Real.exp (-(2 * Real.pi * ε * r / 2)) ≤
      Real.exp (-(Real.pi * ε) * k) := by
    apply Real.exp_le_exp.mpr
    have hkr : (k : ℝ) ≤ r := by dsimp only [r]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hkr hc.le]
  rw [Real.norm_eq_abs, abs_norm, norm_mul, harg]
  calc
    _ ≤ (2 ^ m * (k : ℝ) ^ m) * (C * Real.exp (-(2 * Real.pi * ε * r / 2))) :=
      mul_le_mul hpower hK (norm_nonneg _) (by positivity)
    _ ≤ (2 ^ m * (k : ℝ) ^ m) * (C * Real.exp (-(Real.pi * ε) * k)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) (by positivity)
    _ = _ := by ring

namespace AlternatingQuadraticSum

/-- The Schläfli integral with the positive variable scaled by the half frequency. -/
private theorem integral_scaled_schlafli {z : ℂ} (hz : 0 < z.re) (μ : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (μ - 1) *
      exp (-z * ((t : ℂ) + (r : ℂ) ^ 2 / t))) =
      2 * (r : ℂ) ^ μ * besselK μ (2 * r * z) := by
  have harg (u : ℝ) : (2 * r * z) * (Real.cosh (u - Real.log r) : ℂ) =
      z * ((Real.exp u : ℂ) + (r : ℂ) ^ 2 / (Real.exp u : ℂ)) := by
    have hcosh : (2 * r) * Real.cosh (u - Real.log r) =
        Real.exp u + r ^ 2 / Real.exp u := by
      rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, neg_add, neg_neg, Real.exp_add,
        Real.exp_neg (Real.log r), Real.exp_log hr, Real.exp_neg u]
      field_simp [hr.ne', (Real.exp_pos u).ne']
    calc
      _ = z * ((2 * r * Real.cosh (u - Real.log r) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hcosh]; push_cast; rfl
  have hw : 0 < (2 * r * z).re := by
    rw [show (2 : ℂ) * r = ((2 * r : ℝ) : ℂ) by push_cast; norm_num,
      re_ofReal_mul]
    exact mul_pos (mul_pos two_pos hr) hz
  rw [besselK_eq_half_integral μ hw, ← mul_assoc,
    show (2 : ℂ) * (r : ℂ) ^ μ * (1 / 2) = (r : ℂ) ^ μ by ring,
    ← integral_const_mul ((r : ℂ) ^ μ)]
  conv_rhs => rw [← integral_add_right_eq_self (μ := volume) _ (-Real.log r)]
  rw [← integral_comp_exp]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have hu : (Real.exp u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  have hcp : (Real.exp u : ℂ) ^ (μ - 1) = exp ((μ - 1) * u) := by
    rw [cpow_def_of_ne_zero hu, ← ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  have hpr : (r : ℂ) ^ μ = exp (μ * Real.log r) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le, mul_comm]
  simp only [real_smul, ← sub_eq_add_neg]
  rw [hcp, hpr, ofReal_exp, harg]
  have he (a : ℂ) : exp (μ * Real.log r) *
      exp (-a + μ * (u - (Real.log r : ℂ))) =
      exp u * (exp ((μ - 1) * u) * exp (-a)) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  push_cast
  simpa only [mul_assoc, neg_mul] using (he _).symm


/-- Rotating the Laplace rate by the argument of `z` keeps the quadratic rates admissible. -/
private theorem tendsto_alternatingQuadraticSum_eq_gaussian_integral {α z : ℂ}
    (hα : 0 < α.re) (hz : 0 < z.re) :
    Tendsto
      (fun N : ℕ => ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        (-1 : ℂ) ^ j / (z ^ 2 + (j : ℂ) ^ 2) ^ α)
      atTop
      (𝓝 (z ^ (-α) / Gamma α * ∫ t : ℝ in Ioi 0,
        (t : ℂ) ^ (α - 1) * exp (-(z * t)) *
          ∑' j : ℤ, (-1 : ℂ) ^ j * exp (-((t : ℂ) / z) * (j : ℂ) ^ 2))) := by
  let q : ℤ → ℂ := fun j => z + (j : ℂ) ^ 2 / z
  let G : ℝ → ℂ := fun t => (t : ℂ) ^ (α - 1) * exp (-(z * t))
  let F : ℤ → ℝ → ℂ := fun j t => (-1 : ℂ) ^ j * exp (-((t : ℂ) / z) * (j : ℂ) ^ 2)
  let C : ℂ := z ^ (-α) / Gamma α
  have hΓ := Gamma_ne_zero_of_re_pos hα
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; exact (lt_irrefl _) hz
  have hzInv : 0 < z⁻¹.re := by rw [inv_re]; exact div_pos hz (normSq_pos.mpr hz0)
  have hq (j : ℤ) : 0 < (q j).re := by
    dsimp only [q]
    rw [add_re, div_eq_mul_inv, ← ofReal_intCast, ← ofReal_pow, re_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hz (mul_nonneg (sq_nonneg _) hzInv.le)
  have hq0 (j : ℤ) : q j ≠ 0 := by intro h; simpa only [h, zero_re, lt_self_iff_false] using hq j
  have hnorm_exp (w : ℂ) (t : ℝ) (ht : 0 < t) :
      ‖(t : ℂ) ^ (α - 1) * exp (-(w * t))‖ =
        t ^ (α.re - 1) * Real.exp (-w.re * t) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    simp [mul_re]
  have hdom (w : ℂ) (hw : 0 < w.re) :
      IntegrableOn (fun t : ℝ => t ^ (α.re - 1) * Real.exp (-w.re * t)) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α.re - 1) (b := w.re)
        (by linarith) one_pos hw
  have hpoint (j : ℤ) (t : ℝ) : G t * F j t =
      (-1 : ℂ) ^ j * ((t : ℂ) ^ (α - 1) * exp (-(q j * t))) := by
    dsimp only [G, F, q]
    rw [show (z + (j : ℂ) ^ 2 / z) * t = z * t + (t : ℂ) / z * (j : ℂ) ^ 2 by ring,
      neg_add, exp_add]
    ring_nf
  have hint (j : ℤ) : IntegrableOn (fun t => G t * F j t) (Ioi 0) := by
    simp_rw [hpoint]
    apply Integrable.const_mul
    refine (hdom _ (hq j)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hnorm_exp _ _ ht]
  have hterm (j : ℤ) : C * ∫ t : ℝ in Ioi 0, G t * F j t =
      (-1 : ℂ) ^ j / (z ^ 2 + (j : ℂ) ^ 2) ^ α := by
    simp_rw [hpoint]
    rw [MeasureTheory.integral_const_mul, integral_cpow_mul_cexp_neg_mul_Ioi hα (hq j)]
    have hmul : z ^ 2 + (j : ℂ) ^ 2 = z * q j := by
      dsimp only [q]
      field_simp
    have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    have hb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hq j)))
    have hlog := log_mul hz0 (hq0 j) (by constructor <;> linarith :
      arg z + arg (q j) ∈ Ioc (-Real.pi) Real.pi)
    have hpow : (z * q j) ^ (-α) = z ^ (-α) * q j ^ (-α) := by
      rw [cpow_def_of_ne_zero (mul_ne_zero hz0 (hq0 j)), hlog, add_mul, exp_add,
        ← cpow_def_of_ne_zero hz0, ← cpow_def_of_ne_zero (hq0 j)]
    rw [hmul, div_eq_mul_inv, ← cpow_neg, hpow]
    dsimp only [C]
    field_simp
  have ha (t : ℝ) (ht : 0 < t) : 0 < ((t : ℂ) / z).re := by
    rw [div_eq_mul_inv, re_ofReal_mul]
    exact mul_pos ht hzInv
  have hd : Tendsto (fun N : ℕ => ∫ t : ℝ in Ioi 0,
      G t * ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), F j t) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, G t * ∑' j : ℤ, F j t)) := by
    let B := 1 + ‖z⁻¹‖ / z⁻¹.re
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => B * (t ^ (α.re - 1) * Real.exp (-z.re * t))) ?_ ?_
      ((hdom z hz).const_mul B) ?_
    · refine Eventually.of_forall fun N => ?_
      exact Measurable.aestronglyMeasurable (by dsimp only [G, F]; fun_prop)
    · refine Eventually.of_forall fun N => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, hnorm_exp _ _ ht, mul_comm B]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      have h := norm_sum_alternating_gaussian_le (ha t ht) N
      rw [div_eq_mul_inv, norm_mul, norm_real, Real.norm_of_nonneg ht.le, re_ofReal_mul,
        mul_div_mul_left _ _ ht.ne'] at h
      exact h
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (tendsto_sum_alternating_gaussian (ha t ht)).const_mul (G t)
  refine (hd.const_mul C).congr (fun N => ?_)
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun j _ => hint j), mul_sum]
  exact Finset.sum_congr rfl fun j _ => hterm j


/-- Dominated convergence integrates the half-frequency Gaussian series term by term. -/
private theorem integral_tsum_gaussian_half_shift {α z : ℂ} (hα : 0 < α.re) (hz : 0 < z.re) :
    let μ := α - 1 / 2
    let r := fun k : ℕ => Real.pi * ((k : ℝ) + 1 / 2)
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (μ - 1) * exp (-(z * t)) *
      ∑' k : ℕ, exp (-z * (r k : ℂ) ^ 2 / (t : ℂ))) =
      ∑' k : ℕ, 2 * (r k : ℂ) ^ μ * besselK μ (2 * (r k : ℂ) * z) := by
  dsimp only
  let μ := α - (1 / 2 : ℂ)
  let r := fun k : ℕ => Real.pi * ((k : ℝ) + 1 / 2)
  let F (k : ℕ) (t : ℝ) := exp (-z * (r k : ℂ) ^ 2 / (t : ℂ))
  let G (t : ℝ) := (t : ℂ) ^ (μ - 1) * exp (-(z * t))
  let C₀ := (Real.sqrt (Real.pi * z.re))⁻¹
  let B (t : ℝ) := C₀ * (Real.exp (-z.re * t) * t ^ (α.re - 1))
  have hB : IntegrableOn B (Ioi 0) :=
    (integrableOn_exp_neg_mul_mul_rpow_sub_one hα hz).const_mul C₀
  have hr (k : ℕ) : 0 < r k := by dsimp only [r]; positivity
  have hFa (t : ℝ) (ht : 0 < t) : 0 < ((Real.pi : ℂ) ^ 2 * z / (t : ℂ)).re := by
    rw [div_eq_mul_inv, ← ofReal_pow, ← ofReal_inv, mul_comm _ ((t⁻¹ : ℝ) : ℂ), ← mul_assoc,
      ← ofReal_mul, re_ofReal_mul]
    positivity
  have hF (t : ℝ) (ht : 0 < t) : Summable (fun k => F k t) := by
    have h := (summable_norm_gaussian_nat (hFa t ht) (1 / 2)).of_norm
    convert h using 1
    ext k
    dsimp only [F, r]
    push_cast
    congr 1
    ring
  have hnormF (t : ℝ) (ht : 0 < t) (k : ℕ) :
      ‖F k t‖ = Real.exp (-Real.pi ^ 2 / (t / z.re) * ((k : ℝ) + 1 / 2) ^ 2) := by
    dsimp only [F, r]
    rw [Complex.norm_exp]
    have he : -z * ((Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ) ^ 2 / (t : ℂ) =
        ((-Real.pi ^ 2 / t * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * z := by
      push_cast
      ring
    rw [he, re_ofReal_mul]
    congr 1
    field_simp [hz.ne', ht.ne']
  have hnorm (t : ℝ) (ht : 0 < t) (N : ℕ) :
      ‖G t‖ * (∑ k ∈ range N, ‖F k t‖) ≤ B t := by
    simp_rw [hnormF t ht]
    have hS := Real.sum_gaussian_half_shift_le (div_pos ht hz) N
    have hscale : Real.sqrt (t / z.re / Real.pi) =
        t ^ (1 / 2 : ℝ) * C₀ := by
      rw [div_div, mul_comm z.re, Real.sqrt_div ht.le, Real.sqrt_eq_rpow]
      simp only [C₀, div_eq_mul_inv]
    rw [hscale] at hS
    apply (mul_le_mul_of_nonneg_left hS (norm_nonneg _)).trans
    dsimp only [G, B]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, sub_re, one_re]
    have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [hhalf, show α.re - 1 / 2 - 1 = α.re - 1 - 1 / 2 by ring]
    rw [show t ^ (α.re - 1 - 1 / 2) * Real.exp (-(z.re * t)) * (t ^ (1 / 2 : ℝ) * C₀) =
      C₀ * (Real.exp (-z.re * t) * (t ^ (α.re - 1 - 1 / 2) * t ^ (1 / 2 : ℝ))) by ring_nf,
      ← Real.rpow_add ht, sub_add_cancel]
  have hI (k : ℕ) : IntegrableOn (fun t => G t * F k t) (Ioi 0) := by
    refine hB.mono' (Measurable.aestronglyMeasurable (by dsimp only [G, F]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    have hle : ‖F k t‖ ≤ ∑ i ∈ range (k + 1), ‖F i t‖ :=
      single_le_sum (f := fun j => ‖F j t‖) (fun j (_ : j ∈ range (k + 1)) => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_self k))
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans (hnorm t ht (k + 1))
  have hD : Tendsto (fun N : ℕ => ∫ t : ℝ in Ioi 0, G t * ∑ k ∈ range N, F k t) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, G t * ∑' k : ℕ, F k t)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · exact Eventually.of_forall fun N => Measurable.aestronglyMeasurable
        (by dsimp only [G, F]; fun_prop)
    · refine Eventually.of_forall fun N => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans (hnorm t ht N)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ((hF t ht).hasSum.tendsto_sum_nat).const_mul (G t)
  let T (k : ℕ) := 2 * (r k : ℂ) ^ μ * besselK μ (2 * (r k : ℂ) * z)
  have hterm (k : ℕ) : (∫ t : ℝ in Ioi 0, G t * F k t) = T k := by
    convert integral_scaled_schlafli hz μ (hr k) using 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [G, F]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hT : Summable T := by
    have h := (summableLocallyUniformlyOn_norm_alternatingQuadratic_macdonald.summable
      (x := (α, z)) ⟨hα, hz⟩).of_norm.mul_left (2 * (Real.pi : ℂ) ^ μ)
    convert h using 1
    ext k
    dsimp only [T, r, μ]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity)]
    push_cast
    ring_nf
  have hTlim : Tendsto (fun N : ℕ => ∑ k ∈ range N, T k) atTop (𝓝 (∑' k, T k)) :=
    hT.hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique _ hTlim
  refine hD.congr (fun N => ?_)
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun k _ => hI k)]
  exact sum_congr rfl (fun k _ => hterm k)

end AlternatingQuadraticSum

open AlternatingQuadraticSum in
/-- The alternating two-sided quadratic sum equals the half-integer Macdonald
series. The left side is a symmetric ordinary limit; absolute convergence of that
left side is not assumed. Olver, Chapter 8, §7, pp. 302–304. -/
theorem tendsto_alternatingQuadraticSum_eq_macdonald {α z : ℂ}
    (hα : 0 < α.re) (hz : 0 < z.re) :
    Tendsto
      (fun N : ℕ => ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        (-1 : ℂ) ^ j / (z ^ 2 + (j : ℂ) ^ 2) ^ α)
      atTop
      (𝓝 (4 * (Real.pi : ℂ) ^ α * z ^ (1 / 2 - α) / Gamma α *
        ∑' k : ℕ, ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
          besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z))) := by
  let μ := α - (1 / 2 : ℂ)
  let r := fun k : ℕ => Real.pi * ((k : ℝ) + 1 / 2)
  let P := (Real.pi : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ)
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzInv : 0 < z⁻¹.re := by rw [inv_re]; exact div_pos hz (normSq_pos.mpr hz0)
  have harg : z.arg ≠ Real.pi := by
    have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    linarith [h.2, Real.pi_pos]
  have hpow (t : ℝ) (ht : 0 < t) :
      2 / (((t : ℂ) / z) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
        2 * P * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    have he : ((t : ℂ) / z) / (Real.pi : ℂ) = ((t / Real.pi : ℝ) : ℂ) * z⁻¹ := by
      push_cast
      ring
    rw [div_eq_mul_inv, ← cpow_neg, he, TauCeti.ofReal_mul_cpow (by positivity), inv_cpow _ _ harg,
      ← cpow_neg, neg_neg, ofReal_div,
      div_cpow_ofReal_nonneg ht.le Real.pi_pos.le, div_eq_mul_inv, ← cpow_neg, neg_neg]
    dsimp only [P]
    ring
  have hgaussian (t : ℝ) (ht : 0 < t) :
      (∑' j : ℤ, (-1 : ℂ) ^ j * exp (-((t : ℂ) / z) * (j : ℂ) ^ 2)) =
      2 * P * (t : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' k : ℕ, exp (-z * (r k : ℂ) ^ 2 / (t : ℂ)) := by
    have ha : 0 < ((t : ℂ) / z).re := by
      rw [div_eq_mul_inv, re_ofReal_mul]
      exact mul_pos ht hzInv
    rw [tsum_alternating_gaussian_eq ha, hpow t ht]
    congr 1
    apply tsum_congr
    intro k
    dsimp only [r]
    push_cast
    congr 1
    field_simp [ofReal_ne_zero.mpr ht.ne']
  have hI :
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (α - 1) * exp (-(z * t)) *
        ∑' j : ℤ, (-1 : ℂ) ^ j * exp (-((t : ℂ) / z) * (j : ℂ) ^ 2)) =
      2 * P * ∑' k : ℕ, 2 * (r k : ℂ) ^ μ * besselK μ (2 * (r k : ℂ) * z) := by
    rw [← integral_tsum_gaussian_half_shift hα hz, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hgaussian t ht]
    have he : (t : ℂ) ^ (α - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) =
        (t : ℂ) ^ (μ - 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt ht))]
      congr 1
      dsimp only [μ]
      ring
    rw [← he]
    ring
  have hT :
      (∑' k : ℕ, 2 * (r k : ℂ) ^ μ * besselK μ (2 * (r k : ℂ) * z)) =
      (2 * (Real.pi : ℂ) ^ μ) *
        ∑' k : ℕ, ((k : ℂ) + 1 / 2) ^ μ *
          besselK μ (2 * Real.pi * ((k : ℂ) + 1 / 2) * z) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [r]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity)]
    push_cast
    ring_nf
  have ht := tendsto_alternatingQuadraticSum_eq_gaussian_integral hα hz
  rw [hI, hT] at ht
  convert ht using 2
  have hpos : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ μ = (Real.pi : ℂ) ^ α := by
    rw [← cpow_add _ _ hπ]
    congr 1
    dsimp only [μ]
    ring
  have hneg : z ^ (-α) * z ^ (1 / 2 : ℂ) = z ^ (1 / 2 - α) := by
    rw [← cpow_add _ _ hz0]
    congr 1
    ring
  rw [← hpos, ← hneg]
  dsimp only [P, μ]
  ring

/-- Every fixed Macdonald truncation leaves a tail at the next exponential scale,
uniformly on a proper closed right-half-plane sector. Olver, Chapter 8, §7,
pp. 302–304. This is an absolute error, including at zeros of a truncated sum. -/
theorem isBigO_alternatingQuadratic_macdonald_tail {α : ℂ} (hα : 0 < α.re)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    (fun z : ℂ => 4 * (Real.pi : ℂ) ^ α * z ^ (1 / 2 - α) / Gamma α *
      ((∑' k : ℕ, ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
          besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z)) -
        ∑ k ∈ range N, ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
          besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z)))
      =O[DLMF.Core.sector (Real.pi / 2 - δ)]
        (fun z : ℂ => z ^ (-α) * exp (-2 * Real.pi * ((N : ℂ) + 1 / 2) * z)) := by
  let ε : ℝ := Real.sin δ
  let r₀ : ℝ := (N : ℝ) + 1 / 2
  let A : ℝ := Real.sqrt Real.pi * Real.exp ((α - 1 / 2).re ^ 2)
  let b : ℕ → ℝ := fun k => ((k : ℝ) + r₀) ^ (α.re - 1) * Real.exp (-(2 * Real.pi) * k)
  have hε : 0 < ε := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hb : Summable b := by
    obtain ⟨m, hm⟩ := exists_nat_ge (α.re - 1)
    have hg := (Real.summable_pow_mul_exp_neg_nat_mul m
      (mul_pos two_pos Real.pi_pos)).mul_left ((1 + r₀) ^ m)
    apply hg.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr : 1 ≤ (k : ℝ) + r₀ := by linarith
    have hpow : ((k : ℝ) + r₀) ^ (α.re - 1) ≤ (1 + r₀) ^ m * (k : ℝ) ^ m := by
      calc
        _ ≤ ((k : ℝ) + r₀) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hm
        _ = ((k : ℝ) + r₀) ^ m := Real.rpow_natCast _ _
        _ ≤ ((1 + r₀) * (k : ℝ)) ^ m := by
          apply pow_le_pow_left₀ (by positivity) _ m
          nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hkreal)]
        _ = _ := by rw [mul_pow]
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(2 * Real.pi) * k)).le]
  let S : ℝ := ∑' k : ℕ, b k
  let C : ℝ := ‖4 * (Real.pi : ℂ) ^ α / Gamma α‖ *
    (A * (2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * S)
  apply Asymptotics.IsBigO.of_bound C
  rw [DLMF.Core.sector, eventually_inf_principal]
  filter_upwards [(tendsto_comap : Tendsto (norm : ℂ → ℝ) (comap norm atTop) atTop).eventually
    (eventually_ge_atTop (max 1 ε⁻¹))] with z hz hsector
  have hz0 : z ≠ 0 := hsector.1
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : ε ≤ Real.cos (arg z) := by
    dsimp only [ε]
    rw [← Real.cos_pi_div_two_sub]
    simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg (arg z)) (by linarith [Real.pi_pos]) hsector.2
  have hre : ε * ‖z‖ ≤ z.re := by
    rw [← norm_mul_cos_arg z]
    nlinarith [mul_le_mul_of_nonneg_left hcos hzn.le]
  have hzre : 1 ≤ z.re := by
    have hlarge := (le_max_right 1 ε⁻¹).trans hz
    have h := mul_le_mul_of_nonneg_left hlarge hε.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    exact h.trans hre
  let T : ℕ → ℂ := fun k => ((k : ℂ) + 1 / 2) ^ (α - 1 / 2) *
    besselK (α - 1 / 2) (2 * Real.pi * ((k : ℂ) + 1 / 2) * z)
  have hnormal := summableLocallyUniformlyOn_norm_alternatingQuadratic_macdonald
  have hsum : Summable T :=
    (hnormal.summable (x := (α, z)) ⟨hα, zero_lt_one.trans_le hzre⟩).of_norm
  have htail : Summable (fun k : ℕ => T (k + N)) := hsum.comp_injective
    (fun _ _ h => Nat.add_right_cancel h)
  have htail_eq : (∑' k : ℕ, T k) - ∑ k ∈ Finset.range N, T k =
      ∑' k : ℕ, T (k + N) := by rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  let D : ℝ := A * (2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) *
    ‖z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * Real.pi * r₀ * z.re))
  have hterm (k : ℕ) : ‖T (k + N)‖ ≤ D * b k := by
    let r : ℝ := (k : ℝ) + r₀
    have hr : 0 < r := by dsimp only [r]; positivity
    have hrearg : ((2 * Real.pi * z) * (r : ℂ)).re = 2 * Real.pi * z.re * r := by simp
    have hlarge : 1 ≤ ((2 * Real.pi * z) * (r : ℂ)).re := by
      rw [hrearg]
      have hrhalf : 1 / 2 ≤ r := by
        dsimp only [r, r₀]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
          (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hcr : 1 ≤ 2 * Real.pi * r := by
        nlinarith [mul_le_mul_of_nonneg_left hrhalf
          (mul_nonneg two_pos.le Real.pi_pos.le)]
      have h := mul_le_mul_of_nonneg_left hzre (by positivity : 0 ≤ 2 * Real.pi * r)
      nlinarith [hcr, h]
    have hk := norm_cpow_mul_besselK_mul_ofReal_le_exp
      (ν := α - 1 / 2) (a := 2 * Real.pi * z) hr hlarge
    have hbase : ((k + N : ℕ) : ℂ) + 1 / 2 = (r : ℂ) := by
      dsimp only [r, r₀]
      push_cast
      ring_nf
    have harg : 2 * Real.pi * ((k + N : ℕ) + 1 / 2 : ℂ) * z =
        (2 * Real.pi * z) * (r : ℂ) := by rw [hbase]; ring_nf
    have hrec : (2 * Real.pi * z).re = 2 * Real.pi * z.re := by simp
    have hp : (2 * Real.pi * z).re ^ (-(1 / 2 : ℝ)) ≤
        (2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [hrec, ← Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi * ε) hzn.le]
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · nlinarith [mul_le_mul_of_nonneg_left hre (mul_nonneg two_pos.le Real.pi_pos.le)]
      · norm_num
    have hpow : (α - 1 / 2).re - 1 / 2 = α.re - 1 := by simp; ring_nf
    have hexp : Real.exp (-((2 * Real.pi * z).re * r)) ≤
        Real.exp (-(2 * Real.pi * r₀ * z.re)) * Real.exp (-(2 * Real.pi) * k) := by
      rw [← Real.exp_add, hrec]
      apply Real.exp_le_exp.mpr
      dsimp only [r]
      nlinarith [mul_nonneg (sub_nonneg.mpr hzre) (Nat.cast_nonneg k)]
    dsimp only [T]
    rw [harg, hbase]
    calc
      _ ≤ A * (2 * Real.pi * z).re ^ (-(1 / 2 : ℝ)) * r ^ (α.re - 1) *
          Real.exp (-((2 * Real.pi * z).re * r)) := by simpa only [A, hpow] using hk
      _ ≤ A * ((2 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ))) *
          r ^ (α.re - 1) * (Real.exp (-(2 * Real.pi * r₀ * z.re)) *
            Real.exp (-(2 * Real.pi) * k)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA)
            (Real.rpow_nonneg hr.le _)) hexp (Real.exp_pos _).le (by positivity)
      _ = D * b k := by dsimp only [D, b, r]; ring_nf
  have hnorm : ‖∑' k : ℕ, T (k + N)‖ ≤ D * S := by
    calc
      _ ≤ ∑' k : ℕ, ‖T (k + N)‖ := norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' k : ℕ, D * b k := htail.norm.tsum_le_tsum hterm (hb.mul_left D)
      _ = _ := by rw [tsum_mul_left]
  have hpow : ‖z ^ (1 / 2 - α)‖ * ‖z‖ ^ (-(1 / 2 : ℝ)) = ‖z ^ (-α)‖ := by
    rw [← norm_cpow_real z (-(1 / 2 : ℝ)), ← norm_mul, ← cpow_add _ _ hz0]
    congr 1
    push_cast
    ring_nf
  have hexp : ‖exp (-2 * Real.pi * ((N : ℂ) + 1 / 2) * z)‖ =
      Real.exp (-(2 * Real.pi * r₀ * z.re)) := by
    rw [norm_exp]
    dsimp only [r₀]
    congr 1
    simp
  have hform : 4 * (Real.pi : ℂ) ^ α * z ^ (1 / 2 - α) / Gamma α =
      (4 * (Real.pi : ℂ) ^ α / Gamma α) * z ^ (1 / 2 - α) := by ring_nf
  rw [hform, htail_eq, norm_mul, norm_mul, norm_mul, hexp]
  calc
    _ ≤ (‖4 * (Real.pi : ℂ) ^ α / Gamma α‖ * ‖z ^ (1 / 2 - α)‖) * (D * S) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by dsimp only [C, D]; rw [← hpow]; ring_nf

end DLMF.Bessel
