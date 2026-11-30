/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Continuation
public import DLMF.IncompleteGamma.ExponentialIntegral.RepresentationsAndContinuation
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.Confluent.ExpIntegral
import DLMF.Core.ImproperIntegrals
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Gamma.MellinBarnes
import DLMFMathlib.Analysis.Asymptotics.Watson
import DLMF.ExpIntegrals.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DLMF.ExpIntegrals.AsymptoticRemainders

/-!
# Explicit remainders of the asymptotic expansions (DLMF §6.12)

Bounds and signs of the remainders in the asymptotic expansions of `E₁(z)`, `Ei(x)` and of the
auxiliary functions `f(z)`, `g(z)`. The expansions themselves, obtained from rotated Laplace
representations by Watson's lemma, and the integral representations of the remainders live in
`DLMF.ExpIntegrals.AsymptoticRemainders`.

## Main results

* `expIntE1_remainder_bound`, `expIntE1_remainder_sign`, `expIntegralEi_remainder_bound`: remainder
  bounds and signs for `E₁` and `Ei` (DLMF §6.12(i)).
* `ExpIntegralAuxiliary.remainder_bound`, `ExpIntegralAuxiliary.remainder_sign`: remainder bounds
  and signs for `f` and `g` (DLMF §6.12(ii)).
* `expIntegralE_one_eq_sum_add`: the expansion of `E₁` with the remainder `E_{M+1}`, which gives
  the χ-bound for `Ei` from the vertical rotated Laplace integral on the cut.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat Interval
open DLMF.Core

namespace DLMF.Confluent


/-- First omitted term and csc multiplier from DLMF §6.12(i). -/
lemma expIntE1_remainder_bound {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π) (N : ℕ) :
    ‖expIntegralE 1 z - exp (-z)*∑ n ∈ Finset.range N, (-1 : ℂ)^n*(n.factorial : ℂ)/z^(n+1)‖ ≤
        (if |arg z| ≤ π/2 then 1 else 1/Real.sin |arg z|) *
        ‖exp (-z)*(N.factorial : ℂ)/z^(N+1)‖ := by
  set θ : ℝ := -arg z with hθ
  set e : ℂ := exp (θ * I) with he
  set a : ℝ := ‖z‖ with ha
  have ha0 : 0 < a := by rw [ha]; exact norm_pos_iff.mpr hz0
  have hare : 0 < (a : ℂ).re := by rw [Complex.ofReal_re]; exact ha0
  have hze : z * e = (a : ℂ) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [he, hθ, mul_assoc, ← Complex.exp_add]
    push_cast
    simp [ha]
  have hne : e ≠ 0 := Complex.exp_ne_zero _
  have hen : ‖e‖ = 1 := by rw [he]; exact norm_exp_ofReal_mul_I θ
  set L : ℝ := if |arg z| ≤ π/2 then 1 else Real.sin |arg z| with hL
  have hL0 : 0 < L := by
    rw [hL]; split_ifs with h
    · exact one_pos
    · push Not at h
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hz
  have hLden : ∀ r : ℝ, 0 ≤ r → L ≤ ‖1 + (r : ℂ) * e‖ := by
    intro r hr
    rw [hL]; split_ifs with h
    · refine one_le_norm_one_add_ofReal_mul_exp hr ?_
      rw [← Real.cos_abs, hθ, abs_neg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (arg z), Real.pi_pos], h⟩
    · have : |Real.sin θ| = Real.sin |arg z| := by
        rw [hθ, Real.sin_neg, abs_neg]
        rcases le_total 0 (arg z) with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
            (arg_le_pi z))]
        · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (neg_pi_lt_arg z).le
      rw [← this]; exact abs_sin_le_norm_one_add_ofReal_mul_exp _ _
  have hden0 : ∀ r : ℝ, 0 ≤ r → 1 + (r : ℂ) * e ≠ 0 := fun r hr h0 => by
    have := hLden r hr; rw [h0, norm_zero] at this; linarith
  -- pointwise geometric decomposition
  set T : ℕ → ℝ → ℂ := fun n r => (-e)^n * (cexp (-(a : ℂ)*r) * (r : ℂ)^n) with hT
  set R : ℝ → ℂ := fun r => cexp (-((a : ℂ) * r)) * ((-((r : ℂ) * e))^N * (1 + (r : ℂ) * e)⁻¹)
    with hR
  have hpt : ∀ r ∈ Ioi (0 : ℝ), cexp (-((a : ℂ) * r)) * (1 + (r : ℂ) * e)⁻¹ =
      ∑ n ∈ Finset.range N, T n r + R r := by
    intro r hr
    have hd := hden0 r (le_of_lt hr)
    have hgeom : ∀ M : ℕ, (1 + (r : ℂ) * e)⁻¹ =
        ∑ n ∈ Finset.range M, (-((r : ℂ) * e))^n + (-((r : ℂ) * e))^M * (1 + (r : ℂ) * e)⁻¹ := by
      intro M
      have hg := geom_sum_mul (-((r : ℂ) * e)) M
      have hS : (∑ n ∈ Finset.range M, (-((r : ℂ) * e))^n) * (1 + (r : ℂ) * e) =
          1 - (-((r : ℂ) * e))^M := by linear_combination (-1 : ℂ) * hg
      have hS' : ∑ n ∈ Finset.range M, (-((r : ℂ) * e))^n =
          (1 - (-((r : ℂ) * e))^M) * (1 + (r : ℂ) * e)⁻¹ := by
        rw [← hS, mul_assoc, mul_inv_cancel₀ hd, mul_one]
      rw [hS']; ring
    rw [hgeom N, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hT]; simp only
    rw [neg_pow ((r : ℂ) * e), mul_pow, neg_pow e, neg_mul]; ring
  have hTi : ∀ n, IntegrableOn (T n) (Ioi 0) := fun n =>
    ((laplace_nat_pow hare n).1).const_mul _
  have hTint : ∀ n, ∫ r in Ioi (0 : ℝ), T n r = (-e)^n * (n.factorial / (a : ℂ)^(n+1)) := by
    intro n
    rw [hT]; simp only
    rw [integral_const_mul, (laplace_nat_pow hare n).2]
  have hRb : ∀ r ∈ Ioi (0 : ℝ), ‖R r‖ ≤ 1 / L * (Real.exp (-a * r) * r ^ N) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    rw [hR]; simp only
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, hen, mul_one,
      show -((a : ℂ) * r) = ((-a * r : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    have h1 := hLden r hr.le
    have h2 : (‖1 + (r : ℂ) * e‖)⁻¹ ≤ 1 / L := by
      rw [one_div]; exact inv_anti₀ hL0 h1
    have : 0 ≤ Real.exp (-a * r) * r ^ N := by positivity
    calc Real.exp (-a * r) * (r ^ N * ‖1 + (r : ℂ) * e‖⁻¹)
        = (Real.exp (-a * r) * r ^ N) * ‖1 + (r : ℂ) * e‖⁻¹ := by ring
      _ ≤ (Real.exp (-a * r) * r ^ N) * (1 / L) := by gcongr
      _ = _ := by ring
  have hbi : IntegrableOn (fun r : ℝ => 1 / L * (Real.exp (-a * r) * r ^ N)) (Ioi 0) := by
    have : IntegrableOn (fun r : ℝ => 1 / L * ‖cexp (-(a : ℂ) * r) * (r : ℂ) ^ N‖) (Ioi 0) :=
      (laplace_nat_pow hare N).1.norm.const_mul (1 / L)
    refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr : (0 : ℝ) < r := hr
    simp only
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      show -(a : ℂ) * r = ((-a * r : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  have hRc : ContinuousOn R (Ioi 0) := by
    intro r hr
    have hd := hden0 r (le_of_lt hr)
    rw [hR]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop) ?_)
    exact ContinuousAt.inv₀ (by fun_prop) hd
  have hRi : IntegrableOn R (Ioi 0) :=
    Integrable.mono' hbi (hRc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hRb))
  have hint : ∫ r in Ioi (0 : ℝ), cexp (-((a : ℂ) * r)) * (1 + (r : ℂ) * e)⁻¹ =
      ∑ n ∈ Finset.range N, (-e)^n * (n.factorial / (a : ℂ)^(n+1)) +
        ∫ r in Ioi (0 : ℝ), R r := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add
      (integrable_finsetSum _ fun n _ => hTi n) hRi, integral_finsetSum _ fun n _ => hTi n]
    simp only [hTint]
  have hRn := norm_integral_le_of_norm_le hbi
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hRb))
  rw [integral_const_mul] at hRn
  have hlap := (laplace_nat_pow hare N).2
  have hlapr : ∫ r in Ioi (0 : ℝ), Real.exp (-a * r) * r ^ N = N.factorial / a^(N+1) := by
    have h' : ((∫ r in Ioi (0 : ℝ), Real.exp (-a * r) * r ^ N : ℝ) : ℂ) =
        ((N.factorial / a^(N+1) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      push_cast
      rw [← hlap]
    exact_mod_cast h'
  rw [hlapr] at hRn
  -- assemble
  have hzpow : ∀ n : ℕ, z^(n+1) = (a : ℂ)^(n+1) / e^(n+1) := by
    intro n
    rw [← hze, mul_pow]; field_simp
  have hmain : expIntegralE 1 z - exp (-z)*∑ n ∈ Finset.range N,
      (-1 : ℂ)^n*(n.factorial : ℂ)/z^(n+1) = cexp (-z) * (e * ∫ r in Ioi (0 : ℝ), R r) := by
    rw [expIntegralE_one_eq_integral_rotate hz0 hz, ← hθ, ← he, ← ha, hint, mul_add,
      mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have : ∀ n ∈ Finset.range N, cexp (-z) * (e * ((-e)^n * (n.factorial / (a : ℂ)^(n+1)))) =
        cexp (-z) * ((-1 : ℂ)^n*(n.factorial : ℂ)/z^(n+1)) := by
      intro n _
      rw [hzpow, neg_pow e]
      have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl this]
    ring
  rw [hmain, norm_mul, norm_mul, hen, one_mul]
  have hrhs : ‖exp (-z)*(N.factorial : ℂ)/z^(N+1)‖ = ‖exp (-z)‖ * (N.factorial / a^(N+1)) := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, ← ha]; ring
  rw [hrhs]
  have hc : (if |arg z| ≤ π/2 then (1:ℝ) else 1/Real.sin |arg z|) = 1 / L := by
    rw [hL]; split_ifs <;> simp
  rw [hc]
  calc ‖exp (-z)‖ * ‖∫ r in Ioi (0 : ℝ), R r‖
      ≤ ‖exp (-z)‖ * (1 / L * (N.factorial / a^(N+1))) := by gcongr
    _ = _ := by ring

/-- The tails `e^{-t}/t^m` are integrable on every right half-line with positive endpoint. -/
theorem integrableOn_exp_neg_div_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)/t^m) (Ioi x) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi x one_pos).div_const (x^m)) ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun t ht => pow_ne_zero _ (lt_trans hx ht).ne').aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht0 : 0 < t := lt_trans hx ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos ht0 m)), neg_one_mul]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hx m)
      (pow_le_pow_left₀ hx.le (le_of_lt ht) m)

/-- One integration by parts in the `E₁` tail. -/
theorem integral_exp_neg_div_pow_succ {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (∫ t in Ioi x, Real.exp (-t)/t^(k+1)) =
      Real.exp (-x)/x^(k+1) - (k+1)*∫ t in Ioi x, Real.exp (-t)/t^(k+2) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => -(Real.exp (-t)/t^(k+1)))
      (Real.exp (-t)/t^(k+1) + (k+1)*(Real.exp (-t)/t^(k+2))) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have h := (((hasDerivAt_neg t).exp).div (hasDerivAt_pow (k+1) t) (pow_ne_zero _ ht0)).neg
    convert h using 1
    field_simp
    push_cast
    ring
  have hlim : Tendsto (fun t => -(Real.exp (-t)/t^(k+1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t)/t^(k+1)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).div_atTop
        (tendsto_pow_atTop (Nat.succ_ne_zero k))
      exact this
    simpa using h1.neg
  have hi1 := integrableOn_exp_neg_div_pow hx (k+1)
  have hi2 := (integrableOn_exp_neg_div_pow hx (k+2)).const_mul ((k:ℝ)+1)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd x hx).continuousAt.continuousWithinAt
    (fun t ht => hd t (lt_trans hx ht)) (hi1.add hi2) hlim
  rw [integral_add hi1 hi2, integral_const_mul] at h
  linear_combination h

/-- Signed real remainder in DLMF §6.12(i). -/
lemma expIntE1_remainder_sign {x : ℝ} (hx : 0 < x) (N : ℕ) :
    0 ≤ (-1 : ℝ)^N * ((expIntegralE 1 x).re - Real.exp (-x)*∑ n ∈ Finset.range N,
        (-1 : ℝ)^n*(n.factorial : ℝ)/x^(n+1)) := by
  have hE : (expIntegralE 1 x).re = ∫ t in Ioi x, Real.exp (-t)/t^(0+1) := by
    rw [expIntegralE_one_eq_integral hx, Complex.ofReal_re]
    simp
  have key : ∀ N : ℕ, (expIntegralE 1 x).re - Real.exp (-x)*∑ n ∈ Finset.range N,
      (-1 : ℝ)^n*(n.factorial : ℝ)/x^(n+1) =
      (-1:ℝ)^N*N.factorial*∫ t in Ioi x, Real.exp (-t)/t^(N+1) := by
    intro N
    induction N with
    | zero => simp [hE]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, integral_exp_neg_div_pow_succ hx N,
        Nat.factorial_succ]
      push_cast
      ring
  have h1 : (-1:ℝ)^N*(-1)^N = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [key, ← mul_assoc, ← mul_assoc, h1, one_mul]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  exact div_nonneg (Real.exp_pos _).le (pow_nonneg (lt_trans hx ht).le _)

/-- Integrability of `(1 + r²)^(-a)` on `(0, ∞)` for `a ≥ 1`. -/
private theorem integrableOn_one_add_sq_rpow_neg {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun r : ℝ => (1 + r^2) ^ (-a)) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.mono'
    ((Continuous.rpow_const (by fun_prop) fun r => Or.inl (by positivity)).aestronglyMeasurable)
    (Eventually.of_forall fun r => ?_)).integrableOn
  have h1 : 1 ≤ 1 + r^2 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 + r^2) ^ (-a) ≤ (1 + r^2) ^ (-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (1 + r^2)⁻¹ := Real.rpow_neg_one _

/-- On the cut, `|E_{M+1}(-x)| ≤ e^x ∫₀^∞ (1+r²)^{-(M+1)/2} dr` for `M ≥ 1`. -/
private theorem norm_expIntegralE_neg_le {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    ‖expIntegralE ((M:ℂ)+1) (-(x:ℂ))‖ ≤
      Real.exp x * ∫ r in Ioi (0:ℝ), (1 + r^2) ^ (-(((M:ℝ)+1)/2)) := by
  set a : ℝ := ((M:ℝ)+1)/2 with ha
  have ha1 : 1 ≤ a := by
    rw [ha]; have : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  set J := ∫ r in Ioi (0:ℝ), (1 + r^2) ^ (-a) with hJ
  have hJi := integrableOn_one_add_sq_rpow_neg ha1
  have hw : cexp ((Real.log x : ℂ) + π*I) = -(x:ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hx]; ring
  have hE : expIntegralE ((M:ℂ)+1) (-(x:ℂ)) =
      genExpIntEOnLog ((M:ℂ)+1) ((Real.log x : ℂ) + π*I) := by
    rw [genExpIntEOnLog_eq_expIntegralE _ (by simp [Real.pi_pos]) (by simp), hw]
  -- bound for each rotation angle
  have key : ∀ s : ℝ, 0 < s → s < π/2 →
      ‖expIntegralE ((M:ℂ)+1) (-(x:ℂ))‖ ≤ Real.exp x * ((1 - Real.sin s) ^ (-a) * J) := by
    intro s hs0 hs1
    set θ : ℝ := -(π/2) - s with hθ
    have hθπ : |θ| < π := by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    have hwθ : |((Real.log x : ℂ) + π*I).im + θ| < π/2 := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add]
      rw [hθ, abs_lt]; constructor <;> linarith [Real.pi_pos]
    have hsin : Real.sin s < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hs1
    have hsin0 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)
    have hcos : Real.cos θ = -Real.sin s := by
      rw [hθ, show -(π/2) - s = -(π/2 + s) by ring, Real.cos_neg, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsinθ : Real.sin θ = -Real.cos s := by
      rw [hθ, show -(π/2) - s = -(π/2 + s) by ring, Real.sin_neg, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [hE, genExpIntEOnLog_eq_integral_rotate _ hθπ hwθ, hw, neg_neg, norm_mul, norm_mul,
      norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos x).le
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [hJ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun r => norm_nonneg _)
      (hJi.const_mul _) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hr : 0 < r := hr
    simp only
    rw [norm_mul]
    have h1 : ‖cexp (-(-(x:ℂ) * cexp (θ * I) * r))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      rw [show -(-(x:ℂ) * cexp (θ * I) * r) = ((x * r : ℝ) : ℂ) * cexp (θ * I) by push_cast; ring,
        re_ofReal_mul, exp_ofReal_mul_I_re, hcos]
      nlinarith [mul_pos hx hr]
    set q := ‖1 + (r:ℂ) * cexp (θ * I)‖ with hq
    have hq2 : q^2 = 1 - 2*r*Real.sin s + r^2 := by
      rw [hq, Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, re_ofReal_mul, exp_ofReal_mul_I_re, add_im, one_im,
        im_ofReal_mul, exp_ofReal_mul_I_im, hcos, hsinθ]
      nlinarith [Real.sin_sq_add_cos_sq s]
    set B := (1 - Real.sin s) * (1 + r^2) with hB
    have hB0 : 0 < B := by rw [hB]; nlinarith
    have hBq : B ≤ q^2 := by rw [hq2, hB]; nlinarith [sq_nonneg (1 - r)]
    have hq0 : 0 < q := by
      have : 0 < q^2 := lt_of_lt_of_le hB0 hBq
      exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; simp at this)
    have h2 : ‖(1 + (r:ℂ) * cexp (θ * I)) ^ (-((M:ℂ)+1))‖ ≤ B ^ (-a) := by
      rw [show ((M:ℂ)+1) = ((M+1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast,
        norm_inv, norm_pow, ← hq]
      have hsq : Real.sqrt B ≤ q := by
        rw [Real.sqrt_le_left hq0.le]; exact hBq
      have hBa : B ^ (-a) = ((Real.sqrt B) ^ (M+1))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, ← Real.rpow_neg hB0.le,
          ha]
        push_cast; ring_nf
      rw [hBa]
      exact inv_anti₀ (pow_pos (Real.sqrt_pos.mpr hB0) _)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _)
    have h3 : B ^ (-a) = (1 - Real.sin s) ^ (-a) * (1 + r^2) ^ (-a) := by
      rw [hB, Real.mul_rpow (by linarith) (by positivity)]
    rw [← h3]
    calc ‖cexp (-(-(x:ℂ) * cexp (θ * I) * r))‖ * ‖(1 + (r:ℂ) * cexp (θ * I)) ^ (-((M:ℂ)+1))‖
        ≤ 1 * B ^ (-a) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = B ^ (-a) := one_mul _
  -- let the rotation angle tend to the vertical
  have hlim : Tendsto (fun s : ℝ => Real.exp x * ((1 - Real.sin s) ^ (-a) * J)) (𝓝[>] 0)
      (𝓝 (Real.exp x * ((1 - Real.sin 0) ^ (-a) * J))) := by
    refine (Tendsto.const_mul _ (Tendsto.mul_const _ (Tendsto.rpow_const ?_ (Or.inl ?_)))).mono_left
      nhdsWithin_le_nhds
    · exact ((continuous_const.sub Real.continuous_sin).tendsto 0)
    · simp
  rw [Real.sin_zero, sub_zero, Real.one_rpow, one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < π/2 by positivity)] with s hs
  exact key s hs.1 hs.2

/-- The recurrence DLMF 8.19.12 iterated `M` times:
`E₁(z) = e^{-z} ∑_{n<M} (-1)^n n!/z^{n+1} + (-1)^M M! z^{-M} E_{M+1}(z)`. -/
theorem expIntegralE_one_eq_sum_add {z : ℂ} (hz : z ≠ 0) (M : ℕ) :
    expIntegralE 1 z = exp (-z) * ∑ n ∈ Finset.range M, (-1 : ℂ)^n * (n.factorial : ℂ) / z^(n+1) +
      (-1 : ℂ)^M * (M.factorial : ℂ) / z^M * expIntegralE (M+1) z := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h := expIntegralE_add_one ((M:ℂ)+1) hz
    rw [ih, Finset.sum_range_succ]
    have e : ((M+1 : ℕ) : ℂ) + 1 = (M:ℂ) + 1 + 1 := by push_cast; ring
    rw [e]
    have hE : expIntegralE ((M:ℂ)+1) z =
        (exp (-z) - ((M:ℂ)+1) * expIntegralE ((M:ℂ)+1+1) z) / z := by
      field_simp; linear_combination h
    rw [hE, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `Re E₁(-x) = -Ei(x)` on the principal branch. -/
private theorem re_expIntegralE_one_neg {x : ℝ} (hx : 0 < x) :
    (expIntegralE 1 (-(x:ℂ))).re = -Real.expIntegralEi x := by
  have hw : cexp ((Real.log x : ℂ) + π*I) = -(x:ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hx]; ring
  have h1 := genExpIntEOnLog_eq_expIntegralE 1 (w := (Real.log x : ℂ) + π*I)
    (by simp [Real.pi_pos]) (by simp)
  rw [hw, ← expIntE1OnLog_eq_genExpIntEOnLog_one] at h1
  rw [← h1]
  have := expIntE1OnLog_halfTurn (Real.log x : ℂ) (ε := 1) (Or.inl rfl)
  simp only [Complex.ofReal_one, one_mul] at this
  rw [this, ← Complex.ofReal_exp, Real.exp_log hx, Real.expIntegralEi, abs_of_pos hx]
  simp; ring

/-- `∫₀^∞ (1+r²)^{-a} dr = √π Γ(a-1/2)/(2Γ(a))` for `a > 1/2`. -/
private theorem integral_one_add_sq_rpow_neg {a : ℝ} (ha : 1/2 < a) :
    ∫ r in Ioi (0:ℝ), (1 + r^2) ^ (-a) =
      Real.sqrt π * Real.Gamma (a - 1/2) / (2 * Real.Gamma a) := by
  have hsub := integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ => (1/2 : ℝ) * y ^ (-(1/2:ℝ)) *
    (1 + y) ^ (-a)) (p := 2) two_pos
  have hl : ∫ x in Ioi (0:ℝ), ((2:ℝ) * x ^ ((2:ℝ) - 1)) • ((1/2 : ℝ) * (x ^ (2:ℝ)) ^ (-(1/2:ℝ)) *
      (1 + x ^ (2:ℝ)) ^ (-a)) = ∫ r in Ioi (0:ℝ), (1 + r^2) ^ (-a) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    simp only [smul_eq_mul]
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_mul hx.le,
      show (2:ℝ) * (-(1/2)) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
    field_simp
  rw [hl] at hsub
  rw [hsub]
  have hm := DLMF.Gamma.mellin_one_add_cpow_neg (a := (a:ℂ)) (s := (1/2:ℂ)) (by norm_num)
    (by simp; linarith)
  rw [mellin] at hm
  have hc : (∫ t in Ioi (0:ℝ), (t:ℂ) ^ ((1/2:ℂ) - 1) • (((1 + t : ℝ) : ℂ) ^ (-(a:ℂ)))) =
      ((∫ y in Ioi (0:ℝ), y ^ (-(1/2:ℝ)) * (1 + y) ^ (-a) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [smul_eq_mul]
    push_cast
    rw [ofReal_cpow ht.le, ofReal_cpow (by positivity : (0:ℝ) ≤ 1 + t)]
    push_cast
    norm_num
  rw [hc] at hm
  have hG1 : Complex.Gamma (1/2) = (Real.sqrt π : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast; ring_nf
  have hG2 : Complex.Gamma ((a:ℂ) - 1/2) = (Real.Gamma (a - 1/2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; ring_nf
  have hG3 : Complex.Gamma (a:ℂ) = (Real.Gamma a : ℂ) := by rw [← Complex.Gamma_ofReal]
  rw [hG1, hG2, hG3] at hm
  have hm' : (∫ y in Ioi (0:ℝ), y ^ (-(1/2:ℝ)) * (1 + y) ^ (-a)) =
      Real.sqrt π * Real.Gamma (a - 1/2) / Real.Gamma a := by
    exact_mod_cast hm
  have : (∫ y in Ioi (0:ℝ), (1/2 : ℝ) * y ^ (-(1/2:ℝ)) * (1 + y) ^ (-a)) =
      (1/2) * ∫ y in Ioi (0:ℝ), y ^ (-(1/2:ℝ)) * (1 + y) ^ (-a) := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  rw [this, hm']
  ring

/-- The χ-dependent Ei remainder estimate in DLMF §6.12(i). -/
theorem expIntegralEi_remainder_bound {x : ℝ} (hx : 0 < x) (N : ℕ) :
    |Real.expIntegralEi x - Real.exp x*∑ n ∈ Finset.range N, (n.factorial : ℝ)/x^(n+1)| ≤
        (1+Real.sqrt π*Real.Gamma (1+(N+1 : ℝ)/2)/Real.Gamma (1/2+(N+1 : ℝ)/2))*Real.exp
        x*(N.factorial : ℝ)/x^(N+1) := by
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hA := expIntegralE_one_eq_sum_add (neg_ne_zero.mpr hx0) (N+1)
  have hre := re_expIntegralE_one_neg hx
  have hsum : exp (-(-(x:ℂ))) * ∑ n ∈ Finset.range (N+1), (-1 : ℂ)^n * (n.factorial : ℂ) /
      (-(x:ℂ))^(n+1) =
        -((Real.exp x * ∑ n ∈ Finset.range (N+1), (n.factorial : ℝ)/x^(n+1) : ℝ) : ℂ) := by
    push_cast
    rw [neg_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [neg_pow (x:ℂ), pow_succ (-1 : ℂ), mul_assoc, mul_div_mul_left _ _
      (pow_ne_zero _ (by norm_num))]
    field_simp
  have hfac : (-1 : ℂ)^(N+1) * ((N+1).factorial : ℂ) / (-(x:ℂ))^(N+1) =
      (((N+1).factorial / x^(N+1) : ℝ) : ℂ) := by
    push_cast
    rw [neg_pow (x:ℂ), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  rw [hsum, hfac] at hA
  -- the remainder after `N+1` terms
  set E := expIntegralE (((N+1 : ℕ) : ℂ)+1) (-(x:ℂ)) with hEdef
  have hR : Real.expIntegralEi x - Real.exp x*∑ n ∈ Finset.range (N+1), (n.factorial : ℝ)/x^(n+1) =
      -(((N+1).factorial / x^(N+1)) * E.re) := by
    have := congrArg Complex.re hA
    rw [hre] at this
    simp only [add_re, neg_re, ofReal_re, re_ofReal_mul] at this
    linarith
  have hbound := norm_expIntegralE_neg_le (M := N+1) (by omega) hx
  rw [← hEdef] at hbound
  have hJ := integral_one_add_sq_rpow_neg (a := (((N+1:ℕ):ℝ)+1)/2)
    (by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
  rw [hJ] at hbound
  have hsplit : Real.expIntegralEi x - Real.exp x*∑ n ∈ Finset.range N, (n.factorial : ℝ)/x^(n+1) =
      Real.exp x * (N.factorial / x^(N+1)) + -(((N+1).factorial / x^(N+1)) * E.re) := by
    rw [← hR, Finset.sum_range_succ]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hk : (0:ℝ) ≤ (N+1).factorial / x^(N+1) := by positivity
  rw [abs_neg, abs_mul (((N+1).factorial : ℝ) / x^(N+1)), abs_of_nonneg hk,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.exp x * (N.factorial / x^(N+1)))]
  have hEre : |E.re| ≤ Real.exp x * (Real.sqrt π * Real.Gamma ((((N+1:ℕ):ℝ)+1)/2 - 1/2) /
      (2 * Real.Gamma ((((N+1:ℕ):ℝ)+1)/2))) := (Complex.abs_re_le_norm E).trans hbound
  have hG : Real.Gamma (1+(N+1 : ℝ)/2) = (N+1 : ℝ)/2 * Real.Gamma ((N+1:ℝ)/2) := by
    rw [add_comm]; exact Real.Gamma_add_one (by positivity)
  have e1 : (((N+1:ℕ):ℝ)+1)/2 - 1/2 = (N+1:ℝ)/2 := by push_cast; ring
  have e2 : (((N+1:ℕ):ℝ)+1)/2 = 1/2+(N+1 : ℝ)/2 := by push_cast; ring
  rw [e1, e2] at hEre
  rw [hG]
  have hpos : 0 < Real.Gamma (1/2+(N+1 : ℝ)/2) := Real.Gamma_pos_of_pos (by positivity)
  calc Real.exp x * (N.factorial / x^(N+1)) + (N+1).factorial / x^(N+1) * |E.re|
      ≤ Real.exp x * (N.factorial / x^(N+1)) + (N+1).factorial / x^(N+1) *
        (Real.exp x * (Real.sqrt π * Real.Gamma ((N+1:ℝ)/2) /
          (2 * Real.Gamma (1/2+(N+1 : ℝ)/2)))) := by gcongr
    _ = _ := by
      rw [Nat.factorial_succ]; push_cast
      field_simp

/-- First omitted term and csc multiplier in DLMF §6.12(ii). -/
lemma ExpIntegralAuxiliary.remainder_bound (aux : Bool) {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < π/2) (N : ℕ) :
    ‖expIntAsymptoticRemainder aux N z‖ ≤ (if |arg z| ≤ π/4 then 1 else 1/Real.sin (2*|arg z|)) *
        ‖expIntAsymptoticTerm aux N z‖ := by
  set m := 2 * N + if aux then 1 else 0 with hm
  set θ := -arg z with hθ
  have hre : 0 < z.re := by
    have := (Complex.abs_arg_lt_pi_div_two_iff.mp hz)
    rcases this with h | h
    · exact h
    · exact absurd h hz0
  have hr := ExpIntegralAuxiliary.remainder_integral_general aux hre N
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_norm_one_add_ofReal_mul_exp (Φ := 2 * |θ|)
    (by rw [hθ, abs_neg]; linarith)
  have hden : ∀ r : ℝ, ∀ y : ℝ, |y| ≤ |θ| →
      ((r : ℂ) * exp (y * I)) ^ 2 + 1 = 1 + ((r ^ 2 : ℝ) : ℂ) * exp (((2 * y : ℝ) : ℂ) * I) := by
    intro r y _; rw [ofReal_mul_exp_ofReal_mul_I_sq]; ring
  have hdenc : ∀ r : ℝ, ∀ y : ℝ, |y| ≤ |θ| → c ≤ ‖((r : ℂ) * exp (y * I)) ^ 2 + 1‖ := by
    intro r y hy
    rw [hden r y hy]
    exact hc _ (sq_nonneg r) _ (by rw [abs_mul, abs_two]; linarith)
  have hFn : ∀ r : ℝ, 0 < r → ∀ y : ℝ, |y| ≤ |θ| →
      ‖((r : ℂ) * exp (y * I)) ^ m / (((r : ℂ) * exp (y * I)) ^ 2 + 1)‖ ≤ 1 / c * r ^ m := by
    intro r hr y hy
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      norm_exp_ofReal_mul_I, mul_one, div_le_iff₀ (hc0.trans_le (hdenc r y hy))]
    have := hdenc r y hy
    rw [show 1 / c * r ^ m * ‖((r : ℂ) * exp (y * I)) ^ 2 + 1‖ =
      r ^ m * (‖((r : ℂ) * exp (y * I)) ^ 2 + 1‖ / c) by ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hc0).mpr this)
  have hrot := integral_cexp_neg_mul_mul_eq_rotate
    (F := fun t : ℂ => t ^ m / (t ^ 2 + 1)) (θ := θ) (σ := 1) (C := 1 / c) (k := m) (z := z)
    one_pos
    (fun r hr y hy => by
      have hne : ((r : ℂ) * exp (y * I)) ^ 2 + 1 ≠ 0 := fun h0 => by
        have := hdenc r y (abs_le_abs_of_mem_uIcc_zero hy); rw [h0, norm_zero] at this
        linarith
      exact (differentiableAt_pow m).div ((differentiableAt_pow 2).add_const 1) hne)
    (fun r hr hr1 y hy => by
      refine (hFn r hr y (abs_le_abs_of_mem_uIcc_zero hy)).trans ?_
      rw [sub_self, Real.rpow_zero, mul_one]
      have : r ^ m ≤ 1 := pow_le_one₀ hr.le hr1
      have : 0 < 1 / c := by positivity
      nlinarith)
    (fun r hr y hy => by
      rw [Real.rpow_natCast]
      exact hFn r (by linarith) y (abs_le_abs_of_mem_uIcc_zero hy))
    (fun y hy => by
      rw [re_mul_exp_ofReal_mul_I]
      have h1 : |arg z + y| ≤ |arg z| := by
        rcases le_total 0 (arg z) with h | h
        · rw [hθ, uIcc_of_ge (by linarith)] at hy
          rw [abs_of_nonneg h, abs_le]; constructor <;> linarith [hy.1, hy.2]
        · rw [hθ, uIcc_of_le (by linarith)] at hy
          rw [abs_of_nonpos h, abs_le]; constructor <;> linarith [hy.1, hy.2]
      have h2 : 0 < Real.cos (arg z + y) := by
        rw [← Real.cos_abs]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (arg z + y), Real.pi_pos],
          by linarith⟩
      exact mul_pos (norm_pos_iff.mpr hz0) h2)
  have hI : ∫ t : ℝ in Ioi 0, exp (-z*t)*(t : ℂ)^m/((t : ℂ)^2+1) =
      ∫ t : ℝ in Ioi 0, cexp (-(z * t)) * ((t : ℂ) ^ m / ((t : ℂ) ^ 2 + 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf
  have hze : z * exp (θ * I) = (‖z‖ : ℂ) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [hθ, mul_assoc, ← Complex.exp_add]
    push_cast
    simp
  rw [hr, hI, hrot, hze]
  set L : ℝ := if |arg z| ≤ π/4 then 1 else Real.sin (2*|arg z|) with hL
  have hsin2 : |Real.sin (2 * θ)| = Real.sin (2 * |arg z|) := by
    have hpos : 0 ≤ Real.sin (2 * |arg z|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have key : |Real.sin (2 * (-arg z))| = |Real.sin (2 * |arg z|)| := by
      rcases le_total 0 (arg z) with h | h
      · rw [abs_of_nonneg h, mul_neg, Real.sin_neg, abs_neg]
      · rw [abs_of_nonpos h]
    rw [hθ, key, abs_of_nonneg hpos]
  have hL0 : 0 < L := by
    rw [hL]; split_ifs with h
    · exact one_pos
    · push Not at h
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hLden : ∀ r : ℝ, L ≤ ‖((r : ℂ) * exp (θ * I)) ^ 2 + 1‖ := by
    intro r
    rw [hden r θ le_rfl]
    rw [hL]; split_ifs with h
    · refine one_le_norm_one_add_ofReal_mul_exp (sq_nonneg r) ?_
      rw [← Real.cos_abs, abs_mul, abs_two, hθ, abs_neg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (arg z), Real.pi_pos],
        by linarith⟩
    · rw [← hsin2]; exact abs_sin_le_norm_one_add_ofReal_mul_exp _ _
  have hs : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hbound : ∀ r ∈ Ioi (0 : ℝ), ‖cexp (-((‖z‖ : ℂ) * r)) *
      (((r : ℂ) * exp (θ * I)) ^ m / (((r : ℂ) * exp (θ * I)) ^ 2 + 1))‖ ≤
      1 / L * (Real.exp (-‖z‖ * r) * r ^ ((m : ℝ) + 1 - 1)) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    rw [norm_mul, show -((‖z‖ : ℂ) * r) = ((-‖z‖ * r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, norm_div, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, norm_exp_ofReal_mul_I, mul_one, add_sub_cancel_right,
      Real.rpow_natCast]
    have h1 := hLden r
    have h2 : r ^ m / ‖((r : ℂ) * exp (θ * I)) ^ 2 + 1‖ ≤ r ^ m / L :=
      div_le_div_of_nonneg_left (by positivity) hL0 h1
    calc Real.exp (-‖z‖ * r) * (r ^ m / ‖((r : ℂ) * exp (θ * I)) ^ 2 + 1‖)
        ≤ Real.exp (-‖z‖ * r) * (r ^ m / L) := by gcongr
      _ = _ := by ring
  have hint := (integrableOn_exp_neg_mul_mul_rpow_sub_one hs hzn).const_mul (1 / L)
  have hnorm := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
  rw [integral_const_mul, integral_exp_neg_mul_mul_rpow_sub_one hs hzn,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg hzn.le,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hnorm
  have hexp : (2 * N + if aux then 2 else 1) = m + 1 := by
    rw [hm]; cases aux <;> simp
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_exp_ofReal_mul_I,
    one_mul, expIntAsymptoticTerm, hexp, ← hm, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_pow, Complex.norm_natCast]
  refine hnorm.trans (le_of_eq ?_)
  rw [hL]
  split_ifs <;> field_simp

/-- Signed real auxiliary-function remainder. -/
lemma ExpIntegralAuxiliary.remainder_sign (aux : Bool) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    0 ≤ (expIntAsymptoticRemainder aux N x).re * (expIntAsymptoticTerm aux N x).re := by
  set m := 2*N+if aux then 1 else 0
  have hr := ExpIntegralAuxiliary.remainder_integral_general aux (z := x) (by simpa using hx) N
  have hI : (∫ t : ℝ in Ioi 0, exp (-(x:ℂ)*t)*(t : ℂ)^m/((t : ℂ)^2+1)) =
      ((∫ t : ℝ in Ioi 0, Real.exp (-x*t)*t^m/(t^2+1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; rfl
  have hpos : 0 ≤ ∫ t : ℝ in Ioi 0, Real.exp (-x*t)*t^m/(t^2+1) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have : 0 < t := ht
      positivity
  rw [hr, hI, expIntAsymptoticTerm]
  have h1 : ((-1:ℂ)^N*((∫ t : ℝ in Ioi 0, Real.exp (-x*t)*t^m/(t^2+1) : ℝ) : ℂ)).re =
      (-1:ℝ)^N*∫ t : ℝ in Ioi 0, Real.exp (-x*t)*t^m/(t^2+1) := by
    rw [show (-1:ℂ)^N = (((-1:ℝ)^N : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ofReal_re]
  have h2 : ((-1 : ℂ)^N * ((2*N + if aux then 1 else 0).factorial : ℂ) /
      (x:ℂ)^(2*N + if aux then 2 else 1)).re =
      (-1:ℝ)^N * ((2*N + if aux then 1 else 0).factorial : ℝ) / x^(2*N + if aux then 2 else 1) := by
    rw [show (-1 : ℂ)^N * ((2*N + if aux then 1 else 0).factorial : ℂ) /
        (x:ℂ)^(2*N + if aux then 2 else 1) =
      (((-1:ℝ)^N * ((2*N + if aux then 1 else 0).factorial : ℝ) /
          x^(2*N + if aux then 2 else 1) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_re]
  rw [h1, h2]
  have : 0 ≤ ((2*N + if aux then 1 else 0).factorial : ℝ) /
      x^(2*N + if aux then 2 else 1) := by positivity
  have e : (-1:ℝ)^N*(-1:ℝ)^N = 1 := by rw [← mul_pow]; simp
  calc 0 ≤ (∫ t : ℝ in Ioi 0, Real.exp (-x*t)*t^m/(t^2+1)) *
        (((2*N + if aux then 1 else 0).factorial : ℝ) / x^(2*N + if aux then 2 else 1)) :=
            mul_nonneg hpos this
    _ = _ := by rw [mul_div_assoc];
                linear_combination (-(∫ t : ℝ in Ioi 0, Real.exp (-x*t)*t^m/(t^2+1)) *
        (((2*N + if aux then 1 else 0).factorial : ℝ) / x^(2*N + if aux then 2 else 1)))*e

end DLMF.Confluent
