/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.ComplexBinet
public import DLMF.IncompleteGamma.Basic.Definitions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Algebra.Polynomial.Derivative
import DLMF.IncompleteGamma.Asymptotics.NegativeRatioKernel
import DLMF.IncompleteGamma.Asymptotics.PositiveRatioKernel
import DLMF.IncompleteGamma.Asymptotics.DiagonalWatson
import DLMF.IncompleteGamma.SpecialValues
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import DLMF.IncompleteGamma.RealIntegrals
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import DLMF.IncompleteGamma.Asymptotics.LargeArgumentRemainders

/-!
# Fixed-ratio and diagonal incomplete Gamma expansions (DLMF §8.11)

## Main definitions

* `ibpPoly`, `ibpRational`: the polynomials `p_k` with `b_k = X p_k` and the rational functions
  `h_k(y) = p_k(y)/(1-y)^{2k}` of the integration by parts (helper for DLMF 8.11.18).
* `laplaceIntegrand`: the Laplace-type integrand `s^n e^{n x (1-s)}` with `n = m+1`.

## Main results

* `lowerIncompleteGamma_fixed_ratio_asymptotic`, `upperIncompleteGamma_fixed_ratio_asymptotic`,
  `upperIncompleteGamma_negative_parameter_ratio_asymptotic`: expansions for `z = λa`,
  DLMF 8.11.6–8.11.9.
* `upperIncompleteGamma_diagonal_asymptotic`: DLMF 8.11.12.

The large-argument expansion 8.11.3 and the large-parameter results 8.11.4–8.11.5 live in
`DLMF.IncompleteGamma.Asymptotics.LargeArgumentRemainders`. See
`DLMF.IncompleteGamma.Asymptotics` for the overview.
-/

public noncomputable section

open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

open IncompleteGammaAsymptotics

/-- DLMF 8.11.6: for `0 < λ < 1`, as `a = e^w → ∞` in `|ph a| ≤ π/2 - δ`,
`γ(a, λa) ∼ -(λa)^a e^{-λa} ∑_k (-1)^k b_k(λ)/((λ-1)^{2k+1} a^{k+1})`, with
`b_k = incGammaLambdaPolynomial k` and `γ` on the logarithmic plane at `w + ln λ`. -/
@[dlmf 8.11.E6]
theorem lowerIncompleteGamma_fixed_ratio_asymptotic {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < π/2) :
    HasAsymptoticExpansion (logSector (π/2-δ))
        (fun k w => exp (exp w*(w+Real.log lam)-lam*exp w-(k+1 : ℂ)*w)/(lam-1 : ℂ)^(2*k+1))
        (fun k => -(-1 : ℂ)^k*(incGammaLambdaPolynomial k).eval (lam : ℂ))
        (fun w => lowerIncompleteGammaOnLog (exp w) (w+Real.log lam)) := by
  intro N
  obtain ⟨K, hK⟩ : ∃ K, ∀ t ∈ Icc (0:ℝ) 1, |coeffRational N (lam*t)| ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (by simpa [uIcc_of_le zero_le_one] using continuousOn_coeffRational N hlam1)
    exact ⟨K, fun t ht => by simpa [Real.norm_eq_abs] using hK t ht⟩
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 ⟨le_rfl, zero_le_one⟩)
  set c := Real.sin δ with hc_def
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set R : ℝ := max 2 (2/(1-lam)) with hR_def
  have hl1 : (0:ℝ) < 1 - lam := by linarith
  have hlc : ((lam:ℂ)-1)^(2*N+1) ≠ 0 := pow_ne_zero _ (by
    rw [sub_ne_zero]; exact_mod_cast hlam1.ne)
  refine IsBigO.of_bound (K*(2/(c*(1-lam)))*‖((lam:ℂ)-1)^(2*N+1)‖) ?_
  have hev1 : ∀ᶠ w in logSector (π/2-δ), R/c ≤ Real.exp w.re :=
    ((tendsto_comap.mono_left inf_le_left : Tendsto (fun w : ℂ => Real.exp w.re)
      (logSector (π/2-δ)) atTop)).eventually_ge_atTop _
  have hev2 : ∀ᶠ w in logSector (π/2-δ), |w.im| ≤ π/2-δ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [hev1, hev2] with w hw1 hw2
  set a := exp w with ha_def
  have hna : ‖a‖ = Real.exp w.re := Complex.norm_exp w
  have hre : a.re = Real.exp w.re * Real.cos w.im := Complex.exp_re w
  have hcos : c ≤ Real.cos w.im := by
    rw [← Real.cos_abs, hc_def, ← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hw2
  have hreA : c*‖a‖ ≤ a.re := by rw [hna, hre]; nlinarith [Real.exp_pos w.re]
  have hRa : R ≤ a.re := by
    rw [div_le_iff₀ hc] at hw1; rw [hna] at hreA; linarith
  have ha1 : 1 < a.re := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hRa)
  have ha2 : 2 ≤ a.re*(1-lam) := by
    have : 2/(1-lam) ≤ a.re := (le_max_right _ _).trans hRa
    rwa [div_le_iff₀ hl1] at this
  have ha0 : a ≠ 0 := Complex.exp_ne_zero w
  set E := exp (a*(w+Real.log lam) - lam*a) with hE
  have hw' : exp (w + (Real.log lam : ℂ)) = a * lam := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hlam]
  have hf : lowerIncompleteGammaOnLog a (w+Real.log lam) = E * ∫ t in (0:ℝ)..1,
      powMulExpIntegrand lam a t := by
    unfold lowerIncompleteGammaOnLog
    rw [hw', tricomiIncompleteGamma_integral (by linarith)]
    have hG := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < a.re)
    rw [show Gamma a * exp (a*(w+Real.log lam)) * (1/Gamma a * ∫ t in (0:ℝ)..1,
        (t:ℂ)^(a-1) * exp (-(a*lam)*t)) = exp (a*(w+Real.log lam)) * ∫ t in (0:ℝ)..1,
        (t:ℂ)^(a-1) * exp (-(a*lam)*t) by field_simp]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [powMulExpIntegrand, hE]
    rw [mul_left_comm, ← Complex.exp_add, mul_left_comm (exp _), ← Complex.exp_add]
    congr 2
    ring
  have hφ : ∀ k : ℕ, (exp (a*(w+Real.log lam)-lam*a-(k+1 : ℂ)*w)/(lam-1 : ℂ)^(2*k+1)) •
      (-(-1 : ℂ)^k*(incGammaLambdaPolynomial k).eval (lam : ℂ)) =
      E * ((-1)^k/a^(k+1) * (ibpPrimitive k lam 1 : ℂ)) := by
    intro k
    have hak : exp (-(k+1 : ℂ)*w) = (a^(k+1))⁻¹ := by
      rw [ha_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]; push_cast; ring_nf
    have hl' : (1:ℂ) - lam ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hlam1.ne'
    rw [smul_eq_mul, show a*(w+Real.log lam)-lam*a-(k+1 : ℂ)*w = (a*(w+Real.log lam)-lam*a) +
      (-(k+1 : ℂ)*w) by ring, Complex.exp_add, ← hE, hak, coeffPoly_eval]
    simp only [ibpPrimitive, mul_one]
    push_cast
    rw [show ((lam:ℂ)-1)^(2*k+1) = -((1-lam)^(2*k+1)) by
      rw [show (lam:ℂ)-1 = -(1-lam) by ring, Odd.neg_pow ⟨k, rfl⟩]]
    field_simp
  have hφN : exp (a*(w+Real.log lam)-lam*a-(N+1 : ℂ)*w)/(lam-1 : ℂ)^(2*N+1) =
      E/(a^(N+1)*((lam:ℂ)-1)^(2*N+1)) := by
    have hak : exp (-(N+1 : ℂ)*w) = (a^(N+1))⁻¹ := by
      rw [ha_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]; push_cast; ring_nf
    rw [show a*(w+Real.log lam)-lam*a-(N+1 : ℂ)*w = (a*(w+Real.log lam)-lam*a) +
      (-(N+1 : ℂ)*w) by ring, Complex.exp_add, ← hE, hak]
    field_simp
  simp only [hf, hφ, hφN]
  rw [← Finset.mul_sum, ← mul_sub, ibp_iterate_complex hlam1 ha1 N, add_sub_cancel_left]
  have hI := norm_integral_le hlam1 ha1 ha2 hK
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  simp only [norm_pow, norm_mul, norm_div, norm_neg, norm_one, one_pow]
  have hb : K * (2/(a.re*(1-lam))) ≤ K * (2/(c*(1-lam)))/‖a‖ := by
    have : 2/(a.re*(1-lam)) ≤ 2/(c*(1-lam))/‖a‖ := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left this hK0
  calc ‖E‖ * (1/‖a‖^N * ‖∫ t in (0:ℝ)..1, powMulExpIntegrand lam a t * coeffRational N (lam*t)‖)
      ≤ ‖E‖ * (1/‖a‖^N * (K * (2/(c*(1-lam)))/‖a‖)) := by gcongr; exact hI.trans hb
    _ = K*(2/(c*(1-lam)))*‖(lam:ℂ)-1‖^(2*N+1) * (‖E‖/(‖a‖^(N+1)*‖(lam:ℂ)-1‖^(2*N+1))) := by
        have : ‖(lam:ℂ)-1‖^(2*N+1) ≠ 0 := by rw [← norm_pow]; exact norm_ne_zero_iff.mpr hlc
        field_simp
        ring

/-- DLMF 8.11.7: for `λ > 1`, as `a = e^w → ∞` in `|ph a| ≤ 3π/2 - δ`,
`Γ(a, λa) ∼ (λa)^a e^{-λa} ∑_k (-1)^k b_k(λ)/((λ-1)^{2k+1} a^{k+1})`, with
`b_k = incGammaLambdaPolynomial k` and `Γ` on the logarithmic plane at `w + ln λ`.
The hypothesis `_hδ1` records the nonempty sector in DLMF. -/
@[dlmf 8.11.E7]
theorem upperIncompleteGamma_fixed_ratio_asymptotic {lam : ℝ} (hlam : 1 < lam) {δ : ℝ} (hδ : 0 < δ)
    (_hδ1 : δ < 3*π/2) :
    HasAsymptoticExpansion (logSector (3*π/2-δ))
        (fun k w => exp (exp w*(w+Real.log lam)-lam*exp w-(k+1 : ℂ)*w)/(lam-1 : ℂ)^(2*k+1))
        (fun k => (-1 : ℂ)^k*(incGammaLambdaPolynomial k).eval (lam : ℂ))
        (fun w => upperIncompleteGammaOnLog (exp w) (w+Real.log lam)) := by
  exact upperIncompleteGamma_positive_ratio_expansion hlam hδ

/-- The negative-parameter continuation stated after DLMF 8.11.9.
The hypothesis `_hδ1` records the nonempty sector in DLMF §8.11(iii). -/
@[dlmf 8.11.E7]
theorem upperIncompleteGamma_negative_parameter_ratio_asymptotic {lam : ℝ} (hlam : lam < 0) {δ : ℝ}
    (hδ : 0 < δ) (_hδ1 : δ < 3*π/2-arg ((-lam+Real.log (-lam) : ℝ)+π*I)) :
    HasAsymptoticExpansion (logSector (3*π/2-arg ((-lam+Real.log (-lam) : ℝ)+π*I)-δ))
        (fun k w => exp (-exp w*(w+Real.log (-lam))+lam*exp w-(k+1 : ℂ)*w)/(1-lam : ℂ)^(2*k+1))
        (fun k => (incGammaLambdaPolynomial k).eval (lam : ℂ))
        (fun w => upperIncompleteGammaOnLog (-exp w) (w+Real.log (-lam))) := by
  have h := upperIncompleteGamma_negative_ratio_expansion (lam0 := -lam) (neg_pos.mpr hlam) hδ
  simpa only [Complex.ofReal_neg, neg_neg, sub_eq_add_neg, neg_mul] using h

/-- DLMF 8.11.12: as `z = e^w → ∞` in `|ph z| ≤ 2π - δ`,
`Γ(z, z) ∼ z^{z-1} e^{-z} ∑_n c_n z^{(1-n)/2}`, with
`c₀, …, c₅ = √(π/2), -1/3, √(2π)/24, -4/135, √(2π)/576, 8/2835` and `Γ(z, ·)` on the
logarithmic plane at `w`. -/
@[dlmf 8.11.E12]
theorem upperIncompleteGamma_diagonal_asymptotic  :
    ∃ c : ℕ → ℂ, (∀ n < 6,
        c n=([Real.sqrt (π/2), -1/3, Real.sqrt (2*π)/24, -4/135, Real.sqrt (2*π)/576, 8/2835] : List
        ℂ)[n]!) ∧ ∀ δ : ℝ, 0 < δ → δ < 2*π →
        HasAsymptoticExpansion (logSector (2*π-δ))
        (fun n w => exp ((exp w-1)*w-exp w+(1-(n : ℂ))*w/2)) c
        (fun w => upperIncompleteGammaOnLog (exp w) w) := by
  exact ⟨diagonalCoeff, fun _ hn => diagonalCoeff_lt_six hn,
    fun _ hδ hδ1 => hasAsymptoticExpansion_diagonal_logSector hδ hδ1⟩

namespace IncompleteGammaAsymptotics

/-- Real polynomials `p_k` with `b_k = X p_k` for `k ≥ 1` (helper for 8.11.18). -/
@[expose]
noncomputable def ibpPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k+1 => (1 - Polynomial.X) * (ibpPoly k + Polynomial.X * (ibpPoly k).derivative) +
      Polynomial.C (2*(k:ℝ)+1) * Polynomial.X * ibpPoly k

/-- The rational functions `h_k(y) = p_k(y)/(1-y)^{2k}` of the integration by parts. -/
@[expose]
noncomputable def ibpRational (k : ℕ) (y : ℝ) : ℝ := (ibpPoly k).eval y / (1-y)^(2*k)

/-- The recursion of `ibpPoly`, evaluated. -/
theorem ibpPoly_eval_succ (k : ℕ) (y : ℝ) :
    (ibpPoly (k+1)).eval y = (1-y)*((ibpPoly k).eval y + y*(ibpPoly k).derivative.eval y) +
      (2*k+1)*y*(ibpPoly k).eval y := by
  simp [ibpPoly]

/-- The derivative step of the integration by parts. -/
theorem hasDerivAt_V (k : ℕ) {x s : ℝ} (hs : 1 - x*s ≠ 0) :
    HasDerivAt (fun t : ℝ => t*(ibpPoly k).eval (x*t)/(1-x*t)^(2*k+1))
        (ibpRational (k+1) (x*s)) s := by
  have hP := ((ibpPoly k).hasDerivAt (x*s)).comp s ((hasDerivAt_id s).const_mul x)
  have hD := (((hasDerivAt_id s).const_mul x).const_sub 1).pow (2*k+1)
  have h := ((hasDerivAt_id s).mul hP).div hD (pow_ne_zero _ hs)
  convert h using 1
  · funext t; simp [Function.comp_def]
  rw [ibpRational, ibpPoly_eval_succ]
  simp only [id, mul_one, Function.comp_apply, Pi.pow_apply, Pi.mul_apply]
  rw [show 2*k+1-1 = 2*k by omega, show 2*(k+1) = 2*k+2 by ring]
  field_simp
  push_cast
  ring

/-- `h_0 = 1`. -/
theorem ibpRational_zero (y : ℝ) : ibpRational 0 y = 1 := by simp [ibpRational, ibpPoly]

/-- The Laplace-type integrand `s^n e^{n x (1-s)}` with `n = m+1`. -/
@[expose]
noncomputable def laplaceIntegrand (m : ℕ) (x s : ℝ) : ℝ := s^(m+1) * Real.exp ((m+1)*x*(1-s))

/-- Derivative of the integrand `laplaceIntegrand`. -/
theorem hasDerivAt_laplaceIntegrand (m : ℕ) (x s : ℝ) :
    HasDerivAt (laplaceIntegrand m x) ((m+1)*(1-x*s)*s^m*Real.exp ((m+1)*x*(1-s))) s := by
  have h1 := hasDerivAt_pow (m+1) s
  have h2 := (Real.hasDerivAt_exp ((m+1)*x*(1-s))).comp s
    (((hasDerivAt_id s).const_sub 1).const_mul ((m+1)*x))
  have h := h1.mul h2
  unfold laplaceIntegrand
  convert h using 1
  · funext t; simp [Function.comp_def]
  push_cast
  simp only [id, Function.comp_apply]
  ring

/-- `s ↦ h_k(x s)` is continuous on `[0,1]` for `x < 1`. -/
theorem continuousOn_ibpRational (k : ℕ) {x : ℝ} (hx : x < 1) :
    ContinuousOn (fun s : ℝ => ibpRational k (x*s)) (uIcc 0 1) := by
  unfold ibpRational
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact pow_ne_zero _ (one_sub_mul_pos hx hs).ne'

/-- One integration by parts. -/
theorem ibp (m k : ℕ) {x : ℝ} (hx : x < 1) :
    ∫ s in (0:ℝ)..1, laplaceIntegrand m x s * ibpRational k (x*s) =
      ibpRational k x/((m+1)*(1-x)) - 1/(m+1) * ∫ s in (0:ℝ)..1, laplaceIntegrand m x s *
          ibpRational (k+1) (x*s) := by
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  have hx1 : 1 - x ≠ 0 := by linarith
  have hu : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (laplaceIntegrand m x)
      ((m+1)*(1-x*s)*s^m*Real.exp ((m+1)*x*(1-s))) s := fun s _ => hasDerivAt_laplaceIntegrand m x s
  have hv : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => t*(ibpPoly k).eval (x*t)/(1-x*t)^(2*k+1)/(m+1))
      (ibpRational (k+1) (x*s)/(m+1)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact (hasDerivAt_V k (one_sub_mul_pos hx hs).ne').div_const _
  have hu' : IntervalIntegrable (fun s : ℝ => (m+1)*(1-x*s)*s^m*Real.exp ((m+1)*x*(1-s)))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun s : ℝ => ibpRational (k+1) (x*s)/(m+1)) volume 0 1 :=
    ((continuousOn_ibpRational (k+1) hx).div_const _).intervalIntegrable
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hcongr : ∫ s in (0:ℝ)..1, (m+1)*(1-x*s)*s^m*Real.exp ((m+1)*x*(1-s)) *
      ((s*(ibpPoly k).eval (x*s)/(1-x*s)^(2*k+1))/(m+1)) =
      ∫ s in (0:ℝ)..1, laplaceIntegrand m x s * ibpRational k (x*s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have h1 := (one_sub_mul_pos hx hs).ne'
    simp only [laplaceIntegrand, ibpRational]
    field_simp
    ring
  rw [hcongr] at H
  have hdiv : ∫ s in (0:ℝ)..1, laplaceIntegrand m x s * (ibpRational (k+1) (x*s)/(m+1)) =
      (∫ s in (0:ℝ)..1, laplaceIntegrand m x s * ibpRational (k+1) (x*s))/(m+1) := by
    rw [← intervalIntegral.integral_div]; congr 1; funext s; ring
  rw [hdiv] at H
  simp only [laplaceIntegrand, ibpRational, one_pow, one_mul, sub_self, mul_zero,
      Real.exp_zero, zero_mul,
    mul_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at H ⊢
  rw [pow_succ] at H
  field_simp at H ⊢
  linear_combination H

/-- Iterated integration by parts. -/
theorem ibp_iterate (m : ℕ) {x : ℝ} (hx : x < 1) (N : ℕ) :
    ∫ s in (0:ℝ)..1, laplaceIntegrand m x s =
      ∑ k ∈ Finset.range N, (-1)^k/((m:ℝ)+1)^(k+1) * (ibpRational k x/(1-x)) +
        (-1)^N/((m:ℝ)+1)^N * ∫ s in (0:ℝ)..1, laplaceIntegrand m x s * ibpRational N (x*s) := by
  induction N with
  | zero => simp [ibpRational_zero]
  | succ N ih =>
    rw [ih, ibp m N hx, Finset.sum_range_succ]
    have hm : (m:ℝ)+1 ≠ 0 := by positivity
    have hx1 : 1 - x ≠ 0 := by linarith
    field_simp
    ring_nf

/-- The integrand is nonnegative on `[0, ∞)`. -/
theorem laplaceIntegrand_nonneg (m : ℕ) (x : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤
    laplaceIntegrand m x s := by
  unfold laplaceIntegrand; positivity

/-- Exponential majorant `s^n e^{n x(1-s)} ≤ e^{-n(1-x)(1-s)}`. -/
theorem laplaceIntegrand_le (m : ℕ) (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    laplaceIntegrand m x s ≤ Real.exp (-((m+1)*(1-x))*(1-s)) := by
  unfold laplaceIntegrand
  have h1 : s ≤ Real.exp (s-1) := by linarith [Real.add_one_le_exp (s-1)]
  have h2 : s^(m+1) ≤ Real.exp ((m+1)*(s-1)) := by
    calc s^(m+1) ≤ (Real.exp (s-1))^(m+1) := pow_le_pow_left₀ hs h1 _
      _ = Real.exp ((m+1)*(s-1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc s^(m+1) * Real.exp ((m+1)*x*(1-s)) ≤ Real.exp ((m+1)*(s-1)) * Real.exp ((m+1)*x*(1-s)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-((m+1)*(1-x))*(1-s)) := by rw [← Real.exp_add]; ring_nf

/-- `∫₀¹ s^n e^{n x (1-s)} ds ≤ 1/(n(1-x))` for `x < 1`. -/
theorem integral_laplaceIntegrand_le (m : ℕ) {x : ℝ} (hx : x < 1) :
    ∫ s in (0:ℝ)..1, laplaceIntegrand m x s ≤ 1/((m+1)*(1-x)) := by
  set c : ℝ := (m+1)*(1-x) with hc
  have hc0 : 0 < c := by rw [hc]; have : 0 < 1-x := by linarith
                         positivity
  have hle : ∫ s in (0:ℝ)..1, laplaceIntegrand m x s ≤ ∫ s in (0:ℝ)..1, Real.exp (-c*(1-s)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by unfold laplaceIntegrand;
           fun_prop : Continuous (laplaceIntegrand m x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-c*(1-s))).intervalIntegrable _ _) ?_
    intro s hs
    exact laplaceIntegrand_le m x hs.1
  have hval : ∫ s in (0:ℝ)..1, Real.exp (-c*(1-s)) = (1 - Real.exp (-c))/c := by
    have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => Real.exp (-c*(1-s))/c)
        (Real.exp (-c*(1-s))) s := by
      intro s _
      have := ((Real.hasDerivAt_exp (-c*(1-s))).comp s
        (((hasDerivAt_id s).const_sub 1).const_mul (-c))).div_const c
      convert this using 1
      simp only [id, Function.comp_apply]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-c*(1-s))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
    ring
  rw [hval] at hle
  refine hle.trans ?_
  rw [div_le_div_iff_of_pos_right hc0]
  linarith [Real.exp_pos (-c)]

/-- The absolute value of a real polynomial is bounded by `A (1+|y|)^{deg}`. -/
theorem abs_eval_le (p : Polynomial ℝ) (y : ℝ) :
    |p.eval y| ≤ (∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i|) * (1+|y|)^p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  gcongr
  calc |y|^i ≤ (1+|y|)^i := by gcongr; linarith
    _ ≤ (1+|y|)^p.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg y]) hi'

/-- `deg p_k ≤ 2k`. -/
theorem ibpPoly_natDegree_le (k : ℕ) : (ibpPoly k).natDegree ≤ 2*k := by
  induction k with
  | zero => simp [ibpPoly]
  | succ k ih =>
    rw [ibpPoly]
    have hd := (ibpPoly k).natDegree_derivative_le
    have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
    have h2 : (ibpPoly k + Polynomial.X * (ibpPoly k).derivative).natDegree ≤ 2*k+1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_X_le (R := ℝ)
      omega
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_; omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h3 : (Polynomial.C (2*(k:ℝ)+1) * Polynomial.X).natDegree ≤ 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have := Polynomial.natDegree_X_le (R := ℝ)
        simp only [Polynomial.natDegree_C]; omega
      omega

/-- A uniform bound on `h_N` on `(-∞, max 0 (1-δ)]`. -/
theorem ibpRational_bound (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ y : ℝ, y ≤ max 0 (1-δ) → |ibpRational N y| ≤ K := by
  set c : ℝ := min 1 δ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  set A := ∑ i ∈ Finset.range ((ibpPoly N).natDegree+1), |(ibpPoly N).coeff i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨A/c^(2*N), by positivity, fun y hy => ?_⟩
  have hsep : c*(1+|y|) ≤ 1-y := by
    rcases le_or_gt y 0 with h | h
    · rw [abs_of_nonpos h]
      have : c ≤ 1 := by rw [hc]; linarith [min_le_left 1 δ]
      nlinarith
    · rw [abs_of_pos h]
      have hy' : y ≤ 1-δ := by
        rcases le_max_iff.mp hy with h' | h'
        · linarith
        · exact h'
      have : c ≤ δ/2 := by rw [hc]; linarith [min_le_right 1 δ]
      nlinarith
  have hy1 : 0 < 1+|y| := by positivity
  have hpos : 0 < 1-y := lt_of_lt_of_le (by positivity) hsep
  unfold ibpRational
  rw [abs_div, abs_pow, abs_of_pos hpos, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := abs_eval_le (ibpPoly N) y
  have hd := ibpPoly_natDegree_le N
  calc |(ibpPoly N).eval y| * c^(2*N) ≤ A*(1+|y|)^(ibpPoly N).natDegree * c^(2*N) := by
        gcongr
    _ ≤ A*(1+|y|)^(2*N) * c^(2*N) := by
        gcongr
        · linarith [abs_nonneg y]
    _ = A * (c*(1+|y|))^(2*N) := by rw [mul_pow]; ring
    _ ≤ A * (1-y)^(2*N) := by gcongr

/-- `γ(n+1, nx)/((nx)^n e^{-nx}) = n x ∫₀¹ s^n e^{n x (1-s)} ds` with `n = m+1`. -/
theorem lowerIncompleteGamma_ratio_eq (m : ℕ) (x : ℝ) :
    lowerIncompleteGamma (((m+1:ℕ):ℂ)+1)
        (((m+1:ℕ):ℂ)*x)/((((m+1:ℕ):ℂ)*x)^(m+1)*exp (-((m+1:ℕ):ℂ)*x)) =
      (((m+1)*x * ∫ s in (0:ℝ)..1, laplaceIntegrand m x s : ℝ) : ℂ) := by
  push_cast
  by_cases hx : x = 0
  · subst hx; simp
  set z : ℂ := ((m:ℂ)+1)*x with hz
  have hz0 : z ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) (by exact_mod_cast hx)
  have hnp := natCast_add_one_ne_neg_nat (m+1)
  push_cast at hnp
  have hre : 0 < ((m:ℂ)+1+1).re := by simp; positivity
  have hL : lowerIncompleteGamma ((m:ℂ)+1+1) z =
      z^(m+2) * ∫ t in (0:ℝ)..1, (t:ℂ)^(m+1) * exp (-z*t) := by
    rw [lowerIncompleteGamma_eq_regularized hnp, show (m:ℂ)+1+1+1 = 1 + ((m:ℂ)+1+1) by ring,
      ← (tricomiIncompleteGamma_regularized_pair _ z).2,
      tricomiIncompleteGamma_integral hre z,
      show ((m:ℂ)+1+1) = ((m+2 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
      show ((m+2 : ℕ) : ℂ) - 1 = ((m+1 : ℕ) : ℂ) by push_cast; ring]
    simp only [cpow_natCast]
    have hG : Gamma ((m+2 : ℕ) : ℂ) ≠ 0 := Gamma_ne_zero (by
      intro k hk; exact hnp k (by rw [← hk]; push_cast; ring))
    field_simp
  rw [show (-((m:ℂ)+1)*x) = -z by rw [hz]; ring, hL]
  have hI : (∫ t in (0:ℝ)..1, (t:ℂ)^(m+1) * exp (-z*t)) * exp z =
      ((∫ s in (0:ℝ)..1, laplaceIntegrand m x s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [laplaceIntegrand, hz]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [← hI, Complex.exp_neg]
  field_simp
  ring

end IncompleteGammaAsymptotics

end DLMF.Confluent
end
