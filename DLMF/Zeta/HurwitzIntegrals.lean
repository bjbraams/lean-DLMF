/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Zeta.AlternatingIntegral
import DLMF.Constants.Catalan
public import DLMF.Zeta.HurwitzIntegrals.IntegralRepresentations
public import DLMF.Gamma.Polygamma
public import DLMF.Constants.Basic
import DLMF.Zeta.Hurwitz.SpecialValues
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The Hurwitz zeta function: integrals and sums

Further integrals (DLMF §25.11(viii)), further series (§25.11(ix)–(x)) and sums (§25.11(xi)) of
the Hurwitz zeta function. The integral representations of §25.11(vii) are in
`DLMF.Zeta.HurwitzIntegrals.IntegralRepresentations`, which this file re-exports; the loop
integral 25.11.30 is in `DLMF.Zeta.HurwitzLoopIntegral` and the asymptotic behaviour in `a`
(§25.11(xii)) in `DLMF.Zeta.HurwitzAsymptotics`.

## Main results

* `integral_cosh_eq_hurwitzZetaComplex_sub`: DLMF 25.11.31.
* `integral_pow_mul_digamma`, `integral_deriv_hurwitzZetaComplex` (from
  `DLMF.Zeta.HurwitzDerivativeIntegrals`): DLMF 25.11.32–25.11.34.
* `tendsto_alternating_hurwitz`, `tendsto_integral_alternating_hurwitz`: DLMF 25.11.35.
* `hasSum_hurwitzZeta_log_gamma`, `exp_tsum_hurwitzZeta_eq_prod_gamma`: DLMF 25.11.37.
* `hasSum_hurwitzZeta_polygamma_sub`: DLMF 25.11.38.
* `hasSum_hurwitzZeta_three_quarters`: Catalan's constant, DLMF 25.11.39.

## Implementation notes

Statements use DLMF's `ζ(s, a)` in the form `DLMF.Zeta.hurwitzZetaComplex s a` for complex
`a` (see `DLMF.Zeta.Hurwitz`), and Mathlib's `hurwitzZeta` where DLMF's range is `0 < a ≤ 1`.

* Integrals `∫_0^a` with complex `a` are taken along the segment `[0, a]`, written
  `∫_0^1 a f(ta) dt`.
* Conditionally convergent series and improper integrals are stated as limits of partial sums
  or of `∫_0^X` (resp. `∫_{-a}^X`) as `X → ∞`.
* 25.11.37 involves `ln Γ` of complex arguments. With principal logarithms it holds only modulo
  `2πi` (mpmath, e.g. `n = 2`, `a = 4 - 9i`); it is stated exactly with principal logarithms for
  real `a ≥ 1` (where every logarithm is of a positive real) and in exponentiated form for
  complex `Re a ≥ 1` (the identity with the analytic branch of `ln Γ` is equivalent to it plus a
  continuity statement).
* The removable singularities at `s = 1` in 25.11.31 and 25.11.35 (differences of two Hurwitz
  functions) are excluded by a hypothesis `s ≠ 1`, since Lean's value at the pole is junk.
-/

public section

open Complex Filter Set MeasureTheory HurwitzZeta Asymptotics
open scoped Nat Real Topology

noncomputable section

namespace DLMF.Zeta

open DLMF.Hypergeometric (pochhammer)

/-! ### §25.11(viii) Further integral representations -/

/-- The alternating Hurwitz integral (DLMF 25.11.35, integral form) for `Re a > 0`,
`Re s > 0`, `s ≠ 1`:
`(1/Γ(s)) ∫_0^∞ x^{s-1} e^{-ax}/(1+e^{-x}) dx = 2^{-s}(ζ(s,a/2) - ζ(s,(1+a)/2))`. -/
private lemma one_div_Gamma_mul_lerchIntegral_neg_one {s a : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1)
    (ha : 0 < a.re) :
    1 / Gamma s * lerchIntegral s a (-1) =
      2 ^ (-s) * (hurwitzZetaComplex s (a / 2) - hurwitzZetaComplex s ((1 + a) / 2)) := by
  exact AlternatingIntegral.one_div_Gamma_mul_lerchIntegral_neg_one hs0 hs1 ha

/-- **`cosh` integral** (DLMF 25.11.31): for `Re s > 0`, `Re a > -1` (and `s ≠ 1`, where the
difference on the right has a removable singularity),
`(1/Γ(s)) ∫_0^∞ x^{s-1} e^{-ax}/(2 cosh x) dx = 4^{-s}(ζ(s, 1/4 + a/4) - ζ(s, 3/4 + a/4))`. -/
@[dlmf 25.11.E31]
theorem integral_cosh_eq_hurwitzZetaComplex_sub {s a : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1)
    (ha : -1 < a.re) :
    1 / Gamma s * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (2 * Real.cosh x) =
      4 ^ (-s) * (hurwitzZetaComplex s (1 / 4 + a / 4) - hurwitzZetaComplex s (3 / 4 + a / 4)) := by
  set a' := (a + 1) / 2
  have ha' : 0 < a'.re := by simp [a']; linarith
  have hsub : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (2 * Real.cosh x) =
      2 ^ (-s) * lerchIntegral s a' (-1) := by
    have hc := integral_comp_mul_left_Ioi (fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-(a' * u)) /
      (1 - (-1) * cexp (-(u : ℂ)))) 0 (b := 2) two_pos
    rw [mul_zero] at hc
    rw [lerchIntegral, ← smul_eq_mul (a := (2 : ℂ) ^ (-s)), show (2 : ℂ) ^ (-s) =
      ((2 : ℝ) : ℂ) ^ (1 - s) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) by
        rw [show (1 - s) = 1 + (-s) by ring, cpow_add _ _ (by norm_num), cpow_one]
        push_cast; field_simp, mul_smul, Complex.coe_smul, ← hc, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    simp only [smul_eq_mul]
    rw [show ((2 * x : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * (x : ℂ) by push_cast; ring,
      mul_cpow_ofReal_nonneg (by norm_num) hx0.le, Real.cosh_eq]
    have hcx : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
    have hd : ((2 * ((Real.exp x + Real.exp (-x)) / 2) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < 2 * ((Real.exp x + Real.exp (-x)) / 2) := by positivity
      exact_mod_cast this.ne'
    have hd2 : 1 - (-1) * cexp (-((((2 : ℝ) : ℂ) * (x : ℂ)))) ≠ 0 := by
      rw [show 1 - (-1) * cexp (-((((2 : ℝ) : ℂ) * (x : ℂ)))) =
        ((1 + Real.exp (-(2 * x)) : ℝ) : ℂ) by push_cast; ring_nf]
      have : 0 < 1 + Real.exp (-(2 * x)) := by positivity
      exact_mod_cast this.ne'
    have h2s : ((2 : ℝ) : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; simp
    have h22 : ((2 : ℝ) : ℂ) ^ (1 - s) * ((2 : ℝ) : ℂ) ^ (s - 1) = 1 := by
      rw [← cpow_add _ _ (by norm_num)]; simp
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, h22, one_mul]
    rw [show -(a' * (((2 : ℝ) : ℂ) * (x : ℂ))) = -(a * x) + -(x : ℂ) by simp [a']; ring,
      Complex.exp_add, show -(((2 : ℝ) : ℂ) * (x : ℂ)) = -(x : ℂ) + -(x : ℂ) by push_cast; ring,
      Complex.exp_add]
    push_cast
    simp only [Complex.exp_neg]
    have hE : cexp (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hE2 : cexp (x : ℂ) * cexp (x : ℂ) + 1 ≠ 0 := by
      rw [← Complex.exp_add, ← Complex.ofReal_add, ← Complex.ofReal_exp]
      have : 0 < Real.exp (x + x) + 1 := by positivity
      exact_mod_cast this.ne'
    have hE3 : cexp (x : ℂ) ^ 2 + 1 ≠ 0 := by rw [sq]; exact hE2
    have hE4 : 1 + cexp (x : ℂ) ^ 2 ≠ 0 := by rw [add_comm]; exact hE3
    field_simp
    ring_nf
    field_simp
    ring
  rw [hsub, mul_left_comm, one_div_Gamma_mul_lerchIntegral_neg_one hs0 hs1 ha', ← mul_assoc]
  congr 1
  · rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
    push_cast; ring
  · simp only [a']; ring_nf

/-! ### §25.11(x) Further series representations -/

/-- `(2w)^t = 2^t w^t` for `t ≠ 0`. -/
private lemma two_mul_cpow_of_ne_zero (w : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (2 * w) ^ t = 2 ^ t * w ^ t := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [zero_cpow ht]
  · have := ofReal_mul_cpow_of_pos (r := 2) (by norm_num) hw t
    simpa using this

/-- Consecutive differences `(z+N+1)^{1-s} - (z+N)^{1-s} → 0` for `Re s > 0`, `s ≠ 1`. -/
private lemma tendsto_add_natCast_cpow_one_sub_sub {s : ℂ} (hs : s ≠ 1) (hs0 : 0 < s.re)
    (z : ℂ) :
    Tendsto (fun N : ℕ => (z + N + 1) ^ (1 - s) - (z + N) ^ (1 - s)) atTop (𝓝 0) := by
  have hE := tendsto_eulerMaclaurinSeq_hurwitzZetaComplex (M := 0) (z := z) hs
    (by simpa using hs0)
  have hD : Tendsto (fun N : ℕ => eulerMaclaurinSeq 0 s z (N + 1) - eulerMaclaurinSeq 0 s z N)
      atTop (𝓝 0) := by
    simpa using (hE.comp (tendsto_add_atTop_nat 1)).sub hE
  have hneg : (-s).re < 0 := by simpa using hs0
  have h0 := tendsto_add_natCast_cpow_atTop z hneg
  have h1 : Tendsto (fun N : ℕ => (z + N + 1) ^ (-s)) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using h0.comp (tendsto_add_atTop_nat 1)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hlim := ((hD.sub (h0.add ((h1.sub h0).div_const 2))).const_mul (s - 1))
  simp only [sub_zero, add_zero, mul_zero, zero_div] at hlim
  refine hlim.congr fun N => ?_
  simp only [eulerMaclaurinSeq, eulerMaclaurinTail, Finset.range_zero, Finset.sum_empty,
    add_zero, Finset.sum_range_succ]
  push_cast
  field_simp
  ring_nf

/-- **Alternating Hurwitz series** (DLMF 25.11.35), series form, for every complex `a` and
`Re s > 0`, `s ≠ 1`: `∑_{n≥0} (-1)^n/(n+a)^s = 2^{-s}(ζ(s, a/2) - ζ(s, (1+a)/2))` as a limit of
partial sums (a term with `n + a = 0` is read as `0`, as in `hurwitzZetaComplex`). Stronger than
DLMF, which assumes `Re a > 0`, or `Re a = 0`, `Im a ≠ 0` and `Re s < 1`. -/
@[dlmf 25.11.E35 "stronger than DLMF: every complex a, Re s > 0"]
theorem tendsto_alternating_hurwitz' {s a : ℂ} (hs1 : s ≠ 1) (hs0 : 0 < s.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ s) atTop
      (𝓝 (2 ^ (-s) * (hurwitzZetaComplex s (a / 2) - hurwitzZetaComplex s ((1 + a) / 2)))) := by
  have hs : s ≠ 0 := fun h => by simp [h] at hs0
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  set T : ℕ → ℂ := fun N => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ s
  -- the even partial sums
  have hT2 : ∀ N : ℕ, T (2 * N) = ∑ m ∈ Finset.range N,
      (2 ^ (-s) * (a / 2 + m) ^ (-s) - 2 ^ (-s) * ((1 + a) / 2 + m) ^ (-s)) := by
    intro N
    induction N with
    | zero => simp [T]
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
      simp only [T] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have e1 : ((2 * N : ℕ) : ℂ) + a = 2 * (a / 2 + N) := by push_cast; ring
      have e2 : ((2 * N + 1 : ℕ) : ℂ) + a = 2 * ((1 + a) / 2 + N) := by push_cast; ring
      rw [e1, e2, div_eq_mul_inv ((-1 : ℂ) ^ (2 * N)), div_eq_mul_inv ((-1 : ℂ) ^ (2 * N + 1)),
        ← cpow_neg, ← cpow_neg,
        two_mul_cpow_of_ne_zero _ hns, two_mul_cpow_of_ne_zero _ hns, pow_succ, pow_mul]
      norm_num
      ring
  have hns' : (-s).re < 0 := by simpa using hs0
  have hE := ((tendsto_eulerMaclaurinSeq_hurwitzZetaComplex (M := 0) (z := a / 2) hs1
    (by simpa using hs0)).sub (tendsto_eulerMaclaurinSeq_hurwitzZetaComplex (M := 0)
      (z := (1 + a) / 2) hs1 (by simpa using hs0))).const_mul (2 ^ (-s))
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hA := (tendsto_add_natCast_cpow_one_sub_sub hs1 hs0 a).comp h2N
  have hB1 := tendsto_add_natCast_cpow_atTop (a / 2) hns'
  have hB2 := tendsto_add_natCast_cpow_atTop ((1 + a) / 2) hns'
  have hR : Tendsto (fun N : ℕ => -((((a + ((2 * N : ℕ) : ℂ) + 1) ^ (1 - s) -
      (a + ((2 * N : ℕ) : ℂ)) ^ (1 - s))) / (2 * (s - 1))) + 2 ^ (-s) *
      ((a / 2 + N) ^ (-s) - ((1 + a) / 2 + N) ^ (-s)) / 2) atTop (𝓝 0) := by
    simpa using ((hA.div_const (2 * (s - 1))).neg.add (((hB1.sub hB2).const_mul
      (2 ^ (-s))).div_const 2))
  have hs1'' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hEven : Tendsto (fun N : ℕ => T (2 * N)) atTop
      (𝓝 (2 ^ (-s) * (hurwitzZetaComplex s (a / 2) - hurwitzZetaComplex s ((1 + a) / 2)))) := by
    have := hE.sub hR
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [hT2 N]
    simp only [eulerMaclaurinSeq, eulerMaclaurinTail, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have e1 : a + ((2 * N : ℕ) : ℂ) = 2 * (a / 2 + N) := by push_cast; ring
    have e2 : a + ((2 * N : ℕ) : ℂ) + 1 = 2 * ((1 + a) / 2 + N) := by push_cast; ring
    have h21 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
      rw [sub_eq_add_neg, cpow_add _ _ (by norm_num), cpow_one]
    rw [e2, e1, two_mul_cpow_of_ne_zero _ hs1', two_mul_cpow_of_ne_zero _ hs1', h21,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
    ring
  have hsplit : ∀ N : ℕ, T N = T (2 * (N / 2)) +
      (if N % 2 = 1 then (((2 * (N / 2) : ℕ) : ℂ) + a) ^ (-s) else 0) := by
    intro N
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
    · simp
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp only [h1, h2, ite_true, T, Finset.sum_range_succ, pow_mul]
      rw [cpow_neg]
      norm_num [div_eq_mul_inv]
  have hhalf : Tendsto (fun N : ℕ => 2 * (N / 2)) atTop atTop :=
    h2N.comp (Nat.tendsto_div_const_atTop (by norm_num))
  have hC : Tendsto (fun N : ℕ => (if N % 2 = 1 then (((2 * (N / 2) : ℕ) : ℂ) + a) ^ (-s)
      else 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => ‖(a + ((2 * (N / 2) : ℕ) : ℂ)) ^ (-s)‖)
      (fun N => ?_) ?_
    · split_ifs
      · rw [add_comm]
      · simp
    · simpa using ((tendsto_add_natCast_cpow_atTop a hns').comp hhalf).norm
  have := (hEven.comp (Nat.tendsto_div_const_atTop (by norm_num : (2 : ℕ) ≠ 0))).add hC
  rw [add_zero] at this
  exact this.congr fun N => (hsplit N).symm

/-- **Alternating Hurwitz series** (DLMF 25.11.35), series form: for `Re a > 0`, `Re s > 0`, or
`Re a = 0`, `Im a ≠ 0`, `0 < Re s < 1` (and `s ≠ 1`, a removable singularity of the right side),
`∑_{n≥0} (-1)^n/(n+a)^s = 2^{-s}(ζ(s, a/2) - ζ(s, (1+a)/2))`, as a limit of partial sums. -/
@[dlmf 25.11.E35]
theorem tendsto_alternating_hurwitz {s a : ℂ} (hs1 : s ≠ 1)
    (h : (0 < a.re ∧ 0 < s.re) ∨ (a.re = 0 ∧ a.im ≠ 0 ∧ 0 < s.re ∧ s.re < 1)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ s) atTop
      (𝓝 (2 ^ (-s) * (hurwitzZetaComplex s (a / 2) - hurwitzZetaComplex s ((1 + a) / 2)))) :=
  tendsto_alternating_hurwitz' hs1 (by rcases h with h | h <;> [exact h.2; exact h.2.2.1])

/-- **Alternating Hurwitz series** (DLMF 25.11.35), integral form: under the same conditions,
`(1/Γ(s)) ∫_0^∞ x^{s-1} e^{-ax}/(1 + e^{-x}) dx = 2^{-s}(ζ(s, a/2) - ζ(s, (1+a)/2))`; for
`Re a = 0` the integral converges conditionally and is the limit of `∫_0^X`. -/
@[dlmf 25.11.E35]
theorem tendsto_integral_alternating_hurwitz {s a : ℂ} (hs1 : s ≠ 1)
    (h : (0 < a.re ∧ 0 < s.re) ∨ (a.re = 0 ∧ a.im ≠ 0 ∧ 0 < s.re ∧ s.re < 1)) :
    Tendsto (fun X : ℝ => 1 / Gamma s *
        ∫ x in (0 : ℝ)..X, (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (1 + cexp (-(x : ℂ)))) atTop
      (𝓝 (2 ^ (-s) * (hurwitzZetaComplex s (a / 2) - hurwitzZetaComplex s ((1 + a) / 2)))) := by
  exact AlternatingIntegral.tendsto_integral hs1 h

/-! ### §25.11(xi) Sums -/

open Finset in
/-- `∏_{j<n} (z - e^{(2j+1)πi/n}) = zⁿ + 1`. -/
private lemma prod_sub_exp_odd_mul_pi_I_div {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ∏ j ∈ range n, (z - cexp ((2 * j + 1) * π * I / n)) = z ^ n + 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hα : cexp (π * I / n) ^ n = -1 := by
    rw [← Complex.exp_nat_mul, show (n : ℂ) * (π * I / n) = π * I by field_simp,
      Complex.exp_pi_mul_I]
  have h := congrArg (Polynomial.eval z) (X_pow_sub_C_eq_prod hζ hn hα)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at h
  rw [sub_neg_eq_add] at h
  rw [h]
  refine prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  field_simp

open Finset in
/-- `∑_{j<n} e^{(2j+1)πi/n} = 0` for `n ≥ 2`. -/
private lemma sum_exp_odd_mul_pi_I_div {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ range n, cexp ((2 * j + 1) * π * I / n) = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have h := hζ.geom_sum_eq_zero (by omega)
  have : ∀ j : ℕ, cexp ((2 * j + 1) * π * I / n) = cexp (2 * π * I / n) ^ j * cexp (π * I / n) := by
    intro j
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    field_simp
  simp only [this, ← sum_mul, h, zero_mul]

open Finset in
/-- **Logarithmic sum, exponentiated** (DLMF 25.11.37) for complex `Re a > 1`, `n = 2, 3, …`:
`exp(∑_{k≥1} ((-1)^k/k) ζ(nk, a)) = Γ(a)^{-n} ∏_{j=0}^{n-1} Γ(a - e^{(2j+1)πi/n})`
(branch-free form of the printed identity, whose logarithms must be read as the analytic branch of
`ln Γ`). -/
@[dlmf 25.11.E37]
theorem exp_tsum_hurwitzZeta_eq_prod_gamma {n : ℕ} (hn : 2 ≤ n) {a : ℂ} (ha : 1 < a.re) :
    Summable (fun k : ℕ => (-1) ^ (k + 1) / (k + 1 : ℂ) * hurwitzZetaComplex (n * (k + 1)) a) ∧
    cexp (∑' k : ℕ, (-1) ^ (k + 1) / (k + 1 : ℂ) * hurwitzZetaComplex (n * (k + 1)) a) =
      (∏ j ∈ Finset.range n, Gamma (a - cexp ((2 * j + 1) * π * I / n))) / Gamma a ^ n := by
  set ω : ℕ → ℂ := fun j => cexp ((2 * j + 1) * π * I / n) with hω
  set x : ℕ → ℂ := fun m => 1 / ((m : ℂ) + a) ^ n with hx
  have hre : ∀ m : ℕ, ((m : ℂ) + a).re = m + a.re := fun m => by simp
  have hnorm : ∀ m : ℕ, (m : ℝ) + a.re ≤ ‖(m : ℂ) + a‖ := fun m =>
    (hre m) ▸ Complex.re_le_norm _
  have hpos : ∀ m : ℕ, (1 : ℝ) < m + a.re := fun m => by linarith [m.cast_nonneg (α := ℝ)]
  have hma0 : ∀ m : ℕ, (m : ℂ) + a ≠ 0 := fun m h => by
    have := hre m; rw [h] at this; simp at this; linarith [hpos m]
  have hxle : ∀ m : ℕ, ‖x m‖ ≤ 1 / ((m : ℝ) + a.re) ^ n := by
    intro m
    simp only [x, norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (pow_pos (by linarith [hpos m]) n)
      (pow_le_pow_left₀ (by linarith [hpos m]) (hnorm m) n)
  set r : ℝ := 1 / a.re ^ n with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr_def, div_lt_one (by positivity)]
    exact one_lt_pow₀ ha (by omega)
  have hxr : ∀ m : ℕ, ‖x m‖ ≤ r := fun m => (hxle m).trans (by
    rw [hr_def]; gcongr; linarith [m.cast_nonneg (α := ℝ)])
  have hxs : Summable fun m => ‖x m‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => (hxle m).trans ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n)))
    push_cast
    gcongr
  -- the double series
  set u : ℕ × ℕ → ℂ := fun p => (-1) ^ (p.2 + 1) / (p.2 + 1 : ℂ) * x p.1 ^ (p.2 + 1) with hu_def
  have hu_norm : ∀ p, ‖u p‖ ≤ ‖x p.1‖ * r ^ p.2 := by
    intro ⟨m, k⟩
    have h1 : ‖(k : ℂ) + 1‖ = k + 1 := by norm_cast
    have e : ‖u (m, k)‖ = 1 / ((k : ℝ) + 1) * (‖x m‖ ^ k * ‖x m‖) := by
      simp only [u, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, h1, pow_succ]
      ring
    rw [e]
    have h2 : ‖x m‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) (hxr m) k
    have h3 : (1 : ℝ) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    calc 1 / ((k : ℝ) + 1) * (‖x m‖ ^ k * ‖x m‖) ≤ 1 * (r ^ k * ‖x m‖) := by
          gcongr
      _ = ‖x m‖ * r ^ k := by ring
  have hus : Summable u := Summable.of_norm_bounded
    (hxs.mul_of_nonneg (summable_geometric_of_lt_one hr0 hr1) (fun _ => norm_nonneg _)
      (fun _ => by positivity)) hu_norm
  have hS := hus.hasSum
  have hzeta : ∀ k : ℕ, HasSum (fun m => u (m, k))
      ((-1) ^ (k + 1) / (k + 1 : ℂ) * hurwitzZetaComplex (n * (k + 1)) a) := by
    intro k
    have hs : 1 < ((n : ℂ) * (k + 1)).re := by
      simp
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [k.cast_nonneg (α := ℝ)]
    refine ((hasSum_hurwitzZetaComplex' hs).mul_left ((-1) ^ (k + 1) / (k + 1 : ℂ))).congr_fun ?_
    intro m
    simp only [u, x]
    rw [show (n : ℂ) * (k + 1) = ((n * (k + 1) : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
      pow_mul, one_div_pow]
  have hlog : ∀ m : ℕ, HasSum (fun k => u (m, k)) (-Complex.log (1 + x m)) := by
    intro m
    have hx1 : ‖x m‖ < 1 := (hxr m).trans_lt hr1
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorSeries_log hx1)
    simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h
    refine h.neg.congr_fun fun k => ?_
    simp only [u]
    push_cast
    ring
  have hv : HasSum (u ∘ Equiv.prodComm ℕ ℕ) (∑' p, u p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS
  have hK := hv.prod_fiberwise fun k => hzeta k
  have hM := hS.prod_fiberwise hlog
  refine ⟨hK.summable, ?_⟩
  rw [hK.tsum_eq]
  set T := ∑' p, u p
  -- the exponential of the partial sums
  have hE := ((continuous_exp.tendsto T).comp hM.tendsto_sum_nat)
  have h1x : ∀ m : ℕ, 1 + x m ≠ 0 := fun m h => by
    have := (hxr m).trans_lt hr1
    rw [show x m = -1 by linear_combination h] at this
    simp at this
  have hEq : ∀ N : ℕ, (cexp ∘ fun N => ∑ m ∈ range N, -Complex.log (1 + x m)) N =
      ∏ m ∈ range N, (1 + x m)⁻¹ := by
    intro N
    simp only [Function.comp_apply, Complex.exp_sum, Complex.exp_neg,
      Complex.exp_log (h1x _)]
  simp only [funext hEq] at hE
  -- Euler's limit formula
  have hΓ : Tendsto (fun N => GammaSeq a N ^ n * ∏ m ∈ range (N + 1), (1 + x m)⁻¹) atTop
      (𝓝 (Gamma a ^ n * cexp T)) :=
    ((GammaSeq_tendsto_Gamma a).pow n).mul (hE.comp (tendsto_add_atTop_nat 1))
  have hΓω : Tendsto (fun N => ∏ j ∈ range n, GammaSeq (a - ω j) N) atTop
      (𝓝 (∏ j ∈ range n, Gamma (a - ω j))) :=
    tendsto_finsetProd _ fun j _ => GammaSeq_tendsto_Gamma _
  have hy1 : ∀ m : ℕ, ((m : ℂ) + a) ^ n + 1 ≠ 0 := by
    intro m h
    apply h1x m
    have h2 := pow_ne_zero n (hma0 m)
    simp only [x]
    field_simp
    linear_combination h
  have hid : ∀ N : ℕ, 1 ≤ N → ∏ j ∈ range n, GammaSeq (a - ω j) N =
      GammaSeq a N ^ n * ∏ m ∈ range (N + 1), (1 + x m)⁻¹ := by
    intro N hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hcp : ∏ j ∈ range n, (N : ℂ) ^ (a - ω j) = ((N : ℂ) ^ a) ^ n := by
      simp only [cpow_def_of_ne_zero hN0, ← Complex.exp_sum, ← Complex.exp_nat_mul, ← mul_sum,
        sum_sub_distrib, sum_const, card_range, ω, sum_exp_odd_mul_pi_I_div hn]
      congr 1
      simp only [nsmul_eq_mul]
      ring
    have hroot : ∏ j ∈ range n, ∏ m ∈ range (N + 1), (a - ω j + m) =
        ∏ m ∈ range (N + 1), (((m : ℂ) + a) ^ n + 1) := by
      rw [Finset.prod_comm]
      refine prod_congr rfl fun m _ => ?_
      rw [← prod_sub_exp_odd_mul_pi_I_div (by omega)]
      exact prod_congr rfl fun j _ => by simp only [ω]; ring
    have hinv : ∀ m : ℕ, (1 + x m)⁻¹ = ((m : ℂ) + a) ^ n / (((m : ℂ) + a) ^ n + 1) := by
      intro m
      have h2 := pow_ne_zero n (hma0 m)
      have h3 := hy1 m
      simp only [x]
      field_simp
    have hcomm : ∏ m ∈ range (N + 1), ((m : ℂ) + a) = ∏ m ∈ range (N + 1), (a + m) :=
      prod_congr rfl fun _ _ => add_comm _ _
    have hP : ∏ m ∈ range (N + 1), (a + m) ≠ 0 := by
      rw [← hcomm]; exact prod_ne_zero_iff.mpr fun m _ => hma0 m
    have hQ : ∏ m ∈ range (N + 1), (((m : ℂ) + a) ^ n + 1) ≠ 0 :=
      prod_ne_zero_iff.mpr fun m _ => hy1 m
    simp only [GammaSeq, hinv, div_pow, mul_pow, prod_div_distrib, prod_mul_distrib, prod_const,
      card_range, hcp, hroot, Finset.prod_pow, hcomm]
    field_simp
  have hlim := tendsto_nhds_unique (hΓω.congr' (by
    filter_upwards [eventually_ge_atTop 1] with N hN; exact hid N hN)) hΓ
  have hΓa : Gamma a ^ n ≠ 0 := pow_ne_zero _ (Complex.Gamma_ne_zero fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [m.cast_nonneg (α := ℝ)])
  rw [hlim]
  field_simp

/-- **Logarithmic sum** (DLMF 25.11.37) for real `a > 1`, `n = 2, 3, …`, principal logarithms:
`∑_{k≥1} ((-1)^k/k) ζ(nk, a) = -n ln Γ(a) + ln ∏_{j=0}^{n-1} Γ(a - e^{(2j+1)πi/n})`. -/
@[dlmf 25.11.E37]
theorem hasSum_hurwitzZeta_log_gamma {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1 < a) :
    HasSum (fun k : ℕ => (-1) ^ (k + 1) / (k + 1 : ℂ) * hurwitzZetaComplex (n * (k + 1)) a)
      (-n * Real.log (Real.Gamma a) +
        Complex.log (∏ j ∈ Finset.range n, Gamma (a - cexp ((2 * j + 1) * π * I / n)))) := by
  obtain ⟨hsum, hexp⟩ := exp_tsum_hurwitzZeta_eq_prod_gamma hn (a := a) (by simpa using ha)
  set T := ∑' k : ℕ, (-1) ^ (k + 1) / (k + 1 : ℂ) * hurwitzZetaComplex (n * (k + 1)) a
  have hzr : ∀ k : ℕ, (hurwitzZetaComplex (n * (k + 1)) a).im = 0 := by
    intro k
    have hs : 1 < ((n : ℂ) * (k + 1)).re := by
      simp
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [k.cast_nonneg (α := ℝ)]
    have h := (hasSum_hurwitzZetaComplex' (a := (a : ℂ)) hs).mapL Complex.imCLM
    have h0 : HasSum (fun m : ℕ => Complex.imCLM (1 / ((m : ℂ) + a) ^ ((n : ℂ) * (k + 1)))) 0 := by
      convert hasSum_zero with m
      simp only [Complex.imCLM_apply]
      rw [show (n : ℂ) * (k + 1) = ((n * (k + 1) : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
        show (m : ℂ) + a = ((m + a : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_im]
    simpa using h.unique h0
  have hTim : T.im = 0 := by
    have h := hsum.hasSum.mapL Complex.imCLM
    refine (h.unique ?_)
    convert hasSum_zero with k
    simp only [Complex.imCLM_apply]
    rw [show (-1 : ℂ) ^ (k + 1) / (k + 1 : ℂ) = (((-1) ^ (k + 1) / (k + 1) : ℝ) : ℂ) by
      push_cast; ring, Complex.im_ofReal_mul, hzr, mul_zero]
  have hT : T = (T.re : ℂ) := Complex.ext (by simp) (by simp [hTim])
  have hΓ : Gamma (a : ℂ) = (Real.Gamma a : ℂ) := Complex.Gamma_ofReal a
  have hΓpos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos (by linarith)
  have hprod : ∏ j ∈ Finset.range n, Gamma (a - cexp ((2 * j + 1) * π * I / n)) =
      ((Real.Gamma a ^ n * Real.exp T.re : ℝ) : ℂ) := by
    have hΓ0 : Gamma (a : ℂ) ^ n ≠ 0 := by rw [hΓ]; exact_mod_cast (pow_pos hΓpos n).ne'
    rw [eq_div_iff hΓ0] at hexp
    rw [← hexp, hΓ, show cexp T = ((Real.exp T.re : ℝ) : ℂ) by rw [Complex.ofReal_exp, ← hT]]
    push_cast
    ring
  rw [hprod, ← Complex.ofReal_log (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow]
  convert hsum.hasSum using 1
  push_cast
  rw [show ((T.re : ℝ) : ℂ) = T from hT.symm]
  ring

/-- `‖a‖ ≤ ‖a + m‖` for `Re a > 0` and `m ≥ 0`. -/
private lemma norm_le_norm_add_natCast {a : ℂ} (ha : 0 < a.re) (m : ℕ) : ‖a‖ ≤ ‖a + m‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

/-- `iteratedDeriv k ψ^{(n)} = ψ^{(n+k)}`. -/
private lemma iteratedDeriv_polygamma (n k : ℕ) :
    iteratedDeriv k (DLMF.Gamma.polygamma n) = DLMF.Gamma.polygamma (k + n) := by
  funext w
  unfold DLMF.Gamma.polygamma
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

/-- **Generating function for polygamma differences** (DLMF 25.11.38): for `n ≥ 1`, `Re a > 0`,
`|z| < |a|`, `∑_{k≥1} C(n+k, k) ζ(n+k+1, a) z^k = ((-1)ⁿ/n!)(ψ⁽ⁿ⁾(a) - ψ⁽ⁿ⁾(a - z))`. -/
@[dlmf 25.11.E38]
theorem hasSum_hurwitzZeta_polygamma_sub {n : ℕ} (hn : 1 ≤ n) {a z : ℂ} (ha : 0 < a.re)
    (hz : ‖z‖ < ‖a‖) :
    HasSum (fun k : ℕ => ((n + (k + 1)).choose (k + 1) : ℂ) *
        hurwitzZetaComplex (n + (k + 1) + 1 : ℕ) a * z ^ (k + 1))
      ((-1) ^ n / n ! * (DLMF.Gamma.polygamma n a - DLMF.Gamma.polygamma n (a - z))) := by
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) ‖a‖, a - w ∈ DLMF.Gamma.notNegNat := by
    intro w hw m hm
    rw [mem_ball_zero_iff] at hw
    have hw' : w = a + m := by linear_combination -hm
    rw [hw'] at hw
    linarith [norm_le_norm_add_natCast ha m]
  have hd : DifferentiableOn ℂ (fun w => DLMF.Gamma.polygamma n (a - w))
      (Metric.ball 0 ‖a‖) := by
    intro w hw
    have hA : AnalyticOnNhd ℂ Complex.digamma DLMF.Gamma.notNegNat :=
      fun x hx => DLMF.Gamma.analyticAt_digamma hx
    have h1 := (hA.iterated_deriv n) (a - w) (hmem w hw)
    rw [← iteratedDeriv_eq_iterate] at h1
    exact (h1.differentiableAt.comp w ((differentiableAt_const a).sub differentiableAt_id))
      |>.differentiableWithinAt
  have hT := Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr hz)
  simp_rw [iteratedDeriv_comp_const_sub] at hT
  simp only [iteratedDeriv_polygamma, sub_zero, smul_eq_mul] at hT
  have h1 := ((hasSum_nat_add_iff' 1).mpr hT).mul_left (-((-1) ^ n / n ! : ℂ))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, zero_add] at h1
  convert h1 using 1
  · funext k
    have hk : 1 ≤ n + (k + 1) := by omega
    have hζ := hurwitzZetaComplex_nat_eq_polygamma hk ha
    rw [show ((n + (k + 1) + 1 : ℕ) : ℂ) = ((n + (k + 1) : ℕ) : ℂ) + 1 by push_cast; ring, hζ,
      show k + 1 + n = n + (k + 1) by ring]
    have hc := Nat.add_choose_mul_factorial_mul_factorial n (k + 1)
    have hc' : ((n + (k + 1)).choose (k + 1) : ℂ) * n ! * (k + 1)! = (n + (k + 1))! := by
      exact_mod_cast (by linarith [hc] : (n + (k + 1)).choose (k + 1) * n ! * (k + 1)! =
        (n + (k + 1))!)
    have hf1 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hf2 : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hf3 : ((n + (k + 1))! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + (k + 1)).factorial_ne_zero
    have hch : ((n + (k + 1)).choose (k + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [← hc']
    field_simp
    ring
  · ring

/-- **Catalan's constant from `ζ(·, 3/4)`** (DLMF 25.11.39):
`∑_{k≥2} (k/2^k) ζ(k+1, 3/4) = 8G`, `G` Catalan's constant (25.11.40,
`DLMF.Constants.catalanConstant`). -/
@[dlmf 25.11.E39]
theorem hasSum_hurwitzZeta_three_quarters :
    HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℂ) / 2 ^ (k + 2) *
        hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) (k + 3))
      (8 * DLMF.Constants.catalanConstant) := by
  have h := (hasSum_hurwitzZeta_polygamma_sub (n := 1) le_rfl (a := 3 / 4) (z := 1 / 2)
    (by norm_num) (by norm_num)).mul_left (1 / 2)
  rw [show (3 / 4 : ℂ) - 1 / 2 = 1 / 4 by norm_num, DLMF.Constants.trigamma_one_quarter,
    DLMF.Constants.trigamma_three_quarters] at h
  convert h using 1
  · funext k
    have hs : ((1 + (k + 1) + 1 : ℕ) : ℂ) ≠ 1 := by
      norm_cast; omega
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
      hurwitzZetaComplex_eq_hurwitzZeta (by norm_num) (by norm_num) hs,
      show 1 + (k + 1) = k + 2 by ring, Nat.choose_succ_self_right]
    push_cast
    simp only [one_div, inv_pow]
    ring_nf
  · simp
    ring_nf

end DLMF.Zeta

end
