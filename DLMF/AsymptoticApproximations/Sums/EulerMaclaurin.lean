/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Sums.Basic
public import DLMF.Gamma.Basic.BarnesG
public import DLMF.AsymptoticApproximations.Basics.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Gamma.Asymptotics.Stirling
import DLMFMathlib.Analysis.Asymptotics.PowerSums
import DLMF.BernoulliEuler.Inequalities
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Gamma.BarnesG.BinetAndAsymptotics
import DLMF.Gamma.BarnesG.WeierstrassProduct
import DLMF.Zeta.Riemann
import DLMF.AsymptoticApproximations.Sums.EulerMaclaurinFormula

/-!
# Harmonic numbers, summation by parts and oscillatory sums

This file covers DLMF §2.10(i)–(ii) after the Euler–Maclaurin formula: the constant of the
example `∑ j ln j`, the harmonic numbers, summation by parts and the oscillatory sums
`S(α, β, n) = ∑_{j=1}^{n-1} e^{ijβ} j^α`. The Euler–Maclaurin and Abel–Plana formulas and the
expansion of `∑ j ln j` live in `DLMF.AsymptoticApproximations.Sums.EulerMaclaurinFormula`.

## Main results

* `log_glaisherKinkelin_eq`: the constant `C = ln A` of DLMF 2.10.4 (DLMF 2.10.6).
* `harmonic_asymptotic`, `harmonic_remainder_bound`: the harmonic numbers (DLMF 2.10.8) with
  the remainder bound of §2.10(i).
* `sum_by_parts`: summation by parts (DLMF 2.10.9–2.10.10).
* `norm_oscillatorySum_le`, `oscillatorySum_isBigO_trivial`, `partialSumFrom_exp`,
  `oscillatorySum_eq`, `rpow_sub_rpow_succ`, `oscillatorySum_recursive`,
  `oscillatorySum_isBigO`, `oscillatorySum_asymptotic`: the oscillatory example
  (DLMF 2.10.12–2.10.18).

## Implementation notes

The constant `C` of 2.10.4 is `ln A` with the Glaisher–Kinkelin constant
`DLMF.Gamma.glaisherKinkelin` (DLMF 5.17.6); the two closed forms of 2.10.6 come from
`DLMF.Gamma.glaisherKinkelin_eq_zeta_neg_one` (DLMF 5.17.7), and the leading
behaviour of `S(n)` from `DLMF.Gamma.BarnesAsymp.tendsto_hseq`. The harmonic expansion and its
signed first-neglected-term bound use the digamma Binet remainder from
`DLMF.Gamma.Asymptotics.Stirling`. The power sums 2.10.7 are in `Sums/PowerSums`.

Bernoulli numbers are Mathlib's `bernoulli` (`B₁ = -1/2`, as in DLMF §24.2); `B̃_n` is
DLMFMathlib's `periodicBernoulli`; `ζ` is Mathlib's `riemannZeta` and `γ` is
`Real.eulerMascheroniConstant`.
-/

public noncomputable section

open Finset MeasureTheory Set intervalIntegral Filter Asymptotics
open scoped Nat Topology Real

namespace DLMF.AsymptoticApproximations

/-- DLMF 2.10.6: the constant of 2.10.4 is
`C = (γ + ln(2π))/12 - ζ'(2)/(2π²) = 1/12 - ζ'(-1)`; `e^C` is Glaisher's constant. -/
@[dlmf 2.10.E6]
theorem log_glaisherKinkelin_eq :
    Real.log DLMF.Gamma.glaisherKinkelin =
        (Real.eulerMascheroniConstant + Real.log (2 * π)) / 12 -
          (deriv riemannZeta 2).re / (2 * π ^ 2) ∧
      Real.log DLMF.Gamma.glaisherKinkelin = 1 / 12 - (deriv riemannZeta (-1)).re :=
  ⟨by rw [DLMF.Gamma.glaisherKinkelin, Real.log_exp],
    DLMF.Gamma.glaisherKinkelin_eq_zeta_neg_one⟩

/-! ### Power sums and harmonic numbers (2.10.7–2.10.8) -/

-- Power-sum asymptotics and their remaining signed-remainder statement are in `Sums.PowerSums`.

/-- The harmonic remainder is a Binet integral, using the digamma value at a
positive integer and the same Bernoulli coefficients as in the Gamma expansion. -/
private theorem harmonic_remainder_eq_integral (m n : ℕ) (hn : 1 ≤ n) :
    (harmonic (n - 1) : ℝ) - (Real.log n + Real.eulerMascheroniConstant - 1 / (2 * n) -
      ∑ s ∈ Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s) / (n : ℝ) ^ (2 * s)) =
      -∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) *
        (t ^ 1 * (DLMF.Gamma.binetBeta t / t - DLMF.Gamma.binetPoly (m - 1) t)) := by
  have hd := Gamma.Real.digamma_nat_add_one (n - 1)
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hn] at hd
  have hs : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h := DLMF.Gamma.digamma_sub_stirling_eq_integral (m - 1)
    (z := (n : ℝ)) (by exact_mod_cast (by omega : 0 < n))
  rw [hd, ← hs] at h
  simp_rw [div_mul_eq_div_div] at h ⊢
  linarith

/-- Later inverse-power scales are bounded by earlier ones on the positive integers. -/
private theorem invScale_isBigO_of_le {N M : ℕ} (hNM : N ≤ M) :
    DLMF.AsymptoticApproximations.Real.invPowScale M =O[atTop]
        DLMF.AsymptoticApproximations.Real.invPowScale N := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [DLMF.AsymptoticApproximations.Real.invPowScale, Real.norm_eq_abs, abs_inv, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), one_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn' hNM)

/-- Pairing consecutive Bernoulli coefficients recovers the customary harmonic
polynomial with only even powers after the first term. -/
private theorem sum_harmonicCoeff_even (m n : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ range (2 * m), DLMF.AsymptoticApproximations.Real.invPowScale s n *
        harmonicAsymptoticCoeff s =
      -1 / (2 * n) - ∑ k ∈ Ico 1 m, (bernoulli (2 * k) : ℝ) / (2 * k) /
        (n : ℝ) ^ (2 * k) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [DLMF.AsymptoticApproximations.Real.invPowScale, harmonicAsymptoticCoeff, sum_range_succ]
    ring
  | succ m hm ih =>
    have hodd : (bernoulli (2 * m + 1) : ℝ) = 0 := by
      rw [bernoulli_eq_zero_of_odd ⟨m, by omega⟩ (by omega)]
      simp
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_Ico_succ_top (by omega : 1 ≤ m)]
    simp only [DLMF.AsymptoticApproximations.Real.invPowScale, harmonicAsymptoticCoeff, show 2 *
        m ≠ 0 by omega,
      show 2 * m ≠ 1 by omega, show 2 * m + 1 ≠ 0 by omega,
      show 2 * m + 1 ≠ 1 by omega, ite_false, hodd, neg_zero, zero_div, mul_zero, add_zero]
    push_cast
    ring

/-- DLMF §2.10(i) (remainder of 2.10.8): after the terms `s < m` of `∑ B_{2s}/(2s) n^{-2s}`
(`m ≥ 1`), the remainder is bounded in absolute value by the first neglected term
`-B_{2m}/(2m) n^{-2m}` and has the same sign, for every `n ≥ 1`. -/
@[dlmf 2.10.i]
theorem harmonic_remainder_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let R := (harmonic (n - 1) : ℝ) - (Real.log n + Real.eulerMascheroniConstant - 1 / (2 * n) -
      ∑ s ∈ Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s) / (n : ℝ) ^ (2 * s))
    let T := -(bernoulli (2 * m) : ℝ) / (2 * m) / (n : ℝ) ^ (2 * m)
    0 ≤ R * T ∧ |R| ≤ |T| := by
  dsimp only
  let R := (harmonic (n - 1) : ℝ) - (Real.log n + Real.eulerMascheroniConstant - 1 / (2 * n) -
    ∑ s ∈ Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s) / (n : ℝ) ^ (2 * s))
  let A := 2 * DLMF.Gamma.binetRemConst (m - 1) *
    ((2 * m - 1).factorial / (n : ℝ) ^ (2 * m))
  have hA : 0 ≤ A := by
    have hS : 0 ≤ DLMF.Gamma.binetRemConst (m - 1) := tsum_nonneg fun k => by positivity
    dsimp [A]
    positivity
  have hR := harmonic_remainder_eq_integral m n hn
  have hb := DLMF.Gamma.abs_integral_exp_mul_pow_mul_rem_le
    (z := (n : ℝ)) (by exact_mod_cast (by omega : 0 < n)) (m - 1) 1
  rw [← abs_neg, ← hR] at hb
  have hm1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have hm2 : 2 * (m - 1) + 1 + 1 = 2 * m := by omega
  rw [hm2, hm1] at hb
  have hsign : 0 ≤ (-1 : ℝ) ^ m * R := by
    have hp : (-1 : ℝ) ^ m = -((-1) ^ (m - 1)) := by
      calc (-1 : ℝ) ^ m = (-1) ^ ((m - 1) + 1) := by congr 1; omega
        _ = -((-1) ^ (m - 1)) := by rw [pow_succ]; ring
    dsimp only [R]
    rw [hp, hR, neg_mul_neg, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := DLMF.Gamma.binetBeta_div_sub_binetPoly_sign (m - 1) ht
    convert mul_nonneg (mul_nonneg (Real.exp_pos (-(n : ℝ) * t)).le ht.le) h using 1
    simp only [pow_one]
    ring
  have hS := (DLMF.Gamma.hasSum_recip_two_pi_pow (k := m) (by omega)).tsum_eq
  have he : DLMF.Gamma.binetRemConst (m - 1) =
      (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) / (2 * (2 * m).factorial) := by
    unfold DLMF.Gamma.binetRemConst
    simpa only [show 2 * (m - 1) + 2 = 2 * m by omega] using hS
  have hT : -(bernoulli (2 * m) : ℝ) / (2 * m) / (n : ℝ) ^ (2 * m) = (-1 : ℝ) ^ m * A := by
    dsimp [A]
    rw [he, (DLMF.Gamma.factorial_two_mul_sub m hm).2, pow_succ]
    have hp : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hf : ((2 * m - 1).factorial : ℝ) ≠ 0 := by positivity
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
    simp only [sq, hp, mul_one]
  rw [hT]
  constructor
  · change 0 ≤ R * ((-1 : ℝ) ^ m * A)
    nlinarith [mul_nonneg hsign hA]
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hA]
    exact hb

/-- DLMF 2.10.8: as `n → ∞`,
`∑_{j=1}^{n-1} 1/j ∼ ln n + γ - 1/(2n) - ∑_{s ≥ 1} B_{2s}/(2s) n^{-2s}`. -/
@[dlmf 2.10.E8]
theorem harmonic_asymptotic :
    HasAsymptoticExpansion atTop DLMF.AsymptoticApproximations.Real.invPowScale
        harmonicAsymptoticCoeff
      (fun n : ℕ => (harmonic (n - 1) : ℝ) - Real.log n - Real.eulerMascheroniConstant) := by
  have hR (m : ℕ) (hm : 1 ≤ m) :
      (fun n : ℕ => (harmonic (n - 1) : ℝ) - Real.log n - Real.eulerMascheroniConstant -
        ∑ s ∈ range (2 * m), DLMF.AsymptoticApproximations.Real.invPowScale s n *
            harmonicAsymptoticCoeff s) =O[atTop]
        DLMF.AsymptoticApproximations.Real.invPowScale (2 * m) := by
    refine IsBigO.of_bound |(bernoulli (2 * m) : ℝ) / (2 * m)| ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hb := (harmonic_remainder_bound hm hn).2
    calc _ = |(harmonic (n - 1) : ℝ) - (Real.log n + Real.eulerMascheroniConstant -
          1 / (2 * n) - ∑ k ∈ Ico 1 m, (bernoulli (2 * k) : ℝ) / (2 * k) /
            (n : ℝ) ^ (2 * k))| := by
          rw [sum_harmonicCoeff_even m n hm, Real.norm_eq_abs]
          congr 1
          ring
      _ ≤ |-(bernoulli (2 * m) : ℝ) / (2 * m) / (n : ℝ) ^ (2 * m)| := hb
      _ = _ := by
          simp only [DLMF.AsymptoticApproximations.Real.invPowScale, Real.norm_eq_abs,
              abs_inv, abs_pow,
            abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          ring
  intro N
  let M := 2 * (N + 1)
  have hNM : N ≤ M := by dsimp [M]; omega
  have hr := (hR (N + 1) (by omega)).trans (invScale_isBigO_of_le hNM)
  have htail : (fun n => ∑ s ∈ Ico N M, DLMF.AsymptoticApproximations.Real.invPowScale s n *
      harmonicAsymptoticCoeff s) =O[atTop]
      DLMF.AsymptoticApproximations.Real.invPowScale N := by
    have h := IsBigO.sum (s := Ico N M)
        (A := fun s n => DLMF.AsymptoticApproximations.Real.invPowScale s n *
            harmonicAsymptoticCoeff s)
      fun s hs => ((invScale_isBigO_of_le (mem_Ico.mp hs).1).const_mul_left
        (harmonicAsymptoticCoeff s)).congr_left (fun n => mul_comm _ _)
    exact h.congr_left fun n => by simp only [Finset.sum_apply]
  simp only [smul_eq_mul]
  refine (hr.add htail).congr_left fun n => ?_
  have hsum := sum_range_add_sum_Ico
      (fun s => DLMF.AsymptoticApproximations.Real.invPowScale s n * harmonicAsymptoticCoeff s) hNM
  dsimp only [M] at hsum ⊢
  rw [← hsum]
  ring

/-! ### §2.10(ii) Summation by parts -/

/-- DLMF 2.10.9–2.10.10 (summation by parts): with `U_j = u_1 + ⋯ + u_j`,
`∑_{j=1}^{n-1} u_j v_j = U_{n-1} v_n + ∑_{j=1}^{n-1} U_j (v_j - v_{j+1})` for `n ≥ 1`. -/
@[dlmf 2.10.E9, dlmf 2.10.E10]
theorem sum_by_parts (u v : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Ico 1 n, u j * v j = partialSumFrom u (n - 1) * v n +
      ∑ j ∈ Ico 1 n, partialSumFrom u j * (v j - v (j + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  clear hn
  induction k with
  | zero => simp [partialSumFrom]
  | succ k ih =>
    simp only [Finset.sum_Ico_succ_top (show 1 ≤ k + 1 by omega)]
    rw [ih]
    have hU : partialSumFrom u (k + 1) = partialSumFrom u k + u (k + 1) := by
      simp only [partialSumFrom]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_add_one_right_eq_Icc]
    rw [hU]
    ring

/-- DLMF 2.10.12: `|S(α, β, n)| ≤ ∑_{j=1}^{n-1} j^α`. -/
@[dlmf 2.10.E12]
theorem norm_oscillatorySum_le (α β : ℝ) (n : ℕ) :
    ‖oscillatorySum α β n‖ ≤ ∑ j ∈ Ico 1 n, (j : ℝ) ^ α := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [show Complex.I * j * β = ((j * β : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- DLMF 2.10.12 (orders): `∑_{j=1}^{n-1} j^α = O(1)`, `O(ln n)` or `O(n^{α+1})` according as
`α < -1`, `α = -1` or `α > -1`; hence the same bounds for `S(α, β, n)`. -/
@[dlmf 2.10.E12]
theorem oscillatorySum_isBigO_trivial (β : ℝ) :
    (∀ α < -1, (fun n => oscillatorySum α β n) =O[atTop] fun _ => (1 : ℝ)) ∧
      ((fun n => oscillatorySum (-1) β n) =O[atTop] fun n => Real.log n) ∧
      ∀ α > -1, (fun n => oscillatorySum α β n) =O[atTop] fun n => (n : ℝ) ^ (α + 1) := by
  have hb (α : ℝ) : (fun n => oscillatorySum α β n) =O[atTop]
      fun n => ∑ j ∈ Ico 1 n, (j : ℝ) ^ α := IsBigO.of_norm_le (norm_oscillatorySum_le α β)
  exact ⟨fun α hα => (hb α).trans (Real.sum_Ico_rpow_isBigO_one hα),
    (hb (-1)).trans Real.sum_Ico_rpow_neg_one_isBigO_log,
    fun α hα => (hb α).trans (Real.sum_Ico_rpow_isBigO hα)⟩

/-- DLMF 2.10.13: with `u_j = e^{ijβ}` and `e^{iβ} ≠ 1`,
`U_j = e^{iβ}(e^{ijβ} - 1)/(e^{iβ} - 1)`. -/
@[dlmf 2.10.E13]
theorem partialSumFrom_exp {β : ℝ} (hβ : Complex.exp (Complex.I * β) ≠ 1) (j : ℕ) :
    partialSumFrom (fun i => Complex.exp (Complex.I * i * β)) j =
      Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * j * β) - 1) /
        (Complex.exp (Complex.I * β) - 1) := by
  have hz : Complex.exp (Complex.I * β) - 1 ≠ 0 := sub_ne_zero.2 hβ
  have hpow : ∀ i : ℕ, Complex.exp (Complex.I * i * β) = Complex.exp (Complex.I * β) ^ i :=
    fun i => by rw [← Complex.exp_nat_mul]; ring_nf
  rw [eq_div_iff hz]
  induction j with
  | zero => simp [partialSumFrom]
  | succ j ih =>
    simp only [partialSumFrom] at ih ⊢
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, add_mul, ih]
    simp only [hpow]
    ring

/-- DLMF 2.10.14: for `e^{iβ} ≠ 1` and `n ≥ 1`,
`S(α, β, n) = e^{iβ}/(e^{iβ} - 1) (e^{i(n-1)β} n^α - 1 + ∑_{j=1}^{n-1} e^{ijβ}(j^α - (j+1)^α))`. -/
@[dlmf 2.10.E14]
theorem oscillatorySum_eq {α β : ℝ} (hβ : Complex.exp (Complex.I * β) ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    oscillatorySum α β n = Complex.exp (Complex.I * β) / (Complex.exp (Complex.I * β) - 1) *
      (Complex.exp (Complex.I * (n - 1 : ℕ) * β) * ((n : ℝ) ^ α : ℝ) - 1 +
        ∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) *
          (((j : ℝ) ^ α : ℝ) - (((j + 1 : ℕ) : ℝ) ^ α : ℝ))) := by
  have hz : Complex.exp (Complex.I * β) - 1 ≠ 0 := sub_ne_zero.2 hβ
  set v : ℕ → ℂ := fun j => (((j : ℝ) ^ α : ℝ) : ℂ)
  rw [oscillatorySum, sum_by_parts (fun i => Complex.exp (Complex.I * i * β)) v hn]
  simp only [partialSumFrom_exp hβ]
  have hv1 : v 1 = 1 := by simp [v]
  have htel : ∑ j ∈ Ico 1 n, (v j - v (j + 1)) = v 1 - v n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring
  have hsplit : ∑ j ∈ Ico 1 n, Complex.exp (Complex.I * β) *
        (Complex.exp (Complex.I * j * β) - 1) / (Complex.exp (Complex.I * β) - 1) *
        (v j - v (j + 1)) =
      Complex.exp (Complex.I * β) / (Complex.exp (Complex.I * β) - 1) *
        (∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) * (v j - v (j + 1)) -
          ∑ j ∈ Ico 1 n, (v j - v (j + 1))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, htel, hv1]
  simp only [v]
  ring

/-- On a positive unit interval starting at `a ≥ 1`, any real power is bounded
by its value at `a` times a constant depending only on the exponent. -/
private lemma rpow_le_mul_on_unit_interval (p : ℝ) {a u : ℝ} (ha : 1 ≤ a)
    (hu : u ∈ Icc a (a + 1)) : u ^ p ≤ 2 ^ |p| * a ^ p := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h2 : 1 ≤ (2 : ℝ) ^ |p| := Real.one_le_rpow (by norm_num) (abs_nonneg p)
  rcases le_total p 0 with hp | hp
  · exact (Real.rpow_le_rpow_of_nonpos ha0 hu.1 hp).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ha0.le _) h2)
  · calc u ^ p ≤ (2 * a) ^ p :=
          Real.rpow_le_rpow (ha0.le.trans hu.1) (by linarith [hu.2]) hp
      _ = 2 ^ |p| * a ^ p := by rw [Real.mul_rpow (by norm_num) ha0.le, abs_of_nonneg hp]

/-- DLMF 2.10.15: for every real `α` there is `C` with
`|j^α - (j+1)^α + α j^{α-1}| ≤ C |α(α-1)| j^{α-2}` for all integers `j ≥ 1`. -/
@[dlmf 2.10.E15]
theorem rpow_sub_rpow_succ (α : ℝ) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      |(j : ℝ) ^ α - ((j : ℝ) + 1) ^ α + α * (j : ℝ) ^ (α - 1)| ≤
        C * |α * (α - 1)| * (j : ℝ) ^ (α - 2) := by
  refine ⟨2 ^ |α - 2|, fun j hj => ?_⟩
  let a : ℝ := j
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast hj
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let B := 2 ^ |α - 2| * |α * (α - 1)| * a ^ (α - 2)
  have hB : 0 ≤ B := by positivity
  have hD (t : ℝ) (ht : t ∈ Icc a (a + 1)) :
      HasDerivAt (fun u : ℝ => α * u ^ (α - 1))
        (α * (α - 1) * t ^ (α - 2)) t := by
    apply ((Real.hasDerivAt_rpow_const (p := α - 1)
      (Or.inl (ha0.trans_le ht.1).ne')).const_mul α).congr_deriv
    rw [show α - 1 - 1 = α - 2 by ring]
    ring
  have hDb (t : ℝ) (ht : t ∈ Ico a (a + 1)) :
      ‖α * (α - 1) * t ^ (α - 2)‖ ≤ B := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
    simpa [B, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (rpow_le_mul_on_unit_interval (α - 2) ha
        (Ico_subset_Icc_self ht)) (abs_nonneg (α * (α - 1)))
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hD t ht).hasDerivWithinAt) hDb
  have hE (t : ℝ) (ht : t ∈ Icc a (a + 1)) :
      HasDerivAt (fun u : ℝ => u ^ α - u * (α * a ^ (α - 1)))
        (α * t ^ (α - 1) - α * a ^ (α - 1)) t := by
    exact (Real.hasDerivAt_rpow_const (Or.inl (ha0.trans_le ht.1).ne')).sub
      (hasDerivAt_mul_const _)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hE t ht).hasDerivWithinAt)
    (fun t ht => (hdiff t (Ico_subset_Icc_self ht)).trans
      (mul_le_of_le_one_right hB (by linarith [ht.2]))) (a + 1) (by constructor <;> linarith)
  have he : a ^ α - (a + 1) ^ α + α * a ^ (α - 1) =
      -(((a + 1) ^ α - (a + 1) * (α * a ^ (α - 1))) -
        (a ^ α - a * (α * a ^ (α - 1)))) := by ring
  rw [show (j : ℝ) = a from rfl, he, abs_neg, ← Real.norm_eq_abs]
  simpa only [add_sub_cancel_left, mul_one] using hb

/-- The sum of the Taylor errors of the power weight has the next-order power bound. -/
private lemma oscillatorySum_remainder_isBigO (α β : ℝ) :
    (fun n : ℕ => ∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) *
      (((j : ℝ) ^ α - ((j : ℝ) + 1) ^ α + α * (j : ℝ) ^ (α - 1) : ℝ) : ℂ))
      =O[atTop] fun n => (n : ℝ) ^ (α - 1) + 1 := by
  by_cases hα : α = 1
  · subst α
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    have hz (j : ℕ) : (j : ℝ) - ((j : ℝ) + 1) + 1 = 0 := by ring
    simp only [hz, Complex.ofReal_zero, mul_zero, sum_const_zero]
    exact isBigO_zero _ _
  obtain ⟨C, hC⟩ := rpow_sub_rpow_succ α
  have hb : (fun n : ℕ => ∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) *
      (((j : ℝ) ^ α - ((j : ℝ) + 1) ^ α + α * (j : ℝ) ^ (α - 1) : ℝ) : ℂ))
      =O[atTop] fun n => ∑ j ∈ Ico 1 n, (j : ℝ) ^ (α - 2) := by
    refine IsBigO.of_bound (C * |α * (α - 1)|) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have he : (Complex.I * j * β).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
    rw [he, Real.exp_zero, one_mul]
    exact hC j (mem_Ico.mp hj).1
  have hsum := Real.sum_Ico_rpow_isBigO_add_one (p := α - 2) (by intro h; apply hα; linarith)
  simpa only [show α - 2 + 1 = α - 1 by ring] using hb.trans hsum

/-- DLMF 2.10.16: for `e^{iβ} ≠ 1`, as `n → ∞`,
`S(α, β, n) = e^{iβ}/(e^{iβ} - 1)(e^{i(n-1)β} n^α - α S(α-1, β, n) + O(n^{α-1}) + O(1))`. -/
@[dlmf 2.10.E16]
theorem oscillatorySum_recursive {α β : ℝ} (hβ : Complex.exp (Complex.I * β) ≠ 1) :
    (fun n : ℕ => oscillatorySum α β n -
        Complex.exp (Complex.I * β) / (Complex.exp (Complex.I * β) - 1) *
          (Complex.exp (Complex.I * (n - 1 : ℕ) * β) * ((n : ℝ) ^ α : ℝ) -
            α * oscillatorySum (α - 1) β n)) =O[atTop]
      fun n => (n : ℝ) ^ (α - 1) + 1 := by
  let E := fun n : ℕ => ∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) *
    (((j : ℝ) ^ α - ((j : ℝ) + 1) ^ α + α * (j : ℝ) ^ (α - 1) : ℝ) : ℂ)
  have he (n : ℕ) : E n = (∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) *
      (((j : ℝ) ^ α : ℝ) - (((j + 1 : ℕ) : ℝ) ^ α : ℝ))) +
        α * oscillatorySum (α - 1) β n := by
    simp only [E, oscillatorySum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h1 : (fun _ : ℕ => (1 : ℂ)) =O[atTop] fun n => (n : ℝ) ^ (α - 1) + 1 :=
    IsBigO.of_norm_le fun n => by
      rw [norm_one]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (α - 1)]
  refine (((oscillatorySum_remainder_isBigO α β).sub h1).const_mul_left
    (Complex.exp (Complex.I * β) / (Complex.exp (Complex.I * β) - 1))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hEn := he n
  dsimp only [E] at hEn
  rw [oscillatorySum_eq hβ hn, hEn]
  ring

/-- DLMF 2.10.17: for `e^{iβ} ≠ 1`, `S(α, β, n) = O(n^α) + O(1)` as `n → ∞`. -/
@[dlmf 2.10.E17]
theorem oscillatorySum_isBigO {α β : ℝ} (hβ : Complex.exp (Complex.I * β) ≠ 1) :
    (fun n : ℕ => oscillatorySum α β n) =O[atTop] fun n => (n : ℝ) ^ α + 1 := by
  have hvar (n : ℕ) (hn : 1 ≤ n) :
      ∑ j ∈ Ico 1 n, |(j : ℝ) ^ α - ((j + 1 : ℕ) : ℝ) ^ α| ≤ (n : ℝ) ^ α + 1 := by
    have ht := Finset.sum_Ico_sub (fun j : ℕ => (j : ℝ) ^ α) hn
    simp only [Nat.cast_one, Real.one_rpow] at ht
    rcases le_total 0 α with hα | hα
    · have he : ∑ j ∈ Ico 1 n, |(j : ℝ) ^ α - ((j + 1 : ℕ) : ℝ) ^ α| =
          (n : ℝ) ^ α - 1 := by
        rw [← ht]
        refine sum_congr rfl fun j hj => ?_
        rw [abs_sub_comm, abs_of_nonneg]
        exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) (by norm_cast; omega) hα)
      rw [he]
      linarith
    · have he : ∑ j ∈ Ico 1 n, |(j : ℝ) ^ α - ((j + 1 : ℕ) : ℝ) ^ α| =
          1 - (n : ℝ) ^ α := by
        rw [← neg_sub ((n : ℝ) ^ α) 1, ← ht, ← Finset.sum_neg_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [abs_of_nonneg, neg_sub]
        exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (mem_Ico.mp hj).1)
          (by norm_cast; omega) hα)
      rw [he]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) α]
  let K := ‖Complex.exp (Complex.I * β) / (Complex.exp (Complex.I * β) - 1)‖
  refine IsBigO.of_bound (2 * K) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) α
  have he (j : ℕ) : ‖Complex.exp (Complex.I * j * β)‖ = 1 := by
    rw [show Complex.I * j * β = ((j * β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [oscillatorySum_eq hβ hn, norm_mul, Real.norm_of_nonneg (by positivity)]
  have hs : ‖∑ j ∈ Ico 1 n, Complex.exp (Complex.I * j * β) *
      (((j : ℝ) ^ α : ℝ) - (((j + 1 : ℕ) : ℝ) ^ α : ℝ))‖ ≤ (n : ℝ) ^ α + 1 := by
    refine (norm_sum_le _ _).trans ((le_of_eq (sum_congr rfl fun j _ => ?_)).trans (hvar n hn))
    rw [norm_mul, he, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hfirst : ‖Complex.exp (Complex.I * (n - 1 : ℕ) * β) * ((n : ℝ) ^ α : ℝ) - 1‖ ≤
      (n : ℝ) ^ α + 1 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, he, Complex.norm_real, Real.norm_of_nonneg hn0, norm_one, one_mul]
  have hb := (norm_add_le _ _).trans (add_le_add hfirst hs)
  calc _ ≤ K * (((n : ℝ) ^ α + 1) + ((n : ℝ) ^ α + 1)) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = 2 * K * ((n : ℝ) ^ α + 1) := by ring

/-- DLMF 2.10.18: for `e^{iβ} ≠ 1`, as `n → ∞`,
`S(α, β, n) = e^{inβ}/(e^{iβ} - 1) n^α + O(n^{α-1}) + O(1)`. -/
@[dlmf 2.10.E18]
theorem oscillatorySum_asymptotic {α β : ℝ} (hβ : Complex.exp (Complex.I * β) ≠ 1) :
    (fun n : ℕ => oscillatorySum α β n -
        Complex.exp (Complex.I * n * β) / (Complex.exp (Complex.I * β) - 1) *
          ((n : ℝ) ^ α : ℝ)) =O[atTop] fun n => (n : ℝ) ^ (α - 1) + 1 := by
  have hprev := (oscillatorySum_isBigO (α := α - 1) hβ).const_mul_left
    ((Complex.exp (Complex.I * β) / (Complex.exp (Complex.I * β) - 1)) * α)
  have hrec := (oscillatorySum_recursive (α := α) hβ).sub hprev
  refine hrec.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have he : Complex.exp (Complex.I * (n - 1 : ℕ) * β) * Complex.exp (Complex.I * β) =
      Complex.exp (Complex.I * n * β) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [← he]
  ring

end DLMF.AsymptoticApproximations
