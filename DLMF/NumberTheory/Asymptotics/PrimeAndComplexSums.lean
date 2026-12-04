/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.NumberTheory.Chebyshev.Mertens
import TauCeti.NumberTheory.AbelSummation

public import DLMF.NumberTheory.Asymptotics.DivisorSums
public import DLMF.NumberTheory.Basic.Functions
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import DLMF.NumberTheory.Asymptotics.MoebiusSums
import DLMFMathlib.NumberTheory.PrimeNumberTheorem
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Asymptotic formulas for arithmetic and prime sums (DLMF §27.11)

The asymptotic formulas of DLMF §27.11 for divisor and totient sums, sums of `σ_α`, sums over
primes (also in arithmetic progressions) and sums of the Möbius function. The conventions for
partial sums and error terms are described in `DLMF.NumberTheory.Asymptotics`.

## Main results

* `sum_sigma_zero_asymptotic`, `sum_sigma_zero_huxley`, `sum_sigma_zero_div_asymptotic`:
  Dirichlet's divisor sum DLMF 27.11.2 with Huxley's bound on its error term, and DLMF 27.11.3.
* `sum_sigma_one_asymptotic`, `sum_sigmaCpow_asymptotic`: the sums of `σ₁` and `σ_α`
  (DLMF 27.11.4 and 27.11.5).
* `sum_totient_asymptotic`, `sum_totient_div_asymptotic`: DLMF 27.11.6 and 27.11.7.
* `sum_prime_inv_asymptotic`, `sum_prime_inv_ap_asymptotic`: Mertens' sum of `1/p`, also over an
  arithmetic progression (DLMF 27.11.8 and 27.11.9).
* `sum_log_prime_div_ap_asymptotic`: the sum of `(ln p)/p` over an arithmetic progression
  (DLMF 27.11.11); DLMF 27.11.10 is `Chebyshev.isBigO_sum_primesLE_log_div_sub_log` (pointer in
  `DLMF.NumberTheory.MathlibCoverage`).
* `infinite_primes_mod`: Dirichlet's theorem on primes in arithmetic progressions.
* `sum_moebius_isBigO`, `tendsto_sum_moebius_div`, `tendsto_sum_moebius_div_self`,
  `tendsto_sum_moebius_log_div`: the Möbius sums DLMF 27.11.12–27.11.15.
* `primeCounting_ap_isEquivalent`: the prime number theorem for arithmetic progressions.


## Upstream results

Mertens' theorems DLMF 27.11.8 and 27.11.10 are Tau Ceti's
`Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le` (Mertens' second theorem with an
explicit bound for `x ≥ 2`) and `Chebyshev.isBigO_sum_primesLE_log_div_sub_log` (Mertens' first
theorem), from `TauCeti.NumberTheory.Chebyshev.Mertens`.

DLMF 27.11.11 is proved by the classical argument with Dirichlet characters: for a nonprincipal
character `χ`, `log = Λ * 1` gives `∑_{n ≤ x} χ(n) log n / n = L(1, χ) ∑_{d ≤ x} χ(d)Λ(d)/d + O(1)`,
and the left side is bounded, so Mathlib's `DirichletCharacter.LFunction_apply_one_ne_zero` bounds
`∑_{d ≤ x} χ(d)Λ(d)/d`; here `L(1, χ)` is identified with the ordered sum `∑ χ(n)/n` by Abel
summation and Tannery's theorem. The principal character contributes Tau Ceti's Mertens estimate,
and orthogonality (`DirichletCharacter.sum_char_inv_mul_char_eq`) isolates the residue class.
DLMF 27.11.9 follows from 27.11.11 by Tau Ceti's partial summation
`TauCeti.exists_abs_sum_Icc_div_log_sub_log_log_sub_le`.

-/

public noncomputable section

open Finset Filter Asymptotics ArithmeticFunction

open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius Real

namespace DLMF.NumberTheory

section Helpers
open scoped ArithmeticFunction.zeta

/-- Mean-value bounds for `t ↦ t^(α+1)`: `p u^α (v-u) ≤ v^p - u^p ≤ p v^α (v-u)`. -/
private lemma rpow_add_one_sub_rpow_add_one_bounds {α : ℝ} (hα : 0 < α) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) :
    (α + 1) * u ^ α * (v - u) ≤ v ^ (α + 1) - u ^ (α + 1) ∧
      v ^ (α + 1) - u ^ (α + 1) ≤ (α + 1) * v ^ α * (v - u) := by
  have hp : 1 ≤ α + 1 := by linarith
  constructor
  · rcases eq_or_lt_of_le hu with rfl | hu0
    · rw [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith)]
      have : 0 ≤ v ^ (α + 1) := Real.rpow_nonneg (by linarith) _
      simpa using this
    · have hb := one_add_mul_self_le_rpow_one_add (s := v / u - 1) (by
        have : 0 ≤ v / u := div_nonneg (by linarith) hu0.le
        linarith) hp
      rw [add_sub_cancel] at hb
      have hvu : v = u * (v / u) := by field_simp
      have h1 : v ^ (α + 1) = u ^ (α + 1) * (v / u) ^ (α + 1) := by
        conv_lhs => rw [hvu]
        exact Real.mul_rpow hu0.le (div_nonneg (by linarith) hu0.le)
      have h2 : u ^ (α + 1) = u ^ α * u := by rw [Real.rpow_add hu0, Real.rpow_one]
      have hup : 0 ≤ u ^ (α + 1) := Real.rpow_nonneg hu0.le _
      have h3 : u ^ (α + 1) * (1 + (α + 1) * (v / u - 1)) =
          u ^ (α + 1) + (α + 1) * u ^ α * (v - u) := by
        rw [h2]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hb hup]
  · have hv0 : 0 < v ∨ v = 0 := by
      rcases eq_or_lt_of_le (hu.trans huv) with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    rcases hv0 with hv0 | hv0
    · have hb := one_add_mul_self_le_rpow_one_add (s := u / v - 1) (by
        have : 0 ≤ u / v := div_nonneg hu hv0.le
        linarith) hp
      rw [add_sub_cancel] at hb
      have huv' : u = v * (u / v) := by field_simp
      have h1 : u ^ (α + 1) = v ^ (α + 1) * (u / v) ^ (α + 1) := by
        conv_lhs => rw [huv']
        exact Real.mul_rpow hv0.le (div_nonneg hu hv0.le)
      have h2 : v ^ (α + 1) = v ^ α * v := by rw [Real.rpow_add hv0, Real.rpow_one]
      have hvp : 0 ≤ v ^ (α + 1) := Real.rpow_nonneg hv0.le _
      have h3 : v ^ (α + 1) * (1 + (α + 1) * (u / v - 1)) =
          v ^ (α + 1) - (α + 1) * v ^ α * (v - u) := by
        rw [h2]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hb hvp]
    · have : u = 0 := le_antisymm (hv0 ▸ huv) hu
      subst this; subst hv0; simp

/-- `M^p/p ≤ ∑_{m ≤ M} m^α ≤ M^p/p + M^α`, `p = α + 1`. -/
private lemma sum_Ioc_rpow_bounds {α : ℝ} (hα : 0 < α) (M : ℕ) :
    (M : ℝ) ^ (α + 1) / (α + 1) ≤ ∑ m ∈ Ioc 0 M, (m : ℝ) ^ α ∧
      ∑ m ∈ Ioc 0 M, (m : ℝ) ^ α ≤ (M : ℝ) ^ (α + 1) / (α + 1) + (M : ℝ) ^ α := by
  have hp : 0 < α + 1 := by linarith
  induction M with
  | zero =>
    simp [Real.zero_rpow hα.ne', Real.zero_rpow hp.ne']
  | succ M ih =>
    rw [sum_Ioc_succ_top (by omega)]
    obtain ⟨h1, h2⟩ := rpow_add_one_sub_rpow_add_one_bounds hα (u := M) (v := (M + 1 : ℕ))
        (by positivity)
      (by push_cast; linarith)
    have hd : ((M + 1 : ℕ) : ℝ) - M = 1 := by push_cast; ring
    rw [hd, mul_one] at h1 h2
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · rw [div_le_iff₀ hp] at ih1 ⊢
      nlinarith
    · have : (M : ℝ) ^ (α + 1) / (α + 1) + (M : ℝ) ^ α ≤ ((M + 1 : ℕ) : ℝ) ^ (α + 1) / (α + 1) := by
        rw [div_add' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]; linarith
      linarith

/-- Integral comparison: `∑_{i < M} f(N + i + 1) ≤ N^{-a}/a` for `f(t) = (t^{a+1})⁻¹`, `a > 0`. -/
private lemma sum_range_inv_rpow_add_one_le {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ i ∈ range M, (((N + (i + 1 : ℕ) : ℝ)) ^ (a + 1))⁻¹ ≤ (N : ℝ) ^ (-a) / a := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-(a + 1))) (Set.Icc (N : ℝ) (N + M)) := by
    intro s hs t ht hst
    have hs0 : 0 < s := by linarith [hs.1]
    exact Real.rpow_le_rpow_of_nonpos hs0 hst (by linarith)
  have h := hanti.sum_le_integral
  have hint : ∫ t in (N : ℝ)..(N + M), t ^ (-(a + 1)) =
      (((N : ℝ) + M) ^ (-a) - (N : ℝ) ^ (-a)) / (-a) := by
    rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
    · congr 1 <;> ring_nf
    · rw [Set.uIcc_of_le (by linarith)]
      intro h0; linarith [h0.1]
  rw [hint] at h
  calc ∑ i ∈ range M, (((N + (i + 1 : ℕ) : ℝ)) ^ (a + 1))⁻¹
      = ∑ i ∈ range M, ((N : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-(a + 1)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Real.rpow_neg (by positivity)]
    _ ≤ _ := h
    _ ≤ (N : ℝ) ^ (-a) / a := by
        rw [div_neg, ← neg_div, neg_sub]
        have : 0 ≤ ((N : ℝ) + M) ^ (-a) := Real.rpow_nonneg (by positivity) _
        gcongr
        linarith

/-- `∑_{d ≤ N} d^{-a} ≤ 1 + (N^{1-a} - 1)/(1 - a)` for `a > 0`, `a ≠ 1`, `N ≥ 1`. -/
private lemma sum_Ioc_inv_rpow_le {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ a)⁻¹ ≤ 1 + ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-a)) (Set.Icc (1 : ℝ) (1 + M)) := by
    intro s hs t ht hst
    have hs0 : 0 < s := by linarith [hs.1]
    exact Real.rpow_le_rpow_of_nonpos hs0 hst (by linarith)
  have h := hanti.sum_le_integral
  have hint : ∫ t in (1 : ℝ)..(1 + M), t ^ (-a) =
      (((M + 1 : ℕ) : ℝ) ^ (1 - a) - 1) / (1 - a) := by
    rw [integral_rpow (Or.inr ⟨fun h ↦ ha1 (by linarith), ?_⟩)]
    · push_cast
      rw [Real.one_rpow, show -a + 1 = 1 - a by ring, add_comm (1 : ℝ)]
    · rw [Set.uIcc_of_le (by linarith)]
      intro h0; linarith [h0.1]
  rw [hint] at h
  have hsplit : ∑ d ∈ Ioc 0 (M + 1), ((d : ℝ) ^ a)⁻¹ =
      1 + ∑ i ∈ range M, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-a) := by
    have : Ioc 0 (M + 1) = insert 1 ((range M).map ⟨(· + 2), add_left_injective 2⟩) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · exact Or.inr ⟨d - 2, by omega, by omega⟩
      · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
    rw [this, sum_insert (by simp), sum_map]
    simp only [Nat.cast_one, Real.one_rpow, inv_one, Function.Embedding.coeFn_mk]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_neg (by positivity)]
    push_cast; ring_nf
  rw [hsplit]
  linarith

/-- `∑_{n ≤ N} σ_α(n) = ∑_{d ≤ N} ∑_{m ≤ N/d} m^α` (real `α > 0`). -/
private lemma sum_sum_divisors_rpow_eq (α : ℝ) (hα : 0 < α) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), (m : ℝ) ^ α := by
  let g : ArithmeticFunction ℝ := ⟨fun m ↦ (m : ℝ) ^ α, by simp [Real.zero_rpow hα.ne']⟩
  have h := sum_Ioc_mul_eq_sum_sum ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) g N
  have hI : Icc 1 N = Ioc 0 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  rw [hI]
  have hl : ∀ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α =
      (((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * g) n := by
    intro n _
    rw [coe_zeta_mul_apply]; rfl
  rw [sum_congr rfl hl, h]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (mem_Ioc.mp hd).1.ne'
  simp [natCoe_apply, zeta_apply, hd0, g]

/-- One term: `|S(⌊N/d⌋) - (N/d)^p/p| ≤ (N/d)^α`. -/
private lemma abs_sum_rpow_floor_div_sub_le {α : ℝ} (hα : 0 < α) {N d : ℕ} (hd : d ∈ Ioc 0 N) :
    |∑ m ∈ Ioc 0 (N / d), (m : ℝ) ^ α - (N : ℝ) ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (α + 1))⁻¹|
      ≤ (N : ℝ) ^ α * ((d : ℝ) ^ α)⁻¹ := by
  obtain ⟨hd0, hdN⟩ := mem_Ioc.mp hd
  have hp : 0 < α + 1 := by linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  set y : ℝ := (N : ℝ) / d
  obtain ⟨hM1, hM2⟩ := natCast_div_le_and_lt_add_one N d hd0
  set M := N / d
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hy1 : M ≤ y := hM1
  obtain ⟨s1, s2⟩ := sum_Ioc_rpow_bounds hα M
  obtain ⟨-, m2⟩ := rpow_add_one_sub_rpow_add_one_bounds hα hM0 hy1
  have hyM : y - M ≤ 1 := by linarith
  have hya : 0 ≤ y ^ α := Real.rpow_nonneg (by positivity) _
  have hMa : (M : ℝ) ^ α ≤ y ^ α := Real.rpow_le_rpow hM0 hy1 hα.le
  have hMp : (M : ℝ) ^ (α + 1) ≤ y ^ (α + 1) := Real.rpow_le_rpow hM0 hy1 hp.le
  have hyp : y ^ (α + 1) = (N : ℝ) ^ (α + 1) * ((d : ℝ) ^ (α + 1))⁻¹ := by
    rw [Real.div_rpow (by positivity) hdr.le, div_eq_mul_inv]
  have hyα : y ^ α = (N : ℝ) ^ α * ((d : ℝ) ^ α)⁻¹ := by
    rw [Real.div_rpow (by positivity) hdr.le, div_eq_mul_inv]
  rw [← hyα, mul_comm ((N : ℝ) ^ (α + 1) / (α + 1)), ← mul_div_assoc,
    mul_comm _ ((N : ℝ) ^ (α + 1)), ← hyp]
  have h3 : y ^ (α + 1) - (M : ℝ) ^ (α + 1) ≤ (α + 1) * y ^ α := by
    calc _ ≤ (α + 1) * y ^ α * (y - M) := m2
      _ ≤ (α + 1) * y ^ α * 1 := by gcongr
      _ = _ := by ring
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← sub_eq_neg_add, sub_le_iff_le_add]
    have : y ^ (α + 1) / (α + 1) ≤ (M : ℝ) ^ (α + 1) / (α + 1) + y ^ α := by
      rw [div_add' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]; linarith
    linarith
  · have : (M : ℝ) ^ (α + 1) / (α + 1) ≤ y ^ (α + 1) / (α + 1) := by gcongr
    linarith

/-- `Z = ∑ 1/d^p`. -/
@[expose]
noncomputable def realZetaSucc (α : ℝ) : ℝ := ∑' d : ℕ, ((d : ℝ) ^ (α + 1))⁻¹

/-- `0 ≤ Z - ∑_{d ≤ N} d^{-p} ≤ N^{-α}/α`. -/
private lemma realZetaSucc_sub_sum_bounds {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ realZetaSucc α - ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (α + 1))⁻¹ ∧
      realZetaSucc α - ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (α + 1))⁻¹ ≤ (N : ℝ) ^ (-α) / α := by
  have hs : Summable fun d : ℕ ↦ ((d : ℝ) ^ (α + 1))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hr : ∑ d ∈ range (N + 1), ((d : ℝ) ^ (α + 1))⁻¹ = ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (α + 1))⁻¹ := by
    rw [range_succ_eq_insert_Ioc, sum_insert (by simp)]
    simp [Real.zero_rpow (show α + 1 ≠ 0 by linarith)]
  rw [hr] at hsplit
  have he : realZetaSucc α - ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (α + 1))⁻¹ =
      ∑' i, (((i + (N + 1) : ℕ) : ℝ) ^ (α + 1))⁻¹ := by
    rw [realZetaSucc, ← hsplit, add_sub_cancel_left]
  rw [he]
  constructor
  · exact tsum_nonneg fun i ↦ by positivity
  · refine Real.tsum_le_of_sum_range_le (fun i ↦ by positivity) fun M ↦ ?_
    have := sum_range_inv_rpow_add_one_le hα hN M
    convert this using 3 with i
    push_cast; ring_nf

/-- 27.11.5 for integer `N`: `|∑_{n ≤ N} σ_α(n) - Z N^p/p| ≤ N/(pα) + N^α ∑_{d ≤ N} d^{-α}`. -/
private lemma abs_sum_sum_divisors_rpow_sub_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α - realZetaSucc α * (N : ℝ) ^ (α + 1) / (α + 1)| ≤
      N / ((α + 1) * α) + (N : ℝ) ^ α * ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ α)⁻¹ := by
  have hp : 0 < α + 1 := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_sum_divisors_rpow_eq α hα]
  set A := ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (α + 1))⁻¹
  have he : ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), (m : ℝ) ^ α - realZetaSucc α * (N : ℝ) ^ (α + 1) /
      (α + 1) = ∑ d ∈ Ioc 0 N, (∑ m ∈ Ioc 0 (N / d), (m : ℝ) ^ α -
        (N : ℝ) ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (α + 1))⁻¹) -
        (N : ℝ) ^ (α + 1) / (α + 1) * (realZetaSucc α - A) := by
    rw [sum_sub_distrib, ← mul_sum]; ring
  rw [he]
  have h1 : |∑ d ∈ Ioc 0 N, (∑ m ∈ Ioc 0 (N / d), (m : ℝ) ^ α -
      (N : ℝ) ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (α + 1))⁻¹)| ≤
      (N : ℝ) ^ α * ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ α)⁻¹ := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ abs_sum_rpow_floor_div_sub_le hα hd)
  obtain ⟨t0, t1⟩ := realZetaSucc_sub_sum_bounds hα hN
  have hNp : 0 ≤ (N : ℝ) ^ (α + 1) / (α + 1) := by positivity
  have hNN : (N : ℝ) ^ (α + 1) * (N : ℝ) ^ (-α) = N := by
    rw [← Real.rpow_add hN0]; simp
  have h2 : (N : ℝ) ^ (α + 1) / (α + 1) * (realZetaSucc α - A) ≤ N / ((α + 1) * α) := by
    calc _ ≤ (N : ℝ) ^ (α + 1) / (α + 1) * ((N : ℝ) ^ (-α) / α) :=
          mul_le_mul_of_nonneg_left t1 hNp
      _ = (N : ℝ) ^ (α + 1) * (N : ℝ) ^ (-α) / ((α + 1) * α) := by field_simp
      _ = _ := by rw [hNN]
  have h3 : 0 ≤ (N : ℝ) ^ (α + 1) / (α + 1) * (realZetaSucc α - A) := mul_nonneg hNp t0
  calc _ ≤ |∑ d ∈ Ioc 0 N, (∑ m ∈ Ioc 0 (N / d), (m : ℝ) ^ α -
        (N : ℝ) ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (α + 1))⁻¹)| +
        |(N : ℝ) ^ (α + 1) / (α + 1) * (realZetaSucc α - A)| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h3]; linarith

/-- The integer bound of 27.11.5 is `O(N^β)`, `β = max(1, α)`. -/
private lemma exists_abs_sum_sum_divisors_rpow_sub_le {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α - realZetaSucc α *
          (N : ℝ) ^ (α + 1) / (α + 1)| ≤
        K * (N : ℝ) ^ max 1 α := by
  have hp : 0 < α + 1 := by linarith
  refine ⟨1 / ((α + 1) * α) + 1 + 1 / |1 - α|, by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hb := abs_sum_sum_divisors_rpow_sub_le hα hN
  have hs := sum_Ioc_inv_rpow_le hα hα1 hN
  have hNa : 0 ≤ (N : ℝ) ^ α := by positivity
  refine hb.trans ?_
  have hab : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  rcases lt_or_gt_of_ne hα1 with h | h
  · -- `α < 1`, `β = 1`
    rw [max_eq_left h.le, Real.rpow_one, abs_of_pos (by linarith)]
    have hNaN : (N : ℝ) ^ α ≤ N := by
      calc (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 h.le
        _ = N := Real.rpow_one _
    have hpow : (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) = N := by
      rw [← Real.rpow_add hN0]; simp
    have h1a : 0 < 1 - α := by linarith
    have hI : (N : ℝ) ^ α * (((N : ℝ) ^ (1 - α) - 1) / (1 - α)) ≤ N / (1 - α) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right h1a, mul_sub, hpow]
      linarith
    calc (N : ℝ) / ((α + 1) * α) + (N : ℝ) ^ α * ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ α)⁻¹
        ≤ N / ((α + 1) * α) + (N : ℝ) ^ α * (1 + ((N : ℝ) ^ (1 - α) - 1) / (1 - α)) := by
          gcongr
      _ = N / ((α + 1) * α) + (N : ℝ) ^ α + (N : ℝ) ^ α * (((N : ℝ) ^ (1 - α) - 1) / (1 - α)) := by
          ring
      _ ≤ N / ((α + 1) * α) + N + N / (1 - α) := by linarith
      _ = _ := by ring
  · -- `α > 1`, `β = α`
    rw [max_eq_right h.le, abs_of_neg (by linarith)]
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ α := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN1 h.le
    have hI : ((N : ℝ) ^ (1 - α) - 1) / (1 - α) ≤ 1 / -(1 - α) := by
      have : 0 ≤ (N : ℝ) ^ (1 - α) := by positivity
      have e1 : ((N : ℝ) ^ (1 - α) - 1) / (1 - α) = (1 - (N : ℝ) ^ (1 - α)) / (α - 1) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [e1, neg_sub, div_le_div_iff_of_pos_right (by linarith)]
      linarith
    calc (N : ℝ) / ((α + 1) * α) + (N : ℝ) ^ α * ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ α)⁻¹
        ≤ (N : ℝ) ^ α / ((α + 1) * α) + (N : ℝ) ^ α * (1 + 1 / -(1 - α)) := by
          gcongr
          linarith
      _ = _ := by ring

/-- `realZetaSucc α = ∑' d, (d^{α+1})⁻¹` is nonnegative for every real `α`. -/
private lemma realZetaSucc_nonneg (α : ℝ) : 0 ≤ realZetaSucc α := tsum_nonneg fun d ↦ by positivity

/-- `ζ(α + 1) = Z` for real `α > 0`. -/
private lemma riemannZeta_add_one_eq_realZetaSucc {α : ℝ} (hα : 0 < α) :
    riemannZeta ((α : ℂ) + 1) = (realZetaSucc α : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), realZetaSucc, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.ofReal_inv, Complex.ofReal_cpow (by positivity), one_div]
  push_cast; rfl

/-- `σ_α(n)` for real `α` is the real divisor sum. -/
private lemma sigmaCpow_ofReal (α : ℝ) (n : ℕ) :
    sigmaCpow α n = ((∑ d ∈ n.divisors, (d : ℝ) ^ α : ℝ) : ℂ) := by
  rw [sigmaCpow_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [Complex.ofReal_cpow (by positivity)]
  rfl

/-- DLMF 27.11.5 (proof). -/
private lemma hasPartialSumAsymptotic_sigmaCpow {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    HasPartialSumAsymptotic (fun n ↦ sigmaCpow α n)
      (fun x ↦ riemannZeta (α + 1) / (α + 1) * ((x ^ (α + 1) : ℝ) : ℂ))
      (fun x ↦ ((x ^ max 1 α : ℝ) : ℂ)) := by
  unfold HasPartialSumAsymptotic
  obtain ⟨K, hK0, hK⟩ := exists_abs_sum_sum_divisors_rpow_sub_le hα hα1
  have hp : 0 < α + 1 := by linarith
  have he : (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sigmaCpow α n -
      riemannZeta (α + 1) / (α + 1) * ((x ^ (α + 1) : ℝ) : ℂ)) =
      fun x ↦ ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, (d : ℝ) ^ α -
        realZetaSucc α * x ^ (α + 1) / (α + 1) : ℝ) : ℂ) := by
    funext x
    simp only [sigmaCpow_ofReal, riemannZeta_add_one_eq_realZetaSucc hα]
    push_cast; ring
  rw [he]
  refine isBigO_ofReal_of_abs_le (K + realZetaSucc α) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hcore := hK N hN1
  obtain ⟨-, m2⟩ := rpow_add_one_sub_rpow_add_one_bounds hα (u := N) (v := x) (by positivity) hNx
  obtain ⟨m1, -⟩ := rpow_add_one_sub_rpow_add_one_bounds hα (u := N) (v := x) (by positivity) hNx
  have hβ : 0 ≤ max 1 α := le_max_of_le_left zero_le_one
  have hxβ : 0 ≤ x ^ max 1 α := by positivity
  rw [abs_of_nonneg hxβ]
  have hNβ : (N : ℝ) ^ max 1 α ≤ x ^ max 1 α := Real.rpow_le_rpow (by positivity) hNx hβ
  have hxα : x ^ α ≤ x ^ max 1 α := Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  have hZ := realZetaSucc_nonneg α
  have hxa0 : 0 ≤ x ^ α := by positivity
  have hd : x ^ (α + 1) - (N : ℝ) ^ (α + 1) ≤ (α + 1) * x ^ α := by
    calc _ ≤ (α + 1) * x ^ α * (x - N) := m2
      _ ≤ (α + 1) * x ^ α * 1 := by gcongr; linarith
      _ = _ := by ring
  have hd0 : 0 ≤ x ^ (α + 1) - (N : ℝ) ^ (α + 1) := by
    have : 0 ≤ (α + 1) * (N : ℝ) ^ α * (x - N) := by
      have : 0 ≤ x - N := by linarith
      positivity
    linarith
  have hZd : realZetaSucc α * (x ^ (α + 1) - (N : ℝ) ^ (α + 1)) / (α + 1) ≤ realZetaSucc α *
      x ^ max 1 α := by
    rw [div_le_iff₀ hp]
    calc realZetaSucc α * (x ^ (α + 1) - (N : ℝ) ^ (α + 1)) ≤ realZetaSucc α * ((α + 1) * x ^ α) :=
          mul_le_mul_of_nonneg_left hd hZ
      _ ≤ realZetaSucc α * ((α + 1) * x ^ max 1 α) := by gcongr
      _ = _ := by ring
  have hZd0 : 0 ≤ realZetaSucc α * (x ^ (α + 1) - (N : ℝ) ^ (α + 1)) / (α + 1) := by positivity
  have he2 : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α - realZetaSucc α *
      x ^ (α + 1) / (α + 1)
      = (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α -
        realZetaSucc α * (N : ℝ) ^ (α + 1) / (α + 1)) -
        realZetaSucc α * (x ^ (α + 1) - (N : ℝ) ^ (α + 1)) / (α + 1) := by ring
  rw [he2]
  have hKN : K * (N : ℝ) ^ max 1 α ≤ K * x ^ max 1 α := mul_le_mul_of_nonneg_left hNβ hK0
  calc _ ≤ |∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ) ^ α -
        realZetaSucc α * (N : ℝ) ^ (α + 1) / (α + 1)| +
        |realZetaSucc α * (x ^ (α + 1) - (N : ℝ) ^ (α + 1)) / (α + 1)| := abs_sub _ _
    _ ≤ K * x ^ max 1 α + realZetaSucc α * x ^ max 1 α := by
        rw [abs_of_nonneg hZd0]; linarith
    _ = _ := by ring

end Helpers
/-- DLMF 27.11.2 (Dirichlet): `∑_{n≤x} d(n) = x ln x + (2γ - 1)x + O(√x)`. -/
@[dlmf 27.11.E2]
theorem sum_sigma_zero_asymptotic :
    HasPartialSumAsymptotic (fun n ↦ (σ 0 n : ℂ))
      (fun x ↦ (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x : ℝ))
      (fun x ↦ (Real.sqrt x : ℂ)) :=
  hasPartialSumAsymptotic_sigma_zero

/-- §27.11 after 27.11.2, Huxley's bound in Dirichlet's divisor problem: the error term in
27.11.2 is `O(x^θ)` for every `θ > 131/416`. -/
@[dlmf 27.11]
theorem sum_sigma_zero_huxley {θ : ℝ} (hθ : 131 / 416 < θ) :
    HasPartialSumAsymptotic (fun n ↦ (σ 0 n : ℂ))
      (fun x ↦ (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x : ℝ))
      (fun x ↦ ((x ^ θ : ℝ) : ℂ)) := by
  sorry

/-- DLMF 27.11.3: `∑_{n≤x} d(n)/n = ½(ln x)² + 2γ ln x + O(1)`. -/
@[dlmf 27.11.E3]
theorem sum_sigma_zero_div_asymptotic :
    HasPartialSumAsymptotic (fun n ↦ (σ 0 n : ℂ) / n)
      (fun x ↦ (Real.log x ^ 2 / 2 + 2 * Real.eulerMascheroniConstant * Real.log x : ℝ))
      (fun _ ↦ (1 : ℂ)) :=
  hasPartialSumAsymptotic_sigma_zero_div

/-- DLMF 27.11.4: `∑_{n≤x} σ₁(n) = (π²/12) x² + O(x ln x)`. -/
@[dlmf 27.11.E4]
theorem sum_sigma_one_asymptotic :
    HasPartialSumAsymptotic (fun n ↦ (σ 1 n : ℂ)) (fun x ↦ (π ^ 2 / 12 * x ^ 2 : ℝ))
      (fun x ↦ (x * Real.log x : ℝ)) :=
  hasPartialSumAsymptotic_sigma_one

/-- DLMF 27.11.5: `∑_{n≤x} σ_α(n) = ζ(α + 1)/(α + 1) x^{α+1} + O(x^β)`, `α > 0`, `α ≠ 1`,
`β = max(1, α)`. -/
@[dlmf 27.11.E5]
theorem sum_sigmaCpow_asymptotic {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    HasPartialSumAsymptotic (fun n ↦ sigmaCpow α n)
      (fun x ↦ riemannZeta (α + 1) / (α + 1) * ((x ^ (α + 1) : ℝ) : ℂ))
      (fun x ↦ ((x ^ max 1 α : ℝ) : ℂ)) :=
  hasPartialSumAsymptotic_sigmaCpow hα hα1

/-- DLMF 27.11.6: `∑_{n≤x} φ(n) = (3/π²) x² + O(x ln x)`. -/
@[dlmf 27.11.E6]
theorem sum_totient_asymptotic :
    HasPartialSumAsymptotic (fun n ↦ (n.totient : ℂ)) (fun x ↦ (3 / π ^ 2 * x ^ 2 : ℝ))
      (fun x ↦ (x * Real.log x : ℝ)) :=
  hasPartialSumAsymptotic_totient

/-- DLMF 27.11.7: `∑_{n≤x} φ(n)/n = (6/π²) x + O(ln x)`. -/
@[dlmf 27.11.E7]
theorem sum_totient_div_asymptotic :
    HasPartialSumAsymptotic (fun n ↦ (n.totient : ℂ) / n) (fun x ↦ (6 / π ^ 2 * x : ℝ))
      (fun x ↦ (Real.log x : ℂ)) :=
  hasPartialSumAsymptotic_totient_div

/-- DLMF 27.11.8 (Mertens): there is a constant `A` with
`∑_{p≤x} 1/p = ln ln x + A + O(1/ln x)`. -/
@[dlmf 27.11.E8]
theorem sum_prime_inv_asymptotic :
    ∃ A : ℝ, (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / p : ℝ) - (Real.log (Real.log x) + A))
      =O[atTop] fun x ↦ 1 / Real.log x :=
  let ⟨B, hB⟩ := Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le
  ⟨B, IsBigO.of_bound (2 * (Real.log 4 + 4)) <| by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_div_assoc, mul_one,
      ← sub_sub]
    exact hB x hx⟩

/-- Sum over the primes `p ≤ n` in a residue class, as a sum over `Icc 2 n`. -/
theorem sum_Icc_two_ite_prime_modEq (g : ℕ → ℝ) (h k n : ℕ) :
    ∑ m ∈ Icc 2 n, (if m.Prime ∧ m ≡ h [MOD k] then g m else 0) =
      ∑ p ∈ (Nat.primesLE n).filter (fun p ↦ p ≡ h [MOD k]), g p := by
  rw [← sum_filter, Nat.primesLE_eq_filter_Icc_two, filter_filter]

/-- A function that is `O(1)` at `atTop` and bounded on each `[2, T]` by `M T` is bounded on
`[2, ∞)`. -/
theorem exists_forall_abs_le_of_isBigO_one {f : ℝ → ℝ} (hf : f =O[atTop] fun _ ↦ (1 : ℝ))
    (M : ℝ → ℝ) (hM : ∀ T t, 2 ≤ t → t ≤ T → |f t| ≤ M T) :
    ∃ C, ∀ t : ℝ, 2 ≤ t → |f t| ≤ C := by
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hc
  refine ⟨max c (M T), fun t ht ↦ ?_⟩
  rcases le_total T t with hTt | htT
  · have := hT t hTt
    simp only [Real.norm_eq_abs, norm_one, mul_one] at this
    exact this.trans (le_max_left _ _)
  · exact (hM T t ht htT).trans (le_max_right _ _)

/-! ### Mertens' theorem in arithmetic progressions (helpers) -/

/-- Abel summation on `(y, M]` with partial sums `S n = ∑_{1 ≤ k ≤ n} a k`. -/
theorem sum_Ioc_mul_eq_abel (a : ℕ → ℂ) (w : ℕ → ℝ) {y M : ℕ} (hyM : y ≤ M) :
    ∑ m ∈ Ioc y M, a m * w m =
      (∑ k ∈ Icc 1 M, a k) * w (M + 1) - (∑ k ∈ Icc 1 y, a k) * w (y + 1) +
        ∑ m ∈ Ioc y M, (∑ k ∈ Icc 1 m, a k) * (w m - w (m + 1)) := by
  induction M, hyM using Nat.le_induction with
  | base => simp
  | succ M hyM ih =>
    rw [sum_Ioc_succ_top (by omega), ih, sum_Ioc_succ_top (by omega),
      sum_Icc_succ_top (by omega)]
    ring

/-- Dirichlet's test, quantitatively: bounded partial sums against a nonnegative antitone
weight. -/
theorem norm_sum_Ioc_mul_le (a : ℕ → ℂ) (w : ℕ → ℝ) {B : ℝ}
    (hS : ∀ n, ‖∑ k ∈ Icc 1 n, a k‖ ≤ B) {y M : ℕ} (hyM : y ≤ M)
    (hw : ∀ m, y + 1 ≤ m → w (m + 1) ≤ w m) (hw0 : ∀ m, y + 1 ≤ m → 0 ≤ w m) :
    ‖∑ m ∈ Ioc y M, a m * w m‖ ≤ 2 * B * w (y + 1) := by
  rw [sum_Ioc_mul_eq_abel a w hyM]
  have htel : ∑ m ∈ Ioc y M, (w m - w (m + 1)) = w (y + 1) - w (M + 1) := by
    induction M, hyM using Nat.le_induction with
    | base => simp
    | succ M hyM ih => rw [sum_Ioc_succ_top (by omega), ih]; ring
  have h1 : ‖∑ m ∈ Ioc y M, (∑ k ∈ Icc 1 m, a k) * ((w m : ℂ) - w (m + 1))‖ ≤
      B * (w (y + 1) - w (M + 1)) := by
    rw [← htel, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm ↦ ?_)
    rw [mem_Ioc] at hm
    have := hw m (by omega)
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (hS m) (by linarith)
  have hwM : 0 ≤ w (M + 1) := hw0 _ (by omega)
  have hwy : 0 ≤ w (y + 1) := hw0 _ le_rfl
  have h2 : ‖(∑ k ∈ Icc 1 M, a k) * (w (M + 1) : ℂ)‖ ≤ B * w (M + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwM]
    exact mul_le_mul_of_nonneg_right (hS M) hwM
  have h3 : ‖(∑ k ∈ Icc 1 y, a k) * (w (y + 1) : ℂ)‖ ≤ B * w (y + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwy]
    exact mul_le_mul_of_nonneg_right (hS y) hwy
  have h4 := norm_sub_le ((∑ k ∈ Icc 1 M, a k) * (w (M + 1) : ℂ))
    ((∑ k ∈ Icc 1 y, a k) * (w (y + 1) : ℂ))
  have h5 := norm_add_le ((∑ k ∈ Icc 1 M, a k) * (w (M + 1) : ℂ) -
    (∑ k ∈ Icc 1 y, a k) * (w (y + 1) : ℂ))
    (∑ m ∈ Ioc y M, (∑ k ∈ Icc 1 m, a k) * ((w m : ℂ) - w (m + 1)))
  linarith

/-- Partial sums of a nonprincipal Dirichlet character are bounded by its level. -/
theorem norm_sum_Icc_dirichletCharacter_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Icc 1 n, χ k‖ ≤ N := by
  have hzero : ∑ k ∈ range N, χ k = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    refine Finset.sum_bij' (fun k _ ↦ (k : ZMod N)) (fun x _ ↦ x.val) (by simp)
      (fun x _ ↦ by simp [ZMod.val_lt]) (fun k hk ↦ ZMod.val_cast_of_lt (mem_range.mp hk))
      (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
  have hper : ∀ n, ∑ k ∈ range n, χ k = ∑ k ∈ range (n % N), χ k := by
    have hp : Function.Periodic (fun n : ℕ ↦ ∑ k ∈ range n, χ k) N := fun n ↦ by
      simp only
      rw [add_comm n N, sum_range_add, hzero, zero_add]
      simp
    exact fun n ↦ (hp.map_mod_nat n).symm
  have hsum : ∑ k ∈ Icc 1 n, χ k = ∑ k ∈ range (n + 1), χ k := by
    rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc n.zero_le]
    simp [χ.map_zero' (by rintro rfl; exact hχ (Subsingleton.elim _ _))]
  rw [hsum, hper]
  calc _ ≤ ∑ _ ∈ range ((n + 1) % N), (1 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ χ.norm_le_one k)
    _ ≤ (N : ℝ) := by simpa using (Nat.cast_le.mpr (Nat.mod_lt (n + 1) (NeZero.pos N)).le :
      (((n + 1) % N : ℕ) : ℝ) ≤ N)

/-- Abel summation to infinity: if the partial sums of `a` are bounded and `w → 0`, then
`∑_{1 ≤ m ≤ M} a m w m → ∑' n, S n (w n - w (n + 1))`. -/
theorem tendsto_sum_Icc_mul_of_abel (a : ℕ → ℂ) (w : ℕ → ℝ) {B : ℝ}
    (hS : ∀ n, ‖∑ k ∈ Icc 1 n, a k‖ ≤ B) (hw : Tendsto w atTop (nhds 0))
    (hsum : Summable fun n ↦ (∑ k ∈ Icc 1 n, a k) * ((w n : ℂ) - w (n + 1))) :
    Tendsto (fun M ↦ ∑ m ∈ Icc 1 M, a m * w m) atTop
      (nhds (∑' n, (∑ k ∈ Icc 1 n, a k) * ((w n : ℂ) - w (n + 1)))) := by
  have hb : Tendsto (fun M ↦ (∑ k ∈ Icc 1 M, a k) * (w (M + 1) : ℂ)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hw' : Tendsto (fun M ↦ B * |w (M + 1)|) atTop (nhds 0) := by
      simpa using ((hw.comp (tendsto_add_atTop_nat 1)).abs.const_mul B)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hw'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hS M) (abs_nonneg _)
  have ht := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have := hb.add ht
  rw [zero_add] at this
  refine this.congr fun M ↦ ?_
  have e : Icc 1 M = Ioc 0 M := by ext; simp only [mem_Icc, mem_Ioc]; omega
  simp only [Function.comp_apply]
  have e2 : Ico 1 (M + 1) = Ioc 0 M := by ext; simp only [mem_Ico, mem_Ioc]; omega
  rw [e, sum_Ioc_mul_eq_abel a w (Nat.zero_le M), range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega), e2]
  simp [e]

/-- For `n ≥ 1` and `1 ≤ s ≤ 2`, `0 ≤ n^{-s} - (n+1)^{-s} ≤ 3/n²`. -/
theorem rpow_neg_sub_rpow_neg_bounds {x : ℝ} (hx : 1 ≤ x) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ x ^ (-s) - (x + 1) ^ (-s) ∧ x ^ (-s) - (x + 1) ^ (-s) ≤ 3 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_neg hx0.le, Real.rpow_neg (by linarith)]
  have hA : x ≤ x ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx hs1
  have hB : x + 1 ≤ (x + 1) ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x + 1) hs1
  have hAB : x ^ s ≤ (x + 1) ^ s := Real.rpow_le_rpow hx0.le (by linarith) (by linarith)
  have hq : (x + 1) ^ s / x ^ s ≤ ((x + 1) / x) ^ 2 := by
    rw [← Real.div_rpow (by linarith) hx0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hx0]; linarith) (by simpa)
  have hApos : 0 < x ^ s := by linarith
  have hBpos : 0 < (x + 1) ^ s := by linarith
  constructor
  · rw [sub_nonneg]; exact inv_anti₀ hApos hAB
  · rw [div_le_iff₀ hApos] at hq
    rw [inv_sub_inv hApos.ne' hBpos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((x + 1) / x) ^ 2 * x ^ s = (x + 1) ^ 2 / x ^ 2 * x ^ s := by ring
    rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hq
    nlinarith [mul_le_mul_of_nonneg_left hB hApos.le]

section DirichletL

variable {N : ℕ} [NeZero N]

/-- The Abel-summed series for a nonprincipal character with weight `n^{-s}`, `1 ≤ s ≤ 2`, is
dominated by `3N/n²`. -/
theorem norm_sum_Icc_mul_rpow_sub_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (n : ℕ) :
    ‖(∑ k ∈ Icc 1 n, χ k) * ((((n : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))‖
      ≤ N * (3 / (n : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h0, h1⟩ := rpow_neg_sub_rpow_neg_bounds hx hs1 hs2
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Nat.cast_add, Nat.cast_one,
    Real.norm_of_nonneg h0]
  exact mul_le_mul (norm_sum_Icc_dirichletCharacter_le χ hχ n) h1 h0 (by positivity)

/-- For `s > 1`, the L-series of `χ` is its Abel-summed series. -/
theorem LSeries_eq_tsum_abel (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s)
    (hsum : Summable fun n : ℕ ↦ (∑ k ∈ Icc 1 n, χ k) *
      ((((n : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))) :
    LSeries (χ ·) s = ∑' n : ℕ, (∑ k ∈ Icc 1 n, χ k) *
      ((((n : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) := by
  have hw : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h1 := tendsto_sum_Icc_mul_of_abel (fun k ↦ χ k) (fun n ↦ (n : ℝ) ^ (-s))
    (norm_sum_Icc_dirichletCharacter_le χ hχ) hw hsum
  have hL := (χ.LSeriesSummable_of_one_lt_re (s := s) (by simpa using hs)).hasSum
  have h2 := (hL.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique (h2.congr fun M ↦ ?_) h1
  have e2 : Ico 1 (M + 1) = Icc 1 M := by ext; simp only [mem_Ico, mem_Icc]; omega
  simp only [Function.comp_apply]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), e2, LSeries.term_zero, zero_add]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by simp only [mem_Icc] at hm; omega
  rw [LSeries.term_of_ne_zero hm0, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg m),
    Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg m)]
  simp

/-- `L(1, χ)` is the Abel-summed series `∑ S(n) (1/n - 1/(n+1))` for nonprincipal `χ`. -/
theorem LFunction_one_eq_tsum_abel (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ 1 = ∑' n : ℕ, (∑ k ∈ Icc 1 n, χ k) *
      ((((n : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) := by
  set f : ℝ → ℕ → ℂ := fun s n ↦ (∑ k ∈ Icc 1 n, χ k) *
      ((((n : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) with hf
  have hbs : Summable fun n : ℕ ↦ (N : ℝ) * (3 / (n : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (3 * (N : ℝ))
    refine this.congr fun n ↦ ?_
    ring
  have hev : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Ioi 1), s ∈ Set.Ioc (1 : ℝ) 2 :=
    Ioc_mem_nhdsGT (by norm_num)
  have hpt : ∀ n, Tendsto (fun s ↦ f s n) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (f 1 n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf]
    refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    have hc : ∀ x : ℝ, x ≠ 0 → Continuous fun s : ℝ ↦ (((x ^ (-s) : ℝ)) : ℂ) := fun x hx ↦
      Complex.continuous_ofReal.comp
        ((Real.continuous_const_rpow hx).comp continuous_neg)
    exact continuous_const.mul ((hc _ (by positivity)).sub (hc _ (by positivity)))
  have hT := tendsto_tsum_of_dominated_convergence hbs hpt
    (hev.mono fun s hs n ↦ norm_sum_Icc_mul_rpow_sub_le χ hχ hs.1.le hs.2 n)
  have hLF : Tendsto (fun s : ℝ ↦ DirichletCharacter.LFunction χ s)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (DirichletCharacter.LFunction χ 1)) := by
    have := ((DirichletCharacter.differentiable_LFunction hχ).continuous.tendsto
      ((1 : ℝ) : ℂ)).comp (Complex.continuous_ofReal.tendsto 1)
    rw [Complex.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hLF (hT.congr' ?_)
  filter_upwards [hev] with s hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hs.1),
    LSeries_eq_tsum_abel χ hχ hs.1 (Summable.of_norm_bounded hbs
      (norm_sum_Icc_mul_rpow_sub_le χ hχ hs.1.le hs.2))]

/-- `‖∑_{m ≤ y} χ(m)/m - L(1, χ)‖ ≤ 2N/(y + 1)` for nonprincipal `χ`. -/
theorem norm_sum_Icc_div_sub_LFunction_one_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (y : ℕ) :
    ‖∑ m ∈ Icc 1 y, χ m / m - DirichletCharacter.LFunction χ 1‖ ≤ 2 * N / (y + 1) := by
  have hS := norm_sum_Icc_dirichletCharacter_le χ hχ
  have hw : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
  have hbs : Summable fun n : ℕ ↦ (N : ℝ) * (3 / (n : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (3 * (N : ℝ))
    refine this.congr fun n ↦ ?_
    ring
  have hT := tendsto_sum_Icc_mul_of_abel (fun k ↦ χ k) (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) hS hw
    (Summable.of_norm_bounded hbs (norm_sum_Icc_mul_rpow_sub_le χ hχ le_rfl one_le_two))
  rw [← LFunction_one_eq_tsum_abel χ hχ] at hT
  have hconv : ∀ m : ℕ, χ m * (((m : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) = χ m / m := fun m ↦ by
    rw [Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]; rfl
  simp only [hconv] at hT
  have hlim := (hT.sub_const (∑ m ∈ Icc 1 y, χ m / m)).norm
  rw [← norm_neg, neg_sub]
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨y, fun M hM ↦ ?_⟩)
  have e : Icc 1 M = Icc 1 y ∪ Ioc y M := by
    ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 y) (Ioc y M) := by
    rw [disjoint_left]; intro m h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [e, sum_union hdisj, add_sub_cancel_left]
  have := norm_sum_Ioc_mul_le (fun k ↦ χ k) (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) hS hM
    (fun m hm ↦ by
      simp only [Real.rpow_neg_one]
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      exact inv_anti₀ (by linarith) (by push_cast; linarith))
    (fun m _ ↦ by positivity)
  simp only [hconv] at this
  refine this.trans_eq ?_
  rw [Real.rpow_neg_one]
  push_cast
  ring

/-- The partial sums of `∑ χ(m) log m / m` are bounded for nonprincipal `χ`. -/
theorem norm_sum_Icc_mul_log_div_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Icc 1 M, χ m * ((Real.log m / m : ℝ) : ℂ)‖ ≤ 2 + 2 * N := by
  have hw0 : ∀ m : ℕ, 0 ≤ Real.log m / m := fun m ↦
    div_nonneg (Real.log_natCast_nonneg m) (Nat.cast_nonneg m)
  have hw1 : ∀ m : ℕ, Real.log m / m ≤ 1 := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_one hm']
    linarith [Real.log_le_sub_one_of_pos hm']
  have hterm : ∀ m : ℕ, ‖χ m * ((Real.log m / m : ℝ) : ℂ)‖ ≤ 1 := fun m ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 m)]
    exact (mul_le_mul (χ.norm_le_one _) (hw1 m) (hw0 m) zero_le_one).trans_eq (one_mul 1)
  have hsmall : ∀ M : ℕ, M ≤ 2 →
      ‖∑ m ∈ Icc 1 M, χ m * ((Real.log m / m : ℝ) : ℂ)‖ ≤ 2 := fun M hM ↦ by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun m _ ↦ hterm m).trans ?_)
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : M + 1 - 1 ≤ 2)
  rcases le_total M 2 with hM | hM
  · linarith [hsmall M hM, (by positivity : (0 : ℝ) ≤ 2 * N)]
  have e : Icc 1 M = Icc 1 2 ∪ Ioc 2 M := by
    ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 2) (Ioc 2 M) := by
    rw [disjoint_left]; intro m h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [e, sum_union hdisj]
  have hanti : ∀ m : ℕ, 2 + 1 ≤ m → Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
      Real.log m / m := fun m hm ↦ by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    refine Real.log_div_self_antitoneOn (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by push_cast; linarith)) (by push_cast; linarith)
  have h2 := norm_sum_Ioc_mul_le (fun k ↦ χ k) (fun n ↦ Real.log n / n)
    (norm_sum_Icc_dirichletCharacter_le χ hχ) hM hanti (fun m _ ↦ hw0 m)
  have h3 : 2 * (N : ℝ) * (Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) ≤ 2 * N :=
    mul_le_of_le_one_right (by positivity) (hw1 _)
  linarith [norm_add_le (∑ m ∈ Icc (1 : ℕ) 2, χ m * ((Real.log m / m : ℝ) : ℂ))
    (∑ m ∈ Ioc 2 M, χ m * ((Real.log m / m : ℝ) : ℂ)), hsmall 2 le_rfl]

omit [NeZero N] in
/-- `∑_{n ≤ M} χ(n) log n / n = ∑_{d ≤ M} χ(d) Λ(d)/d ∑_{m ≤ M/d} χ(m)/m` (from `log = Λ * 1`). -/
theorem sum_Ioc_mul_log_div_eq (χ : DirichletCharacter ℂ N) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, χ n * ((Real.log n / n : ℝ) : ℂ) =
      ∑ d ∈ Ioc 0 M, χ d * ((Λ d / d : ℝ) : ℂ) * ∑ m ∈ Ioc 0 (M / d), χ m / m := by
  let F : ArithmeticFunction ℂ := ⟨fun n ↦ χ n * ((Λ n / n : ℝ) : ℂ), by simp⟩
  let G : ArithmeticFunction ℂ := ⟨fun n ↦ χ n / n, by simp⟩
  have hFG : ∀ n, (F * G) n = χ n * ((Real.log n / n : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ F a * G b)]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : ∀ i ∈ n.divisors, F i * G (n / i) = χ n / n * (Λ i : ℂ) := by
      intro i hi
      have hid : i ∣ n := Nat.dvd_of_mem_divisors hi
      have hi0 : (i : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne'
      have hc : (i : ℂ) * ((n / i : ℕ) : ℂ) = n := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hid]
      have hχ : χ i * χ ((n / i : ℕ) : ZMod N) = χ n := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hid]
      have hni : ((n / i : ℕ) : ℂ) ≠ 0 := by
        intro h; rw [h, mul_zero] at hc; exact hn' hc.symm
      change χ (i : ZMod N) * ((Λ i / i : ℝ) : ℂ) *
        (χ ((n / i : ℕ) : ZMod N) / ((n / i : ℕ) : ℂ)) = χ n / n * (Λ i : ℂ)
      push_cast
      rw [← hχ, ← hc]
      field_simp
    rw [sum_congr rfl h1, ← mul_sum]
    have := congrArg (fun r : ℝ ↦ (r : ℂ)) (vonMangoldt_sum (n := n))
    simp only [Complex.ofReal_sum] at this
    rw [this]
    push_cast
    ring
  have := sum_Ioc_mul_eq_sum_sum F G M
  simp only [hFG] at this
  rw [this]
  rfl

/-- For nonprincipal `χ`, the partial sums of `∑ χ(n) Λ(n)/n` are bounded (this uses
`L(1, χ) ≠ 0`). -/
theorem exists_norm_sum_Ioc_mul_vonMangoldt_div_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C, ∀ M : ℕ, ‖∑ d ∈ Ioc 0 M, χ d * ((Λ d / d : ℝ) : ℂ)‖ ≤ C := by
  set L := DirichletCharacter.LFunction χ 1
  have hL : L ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have hIcc : ∀ y, Icc 1 y = Ioc 0 y := fun y ↦ by ext; simp only [mem_Icc, mem_Ioc]; omega
  refine ⟨(2 + 2 * N + 2 * N * (Real.log 4 + 4)) / ‖L‖, fun M ↦ ?_⟩
  set T := ∑ d ∈ Ioc 0 M, χ d * ((Λ d / d : ℝ) : ℂ)
  set R := ∑ d ∈ Ioc 0 M, χ d * ((Λ d / d : ℝ) : ℂ) * (∑ m ∈ Ioc 0 (M / d), χ m / m - L)
  have hsplit : ∑ n ∈ Ioc 0 M, χ n * ((Real.log n / n : ℝ) : ℂ) = L * T + R := by
    rw [sum_Ioc_mul_log_div_eq, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    ring
  have hR : ‖R‖ ≤ 2 * N * (Real.log 4 + 4) := by
    have hterm : ∀ d ∈ Ioc 0 M, ‖χ d * ((Λ d / d : ℝ) : ℂ) *
        (∑ m ∈ Ioc 0 (M / d), χ m / m - L)‖ ≤ 2 * N / M * Λ d := by
      intro d hd
      rw [mem_Ioc] at hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hd.1.trans_le hd.2
      have hE := norm_sum_Icc_div_sub_LFunction_one_le χ hχ (M / d)
      rw [hIcc] at hE
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hq : (M : ℝ) ≤ d * ((M / d : ℕ) + 1 : ℝ) := by
        have : M < d * (M / d + 1) := by
          rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ M hd.1
        exact_mod_cast this.le
      calc ‖χ d‖ * (Λ d / d) * ‖∑ m ∈ Ioc 0 (M / d), χ m / m - L‖
          ≤ 1 * (Λ d / d) * (2 * N / ((M / d : ℕ) + 1)) := by
            gcongr
            exact χ.norm_le_one _
        _ ≤ 2 * N / M * Λ d := by
            rw [one_mul, div_mul_div_comm, mul_comm (Λ d) (2 * N),
              div_mul_eq_mul_div (2 * (N : ℝ)) (M : ℝ)]
            exact div_le_div_of_nonneg_left (by positivity) hM0 hq
    calc ‖R‖ ≤ ∑ d ∈ Ioc 0 M, 2 * N / M * Λ d := (norm_sum_le _ _).trans (sum_le_sum hterm)
      _ = 2 * N / M * Chebyshev.psi M := by
          rw [← mul_sum, Chebyshev.psi, Nat.floor_natCast]
      _ ≤ 2 * N * (Real.log 4 + 4) := by
          rcases Nat.eq_zero_or_pos M with rfl | hM
          · simp; positivity
          have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
          rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
          calc 2 * N * Chebyshev.psi M ≤ 2 * N * ((Real.log 4 + 4) * M) :=
                mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hM0.le)
                  (by positivity)
            _ = _ := by ring
  have hD := norm_sum_Icc_mul_log_div_le χ hχ M
  rw [hIcc, hsplit] at hD
  rw [le_div_iff₀ (norm_pos_iff.mpr hL), mul_comm, ← norm_mul]
  have := norm_sub_le (L * T + R) R
  rw [add_sub_cancel_right] at this
  linarith

end DirichletL

/-- Restricting `∑ Λ(n)/n` and `∑ log p / p` to the same set of integers, they differ by at
most `2 log 4`. -/
theorem sum_filter_vonMangoldt_div_sub_sum_filter_primesLE_bounds (P : ℕ → Prop)
    [DecidablePred P] (M : ℕ) :
    0 ≤ ∑ n ∈ (Ioc 0 M).filter P, Λ n / n -
        ∑ p ∈ (Nat.primesLE M).filter P, Real.log p / p ∧
      ∑ n ∈ (Ioc 0 M).filter P, Λ n / n -
        ∑ p ∈ (Nat.primesLE M).filter P, Real.log p / p ≤ 2 * Real.log 4 := by
  have hnn : ∀ n : ℕ, 0 ≤ Λ n / n := fun n ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hpr : ∀ Q : ℕ → Prop, ∀ [DecidablePred Q], ∑ p ∈ (Nat.primesLE M).filter Q,
      Real.log p / p = ∑ n ∈ ((Ioc 0 M).filter Q).filter Nat.Prime, Λ n / n := by
    intro Q _
    rw [Nat.primesLE_eq_filter_Ioc_zero, filter_filter, filter_filter]
    refine sum_congr (by ext n; simp only [mem_filter]; tauto) fun p hp ↦ ?_
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2.2]
  have hsplit : ∀ Q : ℕ → Prop, ∀ [DecidablePred Q], ∑ n ∈ (Ioc 0 M).filter Q, Λ n / n -
      ∑ p ∈ (Nat.primesLE M).filter Q, Real.log p / p =
        ∑ n ∈ ((Ioc 0 M).filter Q).filter (¬ Nat.Prime ·), Λ n / n := by
    intro Q _
    rw [hpr Q, ← sum_filter_add_sum_filter_not ((Ioc 0 M).filter Q) Nat.Prime, add_sub_cancel_left]
  rw [hsplit P]
  refine ⟨sum_nonneg fun n _ ↦ hnn n, ?_⟩
  have h1 := Chebyshev.sum_vonMangoldt_div_sub_sum_primesLE_log_div_le M
  have h2 := hsplit (fun _ ↦ True)
  simp only [filter_true_of_mem fun _ _ ↦ trivial] at h2
  rw [h2] at h1
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ hnn n) h1
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1.1, hn.2⟩


/-- Mertens' estimate restricted to `n` coprime to `k`:
`∑_{n ≤ M, (n, k) = 1} Λ(n)/n = log M + O(1)`. -/
theorem exists_abs_sum_filter_coprime_vonMangoldt_div_sub_log_le {k : ℕ} (hk : k ≠ 0) :
    ∃ C, ∀ M : ℕ, 1 ≤ M →
      |∑ n ∈ (Ioc 0 M).filter (·.Coprime k), Λ n / n - Real.log M| ≤ C := by
  set K := ∑ p ∈ k.primeFactors, Real.log p / p
  refine ⟨Real.log 4 + 4 + K, fun M hM ↦ ?_⟩
  have hnn : ∀ n : ℕ, 0 ≤ Λ n / n := fun n ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hall := Chebyshev.abs_sum_vonMangoldt_div_sub_log_le (x := M) (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at hall
  have hpr := Chebyshev.abs_sum_primesLE_log_div_sub_log_natCast_le M
  have hsub : ∑ n ∈ (Ioc 0 M).filter (·.Coprime k), Λ n / n ≤ ∑ n ∈ Ioc 0 M, Λ n / n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦ hnn n
  have hcop := (sum_filter_vonMangoldt_div_sub_sum_filter_primesLE_bounds (·.Coprime k) M).1
  have hsplit := sum_filter_add_sum_filter_not (Nat.primesLE M) (·.Coprime k)
    (fun p ↦ Real.log p / p)
  have hK : ∑ p ∈ (Nat.primesLE M).filter (¬ ·.Coprime k), Real.log p / p ≤ K := by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ ?_
    · simp only [mem_filter] at hp
      have hpp : p.Prime := Nat.prime_of_mem_primesLE hp.1
      rw [Nat.mem_primeFactors]
      exact ⟨hpp, (Nat.Prime.dvd_iff_not_coprime hpp).mpr hp.2, hk⟩
    · exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hK0 : 0 ≤ K := sum_nonneg fun p _ ↦
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  rw [abs_le] at hall hpr ⊢
  constructor <;> linarith [hall.1, hall.2, hpr.1, hpr.2]

/-- Orthogonality of Dirichlet characters applied to `∑_{n ≤ M} χ(n) Λ(n)/n`. -/
lemma sum_char_inv_mul_sum_vonMangoldt_div {h k : ℕ} [NeZero k] (ha : IsUnit (h : ZMod k))
    (M : ℕ) : ∑ χ : DirichletCharacter ℂ k,
        χ (h : ZMod k)⁻¹ * ∑ n ∈ Ioc 0 M, χ n * ((Λ n / n : ℝ) : ℂ) =
      ((k.totient * ∑ n ∈ (Ioc 0 M).filter (· ≡ h [MOD k]), Λ n / n : ℝ) : ℂ) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha,
    ZMod.natCast_eq_natCast_iff]
  simp only [ite_mul, zero_mul, ← sum_filter]
  push_cast
  refine sum_congr (by ext n; simp only [mem_filter]; exact and_congr_right fun _ ↦
    ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩) fun _ _ ↦ rfl

/-- The principal character picks out the `n` coprime to the modulus. -/
lemma sum_one_mul_vonMangoldt_div {k : ℕ} (M : ℕ) :
    ∑ n ∈ Ioc 0 M, (1 : DirichletCharacter ℂ k) n * ((Λ n / n : ℝ) : ℂ) =
      ((∑ n ∈ (Ioc 0 M).filter (·.Coprime k), Λ n / n : ℝ) : ℂ) := by
  push_cast
  rw [sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n.Coprime k
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n k).mpr hn), one_mul]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hn h).symm
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime] : ¬IsUnit (n : ZMod k)),
      zero_mul]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hn).symm

/-- Mertens' estimate in a residue class: `∑_{n ≤ M, n ≡ h (k)} Λ(n)/n = log M / φ(k) + O(1)`
for `(h, k) = 1`. -/
theorem exists_abs_sum_filter_modEq_vonMangoldt_div_sub_le {h k : ℕ} (hk : 0 < k)
    (hhk : h.Coprime k) : ∃ C, ∀ M : ℕ, 1 ≤ M →
      |∑ n ∈ (Ioc 0 M).filter (· ≡ h [MOD k]), Λ n / n - Real.log M / k.totient| ≤ C := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  have ha : IsUnit (h : ZMod k) := (ZMod.isUnit_iff_coprime h k).mpr hhk
  have hainv : IsUnit ((h : ZMod k)⁻¹) := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ ha)
  set T : DirichletCharacter ℂ k → ℕ → ℂ := fun χ M ↦ ∑ n ∈ Ioc 0 M, χ n * ((Λ n / n : ℝ) : ℂ)
  set Cχ : DirichletCharacter ℂ k → ℝ := fun χ ↦
    if hχ : χ = 1 then 0 else Classical.choose (exists_norm_sum_Ioc_mul_vonMangoldt_div_le χ hχ)
  have hCχ : ∀ χ, χ ≠ 1 → ∀ M, ‖T χ M‖ ≤ Cχ χ := fun χ hχ M ↦ by
    simp only [Cχ, hχ, ↓reduceDIte]
    exact Classical.choose_spec (exists_norm_sum_Ioc_mul_vonMangoldt_div_le χ hχ) M
  obtain ⟨C₁, hC₁⟩ := exists_abs_sum_filter_coprime_vonMangoldt_div_sub_log_le hk.ne'
  set C₂ := ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1, Cχ χ
  have hφ1 : (1 : ℝ) ≤ k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  refine ⟨C₁ + C₂, fun M hM ↦ ?_⟩
  set A := ∑ n ∈ (Ioc 0 M).filter (· ≡ h [MOD k]), Λ n / n
  have horth : ∑ χ : DirichletCharacter ℂ k, χ (h : ZMod k)⁻¹ * T χ M =
      ((k.totient * A : ℝ) : ℂ) := sum_char_inv_mul_sum_vonMangoldt_div ha M
  have hT1 : T 1 M = ((∑ n ∈ (Ioc 0 M).filter (·.Coprime k), Λ n / n : ℝ) : ℂ) :=
    sum_one_mul_vonMangoldt_div M
  have hsplit := add_sum_erase (univ : Finset (DirichletCharacter ℂ k))
    (fun χ ↦ χ (h : ZMod k)⁻¹ * T χ M) (mem_univ 1)
  rw [horth, MulChar.one_apply hainv, one_mul, hT1] at hsplit
  have hrest : ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1,
      χ (h : ZMod k)⁻¹ * T χ M‖ ≤ C₂ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul (χ.norm_le_one _) (hCχ χ (ne_of_mem_erase hχ) M) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hmain : |k.totient * A - Real.log M| ≤ C₁ + C₂ := by
    have e : ((k.totient * A - Real.log M : ℝ) : ℂ) =
        (((∑ n ∈ (Ioc 0 M).filter (·.Coprime k), Λ n / n) - Real.log M : ℝ) : ℂ) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1, χ (h : ZMod k)⁻¹ * T χ M := by
      rw [Complex.ofReal_sub, ← hsplit]; push_cast; ring
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ hrest)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC₁ M hM
  rw [show A - Real.log M / k.totient = (k.totient * A - Real.log M) / k.totient by
    field_simp, abs_div, abs_of_pos (show (0 : ℝ) < k.totient by linarith),
    div_le_iff₀ (by linarith)]
  have h0 : 0 ≤ C₁ + C₂ := (abs_nonneg _).trans hmain
  nlinarith

/-- DLMF 27.11.11: for `(h, k) = 1`, `k > 0`,
`∑_{p≤x, p≡h (mod k)} (ln p)/p = (1/φ(k)) ln x + O(1)`. -/
@[dlmf 27.11.E11]
theorem sum_log_prime_div_ap_asymptotic {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) :
    (fun x : ℝ ↦ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ h [MOD k]), Real.log p / p
      - Real.log x / k.totient) =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_filter_modEq_vonMangoldt_div_sub_le hk hhk
  have hφ1 : (1 : ℝ) ≤ k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  refine IsBigO.of_bound (2 * Real.log 4 + C + Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set M := ⌊x⌋₊
  have hM : 1 ≤ M := Nat.le_floor (by exact_mod_cast hx)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMx : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxM : x ≤ 2 * M := by
    have := Nat.lt_floor_add_one x
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hl1 : Real.log M ≤ Real.log x := Real.log_le_log hM0 hMx
  have hl2 : Real.log x ≤ Real.log 2 + Real.log M := by
    rw [← Real.log_mul (by norm_num) hM0.ne']; exact Real.log_le_log (by linarith) hxM
  obtain ⟨h0, h1⟩ := sum_filter_vonMangoldt_div_sub_sum_filter_primesLE_bounds
    (· ≡ h [MOD k]) M
  have hA := hC M hM
  have hq : (Real.log x - Real.log M) / k.totient ≤ Real.log 2 :=
    (div_le_self (by linarith) hφ1).trans (by linarith)
  have hq0 : 0 ≤ (Real.log x - Real.log M) / k.totient := div_nonneg (by linarith) (by linarith)
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  rw [abs_le] at hA
  have e : Real.log x / k.totient = Real.log M / k.totient +
      (Real.log x - Real.log M) / k.totient := by ring
  constructor <;> linarith

/-- DLMF 27.11.9: for `(h, k) = 1`, `k > 0`, there is a constant `B` (depending on `h, k`) with
`∑_{p≤x, p≡h (mod k)} 1/p = (1/φ(k)) ln ln x + B + O(1/ln x)`. -/
@[dlmf 27.11.E9]
theorem sum_prime_inv_ap_asymptotic {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) :
    ∃ B : ℝ, (fun x : ℝ ↦ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ h [MOD k]), (1 / p : ℝ)
      - (Real.log (Real.log x) / k.totient + B)) =O[atTop] fun x ↦ 1 / Real.log x := by
  set φ : ℝ := (k.totient : ℝ) with hφdef
  have hφ1 : 1 ≤ φ := by rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr hk
  have hφ : 0 < φ := by linarith
  set P : ℕ → Finset ℕ := fun n ↦ (Nat.primesLE n).filter (fun p ↦ p ≡ h [MOD k])
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_isBigO_one (sum_log_prime_div_ap_asymptotic hk hhk)
    (fun T ↦ ∑ p ∈ Nat.primesLE ⌊T⌋₊, Real.log p / p + Real.log T) fun T t ht htT ↦ by
      have h0 : 0 ≤ ∑ p ∈ P ⌊t⌋₊, Real.log p / p := sum_nonneg fun p _ ↦ by positivity
      have h1 : ∑ p ∈ P ⌊t⌋₊, Real.log p / p ≤ ∑ p ∈ Nat.primesLE ⌊T⌋₊, Real.log p / p :=
        sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ _).trans (Nat.primesLE_mono (Nat.floor_le_floor htT)))
          fun p _ _ ↦ by positivity
      have h2 : 0 ≤ Real.log t / φ := div_nonneg (Real.log_nonneg (by linarith)) hφ.le
      have h3 : Real.log t / φ ≤ Real.log T :=
        (div_le_self (Real.log_nonneg (by linarith)) hφ1).trans
          (Real.log_le_log (by linarith) htT)
      rw [abs_le]
      constructor <;> linarith
  have hsum (g : ℕ → ℝ) (n : ℕ) :
      ∑ m ∈ Icc 2 n, (if m.Prime ∧ m ≡ h [MOD k] then g m else 0) = ∑ p ∈ P n, g p :=
    sum_Icc_two_ite_prime_modEq g h k n
  obtain ⟨B, hB⟩ := TauCeti.exists_abs_sum_Icc_div_log_sub_log_log_sub_le
    (c := fun m ↦ if m.Prime ∧ m ≡ h [MOD k] then φ * (Real.log m / m) else 0)
    (C := φ * C) fun t ht ↦ by
      rw [hsum, ← mul_sum, show φ * ∑ p ∈ P ⌊t⌋₊, Real.log p / p - Real.log t =
        φ * (∑ p ∈ P ⌊t⌋₊, Real.log p / p - Real.log t / φ) by field_simp, abs_mul,
        abs_of_pos hφ]
      exact mul_le_mul_of_nonneg_left (hC t ht) hφ.le
  have hdiv (m : ℕ) : (if m.Prime ∧ m ≡ h [MOD k] then φ * (Real.log m / m) else 0) /
      Real.log m = if m.Prime ∧ m ≡ h [MOD k] then φ * (1 / (m : ℝ)) else 0 := by
    split_ifs with hm
    · have hlog : Real.log m ≠ 0 := (Real.log_pos (mod_cast hm.1.one_lt)).ne'
      field_simp
    · exact zero_div _
  refine ⟨B / φ, IsBigO.of_bound (2 * C) ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hx' := hB x hx
  simp only [hdiv, hsum, ← mul_sum] at hx'
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rw [show ∑ p ∈ P ⌊x⌋₊, 1 / (p : ℝ) - (Real.log (Real.log x) / φ + B / φ) =
    (φ * ∑ p ∈ P ⌊x⌋₊, 1 / (p : ℝ) - Real.log (Real.log x) - B) / φ by field_simp; ring,
    abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
  calc _ ≤ 2 * (φ * C) / Real.log x := hx'
    _ = _ := by ring

/-- §27.11 after 27.11.11 and §27.12 (Prime Number Theorem paragraph): Dirichlet's theorem,
there are infinitely many primes `p ≡ h (mod k)` when `(h, k) = 1`. -/
@[dlmf 27.11, dlmf 27.12]
theorem infinite_primes_mod {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) :
    {p : ℕ | p.Prime ∧ p ≡ h [MOD k]}.Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq hk.ne' hhk

/-- DLMF 27.11.12: for some constant `C > 0`, `∑_{n≤x} μ(n) = O(x e^{-C√(ln x)})`. -/
@[dlmf 27.11.E12]
theorem sum_moebius_isBigO :
    ∃ C : ℝ, 0 < C ∧ (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ))) =O[atTop]
      fun x ↦ x * Real.exp (-C * Real.sqrt (Real.log x)) := by
  sorry

/-- DLMF 27.11.13: `lim_{x→∞} x⁻¹ ∑_{n≤x} μ(n) = 0` (equivalent to the prime number
theorem). -/
@[dlmf 27.11.E13]
theorem tendsto_sum_moebius_div :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)) / x) atTop (nhds 0) := by
  have h1 := (isLittleO_sum_moebius.tendsto_div_nhds_zero).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  have h2 := h1.mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hN : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext; simp only [mem_Icc, mem_Ioc]; omega
  simp only [Function.comp_apply, hI]
  field_simp

/-- DLMF 27.11.14: `lim_{x→∞} ∑_{n≤x} μ(n)/n = 0`. -/
@[dlmf 27.11.E14]
theorem tendsto_sum_moebius_div_self :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n) atTop (nhds 0) := by
  refine (tendsto_sum_moebius_div_self_nat.comp (tendsto_nat_floor_atTop (α := ℝ))).congr
    fun x ↦ ?_
  have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext; simp only [mem_Icc, mem_Ioc]; omega
  simp only [Function.comp_apply, hI]

/-- DLMF 27.11.15: `lim_{x→∞} ∑_{n≤x} μ(n) ln n / n = -1`. -/
@[dlmf 27.11.E15]
theorem tendsto_sum_moebius_log_div :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * Real.log n / n) atTop
      (nhds (-1)) := by
  sorry

/-- §27.11 after 27.11.15, the prime number theorem for arithmetic progressions: for
`(h, k) = 1`, `k > 0`, the number of primes `p ≤ x` with `p ≡ h (mod k)` is asymptotic to
`x/(φ(k) ln x)`. -/
@[dlmf 27.11]
theorem primeCounting_ap_isEquivalent {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) :
    (fun x : ℝ ↦ (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ h [MOD k])).card : ℝ)) ~[atTop]
      fun x ↦ x / (k.totient * Real.log x) :=
  -- TauCeti's natural-density Chebotarev theorem for `ℚ(ζ_k)`, via
  -- `DLMFMathlib.NumberTheory.PrimeNumberTheorem`
  Nat.card_primesLE_modEq_isEquivalent hk hhk

end DLMF.NumberTheory

end
