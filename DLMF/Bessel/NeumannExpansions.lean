/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Hypergeometric.Basic.Pochhammer
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Neumann expansions in Bessel functions

A Neumann series `∑ₖ aₖ J_{ν+nₖ}(z)` (or with `I`) is, writing
`J_{ν+n}(z) = (z/2)^ν (z/2)^n ₀F̃₁(;ν+n+1;-(z/2)²)`, a double series in `(k, m)`; this file
rearranges it into a power series and gives the power Neumann coefficients.

## Main definitions

* `neumannTerm`: the term `(k, m)` of the double series of a Neumann-type series.
* `neumannCoeff`: the power-series coefficients for `eₖ = 2k`.
* `powerNeumannCoeff`: the coefficients of Neumann's expansion of `(z/2)^λ`.

## Main results

* `exists_norm_recip_Gamma_add_nat_le`, `exists_norm_regularized0F1Coeff_le`: `|1/Γ(c+n)| ≤
  C 2ⁿ/n!` uniformly in `n` for every `c`, and the resulting bound on the `₀F̃₁` coefficients,
  uniform in the integer shift of the order.
* `hasSum_neumann`: under `∑ₖ |aₖ| |w|^{eₖ} 2^{nₖ}/nₖ! < ∞` the double series is absolutely
  summable and the Neumann series is its sum (rearrangement theorem).
* `hasSum_neumannCoeff`: for `eₖ = 2k` the sum is a power series whose coefficients are finite
  antidiagonal convolutions.
* `hasSum_besselJ_neumann`, `hasSum_besselI_neumann`: the corresponding statements for
  `∑ₖ aₖ (z/2)^{pₖ} J_{ν+nₖ}(z)` and `I`, with `pₖ + nₖ = 2k`.
* `differentiable_neumann`: Neumann series are entire.
* `neumannCoeff_lommel`: the coefficient identity behind the Lommel-type Neumann series.
-/

public noncomputable section

open Complex Finset
open scoped Real Nat Topology

namespace DLMF.Bessel

/-- Lower bound `i! |Γ(s)| ≤ |Γ(s+i)|` for `Re s ≥ 1`. -/
theorem norm_Gamma_add_nat_ge {s : ℂ} (hs : 1 ≤ s.re) (i : ℕ) :
    (i ! : ℝ) * ‖Gamma s‖ ≤ ‖Gamma (s + i)‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hne : s + i ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul, Nat.factorial_succ,
      Nat.cast_mul]
    have h1 : ((i:ℝ) + 1) ≤ ‖s + i‖ := by
      have := Complex.re_le_norm (s + i); simp at this; linarith
    calc ((i + 1 : ℕ) : ℝ) * i ! * ‖Gamma s‖ = ((i:ℝ) + 1) * (i ! * ‖Gamma s‖) := by
          push_cast; ring
      _ ≤ ‖s + i‖ * ‖Gamma (s + i)‖ := by
          gcongr

/-- Uniform reciprocal-Gamma bound `|1/Γ(c+n)| ≤ C 2ⁿ/n!` for every `c` (zeros of `1/Γ`
included). -/
theorem exists_norm_recip_Gamma_add_nat_le (c : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(Gamma (c + n))⁻¹‖ ≤ C * (2 ^ n / n !) := by
  set N : ℕ := ⌈1 - c.re⌉₊
  set s : ℂ := c + N
  have hs : 1 ≤ s.re := by
    have := Nat.le_ceil (1 - c.re); simp [s]; linarith
  have hGs : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hGs' : 0 < ‖Gamma s‖ := norm_pos_iff.mpr hGs
  set M : ℝ := ‖Gamma s‖⁻¹ + ∑ i ∈ range N, ‖(Gamma (c + i))⁻¹‖
  have hM0 : 0 ≤ M := by positivity
  refine ⟨N ! * M, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have h1 : ‖(Gamma (c + n))⁻¹‖ ≤ M := by
      have : ‖(Gamma (c + n))⁻¹‖ ≤ ∑ i ∈ range N, ‖(Gamma (c + i))⁻¹‖ :=
        Finset.single_le_sum (f := fun i : ℕ => ‖(Gamma (c + i))⁻¹‖)
          (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)
      linarith [inv_nonneg.mpr hGs'.le]
    have h2 : (1:ℝ) ≤ N ! * (2 ^ n / n !) := by
      have hf : (n ! : ℝ) ≤ N ! := by exact_mod_cast Nat.factorial_le hn.le
      have hp : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [Nat.factorial_pos n]
    calc ‖(Gamma (c + n))⁻¹‖ ≤ M * 1 := by simpa using h1
      _ ≤ M * (N ! * (2 ^ n / n !)) := by gcongr
      _ = N ! * M * (2 ^ n / n !) := by ring
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hci : c + ((N + i : ℕ) : ℂ) = s + i := by simp [s]; ring
    rw [hci, norm_inv]
    have hb := norm_Gamma_add_nat_ge hs i
    have hfi : (0:ℝ) < i ! := by exact_mod_cast Nat.factorial_pos i
    have hch : ((N + i)! : ℝ) = (N + i).choose N * N ! * i ! := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N i)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this.symm
    have hc2 : ((N + i).choose N : ℝ) ≤ 2 ^ (N + i) := by
      exact_mod_cast Nat.choose_le_two_pow (N + i) N
    have hpos : 0 < ‖Gamma (s + i)‖ := lt_of_lt_of_le (by positivity) hb
    rw [inv_le_iff_one_le_mul₀ hpos]
    have hMs : ‖Gamma s‖⁻¹ ≤ M := by
      have : 0 ≤ ∑ i ∈ range N, ‖(Gamma (c + i))⁻¹‖ := sum_nonneg fun i _ => norm_nonneg _
      simp only [M]; linarith
    rw [hch]
    have key : (1:ℝ) ≤ ‖Gamma s‖⁻¹ * (N ! * (2 ^ (N + i) / ((N + i).choose N * N ! * i !)))
        * (i ! * ‖Gamma s‖) := by
      have hcpos : (0:ℝ) < (N + i).choose N := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right N i)
      field_simp
      exact hc2
    calc (1:ℝ) ≤ ‖Gamma s‖⁻¹ * (N ! * (2 ^ (N + i) / ((N + i).choose N * N ! * i !)))
        * (i ! * ‖Gamma s‖) := key
      _ ≤ M * (N ! * (2 ^ (N + i) / ((N + i).choose N * N ! * i !))) * ‖Gamma (s + i)‖ := by
        gcongr
      _ = _ := by ring

/-- The `₀F̃₁` coefficients `1/(m! Γ(ν+n+1+m))` are bounded by `C (2ⁿ/n!) (2ᵐ/m!)`, uniformly
in the integer shift `n` of the order. -/
theorem exists_norm_regularized0F1Coeff_le (ν : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ‖regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + n + 1} m‖ ≤
        C * (2 ^ n / n !) * (2 ^ m / m !) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_recip_Gamma_add_nat_le (ν + 1)
  refine ⟨C, hC0, fun n m => ?_⟩
  rw [regularizedHGFunCoeff_empty,
    show ν + n + 1 + m = (ν + 1) + ((n + m : ℕ) : ℂ) by push_cast; ring,
    one_div, mul_inv, norm_mul, norm_inv, Complex.norm_natCast]
  have h := hC (n + m)
  have hf : (n ! : ℝ) * m ! ≤ (n + m)! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add n m)
  have hm1 : ((m ! : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hnm : C * (2 ^ (n + m) / (n + m)!) ≤ C * (2 ^ n / n !) * (2 ^ m / m !) := by
    rw [mul_assoc, div_mul_div_comm, ← pow_add]
    gcongr
  calc ((m ! : ℝ))⁻¹ * ‖(Gamma ((ν + 1) + ((n + m : ℕ) : ℂ)))⁻¹‖
      ≤ 1 * (C * (2 ^ (n + m) / (n + m)!)) := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hnm

/-- The term `(k, m)` of the double series of a Neumann-type series
`∑ₖ aₖ w^{eₖ} ₀F̃₁(;ν+nₖ+1;σw²)`. -/
@[expose]
def neumannTerm (ν σ w : ℂ) (a : ℕ → ℂ) (n e : ℕ → ℕ) (p : ℕ × ℕ) : ℂ :=
  a p.1 * w ^ e p.1 * (regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + n p.1 + 1} p.2 *
      (σ * w ^ 2) ^ p.2)

/-- Absolute summability of the Neumann double series under
`∑ₖ |aₖ| |w|^{eₖ} 2^{nₖ}/nₖ! < ∞`. -/
theorem summable_norm_neumannTerm (ν σ w : ℂ) (a : ℕ → ℂ) (n e : ℕ → ℕ)
    (ha : Summable fun k => ‖a k‖ * ‖w‖ ^ e k * (2 ^ n k / (n k)!)) :
    Summable fun p => ‖neumannTerm ν σ w a n e p‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_regularized0F1Coeff_le ν
  have hg : Summable fun m : ℕ => (2 * (‖σ‖ * ‖w‖ ^ 2)) ^ m / m ! :=
    Real.summable_pow_div_factorial _
  have hprod := (ha.mul_of_nonneg hg (fun k => by positivity) (fun m => by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod
  simp only [neumannTerm, norm_mul, norm_pow]
  have h := hC (n p.1) p.2
  calc ‖a p.1‖ * ‖w‖ ^ e p.1 * (‖regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + ↑(n p.1) + 1} p.2‖ *
        (‖σ‖ * ‖w‖ ^ 2) ^ p.2)
      ≤ ‖a p.1‖ * ‖w‖ ^ e p.1 * (C * (2 ^ n p.1 / (n p.1)!) * (2 ^ p.2 / p.2 !) *
        (‖σ‖ * ‖w‖ ^ 2) ^ p.2) := by gcongr
    _ = C * (‖a p.1‖ * ‖w‖ ^ e p.1 * (2 ^ n p.1 / (n p.1)!) *
        ((2 * (‖σ‖ * ‖w‖ ^ 2)) ^ p.2 / p.2 !)) := by rw [mul_pow]; ring

/-- Inner sums of the Neumann double series. -/
theorem hasSum_neumannTerm_inner (ν σ w : ℂ) (a : ℕ → ℂ) (n e : ℕ → ℕ) (k : ℕ) :
    HasSum (fun m => neumannTerm ν σ w a n e (k, m))
      (a k * w ^ e k * regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2)) :=
  ((hasFPowerSeriesOnBall_regularized0F1 _).hasSum_mul_pow (by simp)).mul_left _

/-- **Neumann rearrangement**: under absolute convergence, the Neumann series equals the
sum of its double series. -/
theorem hasSum_neumann (ν σ w : ℂ) (a : ℕ → ℂ) (n e : ℕ → ℕ)
    (ha : Summable fun k => ‖a k‖ * ‖w‖ ^ e k * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * w ^ e k * regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2))
      (∑' p, neumannTerm ν σ w a n e p) :=
  (summable_norm_neumannTerm ν σ w a n e ha).of_norm.hasSum.prod_fiberwise
    (hasSum_neumannTerm_inner ν σ w a n e)

/-- Coefficient of `w^{2j}` in a Neumann series with `eₖ = 2k`. -/
@[expose]
def neumannCoeff (ν σ : ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ) (j : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal j, a p.1 * σ ^ p.2 * regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + n p.1 + 1} p.2

/-- **Neumann series as a power series** (`eₖ = 2k`): the coefficients are finite convolutions. -/
theorem hasSum_neumannCoeff (ν σ w : ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ)
    (ha : Summable fun k => ‖a k‖ * ‖w‖ ^ (2 * k) * (2 ^ n k / (n k)!)) :
    HasSum (fun j => neumannCoeff ν σ a n j * w ^ (2 * j))
      (∑' p, neumannTerm ν σ w a n (fun k => 2 * k) p) := by
  have hs := (summable_norm_neumannTerm ν σ w a n (fun k => 2 * k) ha).of_norm.hasSum
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff] at hs
  refine hs.sigma fun j => ?_
  convert hasSum_fintype _ using 1
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal j)
    (fun p => neumannTerm ν σ w a n (fun k => 2 * k) p), neumannCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  simp only [neumannTerm, ← hp, mul_pow, ← pow_mul]
  ring

/-- Partial fractions for the reciprocal shifted factorial:
`∑_{k+m=j} (-1)^m/(k! m! (x+k)) = (-1)^j / ∏_{i ≤ j} (x+i)`. -/
theorem sum_antidiagonal_neg_one_pow_div_add (j : ℕ) {x : ℂ} (hx : ∀ i : ℕ, x + i ≠ 0) :
    ∑ p ∈ antidiagonal j, (-1 : ℂ) ^ p.2 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1)) =
      (-1) ^ j / ∏ i ∈ range (j + 1), (x + i) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hx1 : ∀ i : ℕ, x + 1 + i ≠ 0 := fun i => by
      simpa [add_assoc, add_comm (1:ℂ)] using hx (i + 1)
    have hj : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
    have hsplit : ((j : ℂ) + 1) * ∑ p ∈ antidiagonal (j + 1),
        (-1 : ℂ) ^ p.2 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1)) =
        ∑ p ∈ antidiagonal (j + 1), (-1 : ℂ) ^ p.2 * p.1 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1)) +
        ∑ p ∈ antidiagonal (j + 1), (-1 : ℂ) ^ p.2 * p.2 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      have : ((j : ℂ) + 1) = p.1 + p.2 := by exact_mod_cast hp.symm
      rw [this]; ring
    have h1 : ∑ p ∈ antidiagonal (j + 1), (-1 : ℂ) ^ p.2 * p.1 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1))
        = ∑ p ∈ antidiagonal j, (-1 : ℂ) ^ p.2 / ((p.1 ! : ℂ) * p.2 ! * (x + 1 + p.1)) := by
      rw [Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
      refine sum_congr rfl fun p _ => ?_
      rw [Nat.factorial_succ]
      have h := hx1 p.1
      have hf : (p.1 ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (p.2 ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [show x + ((p.1 : ℂ) + 1) = x + 1 + p.1 by ring]
      field_simp
    have h2 : ∑ p ∈ antidiagonal (j + 1), (-1 : ℂ) ^ p.2 * p.2 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1))
        = -∑ p ∈ antidiagonal j, (-1 : ℂ) ^ p.2 / ((p.1 ! : ℂ) * p.2 ! * (x + p.1)) := by
      rw [Nat.sum_antidiagonal_succ', ← sum_neg_distrib]
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
      refine sum_congr rfl fun p _ => ?_
      rw [Nat.factorial_succ]
      have h := hx p.1
      have hf : (p.1 ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (p.2 ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
      ring
    rw [h1, h2, ih hx1, ih hx] at hsplit
    have hP : ∏ i ∈ range (j + 1 + 1), (x + i) = x * ∏ i ∈ range (j + 1), (x + 1 + i) := by
      rw [prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
      rw [mul_comm]; congr 1
      exact prod_congr rfl fun i _ => by ring
    have hP' : ∏ i ∈ range (j + 1 + 1), (x + i) = (∏ i ∈ range (j + 1), (x + i)) *
        (x + (j + 1)) := by
      rw [prod_range_succ]; push_cast; ring
    have hA : ∏ i ∈ range (j + 1), (x + i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hx i
    have hB : ∏ i ∈ range (j + 1), (x + 1 + i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hx1 i
    have hx0 : x ≠ 0 := by simpa using hx 0
    have hxj : x + (j + 1) ≠ 0 := by simpa using hx (j + 1)
    apply mul_left_cancel₀ hj
    rw [hsplit]
    have e1 : (∏ i ∈ range (j + 1), (x + 1 + i)) = (∏ i ∈ range (j + 1 + 1), (x + i)) / x := by
      rw [hP]; field_simp
    have e2 : (∏ i ∈ range (j + 1), (x + i)) = (∏ i ∈ range (j + 1 + 1), (x + i)) /
        (x + (j + 1)) := by
      rw [hP']; field_simp
    have hC : ∏ i ∈ range (j + 1 + 1), (x + i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hx i
    rw [e1, e2]
    field_simp
    ring

/-- Summand of Neumann's expansion of a power, in range form. -/
@[expose]
def powerNeumannSummand (l : ℂ) (j k : ℕ) : ℂ :=
  (-1) ^ (j - k) * (l + 2 * k) * Gamma (l + k) /
      ((k ! : ℂ) * ((j - k) ! : ℂ) * Gamma (l + j + k + 1))

/-- `Γ(λ+n) ≠ 0` for `λ ∉ -ℕ`. -/
theorem Gamma_add_nat_ne_zero_of_ne {l : ℂ} (hl : ∀ n : ℕ, l ≠ -n) (n : ℕ) : Gamma (l + n) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m h => hl (m + n) ?_
  push_cast; linear_combination h

/-- `λ+n ≠ 0` for `λ ∉ -ℕ`. -/
theorem add_nat_ne_zero_of_ne {l : ℂ} (hl : ∀ n : ℕ, l ≠ -n) (n : ℕ) : l + n ≠ 0 := fun h =>
  hl n (by linear_combination h)

/-- Closed partial sums of `powerNeumannSummand`. -/
theorem sum_range_powerNeumannSummand {l : ℂ} (hl : ∀ n : ℕ, l ≠ -n) (K e : ℕ) :
    ∑ k ∈ range (K + 1), powerNeumannSummand l (K + 1 + e) k =
      (-1) ^ (e + 1) * Gamma (l + K + 1) /
        (((K + 1 + e : ℕ) : ℂ) * (K ! : ℂ) * (e ! : ℂ) * Gamma (l + 2 * K + 2 + e)) := by
  induction K generalizing e with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, powerNeumannSummand, Nat.sub_zero,
      Nat.cast_zero, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have h0 := add_nat_ne_zero_of_ne hl 0
    have hG := Gamma_add_nat_ne_zero_of_ne hl 0
    have hG2 := Gamma_add_nat_ne_zero_of_ne hl (e + 2)
    simp only [Nat.cast_zero, add_zero] at h0 hG
    rw [show l + ((1 + e : ℕ) : ℂ) + 1 = l + ((e + 2 : ℕ) : ℂ) by push_cast; ring,
      show l + 2 + (e : ℂ) = l + ((e + 2 : ℕ) : ℂ) by push_cast; ring,
      Complex.Gamma_add_one _ h0, show 1 + e = e + 1 by ring, Nat.factorial_succ]
    have hf : (e ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  | succ K ih =>
    rw [sum_range_succ, show K + 1 + 1 + e = K + 1 + (e + 1) by ring, ih (e + 1)]
    simp only [powerNeumannSummand]
    rw [show K + 1 + (e + 1) - (K + 1) = e + 1 by omega]
    have hf1 : (K ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.factorial_succ]
    push_cast
    have h1 : l + K + 1 ≠ 0 := by
      have := add_nat_ne_zero_of_ne hl (K + 1); push_cast at this; rwa [← add_assoc] at this
    have h2 : l + 2 * K + 3 + e ≠ 0 := by
      have := add_nat_ne_zero_of_ne hl (2 * K + 3 + e); push_cast at this
      rwa [← add_assoc, ← add_assoc] at this
    have hg : Gamma (l + K + 1) ≠ 0 := by
      have := Gamma_add_nat_ne_zero_of_ne hl (K + 1); push_cast at this; rwa [← add_assoc] at this
    have hG : Gamma (l + 2 * K + 3 + e) ≠ 0 := by
      have := Gamma_add_nat_ne_zero_of_ne hl (2 * K + 3 + e); push_cast at this
      rwa [← add_assoc, ← add_assoc] at this
    rw [show l + ((K : ℂ) + 1) = l + K + 1 by ring,
      show l + 2 * (K : ℂ) + 2 + ((e : ℂ) + 1) = l + 2 * K + 3 + e by ring,
      show l + ((K : ℂ) + 1 + ((e : ℂ) + 1)) + ((K : ℂ) + 1) + 1 = (l + 2 * K + 3 + e) + 1 by ring,
      show l + 2 * ((K : ℂ) + 1) + 2 + (e : ℂ) = (l + 2 * K + 3 + e) + 1 by ring,
      Complex.Gamma_add_one _ h1, Complex.Gamma_add_one _ h2]
    generalize Gamma (l + K + 1) = g at hg ⊢
    generalize Gamma (l + 2 * K + 3 + e) = G at hG ⊢
    have hf2 : (e ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hK : (K : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero K
    have he : (e : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero e
    have hKe : (K : ℂ) + 1 + ((e : ℂ) + 1) ≠ 0 := by
      have := Nat.cast_add_one_ne_zero (R := ℂ) (K + 1 + e); push_cast at this
      rwa [show (K : ℂ) + 1 + e + 1 = K + 1 + (e + 1) by ring] at this
    rw [div_add_div _ _ (by simp [*]) (by simp [*]), div_eq_div_iff (by simp [*]) (by simp [*])]
    ring

/-- Coefficients of Neumann's expansion of `(z/2)^λ` in Bessel functions. -/
@[expose]
def powerNeumannCoeff (l : ℂ) (k : ℕ) : ℂ := (l + 2 * k) * Gamma (l + k) / k !

/-- The convolution identity behind Neumann's expansion of a power:
`∑_{k+m=j} (λ+2k)Γ(λ+k)/k! · (-1)^m/(m! Γ(λ+2k+m+1)) = δ_{j0}`. -/
theorem neumannCoeff_powerNeumannCoeff {l : ℂ} (hl : ∀ n : ℕ, l ≠ -n) (j : ℕ) :
    neumannCoeff l (-1) (powerNeumannCoeff l) (fun k => 2 * k) j = if j = 0 then 1 else 0 := by
  have hterm : ∀ k ∈ range (j + 1), powerNeumannCoeff l k * (-1) ^ (j - k) *
      regularizedHGFunCoeff (∅ : Multiset ℂ) {l + ((2 * k : ℕ) : ℂ) + 1} (j - k) =
      powerNeumannSummand l j k := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [regularizedHGFunCoeff_empty, powerNeumannCoeff, powerNeumannSummand]
    rw [show l + ((2 * k : ℕ) : ℂ) + 1 + ((j - k : ℕ) : ℂ) = l + j + k + 1 by
      push_cast [Nat.cast_sub hkj]; ring]
    field_simp
  rw [neumannCoeff, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_congr rfl hterm]
  rcases j with _ | J
  · simp only [zero_add, range_one, sum_singleton, powerNeumannSummand, Nat.sub_zero,
      Nat.cast_zero, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul,
      ite_true]
    have h0 := add_nat_ne_zero_of_ne hl 0
    have hG := Gamma_add_nat_ne_zero_of_ne hl 0
    simp only [Nat.cast_zero, add_zero] at h0 hG
    rw [Complex.Gamma_add_one _ h0]
    field_simp
  · rw [sum_range_succ, show J + 1 = J + 1 + 0 by rfl, sum_range_powerNeumannSummand hl J 0]
    simp only [powerNeumannSummand, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, add_zero, one_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.cast_zero, Nat.cast_add]
    have h1 : l + 2 * J + 2 ≠ 0 := by
      have := add_nat_ne_zero_of_ne hl (2 * J + 2); push_cast at this
      rwa [← add_assoc] at this
    have hg : Gamma (l + J + 1) ≠ 0 := by
      have := Gamma_add_nat_ne_zero_of_ne hl (J + 1); push_cast at this
      rwa [← add_assoc] at this
    have hG : Gamma (l + 2 * J + 2) ≠ 0 := by
      have := Gamma_add_nat_ne_zero_of_ne hl (2 * J + 2); push_cast at this
      rwa [← add_assoc] at this
    rw [Nat.factorial_succ]
    push_cast
    rw [show l + ((J : ℂ) + 1) + ((J : ℂ) + 1) + 1 = (l + 2 * J + 2) + 1 by ring,
      Complex.Gamma_add_one _ h1, show l + ((J : ℂ) + 1) = l + J + 1 by ring]
    generalize Gamma (l + J + 1) = g at hg ⊢
    generalize Gamma (l + 2 * J + 2) = G at hG ⊢
    have hf : (J ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hJ : (J : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero J
    rw [div_add_div _ _ (by simp [*]) (by simp [*]), div_eq_iff (by simp [*])]
    ring

/-- The Bessel operator `z²D² + zD + z² - ν²` at the level of Neumann coefficients: with
`a + b = λ`, multiplying `cₖ` by `(k+a)(k+b)` corresponds to the recurrence
`(j+1+a)(j+1+b) T_{j+1} + T_j`. -/
theorem neumannCoeff_bessel_recurrence {l a b : ℂ} (hab : a + b = l) (c : ℕ → ℂ) (j : ℕ) :
    (j + 1 + a) * (j + 1 + b) * neumannCoeff l (-1) c (fun k => 2 * k) (j + 1) +
        neumannCoeff l (-1) c (fun k => 2 * k) j =
      neumannCoeff l (-1) (fun k => (k + a) * (k + b) * c k) (fun k => 2 * k) (j + 1) := by
  simp only [neumannCoeff]
  rw [Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ', mul_add, add_assoc,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  congr 1
  · ring
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hr := regularized0F1_coeff_recurrence (l + ((2 * p.1 : ℕ) : ℂ) + 1) p.2
  push_cast at hr ⊢
  have hj : (j : ℂ) = p.1 + p.2 := by exact_mod_cast hp.symm
  rw [← hr, hj, ← hab]
  ring

/-- Lommel-type Neumann coefficients: with `a + b = λ`,
`∑_{k+m=j} (λ+2k)Γ(λ+k)/(k!(k+a)(k+b)) · (-1)^m/(m!Γ(λ+2k+m+1)) = (-1)^j/∏_{i≤j}(i+a)(i+b)`. -/
theorem neumannCoeff_lommel {l a b : ℂ} (hab : a + b = l) (hl : ∀ n : ℕ, l ≠ -n)
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (hb : ∀ n : ℕ, (n : ℂ) + b ≠ 0) (j : ℕ) :
    neumannCoeff l (-1) (fun k => powerNeumannCoeff l k / ((k + a) * (k + b))) (fun k => 2 * k) j =
      (-1) ^ j / ∏ i ∈ range (j + 1), ((i + a) * (i + b)) := by
  induction j with
  | zero =>
    simp only [neumannCoeff, Finset.Nat.antidiagonal_zero, sum_singleton, powerNeumannCoeff,
      regularizedHGFunCoeff_empty, zero_add, range_one, prod_singleton]
    have h0 := add_nat_ne_zero_of_ne hl 0
    have hG := Gamma_add_nat_ne_zero_of_ne hl 0
    have ha0 := ha 0
    simp only [Nat.cast_zero, add_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one]
      at h0 hG ha0 ⊢
    rw [Complex.Gamma_add_one _ h0]
    have hb0 := hb 0
    simp only [Nat.cast_zero, zero_add] at hb0
    field_simp
  | succ j ih =>
    have hrec := neumannCoeff_bessel_recurrence hab
      (fun k => powerNeumannCoeff l k / ((k + a) * (k + b))) j
    have hfun : (fun k : ℕ => ((k : ℂ) + a) * (k + b) *
        (powerNeumannCoeff l k / ((k + a) * (k + b)))) = powerNeumannCoeff l := by
      funext k
      have := ha k; have := hb k
      field_simp
    rw [hfun, neumannCoeff_powerNeumannCoeff hl,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero j)), ih] at hrec
    have hA : ((j : ℂ) + 1 + a) * (j + 1 + b) ≠ 0 := by
      have h1 := ha (j + 1); have h2 := hb (j + 1); push_cast at h1 h2
      exact mul_ne_zero h1 h2
    have hP : ∏ i ∈ range (j + 1), (((i : ℂ) + a) * (i + b)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (ha i) (hb i)
    rw [prod_range_succ, pow_succ]
    push_cast
    rw [eq_div_iff (mul_ne_zero hP hA)]
    have := eq_neg_of_add_eq_zero_left hrec
    calc _ = (∏ i ∈ range (j + 1), (((i : ℂ) + a) * (i + b))) *
          (((j : ℂ) + 1 + a) * (j + 1 + b) *
            neumannCoeff l (-1) (fun k => powerNeumannCoeff l k / ((k + a) * (k + b)))
              (fun k => 2 * k) (j + 1)) := by ring
      _ = _ := by rw [this]; field_simp

/-- `J_{ν+n}(z) = (z/2)^ν (z/2)^n ₀F̃₁(;ν+n+1;-(z/2)²)` for `z ≠ 0`. -/
theorem besselJ_add_nat {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (n : ℕ) :
    besselJ (ν + n) z = (z / 2) ^ ν * ((z / 2) ^ n *
      regularizedHGFun (∅ : Multiset ℂ) {ν + n + 1} (-1 * (z / 2) ^ 2)) := by
  rw [besselJ_eq_regularized, cpow_add _ _ (div_ne_zero hz two_ne_zero), cpow_natCast,
    show -(z ^ 2 / 4) = -1 * (z / 2) ^ 2 by ring]
  ring

/-- `I_{ν+n}(z) = (z/2)^ν (z/2)^n ₀F̃₁(;ν+n+1;(z/2)²)` for `z ≠ 0`. -/
theorem besselI_add_nat {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (n : ℕ) :
    besselI (ν + n) z = (z / 2) ^ ν * ((z / 2) ^ n *
      regularizedHGFun (∅ : Multiset ℂ) {ν + n + 1} (1 * (z / 2) ^ 2)) := by
  rw [besselI, cpow_add _ _ (div_ne_zero hz two_ne_zero), cpow_natCast,
    show z ^ 2 / 4 = 1 * (z / 2) ^ 2 by ring]
  ring

/-- A Neumann series with `eₖ = 2k` sums to the power series of its convolution coefficients. -/
theorem hasSum_neumann_tsum (ν σ w : ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ)
    (ha : Summable fun k => ‖a k‖ * ‖w‖ ^ (2 * k) * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * w ^ (2 * k) *
        regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2))
      (∑' j, neumannCoeff ν σ a n j * w ^ (2 * j)) := by
  rw [(hasSum_neumannCoeff ν σ w a n ha).tsum_eq]
  exact hasSum_neumann ν σ w a n (fun k => 2 * k) ha

/-- **Neumann series of `J` as a power series.** If `pₖ + nₖ = 2k` and
`∑ₖ |aₖ| |z/2|^{2k} 2^{nₖ}/nₖ! < ∞`, then
`∑ₖ aₖ (z/2)^{pₖ} J_{ν+nₖ}(z) = (z/2)^ν ∑ⱼ bⱼ (z/2)^{2j}` with
`bⱼ = ∑_{k+m=j} aₖ (-1)^m/(m! Γ(ν+nₖ+m+1))`. -/
theorem hasSum_besselJ_neumann {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (a : ℕ → ℂ) (p n : ℕ → ℕ)
    (hpn : ∀ k, p k + n k = 2 * k)
    (ha : Summable fun k => ‖a k‖ * ‖z / 2‖ ^ (2 * k) * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * (z / 2) ^ p k * besselJ (ν + n k) z)
      ((z / 2) ^ ν * ∑' j, neumannCoeff ν (-1) a n j * (z / 2) ^ (2 * j)) := by
  convert (hasSum_neumann_tsum ν (-1) (z / 2) a n ha).mul_left ((z / 2) ^ ν) using 1
  funext k
  rw [besselJ_add_nat hz, ← hpn k, pow_add]
  ring

/-- **Neumann series of `I` as a power series**, the analogue of `hasSum_besselJ_neumann`. -/
theorem hasSum_besselI_neumann {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (a : ℕ → ℂ) (p n : ℕ → ℕ)
    (hpn : ∀ k, p k + n k = 2 * k)
    (ha : Summable fun k => ‖a k‖ * ‖z / 2‖ ^ (2 * k) * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * (z / 2) ^ p k * besselI (ν + n k) z)
      ((z / 2) ^ ν * ∑' j, neumannCoeff ν 1 a n j * (z / 2) ^ (2 * j)) := by
  convert (hasSum_neumann_tsum ν 1 (z / 2) a n ha).mul_left ((z / 2) ^ ν) using 1
  funext k
  rw [besselI_add_nat hz, ← hpn k, pow_add]
  ring

/-- Comparison form of `hasSum_besselJ_neumann`: identify the coefficients with those of a
known power series. -/
theorem hasSum_besselJ_neumann_of_coeff {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (a : ℕ → ℂ)
    (p n : ℕ → ℕ) (hpn : ∀ k, p k + n k = 2 * k)
    (ha : Summable fun k => ‖a k‖ * ‖z / 2‖ ^ (2 * k) * (2 ^ n k / (n k)!))
    (b : ℕ → ℂ) (hb : ∀ j, neumannCoeff ν (-1) a n j = b j) :
    HasSum (fun k => a k * (z / 2) ^ p k * besselJ (ν + n k) z)
      ((z / 2) ^ ν * ∑' j, b j * (z / 2) ^ (2 * j)) := by
  simpa only [hb] using hasSum_besselJ_neumann hz ν a p n hpn ha

/-- **Holomorphy of Neumann series**: under the summability condition for every radius, the
Neumann series is an entire function of `w`. -/
theorem differentiable_neumann (ν σ : ℂ) (a : ℕ → ℂ) (n e : ℕ → ℕ)
    (ha : ∀ r : ℝ, Summable fun k => ‖a k‖ * r ^ e k * (2 ^ n k / (n k)!)) :
    Differentiable ℂ (fun w => ∑' k, a k * w ^ e k *
      regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2)) := by
  intro w₀
  obtain ⟨C, hC0, hC⟩ := exists_norm_regularized0F1Coeff_le ν
  set R : ℝ := ‖w₀‖ + 1
  have hR : 0 ≤ R := by positivity
  set T : ℝ := ∑' m : ℕ, (2 * (‖σ‖ * R ^ 2)) ^ m / (m ! : ℝ)
  have hT := Real.summable_pow_div_factorial (2 * (‖σ‖ * R ^ 2))
  have hu : Summable fun k => ‖a k‖ * R ^ e k * (2 ^ n k / (n k)!) * C * T :=
    ((ha R).mul_right C).mul_right T
  have hbound : ∀ k, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖a k * w ^ e k *
      regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2)‖ ≤
        ‖a k‖ * R ^ e k * (2 ^ n k / (n k)!) * C * T := by
    intro k w hw
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    have hs := (hasFPowerSeriesOnBall_regularized0F1 (ν + n k + 1)).hasSum_mul_pow
      (z := σ * w ^ 2) (by simp)
    have hF : ‖regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2)‖ ≤
        C * (2 ^ n k / (n k)!) * T := by
      refine hs.norm_le_of_bounded ((hT.hasSum).mul_left (C * (2 ^ n k / (n k)!))) fun m => ?_
      rw [norm_mul, norm_pow, norm_mul, norm_pow]
      calc ‖regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + n k + 1} m‖ * (‖σ‖ * ‖w‖ ^ 2) ^ m
          ≤ C * (2 ^ n k / (n k)!) * (2 ^ m / m !) * (‖σ‖ * R ^ 2) ^ m := by
            gcongr
            exact hC (n k) m
        _ = C * (2 ^ n k / (n k)!) * ((2 * (‖σ‖ * R ^ 2)) ^ m / m !) := by
            rw [mul_pow]; ring_nf
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖a k‖ * ‖w‖ ^ e k * ‖regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2)‖
        ≤ ‖a k‖ * R ^ e k * (C * (2 ^ n k / (n k)!) * T) := by gcongr
      _ = _ := by ring
  have hdiff : ∀ k, DifferentiableOn ℂ (fun w => a k * w ^ e k *
      regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2)) (Metric.ball 0 R) := by
    intro k
    have hF : Differentiable ℂ (regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1}) :=
      fun x => (analyticAt_regularized0F1 _ x).differentiableAt
    exact ((differentiable_const _).mul (differentiable_pow _)).mul
      (hF.comp (differentiable_const _ |>.mul (differentiable_pow 2))) |>.differentiableOn
  have h := differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hbound
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

/-- A uniform bound for `1/(n+c)` (with `1/0 = 0`). -/
theorem exists_norm_recip_nat_add_le (c : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖((n : ℂ) + c)⁻¹‖ ≤ B := by
  set N : ℕ := ⌈‖c‖⌉₊ + 1
  refine ⟨1 + ∑ i ∈ range N, ‖((i : ℂ) + c)⁻¹‖, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have : ‖((n : ℂ) + c)⁻¹‖ ≤ ∑ i ∈ range N, ‖((i : ℂ) + c)⁻¹‖ :=
      Finset.single_le_sum (f := fun i : ℕ => ‖((i : ℂ) + c)⁻¹‖)
        (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)
    linarith
  · have hN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hc' : ‖c‖ + 1 ≤ N := by
      have := Nat.le_ceil ‖c‖; simp only [N]; push_cast; linarith
    have h1 : 1 ≤ ‖(n : ℂ) + c‖ := by
      have := norm_add_le ((n : ℂ) + c) (-c)
      simp only [add_neg_cancel_right, Complex.norm_natCast, norm_neg] at this
      linarith
    have : ‖((n : ℂ) + c)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
    have : 0 ≤ ∑ i ∈ range N, ‖((i : ℂ) + c)⁻¹‖ := sum_nonneg fun i _ => norm_nonneg _
    linarith

/-- Growth bound `|Γ(c+n)| ≤ C 2ⁿ n!`, uniformly in `n`, for every `c`. -/
theorem exists_norm_Gamma_add_nat_le (c : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖Gamma (c + n)‖ ≤ C * (2 ^ n * n !) := by
  set N : ℕ := ⌈1 - c.re⌉₊
  set s : ℂ := c + N
  have hs : 1 ≤ s.re := by
    have := Nat.le_ceil (1 - c.re); simp [s]; linarith
  set M : ℕ := ⌈‖s‖⌉₊
  have hM : ‖s‖ ≤ M := Nat.le_ceil _
  have hstep : ∀ i : ℕ, ‖Gamma (s + i)‖ * M ! ≤ ‖Gamma s‖ * (M + i)! := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hne : s + i ≠ 0 := by
        intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul,
        show M + (i + 1) = (M + i) + 1 by ring, Nat.factorial_succ, Nat.cast_mul]
      have h1 : ‖s + i‖ ≤ ((M + i + 1 : ℕ) : ℝ) := by
        have := norm_add_le s (i : ℂ)
        simp only [Complex.norm_natCast] at this
        push_cast; linarith
      calc ‖s + ↑i‖ * ‖Gamma (s + ↑i)‖ * ↑M ! = ‖s + ↑i‖ * (‖Gamma (s + ↑i)‖ * ↑M !) := by ring
        _ ≤ ((M + i + 1 : ℕ) : ℝ) * (‖Gamma s‖ * (M + i)!) := by gcongr
        _ = _ := by ring
  refine ⟨‖Gamma s‖ * 2 ^ M + ∑ i ∈ range N, ‖Gamma (c + i)‖, by positivity, fun n => ?_⟩
  have hfac1 : (1 : ℝ) ≤ 2 ^ n * n ! := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hS0 : 0 ≤ ∑ i ∈ range N, ‖Gamma (c + i)‖ := sum_nonneg fun i _ => norm_nonneg _
  rcases lt_or_ge n N with hn | hn
  · have : ‖Gamma (c + n)‖ ≤ ∑ i ∈ range N, ‖Gamma (c + i)‖ :=
      Finset.single_le_sum (f := fun i : ℕ => ‖Gamma (c + i)‖)
        (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)
    have h0 : 0 ≤ ‖Gamma s‖ * 2 ^ M := by positivity
    nlinarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hci : c + ((N + i : ℕ) : ℂ) = s + i := by simp [s]; ring
    rw [hci]
    have hMi : ((M + i)! : ℝ) ≤ 2 ^ (M + i) * M ! * i ! := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right M i)
      rw [Nat.add_sub_cancel_left] at h
      have h2 : ((M + i).choose M : ℝ) ≤ 2 ^ (M + i) := by
        exact_mod_cast Nat.choose_le_two_pow (M + i) M
      rw [← h]; push_cast
      gcongr
    have hfM : (0 : ℝ) < M ! := by exact_mod_cast Nat.factorial_pos M
    have hb : ‖Gamma (s + i)‖ ≤ ‖Gamma s‖ * 2 ^ M * (2 ^ i * i !) := by
      have := hstep i
      rw [← le_div_iff₀ hfM] at this
      refine this.trans ?_
      rw [div_le_iff₀ hfM]
      calc ‖Gamma s‖ * ((M + i)! : ℝ) ≤ ‖Gamma s‖ * (2 ^ (M + i) * M ! * i !) := by gcongr
        _ = _ := by ring
    have hii : (2 : ℝ) ^ i * i ! ≤ 2 ^ (N + i) * (N + i)! := by
      gcongr
      · norm_num
      all_goals omega
    calc ‖Gamma (s + i)‖ ≤ ‖Gamma s‖ * 2 ^ M * (2 ^ i * i !) := hb
      _ ≤ ‖Gamma s‖ * 2 ^ M * (2 ^ (N + i) * (N + i)!) := by gcongr
      _ ≤ _ := by gcongr; linarith

end DLMF.Bessel

end
