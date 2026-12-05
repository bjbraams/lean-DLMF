/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Constants.BBPFamily
public import DLMF.Zeta.Basic.Polylog
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# BBP series as sums of polylogarithms

The root-of-unity evaluation of the BBP series `DLMF.Constants.bbpSeries` by polylogarithms in
Duverney, *An Introduction to Hypergeometric Functions*, Chapter 8, equations (8.98)–(8.99).
-/

public noncomputable section

open Complex Finset DLMF.Constants
open scoped Real

namespace DLMF.Zeta

/-- Grouping a convergent series over `ℕ` into consecutive blocks of length `h`. -/
theorem BBP.hasSum_blocks {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) (h : ℕ) [NeZero h] :
    HasSum (fun k : ℕ => ∑ r ∈ range h, f (h * k + r)) S := by
  have h' := ((Nat.divModEquiv h).symm.hasSum_iff (f := f)).mpr hf
  refine h'.prod_fiberwise fun k => ?_
  have := hasSum_fintype (fun r : Fin h => f (h * k + r))
  rw [Fin.sum_univ_eq_sum_range (fun r => f (h * k + r))] at this
  simpa [Nat.divModEquiv, mul_comm] using this

/-- The polylogarithm series converges on the open unit disc for natural order. -/
theorem BBP.hasSum_polylog {n : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z ^ (m + 1) / ((m : ℂ) + 1) ^ n) (polylog n z) := by
  rw [polylog_eq_polylogSeries_of_norm_lt_one _ hz, polylogSeries_natCast]
  refine Summable.hasSum ?_
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z‖) fun m => ?_
  rw [norm_div, norm_pow, norm_pow, pow_succ']
  have h1 : 1 ≤ ‖(m : ℂ) + 1‖ ^ n := by
    apply one_le_pow₀
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  exact div_le_self (by positivity) h1

/-- Orthogonality of the `h` rotated `h`-th roots: for `1 ≤ l ≤ h - 1` and `r < h`,
`Σ_{j<h} w_j^l w_j^{-(r+1)} = h [l = r + 1]` with `w_j = ω e^{2πij/h}`, `ω ≠ 0`. -/
theorem BBP.sum_rotated_pow {h : ℕ} (hh : 2 ≤ h) {ω : ℂ} (hω : ω ≠ 0) {l r : ℕ}
    (hl : l ∈ Icc 1 (h - 1)) (hr : r < h) :
    ∑ j ∈ range h, (ω * exp (2 * π * I * j / h)) ^ l *
        ((ω * exp (2 * π * I * j / h))⁻¹) ^ (r + 1) = if l = r + 1 then (h : ℂ) else 0 := by
  have h0 : h ≠ 0 := by omega
  set ζ := exp (2 * π * I / h) with hζdef
  have hζ : IsPrimitiveRoot ζ h := isPrimitiveRoot_exp h h0
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  have hexp (j : ℕ) : exp (2 * π * I * j / h) = ζ ^ j := by
    rw [hζdef, ← exp_nat_mul]; ring_nf
  set e : ℤ := (l : ℤ) - (r + 1 : ℕ) with he
  have hterm (j : ℕ) : (ω * exp (2 * π * I * j / h)) ^ l *
      ((ω * exp (2 * π * I * j / h))⁻¹) ^ (r + 1) = ω ^ e * (ζ ^ e) ^ j := by
    rw [hexp, inv_pow, ← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast _ (r + 1),
      ← zpow_sub₀ (mul_ne_zero hω (pow_ne_zero _ hζ0)), mul_zpow, ← zpow_natCast ζ j,
      ← zpow_natCast (ζ ^ e) j, ← zpow_mul, ← zpow_mul, mul_comm (j : ℤ) e, he]
  simp_rw [hterm, ← mul_sum]
  have hl' := mem_Icc.mp hl
  split_ifs with hlr
  · have : e = 0 := by rw [he, hlr]; ring
    simp [this]
  · have he0 : e ≠ 0 := by rw [he]; push_cast; omega
    have hne : ζ ^ e ≠ 1 := by
      rw [Ne, hζ.zpow_eq_one_iff_dvd]
      intro hd
      exact he0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [he]; omega))
    have hpow : (ζ ^ e) ^ h = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq hne, hpow]
    simp

/-- Reindexing `Σ_{r<h} [r + 1 ∈ [1, h-1]] g(r+1) = Σ_{l=1}^{h-1} g(l)`. -/
theorem BBP.sum_range_ite_succ_mem_Icc (h : ℕ) (g : ℕ → ℂ) :
    ∑ r ∈ range h, (if r + 1 ∈ Icc 1 (h - 1) then g (r + 1) else 0) =
      ∑ l ∈ Icc 1 (h - 1), g l := by
  rw [sum_ite, sum_const_zero, add_zero,
    show (range h).filter (fun r => r + 1 ∈ Icc 1 (h - 1)) = range (h - 1) by
      ext r; simp only [mem_filter, mem_range, mem_Icc]; omega,
    show Icc 1 (h - 1) = Ico 1 (h - 1 + 1) by ext l; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun r _ => by rw [add_comm]

/-- One block of the rotated polylogarithm sum is `h` times the `k`-th BBP block. -/
theorem BBP.block_eq {a : ℤ} {h n : ℕ} (hh : 2 ≤ h) (b : ℕ → ℂ) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : ω ^ h = a) (k : ℕ) :
    ∑ j ∈ range h, (∑ l ∈ Icc 1 (h - 1), b l * (ω * exp (2 * π * I * j / h)) ^ l) *
      ∑ r ∈ range h, ((ω * exp (2 * π * I * j / h))⁻¹) ^ (h * k + r + 1) /
        (((h * k + r : ℕ) : ℂ) + 1) ^ n =
      h * ((a : ℂ) ^ k)⁻¹ * ∑ l ∈ Icc 1 (h - 1), b l / ((h * k + l : ℕ) : ℂ) ^ n := by
  have h0 : h ≠ 0 := by omega
  have hwh (j : ℕ) : (ω * exp (2 * π * I * j / h)) ^ h = a := by
    rw [mul_pow, hω, ← exp_nat_mul, show (h : ℂ) * (2 * π * I * j / h) = (j : ℂ) * (2 * π * I) by
      field_simp, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]
  have hsplit (j r : ℕ) : ((ω * exp (2 * π * I * j / h))⁻¹) ^ (h * k + r + 1) =
      ((a : ℂ) ^ k)⁻¹ * ((ω * exp (2 * π * I * j / h))⁻¹) ^ (r + 1) := by
    rw [add_assoc, pow_add, pow_mul, inv_pow, hwh]
    simp only [inv_pow]
  calc _ = ∑ j ∈ range h, ∑ r ∈ range h, ∑ l ∈ Icc 1 (h - 1),
        b l * (((a : ℂ) ^ k)⁻¹ / (((h * k + r : ℕ) : ℂ) + 1) ^ n) *
          ((ω * exp (2 * π * I * j / h)) ^ l *
            ((ω * exp (2 * π * I * j / h))⁻¹) ^ (r + 1)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun l _ => ?_
        rw [hsplit]
        ring
    _ = ∑ r ∈ range h, ∑ l ∈ Icc 1 (h - 1),
        b l * (((a : ℂ) ^ k)⁻¹ / (((h * k + r : ℕ) : ℂ) + 1) ^ n) *
          (if l = r + 1 then (h : ℂ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l hl => ?_
        rw [← mul_sum, BBP.sum_rotated_pow hh hω0 hl (mem_range.mp hr)]
    _ = ∑ r ∈ range h, (if r + 1 ∈ Icc 1 (h - 1) then
          h * ((a : ℂ) ^ k)⁻¹ * (b (r + 1) / ((h * k + (r + 1) : ℕ) : ℂ) ^ n) else 0) := by
        refine sum_congr rfl fun r _ => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq']
        split_ifs
        · push_cast; ring
        · rfl
    _ = _ := by
        rw [BBP.sum_range_ite_succ_mem_Icc h
          (fun l => h * ((a : ℂ) ^ k)⁻¹ * (b l / ((h * k + l : ℕ) : ℂ) ^ n)), mul_sum]

/-- The polylogarithm evaluation of a BBP series: for `|a| ≥ 2`, `h ≥ 2`, every `n` and any `ω`
with `ωʰ = a`, `S = h⁻¹ Σ_{j<h} (Σ_l b_l ω_j^l) Li_n(ω_j⁻¹)` with `ω_j = ω e^{2πij/h}`. Every
argument `ω_j⁻¹` has modulus `|a|^{-1/h} < 1`. Stronger than Duverney (8.98)–(8.99), which
assumes `n ≥ 1`. -/
theorem bbpSeries_eq_sum_polylog' {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (b : ℕ → ℂ) {ω : ℂ} (hω : ω ^ h = a) :
    bbpSeries a h n b = (h : ℂ)⁻¹ * ∑ j ∈ range h,
      (∑ l ∈ Icc 1 (h - 1), b l * (ω * exp (2 * π * I * j / h)) ^ l) *
        polylog n ((ω * exp (2 * π * I * j / h))⁻¹) := by
  have h0 : h ≠ 0 := by omega
  have : NeZero h := ⟨h0⟩
  have ha0 : (a : ℂ) ≠ 0 := by
    have : a ≠ 0 := by rintro rfl; simp at ha
    exact_mod_cast this
  have hω0 : ω ≠ 0 := by rintro rfl; exact ha0 (by rw [← hω, zero_pow h0])
  have hlt (j : ℕ) : ‖(ω * exp (2 * π * I * j / h))⁻¹‖ < 1 := by
    have hnorm : ‖ω * exp (2 * π * I * j / h)‖ ^ h = |(a : ℝ)| := by
      rw [← norm_pow, mul_pow, hω, ← exp_nat_mul,
        show (h : ℂ) * (2 * π * I * j / h) = (j : ℂ) * (2 * π * I) by field_simp,
        exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one, norm_intCast]
    rw [norm_inv]
    refine inv_lt_one_of_one_lt₀ ?_
    by_contra hle
    have : ‖ω * exp (2 * π * I * j / h)‖ ^ h ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (not_lt.mp hle)
    rw [hnorm] at this
    have : (2 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
    linarith
  have H := ((hasSum_sum (s := range h) fun j _ =>
    ((BBP.hasSum_blocks (BBP.hasSum_polylog (n := n) (hlt j)) h).mul_left
      (∑ l ∈ Icc 1 (h - 1), b l * (ω * exp (2 * π * I * j / h)) ^ l))).mul_left (h : ℂ)⁻¹)
  rw [bbpSeries_def, ← H.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [BBP.block_eq hh b hω0 hω k, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0),
    one_mul, zpow_neg, zpow_natCast]

/-- The polylogarithm evaluation of a BBP series: for `|a| ≥ 2`, `h ≥ 2`, `n ≥ 1` and any `ω`
with `ωʰ = a`, `S = h⁻¹ Σ_{j<h} (Σ_l b_l ω_j^l) Li_n(ω_j⁻¹)` with `ω_j = ω e^{2πij/h}`. Every
argument `ω_j⁻¹` has modulus `|a|^{-1/h} < 1`. Duverney (8.98)–(8.99). -/
theorem bbpSeries_eq_sum_polylog {a : ℤ} (ha : 2 ≤ |a|) {h n : ℕ}
    (hh : 2 ≤ h) (_hn : 1 ≤ n) (b : ℕ → ℂ) {ω : ℂ} (hω : ω ^ h = a) :
    bbpSeries a h n b = (h : ℂ)⁻¹ * ∑ j ∈ range h,
      (∑ l ∈ Icc 1 (h - 1), b l * (ω * exp (2 * π * I * j / h)) ^ l) *
        polylog n ((ω * exp (2 * π * I * j / h))⁻¹) :=
  bbpSeries_eq_sum_polylog' ha hh b hω

end DLMF.Zeta
