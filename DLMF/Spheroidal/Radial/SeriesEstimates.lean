/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Spheroidal.Radial.Hankel
import DLMF.Spheroidal.FerrersSeries.RatiosAndSecondKind
import DLMF.Spheroidal.FerrersSeries.Recurrences

/-!
# Majorants for the radial spheroidal series (DLMF §30.11)

The spherical Bessel recurrence bounds the radial kernel by a product of linear factors in
the order. The coefficient ratio from 30.8.7 proves summability against this product and its
quadratically weighted version, used for the radial differential equation and asymptotics.
-/

noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Spheroidal

/-- A majorant for solutions of `f_N + f_{N+2} = ((2N+3)/w) f_{N+1}`. -/
private lemma norm_le_of_recurrence {f : ℕ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hf : ∀ N : ℕ, f N + f (N + 2) = (2 * N + 3) / w * f (N + 1)) (N : ℕ) :
    ‖f N‖ ≤ max ‖f 0‖ ‖f 1‖ * ∏ i ∈ Finset.range N, ((2 * i + 1) / ‖w‖ + 1) := by
  let r := ‖w‖
  have _hr0 : 0 < r := norm_pos_iff.2 hw
  set C := max ‖f 0‖ ‖f 1‖
  have hC : 0 ≤ C := le_max_of_le_left (norm_nonneg _)
  set u : ℕ → ℝ := fun N => C * ∏ i ∈ Finset.range N, ((2 * i + 1) / r + 1) with hu
  have hfac : ∀ i : ℕ, 1 ≤ (2 * (i : ℝ) + 1) / r + 1 := fun i => by
    have : 0 ≤ (2 * (i : ℝ) + 1) / r := by positivity
    linarith
  have husucc : ∀ N, u (N + 1) = u N * ((2 * N + 1) / r + 1) := fun N => by
    simp only [hu, Finset.prod_range_succ]; ring
  have hu0 : ∀ N, 0 ≤ u N := fun N => by
    simp only [hu]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ => by linarith [hfac i])
  have humono : ∀ N, u N ≤ u (N + 1) := fun N => by
    rw [husucc]; nlinarith [hu0 N, hfac N]
  have key : ∀ N, ‖f N‖ ≤ u N ∧ ‖f (N + 1)‖ ≤ u (N + 1) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simp [hu, C], ?_⟩
      rw [husucc]
      simp only [hu, Finset.range_zero, Finset.prod_empty, mul_one, CharP.cast_eq_zero, mul_zero,
        zero_add]
      have : 0 ≤ 1 / r := by positivity
      nlinarith [le_max_right ‖f 0‖ ‖f 1‖]
    | succ N ih =>
      refine ⟨ih.2, ?_⟩
      have h := hf N
      have e : f (N + 2) = (2 * N + 3) / w * f (N + 1) - f N := by linear_combination h
      rw [e]
      calc ‖(2 * N + 3) / w * f (N + 1) - f N‖
          ≤ ‖(2 * N + 3) / w * f (N + 1)‖ + ‖f N‖ := norm_sub_le _ _
        _ = (2 * N + 3) / r * ‖f (N + 1)‖ + ‖f N‖ := by
          rw [norm_mul, norm_div]
          congr 2
          rw [show (2 * (N : ℂ) + 3) = ((2 * N + 3 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * N + 3) / r * u (N + 1) + u (N + 1) := by
          gcongr
          · exact ih.2
          · exact ih.1.trans (humono N)
        _ = u (N + 1 + 1) := by
          rw [husucc (N + 1)]; push_cast; ring
  exact (key N).1


/-- The ratio limit 30.8.7 in the form `(k+1)² a_{k+1}/a_k → γ²/16`. -/
private lemma tendsto_spheroidalCoeff_ratio {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * spheroidalCoeff n m γ2 ((k + 1 : ℕ) : ℤ) /
      spheroidalCoeff n m γ2 (k : ℤ)) atTop (𝓝 (γ2 / 16)) := by
  have h := (spheroidalCoeff_ratio_isBigO hmn γ2).trans_tendsto
    tendsto_inv_atTop_nhds_zero_nat
  have h2 := h.add_const (γ2 / 16)
  simp only [sub_add_cancel, zero_add] at h2
  have h3 := (tendsto_add_atTop_iff_nat 1).2 h2
  refine h3.congr fun k => ?_
  push_cast
  rw [show ((k : ℤ) + 1 - 1) = (k : ℤ) by ring]

/-- `x ↦ 1/(k+1)` tends to `0`. -/
private lemma tendsto_inv_succ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Rational limits used in the ratio test: `(a + 2(k+1))(b + 2(k+1))/(k+1)² → 4`. -/
private lemma tendsto_quad_div (a b : ℝ) :
    Tendsto (fun k : ℕ => (a + 2 * ((k : ℝ) + 1)) * (b + 2 * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2)
      atTop (𝓝 4) := by
  have h := ((tendsto_inv_succ.const_mul a).const_add 2).mul
    ((tendsto_inv_succ.const_mul b).const_add 2)
  simp only [mul_zero, add_zero] at h
  norm_num at h
  refine h.congr fun k => ?_
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring


/-- Summability of `|a^{-m}_{n,k}| B_{n+2k}` by the ratio test, for a positive sequence `B` with
`B_{N+2}/(B_N (k+1)²) → L`, `N = n + 2k`, and `|γ²| L/16 < 1`. -/
private lemma summable_abs_spheroidalCoeffNeg_mul {n m : ℕ} (hmn : m ≤ n) {γ2 : ℝ}
    (hγ : γ2 ≠ 0) {B : ℕ → ℝ} (hB : ∀ N, 0 < B N) {L : ℝ}
    (hL : Tendsto (fun k : ℕ => B (n + 2 * (k + 1)) / B (n + 2 * k) / ((k : ℝ) + 1) ^ 2) atTop
      (𝓝 L))
    (hl : |γ2| / 16 * L < 1) :
    Summable (fun k : ℕ => |spheroidalCoeffNeg n m γ2 k| * B (n + 2 * k)) := by
  set a : ℕ → ℝ := fun k => spheroidalCoeff n m γ2 (k : ℤ) with ha
  set F : ℕ → ℝ := fun k => ((n - m).factorial * (n + m + 2 * k).factorial : ℝ) /
    ((n + m).factorial * (n - m + 2 * k).factorial) with hF
  have hFpos : ∀ k, 0 < F k := fun k => by simp only [hF]; positivity
  have hc : ∀ k : ℕ, spheroidalCoeffNeg n m γ2 k = F k * a k := fun k => by
    rw [spheroidalCoeffNeg_of_le γ2 (by omega)]
    simp only [hF, ha]
    have e1 : ((n : ℤ) + m + 2 * (k : ℤ)).toNat = n + m + 2 * k := by omega
    have e2 : ((n : ℤ) - m + 2 * (k : ℤ)).toNat = n - m + 2 * k := by omega
    rw [e1, e2]
  have hFs : ∀ k, F (k + 1) / F k =
      (((n : ℝ) + m - 1) + 2 * ((k : ℝ) + 1)) * (((n : ℝ) + m) + 2 * ((k : ℝ) + 1)) /
        ((k : ℝ) + 1) ^ 2 /
      ((((n : ℝ) - m - 1) + 2 * ((k : ℝ) + 1)) * (((n : ℝ) - m) + 2 * ((k : ℝ) + 1)) /
        ((k : ℝ) + 1) ^ 2) := fun k => by
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 : ((n : ℝ) - m - 1) + 2 * ((k : ℝ) + 1) ≠ 0 := by
      have : (0 : ℝ) < ((n : ℝ) - m - 1) + 2 * ((k : ℝ) + 1) := by
        have := k.cast_nonneg (α := ℝ); linarith
      exact this.ne'
    have h2 : ((n : ℝ) - m) + 2 * ((k : ℝ) + 1) ≠ 0 := by
      have : (0 : ℝ) < ((n : ℝ) - m) + 2 * ((k : ℝ) + 1) := by
        have := k.cast_nonneg (α := ℝ); linarith
      exact this.ne'
    have f1 : ((n + m + 2 * (k + 1)).factorial : ℝ) =
        (((n : ℝ) + m - 1) + 2 * ((k : ℝ) + 1)) * (((n : ℝ) + m) + 2 * ((k : ℝ) + 1)) *
          (n + m + 2 * k).factorial := by
      rw [show n + m + 2 * (k + 1) = (n + m + 2 * k + 1) + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have f2 : ((n - m + 2 * (k + 1)).factorial : ℝ) =
        (((n : ℝ) - m - 1) + 2 * ((k : ℝ) + 1)) * (((n : ℝ) - m) + 2 * ((k : ℝ) + 1)) *
          (n - m + 2 * k).factorial := by
      rw [show n - m + 2 * (k + 1) = (n - m + 2 * k + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub hmn]; ring
    simp only [hF]
    rw [f1, f2]
    have : ((n - m + 2 * k).factorial : ℝ) ≠ 0 := by positivity
    have : ((n + m + 2 * k).factorial : ℝ) ≠ 0 := by positivity
    have : ((n + m).factorial : ℝ) ≠ 0 := by positivity
    have : ((n - m).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hG : Tendsto (fun k => F (k + 1) / F k) atTop (𝓝 1) := by
    have := (tendsto_quad_div ((n : ℝ) + m - 1) ((n : ℝ) + m)).div
      (tendsto_quad_div ((n : ℝ) - m - 1) ((n : ℝ) - m)) (by norm_num)
    norm_num at this
    exact this.congr fun k => (hFs k).symm
  have hR := tendsto_spheroidalCoeff_ratio hmn γ2
  have hane : ∀ᶠ k in atTop, a k ≠ 0 := by
    filter_upwards [hR.eventually_ne (by positivity : γ2 / 16 ≠ 0)] with k hk h0
    apply hk
    simp only [ha] at h0
    rw [h0, div_zero]
  refine summable_of_ratio_test_tendsto_lt_one hl ?_ ?_
  · filter_upwards [hane] with k hk
    rw [hc]
    exact mul_ne_zero (abs_ne_zero.2 (mul_ne_zero (hFpos k).ne' hk)) (hB _).ne'
  · have hlim := (hG.mul (continuous_abs.tendsto _ |>.comp hR)).mul hL
    rw [one_mul, Function.comp_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hlim
    refine hlim.congr' ?_
    filter_upwards [hane] with k hk
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [hc, Real.norm_eq_abs, abs_mul, abs_abs, abs_div, abs_pow,
      abs_of_pos (hFpos _), abs_of_pos (hB _)]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have _hak : |a k| ≠ 0 := abs_ne_zero.2 hk
    have hB1 := (hB (n + 2 * k)).ne'
    have hF1 := (hFpos k).ne'
    simp only [ha]
    push_cast
    field_simp

/-- Asymptotic ratio for the Hankel polynomial majorant at orders spaced by two. -/
private lemma tendsto_hankelPolynomialMajorant_ratio (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k : ℕ => hankelPolynomialMajorant R (n + 2 * (k + 1)) /
      hankelPolynomialMajorant R (n + 2 * k) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 (16 * R ^ 2)) := by
  have h := (tendsto_quad_div ((n : ℝ) - 3 / 2 + 1 / (2 * R))
    ((n : ℝ) - 1 / 2 + 1 / (2 * R))).const_mul (4 * R ^ 2)
  rw [show 4 * R ^ 2 * 4 = 16 * R ^ 2 by ring] at h
  refine h.congr fun k => ?_
  rw [show n + 2 * (k + 1) = ((n + 2 * k) + 1) + 1 by omega,
    hankelPolynomialMajorant_succ, hankelPolynomialMajorant_succ]
  have hB := (hankelPolynomialMajorant_pos hR.le (n + 2 * k)).ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hB, hR.ne']
  push_cast
  ring

/-- Asymptotic ratio for the corresponding Hankel error majorant. -/
private lemma tendsto_hankelPolynomialErrorMajorant_ratio (n : ℕ) {R : ℝ} (hR : 0 < R) :
    let M : ℕ → ℝ := fun N => (N + 1 : ℝ) ^ 2 * hankelPolynomialMajorant R N
    Tendsto (fun k : ℕ => M (n + 2 * (k + 1)) / M (n + 2 * k) /
      ((k : ℝ) + 1) ^ 2) atTop (𝓝 (16 * R ^ 2)) := by
  let N : ℕ → ℝ := fun k => (n : ℝ) + 2 * k + 1
  have hN : Tendsto N atTop atTop := by
    change Tendsto (fun k : ℕ => (n : ℝ) + 2 * k + 1) atTop atTop
    exact tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_left _ (n : ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have he : Tendsto (fun k : ℕ => ((N k + 2) / N k) ^ 2) atTop (𝓝 1) := by
    have h := ((hN.inv_tendsto_atTop.const_mul 2).const_add 1).pow 2
    simp only [mul_zero, add_zero, one_pow] at h
    refine h.congr fun k => ?_
    change (1 + 2 * (N k)⁻¹) ^ 2 = _
    have hNk : 0 < N k := by dsimp [N]; positivity
    field_simp [hNk.ne']
  have h := he.mul (tendsto_hankelPolynomialMajorant_ratio n hR)
  simp only [one_mul] at h
  refine h.congr fun k => ?_
  simp only [N]
  push_cast
  ring_nf
  field_simp
  ring

end DLMF.Spheroidal
