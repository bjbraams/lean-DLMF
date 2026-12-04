/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import DLMF.Zeta.Riemann
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.Liouville

/-!
# Uniform logarithmic zeta bounds near the line Re s = 1

Andrews, Askey and Roy, *Special Functions*, Theorem D.3.1. The left edge is
allowed to move by a fixed multiple of 1/log|t|. The constant and threshold
are uniform throughout that region.

## Main results

* `exists_riemannZeta_log_bounds_near_one`: logarithmic bounds for `ζ` and `ζ'` near
  `Re s = 1`.

The bound for `ζ` comes from DLMF 25.2.8 (`riemannZeta_eq_sum_add_integral_fract`) with
`N = ⌊|t|⌋`; the bound for `ζ'` from the Cauchy estimate on a circle of radius `1 / log |t|`.
-/

public section

open Complex Set MeasureTheory

namespace DLMF.Zeta

/-- For `1 ≤ x ≤ u`, `1 < u` and `σ ≥ 1 - A / log u` with `A ≥ 0`: `x^{1-σ} ≤ e^A`. -/
theorem NearOne.rpow_one_sub_le {A x u σ : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hxu : x ≤ u)
    (hu : 1 < u) (hσ : 1 - A / Real.log u ≤ σ) : x ^ (1 - σ) ≤ Real.exp A := by
  have hlog : 0 < Real.log u := Real.log_pos hu
  calc x ^ (1 - σ) ≤ x ^ (A / Real.log u) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ u ^ (A / Real.log u) := Real.rpow_le_rpow (by linarith) hxu (by positivity)
    _ = Real.exp A := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1
      field_simp

/-- `‖ζ(σ + it)‖ ≤ C log |t|` for `|t| ≥ T` and `1 - A/log|t| ≤ σ ≤ 3`. -/
theorem NearOne.norm_riemannZeta_le {A : ℝ} (hA : 0 < A) :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ |t| →
      ∀ σ : ℝ, 1 - A / Real.log |t| ≤ σ → σ ≤ 3 →
        ‖riemannZeta ((σ : ℂ) + I * t)‖ ≤ C * Real.log |t| := by
  refine ⟨11 * Real.exp A, Real.exp (2 * A + 2) + 7, by positivity,
    by linarith [Real.exp_pos (2 * A + 2)], fun t ht σ hσ hσ3 => ?_⟩
  have hT7 : 7 ≤ |t| := by linarith [Real.exp_pos (2 * A + 2)]
  set L := Real.log |t| with hL
  have hL2 : 2 * A + 2 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]; linarith
  have hσ2 : 1 / 2 ≤ σ := by
    have : A / L ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  set s : ℂ := σ + I * t with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg im h; rw [hsim] at this; simp at this
    rw [this] at hT7; simp at hT7; linarith
  set N := ⌊|t|⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNt : (N : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
  have hNt2 : |t| ≤ 2 * N := by
    have := Nat.lt_floor_add_one |t|
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpow (x : ℝ) (hx : 1 ≤ x) (hxt : x ≤ |t|) : x ^ (1 - σ) ≤ Real.exp A :=
    NearOne.rpow_one_sub_le hA.le hx hxt (by linarith) hσ
  obtain ⟨-, heq⟩ := riemannZeta_eq_sum_add_integral_fract (s := s) (by linarith) hs1 hN1
  rw [heq]
  -- the partial sum
  have h1 : ‖∑ k ∈ Finset.Icc (1 : ℕ) N, 1 / (k : ℂ) ^ s‖ ≤ Real.exp A * (1 + L) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
        ‖1 / (k : ℂ) ^ s‖ ≤ Real.exp A * (k : ℝ)⁻¹ := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [norm_div, norm_one, norm_natCast_cpow_of_pos hk1, hsre]
      have := hpow k (by exact_mod_cast hk1)
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hk).2) hNt)
      rw [Real.rpow_sub hk0, Real.rpow_one] at this
      rw [one_div, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
      rw [div_le_iff₀ (Real.exp_pos A)]
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos A).le
    have hh := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    have : Real.log N ≤ L := Real.log_le_log hN0 hNt
    linarith
  -- the boundary term
  have h2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.exp A := by
    rw [norm_div, norm_natCast_cpow_of_pos hN1, sub_re, one_re, hsre]
    have hden : 1 ≤ ‖s - 1‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [sub_im, one_im, sub_zero, hsim]; linarith
    calc (N : ℝ) ^ (1 - σ) / ‖s - 1‖ ≤ (N : ℝ) ^ (1 - σ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos hden
      _ ≤ Real.exp A := by rw [div_one]; exact hpow N (by exact_mod_cast hN1) hNt
  -- the integral term
  have h3 : ‖s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖ ≤
      8 * Real.exp A := by
    have hg := integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) hN0
    have hbound : ‖∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖ ≤
        (N : ℝ) ^ (-σ) / σ := by
      refine (norm_integral_le_of_norm_le hg ?_).trans_eq ?_
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
        have hx0 : 0 < x := hN0.trans hx
        rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx0, add_re, one_re, hsre, norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
          show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hx0.le, ← one_div]
        exact div_le_div_of_nonneg_right (Int.fract_lt_one x).le (by positivity)
      · rw [integral_Ioi_rpow_of_lt (by linarith) hN0]
        rw [show -σ - 1 + 1 = -σ by ring, neg_div, div_neg, neg_neg]
    have hs_norm : ‖s‖ ≤ 2 * |t| := by
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have hNσ : (N : ℝ) ^ (-σ) ≤ Real.exp A / N := by
      have := hpow N (by exact_mod_cast hN1) hNt
      rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub hN0, Real.rpow_one]
      exact div_le_div_of_nonneg_right this hN0.le
    rw [norm_mul]
    calc ‖s‖ * ‖∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖
        ≤ (2 * |t|) * ((N : ℝ) ^ (-σ) / σ) :=
          mul_le_mul hs_norm hbound (norm_nonneg _) (by positivity)
      _ ≤ (2 * (2 * N)) * ((Real.exp A / N) / (1 / 2)) := by
          gcongr
      _ = 8 * Real.exp A := by field_simp; ring
  calc ‖∑ k ∈ Finset.Icc (1 : ℕ) N, 1 / (k : ℂ) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖
      ≤ Real.exp A * (1 + L) + Real.exp A + 8 * Real.exp A :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ ≤ 11 * Real.exp A * L := by nlinarith [Real.exp_pos A]


/-- Zeta and its first derivative have logarithmic and squared-logarithmic bounds
uniformly in a shrinking left neighborhood of Re s=1. Andrews–Askey–Roy,
*Special Functions*, Theorem D.3.1. -/
theorem exists_riemannZeta_log_bounds_near_one {A : ℝ} (hA : 0 < A) :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ |t| →
      ∀ σ : ℝ, 1 - A / Real.log |t| ≤ σ → σ ≤ 2 →
        ‖riemannZeta ((σ : ℂ) + Complex.I * t)‖ ≤ C * Real.log |t| ∧
        ‖deriv riemannZeta ((σ : ℂ) + Complex.I * t)‖ ≤ C * Real.log |t| ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, hT₀, hZ⟩ := NearOne.norm_riemannZeta_le (A := A + 2) (by linarith)
  refine ⟨2 * C₀, max (T₀ + 1) (Real.exp (A + 2) + 2), by positivity,
    lt_max_of_lt_left (by linarith), fun t ht σ hσ hσ2 => ?_⟩
  have htT₀ : T₀ + 1 ≤ |t| := le_of_max_le_left ht
  have htexp : Real.exp (A + 2) + 2 ≤ |t| := le_of_max_le_right ht
  set L := Real.log |t| with hL
  have hLA : A + 2 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith [Real.exp_pos (A + 2)])]; linarith
  have hL0 : 0 < L := by linarith
  have hσ' : 1 - (A + 2) / L ≤ σ := by
    have : A / L ≤ (A + 2) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith
  refine ⟨(hZ t (by linarith) σ hσ' (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hL0.le), ?_⟩
  set s : ℂ := σ + I * t with hs
  set r : ℝ := 1 / L with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hL0]; linarith
  have hsphere (w : ℂ) (hw : w ∈ Metric.sphere s r) : ‖riemannZeta w‖ ≤ 2 * C₀ * L := by
    have hdist : ‖w - s‖ = r := by simpa [dist_eq_norm] using hw
    have hre : |w.re - σ| ≤ r := by
      have := abs_re_le_norm (w - s); rw [hdist] at this; simpa [hs] using this
    have him : |w.im - t| ≤ r := by
      have := abs_im_le_norm (w - s); rw [hdist] at this; simpa [hs] using this
    have hwt1 : |t| - 1 ≤ |w.im| := by
      have := abs_sub_abs_le_abs_sub t w.im
      rw [abs_sub_comm] at him; linarith
    have hwt2 : |w.im| ≤ 2 * |t| := by
      have := abs_sub_abs_le_abs_sub w.im t
      linarith
    have hL' : Real.log |w.im| ≤ L + 1 := by
      calc Real.log |w.im| ≤ Real.log (2 * |t|) := Real.log_le_log (by linarith) hwt2
        _ = Real.log 2 + L := Real.log_mul two_ne_zero (by linarith)
        _ ≤ L + 1 := by linarith [Real.log_two_lt_d9]
    have hL'0 : 0 < Real.log |w.im| := Real.log_pos (by linarith)
    have hσw : 1 - (A + 2) / Real.log |w.im| ≤ w.re := by
      have h1 : (A + 1) / L ≤ (A + 2) / Real.log |w.im| := by
        rw [div_le_div_iff₀ hL0 hL'0]; nlinarith
      have h3 : 1 / L + A / L = (A + 1) / L := by ring
      have := (abs_le.mp hre).1
      linarith
    have hw : w = (w.re : ℂ) + I * w.im := by rw [mul_comm]; exact (re_add_im w).symm
    rw [hw]
    refine (hZ w.im (by linarith) w.re hσw (by linarith [(abs_le.mp hre).2])).trans ?_
    calc C₀ * Real.log |w.im| ≤ C₀ * (L + 1) := mul_le_mul_of_nonneg_left hL' hC₀.le
      _ ≤ C₀ * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = 2 * C₀ * L := by ring
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball s r) := by
    refine DifferentiableOn.diffContOnCl_ball (U := {z | z ≠ 1})
      (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) fun z hz => ?_
    intro h
    have := Metric.mem_closedBall.mp hz
    rw [h, dist_eq_norm] at this
    have him := abs_im_le_norm (1 - s)
    simp only [sub_im, one_im, hs, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re] at him
    simp at him
    linarith
  calc ‖deriv riemannZeta s‖ ≤ 2 * C₀ * L / r :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdiff hsphere
    _ = 2 * C₀ * L ^ 2 := by rw [hr, div_div_eq_mul_div, div_one]; ring

end DLMF.Zeta
