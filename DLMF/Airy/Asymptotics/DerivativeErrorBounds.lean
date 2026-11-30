/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.Asymptotics.DerivativeRemainders
import DLMF.Airy.Asymptotics.SectorRemainders
import DLMF.Airy.Asymptotics.RealRemainders
import DLMF.Airy.Asymptotics.BinomialRemainders
import DLMF.Airy.Asymptotics.OscillatoryForms
import DLMFMathlib.Analysis.Asymptotics.StieltjesRemainder
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Confluent.Whittaker
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Airy.Basic.Properties
public import DLMF.Airy.Asymptotics.DerivativeRealErrorBounds

/-!
# Error bounds for the `Ai'` and `Bi'` expansions

The normalized derivative `F(w) = w^{-1/6} U(-1/6, -1/3, w)`, `w = 2ζ`, is the Stieltjes
transform `F(w) = 1 + (2π)⁻¹ ∫₀^∞ ρ(t)/(t + w) dt` of a positive density `ρ`
(`DLMF.Airy.Asymptotics.DerivativeRemainders`). Expanding `1/(t + w)` gives the exact
remainder `(2π)⁻¹ (-1)^N w^{-N} ∫₀^∞ ρ(t) t^N/(t + w) dt`, whose moments `m_j` are the
coefficients `v_{j+1} 2^{j+1} = -m_j/(2π)`. Writing `ρ(t) = e^{-t} + ∫₀^∞ e^{-(1+v)t} g(v) dv`
with `g ≥ 0`, the chi estimates of `DLMF.Airy.StieltjesForm` bound the remainder by `χ(N) + 1`
times the first neglected term on `0 < |arg z| < 2π/3`; continuity extends this to the rays
`|arg z| = 2π/3`, and the derivative of DLMF 9.2.10 transfers it to `Bi'` on the positive axis.
These moment, chi and real-axis estimates live in
`DLMF.Airy.Asymptotics.DerivativeRealErrorBounds`. This file adds the multipliers `1` on
`|arg z| ≤ π/3` and `|csc(3 arg z/2)|` on `|arg z| < 2π/3`; on `2π/3 < |arg z| < π` the
derivative of the connection formula 9.2.12 and the numerical inequality
`e^{-2s}(s^N + (7/72)s^{N-1}) ≤ √(2πN)|v_N|` give the last sector.

## Main results

* `airyAiDeriv_complex_error`: the remainder bound of DLMF 9.7.17 for `Ai'` on the slit plane,
  `N ≥ 1`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### DLMF 9.7.17 for `Ai'`

On `|arg z| < 2π/3` the remainder is `R_N = (2π)⁻¹ (-1)^{N-1} w^{1-N} J_{N-1}(w)`, `w = 2ζ`; a
lower bound `|t + w| ≥ s |w|` on `t > 0` gives `|R_N| ≤ s⁻¹ |T_N|`, with `s = 1` for
`|arg w| ≤ π/2` and `s = |sin(arg w)|` otherwise. In the last sector the derivative of the
connection formula 9.2.12 reduces the bound to the second sector and to
`|F(u)| ≤ 1 + |v₁|/|ζ(u)|`. -/

/-- `w = 2ζ(z)` in polar form, with the expansion coefficients as Stieltjes moments. -/
private lemma DerivativeRemainders.polar {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3) :
    2 * airyZetaComplex z = ((Real.exp (log 2 + airyLogZeta z).re : ℝ) : ℂ) *
        exp (((3 / 2 * arg z : ℝ) : ℂ) * I) ∧ 2 * airyZetaComplex z ∈ slitPlane ∧
      ∀ j : ℕ, airyExpansionCoeff .aiDeriv (j + 1) / airyZetaComplex z ^ (j + 1) =
        (1 / (2 * π) : ℂ) * (-1) ^ j * (airyDerivMoment j : ℂ) / (2 * airyZetaComplex z) ^ (j + 1)
          := by
  have hπ := Real.pi_pos
  set ℓ := log 2 + airyLogZeta z with hℓ
  set X : ℝ := Real.exp ℓ.re with hXdef
  set φ : ℝ := 3 / 2 * arg z with hφ
  have hX : 0 < X := Real.exp_pos _
  have hw : 2 * airyZetaComplex z = (X : ℂ) * exp (φ * I) := by
    rw [← exp_log_two_add_airyLogZeta hz, ← hℓ, hXdef, hφ, ← im_log_two_add_airyLogZeta z,
      ← hℓ, ofReal_exp, ← exp_add]
    congr 1
    exact (re_add_im ℓ).symm
  have hφlt : |φ| < π := by
    rw [hφ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  have hws : 2 * airyZetaComplex z ∈ slitPlane := by
    rw [hw, mem_slitPlane_iff_arg,
        RotatedExpansions.arg_ofReal_mul_exp hX (by linarith [abs_lt.mp hφlt])
      (by linarith [abs_lt.mp hφlt])]
    exact ⟨fun h => by rw [h, abs_of_pos hπ] at hφlt; linarith,
      mul_ne_zero (ofReal_ne_zero.mpr hX.ne') (exp_ne_zero _)⟩
  refine ⟨hw, hws, fun j => ?_⟩
  have hv := airyV_succ_mul_two_pow j
  have hv' : (airyV (j + 1) : ℂ) = -(1 / (2 * π)) * airyDerivMoment j / 2 ^ (j + 1) := by
    rw [eq_div_iff (pow_ne_zero _ two_ne_zero)]
    exact_mod_cast hv
  have hζ : airyZetaComplex z = (2 * airyZetaComplex z) / 2 := by ring
  rw [airyExpansionCoeff, hv', hζ, div_pow]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
  have hw0 : 2 * airyZetaComplex z ≠ 0 := slitPlane_ne_zero hws
  field_simp
  ring

/-- `R_N = (2π)⁻¹ (-1)^{N-1} w^{1-N} J_{N-1}(w)` with `w = 2ζ`, on `|arg z| < 2π/3`. -/
private lemma DerivativeRemainders.remainder_eq_J {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| < 2 * π / 3) (M : ℕ) :
    airyRemainder .aiDeriv (M + 1) z = (1 / (2 * π) : ℂ) * (-1) ^ M /
      (2 * airyZetaComplex z) ^ M * airyDerivRemainderIntegral M (2 * airyZetaComplex z) := by
  obtain ⟨-, hws, hc⟩ := DerivativeRemainders.polar hz harg
  rw [← DerivativeRemainders.stieltjes_remainder hws]
  simp only [airyRemainder, airyFunction, airyExponentialSum]
  rw [DerivativeRemainders.normalizedU_eq hz harg, Finset.sum_range_succ']
  simp only [hc]
  simp only [pow_zero, div_one, airyExpansionCoeff, RealRemainders.airyV_zero, ofReal_one, mul_one]
  ring

/-- A lower bound `|t + w| ≥ s |w|` gives `|R_N| ≤ s⁻¹ |T_N|`. -/
private lemma DerivativeRemainders.remainder_le_of_lower {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| < 2 * π / 3) {N : ℕ}
    (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    (hlow : ∀ t : ℝ, 0 < t → s * ‖2 * airyZetaComplex z‖ ≤ ‖(t : ℂ) + 2 * airyZetaComplex z‖) :
    ‖airyRemainder .aiDeriv N z‖ ≤ s⁻¹ *
      ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ := by
  have hπ := Real.pi_pos
  obtain ⟨-, hws, hc⟩ := DerivativeRemainders.polar hz harg
  set w := 2 * airyZetaComplex z with hwdef
  have hw0 : w ≠ 0 := slitPlane_ne_zero hws
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [DerivativeRemainders.remainder_eq_J hz harg M, hc M, ← hwdef]
  have hJ : ‖airyDerivRemainderIntegral M w‖ ≤ airyDerivMoment M / (s * ‖w‖) := by
    have hint : IntegrableOn
        (fun t : ℝ => t ^ M * DerivativeRemainders.density t / (s * ‖w‖)) (Ioi 0) :=
      (DerivativeRemainders.density_moment M).1.div_const _
    have h := norm_integral_le_of_norm_le
      (f := fun t : ℝ => (DerivativeRemainders.density t : ℂ) * (t : ℂ) ^ M / ((t : ℂ) + w))
          hint.integrable ?_
    · rw [airyDerivRemainderIntegral]
      refine h.trans (le_of_eq ?_)
      rw [integral_div, (DerivativeRemainders.density_moment M).2]
      rfl
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 0 < t) => ?_)
      have hρ := DerivativeRemainders.density_nonneg ht
      have hl := hlow t ht
      have hd : 0 < ‖(t : ℂ) + w‖ := lt_of_lt_of_le (by positivity) hl
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ, Real.norm_of_nonneg ht.le, div_le_div_iff₀ hd (by positivity)]
      have : 0 ≤ DerivativeRemainders.density t * t ^ M := by positivity
      nlinarith
  have hm := airyDerivMoment_pos M
  have h2π : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg hπ.le]
  refine le_trans (b := 1 / (2 * π) / ‖w‖ ^ M * (airyDerivMoment M / (s * ‖w‖))) ?_ (le_of_eq ?_)
  · rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, h2π,
      norm_pow]
    have h0 : (0:ℝ) ≤ 1 / (2 * π) / ‖w‖ ^ M := div_nonneg (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hJ h0
  · simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, mul_one, h2π,
      Complex.norm_real, Real.norm_of_nonneg hm.le]
    field_simp
    ring

/-- `|t + X e^{iφ}|² = (t + X cos φ)² + (X sin φ)²`. -/
private lemma DerivativeRemainders.norm_sq_add (t X φ : ℝ) :
    ‖(t : ℂ) + (X : ℂ) * exp ((φ : ℂ) * I)‖ ^ 2 =
      (t + X * Real.cos φ) ^ 2 + (X * Real.sin φ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  ring

/-- The bound with multiplier `1` for `|arg z| ≤ π/3`. -/
private lemma DerivativeRemainders.aiDeriv_le_one {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 3) {N : ℕ}
    (hN : 1 ≤ N) :
    ‖airyRemainder .aiDeriv N z‖ ≤ ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ := by
  have hπ := Real.pi_pos
  have harg' : |arg z| < 2 * π / 3 := by linarith
  obtain ⟨hw, -, -⟩ := DerivativeRemainders.polar hz harg'
  have h := DerivativeRemainders.remainder_le_of_lower hz harg' hN one_pos (fun t ht => ?_)
  · simpa using h
  rw [hw, one_mul]
  set X : ℝ := Real.exp (log 2 + airyLogZeta z).re
  have hX : 0 < X := Real.exp_pos _
  have hc : 0 ≤ Real.cos (3 / 2 * arg z) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [abs_le.mp harg], by linarith [abs_le.mp harg]⟩
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hX.le]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [DerivativeRemainders.norm_sq_add]
  have := Real.sin_sq_add_cos_sq (3 / 2 * arg z)
  nlinarith [mul_nonneg (mul_nonneg ht.le hX.le) hc]

/-- The bound with multiplier `|csc(3 arg z / 2)|` for `|arg z| < 2π/3`. -/
private lemma DerivativeRemainders.aiDeriv_le_csc {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3)
    (hsin : Real.sin (3 * arg z / 2) ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ‖airyRemainder .aiDeriv N z‖ ≤ |(Real.sin (3 * arg z / 2))⁻¹| *
      ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ := by
  have hπ := Real.pi_pos
  obtain ⟨hw, -, -⟩ := DerivativeRemainders.polar hz harg
  have hs : Real.sin (3 / 2 * arg z) ≠ 0 := by
    rwa [show 3 / 2 * arg z = 3 * arg z / 2 by ring]
  have h := DerivativeRemainders.remainder_le_of_lower hz harg hN (abs_pos.mpr hs) (fun t ht => ?_)
  · rwa [abs_inv, show 3 * arg z / 2 = 3 / 2 * arg z by ring]
  rw [hw]
  set X : ℝ := Real.exp (log 2 + airyLogZeta z).re
  have hX : 0 < X := Real.exp_pos _
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hX.le]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [DerivativeRemainders.norm_sq_add, mul_pow, sq_abs]
  nlinarith [sq_nonneg (t + X * Real.cos (3 / 2 * arg z))]

/-- `Ai'(u) + ω² Ai'(uω) + ω̄² Ai'(uω̄) = 0` with `ω = e^{±2πi/3}`, the derivative of 9.2.12. -/
private lemma DerivativeRemainders.connection (u : ℂ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    airyAiDeriv u + exp (((ε * (2 * π / 3)) : ℝ) * I) ^ 2 *
        airyAiDeriv (u * exp (((ε * (2 * π / 3)) : ℝ) * I)) +
      exp ((((-ε) * (2 * π / 3)) : ℝ) * I) ^ 2 *
        airyAiDeriv (u * exp ((((-ε) * (2 * π / 3)) : ℝ) * I)) = 0 := by
  set a := exp (((ε * (2 * π / 3)) : ℝ) * I)
  set b := exp ((((-ε) * (2 * π / 3)) : ℝ) * I)
  have hg : (fun v => airyAi v + a * airyAi (v * a) + b * airyAi (v * b)) = fun _ => 0 :=
    funext fun v => StieltjesBounds.connection hε
  have h1 := ((hasDerivAt_airyAi (u * a)).comp u ((hasDerivAt_id u).mul_const a)).const_mul a
  have h2 := ((hasDerivAt_airyAi (u * b)).comp u ((hasDerivAt_id u).mul_const b)).const_mul b
  have h := ((hasDerivAt_airyAi u).add h1).add h2
  have h0 : HasDerivAt (fun v => airyAi v + a * airyAi (v * a) + b * airyAi (v * b)) 0 u := by
    rw [hg]; exact hasDerivAt_const _ _
  have := h0.unique (by
    convert h using 1
    funext v
    simp only [Pi.add_apply, Function.comp_apply, id_eq])
  linear_combination -this

/-- The connection formula for the `Ai'` remainder at `z = u e^{±2πi/3}`. -/
private lemma DerivativeRemainders.third_relation {u : ℂ} (hu : u ≠ 0)
    (harg : |arg u| < π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (N : ℕ) :
    airyRemainder .aiDeriv N (u * exp (((ε * (2 * π / 3)) : ℝ) * I)) =
      airyRemainder .aiDeriv N (u * exp ((((-ε) * (2 * π / 3)) : ℝ) * I)) +
        (-(exp (((ε * (π / 6)) : ℝ) * I) ^ 9)⁻¹) * exp (-(2 * airyZetaComplex u)) *
          (airyAiDeriv u / airyPrefactor .aiDeriv u) := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  have hz1 := RotatedExpansions.zeta_rotation hu harg hε
  have hz2 := RotatedExpansions.zeta_rotation hu harg hε'
  have hq1 := RotatedExpansions.quarter_rotation hu harg hε
  have hq2 := RotatedExpansions.quarter_rotation hu harg hε'
  have conn := DerivativeRemainders.connection u hε
  set E := exp (((ε * (π / 6)) : ℝ) * I) with hE
  have hE0 : E ≠ 0 := exp_ne_zero _
  have hpow : ∀ (c : ℝ) (n : ℕ), c = n * (ε * (π / 6)) → exp ((c : ℂ) * I) = E ^ n := by
    intro c n hc; rw [hE, ← exp_nat_mul]; congr 1; rw [hc]; push_cast; ring
  have hpowi : ∀ (c : ℝ) (n : ℕ), c = -(n * (ε * (π / 6))) → exp ((c : ℂ) * I) = (E ^ n)⁻¹ := by
    intro c n hc; rw [hE, ← exp_nat_mul, ← exp_neg]; congr 1; rw [hc]; push_cast; ring
  have hE6 : E ^ 6 = -1 := by
    rw [← hpow (ε * π) 6 (by push_cast; ring)]
    rcases hε with rfl | rfl
    · simp
    · rw [show (((-1 : ℝ) * π : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, exp_neg, exp_pi_mul_I]
      norm_num
  simp only [airyRemainder, airyFunction, airyPrefactor, airyExponentialSum, hz1, hz2, hq1, hq2]
  generalize airyAiDeriv u = A0 at conn ⊢
  generalize airyAiDeriv (u * exp (((ε * (2 * π / 3)) : ℝ) * I)) = A1 at conn ⊢
  generalize airyAiDeriv (u * exp ((((-ε) * (2 * π / 3)) : ℝ) * I)) = A2 at conn ⊢
  rw [hpow (ε * (2 * π / 3)) 4 (by push_cast; ring),
    hpowi ((-ε) * (2 * π / 3)) 4 (by push_cast; ring)] at conn
  rw [hpowi ((-ε) * (π / 6)) 1 (by push_cast; ring), pow_one]
  have hX0 : exp (airyZetaComplex u) ≠ 0 := exp_ne_zero _
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : u ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hu)
  rw [neg_neg, show -(2 * airyZetaComplex u) = -airyZetaComplex u + -airyZetaComplex u by ring,
    exp_add, exp_neg]
  generalize exp (airyZetaComplex u) = X at *
  field_simp
  have hF : E ^ 4 * (E ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hE0)
  generalize (E ^ 4)⁻¹ = F at conn hF
  linear_combination (-(2 * (Real.sqrt π : ℂ))) * conn +
    (2 * (Real.sqrt π : ℂ) * A2 * F ^ 2 * (E ^ 12 - E ^ 6 + 1)) * hE6 -
    (2 * (Real.sqrt π : ℂ) * A2 * E ^ 10 * (E ^ 4 * F + 1)) * hF

/-- `|v_N| = (6N+1)/(6N-1) u_N` for `N ≥ 1`. -/
private lemma DerivativeRemainders.abs_airyV {N : ℕ} (hN : 1 ≤ N) :
    |airyV N| = (6 * N + 1) / (6 * N - 1) * airyU N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu := StieltjesBounds.airyU_pos N
  rw [airyV, abs_mul, abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith),
    abs_of_pos hu, neg_sub]

/-- `((N-1)/(2e))^{N-1} ≤ 2/(N-1) (N/(2e))^N` for `N ≥ 2`. -/
private lemma DerivativeRemainders.pow_pred_le {M : ℕ} (hM : 1 ≤ M) :
    ((M : ℝ) / (2 * Real.exp 1)) ^ M ≤
      2 / M * (((M + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (M + 1) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have he := Real.exp_pos 1
  have h1 := Real.one_sub_div_pow_le_exp_neg (n := M + 1) (t := 1) (by push_cast; linarith)
  push_cast at h1 ⊢
  have hq : (1 : ℝ) - 1 / (M + 1) = M / (M + 1) := by field_simp; ring
  rw [hq, div_pow, pow_succ, Real.exp_neg] at h1
  have hk : ((M : ℝ) / (2 * Real.exp 1)) ^ M =
      ((M + 1) / (2 * Real.exp 1)) ^ M * (M ^ M / (M + 1) ^ M) := by
    rw [div_pow, div_pow]; field_simp
  rw [hk, pow_succ]
  have hA : 0 < ((M + 1) / (2 * Real.exp 1) : ℝ) ^ M := by positivity
  have h2 : (M : ℝ) ^ M / (M + 1) ^ M ≤ (Real.exp 1)⁻¹ * ((M + 1) / M) := by
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    calc (M : ℝ) ^ M ≤ (Real.exp 1)⁻¹ * ((M + 1) ^ M * (M + 1)) / M := by
          rw [le_div_iff₀ hM0, ← pow_succ]; exact h1
      _ = _ := by field_simp
  calc ((M + 1) / (2 * Real.exp 1) : ℝ) ^ M * (M ^ M / (M + 1) ^ M)
      ≤ ((M + 1) / (2 * Real.exp 1)) ^ M * ((Real.exp 1)⁻¹ * ((M + 1) / M)) :=
        mul_le_mul_of_nonneg_left h2 hA.le
    _ = _ := by field_simp

/-- `e^{-2s}(s + 7/72) ≤ √(2π) |v_1|`. -/
private lemma DerivativeRemainders.tail_one (s : ℝ) :
    Real.exp (-(2 * s)) * (s + 7 / 72) ≤ Real.sqrt (2 * π * 1) * |airyV 1| := by
  rw [RealRemainders.airyV_one, mul_one]
  have h1 := Real.add_one_le_exp (2 * s + 2 * (7 / 72) - 1)
  have h2 : Real.exp (-(2 * s)) * (s + 7 / 72) ≤ Real.exp (-(29 / 36)) / 2 := by
    have : Real.exp (-(29 / 36)) = Real.exp (-(2 * s)) * Real.exp (2 * s + 2 * (7 / 72) - 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have := Real.exp_pos (-(2 * s))
    nlinarith
  have h3 := Real.quadratic_le_exp_of_nonneg (x := 29 / 36) (by norm_num)
  have h4 : Real.exp (-(29 / 36)) ≤ 1 / (1 + 29 / 36 + (29 / 36) ^ 2 / 2) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have h5 : (5 / 2 : ℝ) ≤ Real.sqrt (2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_d2]
  rw [abs_of_neg (by norm_num : (-7 / 72 : ℝ) < 0)]
  refine h2.trans ?_
  nlinarith

/-- `e^{-2s}(s^N + (7/72) s^{N-1}) ≤ √(2πN) |v_N|` for `N ≥ 1`, `s ≥ 0`: the numerical
inequality behind the last sector of DLMF 9.7.17 for `Ai'`. -/
private lemma DerivativeRemainders.tail_numeric {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-(2 * s)) * (s ^ N + 7 / 72 * s ^ (N - 1)) ≤
      Real.sqrt (2 * π * N) * |airyV N| := by
  rcases Nat.lt_or_ge N 2 with h | h2
  · obtain rfl : N = 1 := by omega
    simpa using DerivativeRemainders.tail_one s
  have hA := StieltjesBounds.pow_exp_le hs N
  have hB := StieltjesBounds.pow_exp_le hs (N - 1)
  have hE := Real.exp_pos (-(2 * s))
  have hsplit : Real.exp (-(2 * s)) * (s ^ N + 7 / 72 * s ^ (N - 1)) ≤
      ((N : ℝ) / (2 * Real.exp 1)) ^ N +
        7 / 72 * (((N - 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (N - 1) := by
    nlinarith
  refine hsplit.trans ?_
  have hu := StieltjesBounds.airyU_pos N
  rw [DerivativeRemainders.abs_airyV hN]
  rcases Nat.lt_or_ge N 4 with h | h4
  · have he := Real.exp_one_gt_d9
    have hπ := Real.pi_gt_d6
    have hv : 0 < (6 * (N : ℝ) + 1) / (6 * N - 1) * airyU N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast h2
      exact mul_pos (div_pos (by linarith) (by linarith)) hu
    have hle : ∀ k : ℕ, ((k : ℝ) / (2 * Real.exp 1)) ^ k ≤ ((k : ℝ) / (2 * 2.7182818283)) ^ k :=
      fun k => pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)) k
    have h3 : Real.sqrt (2 * 3.141592 * N) * ((6 * (N : ℝ) + 1) / (6 * N - 1) * airyU N) ≤
        Real.sqrt (2 * π * N) * ((6 * (N : ℝ) + 1) / (6 * N - 1) * airyU N) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by gcongr)) hv.le
    refine le_trans (add_le_add (hle N) (mul_le_mul_of_nonneg_left (hle (N - 1))
      (by norm_num))) (le_trans ?_ h3)
    rw [← Real.sqrt_sq hv.le, ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    interval_cases N <;> norm_num [airyU, ascPochhammer_succ_eval, Nat.factorial]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hM : (3 : ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
    simp only [Nat.add_sub_cancel] at *
    have hP := DerivativeRemainders.pow_pred_le (M := M) (by omega)
    have hG := StieltjesBounds.gamma_inequality (M + 1)
    set A := (((M + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (M + 1)
    have hA0 : 0 ≤ A := by positivity
    push_cast at hG ⊢
    have hstep : A + 7 / 72 * ((M : ℝ) / (2 * Real.exp 1)) ^ M ≤
        A * ((36 * M + 7) / (36 * M)) := by
      have : A * ((36 * M + 7) / (36 * M)) = A + 7 / 72 * (2 / M * A) := by
        field_simp; ring
      rw [this]; linarith
    refine hstep.trans ?_
    have hk : 0 ≤ (36 * (M : ℝ) + 7) / (36 * M) := by positivity
    refine (mul_le_mul_of_nonneg_right hG hk).trans ?_
    have hS : Real.sqrt (2 * π * ((M : ℝ) + 1 + 1 / 6)) * ((36 * M + 7) / (36 * M)) ≤
        Real.sqrt (2 * π * ((M : ℝ) + 1)) * ((6 * ((M : ℝ) + 1) + 1) / (6 * (M + 1) - 1)) := by
      rw [← Real.sqrt_sq hk, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_sq (show 0 ≤ (6 * ((M : ℝ) + 1) + 1) / (6 * (M + 1) - 1) by
          apply div_nonneg <;> linarith), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by nlinarith)]
      have hπ := Real.pi_pos
      have hpoly : 0 ≤ 5184 * ((M : ℝ) + 1) ^ 3 - 25524 * (M + 1) ^ 2 + 19956 * (M + 1) - 841 := by
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M - 3)
          (by linarith : (0 : ℝ) ≤ M - 3)) (by linarith : (0 : ℝ) ≤ M - 3)]
      have := mul_nonneg (mul_nonneg hπ.le (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)) hpoly
      nlinarith
    nlinarith

/-- `‖Ai'(u)/(prefactor)‖ ≤ 1 + (7/72)/|ζ(u)|` for `|arg u| ≤ π/3`. -/
private lemma DerivativeRemainders.ratio_norm_le {u : ℂ} (hu : u ≠ 0) (harg : |arg u| ≤ π / 3) :
    ‖airyAiDeriv u / airyPrefactor .aiDeriv u‖ ≤ 1 + 7 / 72 / ‖airyZetaComplex u‖ := by
  have h := DerivativeRemainders.aiDeriv_le_one hu harg le_rfl
  have he : airyAiDeriv u / airyPrefactor .aiDeriv u = 1 + airyRemainder .aiDeriv 1 u := by
    simp only [airyRemainder, airyFunction, airyExponentialSum, Finset.sum_range_one,
      airyExpansionCoeff, pow_zero, RealRemainders.airyV_zero, ofReal_one, mul_one, div_one]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (by simp) (h.trans (le_of_eq ?_)))
  simp only [airyExpansionCoeff, pow_one, RealRemainders.airyV_one, norm_div, norm_mul, norm_neg,
    norm_one, one_mul, Complex.norm_real]
  norm_num

/-- `Re (2ζ(u)) = 2 |ζ(u)| cos ((3/2) arg u)` for `u ≠ 0`. -/
private lemma DerivativeRemainders.re_two_zeta {u : ℂ} (hu0 : u ≠ 0) :
    (2 * airyZetaComplex u).re = 2 * (‖airyZetaComplex u‖ * Real.cos (3 / 2 * arg u)) := by
  have h := RotatedExpansions.re_W u 0
  simp only [ofReal_zero, zero_mul, add_zero] at h
  rw [exp_log_two_add_airyLogZeta hu0] at h
  have hn : Real.exp (log 2 + airyLogZeta u).re = ‖2 * airyZetaComplex u‖ := by
    rw [← Complex.norm_exp, exp_log_two_add_airyLogZeta hu0]
  rw [h, hn, norm_mul]; simp; ring

/-- The last term of 9.7.17 for `Ai'`:
`e^{-2ρc}(1 + (7/72)/ρ) ≤ √(2πN) c^{-N} |v_N| ρ^{-N}` for `0 < c ≤ 1`. -/
private lemma DerivativeRemainders.third_term {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hc1 : c ≤ 1) {N : ℕ}
    (hN : 1 ≤ N) :
    Real.exp (-(2 * (ρ * c))) * (1 + 7 / 72 / ρ) ≤
      Real.sqrt (2 * π * (N + 0)) / c ^ ((N : ℝ) + 0) * (|airyV N| / ρ ^ N) := by
  simp only [add_zero]
  rw [Real.rpow_natCast, div_mul_div_comm, le_div_iff₀ (by positivity)]
  have key := DerivativeRemainders.tail_numeric hN (mul_pos hρ hc).le
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at key
  have hE := Real.exp_pos (-(2 * (ρ * c)))
  calc Real.exp (-(2 * (ρ * c))) * (1 + 7 / 72 / ρ) * (c ^ (M + 1) * ρ ^ (M + 1))
      = Real.exp (-(2 * (ρ * c))) * ((ρ * c) ^ (M + 1) + 7 / 72 * c * (ρ * c) ^ M) := by
        rw [mul_pow, mul_pow]; field_simp; ring
    _ ≤ Real.exp (-(2 * (ρ * c))) * ((ρ * c) ^ (M + 1) + 7 / 72 * (ρ * c) ^ M) := by
        gcongr
        linarith
    _ ≤ _ := key

/-- **The third sector of 9.7.17 for `Ai'`**, `2π/3 < |arg z| < π`. -/
private lemma DerivativeRemainders.aiDeriv_third {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 < |arg z|)
    (h2 : |arg z| < π) {N : ℕ} (hN : 1 ≤ N) :
    ‖airyRemainder .aiDeriv N z‖ ≤ (Real.sqrt (2 * π * (N + 0)) /
      |Real.cos (3 * arg z / 2)| ^ ((N : ℝ) + 0) + airyChi (N + 0) + 1) *
      ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ := by
  have hπ := Real.pi_pos
  obtain ⟨ε, hε, hεarg⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ arg z = |arg z| * ε := by
    rcases le_or_gt 0 (arg z) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  set u := z * exp ((((-ε) * (2 * π / 3)) : ℝ) * I) with hudef
  have hu0 : u ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
  have hargu : arg u = arg z + (-ε) * (2 * π / 3) := by
    rw [hudef]
    apply Complex.arg_mul_exp_ofReal_mul_I hz <;> rcases hε with rfl | rfl <;> rw [hεarg]
        <;> nlinarith
  have hu : |arg u| < π / 3 := by
    rw [hargu, hεarg]; rcases hε with rfl | rfl <;> rw [abs_lt] <;> constructor <;> nlinarith
  have hzu : z = u * exp (((ε * (2 * π / 3)) : ℝ) * I) := by
    rw [hudef, mul_assoc, ← exp_add]
    rw [show (((-ε) * (2 * π / 3) : ℝ) : ℂ) * I + ((ε * (2 * π / 3) : ℝ) : ℂ) * I = 0 by
      push_cast; ring, exp_zero, mul_one]
  set z₂ := u * exp ((((-ε) * (2 * π / 3)) : ℝ) * I) with hz₂
  obtain ⟨b1, b2⟩ := RotatedExpansions.arg_rotation_bounds hu hε'
  have hz₂0 : z₂ ≠ 0 := mul_ne_zero hu0 (exp_ne_zero _)
  have harg₂ : arg z₂ = arg u + (-ε) * (2 * π / 3) := Complex.arg_mul_exp_ofReal_mul_I hu0 b1 b2
  have hc : 0 < Real.cos (3 / 2 * arg u) := by
    have := abs_lt.mp hu
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcz : |Real.cos (3 * arg z / 2)| = Real.cos (3 / 2 * arg u) := by
    have : 3 * arg z / 2 = 3 / 2 * arg u + ε * π := by rw [hargu]; ring
    rw [this]
    rcases hε with rfl | rfl
    · rw [one_mul, Real.cos_add_pi, abs_neg, abs_of_pos hc]
    · rw [neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_pi, abs_neg, abs_of_pos hc]
  have hζ1 := RotatedExpansions.zeta_rotation hu0 hu hε
  have hζ2 := RotatedExpansions.zeta_rotation hu0 hu hε'
  have hT : ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ =
      |airyV N| / ‖airyZetaComplex u‖ ^ N := by
    rw [hzu, hζ1]
    simp only [airyExpansionCoeff, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hR₂ : ‖airyRemainder .aiDeriv N z₂‖ ≤ (airyChi (N + 0) + 1) *
      ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ := by
    have hz2a : |arg z₂| < 2 * π / 3 := by
      rw [harg₂]; have := abs_lt.mp hu
      rcases hε with rfl | rfl <;> rw [abs_lt] <;> constructor <;> nlinarith
    have hsin : Real.sin (3 * arg z₂ / 2) ≠ 0 := by
      rw [harg₂, show 3 * (arg u + (-ε) * (2 * π / 3)) / 2 = 3 / 2 * arg u - ε * π by ring]
      rcases hε with rfl | rfl
      all_goals
        first
          | rw [one_mul, Real.sin_sub_pi]
          | rw [neg_one_mul, sub_neg_eq_add, Real.sin_add_pi]
        refine neg_ne_zero.mpr fun h0 => ?_
        have := abs_lt.mp hu
        rcases Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith) |>.mp h0 with h'
        have hargu0 : arg u = 0 := by linarith
        have := hargu; rw [hargu0, hεarg] at this
        nlinarith
    have := DerivativeRemainders.aiDeriv_le_chi hz₂0 hz2a hsin hN
    rwa [hz₂, hζ2, ← hζ1, ← hzu] at this
  have hrel := DerivativeRemainders.third_relation hu0 hu hε N
  rw [← hzu, ← hz₂] at hrel
  rw [hrel]
  have hκ : ‖-(exp (((ε * (π / 6)) : ℝ) * I) ^ 9)⁻¹‖ = 1 := by
    rw [norm_neg, norm_inv, norm_pow, norm_exp_ofReal_mul_I, one_pow, inv_one]
  have hF := DerivativeRemainders.ratio_norm_le hu0 hu.le
  have hre := DerivativeRemainders.re_two_zeta hu0
  have hρ : 0 < ‖airyZetaComplex u‖ := norm_pos_iff.mpr (StieltjesBounds.zeta_ne_zero hu0)
  have h3 := DerivativeRemainders.third_term hρ hc (Real.cos_le_one _) hN
  rw [hcz, hT]
  rw [hT] at hR₂
  calc ‖airyRemainder .aiDeriv N z₂ + -(exp (((ε * (π / 6)) : ℝ) * I) ^ 9)⁻¹ *
        exp (-(2 * airyZetaComplex u)) * (airyAiDeriv u / airyPrefactor .aiDeriv u)‖
      ≤ ‖airyRemainder .aiDeriv N z₂‖ + Real.exp (-(2 * (‖airyZetaComplex u‖ *
          Real.cos (3 / 2 * arg u)))) * (1 + 7 / 72 / ‖airyZetaComplex u‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, hκ, one_mul, norm_exp, neg_re, hre]
        exact mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
    _ ≤ _ := by linarith

/-- On the slit plane, for `N ≥ 1`, the remainder of the normalized `Ai'` expansion is bounded
by the error multiplier times the first neglected term (DLMF 9.7.17). -/
@[dlmf 9.7.E17]
theorem airyAiDeriv_complex_error {z : ℂ} (hz : z ∈ slitPlane) {N : ℕ} (hN : 1 ≤ N) :
    ‖airyRemainder .aiDeriv N z‖ ≤ airyErrorMultiplier N (0) z *
      ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex z ^ N‖ := by
  have hπ := Real.pi_pos
  have hz0 := slitPlane_ne_zero hz
  have hlt : |arg z| < π := by
    rw [mem_slitPlane_iff_arg] at hz
    exact lt_of_le_of_ne (abs_le.mpr ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩) (fun h => by
      rcases abs_eq hπ.le |>.mp h with h' | h'
      · exact hz.1 h'
      · linarith [neg_pi_lt_arg z])
  unfold airyErrorMultiplier
  split_ifs with h1 h2 h3
  · rw [one_mul]; exact DerivativeRemainders.aiDeriv_le_one hz0 h1 hN
  · rcases lt_or_eq_of_le h2 with h | h
    · exact absurd h3 (StieltjesBounds.sin_ne_zero (lt_of_not_ge h1) h)
    · exact DerivativeRemainders.aiDeriv_boundary hz0 h hN
  · rcases lt_or_eq_of_le h2 with h | h
    · rw [min_mul_of_nonneg _ _ (norm_nonneg _)]
      exact le_min (DerivativeRemainders.aiDeriv_le_csc hz0 h h3 hN)
          (DerivativeRemainders.aiDeriv_le_chi hz0 h h3 hN)
    · exfalso; apply h3
      rcases le_or_gt 0 (arg z) with h0 | h0
      · rw [abs_of_nonneg h0] at h; rw [h, show 3 * (2 * π / 3) / 2 = π by ring, Real.sin_pi]
      · rw [abs_of_neg h0] at h
        rw [show arg z = -(2 * π / 3) by linarith, show 3 * -(2 * π / 3) / 2 = -π by ring,
          Real.sin_neg, Real.sin_pi, neg_zero]
  · exact DerivativeRemainders.aiDeriv_third hz0 (lt_of_not_ge h2) hlt hN
end DLMF.Airy

end
