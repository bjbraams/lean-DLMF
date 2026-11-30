/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.Basic.IncompleteBeta
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.IncompleteGamma.BetaEndpointData
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.IncompleteGamma.Beta

/-!
# Incomplete-Beta parameter growth and minimality

For fixed `q > 0` and `0 < x < 1`, the incomplete-Beta function satisfies
`I_x(a,q) ~ x^a (1-x)^(q-1) a^(q-1) / Γ(q)` as real `a → ∞`.
The leading equivalent follows from DLMF 8.18.1 and the Gamma ratio limit of
DLMF 5.11.12. Its restriction to `a = p+n`, `p > 0`, gives a consecutive-parameter
ratio tending to `x` and decay to zero. This is minimality relative to the
constant solution of the homogeneous three-term recurrence.

Temme, *Special Functions* (1996), Chapter 13, §13.3, Example 5, pages 340–341.
The proofs reuse the existing fixed-argument Beta remainder and Gamma-ratio APIs.
Mathlib supplies asymptotic equivalence, affine quotient limits and exponential
power decay. The bridge from the continued function to the integral definition
keeps the real-argument convention explicit.

## Main results

* `regularizedIncompleteBeta_isEquivalent_leadingTerm`: the continuous-parameter equivalent.
* `regularizedIncompleteBeta_add_nat_isEquivalent`: the natural upper-parameter equivalent.
* `tendsto_regularizedIncompleteBeta_add_nat_ratio`: consecutive ratios tend to `x`.
* `tendsto_regularizedIncompleteBeta_add_nat_zero`: minimality against a constant solution.
-/

public noncomputable section

open Complex Filter Asymptotics Set
open scoped Topology Real

namespace DLMF.Statistical.Real

/-- The leading fixed-argument incomplete-Beta equivalent in normalized ratio form,
as its positive real upper parameter tends to infinity. -/
theorem tendsto_regularizedIncompleteBeta_div_leadingTerm {q x : ℝ}
    (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun a : ℝ => regularizedIncompleteBeta a q x /
      ((x : ℂ) ^ (a : ℂ) * (1 - x : ℂ) ^ ((q : ℂ) - 1) *
        (a : ℂ) ^ ((q : ℂ) - 1) / Gamma q)) atTop (𝓝 1) := by
  let K : ℝ → ℂ := fun a => (x : ℂ) ^ (a : ℂ) * (1 - x : ℂ) ^ ((q : ℂ) - 1)
  let C : ℝ → ℂ := fun a => Gamma ((a : ℂ) + 1) * Gamma q
  let R : ℝ → ℂ := fun a => regularizedIncompleteBeta a q x /
    (Gamma ((a : ℂ) + q) * K a) - 1 / C a
  have ho : R =O[atTop] (fun a : ℝ => 1 / Gamma ((a : ℂ) + 2)) := by
    have ho : (fun a : ℝ => DLMF.Statistical.regularizedIncompleteBeta a q x /
        (Gamma ((a : ℂ) + q) * K a) - 1 / C a) =O[atTop]
        (fun a : ℝ => 1 / Gamma ((a : ℂ) + 2)) := by
      simpa only [C, K, Nat.cast_one, Finset.sum_range_one, pow_zero, zero_add,
        add_zero, sub_zero, one_div, mul_assoc, Nat.cast_zero, add_assoc,
        one_add_one_eq_two] using incompleteBeta_large_a_fixed_x hq hx hx1 1
    apply ho.congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    dsimp only [R]
    rw [DLMF.Statistical.regularizedIncompleteBeta_ofReal (by simpa using ha)
      (by simpa using hq) ⟨hx.le, hx1.le⟩]
  have hprod := ho.mul (isBigO_refl C atTop)
  have hsmall : Tendsto (fun a : ℝ => (1 / Gamma ((a : ℂ) + 2)) * C a) atTop (𝓝 0) := by
    have ht : Tendsto (fun a : ℝ => ((a + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have hh := ht.ofReal.mul_const (Gamma (q : ℂ))
    simp only [Complex.ofReal_zero, zero_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hGa : Gamma ((a : ℂ) + 1) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by simpa using (show 0 < a + 1 by linarith))
    have ha1 : (a : ℂ) + 1 ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hh
      linarith
    dsimp only [C]
    rw [show (a : ℂ) + 2 = ((a : ℂ) + 1) + 1 by ring,
      Gamma_add_one _ ha1, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    field_simp
  have hzero : Tendsto (fun a => R a * C a) atTop (𝓝 0) := hprod.trans_tendsto hsmall
  have hone := hzero.add_const (1 : ℂ)
  simp only [zero_add] at hone
  have hΓ := DLMF.Gamma.Gamma_ratio_power (a := (q : ℂ)) (b := 1)
  have hmain := hone.mul hΓ
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hGa : Gamma ((a : ℂ) + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using (show 0 < a + 1 by linarith))
  have hGaq : Gamma ((a : ℂ) + q) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using add_pos ha hq)
  have hGq : Gamma (q : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hq)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (1 - x : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hx1.ne'
  have hK : K a ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hx0))
    (cpow_ne_zero_iff.mpr (Or.inl hy0))
  have hp : (a : ℂ) ^ ((q : ℂ) - 1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))
  dsimp only [R, C, K]
  have hxp := (mul_ne_zero_iff.mp hK).1
  have hyp := (mul_ne_zero_iff.mp hK).2
  field_simp [hGa, hGaq, hGq, hxp, hyp, hp]
  ring

/-- The leading incomplete-Beta equivalent for a fixed argument `0 < x < 1` and
positive second parameter, a leading-order consequence of DLMF 8.18.1. -/
@[dlmf 8.18.E1 "special case: leading equivalent for positive real parameters"]
theorem regularizedIncompleteBeta_isEquivalent_leadingTerm {q x : ℝ}
    (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) :
    (fun a : ℝ => regularizedIncompleteBeta a q x) ~[atTop]
      (fun a : ℝ => ((x ^ a * (1 - x) ^ (q - 1) * a ^ (q - 1) /
        _root_.Real.Gamma q : ℝ) : ℂ)) := by
  apply isEquivalent_of_tendsto_one
  apply (tendsto_regularizedIncompleteBeta_div_leadingTerm hq hx hx1).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  simp only [Pi.div_apply, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cpow hx.le,
    Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x), Complex.ofReal_cpow ha.le,
    Complex.ofReal_sub, Complex.ofReal_one, ← Complex.Gamma_ofReal]

/-- The incomplete-beta equivalent for an upper parameter growing through integers.
Temme Chapter 13, Example 5, pages 340–341. -/
theorem regularizedIncompleteBeta_add_nat_isEquivalent {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) :
    (fun n : ℕ => regularizedIncompleteBeta (p + n) q x) ~[atTop]
      (fun n : ℕ => ((x ^ ((n : ℝ) + p) * (1 - x) ^ (q - 1) *
        (n : ℝ) ^ (q - 1) / _root_.Real.Gamma q : ℝ) : ℂ)) := by
  have hpow (a r : ℝ) :
      Tendsto (fun n : ℕ => (((a + n) / n) ^ r : ℝ)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun n : ℕ => (a + n) / n) atTop (𝓝 (1 : ℝ)) := by
      simpa only [one_mul, zero_add, div_one] using
        tendsto_add_mul_div_add_mul_atTop_nhds a 0 (1 : ℝ) (d := 1) one_ne_zero
    have h := hrat.rpow_const (p := r) (Or.inl one_ne_zero)
    simpa only [_root_.Real.one_rpow] using h
  have ht : Tendsto (fun n : ℕ => p + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop p tendsto_natCast_atTop_atTop
  have hmain := (regularizedIncompleteBeta_isEquivalent_leadingTerm hq hx hx1).comp_tendsto ht
  have hstep : (fun n : ℕ =>
      ((x ^ (p + n) * (1 - x) ^ (q - 1) * (p + n) ^ (q - 1) /
        _root_.Real.Gamma q : ℝ) : ℂ)) ~[atTop]
      (fun n : ℕ => ((x ^ ((n : ℝ) + p) * (1 - x) ^ (q - 1) *
        (n : ℝ) ^ (q - 1) / _root_.Real.Gamma q : ℝ) : ℂ)) := by
    apply isEquivalent_of_tendsto_one
    have h := (hpow p (q - 1)).ofReal
    simp only [Complex.ofReal_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpa : 0 < p + n := by positivity
    have hxp : x ^ (p + (n : ℝ)) ≠ 0 := (_root_.Real.rpow_pos_of_pos hx _).ne'
    have hyp : (1 - x) ^ (q - 1) ≠ 0 :=
      (_root_.Real.rpow_pos_of_pos (by linarith : 0 < 1 - x) _).ne'
    have hGq : _root_.Real.Gamma q ≠ 0 := (_root_.Real.Gamma_pos_of_pos hq).ne'
    simp only [Pi.div_apply]
    rw [← Complex.ofReal_div]
    congr 1
    rw [_root_.Real.div_rpow hpa.le hn0.le, show (n : ℝ) + p = p + n by ring]
    field_simp [hxp, hyp, hGq]
  apply (show (fun n : ℕ => regularizedIncompleteBeta (p + n) q x) ~[atTop]
      (fun n : ℕ => ((x ^ (p + n) * (1 - x) ^ (q - 1) * (p + n) ^ (q - 1) /
        _root_.Real.Gamma q : ℝ) : ℂ)) from ?_).trans hstep
  simpa only [Function.comp_def, Complex.ofReal_add, Complex.ofReal_natCast] using hmain

/-- The consecutive upper-parameter ratio tends to the fixed beta argument.
Temme Chapter 13, Example 5, pages 340–341. -/
theorem tendsto_regularizedIncompleteBeta_add_nat_ratio {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => regularizedIncompleteBeta (p + (n + 1 : ℕ)) q x /
      regularizedIncompleteBeta (p + n) q x) atTop (𝓝 (x : ℂ)) := by
  have hpow (a r : ℝ) :
      Tendsto (fun n : ℕ => (((a + n) / n) ^ r : ℝ)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun n : ℕ => (a + n) / n) atTop (𝓝 (1 : ℝ)) := by
      simpa only [one_mul, zero_add, div_one] using
        tendsto_add_mul_div_add_mul_atTop_nhds a 0 (1 : ℝ) (d := 1) one_ne_zero
    have h := hrat.rpow_const (p := r) (Or.inl one_ne_zero)
    simpa only [_root_.Real.one_rpow] using h
  let F : ℕ → ℂ := fun n => regularizedIncompleteBeta (p + n) q x
  let g : ℕ → ℂ := fun n => ((x ^ ((n : ℝ) + p) * (1 - x) ^ (q - 1) *
    (n : ℝ) ^ (q - 1) / _root_.Real.Gamma q : ℝ) : ℂ)
  have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply Complex.ofReal_ne_zero.mpr
    exact (by positivity : 0 < x ^ ((n : ℝ) + p) * (1 - x) ^ (q - 1) *
      (n : ℝ) ^ (q - 1) / _root_.Real.Gamma q).ne'
  have hnorm : Tendsto (fun n => F n / g n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp
      (regularizedIncompleteBeta_add_nat_isEquivalent hp hq hx hx1)
  have hnormNext := hnorm.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => g (n + 1) / g n) atTop (𝓝 (x : ℂ)) := by
    have h := (hpow 1 (q - 1)).ofReal.mul_const (x : ℂ)
    simp only [Complex.ofReal_one, one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hxp : x ^ ((n : ℝ) + p) ≠ 0 := (_root_.Real.rpow_pos_of_pos hx _).ne'
    have hyp : (1 - x) ^ (q - 1) ≠ 0 :=
      (_root_.Real.rpow_pos_of_pos (by linarith : 0 < 1 - x) _).ne'
    have hGq : _root_.Real.Gamma q ≠ 0 := (_root_.Real.Gamma_pos_of_pos hq).ne'
    have hnr : (n : ℝ) ^ (q - 1) ≠ 0 := (_root_.Real.rpow_pos_of_pos hn0 _).ne'
    dsimp only [g]
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    rw [_root_.Real.div_rpow (by positivity : 0 ≤ 1 + (n : ℝ)) hn0.le,
      show (1 : ℝ) + n = n + 1 by ring,
      show (n : ℝ) + 1 + p = ((n : ℝ) + p) + 1 by ring,
      _root_.Real.rpow_add hx, _root_.Real.rpow_one]
    field_simp [hxp, hyp, hGq, hnr]
  have hh := (hnormNext.div hnorm one_ne_zero).mul hratio
  simp only [div_self one_ne_zero, one_mul] at hh
  apply hh.congr'
  filter_upwards [hne, (tendsto_add_atTop_nat 1).eventually hne,
    hnorm.eventually (eventually_ne_nhds one_ne_zero)] with n hn hn1 hFn
  have hF0 : F n ≠ 0 := by
    intro he
    simp only [he, zero_div] at hFn
    exact hFn rfl
  dsimp only [F] at hF0
  dsimp only [Function.comp_def, Pi.div_apply, F]
  field_simp [hn, hn1, hF0]

/-- Decay to zero is minimality against the constant solution of the beta recurrence.
Temme Chapter 13, Example 5, pages 340–341. -/
theorem tendsto_regularizedIncompleteBeta_add_nat_zero {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => regularizedIncompleteBeta (p + n) q x) atTop (𝓝 0) := by
  have hweight :
    Tendsto (fun n : ℕ => ((x ^ ((n : ℝ) + p) * (1 - x) ^ (q - 1) *
      (n : ℝ) ^ (q - 1) / _root_.Real.Gamma q : ℝ) : ℂ)) atTop (𝓝 0)  := by
    have hrate : 0 < -_root_.Real.log x := neg_pos.mpr (_root_.Real.log_neg hx hx1)
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q - 1)
      (-_root_.Real.log x) hrate).comp tendsto_natCast_atTop_atTop
    have hc := h.const_mul (x ^ p * (1 - x) ^ (q - 1) / _root_.Real.Gamma q)
    simp only [mul_zero] at hc
    have he := hc.ofReal
    simp only [Complex.ofReal_zero] at he
    apply he.congr'
    filter_upwards with n
    dsimp only [Function.comp_def]
    congr 1
    simp only [neg_neg]
    rw [_root_.Real.rpow_add hx, _root_.Real.rpow_def_of_pos hx (n : ℝ)]
    ring
  exact (regularizedIncompleteBeta_add_nat_isEquivalent hp hq hx hx1).isBigO
    |>.trans_tendsto hweight


end DLMF.Statistical.Real
