/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.GaussCoefficients
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Asymptotics of Gauss partial sums at one

Andrews, Askey and Roy, *Special Functions*, Theorem 2.1.4, pp. 63–65.
These are ordered finite partial sums of the canonical Gauss coefficients.
The normalized-limit formulation includes vanishing leading coefficients at
terminating upper parameters. No divergent infinite series is totalized as a limit.

## Main results

* `tendsto_sum_gaussHypergeometricCoeff_div_cpow`: Power growth of the Gauss coefficient partial
  sums at argument one
* `tendsto_sum_gaussHypergeometricCoeff_div_log`: Logarithmic growth of the zero-excess Gauss
  coefficient partial sums
-/

public noncomputable section

open Asymptotics Complex Filter Finset
open scoped Topology

namespace DLMF.Hypergeometric

/-- The normalized Gauss coefficient tends to the quotient of Gamma factors. -/
private theorem tendsto_gaussCoeff_normalized {a b c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) :
    Tendsto (fun n : ℕ => gaussHypergeometricCoeff a b c n / (n : ℂ) ^ (a + b - c - 1))
      atTop (𝓝 (Gamma c / (Gamma a * Gamma b))) := by
  by_cases ha : ∀ k : ℕ, a ≠ -k
  · by_cases hb : ∀ k : ℕ, b ≠ -k
    · exact tendsto_gaussHypergeometricCoeff_div_cpow ha hb hc
    · push Not at hb
      obtain ⟨k, rfl⟩ := hb
      rw [Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [gaussHypergeometricCoeff, pochhammer_neg_nat_eq_zero hn]
  · push Not at ha
    obtain ⟨k, rfl⟩ := ha
    rw [Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [gaussHypergeometricCoeff, pochhammer_neg_nat_eq_zero hn]

/-- Positive real part excludes all nonpositive integers. -/
private theorem not_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    s ≠ -(n : ℂ) := by
  intro he
  rw [he, neg_re, natCast_re] at hs
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The binomial coefficient weight for the endpoint comparison series. -/
private def binomialWeight (s : ℂ) (n : ℕ) : ℂ := pochhammer s n / n.factorial

/-- After division by the leading power the binomial weight tends to reciprocal Gamma. -/
private theorem tendsto_binomialWeight_normalized {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => binomialWeight s n / (n : ℂ) ^ (s - 1))
      atTop (𝓝 (1 / Gamma s)) := by
  have h := tendsto_gaussHypergeometricCoeff_div_cpow
    (not_neg_nat_of_re_pos hs) (not_neg_nat_of_re_pos (by simp : 0 < (1 : ℂ).re))
    (not_neg_nat_of_re_pos (by simp : 0 < (1 : ℂ).re))
  simp only [add_sub_cancel_right, Gamma_one, mul_one] at h
  refine h.congr ?_
  intro n
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [binomialWeight, gaussHypergeometricCoeff, pochhammer_nat_one]
  field_simp

/-- Summing binomial weights increases the parameter by one. -/
private theorem sum_binomialWeight_succ (s : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), binomialWeight s k = binomialWeight (s + 1) n := by
  induction n with
  | zero => simp [binomialWeight, pochhammer_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, binomialWeight, binomialWeight, binomialWeight,
      pochhammer_succ_left s, pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp
    ring

/-- The normalized binomial partial sum tends to the shifted reciprocal Gamma value. -/
private theorem tendsto_sum_binomialWeight_normalized {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, binomialWeight s k) / (n : ℂ) ^ s)
      atTop (𝓝 (1 / Gamma (s + 1))) := by
  have hnext : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have h := tendsto_binomialWeight_normalized hnext
  simp only [add_sub_cancel_right] at h
  have hlim : Tendsto (fun n : ℕ => 1 + s / (n : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat s).const_add 1
  have hh := h.div hlim one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    rw [sum_binomialWeight_succ]
    simp only [Pi.div_apply, binomialWeight, pochhammer_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    have hn₁ : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn₂ : s + (n + 1 : ℂ) ≠ 0 := by
      intro he
      apply not_neg_nat_of_re_pos hs (n + 1)
      simpa only [Nat.cast_succ] using eq_neg_iff_add_eq_zero.mpr he
    have hn₃ : (n + 1 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn₁)
    rw [show s + 1 + (n : ℂ) = s + ((n : ℂ) + 1) by ring,
      show 1 + s / ((n : ℂ) + 1) = (s + ((n : ℂ) + 1)) / ((n : ℂ) + 1) by
        field_simp; ring]
    field_simp

/-- For a positive real parameter the binomial weight agrees with its norm after embedding. -/
private theorem ofReal_norm_binomialWeight {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (↑‖binomialWeight (r : ℂ) n‖ : ℂ) = binomialWeight (r : ℂ) n := by
  have hP (n : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ pochhammer (r : ℂ) n = t := by
    induction n with
    | zero => exact ⟨1, zero_le_one, by simp [pochhammer_zero]⟩
    | succ n ih =>
      obtain ⟨t, ht, he⟩ := ih
      refine ⟨t * (r + n), mul_nonneg ht (by positivity), ?_⟩
      rw [pochhammer_succ, he, ofReal_mul, ofReal_add, ofReal_natCast]
  obtain ⟨t, ht, he⟩ := hP n
  rw [binomialWeight, he, ← ofReal_natCast, ← ofReal_div, norm_real, Real.norm_of_nonneg]
  positivity

/-- The norm of a positive integer power depends only on the real part of its exponent. -/
private theorem norm_natCast_cpow_eventually_eq {s t : ℂ} (h : s.re = t.re) :
    (fun n : ℕ => ‖(n : ℂ) ^ s‖) =ᶠ[atTop] fun n => ‖(n : ℂ) ^ t‖ := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [norm_natCast_cpow_of_pos hn] using congrArg (fun x : ℝ => (n : ℝ) ^ x) h

/-- Complex powers with positive real exponent part grow without bound in norm. -/
private theorem tendsto_norm_natCast_cpow_atTop {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ‖(n : ℂ) ^ s‖) atTop atTop := by
  refine ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_natCast_cpow_of_pos hn]
  rfl

/-- A coefficient error that is little-o of a nonnegative reference sequence remains
negligible after summing and normalizing. -/
private theorem tendsto_sum_div_of_approximation {u v : ℕ → ℂ} {w : ℕ → ℝ} {d : ℕ → ℂ}
    {L : ℂ} (herror : (fun k => u k - v k) =o[atTop] w) (hw : 0 ≤ w)
    (hdiv : Tendsto (fun n => ∑ k ∈ range n, w k) atTop atTop)
    (hO : (fun n => ∑ k ∈ range n, w k) =O[atTop] d)
    (hv : Tendsto (fun n => (∑ k ∈ range n, v k) / d n) atTop (𝓝 L)) :
    Tendsto (fun n => (∑ k ∈ range n, u k) / d n) atTop (𝓝 L) := by
  have hs := ((herror.sum_range hw hdiv).trans_isBigO hO).tendsto_div_nhds_zero.add hv
  rw [zero_add] at hs
  refine hs.congr fun n => ?_
  rw [sum_sub_distrib, ← add_div, sub_add_cancel]

/-- Power growth of the Gauss coefficient partial sums at argument one.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.1.4, pp. 63–65. The reciprocal-gamma convention
includes terminating
upper parameters, where the normalized limit is zero. -/
theorem tendsto_sum_gaussHypergeometricCoeff_div_cpow {a b c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hexcess : 0 < (a + b - c).re) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, gaussHypergeometricCoeff a b c n) /
        (N : ℂ) ^ (a + b - c)) atTop
      (𝓝 (Gamma c / (Gamma a * Gamma b * (a + b - c)))) := by
  let s := a + b - c
  let K := Gamma c / (Gamma a * Gamma b)
  let v (n : ℕ) := (K * Gamma s) * binomialWeight s n
  let w (n : ℕ) := ‖binomialWeight (s.re : ℂ) n‖
  let d (n : ℕ) := (n : ℂ) ^ s
  have hs : s ≠ 0 := by
    intro he
    change 0 < s.re at hexcess
    simp [he] at hexcess
  have hGs : Gamma s ≠ 0 := Gamma_ne_zero (not_neg_nat_of_re_pos hexcess)
  have hN := tendsto_gaussCoeff_normalized (a := a) (b := b) hc
  have hv := (tendsto_binomialWeight_normalized hexcess).const_mul (K * Gamma s)
  rw [show K * Gamma s * (1 / Gamma s) = K by field_simp] at hv
  have herr := hN.sub hv
  change Tendsto (fun n => gaussHypergeometricCoeff a b c n / (n : ℂ) ^ (s - 1) -
      (K * Gamma s) * (binomialWeight s n / (n : ℂ) ^ (s - 1))) atTop (𝓝 (K - K)) at herr
  simp only [sub_self, ← mul_div_assoc, ← sub_div] at herr
  have hsmall : (fun n => gaussHypergeometricCoeff a b c n - v n) =o[atTop]
      (fun n : ℕ => (n : ℂ) ^ (s - 1)) :=
    isLittleO_of_tendsto' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact fun he => (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)) he).elim) herr
  have hr : 0 < ((s.re : ℂ)).re := by simpa only [ofReal_re] using hexcess
  have hwr := tendsto_binomialWeight_normalized hr
  have hW : (fun n : ℕ => (n : ℂ) ^ (s - 1)) =O[atTop] w := by
    apply IsBigO.of_norm_left
    apply (isBigO_of_div_tendsto_nhds_of_ne_zero hwr (by
      exact one_div_ne_zero (Gamma_ne_zero (not_neg_nat_of_re_pos hr)))).norm_right.norm_left.congr'
      ?_ (EventuallyEq.refl _ _)
    exact norm_natCast_cpow_eventually_eq (by simp)
  have hsumW := (tendsto_sum_binomialWeight_normalized hr).norm
  have hWSum : ∀ n : ℕ, ‖∑ k ∈ range n, binomialWeight (s.re : ℂ) k‖ =
      ∑ k ∈ range n, w k := by
    intro n
    have he : (↑(∑ k ∈ range n, w k) : ℂ) =
        ∑ k ∈ range n, binomialWeight (s.re : ℂ) k := by
      rw [ofReal_sum]
      exact sum_congr rfl fun k _ => ofReal_norm_binomialWeight hexcess.le k
    rw [← he, norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun k _ => norm_nonneg _
  have hsum : Tendsto (fun n => (∑ k ∈ range n, w k) / ‖d n‖)
      atTop (𝓝 ‖1 / Gamma ((s.re : ℂ) + 1)‖) := by
    refine hsumW.congr' ?_
    exact (norm_natCast_cpow_eventually_eq (s := (s.re : ℂ)) (t := s) (by simp)).mono
      fun n hn => by
        change ‖(∑ k ∈ range n, binomialWeight (s.re : ℂ) k) / (n : ℂ) ^ (s.re : ℂ)‖ =
          (∑ k ∈ range n, w k) / ‖d n‖
        rw [norm_div, hWSum]
        exact congrArg (fun r : ℝ => (∑ k ∈ range n, w k) / r) hn
  have hdiv : Tendsto (fun n => ∑ k ∈ range n, w k) atTop atTop := by
    have hpos : 0 < ‖1 / Gamma ((s.re : ℂ) + 1)‖ := by
      apply norm_pos_iff.mpr
      exact one_div_ne_zero (Gamma_ne_zero (not_neg_nat_of_re_pos (by
        simp only [add_re, ofReal_re, one_re]; linarith [hexcess])))
    refine (hsum.pos_mul_atTop hpos (tendsto_norm_natCast_cpow_atTop hexcess)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr
      (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))))
  have hsumO : (fun n => ∑ k ∈ range n, w k) =O[atTop] d := by
    apply IsBigO.of_norm_right
    apply isBigO_of_div_tendsto_nhds _ _ hsum
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact fun he => (norm_ne_zero_iff.mpr
      (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))) he).elim
  have hsumv := (tendsto_sum_binomialWeight_normalized hexcess).const_mul (K * Gamma s)
  rw [Gamma_add_one s hs,
    show (K * Gamma s) * (1 / (s * Gamma s)) = K / s by field_simp] at hsumv
  have hsumv' : Tendsto (fun n => (∑ k ∈ range n, v k) / d n) atTop (𝓝 (K / s)) := by
    refine hsumv.congr fun n => ?_
    simp only [v, d, ← mul_sum, mul_div_assoc, s]
  simpa only [K, s, div_div] using tendsto_sum_div_of_approximation
    (hsmall.trans_isBigO hW) (fun n => norm_nonneg _) hdiv hsumO hsumv'

/-- Harmonic partial sums divided by the logarithm tend to one. -/
private theorem tendsto_sum_natCast_inv_div_log :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (k : ℝ)⁻¹) / Real.log n)
      atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop := by
    refine (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr ?_
    intro n
    change Real.log ((↑(n + 1) : ℝ)) = Real.log ((n : ℝ) + 1)
    rw [Nat.cast_succ]
  have hs := Real.tendsto_harmonic_sub_log_add_one.mul hlog.inv_tendsto_atTop
  rw [mul_zero] at hs
  have ht := hs.const_add (1 : ℝ)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hlog0 : Real.log ((n : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
  simp only [Pi.inv_apply, Finset.sum_range_succ', Nat.cast_zero, inv_zero, add_zero, harmonic,
    Rat.cast_sum, Rat.cast_inv, Nat.cast_succ]
  push_cast
  field_simp
  ring

/-- Logarithmic growth of the zero-excess Gauss coefficient partial sums.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.1.4, pp. 63–65. The lower parameter is regular,
while every upper
parameter is permitted through the reciprocal-gamma normalization. -/
theorem tendsto_sum_gaussHypergeometricCoeff_div_log {a b : ℂ}
    (hc : ∀ k : ℕ, a + b ≠ -(k : ℂ)) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, gaussHypergeometricCoeff a b (a + b) n) /
        (Real.log N : ℂ)) atTop (𝓝 (Gamma (a + b) / (Gamma a * Gamma b))) := by
  let K := Gamma (a + b) / (Gamma a * Gamma b)
  let w (n : ℕ) := (n : ℝ)⁻¹
  let v (n : ℕ) := K * (n : ℂ)⁻¹
  let d (n : ℕ) := (Real.log n : ℂ)
  have h := tendsto_gaussCoeff_normalized (a := a) (b := b) hc
  simp only [sub_self, zero_sub, cpow_neg, cpow_one] at h
  have herr : Tendsto (fun n : ℕ => (gaussHypergeometricCoeff a b (a + b) n - v n) /
      (n : ℂ)⁻¹) atTop (𝓝 0) := by
    have he := h.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => K) atTop (𝓝 K))
    rw [show Gamma (a + b) / (Gamma a * Gamma b) - K = 0 from sub_self K] at he
    refine he.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    dsimp only [v]
    rw [sub_div, mul_div_cancel_right₀ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
  have ho : (fun n => gaussHypergeometricCoeff a b (a + b) n - v n) =o[atTop] w := by
    have he := isLittleO_of_tendsto' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact fun he => (inv_ne_zero (Nat.cast_ne_zero.mpr hn) he).elim) herr
    exact he.norm_right.congr_right (fun n => by
      rw [← ofReal_natCast, ← ofReal_inv, norm_real, Real.norm_of_nonneg]
      positivity)
  have hsum := tendsto_sum_natCast_inv_div_log
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdiv : Tendsto (fun n => ∑ k ∈ range n, w k) atTop atTop := by
    refine (hsum.pos_mul_atTop zero_lt_one hlog).congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hsumO : (fun n => ∑ k ∈ range n, w k) =O[atTop] d := by
    have hO : (fun n => ∑ k ∈ range n, w k) =O[atTop] (fun n : ℕ => Real.log n) :=
      isBigO_of_div_tendsto_nhds (by
        filter_upwards [hlog.eventually_gt_atTop 0] with n hn
        exact fun h => (hn.ne' h).elim) 1 hsum
    exact isBigO_ofReal_right.mpr hO
  have hsumv : Tendsto (fun n => (∑ k ∈ range n, v k) / d n) atTop (𝓝 K) := by
    have H := ((Complex.continuous_ofReal.tendsto _).comp hsum).const_mul K
    rw [ofReal_one, mul_one] at H
    refine H.congr fun n => ?_
    simp only [Function.comp_apply, ofReal_div, ofReal_sum, ofReal_inv, ofReal_natCast, v, d,
      ← mul_sum, mul_div_assoc]
  exact tendsto_sum_div_of_approximation ho (fun n => by positivity) hdiv hsumO hsumv

end DLMF.Hypergeometric
