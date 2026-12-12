/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.WellPoisedFiniteSummations
import Mathlib.Analysis.PSeries
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Dougall's nonterminating `₅F₄` sum (DLMF 16.4.9)

The identity follows by setting one upper parameter of the terminating `₇F₆`
sum to `a + s + N`, where `s = a - b - c - d + 1`, and letting `N` tend to infinity.
The coefficients below the midpoint admit a summable majorant. Above the midpoint,
coefficient decay controls the harmonic bound from the extra finite Pochhammer factors.
The canceled coefficient gives the sum at exceptional central parameters as well.
-/

public noncomputable section

open Complex Finset Filter Set
open scoped Classical Nat Topology

namespace DLMF.Hypergeometric

/-- Finite product formula for the rising factorial in Dougall’s sum. -/
private theorem pochhammer_eq_prod_range_dougall (a : ℂ) (k : ℕ) :
    pochhammer a k = ∏ j ∈ range k, (a + (j : ℂ)) := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih => rw [pochhammer_succ, prod_range_succ, ih]

/-- Ratio of rising factorials with large positive shift. -/
private def dougallRisingRatio (a s : ℂ) (N k : ℕ) : ℂ :=
  pochhammer (a + s + N) k / pochhammer (a + 1 + N) k

/-- Ratio of terminating factorials with a negative integer shift. -/
private def dougallFallingRatio (s : ℂ) (N k : ℕ) : ℂ :=
  pochhammer (-(N : ℂ)) k / pochhammer (1 - s - N) k

/-- The falling ratio denominator stays nonzero through the truncation. -/
private theorem dougallFalling_den_ne (s : ℂ) (hs : 0 < s.re) (N k : ℕ) (hk : k ≤ N) :
    pochhammer (1 - s - N) k ≠ 0 := by
  have he := pochhammer_reflect (s + (N : ℂ) - k) k
  rw [show 1 - (s + (N : ℂ) - k) - k = 1 - s - N by ring] at he
  rw [he]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (pochhammer_ne_zero_of_re_pos ?_ _)
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  simp only [add_re, sub_re, natCast_re]
  linarith

/-- A uniform norm estimate for the rising factorial ratio. -/
private theorem dougallRisingRatio_norm_le (a s : ℂ) (N k : ℕ) (hN₀ : 0 < N)
    (hN : (N : ℝ) / 2 ≤ (a + 1 + (N : ℂ)).re) (hk : k ≤ N) :
    ‖dougallRisingRatio a s N k‖ ≤ Real.exp (2 * ‖s - 1‖) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hterm (j : ℕ) :
      ‖(a + s + (N : ℂ) + j) / (a + 1 + (N : ℂ) + j)‖ ≤
        Real.exp (2 * ‖s - 1‖ / N) := by
    let d := a + 1 + (N : ℂ) + j
    have hre : (N : ℝ) / 2 ≤ d.re := by
      simpa only [d, add_re, natCast_re] using
        hN.trans (le_add_of_nonneg_right (Nat.cast_nonneg j : (0 : ℝ) ≤ j))
    have hd : (N : ℝ) / 2 ≤ ‖d‖ := hre.trans ((le_abs_self _).trans (abs_re_le_norm d))
    have hd₀ : d ≠ 0 := norm_pos_iff.mp ((half_pos hN').trans_le hd)
    have hform : (a + s + (N : ℂ) + j) / d = 1 + (s - 1) / d := by
      field_simp [hd₀]
      dsimp only [d]
      ring
    change ‖(a + s + (N : ℂ) + j) / d‖ ≤ _
    rw [hform]
    calc
      _ ≤ 1 + ‖s - 1‖ / ‖d‖ := by
        simpa only [norm_one, norm_div] using norm_add_le (1 : ℂ) ((s - 1) / d)
      _ ≤ 1 + ‖s - 1‖ / ((N : ℝ) / 2) :=
        add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hN') hd) _
      _ = 1 + 2 * ‖s - 1‖ / N := by ring
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (2 * ‖s - 1‖ / N)
  rw [dougallRisingRatio, pochhammer_eq_prod_range_dougall, pochhammer_eq_prod_range_dougall,
    ← prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ _j ∈ range k, Real.exp (2 * ‖s - 1‖ / N) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hterm j)
    _ = Real.exp ((k : ℝ) * (2 * ‖s - 1‖ / N)) := by
      simp only [prod_const, card_range, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      rw [← mul_div_assoc, div_le_iff₀ hN']
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 2 * ‖s - 1‖)

/-- Norm control of the falling ratio before the terminal index. -/
private theorem dougallFallingRatio_norm_le_of_lt (s : ℂ) (hs : 0 < s.re) (N k : ℕ)
    (hk : k < N) : ‖dougallFallingRatio s N k‖ ≤ (N : ℝ) / ((N : ℝ) - k) := by
  induction k with
  | zero =>
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [dougallFallingRatio, pochhammer_zero, div_self hN]
  | succ k ih =>
    have h₁ : 0 < (N : ℝ) - (k + 1 : ℕ) := by
      have h' : (↑(k + 1 : ℕ) : ℝ) < N := by exact_mod_cast hk
      linarith
    have h₂ : 0 < (N : ℝ) - k := by
      have h' : (k : ℝ) < N := by exact_mod_cast (show k < N by omega)
      linarith
    have hn : ‖(-(N : ℂ)) + k‖ = (N : ℝ) - k := by
      rw [← ofReal_natCast, ← ofReal_natCast k, ← ofReal_neg, ← ofReal_add, norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have hd : (N : ℝ) - (k + 1 : ℕ) ≤ ‖1 - s - (N : ℂ) + k‖ := by
      have he := (neg_abs_le (1 - s - (N : ℂ) + k).re).trans'
        (neg_le_neg (abs_re_le_norm (1 - s - (N : ℂ) + k)))
      simp only [sub_re, add_re, one_re, natCast_re] at he
      push_cast
      linarith
    simp only [dougallFallingRatio, pochhammer_succ, ← div_mul_div_comm, norm_mul, norm_div]
    calc
      _ ≤ ((N : ℝ) / ((N : ℝ) - k)) * (((N : ℝ) - k) / ((N : ℝ) - (k + 1 : ℕ))) := by
        apply mul_le_mul
        · simpa only [dougallFallingRatio, norm_div] using ih (by omega)
        · rw [hn]
          exact div_le_div_of_nonneg_left h₂.le h₁ hd
        · positivity
        · positivity
      _ = _ := by
        rw [← mul_div_assoc, div_mul_cancel₀ _ h₂.ne']

/-- The falling ratio bound extends to the terminal index. -/
private theorem dougallFallingRatio_norm_le (s : ℂ) (hs : 0 < s.re) (N k : ℕ)
    (hN : 0 < N) (hk : k ≤ N) :
    ‖dougallFallingRatio s N k‖ ≤ (2 * max 1 (1 / s.re) * (N : ℝ)) / ((N - k : ℕ) + 1 : ℕ) := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · have hpos : 0 < (N : ℝ) - k := by
      exact sub_pos.mpr (by exact_mod_cast hlt)
    have hgt : 1 ≤ (N : ℝ) - k := by
      have h' : (↑(k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hlt
      push_cast at h'
      linarith
    have hu := dougallFallingRatio_norm_le_of_lt s hs N k hlt
    refine hu.trans ?_
    push_cast [Nat.cast_sub hk]
    have hK : 1 ≤ max 1 (1 / s.re) := le_max_left _ _
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hK
        (mul_nonneg (Nat.cast_nonneg N) hpos.le),
      mul_le_mul_of_nonneg_left hgt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hprev := dougallFallingRatio_norm_le_of_lt s hs (N + 1) N (by omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, div_one] at hprev
    have hpos : 0 < ‖s‖ := hs.trans_le ((le_abs_self _).trans (abs_re_le_norm s))
    have ha : (-(↑N.succ : ℂ)) + N = -1 := by push_cast; ring
    have hb : (1 - s - (↑N.succ : ℂ) + N) = -s := by push_cast; ring
    simp only [dougallFallingRatio, Nat.succ_eq_add_one, pochhammer_succ,
      ← div_mul_div_comm, norm_mul, norm_div, Nat.sub_self, zero_add, Nat.cast_one, div_one, ha,
      hb, norm_neg, norm_one]
    rw [show (↑(N + 1) : ℝ) = N + 1 by push_cast; rfl]
    have hQ : 1 / ‖s‖ ≤ max 1 (1 / s.re) :=
      (div_le_div_of_nonneg_left zero_le_one hs ((le_abs_self _).trans (abs_re_le_norm s))).trans
        (le_max_right _ _)
    have hP := mul_le_mul hprev hQ (by positivity : 0 ≤ 1 / ‖s‖)
      (by positivity : (0 : ℝ) ≤ N + 1)
    simp only [dougallFallingRatio, norm_div] at hP
    have hK : 0 ≤ max 1 (1 / s.re) := zero_le_one.trans (le_max_left _ _)
    exact hP.trans (by nlinarith [mul_nonneg hK (show (0 : ℝ) ≤ N + 1 by positivity)])


/-- A quotient of equally growing shifted integers tends to one. -/
private theorem tendsto_natCast_add_div_natCast_add (u v : ℂ) :
    Tendsto (fun n : ℕ => ((n : ℂ) + u) / ((n : ℂ) + v)) atTop (𝓝 1) := by
  have hU : Tendsto (fun n : ℕ => 1 + u / (n : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat u).const_add 1
  have hV : Tendsto (fun n : ℕ => 1 + v / (n : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat v).const_add 1
  have h := hU.div hV (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Pi.div_apply]
  rw [show 1 + u / (n : ℂ) = ((n : ℂ) + u) / n by field_simp [hn₀],
    show 1 + v / (n : ℂ) = ((n : ℂ) + v) / n by field_simp [hn₀],
    div_div_div_cancel_right₀ hn₀]

/-- At fixed degree the rising ratio tends to one. -/
private theorem tendsto_dougallRisingRatio (a s : ℂ) (k : ℕ) :
    Tendsto (fun N => dougallRisingRatio a s N k) atTop (𝓝 1) := by
  have H (j : ℕ) : Tendsto (fun N : ℕ => (a + s + (N : ℂ) + j) / (a + 1 + (N : ℂ) + j))
      atTop (𝓝 1) := by
    refine (tendsto_natCast_add_div_natCast_add (a + s + j) (a + 1 + j)).congr fun N => ?_
    rw [show (N : ℂ) + (a + s + j) = a + s + N + j by ring,
      show (N : ℂ) + (a + 1 + j) = a + 1 + N + j by ring]
  have h := tendsto_finsetProd (range k) (fun j _ => H j)
  simpa only [prod_const_one, dougallRisingRatio, pochhammer_eq_prod_range_dougall,
    ← prod_div_distrib] using h

/-- At fixed degree the falling ratio tends to one. -/
private theorem tendsto_dougallFallingRatio (s : ℂ) (k : ℕ) :
    Tendsto (fun N => dougallFallingRatio s N k) atTop (𝓝 1) := by
  have H (j : ℕ) : Tendsto (fun N : ℕ => (-(N : ℂ) + j) / (1 - s - (N : ℂ) + j))
      atTop (𝓝 1) := by
    refine (tendsto_natCast_add_div_natCast_add (-(j : ℂ)) (s - 1 - j)).congr fun N => ?_
    rw [show (-(N : ℂ) + j) = -((N : ℂ) + -(j : ℂ)) by ring,
      show 1 - s - (N : ℂ) + j = -((N : ℂ) + (s - 1 - j)) by ring, neg_div_neg_eq]
  have h := tendsto_finsetProd (range k) (fun j _ => H j)
  simpa only [prod_const_one, dougallFallingRatio, pochhammer_eq_prod_range_dougall,
    ← prod_div_distrib] using h

/-- Scaling removes the leading power of a shifted rising factorial. -/
private theorem tendsto_pochhammer_scaled (s : ℂ) :
    Tendsto (fun n : ℕ => pochhammer s n * (n : ℂ) ^ (1 - s) / (n.factorial : ℂ))
      atTop (𝓝 (Gamma s)⁻¹) := by
  by_cases hs : ∀ k : ℕ, s ≠ -(k : ℂ)
  · exact tendsto_pochhammer_mul_cpow_div_factorial hs
  · push Not at hs
    obtain ⟨k, rfl⟩ := hs
    rw [Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [pochhammer_neg_nat_eq_zero hn]

/-- Scaling a finite product of rising factorials removes its total leading power. -/
private theorem tendsto_pochhammerProduct_scaled (a : Multiset ℂ) :
    Tendsto (fun n : ℕ => pochhammerProduct a n * (n : ℂ) ^ (a.map (fun x => 1 - x)).sum /
      (n.factorial : ℂ) ^ a.card) atTop (𝓝 (a.map fun x => (Gamma x)⁻¹).prod) := by
  induction a using Multiset.induction_on with
  | empty => simp [pochhammerProduct]
  | @cons x a ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    apply ((tendsto_pochhammer_scaled x).mul ih).congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [pochhammerProduct, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, cpow_add _ _ hn₀, pow_succ]
    ring

/-- Summing complementary parameters subtracts their sum from their count. -/
private theorem sum_one_sub (a : Multiset ℂ) :
    (a.map (fun x => 1 - x)).sum = (a.card : ℂ) - a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons x a ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, ih]; ring

/-- The normalized quotient of rising factorial products has a finite limit. -/
private theorem tendsto_pochhammerProduct_quotient {a b : Multiset ℂ} (hcard : a.card = b.card)
    (hsum : a.sum = b.sum) (hb : LowerParametersRegular b) :
    Tendsto (fun n : ℕ => pochhammerProduct a n / pochhammerProduct b n) atTop
      (𝓝 ((a.map fun x => (Gamma x)⁻¹).prod / (b.map fun x => (Gamma x)⁻¹).prod)) := by
  have h := (tendsto_pochhammerProduct_scaled a).div (tendsto_pochhammerProduct_scaled b)
    (prod_map_inv_Gamma_ne_zero hb)
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp : (n : ℂ) ^ ((b.map fun x => 1 - x).sum) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn₀)
  simp only [Pi.div_apply]
  rw [show (a.map fun x => 1 - x).sum = (b.map fun x => 1 - x).sum by
    rw [sum_one_sub, sum_one_sub, hcard, hsum], hcard,
    div_div_div_cancel_right₀ (pow_ne_zero _ hfac), mul_div_mul_right _ _ hp]


/-- A power majorant eventually bounds the coefficient norms. -/
private theorem eventually_coeff_norm_le_rpow {a b : Multiset ℂ}
    (hcard : a.card = b.card + 1) (hb : LowerParametersRegular b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖generalizedHypergeometricCoeff a b n‖ ≤
      C * (n : ℝ) ^ (-((parameterExcess a b).re + 1)) := by
  by_cases ha : IsTerminating a
  · obtain ⟨x, hx, k, rfl⟩ := ha
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop k] with n hn
    have hz : pochhammerProduct a n = 0 := by
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, hx, pochhammer_neg_nat_eq_zero hn⟩)
    simp only [generalizedHypergeometricCoeff, hz, zero_div, norm_zero, one_mul]
    positivity
  · obtain ⟨L, hL, hlim⟩ := exists_tendsto_norm_generalizedHypergeometricCoeff_mul_rpow
      hcard (ne_neg_nat_of_not_isTerminating ha) hb
    refine ⟨L + 1, by positivity, ?_⟩
    filter_upwards [hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right L zero_lt_one)),
      eventually_gt_atTop (0 : ℕ)] with n hn h₀
    have hp : 0 < (n : ℝ) ^ ((parameterExcess a b).re + 1) :=
      Real.rpow_pos_of_pos (by exact_mod_cast h₀) _
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    exact (le_div_iff₀ hp).2 hn.le

/-- A positive inverse power dominates the growth of the harmonic numbers. -/
private theorem tendsto_nat_rpow_neg_mul_harmonic_succ (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε) * (harmonic (n + 1) : ℝ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hL : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε) * Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, mul_comm]
      using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε) * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsum := (hp.mul_const (Real.log 2)).add hL
    simp only [zero_mul, zero_add] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · exact Eventually.of_forall fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) + 1)
        (show (n : ℝ) + 1 ≤ 2 * n by linarith)
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (n : ℝ) ≠ 0)] at hlog
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (by positivity) _)
  have hdiff := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hsum := (hp.mul hdiff).add hu
  simp only [zero_mul, zero_add] at hsum
  refine hsum.congr fun n => ?_
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Reversing the finite reciprocal sum gives the harmonic number. -/
private theorem sum_reflected_inv_eq_harmonic (N : ℕ) :
    ∑ k ∈ range (N + 1), (((N - k : ℕ) + 1 : ℕ) : ℝ)⁻¹ = (harmonic (N + 1) : ℝ) := by
  calc
    _ = ∑ k ∈ range (N + 1), ((k + 1 : ℕ) : ℝ)⁻¹ := by
      simpa only [Nat.add_sub_cancel] using
        sum_range_reflect (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) (N + 1)
    _ = _ := by simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- The terms through `N/2` have a fixed summable majorant. The remaining terms are
controlled by a reflected harmonic sum and vanish for every positive excess. -/
private theorem tendsto_sum_dougall_weighted (a s : ℂ) (hs : 0 < s.re)
    (f : ℕ → ℂ) (hf : Summable f) (ε : ℝ) (hε : 0 < ε)
    (hfbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ‖f k‖ ≤ C * (k : ℝ) ^ (-(ε + 1))) :
    Tendsto (fun N => ∑ k ∈ range (N + 1),
      f k * dougallRisingRatio a s N k * dougallFallingRatio s N k) atTop (𝓝 (∑' k, f k)) := by
  let R (N k : ℕ) := f k * dougallRisingRatio a s N k * dougallFallingRatio s N k
  let low (N k : ℕ) := if 2 * k ≤ N then R N k else 0
  let high (N k : ℕ) := if 2 * k ≤ N then 0 else R N k
  let A := Real.exp (2 * ‖s - 1‖)
  have hA : 0 < A := Real.exp_pos _
  have hN : ∀ᶠ N : ℕ in atTop, 0 < N ∧ (N : ℝ) / 2 ≤ (a + 1 + (N : ℂ)).re := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-2 * (a + 1).re)
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop N₀] with N h₀ h₁
    refine ⟨h₀, ?_⟩
    have H : (N₀ : ℝ) ≤ N := by exact_mod_cast h₁
    simp only [add_re, natCast_re, one_re] at hN₀ ⊢
    linarith
  have hLow : Tendsto (fun N : ℕ => ∑' k, low N k) atTop (𝓝 (∑' k, f k)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun k => ‖f k‖ * (A * 2))
      (hf.norm.mul_right _)
    · intro k
      have h := ((tendsto_dougallRisingRatio a s k).const_mul (f k)).mul
        (tendsto_dougallFallingRatio s k)
      simp only [mul_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with N h
      simp only [low, R, ite_eq_left h]
    · filter_upwards [hN] with N h₀ k
      by_cases hk : 2 * k ≤ N
      · have hk' : k < N := by omega
        have hK : 0 < (N : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk')
        have h₂ : (N : ℝ) / ((N : ℝ) - k) ≤ 2 := by
          have H : (↑(2 * k) : ℝ) ≤ N := by exact_mod_cast hk
          push_cast at H
          exact (div_le_iff₀ hK).2 (by linarith)
        simp only [low, ite_eq_left hk, R, norm_mul]
        have hr := dougallRisingRatio_norm_le a s N k h₀.1 h₀.2 hk'.le
        have hf₂ := (dougallFallingRatio_norm_le_of_lt s hs N k hk').trans h₂
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) hf₂
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hA.le)).trans_eq (mul_assoc _ _ _)
      · simp only [low, ite_eq_right hk, norm_zero]
        positivity
  obtain ⟨C, hC, hCbound⟩ := hfbound
  obtain ⟨K, hK⟩ := eventually_atTop.1 hCbound
  let B := C * A * (2 * max 1 (1 / s.re)) * ((2 : ℝ) ^ (ε + 1))
  have hB : 0 ≤ B := by
    dsimp only [B, A]
    have := le_max_left (1 : ℝ) (1 / s.re)
    positivity
  have hHigh : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), high N k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
      (tendsto_nat_rpow_neg_mul_harmonic_succ ε hε).const_mul B)
    filter_upwards [hN, eventually_ge_atTop (2 * K)] with N h₀ h₂K
    have hpos : (0 : ℝ) < N := by exact_mod_cast h₀.1
    have hpow (k : ℕ) (hk : ¬2 * k ≤ N) :
        (k : ℝ) ^ (-(ε + 1)) ≤ (2 : ℝ) ^ (ε + 1) * (N : ℝ) ^ (-(ε + 1)) := by
      have hle : (N : ℝ) / 2 ≤ k := by
        have hh : (N : ℝ) ≤ ↑(2 * k) := by exact_mod_cast (not_le.mp hk).le
        push_cast at hh
        linarith
      calc
        _ ≤ ((N : ℝ) / 2) ^ (-(ε + 1)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hpos) hle (by linarith)
        _ = _ := by
          rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
    have hscale : (N : ℝ) ^ (-(ε + 1)) * (N : ℝ) = (N : ℝ) ^ (-ε) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hpos, show -(ε + 1) + 1 = -ε by ring]
    have hterm (k : ℕ) (hk : k ≤ N) :
        ‖high N k‖ ≤ (B * (N : ℝ) ^ (-ε)) * (((N - k : ℕ) + 1 : ℕ) : ℝ)⁻¹ := by
      by_cases hk' : 2 * k ≤ N
      · simp only [high, ite_eq_left hk', norm_zero]
        positivity
      · have hF := (hK k (by omega : K ≤ k)).trans
            (mul_le_mul_of_nonneg_left (hpow k hk') hC.le)
        simp only [high, ite_eq_right hk', R, norm_mul]
        calc
          _ ≤ (C * ((2 : ℝ) ^ (ε + 1) * (N : ℝ) ^ (-(ε + 1))) * A) *
              (2 * max 1 (1 / s.re) * (N : ℝ) / (((N - k : ℕ) + 1 : ℕ) : ℝ)) := by
            exact mul_le_mul
              (mul_le_mul hF (dougallRisingRatio_norm_le a s N k h₀.1 h₀.2 hk)
                (norm_nonneg _) (by positivity))
              (dougallFallingRatio_norm_le s hs N k h₀.1 hk) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC.le (by positivity)) hA.le)
          _ = _ := by
            dsimp only [B]
            rw [← hscale]
            ring
    calc
      _ ≤ ∑ k ∈ range (N + 1), ‖high N k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range (N + 1), (B * (N : ℝ) ^ (-ε)) *
          (((N - k : ℕ) + 1 : ℕ) : ℝ)⁻¹ :=
        sum_le_sum (fun k hk => hterm k (Nat.le_of_lt_succ (mem_range.mp hk)))
      _ = _ := by rw [← mul_sum, sum_reflected_inv_eq_harmonic, mul_assoc]
  have h := hLow.add hHigh
  rw [add_zero] at h
  refine h.congr fun N => ?_
  rw [tsum_eq_sum (s := range (N + 1))]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : 2 * k ≤ N <;> simp [low, high, h, R]
  · intro k hk
    have hn : ¬ 2 * k ≤ N := by
      simp only [Finset.mem_range] at hk
      omega
    simp only [low, ite_eq_right hn]

/-- The canceled coefficient is eventually a sum of two ordinary coefficients. The one
with a shifted first upper parameter appears with a bounded multiplier. -/
private theorem wellPoisedCoefficient_dougall_bound (a c d e : ℂ)
    (hb : LowerParametersRegular {1 + a - c, 1 + a - d, 1 + a - e}) :
    let s := 1 + a - c - d - e
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖VeryWellPoised.coefficient a {c, d, e} n‖ ≤ C * (n : ℝ) ^ (-(2 * s.re + 1)) := by
  intro s
  let B : Multiset ℂ := {1 + a - c, 1 + a - d, 1 + a - e}
  let A (x : ℂ) : Multiset ℂ := {x, c, d, e}
  have hcard (x : ℂ) : (A x).card = B.card + 1 := by simp [A, B]
  have hb₀ : (parameterExcess (A a) B).re = 2 * s.re + 1 := by
    simp only [parameterExcess, A, B, s, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, sub_re, add_re, one_re]
    ring
  have hb₁ : (parameterExcess (A (a + 1)) B).re = 2 * s.re := by
    simp only [parameterExcess, A, B, s, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, sub_re, add_re, one_re]
    ring
  obtain ⟨C₀, hC₀, h₀⟩ := eventually_coeff_norm_le_rpow (hcard a)
    (show LowerParametersRegular B from hb)
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_coeff_norm_le_rpow (hcard (a + 1))
    (show LowerParametersRegular B from hb)
  rw [hb₀] at h₀
  rw [hb₁] at h₁
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖)
  refine ⟨C₀ + 4 * C₁, by positivity, ?_⟩
  filter_upwards [h₀, h₁, eventually_ge_atTop N, eventually_gt_atTop 0] with n hn₀ hn₁ hnN hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlarge : 2 * ‖a‖ ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hnN)
  have han : (n : ℝ) / 2 ≤ ‖a + (n : ℂ)‖ := by
    have H := norm_sub_le (a + (n : ℂ)) a
    rw [add_sub_cancel_left, Complex.norm_natCast] at H
    linarith
  have hanz : a + (n : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hnR) han)
  have hfactor : ‖2 * (n : ℂ) / (a + (n : ℂ))‖ ≤ 4 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
      div_le_iff₀ (lt_of_lt_of_le (half_pos hnR) han)]
    linarith
  have he : VeryWellPoised.coefficient a {c, d, e} n =
      generalizedHypergeometricCoeff (A a) B n +
        (2 * (n : ℂ) / (a + (n : ℂ))) * generalizedHypergeometricCoeff (A (a + 1)) B n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [VeryWellPoised.coefficient, ite_eq_right k.succ_ne_zero, Nat.succ_sub_one,
      generalizedHypergeometricCoeff, A, B, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    rw [pochhammer_succ_left a, pochhammer_succ (a + 1)]
    rw [show a + 1 + (k : ℂ) = a + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    let x := a + (k.succ : ℂ)
    let y := (2 : ℂ) * (k.succ : ℂ)
    let j := k.succ
    let T := pochhammer (a + 1) k * pochhammer c j * pochhammer d j * pochhammer e j /
      (pochhammer (1 + a - c) j * pochhammer (1 + a - d) j * pochhammer (1 + a - e) j *
        j.factorial)
    calc
      _ = (a + y) * T := by
        dsimp only [T, y, j]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = a * T + y / x * (x * T) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (show x ≠ 0 from hanz), add_mul]
      _ = _ := by
        dsimp only [T, x, y, j]
        simp only [div_eq_mul_inv, mul_inv]
        ring

  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hm := mul_le_mul hfactor hn₁ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have hu : (n : ℝ) ^ (-(2 * s.re + 1 + 1)) ≤ (n : ℝ) ^ (-(2 * s.re + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hn₀' := hn₀.trans (mul_le_mul_of_nonneg_left hu hC₀.le)
  convert add_le_add hn₀' hm using 1
  ring

/-- Dougall's nonterminating five-over-four sum, after cancellation of the artificial
`a/2` singularity. Andrews–Askey–Roy, *Special Functions*, Corollary 3.5.2,
p. 148. -/
theorem hasSum_veryWellPoised_dougall (a c d e : ℂ)
    (hregular : LowerParametersRegular {1 + a - c, 1 + a - d, 1 + a - e})
    (hconv : 0 < (1 + a - c - d - e).re) :
    HasSum (VeryWellPoised.coefficient a {c, d, e})
      (Gamma (1 + a - c) * Gamma (1 + a - d) * Gamma (1 + a - e) *
        Gamma (1 + a - c - d - e) /
        (Gamma (1 + a) * Gamma (1 + a - d - e) *
          Gamma (1 + a - c - e) * Gamma (1 + a - c - d))) := by
  let s := 1 + a - c - d - e
  let f := VeryWellPoised.coefficient a {c, d, e}
  let C : Multiset ℂ := {1 + a, 1 + a - c - d, 1 + a - c - e, 1 + a - d - e}
  let D : Multiset ℂ := {1 + a - c, 1 + a - d, 1 + a - e, s}
  have hs : 0 < s.re := hconv
  have hfbound := wellPoisedCoefficient_dougall_bound a c d e hregular
  obtain ⟨M, hM, hbound⟩ := hfbound
  have hsum : Summable f := by
    have hP : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * s.re + 1))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (hP.mul_left M).of_norm_bounded_eventually_nat hbound
  have hlimit := tendsto_sum_dougall_weighted a s hs f hsum (2 * s.re) (by linarith) ⟨M, hM, hbound⟩
  have hregularD : LowerParametersRegular D := by
    intro x hx
    simp only [D, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hregular _ (by simp)
    · exact hregular _ (by simp)
    · exact hregular _ (by simp)
    · exact Complex.ne_neg_natCast_of_re_pos hs
  have hsumCD : C.sum = D.sum := by
    simp only [C, D, s, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    ring
  have hquot := tendsto_pochhammerProduct_quotient (a := C) (b := D)
    (by simp [C, D]) hsumCD hregularD
  have hN : ∀ᶠ N : ℕ in atTop, 0 < (a + 1 + (N : ℂ)).re := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-(a + 1).re)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have H : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    simp only [add_re, natCast_re, one_re] at hN₀ ⊢
    linarith
  have hbridge : (fun N => ∑ k ∈ range (N + 1),
      f k * dougallRisingRatio a s N k * dougallFallingRatio s N k) =ᶠ[atTop]
      (fun N => pochhammerProduct C N / pochhammerProduct D N) := by
    filter_upwards [hN] with N hN
    let E := a + s + N
    have hE : 1 + a - E = 1 - s - N := by dsimp [E]; ring
    have hreg : ∀ u ∈ ({1 + a - c, 1 + a - d, 1 + a - e, 1 + a - E,
        1 + a + N, 1 + a - c - d - e} : Multiset ℂ), ∀ k ≤ N, pochhammer u k ≠ 0 := by
      intro u hu k hk
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact pochhammer_ne_zero_of_not_neg_nat (hregular _ (by simp)) k
      · exact pochhammer_ne_zero_of_not_neg_nat (hregular _ (by simp)) k
      · exact pochhammer_ne_zero_of_not_neg_nat (hregular _ (by simp)) k
      · rw [hE]
        exact dougallFalling_den_ne s hs N k hk
      · exact pochhammer_ne_zero_of_re_pos (by simpa only [add_comm 1 a] using hN) k
      · exact pochhammer_ne_zero_of_re_pos hs k
    have hfin := sum_veryWellPoised_dougall a c d e E N
      (by dsimp only [E, s]; ring) hreg
    calc
      _ = ∑ k ∈ range (N + 1), VeryWellPoised.coefficient a {c, d, e, E, -(N : ℂ)} k := by
        refine sum_congr rfl fun k _ => ?_
        cases k with
        | zero => simp [f, dougallRisingRatio, dougallFallingRatio, pochhammer_zero]
        | succ k =>
          simp only [f, VeryWellPoised.coefficient, ite_eq_right k.succ_ne_zero,
            pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.prod_cons, Multiset.prod_singleton, sub_neg_eq_add, add_comm 1 a,
            dougallRisingRatio, dougallFallingRatio, E, div_eq_mul_inv, mul_inv]
          ring_nf
      _ = _ := by
        rw [hfin]
        simp only [C, D, s, pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
          Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_assoc]
  have h := tendsto_nhds_unique hlimit (hquot.congr' hbridge.symm)
  simp only [C, D, s, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at h
  convert hsum.hasSum using 1
  rw [h]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Dougall very well-poised 5F4 in its full absolute convergence half-space. -/
@[dlmf 16.4.E9]
theorem generalizedHypergeometric_dougall_5F4_sum (a b c d : ℂ)
    (hb : LowerParametersRegular {a / 2, a - b + 1, a - c + 1, a - d + 1})
    (hconv : (b + c + d - a).re < 1) :
    generalizedHypergeometric {a, a / 2 + 1, b, c, d} {a / 2, a - b + 1, a - c + 1, a - d + 1} 1 =
      Gamma (a - b + 1) * Gamma (a - c + 1) * Gamma (a - d + 1) *
        Gamma (a - b - c - d + 1) /
      (Gamma (a + 1) * Gamma (a - b - c + 1) *
        Gamma (a - b - d + 1) * Gamma (a - c - d + 1)) := by
  let A : Multiset ℂ := {a, a / 2 + 1, b, c, d}
  let B : Multiset ℂ := {a / 2, a - b + 1, a - c + 1, a - d + 1}
  have hs : 0 < (1 + a - b - c - d).re := by
    simp only [add_re, sub_re, one_re] at hconv ⊢
    linarith
  have hb' : LowerParametersRegular {1 + a - b, 1 + a - c, 1 + a - d} := by
    simpa only [show 1 + a - b = a - b + 1 by ring, show 1 + a - c = a - c + 1 by ring,
      show 1 + a - d = a - d + 1 by ring] using
      (show LowerParametersRegular {a - b + 1, a - c + 1, a - d + 1} from fun x hx =>
        hb x (Multiset.mem_cons_of_mem hx))
  have hs₀ := hasSum_veryWellPoised_dougall a b c d hb' hs
  have hs₁ := hs₀.congr_fun (g := generalizedHypergeometricCoeff A B) fun k => by
    have h := VeryWellPoised.coefficient_eq_generalizedHypergeometricCoeff (a := a)
      (b := {b, c, d})
      (pochhammer_ne_zero_of_not_neg_nat (hb _ (by simp)) k)
    simpa only [A, B, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      show 1 + a - b = a - b + 1 by ring, show 1 + a - c = a - c + 1 by ring,
      show 1 + a - d = a - d + 1 by ring] using h.symm
  have hcard : A.card = B.card + 1 := by simp [A, B]
  have hex : parameterExcess A B = 2 * (1 + a - b - c - d) := by
    simp only [A, B, parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton]
    ring
  have hex' : 0 < (parameterExcess A B).re := by
    rw [hex, mul_re, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
      zero_mul, sub_zero]
    exact mul_pos (by norm_num) hs
  have hsum : HasSum (generalizedHypergeometricCoeff A B) (generalizedHypergeometric A B 1) := by
    simpa only [one_pow, mul_one] using generalizedHypergeometric_one_hasSum hcard hb hex'
  rw [hsum.unique hs₁]
  rw [show 1 + a - b - c - d = a - b - c - d + 1 by ring,
    show 1 + a - c - d = a - c - d + 1 by ring,
    show 1 + a - b - d = a - b - d + 1 by ring,
    show 1 + a - b - c = a - b - c + 1 by ring,
    show 1 + a - b = a - b + 1 by ring, show 1 + a - c = a - c + 1 by ring,
    show 1 + a - d = a - d + 1 by ring, show 1 + a = a + 1 by ring]
  ring

end DLMF.Hypergeometric
