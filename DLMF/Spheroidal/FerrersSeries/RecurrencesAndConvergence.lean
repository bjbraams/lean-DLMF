/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.LegendreAddition
public import DLMF.Spheroidal.Basic.Ferrers
import DLMF.Spheroidal.FerrersProperties
import all DLMF.Spheroidal.Angular.FirstKind
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Tactic.Monotonicity.Lemmas
import DLMF.Spheroidal.FerrersTools
import DLMF.Spheroidal.Existence
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Spheroidal.FerrersSeries.Recurrences

/-!
# Decay and normalization of spheroidal Ferrers coefficients (DLMF §30.8)

This file proves the decay bounds and normalization of the coefficients `a^m_{n,k}(γ²)` and
the expansion of `𝖯s^m_n` in Ferrers functions. The recurrence DLMF 30.8.4 lives in
`DLMF.Spheroidal.FerrersSeries.Recurrences`.


## Main results

* `hasSum_spheroidalPs_ferrers`: the Ferrers expansion DLMF 30.8.1.
* `hasSum_spheroidalCoeff_normalization`: the normalization DLMF 30.8.5.
* `spheroidalANeg_ne_zero`: nonvanishing of the negative-order normalization sum (30.11.4).
-/

public noncomputable section

open Complex Set Filter Asymptotics DLMF.Legendre MeasureTheory

open scoped Topology Real

namespace DLMF.Spheroidal

/-! #### Proof of the expansion 30.8.1 and the normalization 30.8.5

With `ν = n - 2R + 2j`, `a^m_{n,j-R} = ±(2ν+1)(ν-m)!/(2(ν+m)!) b_ν`, `b_ν = ∫ (1-x²)^m g P_ν^{(m)}`.
A crude bound gives `|a| = O(j)`; the recurrence 30.8.4 with `B_k - λ → ∞` improves it to
geometric decay of any rate, which dominates the exponential growth of `P_ν^{(m)}` on `[-1, 1]`.
Completeness of the `P_ν^{(m)}` (`hasSum_jet_expansion`) then gives 30.8.1 and Parseval 30.8.5. -/

/-- The real Ferrers function of integer degree through `P_N^{(m)}`. -/
private lemma re_ferrersP_eq_jet (N m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (ferrersP N m x).re = (-1) ^ m * (1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (OrthogonalPolynomials.LegendreAddition.jet N m x).re := by
  rw [OrthogonalityIntegrals.ferrersP_nat_nat N m hx, jet_ofReal_eq_re N m x,
    show ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ← ofReal_mul,
    ofReal_re, ofReal_re]

/-- The coefficients 30.8.2 through the entire factor: for `k = j - R`, `ν = n - 2R + 2j`,
`a^m_{n,k} = (-1)^{k+m} (2ν+1)(ν-m)!/(2(ν+m)!) ∫ (1-x²)^m g P_ν^{(m)}`. -/
lemma spheroidalCoeff_eq_integral_factor_mul_jet {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (j : ℕ) :
    spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ)) =
      (-1 : ℝ) ^ ((j : ℤ) - ((n - m) / 2 : ℕ)) * (-1) ^ m *
        ((2 * ((n - 2 * ((n - m) / 2) + 2 * j : ℕ) : ℝ) + 1) *
          ((n - 2 * ((n - m) / 2) + 2 * j - m).factorial : ℝ) /
            (2 * ((n - 2 * ((n - m) / 2) + 2 * j + m).factorial : ℝ)) *
        ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m y).re) := by
  rw [spheroidalCoeff_of_le γ2 (by omega)]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n - 2 * ((n - m) / 2) + 2 * j := ⟨_, rfl⟩
  rw [← hν]
  have hνi : (ν : ℤ) = n + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ)) := by omega
  have hc : ((n : ℂ) + 2 * ((((j : ℤ) - ((n - m) / 2 : ℕ)) : ℤ) : ℂ)) = ((ν : ℕ) : ℂ) := by
    exact_mod_cast hνi.symm
  have hr : ((n : ℝ) + 2 * ((((j : ℤ) - ((n - m) / 2 : ℕ)) : ℤ) : ℝ)) = ((ν : ℕ) : ℝ) := by
    exact_mod_cast hνi.symm
  have h1 : ((n : ℤ) - m + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ))).toNat = ν - m := by omega
  have h2 : ((n : ℤ) + m + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ))).toNat = ν + m := by omega
  rw [hc, h1, h2, hr]
  have hI : ∫ x in (-1 : ℝ)..1, spheroidalPs n m x γ2 * (ferrersP ((ν : ℕ) : ℂ) m x).re =
      (-1) ^ m * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
        (OrthogonalPolynomials.LegendreAddition.jet ν m y).re := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral_neg_one_one_congr_Ioo
    intro x hx
    simp only [spheroidalPs]
    rw [rpow_mul_re_mul_re_ferrersP_eq_jet m ν hx]
    ring
  rw [hI]
  ring

/-- The parity of the entire factor: `g(-x) = (-1)^{n-m} g(x)`. -/
private lemma re_spheroidalPsFactor_neg {n m : ℕ} (hmn : m ≤ n) (γ2 x : ℝ) :
    (spheroidalPsFactor n m γ2 ((-x : ℝ) : ℂ)).re =
      (-1) ^ (n - m) * (spheroidalPsFactor n m γ2 x).re := by
  have hg := spheroidalPsFactor_spec hmn γ2
  have hu := (existsUnique_isSpheroidalPsFactor hmn γ2).unique
    (isSpheroidalPsFactor_reflect hg) hg
  have hx := congrFun hu (-(x : ℂ))
  simp only [neg_neg] at hx
  rw [ofReal_neg, ← hx, show ((-1 : ℂ) ^ (n - m)) = (((-1 : ℝ) ^ (n - m) : ℝ) : ℂ) by
    push_cast; rfl, re_ofReal_mul]

/-- The coefficients of the wrong parity vanish. -/
private lemma integral_factor_mul_jet_eq_zero_of_parity {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (μ : ℕ) (hμ : m ≤ μ)
    (hex : ∀ j : ℕ, μ ≠ n - 2 * ((n - m) / 2) + 2 * j) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (spheroidalPsFactor n m γ2 x).re *
      (OrthogonalPolynomials.LegendreAddition.jet μ m x).re = 0 := by
  have hodd : (n + μ) % 2 = 1 := by
    by_contra h
    exact hex ((μ - (n - 2 * ((n - m) / 2))) / 2) (by omega)
  have hs : ((-1 : ℝ) ^ (n - m) * (-1) ^ (μ + m)) = -1 := by
    rw [← pow_add, show n - m + (μ + m) = n + μ by omega]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
  set f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ m * (spheroidalPsFactor n m γ2 x).re *
    (OrthogonalPolynomials.LegendreAddition.jet μ m x).re with hf
  have hneg : ∀ x, f (-x) = -f x := by
    intro x
    simp only [hf]
    rw [re_spheroidalPsFactor_neg hmn, re_jet_neg, neg_sq]
    linear_combination ((1 - x ^ 2) ^ m * (spheroidalPsFactor n m γ2 x).re *
      (OrthogonalPolynomials.LegendreAddition.jet μ m x).re) * hs
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg, hneg, intervalIntegral.integral_neg] at h
  change ∫ x in (-1 : ℝ)..1, f x = 0
  linarith

/-- A crude bound for the coefficient `∫ (1-x²)^m G P_ν^{(m)}` of a bounded continuous `G`. -/
private lemma abs_integral_mul_jet_le {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (-1) 1)) {MG : ℝ}
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |G x| ≤ MG) {m ν : ℕ} (hν : m ≤ ν) :
    |∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * G x *
        (OrthogonalPolynomials.LegendreAddition.jet ν m x).re| ≤
      MG * (2 + 2 * ((ν + m).factorial : ℝ) / ((2 * ν + 1) * (ν - m).factorial)) := by
  have hD : Continuous fun x : ℝ => (OrthogonalPolynomials.LegendreAddition.jet ν m x).re :=
    Complex.continuous_re.comp (OrthogonalityIntegrals.continuous_jet ν m)
  have hw : Continuous fun x : ℝ => (1 - x ^ 2) ^ m := by fun_prop
  have hMG : 0 ≤ MG := (abs_nonneg _).trans (hM 0 (by norm_num))
  calc _ ≤ ∫ x in (-1 : ℝ)..1, |(1 - x ^ 2) ^ m * G x *
         (OrthogonalPolynomials.LegendreAddition.jet ν m x).re| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ x in (-1 : ℝ)..1, MG *
        (1 + (1 - x ^ 2) ^ m * (OrthogonalPolynomials.LegendreAddition.jet ν m x).re *
          (OrthogonalPolynomials.LegendreAddition.jet ν m x).re) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x hx => ?_
        · exact ((hw.continuousOn.mul hG).mul hD.continuousOn).abs.intervalIntegrable_of_Icc
            (by norm_num)
        · exact (continuous_const.mul (continuous_const.add
            ((hw.mul hD).mul hD))).intervalIntegrable _ _
        · have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have hw0 : 0 ≤ (1 - x ^ 2) ^ m := pow_nonneg h1 m
          have hw1 : (1 - x ^ 2) ^ m ≤ 1 := pow_le_one₀ h1 (by nlinarith)
          set d := (OrthogonalPolynomials.LegendreAddition.jet ν m x).re
          have hd : |d| ≤ 1 + d * d := by
            rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (d - 1),
              sq_nonneg (d + 1)]
          rw [abs_mul, abs_mul, abs_of_nonneg hw0]
          have hG' := hM x hx
          have : (1 - x ^ 2) ^ m * |d| ≤ 1 + (1 - x ^ 2) ^ m * d * d := by
            nlinarith [mul_le_mul_of_nonneg_left hd hw0, mul_self_nonneg d]
          calc (1 - x ^ 2) ^ m * |G x| * |d| = |G x| * ((1 - x ^ 2) ^ m * |d|) := by ring
            _ ≤ MG * (1 + (1 - x ^ 2) ^ m * d * d) :=
              mul_le_mul hG' this (by positivity) hMG
    _ = MG * (2 + 2 * ((ν + m).factorial : ℝ) / ((2 * ν + 1) * (ν - m).factorial)) := by
        have hi : IntervalIntegrable
            (fun x : ℝ => (1 - x ^ 2) ^ m * (OrthogonalPolynomials.LegendreAddition.jet ν m x).re *
            (OrthogonalPolynomials.LegendreAddition.jet ν m x).re) volume (-1) 1 :=
                ((hw.mul hD).mul hD).intervalIntegrable _ _
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          intervalIntegrable_const hi, integral_weight_mul_jet_mul_jet hν ν]
        simp only [↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- **A linear a-priori bound** for the coefficients: `|a^m_{n,j-R}| ≤ M (j+1)`. -/
lemma exists_abs_spheroidalCoeff_le_linear {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      |spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))| ≤ M * (j + 1) := by
  have hg := (spheroidalPsFactor_spec hmn γ2).factor.differentiable
  have hGc : Continuous fun x : ℝ => (spheroidalPsFactor n m γ2 x).re :=
    Complex.continuous_re.comp (hg.continuous.comp continuous_ofReal)
  obtain ⟨MG, hMG⟩ := (isCompact_Icc.image_of_continuousOn
    (hGc.continuousOn (s := Icc (-1 : ℝ) 1))).isBounded.exists_norm_le
  have hM : ∀ x ∈ Icc (-1 : ℝ) 1, |(spheroidalPsFactor n m γ2 x).re| ≤ MG :=
    fun x hx => hMG _ ⟨x, hx, rfl⟩
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hM 0 (by norm_num))
  refine ⟨MG * (2 * n + 4), by positivity, fun j => ?_⟩
  rw [spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 j]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n - 2 * ((n - m) / 2) + 2 * j := ⟨_, rfl⟩
  rw [← hν]
  have hνm : m ≤ ν := by omega
  have hνn : (ν : ℝ) ≤ n + 2 * j := by
    have : ν ≤ n + 2 * j := by omega
    exact_mod_cast this
  have hb := abs_integral_mul_jet_le hGc.continuousOn hM hνm
  have hs : |(-1 : ℝ) ^ ((j : ℤ) - ((n - m) / 2 : ℕ)) * (-1) ^ m| = 1 := by
    rw [abs_mul, abs_zpow, abs_pow, abs_neg, abs_one, one_zpow, one_pow, mul_one]
  have hf1 : (0 : ℝ) < ((ν - m).factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < ((ν + m).factorial : ℝ) := by positivity
  have hfl : ((ν - m).factorial : ℝ) ≤ ((ν + m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h2 : (0 : ℝ) < 2 * ν + 1 := by positivity
  rw [abs_mul, hs, one_mul, abs_mul, abs_of_pos (by positivity)]
  set B := |∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
    (OrthogonalPolynomials.LegendreAddition.jet ν m y).re|
  have hB0 : 0 ≤ B := abs_nonneg _
  calc (2 * (ν : ℝ) + 1) * ((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ)) * B
      ≤ (2 * (ν : ℝ) + 1) * ((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ)) *
        (MG * (2 + 2 * ((ν + m).factorial : ℝ) / ((2 * ν + 1) * (ν - m).factorial))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = MG * (2 * ((2 * (ν : ℝ) + 1) * ((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ)))
        + 1) := by field_simp
    _ ≤ MG * (2 * (2 * (ν : ℝ) + 1) / 2 + 1) := by
        gcongr
        rw [mul_div_assoc, show 2 * (2 * (ν : ℝ) + 1) / 2 = 2 * ((2 * ν + 1) / 2) by ring]
        gcongr
        have hq : ((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc (2 * (ν : ℝ) + 1) * (((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ)))
            ≤ (2 * (ν : ℝ) + 1) * (1 / 2) := mul_le_mul_of_nonneg_left hq h2.le
          _ = (2 * (ν : ℝ) + 1) / 2 := by ring
    _ ≤ MG * (2 * n + 4) * (j + 1) := by
        rw [mul_assoc]
        gcongr
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

/-- Bounds for the coefficients of 30.8.4 for `k ≥ 1`: `|A_k|, |C_k| ≤ |γ²|` and
`B_k ≥ (n+2k)(n+2k+1) - 2|γ²|(1+m²)`. -/
lemma spheroidalRec_bounds {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {k : ℤ} (hk : 1 ≤ k) :
    |spheroidalRecurrenceA n m γ2 k| ≤ |γ2| ∧ |spheroidalRecurrenceC n m γ2 k| ≤ |γ2| ∧
      ((n : ℝ) + 2 * k) * ((n : ℝ) + 2 * k + 1) - 2 * |γ2| * (1 + m ^ 2) ≤
        spheroidalRecurrenceB n m γ2 k := by
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  · unfold spheroidalRecurrenceA
    rw [mul_div_assoc, abs_mul, abs_neg]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_div, abs_of_nonneg (by nlinarith), abs_of_pos (by nlinarith), div_le_one
      (by nlinarith)]
    nlinarith
  · unfold spheroidalRecurrenceC
    rw [mul_div_assoc, abs_mul, abs_neg]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_div, abs_of_nonneg (by nlinarith), abs_of_pos (by nlinarith), div_le_one
      (by nlinarith)]
    nlinarith
  · unfold spheroidalRecurrenceB
    set F := (((n : ℝ) + 2 * k) * ((n : ℝ) + 2 * k + 1) - 1 + m ^ 2) /
      ((2 * (n : ℝ) + 4 * k - 1) * (2 * (n : ℝ) + 4 * k + 3)) with hF
    have hQ : 0 < (2 * (n : ℝ) + 4 * k - 1) * (2 * (n : ℝ) + 4 * k + 3) := by nlinarith
    have hF0 : 0 ≤ F := div_nonneg (by nlinarith) hQ.le
    have hF1 : F ≤ 1 + m ^ 2 := by
      rw [hF, div_le_iff₀ hQ]; nlinarith [mul_nonneg hm0 hm0]
    rw [show 2 * γ2 * (((n : ℝ) + 2 * k) * ((n : ℝ) + 2 * k + 1) - 1 + m ^ 2) /
      ((2 * (n : ℝ) + 4 * k - 1) * (2 * (n : ℝ) + 4 * k + 3)) = 2 * γ2 * F by rw [hF]; ring]
    have h1 : γ2 * F ≤ |γ2| * (1 + m ^ 2) :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hF0]; exact
        mul_le_mul_of_nonneg_left hF1 (abs_nonneg _))
    linarith

/-- Eventually `|a_{j+1}| ≤ ε (|a_j| + |a_{j+2}|)` (from 30.8.4, since `B_k - λ → ∞`). -/
lemma eventually_abs_spheroidalCoeff_succ_le_eps {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |spheroidalCoeff n m γ2 (((j + 1 : ℕ) : ℤ) - ((n - m) / 2 : ℕ))| ≤
        ε * (|spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))| +
          |spheroidalCoeff n m γ2 (((j + 2 : ℕ) : ℤ) - ((n - m) / 2 : ℕ))|) := by
  set lam := spheroidalEigenvalue n m γ2
  set T : ℝ := |γ2| / ε + 1 + 2 * |γ2| * (1 + m ^ 2) + |lam| with hT
  obtain ⟨J0, hJ0⟩ := exists_nat_ge T
  refine ⟨J0 + (n - m) / 2, fun j hj => ?_⟩
  set k : ℤ := ((j + 1 : ℕ) : ℤ) - ((n - m) / 2 : ℕ) with hk
  have hk1 : 1 ≤ k := by omega
  have hkT : T ≤ (k : ℝ) := by
    have : ((J0 : ℤ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (J0 : ℤ) + 1 ≤ k)
    push_cast at this
    linarith
  have hrec := spheroidalCoeff_recurrence_of_le hmn γ2 (k := k) (by omega)
  simp only [show -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1 by omega, ↓reduceIte] at hrec
  rw [show k - 1 = (j : ℤ) - ((n - m) / 2 : ℕ) by rw [hk]; push_cast; ring,
    show k + 1 = ((j + 2 : ℕ) : ℤ) - ((n - m) / 2 : ℕ) by rw [hk]; push_cast; ring] at hrec
  obtain ⟨hA, hC, hB⟩ := spheroidalRec_bounds hmn γ2 hk1
  set a0 := spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))
  set a1 := spheroidalCoeff n m γ2 k
  set a2 := spheroidalCoeff n m γ2 (((j + 2 : ℕ) : ℤ) - ((n - m) / 2 : ℕ))
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hνbig : T ≤ ((n : ℝ) + 2 * k) * ((n : ℝ) + 2 * k + 1) := by nlinarith
  have hBl : |γ2| / ε + 1 ≤ spheroidalRecurrenceB n m γ2 k - lam := by
    have := le_abs_self lam
    linarith
  have hpos : 0 < spheroidalRecurrenceB n m γ2 k - lam := by
    have : 0 ≤ |γ2| / ε := by positivity
    linarith
  have hge : |γ2| ≤ ε * (spheroidalRecurrenceB n m γ2 k - lam) := by
    have h1 := mul_le_mul_of_nonneg_left hBl hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at h1
    linarith
  have e : (spheroidalRecurrenceB n m γ2 k - lam) * a1 = -(spheroidalRecurrenceA n m γ2 k * a0 +
      spheroidalRecurrenceC n m γ2 k * a2) := by linear_combination hrec
  have h2 : (spheroidalRecurrenceB n m γ2 k - lam) * |a1| ≤ |γ2| * (|a0| + |a2|) := by
    have := congrArg abs e
    rw [abs_mul, abs_of_pos hpos, abs_neg] at this
    rw [this]
    calc _ ≤ |spheroidalRecurrenceA n m γ2 k * a0| + |spheroidalRecurrenceC n m γ2 k *
           a2| := abs_add_le _ _
      _ ≤ |γ2| * |a0| + |γ2| * |a2| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
      _ = _ := by ring
  have h3 : (spheroidalRecurrenceB n m γ2 k - lam) * |a1| ≤
      (spheroidalRecurrenceB n m γ2 k - lam) * (ε * (|a0| + |a2|)) := by
    calc _ ≤ |γ2| * (|a0| + |a2|) := h2
      _ ≤ ε * (spheroidalRecurrenceB n m γ2 k - lam) * (|a0| + |a2|) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hpos

/-- **Geometric decay** of the coefficients: for every `q > 0`, eventually
`|a_j| ≤ M (j+1) q^{j-J}`. -/
private lemma exists_abs_spheroidalCoeff_le_geometric {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    {q : ℝ} (hq : 0 < q) :
    ∃ J : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, J ≤ j →
      |spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))| ≤ M * (j + 1) * q ^ (j - J) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_spheroidalCoeff_le_linear hmn γ2
  obtain ⟨J, hJ⟩ := eventually_abs_spheroidalCoeff_succ_le_eps hmn γ2
      (by positivity : (0 : ℝ) < q / 2)
  refine ⟨J, M, hM0, ?_⟩
  have key : ∀ i : ℕ, ∀ j : ℕ, J + i ≤ j →
      |spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))| ≤ M * (j + 1) * q ^ i := by
    intro i
    induction i with
    | zero => intro j _; simpa using hM j
    | succ i ih =>
      intro j' hj'
      obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
      have h := hJ j (by omega)
      have h0 := ih j (by omega)
      have h2 := ih (j + 2) (by omega)
      have hqi : 0 ≤ q ^ i := by positivity
      calc _ ≤ q / 2 * (|spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))| +
            |spheroidalCoeff n m γ2 (((j + 2 : ℕ) : ℤ) - ((n - m) / 2 : ℕ))|) := h
        _ ≤ q / 2 * (M * (j + 1) * q ^ i + M * ((j + 2 : ℕ) + 1) * q ^ i) := by
            gcongr
        _ = M * (((j + 1 : ℕ) : ℝ) + 1) * q ^ (i + 1) := by push_cast; ring
  intro j hj
  exact key (j - J) j (by omega)

/-- The Ferrers coefficients at and above the lowest degree are absolutely summable. -/
theorem summable_abs_spheroidalCoeff {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    Summable fun j : ℕ => |spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ))| := by
  let q : ℝ := 1 / 2
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  obtain ⟨J, M, _, hdec⟩ := exists_abs_spheroidalCoeff_le_geometric hmn γ2 hq
  have hpow := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
    (by simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq₁)
  have hgeo := summable_geometric_of_lt_one hq.le hq₁
  have hsum : Summable fun j : ℕ => (M / q ^ J) * ((j + 1) * q ^ j) := by
    simpa only [add_mul, one_mul, pow_one] using (hpow.add hgeo).mul_left (M / q ^ J)
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [eventually_ge_atTop J] with j hj
  rw [Real.norm_eq_abs, abs_abs]
  have hjq : q ^ (j - J) = q ^ j / q ^ J := by
    rw [eq_div_iff (pow_ne_zero _ hq.ne'), ← pow_add, Nat.sub_add_cancel hj]
  calc _ ≤ M * (j + 1) * q ^ (j - J) := hdec j hj
    _ = _ := by rw [hjq]; ring

/-- A summable dominating sequence for the expansion of the entire factor on `[-1, 1]`, from the
geometric decay of the coefficients and the exponential bound of `P_ν^{(m)}`. -/
private lemma exists_summable_spheroidalPsFactor_expansion_bound {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |(2 * ((n - 2 * ((n - m) / 2) + 2 * j : ℕ) : ℝ) + 1) *
          ((n - 2 * ((n - m) / 2) + 2 * j - m).factorial : ℝ) /
          (2 * ((n - 2 * ((n - m) / 2) + 2 * j + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m y).re) *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m
              x).re| ≤ u j := by
  have hg := (spheroidalPsFactor_spec hmn γ2).factor.differentiable
  have hGc : Continuous fun x : ℝ => (spheroidalPsFactor n m γ2 x).re :=
    Complex.continuous_re.comp (hg.continuous.comp continuous_ofReal)
  obtain ⟨C, hC0, hCb⟩ := exists_abs_jet_le m
  set L : ℝ := 2 * (m : ℝ) + 3 with hL
  have hL1 : 1 ≤ L := by rw [hL]; have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hL0 : 0 < L := by linarith
  set q : ℝ := 1 / (2 * L ^ 2) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨J, M, hM0, hdec⟩ := exists_abs_spheroidalCoeff_le_geometric hmn γ2 hq0
  set ν₀ := n - 2 * ((n - m) / 2) with hν₀
  have hν₀m : m ≤ ν₀ := by omega
  set a : ℕ → ℝ := fun j => spheroidalCoeff n m γ2 ((j : ℤ) - ((n - m) / 2 : ℕ)) with ha
  set u : ℕ → ℝ := fun j => C * L ^ (ν₀ + 2 * j - m) * |a j| with hu
  have hsumg : Summable fun j : ℕ => (C * L * M / q ^ J) * ((j + 1) * (1 / 2 : ℝ) ^ j) := by
    refine Summable.mul_left _ ?_
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ))
      (by norm_num [Real.norm_eq_abs])
    have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    convert h1.add h2 using 1
    funext j; simp; ring
  have husum : Summable u := by
    refine Summable.of_norm_bounded_eventually_nat hsumg ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hd := hdec j hj
    have hpow : L ^ (ν₀ + 2 * j - m) ≤ L ^ (2 * j + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hqJ : q ^ (j - J) = q ^ j / q ^ J := by
      rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hj]
    have hLq : L ^ (2 * j + 1) * q ^ j = L * (1 / 2) ^ j := by
      rw [hq, pow_succ, pow_mul, mul_comm ((L ^ 2) ^ j) L, mul_assoc, ← mul_pow,
        show L ^ 2 * (1 / (2 * L ^ 2)) = 1 / 2 by field_simp]
    calc C * L ^ (ν₀ + 2 * j - m) * |a j| ≤ C * L ^ (2 * j + 1) * (M * (j + 1) * q ^ (j - J)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC0) hd (abs_nonneg _) (by positivity)
      _ = C * L * M / q ^ J * ((j + 1) * (1 / 2 : ℝ) ^ j) := by
          rw [hqJ, show C * L ^ (2 * j + 1) * (M * (j + 1) * (q ^ j / q ^ J)) =
            C * M * (j + 1) * (L ^ (2 * j + 1) * q ^ j) / q ^ J by ring, hLq]
          ring
  refine ⟨u, husum, fun j x hx => ?_⟩
  have hcoef := spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 j
  have hs : |(-1 : ℝ) ^ ((j : ℤ) - ((n - m) / 2 : ℕ)) * (-1) ^ m| = 1 := by
    rw [abs_mul, abs_zpow, abs_pow, abs_neg, abs_one, one_zpow, one_pow, mul_one]
  have haj : |a j| = |(2 * ((ν₀ + 2 * j : ℕ) : ℝ) + 1) * ((ν₀ + 2 * j - m).factorial : ℝ) /
      (2 * ((ν₀ + 2 * j + m).factorial : ℝ)) * (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m *
        (spheroidalPsFactor n m γ2 y).re *
            (OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m y).re)| := by
    simp only [ha]
    rw [hcoef, abs_mul, hs, one_mul]
  rw [abs_mul, ← haj]
  calc |a j| * |(OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m x).re| ≤ |a j| *
         (C * L ^ (ν₀ + 2 * j - m)) :=
        mul_le_mul_of_nonneg_left (hCb _ (by omega) x hx) (abs_nonneg _)
    _ = u j := by simp only [hu]; ring

/-- **The expansion of the entire factor** in the functions `P_ν^{(m)}`, `ν = n - 2R + 2j`, on
`(-1, 1)` (the content of DLMF 30.8.1). -/
lemma hasSum_spheroidalPsFactor_expansion {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, HasSum (fun j : ℕ =>
      (2 * ((n - 2 * ((n - m) / 2) + 2 * j : ℕ) : ℝ) + 1) *
          ((n - 2 * ((n - m) / 2) + 2 * j - m).factorial : ℝ) /
          (2 * ((n - 2 * ((n - m) / 2) + 2 * j + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m y).re) *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m x).re)
      ((spheroidalPsFactor n m γ2 x).re) := by
  have hg := (spheroidalPsFactor_spec hmn γ2).factor.differentiable
  have hGc : Continuous fun x : ℝ => (spheroidalPsFactor n m γ2 x).re :=
    Complex.continuous_re.comp (hg.continuous.comp continuous_ofReal)
  obtain ⟨u, hu, hb⟩ := exists_summable_spheroidalPsFactor_expansion_bound hmn γ2
  exact hasSum_jet_expansion hGc.continuousOn (by omega)
    (fun μ hμ hex => integral_factor_mul_jet_eq_zero_of_parity hmn γ2 μ hμ hex) hu hb

/-- **The Ferrers expansion** (DLMF 30.8.1):
`𝖯s^m_n(x, γ²) = ∑_{k ≥ -R} (-1)^k a^m_{n,k}(γ²) 𝖯^m_{n+2k}(x)` on `(-1, 1)`. Proved from the
eigenfunction choice: the coefficients decay geometrically (30.8.4) and the functions
`P_ν^{(m)}` are complete (Weierstrass). -/
@[dlmf 30.8.E1]
theorem hasSum_spheroidalPs_ferrers {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun j : ℕ =>
        let k : ℤ := (j : ℤ) - ((n - m) / 2 : ℕ)
        (-1 : ℝ) ^ k * spheroidalCoeff n m γ2 k * (ferrersP ((n : ℂ) + 2 * k) m x).re)
      (spheroidalPs n m x γ2) := by
  have h := (hasSum_spheroidalPsFactor_expansion hmn γ2 x hx).mul_left ((1 - x ^ 2) ^ ((m : ℝ) / 2))
  convert h using 1
  swap
  · rfl
  funext j
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n - 2 * ((n - m) / 2) + 2 * j := ⟨_, rfl⟩
  have hνi : (ν : ℤ) = n + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ)) := by omega
  have hc : ((n : ℂ) + 2 * ((((j : ℤ) - ((n - m) / 2 : ℕ)) : ℤ) : ℂ)) = ((ν : ℕ) : ℂ) := by
    exact_mod_cast hνi.symm
  simp only []
  rw [spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 j, hc, ← hν, re_ferrersP_eq_jet ν m hx]
  have h1 : ((-1 : ℝ) ^ ((j : ℤ) - ((n - m) / 2 : ℕ))) * (-1) ^ ((j : ℤ) - ((n - m) / 2 : ℕ)) =
      1 := by rw [← mul_zpow]; norm_num
  have h2 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((2 * (ν : ℝ) + 1) * ((ν - m).factorial : ℝ) / (2 * ((ν + m).factorial : ℝ))
    * (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
      (OrthogonalPolynomials.LegendreAddition.jet ν m y).re) * (1 - x ^ 2) ^ ((m : ℝ) / 2) *
          (OrthogonalPolynomials.LegendreAddition.jet ν m x).re) *
    ((-1) ^ m * (-1) ^ m * h1 + h2)

/-- **Parseval's identity** for the expansion of the entire factor:
`∑_j c_ν b_ν² = ∫ (1-x²)^m g² = 2(n+m)!/((2n+1)(n-m)!)`. -/
private lemma hasSum_spheroidalPsFactor_parseval {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    HasSum (fun j : ℕ =>
      (2 * ((n - 2 * ((n - m) / 2) + 2 * j : ℕ) : ℝ) + 1) *
          ((n - 2 * ((n - m) / 2) + 2 * j - m).factorial : ℝ) /
          (2 * ((n - 2 * ((n - m) / 2) + 2 * j + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m y).re) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (OrthogonalPolynomials.LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m y).re))
      (2 / (2 * n + 1) * (((n + m).factorial : ℝ) / (n - m).factorial)) := by
  have spec := spheroidalPsFactor_spec hmn γ2
  have hg := spec.factor.differentiable
  have hGc : Continuous fun x : ℝ => (spheroidalPsFactor n m γ2 x).re :=
    Complex.continuous_re.comp (hg.continuous.comp continuous_ofReal)
  obtain ⟨MG, hMG⟩ := (isCompact_Icc.image_of_continuousOn
    (hGc.continuousOn (s := Icc (-1 : ℝ) 1))).isBounded.exists_norm_le
  have hM : ∀ x ∈ Icc (-1 : ℝ) 1, |(spheroidalPsFactor n m γ2 x).re| ≤ MG :=
    fun x hx => hMG _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hb⟩ := exists_summable_spheroidalPsFactor_expansion_bound hmn γ2
  have hexp := hasSum_spheroidalPsFactor_expansion hmn γ2
  rw [← spec.normalized]
  set ν₀ := n - 2 * ((n - m) / 2)
  set G : ℝ → ℝ := fun x => (spheroidalPsFactor n m γ2 x).re with hG
  set α : ℕ → ℝ := fun j => (2 * ((ν₀ + 2 * j : ℕ) : ℝ) + 1) * ((ν₀ + 2 * j - m).factorial : ℝ) /
      (2 * ((ν₀ + 2 * j + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * G y *
            (OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m y).re) with hα
  have hD : ∀ μ : ℕ, Continuous fun x : ℝ =>
      (OrthogonalPolynomials.LegendreAddition.jet μ m x).re := fun μ =>
    Complex.continuous_re.comp (OrthogonalityIntegrals.continuous_jet μ m)
  have hw : Continuous fun x : ℝ => (1 - x ^ 2) ^ m := by fun_prop
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (-1 : ℝ)) (b := 1) (F := fun j x => (1 - x ^ 2) ^ m * G x * (α j *
      (OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m x).re))
          (f := fun x => (1 - x ^ 2) ^ m * G x * G x)
    (fun j _ => MG * u j)
    (fun j => ((hw.mul hGc).mul (continuous_const.mul (hD _))).aestronglyMeasurable)
    (fun j => ?_) ?_ intervalIntegrable_const ?_
  · convert h using 1
    · funext j
      rw [show (fun x : ℝ => (1 - x ^ 2) ^ m * G x *
          (α j * (OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m x).re)) =
        fun x => α j * ((1 - x ^ 2) ^ m * G x *
            (OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m x).re) by
          funext x; ring, intervalIntegral.integral_const_mul]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hG]; ring
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    have hw0 : 0 ≤ (1 - x ^ 2) ^ m := pow_nonneg h1 m
    have hw1 : (1 - x ^ 2) ^ m ≤ 1 := pow_le_one₀ h1 (by nlinarith)
    have hbj := hb j x hx'
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw0]
    calc (1 - x ^ 2) ^ m * |G x| * |α j *
           (OrthogonalPolynomials.LegendreAddition.jet (ν₀ + 2 * j) m x).re|
        ≤ 1 * MG * u j := by
          refine mul_le_mul (mul_le_mul hw1 (hM x hx') (abs_nonneg _) zero_le_one) ?_
            (abs_nonneg _) (mul_nonneg zero_le_one ((abs_nonneg _).trans (hM 0 (by norm_num))))
          simpa only [hα, mul_assoc] using hbj
      _ = MG * u j := by ring
  · exact Filter.Eventually.of_forall fun x _ => hu.mul_left MG
  · filter_upwards [MeasureTheory.Measure.ae_ne volume (1 : ℝ)] with x hx1 hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hxo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have := (hexp x hxo).mul_left ((1 - x ^ 2) ^ m * G x)
    simpa only [hα, mul_assoc] using this

/-- **The normalization** (DLMF 30.8.5):
`∑_{k ≥ -R} a^m_{n,k}(γ²) a^{-m}_{n,k}(γ²)/(2n+4k+1) = 1/(2n+1)` (equivalent to 30.4.1).
Proved by Parseval's identity for the expansion 30.8.1. -/
@[dlmf 30.8.E5]
theorem hasSum_spheroidalCoeff_normalization {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    HasSum (fun j : ℕ =>
        let k : ℤ := (j : ℤ) - ((n - m) / 2 : ℕ)
        spheroidalCoeff n m γ2 k * spheroidalCoeffNeg n m γ2 k / (2 * (n : ℝ) + 4 * k + 1))
      (1 / (2 * (n : ℝ) + 1)) := by
  have hf1 : (0 : ℝ) < ((n - m).factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < ((n + m).factorial : ℝ) := by positivity
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have h := (hasSum_spheroidalPsFactor_parseval hmn γ2).mul_left
      (((n - m).factorial : ℝ) / (2 * (n + m).factorial))
  convert h using 1
  · funext j
    obtain ⟨ν, hν⟩ : ∃ ν, ν = n - 2 * ((n - m) / 2) + 2 * j := ⟨_, rfl⟩
    have hνi : (ν : ℤ) = n + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ)) := by omega
    have hνr : ((ν : ℕ) : ℝ) = n + 2 * ((((j : ℤ) - ((n - m) / 2 : ℕ)) : ℤ) : ℝ) := by
      exact_mod_cast hνi
    have hr : 2 * (n : ℝ) + 4 * ((((j : ℤ) - ((n - m) / 2 : ℕ)) : ℤ) : ℝ) + 1 =
        2 * ((ν : ℕ) : ℝ) + 1 := by linarith
    have h1 : ((n : ℤ) - m + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ))).toNat = ν - m := by omega
    have h2 : ((n : ℤ) + m + 2 * ((j : ℤ) - ((n - m) / 2 : ℕ))).toNat = ν + m := by omega
    simp only []
    rw [spheroidalCoeffNeg_of_le γ2 (by omega), h1, h2,
        spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 j, ← hν]
    rw [hr]
    set B := ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
      (OrthogonalPolynomials.LegendreAddition.jet ν m y).re
    have hs : ((-1 : ℝ) ^ ((j : ℤ) - ((n - m) / 2 : ℕ)) * (-1) ^ m) ^ 2 = 1 := by
      rw [mul_pow, ← zpow_natCast, ← zpow_mul, ← pow_mul]
      rw [show (((j : ℤ) - ((n - m) / 2 : ℕ)) * ((2 : ℕ) : ℤ)) =
        2 * ((j : ℤ) - ((n - m) / 2 : ℕ)) by push_cast; ring, zpow_mul]
      norm_num
    have hg1 : (0 : ℝ) < ((ν - m).factorial : ℝ) := by positivity
    have hg2 : (0 : ℝ) < ((ν + m).factorial : ℝ) := by positivity
    have hν1 : (0 : ℝ) < 2 * ((ν : ℕ) : ℝ) + 1 := by positivity
    field_simp
    rw [← mul_pow, hs, one_mul]
  · field_simp

/-! ### Endpoint normalization -/

open DLMF.OrthogonalPolynomials

/-- The rising factorial at a positive integer is a factorial quotient. -/
private lemma pochhammer_nat_succ_eq_factorial_div (n k : ℕ) :
    DLMF.Hypergeometric.pochhammer ((n : ℂ) + 1) k = ((n + k).factorial : ℂ) / n.factorial := by
  rw [DLMF.Hypergeometric.pochhammer_nat_succ_eq_choose_mul_factorial,
    eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  norm_cast
  simpa only [Nat.add_comm n k] using Nat.add_choose_mul_factorial_mul_factorial k n

/-- Factorial formula for the real Legendre jet at one. -/
private lemma re_jet_one {degree order : ℕ} (h : order ≤ degree) :
    (LegendreAddition.jet degree order 1).re =
      ((degree + order).factorial : ℝ) /
        (2 ^ order * order.factorial * (degree - order).factorial) := by
  rw [LegendreAddition.jet_eq_jacobi degree order h, jacobiPolynomialP_one,
    pochhammer_nat_succ_eq_factorial_div, pochhammer_nat_succ_eq_factorial_div,
    Nat.add_sub_of_le h]
  norm_cast
  norm_num [Complex.mul_re, Complex.div_re]
  field_simp
  rw [show (2 : ℂ) ^ order = (((2 : ℝ) ^ order : ℝ) : ℂ) by push_cast; norm_num,
    ofReal_re, ← mul_pow]
  norm_num

/-- The expansion in derivatives of Legendre polynomials holds at both endpoints as well. -/
lemma hasSum_spheroidalPsFactor_expansion_Icc {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ =>
      (2 * ((n - 2 * ((n - m) / 2) + 2 * j : ℕ) : ℝ) + 1) *
          ((n - 2 * ((n - m) / 2) + 2 * j - m).factorial : ℝ) /
          (2 * ((n - 2 * ((n - m) / 2) + 2 * j + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m y).re) *
          (LegendreAddition.jet (n - 2 * ((n - m) / 2) + 2 * j) m x).re)
      ((spheroidalPsFactor n m γ2 x).re) := by
  let ν : ℕ → ℕ := fun j => n - 2 * ((n - m) / 2) + 2 * j
  let g : ℝ → ℝ := fun x => (spheroidalPsFactor n m γ2 x).re
  let f : ℕ → ℝ → ℝ := fun j x =>
    (2 * (ν j : ℝ) + 1) * ((ν j - m).factorial : ℝ) / (2 * ((ν j + m).factorial : ℝ)) *
      (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * g y * (LegendreAddition.jet (ν j) m y).re) *
      (LegendreAddition.jet (ν j) m x).re
  change HasSum (fun j => f j x) (g x)
  obtain ⟨u, hsum, hbound⟩ := exists_summable_spheroidalPsFactor_expansion_bound hmn γ2
  have hf : ContinuousOn (fun x => ∑' j, f j x) (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun j =>
      (continuous_const.mul (Complex.continuous_re.comp
        (OrthogonalityIntegrals.continuous_jet (ν j) m))).continuousOn) hsum
      (fun j x hx => by rw [Real.norm_eq_abs]; exact hbound j x hx)
  have hg : Continuous g := Complex.continuous_re.comp
    ((spheroidalPsFactor_spec hmn γ2).factor.differentiable.continuous.comp continuous_ofReal)
  have : (𝓝[Ioo (-1 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hx)
  have he : (∑' j, f j x) = g x :=
    tendsto_nhds_unique_of_eventuallyEq ((hf x hx).mono Ioo_subset_Icc_self)
      (hg.continuousWithinAt) (eventually_nhdsWithin_of_forall fun x hx =>
        (hasSum_spheroidalPsFactor_expansion hmn γ2 x hx).tsum_eq)
  exact he ▸ (Summable.of_norm_bounded hsum fun j => by
    rw [Real.norm_eq_abs]; exact hbound j x hx).hasSum

/-- Endpoint normalization of the spheroidal factor in terms of the negative coefficient. -/
private lemma spheroidalPsFactor_re_one_eq_mul_spheroidalANeg {n m : ℕ} (hmn : m ≤ n)
    (γ2 : ℝ) :
    (spheroidalPsFactor n m γ2 1).re =
      ((-1 : ℝ) ^ m * (n + m).factorial / (2 ^ m * m.factorial * (n - m).factorial)) *
        spheroidalANeg n m γ2 := by
  let R : ℕ := (n - m) / 2
  let ν : ℕ → ℕ := fun j => n - 2 * R + 2 * j
  let C : ℝ := (-1 : ℝ) ^ m * (n + m).factorial / (2 ^ m * m.factorial * (n - m).factorial)
  let e : ℕ → ℤ := fun j => (j : ℤ) - R
  have hν (j : ℕ) : m ≤ ν j := by dsimp [ν, R]; omega
  have hcomp (j : ℕ) : C * ((-1 : ℝ) ^ e j * spheroidalCoeffNeg n m γ2 (e j)) =
      (2 * (ν j : ℝ) + 1) * ((ν j - m).factorial : ℝ) / (2 * ((ν j + m).factorial : ℝ)) *
        (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m * (spheroidalPsFactor n m γ2 y).re *
          (LegendreAddition.jet (ν j) m y).re) * (LegendreAddition.jet (ν j) m 1).re := by
    have h1 : (((n : ℤ) + m + 2 * e j).toNat : ℕ) = ν j + m := by dsimp [e, ν, R]; omega
    have h2 : (((n : ℤ) - m + 2 * e j).toNat : ℕ) = ν j - m := by dsimp [e, ν, R]; omega
    have hneg : ((-1 : ℝ) ^ e j) * (-1) ^ e j = 1 := by rw [← mul_zpow]; norm_num
    have hneg' : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [spheroidalCoeffNeg_of_le γ2 (by dsimp [e]; omega), h1, h2,
      re_jet_one (hν j), show e j = (j : ℤ) - ((n - m) / 2 : ℕ) from rfl,
      spheroidalCoeff_eq_integral_factor_mul_jet hmn γ2 j]
    change C * ((-1 : ℝ) ^ e j * (_ * ((-1 : ℝ) ^ e j * (-1) ^ m * _))) = _
    dsimp only [C, ν, R]
    field_simp
    ring_nf
    rw [pow_two ((-1 : ℝ) ^ e j), hneg, pow_mul (-1 : ℝ) m 2,
      pow_two ((-1 : ℝ) ^ m), hneg']
    ring
  have hinj : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hzero (k : ℤ) (hk : k ∉ range e) :
      C * ((-1 : ℝ) ^ k * spheroidalCoeffNeg n m γ2 k) = 0 := by
    have hlt : ¬ -(R : ℤ) ≤ k := by
      intro hge
      apply hk
      exact ⟨(k + (R : ℤ)).toNat, by dsimp [e]; omega⟩
    rw [spheroidalCoeffNeg_def, ite_eq_right (show ¬ -(((n - m) / 2 : ℕ) : ℤ) ≤ k from hlt),
      mul_zero, mul_zero]
  have hNat : HasSum ((fun k : ℤ => C * ((-1 : ℝ) ^ k * spheroidalCoeffNeg n m γ2 k)) ∘ e)
      ((spheroidalPsFactor n m γ2 1).re) := by
    have hOne : (1 : ℝ) ∈ Icc (-1) 1 := by norm_num
    convert hasSum_spheroidalPsFactor_expansion_Icc hmn γ2 hOne using 1
    exact funext hcomp
  have hs := (hinj.hasSum_iff hzero).mp hNat
  rw [← hs.tsum_eq, spheroidalANeg_def, tsum_mul_left]

/-- The second normalization sum is nonzero, since it is proportional to the value at `1`
of the regular angular factor. -/
theorem spheroidalANeg_ne_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    spheroidalANeg n m γ2 ≠ 0 := by
  have hne := (spheroidalPsFactor_frobenius hmn γ2).1
  have him := (spheroidalPsFactor_spec hmn γ2).real 1
  intro hzero
  have hre := spheroidalPsFactor_re_one_eq_mul_spheroidalANeg hmn γ2
  rw [hzero, mul_zero] at hre
  exact hne (Complex.ext hre (by simpa using him))


end DLMF.Spheroidal
end
