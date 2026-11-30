/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
import DLMF.GeneralizedHypergeometric.GHATools
import DLMFMathlib.Analysis.Complex.BivariateDerivatives
import DLMFMathlib.Analysis.Complex.BivariateSeries
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import TauCeti.Topology.LocallyConstant.Preconnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import DLMF.GeneralizedHypergeometric.Appell.Series

/-!
# Horn's series and continued Appell branches (DLMF §§16.14, 16.16)

Convergence of Horn's series `G₂`, `G₃` and uniqueness of continued Appell branches. The
definitions are in `DLMF.GeneralizedHypergeometric.Appell.Basic`; convergence and analyticity of
the Appell double series, coefficient recurrences and the partial differential equations live in
`DLMF.GeneralizedHypergeometric.Appell.Series`.

## Main results

* `hornG2_summable`, `hornG3_summable`, `hornG3_nonmaximal_region`: Horn's `G₂`, `G₃`,
  DLMF 16.14.5–16.14.6 and §16.14(ii).
* `appell_continuation_unique`: uniqueness of continued Appell branches (DLMF §16.16).

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat Interval

namespace DLMF.Hypergeometric

/-- `Γ(b+j) = (b)ⱼ Γ(b)` at regular `b`. -/
private lemma Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ -k) (j : ℕ) :
    Gamma (b + j) = pochhammer b j * Gamma b := by
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := j) b hb
  rw [div_eq_iff (Complex.Gamma_ne_zero hb)] at h
  exact h

/-- `Γ(b+j)Γ(b'-j) = (-1)^j (b)ⱼ/(1-b')ⱼ · Γ(b)Γ(b')` for non-integral `b, b'`. -/
private lemma Gamma_add_nat_mul_Gamma_sub_nat {b b' : ℂ} (hb : ∀ k : ℤ, b ≠ k)
    (hb' : ∀ k : ℤ, b' ≠ k) (j : ℕ) :
    Gamma (b + j) * Gamma (b' - j) =
      (-1) ^ j * pochhammer b j / pochhammer (1 - b') j * (Gamma b * Gamma b') := by
  have hbr := ne_neg_nat_of_ne_int hb
  have hb'r : ∀ k : ℕ, b' - j ≠ -k := fun k h => hb' (j - k) (by
    push_cast; linear_combination h)
  have h1 := Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat hb'r j
  rw [sub_add_cancel] at h1
  have hr := pochhammer_reflect (1 - b') j
  rw [show 1 - (1 - b') - (j : ℂ) = b' - j by ring] at hr
  have h1b' : ∀ k : ℕ, 1 - b' ≠ -k := fun k h => hb' (k + 1) (by push_cast; linear_combination -h)
  have hp := pochhammer_ne_zero_of_not_neg_nat h1b' j
  have hpj : pochhammer (b' - j) j ≠ 0 := by rw [hr];
                                             exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hp
  rw [Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat hbr j]
  have hG : Gamma (b' - j) = Gamma b' / pochhammer (b' - j) j := by
    rw [h1]; field_simp
  rw [hG, hr]
  have hs : (-1 : ℂ) ^ (j * 2) = 1 := by rw [pow_mul']; norm_num
  field_simp
  linear_combination (-(pochhammer b j * Gamma b * Gamma b')) * hs

/-- Subexponential bound for the Horn G2 Gamma pair `Γ(b+n-m)Γ(b'+m-n)`. -/
private lemma exists_norm_Gamma_add_sub_mul_Gamma_le {b b' : ℂ} (hb : ∀ k : ℤ, b ≠ k)
    (hb' : ∀ k : ℤ, b' ≠ k)
    {σ : ℝ} (hσ : 1 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖Gamma (b + n - m) * Gamma (b' + m - n)‖ ≤ C * σ ^ (m + n) * ‖Gamma b * Gamma b'‖ := by
  have h1b' : ∀ k : ℕ, 1 - b' ≠ -k := fun k h => hb' (k + 1) (by push_cast; linear_combination -h)
  have h1b : ∀ k : ℕ, 1 - b ≠ -k := fun k h => hb (k + 1) (by push_cast; linear_combination -h)
  obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_norm_pochhammer b (1 - b') h1b' hσ
  obtain ⟨C2, hC2, h2⟩ := norm_pochhammer_le_mul_norm_pochhammer b' (1 - b) h1b hσ
  refine ⟨C1 + C2, by positivity, fun m n => ?_⟩
  have hσ0 : 0 ≤ σ := by linarith
  have hG0 := norm_nonneg (Gamma b * Gamma b')
  rcases le_total m n with hmn | hnm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have e1 : b + ((m + j : ℕ) : ℂ) - m = b + j := by push_cast; ring
    have e2 : b' + (m : ℂ) - ((m + j : ℕ) : ℂ) = b' - j := by push_cast; ring
    rw [e1, e2, Gamma_add_nat_mul_Gamma_sub_nat hb hb' j]
    have hp := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat h1b' j)
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hj : ‖pochhammer b j‖ / ‖pochhammer (1 - b') j‖ ≤ C1 * σ ^ j := by
      rw [div_le_iff₀ hp]; exact h1 j
    have hσj : σ ^ j ≤ σ ^ (m + (m + j)) := pow_le_pow_right₀ hσ.le (by omega)
    calc ‖pochhammer b j‖ / ‖pochhammer (1 - b') j‖ * ‖Gamma b * Gamma b'‖
        ≤ C1 * σ ^ j * ‖Gamma b * Gamma b'‖ := by gcongr
      _ ≤ (C1 + C2) * σ ^ (m + (m + j)) * ‖Gamma b * Gamma b'‖ := by
        gcongr
        · linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have e1 : b + (n : ℂ) - ((n + j : ℕ) : ℂ) = b - j := by push_cast; ring
    have e2 : b' + ((n + j : ℕ) : ℂ) - n = b' + j := by push_cast; ring
    rw [e1, e2, mul_comm, Gamma_add_nat_mul_Gamma_sub_nat hb' hb j, mul_comm (Gamma b') (Gamma b)]
    have hp := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat h1b j)
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hj : ‖pochhammer b' j‖ / ‖pochhammer (1 - b) j‖ ≤ C2 * σ ^ j := by
      rw [div_le_iff₀ hp]; exact h2 j
    have hσj : σ ^ j ≤ σ ^ (n + j + n) := pow_le_pow_right₀ hσ.le (by omega)
    calc ‖pochhammer b' j‖ / ‖pochhammer (1 - b) j‖ * ‖Gamma b * Gamma b'‖
        ≤ C2 * σ ^ j * ‖Gamma b * Gamma b'‖ := by gcongr
      _ ≤ (C1 + C2) * σ ^ (n + j + n) * ‖Gamma b * Gamma b'‖ := by
        gcongr
        · linarith

/-- Horn's series `G2`, DLMF 16.14.5, converges absolutely on the bidisk `‖x‖ < 1, ‖y‖ < 1` when
`a`,
`a'` are not non-positive integers and `b`, `b'` are not integers. -/
@[dlmf 16.14.E5]
theorem hornG2_summable (a a' b b' : ℂ) (ha : AppellRegular a) (ha' : AppellRegular a')
    (hb : ∀ k : ℤ,b≠k) (hb' : ∀ k : ℤ,b'≠k) {x y : ℂ} (hxy : (x,y)∈appellBidisc) :
    Summable (fun p : ℕ × ℕ => Gamma (a+p.1)*Gamma (a'+p.2)*Gamma (b+p.2-p.1)*Gamma (b'+p.1-p.2)/
      (Gamma a*Gamma a'*Gamma b*Gamma b'*(p.1 !*p.2 !))*x^p.1*y^p.2) := by
  have hGa := Complex.Gamma_ne_zero ha
  have hGa' := Complex.Gamma_ne_zero ha'
  have hGb := Complex.Gamma_ne_zero (ne_neg_nat_of_ne_int hb)
  have hGb' := Complex.Gamma_ne_zero (ne_neg_nat_of_ne_int hb')
  have hbound : ∀ σ : ℝ, 1 < σ → ∃ C : ℝ, ∀ q : ℕ × ℕ,
      ‖Gamma (a+q.1)*Gamma (a'+q.2)*Gamma (b+q.2-q.1)*Gamma (b'+q.1-q.2)/
        (Gamma a*Gamma a'*Gamma b*Gamma b'*(q.1 !*q.2 !))‖ ≤ C * σ ^ (q.1 + q.2) := by
    intro σ hσ
    obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 2
    obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_factorial a hτ
    obtain ⟨C2, hC2, h2⟩ := norm_pochhammer_le_mul_factorial a' hτ
    obtain ⟨C3, hC3, h3⟩ := exists_norm_Gamma_add_sub_mul_Gamma_le hb hb' hτ
    refine ⟨C1 * C2 * C3, fun ⟨m, n⟩ => ?_⟩
    simp only
    have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
    have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    have hτ0 : 0 ≤ τ := by linarith
    rw [Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat ha m,
        Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat ha' n]
    have e : pochhammer a m * Gamma a * (pochhammer a' n * Gamma a') * Gamma (b + n - m) *
        Gamma (b' + m - n) /
        (Gamma a * Gamma a' * Gamma b * Gamma b' * (m ! * n !)) =
        pochhammer a m * pochhammer a' n * (Gamma (b + n - m) * Gamma (b' + m - n)) /
          ((Gamma b * Gamma b') * (m ! * n !)) := by
      field_simp
    have hm0 : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hden : 0 < ‖Gamma b * Gamma b' * ((m ! : ℂ) * n !)‖ :=
      norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hGb hGb') (mul_ne_zero hm0 hn0))
    rw [e, norm_div, div_le_iff₀ hden]
    calc ‖pochhammer a m * pochhammer a' n * (Gamma (b + n - m) * Gamma (b' + m - n))‖
        = ‖pochhammer a m‖ * ‖pochhammer a' n‖ * ‖Gamma (b + n - m) * Gamma (b' + m - n)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (C1 * τ ^ m * m !) * (C2 * τ ^ n * n !) *
            (C3 * τ ^ (m + n) * ‖Gamma b * Gamma b'‖) := by
          gcongr
          exacts [h1 m, h2 n, h3 m n]
      _ = C1 * C2 * C3 * (τ ^ 2) ^ (m + n) * ‖Gamma b * Gamma b' * ((m ! : ℂ) * n !)‖ := by
          simp only [norm_mul, Complex.norm_natCast]
          ring
      _ ≤ C1 * C2 * C3 * σ ^ (m + n) * ‖Gamma b * Gamma b' * ((m ! : ℂ) * n !)‖ := by gcongr
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_bidisc _ hbound hxy.1 hxy.2
  refine Summable.of_norm_bounded hS fun q => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA.le
  have := norm_nonneg (Gamma (a+q.1)*Gamma (a'+q.2)*Gamma (b+q.2-q.1)*Gamma (b'+q.1-q.2)/
        (Gamma a*Gamma a'*Gamma b*Gamma b'*(q.1 !*q.2 !)))
  gcongr

/-- Gamma bounds at forward and backward integer shifts of a non-integral parameter. -/
private lemma exists_norm_Gamma_add_nat_le_and_sub_nat_le {a : ℂ} (ha : ∀ k : ℤ, a ≠ k)
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ‖Gamma (a + j)‖ ≤ C * σ ^ j * j ! ∧
      ‖Gamma (a - j)‖ * j ! ≤ C * σ ^ j := by
  have har := ne_neg_nat_of_ne_int ha
  have h1a : ∀ k : ℕ, 1 - a ≠ -k := fun k h => ha (k + 1) (by push_cast; linear_combination -h)
  obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_factorial a hσ
  obtain ⟨C2, hC2, h2⟩ := factorial_le_mul_norm_pochhammer (1 - a) h1a hσ
  refine ⟨(C1 + C2) * ‖Gamma a‖, by positivity, fun j => ⟨?_, ?_⟩⟩
  · rw [Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat har j, norm_mul]
    calc ‖pochhammer a j‖ * ‖Gamma a‖ ≤ (C1 * σ ^ j * j !) * ‖Gamma a‖ := by gcongr; exact h1 j
      _ ≤ (C1 + C2) * ‖Gamma a‖ * σ ^ j * j ! := by
        have : 0 ≤ C2 * ‖Gamma a‖ * σ ^ j * j ! := by positivity
        nlinarith
  · -- Γ(a) = (a-j)ⱼ Γ(a-j) with (a-j)ⱼ = (-1)^j (1-a)ⱼ
    have hb'r : ∀ k : ℕ, a - j ≠ -k := fun k h => ha (j - k) (by push_cast; linear_combination h)
    have hG := Gamma_add_nat_eq_pochhammer_mul_Gamma_of_ne_neg_nat hb'r j
    rw [sub_add_cancel] at hG
    have hr := pochhammer_reflect (1 - a) j
    rw [show 1 - (1 - a) - (j : ℂ) = a - j by ring] at hr
    rw [hr] at hG
    have hn : ‖Gamma a‖ = ‖pochhammer (1 - a) j‖ * ‖Gamma (a - j)‖ := by
      rw [hG, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hn]
    have hG0 := norm_nonneg (Gamma (a - j))
    calc ‖Gamma (a - j)‖ * j ! ≤ ‖Gamma (a - j)‖ * (C2 * σ ^ j * ‖pochhammer (1 - a) j‖) := by
          gcongr; exact h2 j
      _ ≤ (C1 + C2) * (‖pochhammer (1 - a) j‖ * ‖Gamma (a - j)‖) * σ ^ j := by
        have : 0 ≤ C1 * (‖pochhammer (1 - a) j‖ * ‖Gamma (a - j)‖) * σ ^ j := by positivity
        nlinarith

/-- `(A+B)! ≤ 2^(A+B) A! B!`. -/
private lemma factorial_add_le_two_pow_mul {A B : ℕ} : ((A + B) ! : ℝ) ≤ 2 ^ (A + B) *
    (A ! * B !) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial A B
  rw [← Nat.choose_symm_add] at h
  have h2 : (((A + B).choose A : ℕ) : ℝ) ≤ 2 ^ (A + B) := by
                                                            exact_mod_cast Nat.choose_le_two_pow _ _
  calc ((A + B) ! : ℝ) = ((A + B).choose A : ℕ) * (A ! * B !) := by
        rw [← h]; push_cast; ring
    _ ≤ _ := by gcongr

/-- The mixed case of `exists_norm_Gamma_hornG3_pair_le`: a forward Gamma factor at shift
`k = (j+1) + N` and a backward one at shift `j+1 ≤ N` multiply to at most
`C₁ C₂ σ^{4N} 4^N N!`. -/
private lemma gamma_mixed_bound {σ C1 C2 : ℝ} (hσ : 1 < σ) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) {x y : ℂ} {k j N : ℕ} (hkN : k = (j + 1) + N) (hjN : j + 1 ≤ N)
    (hx : ‖x‖ ≤ C1 * σ ^ k * k !) (hy : ‖y‖ * (j + 1) ! ≤ C2 * σ ^ (j + 1)) :
    ‖x‖ * ‖y‖ ≤ C1 * C2 * σ ^ (4 * N) * 4 ^ N * N ! := by
  have hσ0 : 0 ≤ σ := by linarith
  have hf : ((k ! : ℕ) : ℝ) ≤ 2 ^ k * ((j + 1) ! * N !) := by
    rw [hkN]; exact factorial_add_le_two_pow_mul
  have hj0 : (0 : ℝ) < (j + 1) ! := by exact_mod_cast (j + 1).factorial_pos
  have hy' : ‖y‖ ≤ C2 * σ ^ (j + 1) / (j + 1) ! := by rw [le_div_iff₀ hj0]; exact hy
  calc ‖x‖ * ‖y‖ ≤ (C1 * σ ^ k * k !) * (C2 * σ ^ (j + 1) / (j + 1) !) :=
        mul_le_mul hx hy' (norm_nonneg _) (by positivity)
    _ ≤ (C1 * σ ^ k * (2 ^ k * ((j + 1) ! * N !))) * (C2 * σ ^ (j + 1) / (j + 1) !) := by
        gcongr
    _ = C1 * C2 * σ ^ (k + (j + 1)) * 2 ^ k * N ! := by
        rw [pow_add]; field_simp; ring
    _ ≤ C1 * C2 * σ ^ (4 * N) * 2 ^ (2 * N) * N ! := by
        have hs := pow_le_pow_right₀ hσ.le (show k + (j + 1) ≤ 4 * N by omega)
        have h2' := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
          (show k ≤ 2 * N by omega)
        have h0 : 0 ≤ C1 * C2 := by positivity
        have := mul_le_mul (mul_le_mul_of_nonneg_left hs h0) h2' (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by rw [show (2:ℝ) ^ (2 * N) = 4 ^ N by rw [pow_mul]; norm_num]

/-- Gamma bound for the Horn G3 pair:
`|Γ(a+2n-m) Γ(a'+2m-n)| ≤ C σ^{4(m+n)} 4^{m+n} (m+n)!` for non-integral `a, a'`. -/
private lemma exists_norm_Gamma_hornG3_pair_le {a a' : ℂ} (ha : ∀ k : ℤ, a ≠ k)
    (ha' : ∀ k : ℤ, a' ≠ k)
    {σ : ℝ} (hσ : 1 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖Gamma (a + 2 * n - m) * Gamma (a' + 2 * m - n)‖ ≤
        C * σ ^ (4 * (m + n)) * 4 ^ (m + n) * (m + n) ! := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_Gamma_add_nat_le_and_sub_nat_le ha hσ
  obtain ⟨C2, hC2, h2⟩ := exists_norm_Gamma_add_nat_le_and_sub_nat_le ha' hσ
  refine ⟨C1 * C2, by positivity, fun m n => ?_⟩
  have hσ0 : 0 ≤ σ := by linarith
  have h41 : (1 : ℝ) ≤ 4 ^ (m + n) := one_le_pow₀ (by norm_num)
  have hfN : (0 : ℝ) < (m + n) ! := by exact_mod_cast (m + n).factorial_pos
  rw [norm_mul]
  rcases le_or_gt m (2 * n) with hm | hm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have e1 : a + 2 * (n : ℂ) - m = a + k := by
      have : (2 * n : ℕ) = m + k := hk
      rw [show (2 : ℂ) * n = ((2 * n : ℕ) : ℂ) by push_cast; ring, this]; push_cast; ring
    rw [e1]
    rcases le_or_gt n (2 * m) with hn | hn
    · -- both arguments are a shift by a natural number
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn
      have e2 : a' + 2 * (m : ℂ) - n = a' + l := by
        have : (2 * m : ℕ) = n + l := hl
        rw [show (2 : ℂ) * m = ((2 * m : ℕ) : ℂ) by push_cast; ring, this]; push_cast; ring
      have hkl : k + l = m + n := by omega
      rw [e2]
      have hf : ((k ! : ℕ) : ℝ) * l ! ≤ (m + n) ! := by
        rw [← hkl]; exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add k l)
      calc ‖Gamma (a + k)‖ * ‖Gamma (a' + l)‖ ≤ (C1 * σ ^ k * k !) * (C2 * σ ^ l * l !) :=
            mul_le_mul (h1 k).1 (h2 l).1 (norm_nonneg _) (by positivity)
        _ = C1 * C2 * σ ^ (k + l) * (k ! * l !) := by rw [pow_add]; ring
        _ ≤ C1 * C2 * σ ^ (4 * (m + n)) * (m + n) ! := by
            have hs := pow_le_pow_right₀ hσ.le (show k + l ≤ 4 * (m + n) by omega)
            have h0 : 0 ≤ C1 * C2 := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs h0) hf (by positivity) (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C1 * C2 * σ ^ (4 * (m + n)) * (m + n) ! := by positivity
            nlinarith
    · -- `2m < n`: the first argument is a forward shift, the second a backward one
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hn
      have e2 : a' + 2 * (m : ℂ) - n = a' - ((j + 1 : ℕ) : ℂ) := by
        rw [hj]; push_cast; ring
      rw [e2]
      exact gamma_mixed_bound hσ hC1 hC2 (by omega) (by omega) (h1 k).1 (h2 (j + 1)).2
  · -- `2n < m`
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hm
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show n ≤ 2 * m by omega)
    have e1 : a + 2 * (n : ℂ) - m = a - ((j + 1 : ℕ) : ℂ) := by
      rw [hj]; push_cast; ring
    have e2 : a' + 2 * (m : ℂ) - n = a' + l := by
      have : (2 * m : ℕ) = n + l := hl
      rw [show (2 : ℂ) * m = ((2 * m : ℕ) : ℂ) by push_cast; ring, this]; push_cast; ring
    rw [e1, e2, mul_comm ‖Gamma (a - _)‖, mul_comm C1 C2]
    exact gamma_mixed_bound hσ hC2 hC1 (by omega) (by omega) (h2 l).1 (h1 (j + 1)).2

/-- A weighted binomial bound controls `(j+n)! 4^j` by `5^(j+n) j! n!`. -/
private lemma factorial_add_mul_four_pow_le (j n : ℕ) :
    ((j + n) ! : ℝ) * 4 ^ j ≤ 5 ^ (j + n) * (j ! * n !) := by
  have h := choose_mul_pow_mul_pow_le (u := 4) (v := 1) (by norm_num) (by norm_num) j n
  norm_num at h
  have hf := Nat.add_choose_mul_factorial_mul_factorial j n
  rw [← Nat.choose_symm_add] at hf
  have hf' : ((j + n) ! : ℝ) = ((j + n).choose j : ℝ) * (j ! * n !) := by
    have hf'' : (j + n) ! = (j + n).choose j * (j ! * n !) := by simpa [mul_assoc] using hf.symm
    exact_mod_cast hf''
  rw [hf']
  calc ((j + n).choose j : ℝ) * (j ! * n !) * 4 ^ j =
      (((j + n).choose j : ℝ) * 4 ^ j) * ((j ! : ℝ) * n !) := by ring
    _ ≤ 5 ^ (j + n) * (j ! * n !) := mul_le_mul_of_nonneg_right h (by positivity)

/-- The factorial quotient in a mixed Horn G3 Gamma pair is at most
`5^(j+3n)`, after dividing by `j! (j+2n)! n!`. -/
private lemma factorial_two_mul_add_three_mul_le (j n : ℕ) :
    ((2 * j + 3 * n) ! : ℝ) ≤ 5 ^ (j + 3 * n) * (j ! * (j + 2 * n) ! * n !) := by
  have hfac : ((2 * j + 3 * n) ! : ℝ) ≤
      2 ^ (2 * j + 3 * n) * ((j + 2 * n) ! * (j + n) !) := by
    simpa only [show j + 2 * n + (j + n)=2 * j + 3 * n by omega] using
      (factorial_add_le_two_pow_mul (A := j + 2 * n) (B := j + n))
  have hp : (2 : ℝ) ^ (2 * j + 3 * n) * 5 ^ (j + n) ≤ 4 ^ j * 5 ^ (j + 3 * n) := by
    calc (2 : ℝ) ^ (2 * j + 3 * n) * 5 ^ (j + n) = 4 ^ j * 5 ^ j * 40 ^ n := by
          rw [pow_add, pow_add, pow_mul, pow_mul]
          norm_num
          rw [show (40 : ℝ)=8 * 5 by norm_num, mul_pow]
          ring
      _ ≤ 4 ^ j * 5 ^ j * 125 ^ n := by gcongr; norm_num
      _ = 4 ^ j * 5 ^ (j + 3 * n) := by rw [pow_add, pow_mul]; norm_num; ring
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < 4 ^ j by positivity)).mp
  calc ((2 * j + 3 * n) ! : ℝ) * 4 ^ j ≤
      2 ^ (2 * j + 3 * n) * ((j + 2 * n) ! * (j + n) !) * 4 ^ j := by gcongr
    _ = 2 ^ (2 * j + 3 * n) * (j + 2 * n) ! * (((j + n) ! : ℝ) * 4 ^ j) := by ring
    _ ≤ 2 ^ (2 * j + 3 * n) * (j + 2 * n) ! * (5 ^ (j + n) * (j ! * n !)) := by
      exact mul_le_mul_of_nonneg_left (factorial_add_mul_four_pow_le j n) (by positivity)
    _ = (2 ^ (2 * j + 3 * n) * 5 ^ (j + n)) * (j ! * (j + 2 * n) ! * n !) := by ring
    _ ≤ (4 ^ j * 5 ^ (j + 3 * n)) * (j ! * (j + 2 * n) ! * n !) := by gcongr
    _ = _ := by ring

/-- Forward and backward Gamma estimates combine with the mixed factorial bound
to give the separate-factorial majorant needed for a Horn G3 bidisc. -/
private lemma gamma_mixed_bound_five {σ C1 C2 : ℝ} (hσ : 1 < σ) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) {x y : ℂ} {k r m n : ℕ} (hk : k = 2 * r + 3 * m) (hn : n=r + 2 * m)
    (hx : ‖x‖ ≤ C1 * σ ^ k * k !) (hy : ‖y‖ * r ! ≤ C2 * σ ^ r) :
    ‖x‖ * ‖y‖ ≤ C1 * C2 * σ ^ (4 * (m + n)) * 5 ^ (m + n) * (m ! * n !) := by
  have hf : ((k !:ℕ) : ℝ) ≤ 5 ^ (m + n) * (r ! * n ! * m !) := by
    simpa only [hk, hn, show m + (r + 2 * m)=r + 3 * m by omega] using
        factorial_two_mul_add_three_mul_le r m
  have hr0 : (0 : ℝ)<r ! := by exact_mod_cast r.factorial_pos
  have hy' : ‖y‖ ≤ C2 * σ ^ r / r ! := by rw [le_div_iff₀ hr0]; exact hy
  calc ‖x‖ * ‖y‖ ≤ (C1 * σ ^ k * k !) * (C2 * σ ^ r / r !) :=
        mul_le_mul hx hy' (norm_nonneg _) (by positivity)
    _ ≤ (C1 * σ ^ k * (5 ^ (m + n) * (r ! * n ! * m !))) * (C2 * σ ^ r / r !) := by gcongr
    _ = C1 * C2 * σ ^ (k + r) * 5 ^ (m + n) * (m ! * n !) := by rw [pow_add]; field_simp; ring
    _ ≤ _ := by
        have hs := pow_le_pow_right₀ hσ.le (show k + r≤4 * (m + n) by omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (mul_nonneg hC1 hC2)) (by positivity)) (by positivity)

/-- For non-integral parameters, the Horn G3 Gamma pair admits a majorant
`C σ^(4(m+n)) 5^(m+n) m! n!`. The separate factorials give convergence beyond
the diamond `|x|+|y|<1/4`. -/
lemma hornG3_gammaPair_bound_five {a a' : ℂ} (ha : ∀ k : ℤ, a ≠ k) (ha' : ∀ k : ℤ, a' ≠ k)
    {σ : ℝ} (hσ : 1 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖Gamma (a + 2 * n - m) * Gamma (a' + 2 * m - n)‖ ≤ C * σ ^ (4 * (m + n)) * 5 ^ (m + n) *
          (m ! * n !) := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_Gamma_add_nat_le_and_sub_nat_le ha hσ
  obtain ⟨C2, hC2, h2⟩ := exists_norm_Gamma_add_nat_le_and_sub_nat_le ha' hσ
  refine ⟨C1 * C2, by positivity, fun m n => ?_⟩
  have hσ0 : 0 ≤ σ := by linarith
  rw [norm_mul]
  rcases le_or_gt m (2 * n) with hm | hm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have e1 : a + 2 * (n : ℂ) - m = a + k := by
      have : (2 * n:ℕ)=m + k := hk
      rw [show (2 : ℂ) * n=((2 * n:ℕ) : ℂ) by push_cast; ring, this]; push_cast; ring
    rw [e1]
    rcases le_or_gt n (2 * m) with hn | hn
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn
      have e2 : a' + 2 * (m : ℂ) - n = a' + l := by
        have : (2 * m:ℕ)=n + l := hl
        rw [show (2 : ℂ) * m=((2 * m:ℕ) : ℂ) by push_cast; ring, this]; push_cast; ring
      have hkl : k + l=m + n := by omega
      rw [e2]
      have hf : ((k !:ℕ) : ℝ) * l ! ≤ (m + n) ! := by
        rw [←hkl]; exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add k l)
      have hf' : ((m + n) ! : ℝ) ≤ 5 ^ (m + n) * (m ! * n !) :=
        (factorial_add_le_two_pow_mul (A:=m) (B:=n)).trans (by gcongr; norm_num)
      calc ‖Gamma (a + k)‖ * ‖Gamma (a' + l)‖ ≤ (C1 * σ ^ k * k !) * (C2 * σ ^ l * l !) :=
            mul_le_mul (h1 k).1 (h2 l).1 (norm_nonneg _) (by positivity)
        _ = C1 * C2 * σ ^ (k + l) * (k ! * l !) := by rw [pow_add]; ring
        _ ≤ C1 * C2 * σ ^ (4 * (m + n)) * (5 ^ (m + n) * (m ! * n !)) := by
            have hs := pow_le_pow_right₀ hσ.le (show k + l≤4 * (m + n) by omega)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs (mul_nonneg hC1 hC2))
              (hf.trans hf') (by positivity) (by positivity)
        _ = _ := by ring
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hn
      have e2 : a' + 2 * (m : ℂ) - n = a'-((j + 1:ℕ) : ℂ) := by rw [hj]; push_cast; ring
      rw [e2]
      exact gamma_mixed_bound_five hσ hC1 hC2 (by omega) (by omega) (h1 k).1 (h2 (j + 1)).2
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hm
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show n≤2 * m by omega)
    have e1 : a + 2 * (n : ℂ) - m = a - ((j + 1:ℕ) : ℂ) := by rw [hj]; push_cast; ring
    have e2 : a' + 2 * (m : ℂ) - n = a' + l := by
      have : (2 * m:ℕ)=n + l := hl
      rw [show (2 : ℂ) * m=((2 * m:ℕ) : ℂ) by push_cast; ring, this]; push_cast; ring
    rw [e1, e2]
    have hh := gamma_mixed_bound_five hσ hC2 hC1 (m:=n) (n:=m) (by omega) (by omega)
      (h2 l).1 (h1 (j + 1)).2
    simpa only [Nat.add_comm, mul_comm, mul_left_comm, mul_assoc] using hh

/-- Horn's series `G3`, DLMF 16.14.6, converges absolutely for `‖x‖ + ‖y‖ < 1/4` when `a`, `a'` are
not
integers. -/
@[dlmf 16.14.E6]
theorem hornG3_summable (a a' : ℂ) (ha : ∀ k : ℤ,a≠k) (ha' : ∀ k : ℤ,a'≠k)
    {x y : ℂ} (hxy : ‖x‖+‖y‖<(1/4:ℝ)) :
    Summable (fun p : ℕ × ℕ => Gamma (a+2*p.2-p.1)*Gamma (a'+2*p.1-p.2)/
      (Gamma a*Gamma a'*(p.1 !*p.2 !))*x^p.1*y^p.2) := by
  have hGa := Complex.Gamma_ne_zero (ne_neg_nat_of_ne_int ha)
  have hGa' := Complex.Gamma_ne_zero (ne_neg_nat_of_ne_int ha')
  set c : ℕ × ℕ → ℂ := fun p => Gamma (a+2*p.2-p.1)*Gamma (a'+2*p.1-p.2)/
      (Gamma a*Gamma a'*(p.1 !*p.2 !)) / 4 ^ (p.1 + p.2) with hc
  have hbound : ∀ σ : ℝ, 1 < σ → ∃ C : ℝ, ∀ q : ℕ × ℕ,
      ‖c q‖ ≤ C * σ ^ (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℝ) := by
    intro σ hσ
    obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 4
    obtain ⟨C, hC0, hC⟩ := exists_norm_Gamma_hornG3_pair_le ha ha' hτ
    have hGn : 0 < ‖Gamma a * Gamma a'‖ := norm_pos_iff.mpr (mul_ne_zero hGa hGa')
    refine ⟨C / ‖Gamma a * Gamma a'‖, fun ⟨m, n⟩ => ?_⟩
    have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
    have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    have hfac : ((m + n) ! : ℝ) = ((m + n).choose m : ℝ) * m ! * n ! := by
      have := Nat.add_choose_mul_factorial_mul_factorial m n
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this.symm
    have hm0 : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hden : 0 < ‖Gamma a * Gamma a' * ((m ! : ℂ) * n !)‖ * ‖(4 : ℂ) ^ (m + n)‖ := by
      have := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hGa hGa') (mul_ne_zero hm0 hn0))
      have h4 : 0 < ‖(4 : ℂ) ^ (m + n)‖ := norm_pos_iff.mpr (pow_ne_zero _ (by norm_num))
      positivity
    simp only [hc]
    rw [norm_div, norm_div, div_div, div_le_iff₀ hden]
    have hτ4 : (τ ^ 4) ^ (m + n) ≤ σ ^ (m + n) := pow_le_pow_left₀ (by positivity) hτσ _
    calc ‖Gamma (a + 2 * n - m) * Gamma (a' + 2 * m - n)‖
        ≤ C * τ ^ (4 * (m + n)) * 4 ^ (m + n) * (m + n) ! := hC m n
      _ = C / ‖Gamma a * Gamma a'‖ * (τ ^ 4) ^ (m + n) * ((m + n).choose m : ℝ) *
          (‖Gamma a * Gamma a' * ((m ! : ℂ) * n !)‖ * ‖(4 : ℂ) ^ (m + n)‖) := by
          rw [hfac, ← pow_mul]
          simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
          field_simp
      _ ≤ C / ‖Gamma a * Gamma a'‖ * σ ^ (m + n) * ((m + n).choose m : ℝ) *
          (‖Gamma a * Gamma a' * ((m ! : ℂ) * n !)‖ * ‖(4 : ℂ) ^ (m + n)‖) := by gcongr
  have hxy4 : ‖4 * x‖ + ‖4 * y‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]; linarith
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_diamond c hbound hxy4
  refine Summable.of_norm_bounded hS fun q => ?_
  have e : Gamma (a+2*q.2-q.1)*Gamma (a'+2*q.1-q.2)/(Gamma a*Gamma a'*(q.1 !*q.2 !))*x^q.1*y^q.2 =
      c q * (4 * x) ^ q.1 * (4 * y) ^ q.2 := by
    simp only [hc, mul_pow, pow_add]
    field_simp
  rw [e, norm_mul, norm_mul, norm_pow, norm_pow]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA.le
  have := norm_nonneg (c q)
  gcongr

/-- The region `‖x‖ + ‖y‖ < 1/4` for Horn's `G3` (DLMF §16.14(ii)) is not maximal: for `a`, `a'` not
integers the series also converges absolutely at some `(x, y)` with `‖x‖ + ‖y‖ ≥ 1/4`. -/
@[dlmf 16.14.ii]
theorem hornG3_nonmaximal_region (a a' : ℂ) (ha : ∀ k : ℤ,a≠k) (ha' : ∀ k : ℤ,a'≠k) :
    ∃ x y : ℂ,(1/4:ℝ)≤‖x‖+‖y‖ ∧
      Summable (fun p : ℕ × ℕ => Gamma (a+2*p.2-p.1)*Gamma (a'+2*p.1-p.2)/
        (Gamma a*Gamma a'*(p.1 !*p.2 !))*x^p.1*y^p.2) := by
  have hGa := Complex.Gamma_ne_zero (ne_neg_nat_of_ne_int ha)
  have hGa' := Complex.Gamma_ne_zero (ne_neg_nat_of_ne_int ha')
  set c : ℕ × ℕ → ℂ := fun p => Gamma (a + 2 * p.2 - p.1) * Gamma (a' + 2 * p.1 - p.2) /
      (Gamma a * Gamma a' * (p.1 ! * p.2 !)) / 5 ^ (p.1 + p.2) with hc
  have hbound : ∀ σ : ℝ, 1 < σ → ∃ C : ℝ, ∀ q : ℕ × ℕ, ‖c q‖ ≤ C * σ ^ (q.1 + q.2) := by
    intro σ hσ
    obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 4
    obtain ⟨C, hC0, hC⟩ := hornG3_gammaPair_bound_five ha ha' hτ
    have hGn : 0<‖Gamma a * Gamma a'‖ := norm_pos_iff.mpr (mul_ne_zero hGa hGa')
    refine ⟨C / ‖Gamma a * Gamma a'‖, fun ⟨m, n⟩ => ?_⟩
    have hm0 : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hden : 0<‖Gamma a * Gamma a' * ((m ! : ℂ) * n !)‖ * ‖(5 : ℂ) ^ (m + n)‖ := by
      have := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hGa hGa') (mul_ne_zero hm0 hn0))
      have h5 : 0<‖(5 : ℂ) ^ (m + n)‖ := norm_pos_iff.mpr (pow_ne_zero _ (by norm_num))
      positivity
    simp only [hc]
    rw [norm_div, norm_div, div_div, div_le_iff₀ hden]
    calc ‖Gamma (a + 2 * n - m) * Gamma (a' + 2 * m - n)‖ ≤
        C * τ ^ (4 * (m + n)) * 5 ^ (m + n) * (m ! * n !) := hC m n
      _ = C / ‖Gamma a * Gamma a'‖ * (τ ^ 4) ^ (m + n) *
          (‖Gamma a * Gamma a' * ((m ! : ℂ) * n !)‖ * ‖(5 : ℂ) ^ (m + n)‖) := by
            rw [←pow_mul]
            simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
            field_simp
      _ ≤ C / ‖Gamma a * Gamma a'‖ * σ ^ (m + n) *
          (‖Gamma a * Gamma a' * ((m ! : ℂ) * n !)‖ * ‖(5 : ℂ) ^ (m + n)‖) := by
            gcongr
  let x : ℂ := 1 / 8
  have hx : ‖5 * x‖<1 := by norm_num [x, norm_div]
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_bidisc c hbound hx hx
  refine ⟨x, x, by norm_num [x, norm_div], Summable.of_norm_bounded hS fun q => ?_⟩
  have e : Gamma (a + 2 * q.2 - q.1) * Gamma (a' + 2 * q.1 - q.2) /
      (Gamma a * Gamma a' * (q.1 ! * q.2 !)) * x ^ q.1 * x ^ q.2 =
      c q * (5 * x) ^ q.1 * (5 * x) ^ q.2 := by
    simp only [hc, mul_pow, pow_add]
    field_simp
  rw [e, norm_mul, norm_mul, norm_pow, norm_pow]
  have hA0 : 0≤A := (norm_nonneg _).trans hA.le
  gcongr

/-- Germ agreement of two functions analytic at a point of `ℂ × ℂ` is locally constant.
Adapted from TauCeti's one-variable `eventually_eventuallyEq_iff_of_analyticAt`. -/
private lemma eventually_eventuallyEq_iff_of_analyticAt_prod {F G : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z) :
    ∀ᶠ w in 𝓝 z, ((F =ᶠ[𝓝 w] G) ↔ (F =ᶠ[𝓝 z] G)) := by
  obtain ⟨r₁, hr₁, hF'⟩ := hF.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hG'⟩ := hG.exists_ball_analyticOnNhd
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hFr : AnalyticOnNhd ℂ F (Metric.ball z (min r₁ r₂)) :=
    hF'.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hGr : AnalyticOnNhd ℂ G (Metric.ball z (min r₁ r₂)) :=
    hG'.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hz : z ∈ Metric.ball z (min r₁ r₂) := Metric.mem_ball_self hr
  have key : ∀ {u v : ℂ × ℂ}, u ∈ Metric.ball z (min r₁ r₂) → v ∈ Metric.ball z (min r₁ r₂) →
      F =ᶠ[𝓝 u] G → F =ᶠ[𝓝 v] G := fun hu hv h =>
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hv)
      (hFr.eqOn_of_preconnected_of_eventuallyEq hGr (convex_ball z _).isPreconnected hu h)
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact ⟨fun h => key hw hz h, fun h => key hz hw h⟩

/-- Uniqueness of analytic continuation of Appell functions along a path (DLMF §16.16): two
continuations along the same path that agree near the starting point agree near the end point. -/
@[dlmf 16.16]
theorem appell_continuation_unique {F G : ℝ→(ℂ × ℂ→ℂ)} {γ : ℝ→ℂ × ℂ}
    (hF : IsAppellContinuation F γ) (hG : IsAppellContinuation G γ)
    (h0 : F 0=ᶠ[𝓝 (γ 0)] G 0) : F 1=ᶠ[𝓝 (γ 1)] G 1 := by
  -- Adapted from TauCeti `IsAnalyticContinuationAlong.eventuallyEq`.
  have hloc : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝[Icc 0 1] t,
      ((F u =ᶠ[𝓝 (γ u)] G u) ↔ (F t =ᶠ[𝓝 (γ t)] G t)) := by
    intro t ht
    have hball := eventually_eventuallyEq_iff_of_analyticAt_prod (hF.analyticAt t ht)
        (hG.analyticAt t ht)
    filter_upwards [(hF.continuousOn t ht).eventually hball, hF.locallyEq t ht,
      hG.locallyEq t ht] with u hiff hfu hgu
    exact ⟨fun h => hiff.mp (hfu.symm.trans (h.trans hgu)),
      fun h => hfu.trans ((hiff.mpr h).trans hgu.symm)⟩
  exact (isPreconnected_Icc.apply_eq_of_eventually_eq
    (f := fun t => F t =ᶠ[𝓝 (γ t)] G t)
    (fun _ ht => ((hloc _ ht).mono fun _ h => propext h))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)) ▸ h0

end DLMF.Hypergeometric
end
