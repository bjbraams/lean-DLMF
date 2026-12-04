/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ContinuedFraction.Convergence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotonicity and bracketing for positive generalized continued fractions

Temme, *Special Functions* (1996), §13.5, pp. 347–348.
`ofFun h a b` uses zero-based partial numerators and denominators after the head `h`.
Positivity gives two one-sided limits, which are not asserted to be equal.
The continuant recurrence and determinant formula are reused from
`DLMFMathlib.Analysis.ContinuedFraction.Convergence`.
-/

public noncomputable section
open Filter
open scoped Topology
namespace GenContFract

/-- Consecutive convergents of a positive continued fraction differ by
`(-1)^m ∏_{k ≤ m} a_k / (B_m B_{m+1})`. -/
theorem ofFun_convs_succ_sub_of_pos (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (m : ℕ) :
    (ofFun h a b).convs (m + 1) - (ofFun h a b).convs m =
      (-1) ^ m * (∏ k ∈ Finset.range (m + 1), a k) /
        ((ofFun h a b).dens m * (ofFun h a b).dens (m + 1)) := by
  have h0 := (ofFun_dens_pos (h := h) ha hb m).ne'
  have h1 := (ofFun_dens_pos (h := h) ha hb (m + 1)).ne'
  rw [conv_eq_num_div_den, conv_eq_num_div_den, ← ofFun_determinant]
  field_simp

/-- Convergents two steps apart of a positive continued fraction differ by
`(-1)^m b_{m+1} ∏_{k ≤ m} a_k / (B_m B_{m+2})`. -/
theorem ofFun_convs_add_two_sub_of_pos (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (m : ℕ) :
    (ofFun h a b).convs (m + 2) - (ofFun h a b).convs m =
      (-1) ^ m * b (m + 1) * (∏ k ∈ Finset.range (m + 1), a k) /
        ((ofFun h a b).dens m * (ofFun h a b).dens (m + 2)) := by
  have h0 := (ofFun_dens_pos (h := h) ha hb m).ne'
  have h2 := (ofFun_dens_pos (h := h) ha hb (m + 2)).ne'
  have hdet := ofFun_determinant h a b m
  rw [conv_eq_num_div_den, conv_eq_num_div_den]
  field_simp
  rw [ofFun_nums_add_two, ofFun_dens_add_two]
  linear_combination b (m + 1) * hdet

/-- The sign of the two-step difference: positive at even indices. -/
theorem ofFun_convs_lt_add_two_of_even (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (n : ℕ) :
    (ofFun h a b).convs (2 * n) < (ofFun h a b).convs (2 * n + 2) := by
  have hd := ofFun_convs_add_two_sub_of_pos h ha hb (2 * n)
  have hP : 0 < ∏ k ∈ Finset.range (2 * n + 1), a k := Finset.prod_pos fun k _ => ha k
  have hpos : 0 < (-1) ^ (2 * n) * b (2 * n + 1) * (∏ k ∈ Finset.range (2 * n + 1), a k) /
      ((ofFun h a b).dens (2 * n) * (ofFun h a b).dens (2 * n + 2)) := by
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
    exact div_pos (mul_pos (hb _) hP)
      (mul_pos (ofFun_dens_pos ha hb _) (ofFun_dens_pos ha hb _))
  linarith

/-- The sign of the two-step difference: negative at odd indices. -/
theorem ofFun_convs_add_two_lt_of_odd (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (n : ℕ) :
    (ofFun h a b).convs (2 * n + 1 + 2) < (ofFun h a b).convs (2 * n + 1) := by
  have hd := ofFun_convs_add_two_sub_of_pos h ha hb (2 * n + 1)
  have hP : 0 < ∏ k ∈ Finset.range (2 * n + 1 + 1), a k := Finset.prod_pos fun k _ => ha k
  have hpos : 0 < b (2 * n + 1 + 1) * (∏ k ∈ Finset.range (2 * n + 1 + 1), a k) /
      ((ofFun h a b).dens (2 * n + 1) * (ofFun h a b).dens (2 * n + 1 + 2)) :=
    div_pos (mul_pos (hb _) hP) (mul_pos (ofFun_dens_pos ha hb _) (ofFun_dens_pos ha hb _))
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_mul, neg_div] at hd
  linarith

/-- Each even convergent lies strictly below the following odd convergent. -/
theorem ofFun_convs_even_lt_succ (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (n : ℕ) :
    (ofFun h a b).convs (2 * n) < (ofFun h a b).convs (2 * n + 1) := by
  have hd := ofFun_convs_succ_sub_of_pos h ha hb (2 * n)
  have hpos : 0 < (-1) ^ (2 * n) * (∏ k ∈ Finset.range (2 * n + 1), a k) /
      ((ofFun h a b).dens (2 * n) * (ofFun h a b).dens (2 * n + 1)) := by
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
    exact div_pos (Finset.prod_pos fun k _ => ha k)
      (mul_pos (ofFun_dens_pos ha hb _) (ofFun_dens_pos ha hb _))
  linarith

/-- Even convergents increase strictly, Temme §13.5. -/
theorem strictMono_ofFun_convs_even (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) :
    StrictMono (fun n : ℕ => (ofFun h a b).convs (2 * n)) :=
  strictMono_nat_of_lt_succ fun n => by
    simpa [mul_add] using ofFun_convs_lt_add_two_of_even h ha hb n

/-- Odd convergents decrease strictly, Temme §13.5. -/
theorem strictAnti_ofFun_convs_odd (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) :
    StrictAnti (fun n : ℕ => (ofFun h a b).convs (2 * n + 1)) :=
  strictAnti_nat_of_succ_lt fun n => by
    have := ofFun_convs_add_two_lt_of_odd h ha hb n
    rwa [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring] at this

/-- Every even convergent precedes every odd convergent,
Temme §13.5. -/
theorem ofFun_convs_even_lt_odd (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (m n : ℕ) :
    (ofFun h a b).convs (2 * m) < (ofFun h a b).convs (2 * n + 1) := by
  calc (ofFun h a b).convs (2 * m) ≤ (ofFun h a b).convs (2 * max m n) :=
        (strictMono_ofFun_convs_even h ha hb).monotone (le_max_left m n)
    _ < (ofFun h a b).convs (2 * max m n + 1) := ofFun_convs_even_lt_succ h ha hb _
    _ ≤ (ofFun h a b).convs (2 * n + 1) :=
        (strictAnti_ofFun_convs_odd h ha hb).antitone (le_max_right m n)

/-- The even and odd subsequences have ordered limits, which need not coincide,
Temme §13.5. -/
theorem exists_tendsto_ofFun_convs_even_odd (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) :
    ∃ L U : ℝ, L ≤ U ∧
      Tendsto (fun n : ℕ => (ofFun h a b).convs (2 * n)) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (ofFun h a b).convs (2 * n + 1)) atTop (𝓝 U) := by
  have hmono := (strictMono_ofFun_convs_even h ha hb).monotone
  have hanti := (strictAnti_ofFun_convs_odd h ha hb).antitone
  have hbddA : BddAbove (Set.range fun n : ℕ => (ofFun h a b).convs (2 * n)) :=
    ⟨(ofFun h a b).convs (2 * 0 + 1), by
      rintro _ ⟨m, rfl⟩
      exact (ofFun_convs_even_lt_odd h ha hb m 0).le⟩
  have hbddB : BddBelow (Set.range fun n : ℕ => (ofFun h a b).convs (2 * n + 1)) :=
    ⟨(ofFun h a b).convs (2 * 0), by
      rintro _ ⟨m, rfl⟩
      exact (ofFun_convs_even_lt_odd h ha hb 0 m).le⟩
  have hL := tendsto_atTop_ciSup hmono hbddA
  have hU := tendsto_atTop_ciInf hanti hbddB
  refine ⟨_, _, ?_, hL, hU⟩
  exact le_of_tendsto_of_tendsto' hL hU fun n => (ofFun_convs_even_lt_odd h ha hb n n).le

/-- A common limit is bracketed with error at most the neighboring convergent gap,
Temme §13.5. Convergence is an explicit hypothesis. -/
theorem abs_sub_ofFun_convs_le_gap (h : ℝ) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) {v : ℝ}
    (hv : Tendsto (ofFun h a b).convs atTop (𝓝 v)) (n : ℕ) :
    (ofFun h a b).convs (2 * n) ≤ v ∧ v ≤ (ofFun h a b).convs (2 * n + 1) ∧
      |v - (ofFun h a b).convs (2 * n)| ≤
        (ofFun h a b).convs (2 * n + 1) - (ofFun h a b).convs (2 * n) ∧
      |v - (ofFun h a b).convs (2 * n + 1)| ≤
        (ofFun h a b).convs (2 * n + 1) - (ofFun h a b).convs (2 * n) := by
  have hev : Tendsto (fun n : ℕ => (ofFun h a b).convs (2 * n)) atTop (𝓝 v) :=
    hv.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have hod : Tendsto (fun n : ℕ => (ofFun h a b).convs (2 * n + 1)) atTop (𝓝 v) :=
    hv.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have h1 : (ofFun h a b).convs (2 * n) ≤ v :=
    (strictMono_ofFun_convs_even h ha hb).monotone.ge_of_tendsto hev n
  have h2 : v ≤ (ofFun h a b).convs (2 * n + 1) :=
    (strictAnti_ofFun_convs_odd h ha hb).antitone.le_of_tendsto hod n
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith)]
    linarith

end GenContFract
