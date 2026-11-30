/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuants, fundamental pairs and minimal solutions of second-order recurrences

Continuants, Poincaré–Perron fundamental pairs, minimal solutions and summable coefficient
defects for the recurrence `x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n`, from
Kristensson, *Second Order Differential Equations*, Appendix B, with the contraction and tail
estimates they use.

## Main definitions

* `continuantMatrix`, `continuant`: the tridiagonal continuant matrix and its determinant, the
  continuant of order `n` (Kristensson, Lemma B.1).

## Main results

* `existsUnique_solution`: initial values uniquely determine a solution of the recurrence.
* `continuant_add_two`, `eq_continuant_mul_initial`: the continuant recurrence and the
  determinant form of a solution (Kristensson, Lemma B.1).
* `exists_fundamental_pair`: a fundamental pair for distinct characteristic root moduli
  (Kristensson, Theorem B.1).
* `tendsto_continuant_ratio_iff_minimal`: convergence of the tail continued fraction is
  equivalent to existence of a minimal solution (Kristensson, Theorem B.3, corrected).
* `exists_limit_of_summable_defect`: summably small coefficient defects give a finite limit
  with an explicit decay order for the error (Kristensson, Lemma B.3).
-/

public section

open Filter
open scoped Topology BigOperators Real Asymptotics

noncomputable section

namespace Asymptotics
/-- Polynomial forcing retains its decay order under an eventual fixed contraction. -/
theorem isBigO_rpow_neg_of_eventually_norm_succ_le
    {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {r K p : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hrec : ∀ᶠ n : ℕ in atTop, ‖u (n + 1)‖ ≤ r * ‖u n‖ + K / (n : ℝ) ^ p) :
    u =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-p)) := by
  let q := (r + 1) / 2
  have hq : r < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq0 : 0 ≤ q := hr.trans hq.le
  have hb : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hp : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) ^ p) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hb.rpow_const (p := p) (Or.inl one_ne_zero)
  have hlim : Tendsto (fun n : ℕ => r * (1 + (n : ℝ)⁻¹) ^ p) atTop (𝓝 r) := by
    simpa only [mul_one] using hp.const_mul r
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((hrec.and (hlim.eventually_lt_const hq)).and
      (hp.eventually_lt_const (by norm_num : (1 : ℝ) < 2))).and (eventually_ge_atTop 1))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (hN N le_rfl).2
  let C := max ((N : ℝ) ^ p * ‖u N‖) (2 * K / (1 - q))
  have hforce : q * C + 2 * K ≤ C := by
    have ht := le_max_right ((N : ℝ) ^ p * ‖u N‖) (2 * K / (1 - q))
    have hh := (div_le_iff₀ (by linarith : 0 < 1 - q)).mp ht
    dsimp only [C]
    nlinarith
  have hbound : ∀ n : ℕ, N ≤ n → (n : ℝ) ^ p * ‖u n‖ ≤ C := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      obtain ⟨⟨⟨hstep, hmult⟩, hpow⟩, hn1⟩ := hN n hn
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hnpos : 0 < (n : ℝ) := by linarith
      have hscale : (n + 1 : ℝ) ^ p = (n : ℝ) ^ p * (1 + (n : ℝ)⁻¹) ^ p := by
        rw [← Real.mul_rpow hnpos.le (by positivity)]
        congr 1
        field_simp
      calc
        ((n + 1 : ℕ) : ℝ) ^ p * ‖u (n + 1)‖ ≤
            (n + 1 : ℝ) ^ p * (r * ‖u n‖ + K / (n : ℝ) ^ p) := by
              simpa only [Nat.cast_add, Nat.cast_one] using
                mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (by positivity) p)
        _ = r * (1 + (n : ℝ)⁻¹) ^ p * ((n : ℝ) ^ p * ‖u n‖) +
            K * (1 + (n : ℝ)⁻¹) ^ p := by
          rw [hscale]
          field_simp [(Real.rpow_pos_of_pos hnpos p).ne']
        _ ≤ q * C + 2 * K := by
          have h₁ := mul_le_mul hmult.le ih
            (by positivity : 0 ≤ (n : ℝ) ^ p * ‖u n‖) hq0
          have h₂ := mul_le_mul_of_nonneg_left hpow.le hK
          linarith
        _ ≤ C := hforce
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnpos : 0 < (n : ℝ) := hNpos.trans_le (by exact_mod_cast hn)
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hnpos _), Real.rpow_neg hnpos.le,
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hnpos p)]
  simpa only [mul_comm] using hbound n hn

/-- A fixed contraction with forcing of order `1/n` gives the same order for its solution. -/
theorem isBigO_inv_natCast_of_eventually_norm_succ_le
    {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {r K : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hrec : ∀ᶠ n : ℕ in atTop, ‖u (n + 1)‖ ≤ r * ‖u n‖ + K / n) :
    u =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  apply Asymptotics.isBigO_rpow_neg_of_eventually_norm_succ_le
    (p := 1) hr hr1 hK ?_ |>.congr_right ?_
  · simpa only [Real.rpow_one] using hrec
  · intro n
    simp only [Real.rpow_neg_one]

/-- Cancelling the linear and quadratic coefficients leaves a continuous cubic remainder. -/
theorem exists_continuous_quadratic_normalization_remainder
    {K : Type*} [NormedField K]
    (β₀ β₁ β₂ γ₀ γ₁ γ₂ c₁ c₂ : K)
    (h₁ : (β₀ + 2 * γ₀) * c₁ + β₁ + γ₁ = 0)
    (h₂ : (β₀ + 2 * γ₀) * c₂ + β₂ + γ₂ +
      c₁ * (β₁ + 2 * γ₁ - β₀ - γ₀) + γ₀ * c₁ ^ 2 = 0) :
    let F := fun t : K => 1 + c₁ * t + c₂ * t ^ 2
    ∃ H : K → K, ContinuousAt H 0 ∧ ∀ t : K, 1 + t ≠ 0 →
      (β₀ + β₁ * t + β₂ * t ^ 2) * F (t / (1 + t)) +
        (γ₀ + γ₁ * t + γ₂ * t ^ 2) * F (t / (1 + t)) * F t - (β₀ + γ₀) =
          t ^ 3 * H t := by
  intro F
  let d₁ := β₁ + γ₁ + γ₀ * c₁
  let d₂ := β₂ + γ₂ + γ₁ * c₁ + γ₀ * c₂
  let d₃ := γ₂ * c₁ + γ₁ * c₂
  let d₄ := γ₂ * c₂
  let e₁ := 2 + c₁
  let e₂ := 1 + c₁ + c₂
  let p : Polynomial K := Polynomial.C (d₃ + d₂ * e₁ + d₁ * e₂) +
    Polynomial.C (d₄ + d₃ * e₁ + d₂ * e₂) * Polynomial.X +
      Polynomial.C (d₄ * e₁ + d₃ * e₂) * Polynomial.X ^ 2 +
        Polynomial.C (d₄ * e₂) * Polynomial.X ^ 3
  refine ⟨fun t => p.eval t / (1 + t) ^ 2, ?_, ?_⟩
  · exact p.continuousAt.div
      (((continuous_const.add continuous_id).pow 2).continuousAt) (by norm_num)
  · intro t ht
    simp only [F, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [d₁, d₂, d₃, d₄, e₁, e₂]
    field_simp [ht]
    linear_combination (t + 2 * t ^ 2) * h₁ + t ^ 2 * h₂

end Asymptotics

namespace Real

/-- The tail of a convergent power series has its expected algebraic bound. -/
theorem tsum_nat_add_rpow_neg_le {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, (((n + k : ℕ) : ℝ)) ^ (-p)) ≤
      (1 + (p - 1)⁻¹) * (n : ℝ) ^ (1 - p) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : Summable (fun k : ℕ => (((n + k : ℕ) : ℝ)) ^ (-p)) :=
    (summable_nat_rpow.mpr (by linarith : -p < -1)).comp_injective
      (add_right_injective n)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Ici (n : ℝ)) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (hnpos.trans_le hx) hxy (by linarith)
  have hint := hanti.tsum_comp_add_le_integral n
    (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hnpos)
    (fun t ht => rpow_nonneg (hnpos.trans ht).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) hnpos] at hint
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.add_zero]
  have hseries : (∑' k : ℕ, (((n + (k + 1) : ℕ) : ℝ)) ^ (-p)) ≤
      (n : ℝ) ^ (1 - p) / (p - 1) := by
    convert hint using 1
    · congr 1
      funext k
      congr 2
      omega
    · rw [show -p + 1 = 1 - p by ring]
      rw [show 1 - p = -(p - 1) by ring]
      simp only [div_neg, neg_div, neg_neg]
  have hpow : (n : ℝ) ^ (-p) ≤ (n : ℝ) ^ (1 - p) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  calc
    _ ≤ (n : ℝ) ^ (1 - p) + (n : ℝ) ^ (1 - p) / (p - 1) := add_le_add hpow hseries
    _ = _ := by ring

end Real

namespace Complex.SecondOrderRecurrence

/-- Kristensson, Appendix B, p. 179, and Temme, §13.2: arbitrary initial values
uniquely determine a variable-coefficient second-order recurrence solution. -/
theorem existsUnique_solution (A B : ℕ → ℂ) (x₀ x₁ : ℂ) :
    ∃! x : ℕ → ℂ, x 0 = x₀ ∧ x 1 = x₁ ∧
      ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n := by
  let s : ℕ → ℂ × ℂ := fun n =>
    Nat.rec (x₀, x₁) (fun n v => (v.2, A (n + 1) * v.2 + B (n + 1) * v.1)) n
  refine ⟨fun n => (s n).1, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  intro y hy
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact hy.1
  | one => exact hy.2.1
  | more n ih ih' => rw [hy.2.2 n, ih, ih']

/-- Kristensson, Appendix B, Lemma B.1: the tridiagonal continuant matrix with diagonal
`A 0, …, A (n - 1)`, superdiagonal `-1`, and subdiagonal `B 1, …, B (n - 1)`. -/
@[expose] def continuantMatrix (A B : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then A i else if j.val = i.val + 1 then -1
    else if i.val = j.val + 1 then B i else 0

/-- The entries of Kristensson's continuant matrix, Appendix B, Lemma B.1. -/
theorem continuantMatrix_apply (A B : ℕ → ℂ) (n : ℕ) (i j : Fin n) :
    continuantMatrix A B n i j =
      if i = j then A i else if j.val = i.val + 1 then -1
        else if i.val = j.val + 1 then B i else 0 := rfl

/-- Kristensson, Appendix B, Lemma B.1: the continuant of order `n`, including `D₀ = 1`. -/
@[expose] def continuant (A B : ℕ → ℂ) (n : ℕ) : ℂ := (continuantMatrix A B n).det

/-- The determinant defining the continuant, Kristensson, Appendix B, Lemma B.1. -/
theorem continuant_def (A B : ℕ → ℂ) (n : ℕ) :
    continuant A B n = (continuantMatrix A B n).det := rfl

/-- The empty continuant is one, Kristensson, Appendix B, Lemma B.1. -/
@[simp] theorem continuant_zero (A B : ℕ → ℂ) : continuant A B 0 = 1 := by
  simp [continuant]

/-- The first continuant is `A₀`, Kristensson, Appendix B, Lemma B.1. -/
@[simp] theorem continuant_one (A B : ℕ → ℂ) : continuant A B 1 = A 0 := by
  simp [continuant, continuantMatrix]

/-- The continuant recurrence, Kristensson, Appendix B, Lemma B.1, pp. 179–181. -/
theorem continuant_add_two (A B : ℕ → ℂ) (n : ℕ) :
    continuant A B (n + 2) =
      A (n + 1) * continuant A B (n + 1) + B (n + 1) * continuant A B n := by
  -- Adapted from Mathlib's `CartanMatrix.extendPath_det` and its minor expansion.
  have htail (k : ℕ) :
      (continuantMatrix A B (k + 1)).submatrix Fin.castSucc Fin.castSucc =
        continuantMatrix A B k := by
    ext i j
    simp only [Matrix.submatrix_apply, continuantMatrix, Fin.castSucc_inj, Fin.val_castSucc]
  let M := (continuantMatrix A B (n + 2)).submatrix Fin.castSucc
    (Fin.succAbove (Fin.castSucc (Fin.last n)))
  have hlast : M (Fin.last n) (Fin.last n) = -1 := by
    simp [M, continuantMatrix]
  have hzero (i : Fin n) : M i.castSucc (Fin.last n) = 0 := by
    simp only [M, Matrix.submatrix_apply, Fin.succAbove_castSucc_self,
      continuantMatrix, Fin.val_castSucc, Fin.val_last, Fin.val_succ]
    split_ifs <;> grind
  have hminor : M.submatrix Fin.castSucc Fin.castSucc = continuantMatrix A B n := by
    ext i j
    simp [M, Matrix.submatrix_apply, Fin.castSucc_succAbove_castSucc, continuantMatrix]
  have hdet : M.det = -continuant A B n := by
    simp [Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_castSucc,
      hlast, hzero, hminor, continuant]
  rw [continuant_def, Matrix.det_succ_row _ (Fin.last (n + 1)), Fin.sum_univ_castSucc]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · simp only [Fin.val_last, Fin.val_castSucc, Fin.succAbove_last,
      htail, ← continuant_def]
    have hdiag : continuantMatrix A B (n + 2) (Fin.last (n + 1))
        (Fin.last (n + 1)) = A (n + 1) := by simp [continuantMatrix]
    have hsub : continuantMatrix A B (n + 2) (Fin.last (n + 1))
        (Fin.last n).castSucc = B (n + 1) := by
      simp only [continuantMatrix, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> grind
    rw [hdiag, hsub, hdet, Odd.neg_one_pow ⟨n, by omega⟩,
      Even.neg_one_pow ⟨n + 1, by omega⟩]
    ring
  · intro j _ hj
    have hz : continuantMatrix A B (n + 2) (Fin.last (n + 1)) j.castSucc = 0 := by
      simp only [continuantMatrix, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> grind
    rw [hz]
    ring

/-- The determinant solution with normalized initial ratio, Kristensson, Appendix B,
Lemma B.1. The statement does not divide by the possibly zero initial value. -/
theorem eq_continuant_mul_initial {A B x : ℕ → ℂ}
    (hrec : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (hinit : x 1 = A 0 * x 0) (n : ℕ) : x n = continuant A B n * x 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [continuant_zero, one_mul]
  | one => simpa only [continuant_one] using hinit
  | more n ih ih' =>
    rw [hrec, ih, ih', continuant_add_two]
    ring

/-- Kristensson, Appendix B, Lemma B.2: dividing by the product of the leading
coefficients makes the first recurrence coefficient one. -/
theorem div_prod_recurrence {A B x : ℕ → ℂ}
    (hA : ∀ n, A n ≠ 0)
    (hrec : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (n : ℕ) :
    x (n + 2) / (∏ j ∈ Finset.range (n + 2), A j) =
      x (n + 1) / (∏ j ∈ Finset.range (n + 1), A j) +
        B (n + 1) / (A (n + 1) * A n) *
          (x n / (∏ j ∈ Finset.range n, A j)) := by
  have hp : (∏ j ∈ Finset.range n, A j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hA j)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, hrec]
  field_simp [hp, hA n, hA (n + 1)]

/-- Kristensson, Appendix B, Theorem B.1: a fundamental pair for distinct characteristic
root moduli. No extra initial-ratio constraint is imposed on these two solutions. -/
theorem exists_fundamental_pair {A B : ℕ → ℂ} {a b r₁ r₂ : ℂ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hBne : ∀ n, B (n + 1) ≠ 0)
    (hsum : r₁ + r₂ = a) (hprod : r₁ * r₂ = -b) (hmod : ‖r₁‖ < ‖r₂‖) :
    ∃ m d : ℕ → ℂ,
      (∀ n, m (n + 2) = A (n + 1) * m (n + 1) + B (n + 1) * m n) ∧
      (∀ n, d (n + 2) = A (n + 1) * d (n + 1) + B (n + 1) * d n) ∧
      m 0 * d 1 - m 1 * d 0 ≠ 0 ∧
      (∀ᶠ n in atTop, m n ≠ 0 ∧ d n ≠ 0) ∧
      Tendsto (fun n => m (n + 1) / m n) atTop (𝓝 r₁) ∧
      Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 r₂) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => -A (n + 1)) atTop (𝓝 (-(r₁ + r₂))) := by
    simpa only [Function.comp_def, hsum] using (hA.comp (tendsto_add_atTop_nat 1)).neg
  have hb : Tendsto (fun n : ℕ => -B (n + 1)) atTop (𝓝 (r₁ * r₂)) := by
    simpa only [Function.comp_def, hprod] using (hB.comp (tendsto_add_atTop_nat 1)).neg
  obtain ⟨m, d, hm, hd, hind, hne, hmrat, hdrat, hmd⟩ :=
    exists_fundamental_pair_of_recurrence hmod ha hb (fun n => neg_ne_zero.mpr (hBne n))
  exact ⟨m, d, fun n => by linear_combination hm n, fun n => by linear_combination hd n,
    hind, hne, hmrat, hdrat, hmd⟩

/-- Kristensson, Appendix B, Theorem B.2: any solution is a unique linear combination
of a pair with nonzero initial Casoratian. -/
theorem existsUnique_linear_combination {A B m d x : ℕ → ℂ}
    (hm : ∀ n, m (n + 2) = A (n + 1) * m (n + 1) + B (n + 1) * m n)
    (hd : ∀ n, d (n + 2) = A (n + 1) * d (n + 1) + B (n + 1) * d n)
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (hind : m 0 * d 1 - m 1 * d 0 ≠ 0) :
    ∃! c : ℂ × ℂ, ∀ n, x n = c.1 * d n + c.2 * m n := by
  let D := m 0 * d 1 - m 1 * d 0
  let a := (m 0 * x 1 - m 1 * x 0) / D
  let b := (x 0 * d 1 - x 1 * d 0) / D
  have hD : D ≠ 0 := hind
  refine ⟨(a, b), ?_, ?_⟩
  · intro n
    induction n using Nat.twoStepInduction with
    | zero => dsimp [a, b]; field_simp [hD]; ring
    | one => dsimp [a, b]; field_simp [hD]; ring
    | more n ih ih' => rw [hx, hd, hm, ih, ih']; ring
  · intro c hc
    apply Prod.ext
    · apply (eq_div_iff hD).2
      dsimp [D]
      linear_combination m 1 * hc 0 - m 0 * hc 1
    · apply (eq_div_iff hD).2
      dsimp [D]
      linear_combination d 0 * hc 1 - d 1 * hc 0

/-- Kristensson, Appendix B, Theorem B.2: nonzero dominant contamination determines
the ratio limit. The hypothesis `m/d → 0` explicitly expresses minimality. -/
theorem tendsto_ratio_linear_combination {m d : ℕ → ℂ} {r : ℂ}
    (hd : ∀ᶠ n in atTop, d n ≠ 0)
    (hminimal : Tendsto (fun n => m n / d n) atTop (𝓝 0))
    (hratio : Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 r))
    {α β : ℂ} (hα : α ≠ 0) :
    Tendsto (fun n => (α * d (n + 1) + β * m (n + 1)) /
      (α * d n + β * m n)) atTop (𝓝 r) := by
  have hshift := hminimal.comp (tendsto_add_atTop_nat 1)
  have hfactor : Tendsto (fun n => α + β * (m n / d n)) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hminimal)
  have hfactorShift :
      Tendsto (fun n => α + β * (m (n + 1) / d (n + 1))) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hshift)
  have hlim := hratio.mul (hfactorShift.div hfactor hα)
  simp only [div_self hα, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [hd, (tendsto_add_atTop_nat 1).eventually hd,
    hfactor.eventually_ne hα] with n hn hn' hf
  have hden : α * d n + β * m n ≠ 0 := by
    intro hz
    apply hf
    field_simp [hn]
    simpa only [mul_zero] using hz
  dsimp only [Pi.div_apply]
  field_simp [hn, hn', hden, hf]

set_option linter.unusedVariables.analyzeTactics true in
/-- Kristensson, Appendix B, Theorem B.3, corrected: convergence of the tail
continued fraction is equivalent to existence of a minimal solution with nonzero initial
value. Continuants retain intermediate infinite fractions; eventual nonzero denominators
are included to express a finite limit without totalization artifacts. -/
theorem tendsto_continuant_ratio_iff_minimal {A B : ℕ → ℂ} (L : ℂ) :
    ((∀ᶠ N in atTop,
        continuant (fun j => A (j + 1)) (fun j => B (j + 1)) (N + 1) ≠ 0) ∧
      Tendsto (fun N => B 1 * continuant (fun j => A (j + 2))
        (fun j => B (j + 2)) N /
          continuant (fun j => A (j + 1)) (fun j => B (j + 1)) (N + 1))
        atTop (𝓝 L)) ↔
    ∃ m d : ℕ → ℂ,
      (∀ n, m (n + 2) = A (n + 1) * m (n + 1) + B (n + 1) * m n) ∧
      (∀ n, d (n + 2) = A (n + 1) * d (n + 1) + B (n + 1) * d n) ∧
      m 0 ≠ 0 ∧ m 0 * d 1 - m 1 * d 0 ≠ 0 ∧
      (∀ᶠ n in atTop, d n ≠ 0) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) ∧ L = -m 1 / m 0 := by
  obtain ⟨u, ⟨hu₀, hu₁, hu⟩, _⟩ := existsUnique_solution A B 0 1
  obtain ⟨v, ⟨hv₀, hv₁, hv⟩, _⟩ := existsUnique_solution A B 1 0
  have hU (n : ℕ) :
      u (n + 2) = continuant (fun j => A (j + 1)) (fun j => B (j + 1)) (n + 1) := by
    let w : ℕ → ℂ := fun j => u (j + 1)
    have hw (j : ℕ) : w (j + 2) =
        A (j + 1 + 1) * w (j + 1) + B (j + 1 + 1) * w j := by
      simpa only [w, Nat.add_assoc] using hu (j + 1)
    have hw₁ : w 1 = A (0 + 1) * w 0 := by
      simpa only [w, Nat.zero_add, hu₀, mul_zero, add_zero] using hu 0
    have h := eq_continuant_mul_initial (A := fun j => A (j + 1))
      (B := fun j => B (j + 1)) (x := w) hw hw₁ (n + 1)
    simpa only [w, Nat.zero_add, hu₁, mul_one] using h
  have hV (n : ℕ) : v (n + 2) = B 1 * continuant
      (fun j => A (j + 2)) (fun j => B (j + 2)) n := by
    let w : ℕ → ℂ := fun j => v (j + 2)
    have hw (j : ℕ) : w (j + 2) = A (j + 1 + 2) * w (j + 1) +
        B (j + 1 + 2) * w j := by
      simpa only [w, Nat.add_assoc] using hv (j + 2)
    have hv₂ : v 2 = B 1 := by simpa only [hv₁, hv₀, mul_zero, zero_add, mul_one] using hv 0
    have hw₁ : w 1 = A (0 + 2) * w 0 := by
      simpa only [w, Nat.zero_add, hv₁, mul_zero, add_zero] using hv 1
    have h := eq_continuant_mul_initial (A := fun j => A (j + 2))
      (B := fun j => B (j + 2)) (x := w) hw hw₁ n
    simpa only [w, Nat.zero_add, hv₂, mul_comm (B 1)] using h
  simp_rw [← hU, ← hV]
  have hshift_nonzero (w : ℕ → ℂ) :
      (∀ᶠ n in atTop, w (n + 2) ≠ 0) ↔ ∀ᶠ n in atTop, w n ≠ 0 := by
    constructor
    · intro h
      obtain ⟨N, hN⟩ := eventually_atTop.mp h
      refine eventually_atTop.mpr ⟨N + 2, fun n hn => ?_⟩
      simpa only [Nat.sub_add_cancel (show 2 ≤ n by omega)] using hN (n - 2) (by omega)
    · exact fun h => (tendsto_add_atTop_nat 2).eventually h
  rw [hshift_nonzero u]
  rw [show (Tendsto (fun N => v (N + 2) / u (N + 2)) atTop (𝓝 L)) ↔
      Tendsto (fun N => v N / u N) atTop (𝓝 L) from
        tendsto_add_atTop_iff_nat (f := fun n => v n / u n) 2]
  constructor
  · rintro ⟨hu_ne, hlim⟩
    let m : ℕ → ℂ := fun n => v n - L * u n
    have hm (n : ℕ) : m (n + 2) = A (n + 1) * m (n + 1) + B (n + 1) * m n := by
      simp only [m, hu n, hv n]
      ring
    have hm₀ : m 0 = 1 := by simp only [m, hu₀, hv₀, mul_zero, sub_zero]
    have hm₁ : m 1 = -L := by simp only [m, hu₁, hv₁, mul_one, zero_sub]
    refine ⟨m, u, hm, hu, by simp [hm₀], ?_, hu_ne, ?_, by simp [hm₀, hm₁]⟩
    · simp [hm₀, hm₁, hu₀, hu₁]
    · have ht := hlim.sub_const L
      rw [sub_self] at ht
      refine ht.congr' ?_
      filter_upwards [hu_ne] with n hn
      dsimp only [m]
      field_simp
  · rintro ⟨m, d, hm, hd, hm₀, hind, hd₀, hmd, rfl⟩
    obtain ⟨cd, hcd, _⟩ := existsUnique_linear_combination hm hd hu hind
    have hcd₀ : cd.1 ≠ 0 := by
      intro h
      have h₀ := hcd 0
      rw [hu₀, h, zero_mul, zero_add, eq_comm] at h₀
      have h₁ : cd.2 = 0 := (mul_eq_zero.mp h₀).resolve_right hm₀
      simpa [hu₁, h, h₁] using hcd 1
    have hud : Tendsto (fun n => u n / d n) atTop (𝓝 cd.1) := by
      have ht := (hmd.const_mul cd.2).const_add cd.1
      simp only [mul_zero, add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hd₀] with n hn
      rw [hcd n, add_div, mul_div_cancel_right₀ _ hn, mul_div_assoc]
    have hu₀' : ∀ᶠ n in atTop, u n ≠ 0 := (hud.eventually_ne hcd₀).mono
      fun n h hn => h (by simp only [hn, zero_div])
    refine ⟨hu₀', ?_⟩
    have hmu : Tendsto (fun n => m n / u n) atTop (𝓝 0) := by
      have ht := hmd.div hud hcd₀
      rw [zero_div] at ht
      refine ht.congr' ?_
      filter_upwards [hd₀] with n hn
      exact div_div_div_cancel_right₀ hn _ _
    have hm_uv (n : ℕ) : m n = m 0 * v n + m 1 * u n := by
      induction n using Nat.twoStepInduction with
      | zero => simp only [hv₀, hu₀, mul_one, mul_zero, add_zero]
      | one => simp only [hv₁, hu₁, mul_one, mul_zero, zero_add]
      | more n ih ih' => rw [hm, hv, hu, ih, ih']; ring
    have ht := (hmu.sub_const (m 1)).div_const (m 0)
    rw [zero_sub] at ht
    refine ht.congr' ?_
    filter_upwards [hu₀'] with n hn
    rw [hm_uv n, add_div, mul_div_cancel_right₀ _ hn, add_sub_cancel_right,
      mul_div_assoc, mul_div_cancel_left₀ _ hm₀]

/-- Summable coefficient defects and a contractive difference equation bound a solution. -/
theorem exists_eventually_norm_bound_of_summable_defect
    {A B x : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hB : ∀ᶠ n : ℕ in atTop, ‖B (n + 1)‖ ≤ r)
    (hdef : Summable (fun n => ‖A n + B n - 1‖))
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ‖x (n + 1)‖ ≤ C := by
  let d := fun n => x (n + 1) - x n
  let δ := fun n => A n + B n - 1
  let t := r / (1 - r)
  have ht : 0 ≤ t := div_nonneg hr (by linarith)
  have htr : (1 + t) * r = t := by dsimp only [t]; field_simp; ring
  let E := fun n => ‖x (n + 1)‖ + t * ‖d n‖
  let c := fun n => (1 + t) * ‖δ (n + 1)‖
  have hc : ∀ n, 0 ≤ c n := fun n => mul_nonneg (by positivity) (norm_nonneg _)
  have hcSum : Summable c :=
    (hdef.comp_injective (add_left_injective 1)).mul_left (1 + t)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  have hE0 (n : ℕ) : 0 ≤ E n := add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
  have hrec (n : ℕ) (hn : N ≤ n) : E (n + 1) ≤ (1 + c n) * E n + 0 := by
    have hd : d (n + 1) = -B (n + 1) * d n + δ (n + 1) * x (n + 1) := by
      dsimp only [d, δ]
      rw [show n + 1 + 1 = n + 2 by omega, hx]
      ring
    have hdiff : ‖d (n + 1)‖ ≤ r * ‖d n‖ + ‖δ (n + 1)‖ * ‖x (n + 1)‖ := by
      rw [hd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hN n hn) (norm_nonneg _)) le_rfl
    have hsum : ‖x (n + 2)‖ ≤ ‖x (n + 1)‖ + ‖d (n + 1)‖ := by
      have he : x (n + 2) = x (n + 1) + d (n + 1) := by dsimp only [d]; rw [Nat.add_assoc]; ring
      rw [he]
      exact norm_add_le _ _
    have h₁ := mul_le_mul_of_nonneg_left hdiff (by linarith : 0 ≤ 1 + t)
    have h₂ : 0 ≤ (1 + t) * ‖δ (n + 1)‖ * (t * ‖d n‖) := by positivity
    have hrt : (1 + t) * (r * ‖d n‖) = t * ‖d n‖ := by rw [← mul_assoc, htr]
    dsimp only [E, c]
    rw [show n + 1 + 1 = n + 2 by omega]
    nlinarith
  let C := E N * Real.exp (∑' n, c n)
  have hC : 0 ≤ C := mul_nonneg (hE0 N) (Real.exp_pos _).le
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hgr := discrete_gronwall (hE0 N) hrec (fun n _ => hc n)
    (fun _ _ => le_rfl : ∀ n ≥ N, (0 : ℝ) ≤ 0) hn
  simp only [Finset.sum_const_zero, add_zero] at hgr
  calc
    ‖x (n + 1)‖ ≤ E n := le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _))
    _ ≤ E N * Real.exp (∑ i ∈ Finset.Ico N n, c i) := hgr
    _ ≤ C := by
      apply mul_le_mul_of_nonneg_left _ (hE0 N)
      exact Real.exp_le_exp.mpr (hcSum.sum_le_tsum _ (fun i _ => hc i))

/-- Kristensson, Appendix B, Lemma B.3: summably small coefficient defects give a
finite limit, with an explicit algebraic decay order for the error. -/
theorem exists_limit_of_summable_defect {A B x : ℕ → ℂ} {α : ℂ} {lam : ℝ}
    (hα : ‖α‖ < 1) (hlam : 1 < lam)
    (hA : Tendsto A atTop (𝓝 (1 + α))) (hB : Tendsto B atTop (𝓝 (-α)))
    (hdefect : (fun n => A n + B n - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-lam)))
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n) :
    ∃ d : ℂ, Tendsto x atTop (𝓝 d) ∧
      (fun n => x n - d) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 - lam)) ∧
      Summable (fun n => ‖x (n + 1) - x n‖) := by
  let δ := fun n => A n + B n - 1
  let u := fun n => x (n + 1) - x n
  have hpseries : Summable (fun n : ℕ => (n : ℝ) ^ (-lam)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hδSum : Summable (fun n => ‖δ n‖) :=
    summable_of_isBigO_nat hpseries hdefect.norm_left
  obtain ⟨r, hαr, hr1⟩ := exists_between hα
  have hr : 0 ≤ r := (norm_nonneg α).trans hαr.le
  have hstability : Tendsto (fun n : ℕ =>
      ‖B (n + 1)‖ + ‖A (n + 1) - (1 + α)‖) atTop (𝓝 ‖α‖) := by
    simpa only [norm_neg, sub_self, norm_zero, add_zero, Function.comp_def] using
      ((hB.comp (tendsto_add_atTop_nat 1)).norm).add
        (((hA.comp (tendsto_add_atTop_nat 1)).sub_const (1 + α)).norm)
  have hBbound : ∀ᶠ n : ℕ in atTop, ‖B (n + 1)‖ ≤ r := by
    filter_upwards [hstability.eventually_lt_const hαr] with n hn
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hn.le
  obtain ⟨C, hC, hX⟩ := exists_eventually_norm_bound_of_summable_defect
    hr hr1 hBbound hδSum hx
  obtain ⟨K, hK, hδ⟩ := hdefect.exists_pos
  have hurec : ∀ᶠ n : ℕ in atTop,
      ‖u (n + 1)‖ ≤ r * ‖u n‖ + (K * C) / (n : ℝ) ^ lam := by
    filter_upwards [hBbound, hX, (tendsto_add_atTop_nat 1).eventually hδ.bound,
      eventually_ge_atTop 1] with n hnB hnX hnδ hn1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he : u (n + 1) = -B (n + 1) * u n + δ (n + 1) * x (n + 1) := by
      dsimp only [u, δ]
      rw [show n + 1 + 1 = n + 2 by omega, hx]
      ring
    have hδn : ‖δ (n + 1)‖ ≤ K / (n : ℝ) ^ lam := by
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-lam) ≤ (n : ℝ) ^ (-lam) :=
        Real.rpow_le_rpow_of_nonpos hnpos (by norm_cast; omega) (by linarith)
      calc
        ‖δ (n + 1)‖ ≤ K * (((n + 1 : ℕ) : ℝ) ^ (-lam)) := by
          simpa only [Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hnδ
        _ ≤ K * (n : ℝ) ^ (-lam) := mul_le_mul_of_nonneg_left hpow hK.le
        _ = _ := by rw [Real.rpow_neg hnpos.le, div_eq_mul_inv]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_mul]
    have hmul := mul_le_mul hδn hnX (norm_nonneg _) (by positivity : 0 ≤ K / (n : ℝ) ^ lam)
    calc
      _ ≤ r * ‖u n‖ + (K / (n : ℝ) ^ lam) * C :=
        add_le_add (mul_le_mul_of_nonneg_right hnB (norm_nonneg _)) hmul
      _ = _ := by ring
  have huO := Asymptotics.isBigO_rpow_neg_of_eventually_norm_succ_le
    hr hr1 (mul_nonneg hK.le hC) hurec
  have huSum : Summable (fun n => ‖u n‖) :=
    summable_of_isBigO_nat hpseries huO.norm_left
  have hdist : Summable (fun n => dist (x n) (x (n + 1))) := by
    simpa only [u, dist_eq_norm, norm_sub_rev] using huSum
  obtain ⟨d, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  refine ⟨d, hlim, ?_, huSum⟩
  obtain ⟨M, hM, htail⟩ := huO.exists_pos
  refine Asymptotics.IsBigO.of_bound (M * (1 + (lam - 1)⁻¹)) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail.bound
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnorm : ‖x n - d‖ ≤ ∑' k : ℕ, ‖u (n + k)‖ := by
    simpa only [u, dist_eq_norm, norm_sub_rev] using dist_le_tsum_dist_of_tendsto hdist hlim n
  have ht (k : ℕ) : ‖u (n + k)‖ ≤ M * (((n + k : ℕ) : ℝ) ^ (-lam)) := by
    have hh := hN (n + k) (by omega)
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hh
  have hs₁ : Summable (fun k => ‖u (n + k)‖) := huSum.comp_injective (add_right_injective n)
  have hs₂ : Summable (fun k : ℕ => M * (((n + k : ℕ) : ℝ) ^ (-lam))) :=
    (hpseries.comp_injective (add_right_injective n)).mul_left M
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  calc
    ‖x n - d‖ ≤ ∑' k : ℕ, ‖u (n + k)‖ := hnorm
    _ ≤ ∑' k : ℕ, M * (((n + k : ℕ) : ℝ) ^ (-lam)) := hs₁.tsum_le_tsum ht hs₂
    _ = M * (∑' k : ℕ, (((n + k : ℕ) : ℝ) ^ (-lam))) := tsum_mul_left
    _ ≤ M * ((1 + (lam - 1)⁻¹) * (n : ℝ) ^ (1 - lam)) :=
      mul_le_mul_of_nonneg_left (Real.tsum_nat_add_rpow_neg_le hlam hn1) hM.le
    _ = _ := by ring

end Complex.SecondOrderRecurrence
