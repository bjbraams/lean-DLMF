/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Variable-coefficient second-order recurrence sequences

Continuant determinants, Poincaré–Perron fundamental systems, product normalizations and
power asymptotics from Kristensson, *Second Order Differential Equations*, Appendix B.
The recurrence is `x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n`.
Initial values are unrestricted unless a theorem explicitly imposes `x 1 = A 0 * x 0`.
The weighted geometric convolution estimate follows from its exact recurrence,
Mathlib's local complex-power derivative estimate, and a scaled-norm contraction bound.
An exact polynomial remainder proves the quadratic coefficient normalization without
restricting the constant sum of the limiting coefficients.
Summable coefficient defects give convergence with an explicit power-tail error bound.
Mathlib's discrete Grönwall inequality bounds the weighted energy; summable increment
norms give Cauchy convergence, and the integral test bounds the remaining tail.
The continuant determinant proof adapts the last-row and last-column expansions in Mathlib's
`CartanMatrix.extendPath_det` and `CartanMatrix.extendPath_minor`.
-/

@[expose] public section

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
def continuantMatrix (A B : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then A i else if j.val = i.val + 1 then -1
    else if i.val = j.val + 1 then B i else 0

/-- The entries of Kristensson's continuant matrix, Appendix B, Lemma B.1. -/
theorem continuantMatrix_apply (A B : ℕ → ℂ) (n : ℕ) (i j : Fin n) :
    continuantMatrix A B n i j =
      if i = j then A i else if j.val = i.val + 1 then -1
        else if i.val = j.val + 1 then B i else 0 := rfl

/-- Kristensson, Appendix B, Lemma B.1: the continuant of order `n`, including `D₀ = 1`. -/
def continuant (A B : ℕ → ℂ) (n : ℕ) : ℂ := (continuantMatrix A B n).det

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
  sorry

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

/-- Kristensson, Appendix B, Theorem B.3, corrected: convergence of the tail
continued fraction is equivalent to existence of a minimal solution with nonzero initial
value. Continuants retain intermediate infinite fractions; eventual nonzero denominators
are included to express a finite limit without totalization artifacts. -/
theorem tendsto_continuant_ratio_iff_minimal {A B : ℕ → ℂ}
    (hB : ∀ n, B (n + 1) ≠ 0) (L : ℂ) :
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
  sorry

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

/-- Kristensson, Appendix B, Lemma B.4: multiplication by a finite product changes
the recurrence coefficients by one or two successive factors. No nonvanishing assumption
on the factors is needed for this forward identity. -/
theorem mul_prod_recurrence {A B x f : ℕ → ℂ}
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (n : ℕ) :
    x (n + 2) * (∏ j ∈ Finset.range (n + 2), f (j + 1)) =
      A (n + 1) * f (n + 2) *
        (x (n + 1) * (∏ j ∈ Finset.range (n + 1), f (j + 1))) +
      B (n + 1) * f (n + 2) * f (n + 1) *
        (x n * (∏ j ∈ Finset.range n, f (j + 1))) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, hx]
  ring

/-- Kristensson, Appendix B, Lemma B.4, corrected initialization: the transformed
initial coefficient is `A₀ f₁`. -/
theorem mul_prod_initial {A x f : ℕ → ℂ} (hx : x 1 = A 0 * x 0) :
    x 1 * f 1 = (A 0 * f 1) * x 0 := by rw [hx]; ring

/-- Kristensson, Appendix B, Lemma B.4: the explicit quadratic normalization
cancels the first two terms of the defect in the sum of recurrence coefficients. -/
theorem normalized_coefficient_sum {A B : ℕ → ℂ} {β₀ β₁ β₂ γ₀ γ₁ γ₂ : ℂ}
    (hne : β₀ + 2 * γ₀ ≠ 0)
    (hA : (fun n => A n - (β₀ + β₁ / n + β₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hB : (fun n => B n - (γ₀ + γ₁ / n + γ₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ))) :
    let c₁ := -(β₁ + γ₁) / (β₀ + 2 * γ₀)
    let c₂ := (c₁ * (β₀ - 2 * γ₁ - β₁ + γ₀ - c₁ * γ₀) - γ₂ - β₂) /
      (β₀ + 2 * γ₀)
    let f : ℕ → ℂ := fun n => 1 + c₁ / n + c₂ / (n : ℂ) ^ 2
    (fun n => A n * f (n + 1) + B n * f (n + 1) * f n - (β₀ + γ₀))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) := by
  intro c₁ c₂ f
  have h₁ : (β₀ + 2 * γ₀) * c₁ + β₁ + γ₁ = 0 := by
    dsimp only [c₁]
    field_simp [hne]
    ring
  have h₂ : (β₀ + 2 * γ₀) * c₂ + β₂ + γ₂ +
      c₁ * (β₁ + 2 * γ₁ - β₀ - γ₀) + γ₀ * c₁ ^ 2 = 0 := by
    dsimp only [c₂]
    field_simp [hne]
    ring
  clear_value c₁ c₂
  let F := fun t : ℂ => 1 + c₁ * t + c₂ * t ^ 2
  obtain ⟨H, hH, hident⟩ := Asymptotics.exists_continuous_quadratic_normalization_remainder
    β₀ β₁ β₂ γ₀ γ₁ γ₂ c₁ c₂ h₁ h₂
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)
  have hF : ContinuousAt F 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).continuousAt
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa only [F, f, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      div_eq_mul_inv, inv_pow, Function.comp_def] using hF.tendsto.comp ht
  have hfnext : Tendsto (fun n => f (n + 1)) atTop (𝓝 1) :=
    hf.comp (tendsto_add_atTop_nat 1)
  have hsmall : (fun n : ℕ => (n : ℂ)⁻¹) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) :=
    Asymptotics.isBigO_of_le _ (fun n => by simp)
  have hmain := (hsmall.pow 3).mul ((hH.tendsto.comp ht).isBigO_one ℝ)
  have hquadratic : (fun n : ℕ =>
      (β₀ + β₁ / n + β₂ / (n : ℂ) ^ 2) * f (n + 1) +
        (γ₀ + γ₁ / n + γ₂ / (n : ℂ) ^ 2) * f (n + 1) * f n - (β₀ + γ₀))
          =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) := by
    have hs : (fun n : ℕ => (n : ℝ)⁻¹ ^ 3 * 1) =
        (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) := by
      funext n
      norm_num [Real.rpow_neg, Real.rpow_ofNat, inv_pow]
    rw [hs] at hmain
    apply hmain.congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (1 + (n : ℂ)⁻¹) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + (n : ℝ)⁻¹ := by positivity
      have he : (1 + (n : ℂ)⁻¹) = ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [he]
      exact Complex.ofReal_ne_zero.mpr hp.ne'
    have hshift : (((n + 1 : ℕ) : ℂ))⁻¹ = (n : ℂ)⁻¹ / (1 + (n : ℂ)⁻¹) := by
      have hnplus : (n : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero n)
      push_cast
      field_simp [hn0, hn1, hnplus]
    have hFnow : F ((n : ℂ)⁻¹) = f n := by
      simp only [F, f, div_eq_mul_inv, inv_pow]
    have hFnext : F ((n : ℂ)⁻¹ / (1 + (n : ℂ)⁻¹)) = f (n + 1) := by
      rw [← hshift]
      simp only [F, f, div_eq_mul_inv, inv_pow]
    dsimp only [F] at hFnext hFnow
    have he := (hident (n : ℂ)⁻¹ hn1).symm
    dsimp only at he
    rw [hFnext, hFnow] at he
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow] using he
  have herrorA := hA.mul (hfnext.isBigO_one ℝ)
  have herrorB := (hB.mul (hfnext.isBigO_one ℝ)).mul (hf.isBigO_one ℝ)
  simp only [mul_one] at herrorA herrorB
  have herror := (herrorA.add herrorB).add hquadratic
  exact herror.congr_left (fun n => by ring)

/-- Kristensson, Appendix B, Theorem B.4: a solution that does not tend to zero has
the dominant power asymptotic with a first correction term. The power uses positive
integer bases and the principal complex logarithm. -/
theorem exists_power_asymptotic {A B x : ℕ → ℂ} {α β₁ β₂ γ₁ γ₂ : ℂ}
    (hα : ‖α‖ < 1)
    (hA : (fun n => A n - (1 + α + β₁ / n + β₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hB : (fun n => B n - (-α + γ₁ / n + γ₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (hne : ¬Tendsto x atTop (𝓝 0)) :
    ∃ C c : ℂ, C ≠ 0 ∧
      (fun n => x n / (C * (n : ℂ) ^ ((β₁ + γ₁) / (1 - α))) - 1 - c / n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  sorry

/-- Kristensson, Appendix B, Corollary B.1: the ratio expansion of a solution
having the dominant power asymptotic. -/
theorem ratio_power_asymptotic {A B x : ℕ → ℂ} {α β₁ β₂ γ₁ γ₂ : ℂ}
    (hα : ‖α‖ < 1)
    (hA : (fun n => A n - (1 + α + β₁ / n + β₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hB : (fun n => B n - (-α + γ₁ / n + γ₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (hne : ¬Tendsto x atTop (𝓝 0)) :
    (fun n => x (n + 1) / x n - 1 - (β₁ + γ₁) / ((1 - α) * n))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  sorry

/-- The exact recurrence of the weighted geometric convolution, with positive
integer bases fixing the complex powers. Kristensson, Appendix B, Lemma B.8,
pp. 197–199. The initial step uses `n>=1`. -/
theorem weighted_geometric_convolution_succ (c : ℝ) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n + 1), (c : ℂ) ^ (n + 1 - k) *
      (((n + 1 : ℕ) : ℂ) / k) ^ lam) =
      1 + (c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam *
        (∑ k ∈ Finset.Icc 1 n, (c : ℂ) ^ (n - k) * ((n : ℂ) / k) ^ lam) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.sub_self, pow_zero, div_self hn1, one_cpow, mul_one]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul :
      ((1 + (n : ℂ)⁻¹) * ((n : ℂ) / k)) ^ lam =
        (1 + (n : ℂ)⁻¹) ^ lam * ((n : ℂ) / k) ^ lam := by
    simpa only [ofReal_add, ofReal_one, ofReal_inv, ofReal_div, ofReal_natCast] using
      mul_cpow_ofReal_nonneg (a := 1 + (n : ℝ)⁻¹) (b := (n : ℝ) / k)
        (by positivity) (by positivity) lam
  have hbase : ((n + 1 : ℕ) : ℂ) / k = (1 + (n : ℂ)⁻¹) * ((n : ℂ) / k) := by
    push_cast
    field_simp [hn0, hk0]
  rw [hbase, hmul, (by omega : n + 1 - k = n - k + 1), pow_succ]
  ring

/-- The convolution multiplier is eventually a contraction, with a fixed bound
strictly below one. Kristensson, Appendix B, Lemma B.8, pp. 197–199. -/
theorem eventually_norm_weighted_geometric_multiplier_le {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (lam : ℂ) :
    ∃ r : ℝ, c < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ‖(c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam‖ ≤ r := by
  obtain ⟨r, hcr, hr⟩ := exists_between hc1
  refine ⟨r, hcr, hr, ?_⟩
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hpow : Tendsto (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ lam)
      atTop (𝓝 ((1 : ℂ) ^ lam)) :=
    hbase.cpow tendsto_const_nhds (by simp : (1 : ℂ) ∈ slitPlane)
  have hlim : Tendsto (fun n : ℕ => ‖(c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam‖)
      atTop (𝓝 c) := by
    simpa [abs_of_pos hc] using (hpow.const_mul (c : ℂ)).norm
  exact (hlim.eventually_lt_const hcr).mono (fun _ h => h.le)

/-- Kristensson, Appendix B, Lemma B.8: a weighted geometric convolution converges
to the geometric-series sum, with error of order `1/n`. -/
theorem weighted_geometric_convolution {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (lam : ℂ) :
    (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (c : ℂ) ^ (n - k) * ((n : ℂ) / k) ^ lam) -
        (1 - (c : ℂ))⁻¹) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let S := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
    (c : ℂ) ^ (n - k) * ((n : ℂ) / k) ^ lam
  let a := fun n : ℕ => (c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam
  let L := (1 - (c : ℂ))⁻¹
  have hL : 1 + (c : ℂ) * L = L := by
    dsimp only [L]
    have hne : 1 - (c : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hc1).ne'
    field_simp
    ring
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hpower : (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ lam - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    have hs := (Complex.hasStrictDerivAt_cpow_const (c := lam)
      (by simp : (1 : ℂ) ∈ slitPlane)).hasDerivAt.isBigO_sub.comp_tendsto hbase
    have hnorm : (fun n : ℕ => (n : ℂ)⁻¹) =O[atTop]
        (fun n : ℕ => (n : ℝ)⁻¹) := Asymptotics.isBigO_of_le _ (fun n => by simp)
    have hp : (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ lam - 1) =O[atTop]
        (fun n : ℕ => (n : ℂ)⁻¹) := by
      simpa only [Function.comp_def, one_cpow, add_sub_cancel_left] using hs
    exact hp.trans hnorm
  have hforcing : (fun n => (a n - (c : ℂ)) * L) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    convert (hpower.const_mul_left (c : ℂ)).const_mul_left L using 1
    funext n
    dsimp only [a]
    ring
  obtain ⟨K, hK, hbound⟩ := hforcing.exists_pos
  obtain ⟨r, hcr, hr1, hr⟩ := eventually_norm_weighted_geometric_multiplier_le hc hc1 lam
  have hrec : ∀ᶠ n : ℕ in atTop, ‖S (n + 1) - L‖ ≤ r * ‖S n - L‖ + K / n := by
    filter_upwards [hr, hbound.bound, eventually_ge_atTop 1] with n hn hforce hn1
    have he : S (n + 1) - L = a n * (S n - L) + (a n - (c : ℂ)) * L := by
      have hs := weighted_geometric_convolution_succ c lam hn1
      dsimp only [a, S]
      linear_combination hs + hL
    rw [he]
    calc
      _ ≤ ‖a n * (S n - L)‖ + ‖(a n - (c : ℂ)) * L‖ := norm_add_le _ _
      _ ≤ r * ‖S n - L‖ + K / n := by
        rw [norm_mul]
        have hh : ‖(a n - (c : ℂ)) * L‖ ≤ K / n := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
            div_eq_mul_inv] using hforce
        exact add_le_add (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hh
  exact Asymptotics.isBigO_inv_natCast_of_eventually_norm_succ_le
    (hc.le.trans hcr.le) hr1 hK.le hrec


/-- Temme, §13.2, (13.1)–(13.3): the Casoratian of two recurrence solutions
multiplies by `-B (n + 1)` at each step. -/
theorem casoratian_add_one {A B f g : ℕ → ℂ}
    (hf : ∀ n, f (n + 2) = A (n + 1) * f (n + 1) + B (n + 1) * f n)
    (hg : ∀ n, g (n + 2) = A (n + 1) * g (n + 1) + B (n + 1) * g n)
    (n : ℕ) :
    f (n + 1) * g (n + 2) - f (n + 2) * g (n + 1) =
      -B (n + 1) * (f n * g (n + 1) - f (n + 1) * g n) := by
  rw [hf, hg]
  ring

/-- Temme, Theorem 13.1, case `α > β/2`: a dominant/minimal pair for power-law
recurrence coefficients. Recurrences and independence are required only on a tail. -/
theorem exists_power_ratio_pair_of_lt {a b : ℕ → ℂ} {a₀ b₀ : ℂ} {α β : ℝ}
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (hα : β / 2 < α)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ (β : ℂ)) :
    ∃ N : ℕ, ∃ d m : ℕ → ℂ,
      (∀ n, N ≤ n → d (n + 2) + a (n + 1) * d (n + 1) +
        b (n + 1) * d n = 0) ∧
      (∀ n, N ≤ n → m (n + 2) + a (n + 1) * m (n + 1) +
        b (n + 1) * m n = 0) ∧
      d N * m (N + 1) - d (N + 1) * m N ≠ 0 ∧
      (fun n => d (n + 1) / d n) ~[atTop]
        (fun n : ℕ => -a₀ * (n : ℂ) ^ (α : ℂ)) ∧
      (fun n => m (n + 1) / m n) ~[atTop]
        (fun n : ℕ => -(b₀ / a₀) * (n : ℂ) ^ ((β - α : ℝ) : ℂ)) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  sorry

/-- Temme, Theorem 13.1, case `α = β/2` with unequal root moduli: the two ratio
asymptotics and minimality for coefficients of the same characteristic scale. -/
theorem exists_power_ratio_pair_of_root_gap {a b : ℕ → ℂ} {a₀ b₀ r₁ r₂ : ℂ} {α : ℝ}
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ ((2 * α : ℝ) : ℂ))
    (hsum : r₁ + r₂ = -a₀) (hprod : r₁ * r₂ = b₀) (hmod : ‖r₂‖ < ‖r₁‖) :
    ∃ N : ℕ, ∃ d m : ℕ → ℂ,
      (∀ n, N ≤ n → d (n + 2) + a (n + 1) * d (n + 1) +
        b (n + 1) * d n = 0) ∧
      (∀ n, N ≤ n → m (n + 2) + a (n + 1) * m (n + 1) +
        b (n + 1) * m n = 0) ∧
      d N * m (N + 1) - d (N + 1) * m N ≠ 0 ∧
      (fun n => d (n + 1) / d n) ~[atTop]
        (fun n : ℕ => r₁ * (n : ℂ) ^ (α : ℂ)) ∧
      (fun n => m (n + 1) / m n) ~[atTop]
        (fun n : ℕ => r₂ * (n : ℂ) ^ (α : ℂ)) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  sorry

/-- Temme, Theorem 13.1: equal-modulus characteristic roots determine the
factorially normalized upper exponential growth rate of every nontrivial tail solution. -/
theorem limsup_factorial_normalized_of_equal_root_moduli
    {a b x : ℕ → ℂ} {a₀ b₀ r₁ r₂ : ℂ} {α : ℝ}
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ ((2 * α : ℝ) : ℂ))
    (hsum : r₁ + r₂ = -a₀) (hprod : r₁ * r₂ = b₀) (hmod : ‖r₁‖ = ‖r₂‖)
    (hx : ∀ᶠ n in atTop, x (n + 2) + a (n + 1) * x (n + 1) +
      b (n + 1) * x n = 0) (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    limsup (fun n : ℕ => (‖x n‖ * (n.factorial : ℝ) ^ (-α)) ^ ((n : ℝ)⁻¹))
      atTop = ‖r₁‖ := by
  sorry

/-- Temme, Theorem 13.1, case `α < β/2`: the upper exponential growth rate after
factorial normalization is `√‖b₀‖`. -/
theorem limsup_factorial_normalized_of_lt {a b x : ℕ → ℂ}
    {a₀ b₀ : ℂ} {α β : ℝ} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (hα : α < β / 2)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ (β : ℂ))
    (hx : ∀ᶠ n in atTop, x (n + 2) + a (n + 1) * x (n + 1) +
      b (n + 1) * x n = 0) (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    limsup (fun n : ℕ => (‖x n‖ * (n.factorial : ℝ) ^ (-β / 2)) ^ ((n : ℝ)⁻¹))
      atTop = Real.sqrt ‖b₀‖ := by
  sorry

/-- Temme, §13.4, (13.4)–(13.10): Miller's approximation formed from a
minimal/dominant pair and a weighted normalization. Divisions are totalized. -/
def millerApproximation (f g weight : ℕ → ℂ) (s : ℂ) (N n : ℕ) : ℂ :=
  s * (f n - f (N + 1) / g (N + 1) * g n) /
    ∑ j ∈ Finset.range (N + 1), weight j * (f j - f (N + 1) / g (N + 1) * g j)

/-- The defining finite-sum formula for Miller's normalized approximation,
Temme, §13.4, (13.4)–(13.10). -/
theorem millerApproximation_def (f g weight : ℕ → ℂ) (s : ℂ) (N n : ℕ) :
    millerApproximation f g weight s N n =
      s * (f n - f (N + 1) / g (N + 1) * g n) /
        ∑ j ∈ Finset.range (N + 1), weight j *
          (f j - f (N + 1) / g (N + 1) * g j) := rfl

/-- Temme, §13.4, (13.4)–(13.10): convergence of Miller's approximation requires
the weighted dominant contamination to vanish in addition to minimality. -/
theorem tendsto_millerApproximation {f g weight : ℕ → ℂ} {s : ℂ}
    (hs : s ≠ 0) (hf : HasSum (fun n => weight n * f n) s)
    (hminimal : Tendsto (fun n => f n / g n) atTop (𝓝 0))
    (hcontamination : Tendsto (fun N => f (N + 1) / g (N + 1) *
      ∑ j ∈ Finset.range (N + 1), weight j * g j) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun N => millerApproximation f g weight s N n) atTop (𝓝 (f n)) := by
  have hminimalShift := hminimal.comp (tendsto_add_atTop_nat 1)
  have hsum := hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun N => s * (f n - f (N + 1) / g (N + 1) * g n))
      atTop (𝓝 (s * f n)) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (hminimalShift.mul_const (g n)))
  have hden : Tendsto (fun N =>
      (∑ j ∈ Finset.range (N + 1), weight j * f j) -
        f (N + 1) / g (N + 1) *
          ∑ j ∈ Finset.range (N + 1), weight j * g j) atTop (𝓝 s) := by
    simpa using hsum.sub hcontamination
  have hlim := hnum.div hden hs
  simp only [mul_div_cancel_left₀ _ hs] at hlim
  apply hlim.congr'
  filter_upwards [] with N
  simp [Pi.div_apply, millerApproximation, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_left_comm]

/-- Temme, (13.11)–(13.13): the exact relative-error identity in Miller's method,
with the omitted tail supplied by a convergent normalization series. -/
theorem millerApproximation_relative_error {f g weight : ℕ → ℂ} {s : ℂ}
    (hs : s ≠ 0) (N n : ℕ)
    (hfn : f n ≠ 0)
    (hden : 1 - (s - ∑ j ∈ Finset.range (N + 1), weight j * f j) / s -
      (f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j) / s ≠ 0) :
    (millerApproximation f g weight s N n - f n) / f n =
      (((s - ∑ j ∈ Finset.range (N + 1), weight j * f j) / s) +
        (f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j) / s -
        f (N + 1) / g (N + 1) * g n / f n) /
      (1 - (s - ∑ j ∈ Finset.range (N + 1), weight j * f j) / s -
        (f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j) / s) := by
  let t := f (N + 1) / g (N + 1)
  let F := ∑ j ∈ Finset.range (N + 1), weight j * f j
  let G := ∑ j ∈ Finset.range (N + 1), weight j * g j
  have hsum : (∑ j ∈ Finset.range (N + 1), weight j * (f j - t * g j)) =
      F - t * G := by
    simp only [F, G, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hnorm : 1 - (s - F) / s - (t * G) / s = (F - t * G) / s := by
    field_simp [hs]
    ring
  have hD : F - t * G ≠ 0 := by
    intro hz
    apply hden
    rw [hnorm, hz, zero_div]
  have hid : (s * (f n - t * g n) / (F - t * G) - f n) / f n =
      ((s - F) / s + (t * G) / s - t * g n / f n) /
        (1 - (s - F) / s - (t * G) / s) := by
    rw [hnorm]
    field_simp [hs, hfn, hD]
    ring
  dsimp only [millerApproximation]
  rw [hsum]
  exact hid

/-- Temme, (13.13): a certified relative-error bound from normalization-tail and
dominant-contamination bounds. -/
theorem norm_relative_error_le {σ τ ε : ℂ} (h : ‖σ‖ + ‖τ‖ < 1) :
    ‖(σ + τ - ε) / (1 - σ - τ)‖ ≤
      (‖σ‖ + ‖τ‖ + ‖ε‖) / (1 - ‖σ‖ - ‖τ‖) := by
  have hpos : 0 < 1 - ‖σ‖ - ‖τ‖ := by linarith
  have hden : 1 - ‖σ‖ - ‖τ‖ ≤ ‖1 - σ - τ‖ := by
    have h₁ := norm_sub_norm_le (1 : ℂ) σ
    have h₂ := norm_sub_norm_le (1 - σ) τ
    simp only [norm_one] at h₁
    linarith
  rw [norm_div]
  exact div_le_div₀ (by positivity) (by
    calc
      ‖σ + τ - ε‖ ≤ ‖σ + τ‖ + ‖ε‖ := norm_sub_le _ _
      _ ≤ ‖σ‖ + ‖τ‖ + ‖ε‖ := by gcongr; exact norm_add_le _ _)
    hpos hden

end Complex.SecondOrderRecurrence
