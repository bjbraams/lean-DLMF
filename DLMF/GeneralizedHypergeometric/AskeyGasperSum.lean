/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Gamma.Pochhammer
import DLMF.GeneralizedHypergeometric.WellPoisedFiniteSummations
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Elementary.ElementaryValueTools

/-!
# Connection coefficients for Askey–Gasper positivity

The coefficient of each power in the Askey–Gasper expansion is a terminating
very-well-poised Dougall `₅F₄(1)` sum. The two halved parameters exchange their
roles when the remaining degree is odd. This gives the polynomial identity of
Askey–Gasper, *Positive Jacobi polynomial sums II*, and Ekhad, *A WZ proof of
the Askey–Gasper inequality*.
-/

public noncomputable section

open Complex Finset
open scoped Nat

namespace DLMF.Hypergeometric.AskeyGasper

local notation "P" => pochhammer

/-- The raw coefficient in Askey–Gasper's terminating three-over-two series. -/
@[expose]
def coefficient (ℓ : ℂ) (n k : ℕ) : ℂ :=
  P (-(n : ℂ)) k * P ((n : ℂ) + 2 * ℓ + 1) k * P ℓ k /
    (P (ℓ + 1) k * P (2 * ℓ) k * k.factorial)

/-- The coefficient of the square of the Gauss polynomial or function of index `m`. -/
@[expose]
def squareCoefficient (ℓ : ℂ) (m k : ℕ) : ℂ :=
  P (-(m : ℂ)) k * P ((m : ℂ) + 2 * ℓ) k * P ℓ k /
    (P (ℓ + 1 / 2) k * P (2 * ℓ) k * k.factorial)

/-- The weights in the expansion into Clausen squares, before cancellation at `ℓ=0`. -/
@[expose]
def squareWeight (ℓ : ℂ) (n j : ℕ) : ℂ :=
  P (1 / 2) j * (P (ℓ + 1 / 2) (n - j) / P (ℓ + 1) (n - j)) *
    (P (ℓ + 1) (n - 2 * j) * P (2 * ℓ) (n - 2 * j) /
      (P ℓ (n - 2 * j) * (n - 2 * j).factorial)) / j.factorial

/-- The two original lower-factor seeds are regular off the removable center. -/
theorem parameter_regular (ℓ : ℝ) (hℓ : -1 / 2 < ℓ) (h0 : ℓ ≠ 0) :
    (∀ n : ℕ, (ℓ : ℂ) ≠ -n) ∧ (∀ n : ℕ, 2 * (ℓ : ℂ) ≠ -n) := by
  constructor <;> intro n h
  · have H := congrArg Complex.re h
    simp only [ofReal_re, neg_re, natCast_re] at H
    cases n with
    | zero => exact h0 (by simpa using H)
    | succ n => rw [Nat.cast_succ] at H; linarith [Nat.cast_nonneg (α := ℝ) n]
  · have H := congrArg Complex.re h
    simp only [mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, zero_mul, sub_zero,
      neg_re, natCast_re] at H
    cases n with
    | zero => exact h0 (by simpa using H)
    | succ n => rw [Nat.cast_succ] at H; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Reflect a factor in a finite rising factorial. -/
private theorem reverse_factor (a : ℂ) {n j : ℕ} (hj : j ≤ n) :
    P a (n - j) * P (1 - a - (n : ℂ)) j = (-1 : ℂ) ^ j * P a n := by
  have h := pochhammer_reflect (a + ((n - j : ℕ) : ℂ)) j
  rw [Nat.cast_sub hj, show 1 - (a + ((n : ℂ) - j)) - j = 1 - a - n by ring] at h
  rw [h, ← Nat.cast_sub hj, mul_left_comm, ← pochhammer_add, Nat.sub_add_cancel hj]

/-- Nonvanishing of the reflected factor. -/
private theorem reverse_factor_ne_zero (a : ℂ) {n j : ℕ} (hj : j ≤ n) (ha : P a n ≠ 0) :
    P (1 - a - (n : ℂ)) j ≠ 0 := by
  intro h
  exact mul_ne_zero (pow_ne_zero j (show (-1 : ℂ) ≠ 0 by norm_num)) ha
    (by simpa only [h, mul_zero] using (reverse_factor a hj).symm)

/-- Quotient identity for reflected factors. -/
private theorem reverse_factor_div (a : ℂ) {n j : ℕ} (hj : j ≤ n) (ha : P a n ≠ 0) :
    P a (n - j) = (-1 : ℂ) ^ j * P a n / P (1 - a - (n : ℂ)) j :=
  (eq_div_iff (reverse_factor_ne_zero a hj ha)).mpr (reverse_factor a hj)

/-- Split a shifted rising factorial. -/
private theorem pochhammer_shift (a : ℂ) (n : ℕ) :
    a * P (a + 1) n = (a + n) * P a n := by
  rw [← pochhammer_succ_left, pochhammer_succ, mul_comm]

/-- Express a reflected factorial through a rising factorial. -/
private theorem factorial_reflect {n k : ℕ} (hk : k ≤ n) :
    P (-(n : ℂ)) k = (-1 : ℂ) ^ k * ((n.factorial : ℂ) / (n-k).factorial) := by
  rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hk]
  ring

/-- A complex factorial is nonzero. -/
private theorem factorial_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.factorial_ne_zero

/-- Even powers of minus one are one. -/
private theorem pow_neg_one_even (j : ℕ) : (-1 : ℂ) ^ (2 * j) = 1 := by
  rw [pow_mul]
  norm_num

/-- Reverse a rising factorial quotient. -/
private theorem pochhammer_reverse_ratio (a b : ℂ) {n j : ℕ} (hj : j ≤ n)
    (ha : P a n ≠ 0) (hb : P b n ≠ 0) :
    P a (n - j) / P b (n - j) =
      (P a n / P b n) * (P (1 - b - (n : ℂ)) j / P (1 - a - (n : ℂ)) j) := by
  rw [reverse_factor_div a hj ha, reverse_factor_div b hj hb]
  field_simp [ha, hb, reverse_factor_ne_zero a hj ha, reverse_factor_ne_zero b hj hb]

/-- Simplify the quotient after an even decrement. -/
private theorem even_decrement_ratio (a : ℂ) {N M j : ℕ} (hN : 2 * j ≤ N) (hM : 2 * j ≤ M)
    (ha : P a M ≠ 0) :
    P a (M - 2 * j) / ((N - 2 * j).factorial : ℂ) =
      (P a M / (N.factorial : ℂ)) *
        ((P (-(N : ℂ) / 2) j * P (-(N : ℂ) / 2 + 1 / 2) j) /
          (P ((1 - a - (M : ℂ)) / 2) j * P ((1 - a - (M : ℂ)) / 2 + 1 / 2) j)) := by
  have hR := reverse_factor_div a hM ha
  have hF := factorial_reflect hN
  rw [pow_neg_one_even, one_mul] at hR hF
  have hDup (z : ℂ) : P z (2 * j) = (4 : ℂ) ^ j * P (z / 2) j * P (z / 2 + 1 / 2) j := by
    rw [← pochhammer_two_mul_two_mul, show 2 * (z / 2) = z by ring]
  have hA := reverse_factor_ne_zero a hM ha
  rw [hDup] at hR hF hA
  have h₁ := left_ne_zero_of_mul hA
  have h₂ := right_ne_zero_of_mul hA
  have h₃ := right_ne_zero_of_mul h₁
  have hInv : ((N - 2 * j).factorial : ℂ)⁻¹ =
      (4 ^ j * P (-(N : ℂ) / 2) j * P (-(N : ℂ) / 2 + 1 / 2) j) / N.factorial := by
    rw [hF]
    field_simp [factorial_ne_zero N, factorial_ne_zero (N - 2 * j)]
  rw [hR, div_eq_mul_inv _ ((N - 2 * j).factorial : ℂ), hInv]
  field_simp [factorial_ne_zero N, pow_ne_zero j (show (4 : ℂ) ≠ 0 by norm_num), h₂, h₃]

/-- Identify the very well poised summand. -/
private theorem wellPoised_eq (a c d : ℂ) (ha : a ≠ 0) (p j : ℕ) :
    VeryWellPoised.coefficient a {c, d, -(p : ℂ)} j =
      ((a + 2 * (j : ℂ)) / a) *
        (P a j * P c j * P d j * P (-(p : ℂ)) j /
          (P (1 + a - c) j * P (1 + a - d) j * P (1 + a + p) j * j.factorial)) := by
  cases j with
  | zero =>
    rw [VeryWellPoised.coefficient_zero]
    simp only [Nat.cast_zero, mul_zero, add_zero, div_self ha, pochhammer_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  | succ j =>
    rw [VeryWellPoised.coefficient_def, ite_eq_right (Nat.succ_ne_zero j), Nat.succ_sub_one]
    simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, sub_neg_eq_add]
    rw [pochhammer_succ_left a j]
    let x := a + 2 * (j + 1 : ℕ)
    let y := P (a + 1) j
    let z := P c (j + 1) * P d (j + 1) * P (-(p : ℂ)) (j + 1)
    let B := P (1 + a - c) (j + 1) * P (1 + a - d) (j + 1) * P (1 + a + p) (j + 1) *
      ((j + 1).factorial : ℂ)
    have h : x / a * (a * y * z / B) = x * y * z / B := by
      simp only [div_eq_mul_inv]
      calc
        _ = (a * a⁻¹) * (x * y * z * B⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]
    calc
      _ = x * y * z / B := by
        simp only [x, y, z, B, div_eq_mul_inv, mul_inv]
        ring
      _ = x / a * (a * y * z / B) := h.symm
      _ = _ := by simp only [x, y, z, B, div_eq_mul_inv, mul_inv]; ring

/-- Common factor extracted from the square coefficient sum. -/
private def commonFactor (ℓ : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * P ℓ k / (ℓ * P (ℓ + 1 / 2) k * P (2 * ℓ) k * k.factorial)

/-- Contribution of index j to the coefficient of degree k. -/
private def coefficientTerm (ℓ : ℂ) (n k j : ℕ) : ℂ :=
  (P (1 / 2) j / j.factorial) * (P (ℓ + 1 / 2) (n - j) / P (ℓ + 1) (n - j)) *
    (ℓ + ((n - 2 * j : ℕ) : ℂ)) * (P (2 * ℓ) (n + k - 2 * j) / (n - k - 2 * j).factorial)

/-- Express a weighted square coefficient as the corresponding summand. -/
private theorem weight_mul_squareCoefficient {ℓ : ℂ} {n k j : ℕ} (hj : 2 * j + k ≤ n)
    (hℓ : ∀ l : ℕ, ℓ ≠ -l) :
    squareWeight ℓ n j * squareCoefficient ℓ (n - 2 * j) k =
      commonFactor ℓ k * coefficientTerm ℓ n k j := by
  let m := n - 2 * j
  have hm : k ≤ m := by dsimp only [m]; omega
  have hn : n + k - 2 * j = m + k := by dsimp only [m]; omega
  have hn' : n - k - 2 * j = m - k := by dsimp only [m]; omega
  have hℓ₀ : ℓ ≠ 0 := by simpa using hℓ 0
  have hp : P ℓ m ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hℓ m
  have h₁ : P (ℓ + 1) m / P ℓ m = (ℓ + m) / ℓ :=
    (div_eq_div_iff hp hℓ₀).mpr (by linear_combination pochhammer_shift ℓ m)
  have h₂ : P (2 * ℓ) m * P ((m : ℂ) + 2 * ℓ) k = P (2 * ℓ) (m + k) := by
    rw [pochhammer_add, add_comm (m : ℂ) (2 * ℓ)]
  have h₃ : P (-(m : ℂ)) k / (m.factorial : ℂ) = (-1 : ℂ) ^ k / ((m-k).factorial : ℂ) := by
    rw [factorial_reflect hm]
    field_simp [factorial_ne_zero m]
  calc
    _ = (P (1 / 2) j / (j.factorial : ℂ)) * (P (ℓ + 1 / 2) (n - j) / P (ℓ + 1) (n - j)) *
        (P (ℓ + 1) m / P ℓ m) * (P (2 * ℓ) m * P ((m : ℂ) + 2 * ℓ) k) *
          (P (-(m : ℂ)) k / (m.factorial : ℂ)) *
            (P ℓ k / (P (ℓ + 1 / 2) k * P (2 * ℓ) k * k.factorial)) := by
      simp only [squareWeight, squareCoefficient, m, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [h₁, h₂, h₃]
      simp only [commonFactor, coefficientTerm, hn, hn', m, div_eq_mul_inv, mul_inv]
      ring

/-- Separate the numerator factors according to the parity of the termination index. -/
private theorem quarter_indices_even_odd {N p e : ℕ} (hN : N = 2 * p + e) (he : e ≤ 1) (j : ℕ) :
    P (-(N : ℂ) / 2) j * P (-(N : ℂ) / 2 + 1 / 2) j =
      P (-(p : ℂ)) j * P (1 / 2 - (p : ℂ) - e) j := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · rw [hN]
    push_cast
    congr 1 <;> congr 1 <;> ring
  · rw [hN]
    push_cast
    conv_rhs => rw [mul_comm]
    congr 1 <;> congr 1 <;> ring

/-- Separate the denominator factors according to the parity of the termination index. -/
private theorem quarter_den_indices_even_odd (ℓ : ℂ) {n k p e : ℕ}
    (hN : n = k + 2 * p + e) (he : e ≤ 1) (j : ℕ) :
    P ((1 - 2 * ℓ - ((n + k : ℕ) : ℂ)) / 2) j *
      P ((1 - 2 * ℓ - ((n + k : ℕ) : ℂ)) / 2 + 1 / 2) j =
      P (1 + (-ℓ - (n : ℂ)) + p) j *
        P (1 + (-ℓ - (n : ℂ)) - (1 / 2 - (p : ℂ) - e)) j := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · rw [hN]
    push_cast
    conv_rhs => rw [mul_comm]
    congr 1 <;> congr 1 <;> ring
  · rw [hN]
    push_cast
    congr 1 <;> congr 1 <;> ring

/-- Reduce the coefficient summand to a well poised term. -/
private theorem coefficientTerm_eq_wellPoised {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0)
    {n k p e j : ℕ} (hn : 0 < n) (hN : n = k + 2 * p + e) (he : e ≤ 1) (hj : j ≤ p) :
    coefficientTerm (ℓ : ℂ) n k j = coefficientTerm (ℓ : ℂ) n k 0 *
      VeryWellPoised.coefficient (-(ℓ : ℂ) - n) {1 / 2, 1 / 2 - (p : ℂ) - e, -(p : ℂ)} j := by
  let a := -(ℓ : ℂ) - n
  let d := (1 / 2 : ℂ) - p - e
  have hnj : j ≤ n := by omega
  have hHalf : P ((ℓ : ℂ) + 1 / 2) n ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp; linarith) n
  have hOne : P ((ℓ : ℂ) + 1) n ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp; linarith) n
  have hTwo := pochhammer_ne_zero_of_not_neg_nat (parameter_regular ℓ hℓ h₀).2 (n + k)
  have hR₁ := pochhammer_reverse_ratio _ _ hnj hHalf hOne
  rw [show 1 - ((ℓ : ℂ) + 1) - n = a by dsimp [a]; ring,
    show 1 - ((ℓ : ℂ) + 1 / 2) - n = 1 + a - 1 / 2 by dsimp [a]; ring] at hR₁
  have hR₂ := even_decrement_ratio (a := 2 * (ℓ : ℂ))
    (N := n - k) (M := n + k) (j := j) (by omega) (by omega) hTwo
  rw [quarter_indices_even_odd (show n - k = 2 * p + e by omega) he,
    quarter_den_indices_even_odd (ℓ : ℂ) hN he] at hR₂
  have ha : a ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    dsimp only [a] at H'
    simp only [sub_re, neg_re, ofReal_re, natCast_re, zero_re] at H'
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hFac : (ℓ : ℂ) + ((n - 2 * j : ℕ) : ℂ) = ((ℓ : ℂ) + n) * ((a + 2 * j) / a) := by
    rw [Nat.cast_sub (by omega : 2 * j ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [ha]
    dsimp only [a]
    ring
  change _ = _ * VeryWellPoised.coefficient a {1 / 2, d, -(p : ℂ)} j
  rw [wellPoised_eq a (1 / 2) d ha p j]
  simp only [coefficientTerm, Nat.mul_zero, Nat.sub_zero, pochhammer_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, hR₁, hR₂, hFac]
  dsimp only [a, d]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Identify the reflected parameters in Dougall’s formula. -/
private theorem reflected_dougall_parameters {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0)
    {n k p e : ℕ} (hN : n = k + 2 * p + e) :
    ∑ j ∈ range (p + 1), VeryWellPoised.coefficient (-(ℓ : ℂ) - n)
      {1 / 2, 1 / 2 - (p : ℂ) - e, -(p : ℂ)} j =
      P ((ℓ : ℂ) + n - p) p * P ((ℓ : ℂ) + k + 1) p /
        (P ((ℓ : ℂ) + n - p + 1 / 2) p * P ((ℓ : ℂ) + k + 1 / 2) p) := by
  let a := -(ℓ : ℂ) - n
  let d := (1 / 2 : ℂ) - p - e
  have hN' : (n : ℂ) = (k : ℂ) + 2 * p + e := by exact_mod_cast hN
  have hpos : 0 < ((ℓ : ℂ) + 1 / 2).re := by simp; linarith
  have ha (j : ℕ) (hj : j ≤ p) : P (1 + a - 1 / 2) j ≠ 0 := by
    rw [show 1 + a - 1 / 2 = 1 - ((ℓ : ℂ) + 1 / 2) - n by dsimp [a]; ring]
    exact reverse_factor_ne_zero _ (by omega : j ≤ n) (pochhammer_ne_zero_of_re_pos hpos n)
  have hd (j : ℕ) (hj : j ≤ p) : P (1 + a - d) j ≠ 0 := by
    rw [show 1 + a - d = 1 - ((ℓ : ℂ) + 1 / 2) - ((k + p : ℕ) : ℂ) by
      dsimp [a, d]; rw [hN']; push_cast; ring]
    exact reverse_factor_ne_zero _ (by omega : j ≤ k + p)
      (pochhammer_ne_zero_of_re_pos hpos (k + p))
  have hp (j : ℕ) (hj : j ≤ p) : P (1 + a + p) j ≠ 0 := by
    rw [show 1 + a + p = 1 - (ℓ : ℂ) - ((n - p : ℕ) : ℂ) by
      dsimp [a]; rw [Nat.cast_sub (by omega : p ≤ n)]; ring]
    exact reverse_factor_ne_zero _ (by omega : j ≤ n - p)
      (pochhammer_ne_zero_of_not_neg_nat (parameter_regular ℓ hℓ h₀).1 (n - p))
  have h := sum_veryWellPoised_fiveFFour a (1 / 2) d p (by
    intro u hu j hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ha j hj
    · exact hd j hj
    · exact hp j hj)
  change ∑ j ∈ range (p + 1), VeryWellPoised.coefficient a {1 / 2, d, -(p : ℂ)} j = _
  rw [h]
  have h₁ := pochhammer_reflect ((ℓ : ℂ) + n - p) p
  have h₂ := pochhammer_reflect ((ℓ : ℂ) + k + 1) p
  have h₃ := pochhammer_reflect ((ℓ : ℂ) + n - p + 1 / 2) p
  have h₄ := pochhammer_reflect ((ℓ : ℂ) + k + 1 / 2) p
  rw [show 1 - ((ℓ : ℂ) + n - p) - p = 1 + a by dsimp [a]; ring] at h₁
  rw [show 1 - ((ℓ : ℂ) + k + 1) - p = 1 + a - 1 / 2 - d by
    dsimp [a, d]; rw [hN']; ring] at h₂
  rw [show 1 - ((ℓ : ℂ) + n - p + 1 / 2) - p = 1 + a - 1 / 2 by dsimp [a]; ring] at h₃
  rw [show 1 - ((ℓ : ℂ) + k + 1 / 2) - p = 1 + a - d by
    dsimp [a, d]; rw [hN']; ring] at h₄
  have hSign (x y : ℂ) : ((-1 : ℂ) ^ p * x) * ((-1 : ℂ) ^ p * y) = x * y := by
    rw [mul_mul_mul_comm, ← pow_two, ← pow_mul, mul_comm p 2, pow_neg_one_even, one_mul]
  rw [h₁, h₂, h₃, h₄, hSign, hSign]

/-- Simplify the quotient in Dougall’s summation. -/
private theorem dougall_ratio_eq {u : ℂ} (hu : u ≠ 0) (h : -1 / 2 < u.re)
    {p e N : ℕ} (hN : N = 2 * p + e) (he : e ≤ 1) :
    P (u + p + e) p * P (u + 1) p /
        (P (u + p + e + 1 / 2) p * P (u + 1 / 2) p) =
      (u + (N : ℂ) / 2) / u * (P u N / P (u + 1 / 2) N) := by
  have hsplit : N = (p + e) + p := by omega
  have h₁ : P u N = P u (p + e) * P (u + p + e) p := by
    nth_rw 1 [hsplit]
    rw [pochhammer_add, Nat.cast_add, add_assoc]
  have h₂ : P (u + 1 / 2) N = P (u + 1 / 2) (p + e) * P (u + p + e + 1 / 2) p := by
    nth_rw 1 [hsplit]
    rw [pochhammer_add, Nat.cast_add]
    congr 2
    ring
  have hP : (u + (N : ℂ) / 2) * P u (p + e) / P (u + 1 / 2) (p + e) =
      u * P (u + 1) p / P (u + 1 / 2) p := by
    have H := pochhammer_shift u p
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · simp only [add_zero] at hN ⊢
      rw [hN, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num), H]
    · rw [pochhammer_succ, pochhammer_succ]
      have hn : u + (N : ℂ) / 2 = u + 1 / 2 + p := by rw [hN]; push_cast; ring
      have hu' : u + 1 / 2 + (p : ℂ) ≠ 0 := by
        intro H'
        have hRe := congrArg Complex.re H'
        simp only [add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hRe
        linarith [Nat.cast_nonneg (α := ℝ) p]
      rw [hn, div_eq_mul_inv, mul_inv]
      have hf : (u + 1 / 2 + (p : ℂ)) * (u + 1 / 2 + (p : ℂ))⁻¹ = 1 :=
        mul_inv_cancel₀ hu'
      rw [show (u + 1 / 2 + (p : ℂ)) * (P u p * (u + p)) *
          ((P (u + 1 / 2) p)⁻¹ * (u + 1 / 2 + p)⁻¹) =
          ((u + 1 / 2 + p) * (u + 1 / 2 + p)⁻¹) *
            (((u + p) * P u p) * (P (u + 1 / 2) p)⁻¹) by ring, hf, one_mul, ← H]
      rfl
  rw [h₁, h₂]
  calc
    _ = (P (u + p + e) p / P (u + p + e + 1 / 2) p) *
        ((u * P (u + 1) p / P (u + 1 / 2) p) / u) := by
      have hQ : (u * P (u + 1) p / P (u + 1 / 2) p) / u = P (u + 1) p / P (u + 1 / 2) p := by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hu]
      rw [hQ, div_mul_div_comm]
    _ = _ := by
      rw [← hP]
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- Evaluate the weighted sum of base coefficients. -/
private theorem weighted_baseCoefficient_eq {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0)
    {n k p e : ℕ} (hN : n = k + 2 * p + e) (he : e ≤ 1) :
    commonFactor (ℓ : ℂ) k * coefficientTerm (ℓ : ℂ) n k 0 *
        (P ((ℓ : ℂ) + n - p) p * P ((ℓ : ℂ) + k + 1) p /
          (P ((ℓ : ℂ) + n - p + 1 / 2) p * P ((ℓ : ℂ) + k + 1 / 2) p)) =
      (P (2 * (ℓ : ℂ) + 1) n / (n.factorial : ℂ)) * coefficient (ℓ : ℂ) n k := by
  let l : ℂ := ℓ
  let N := n - k
  let M := n + k
  let u := l + (k : ℂ)
  let K := (-1 : ℂ) ^ k * P l k / (P (2 * l) k * k.factorial * N.factorial)
  have hk : k ≤ n := by omega
  have hReg := parameter_regular ℓ hℓ h₀
  have hl₀ : l ≠ 0 := ofReal_ne_zero.mpr h₀
  have hRegU (j : ℕ) : u ≠ -j := by
    intro H
    apply hReg.1 (k + j)
    push_cast
    dsimp only [u, l] at H
    linear_combination H
  have hu₀ : u ≠ 0 := by simpa using hRegU 0
  have hHalf (j : ℕ) : P (l + 1 / 2) j ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp [l]; linarith) j
  have hOne (j : ℕ) : P (l + 1) j ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp [l]; linarith) j
  have hl (j : ℕ) : P l j ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hReg.1 j
  have hTwo (j : ℕ) : P (2 * l) j ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hReg.2 j
  have hU : P u N ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hRegU N
  have hUHalf : P (u + 1 / 2) N ≠ 0 := by
    apply pochhammer_ne_zero_of_re_pos
    simp only [u, l, add_re, ofReal_re, natCast_re, div_ofNat_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRatio : (l + n) / P (l + 1) n = l / P l n :=
    (div_eq_div_iff (hOne n) (hl n)).mpr (by linear_combination -pochhammer_shift l n)
  have hL : P l n = P l k * P u N := by
    dsimp only [u, N]
    rw [← pochhammer_add, Nat.add_sub_of_le hk]
  have hH : P (l + 1 / 2) n = P (l + 1 / 2) k * P (u + 1 / 2) N := by
    unfold u N
    rw [add_right_comm l, ← pochhammer_add, Nat.add_sub_of_le hk]
  have hTarget : (P (2 * l + 1) n / (n.factorial : ℂ)) * coefficient l n k =
      K * (P (2 * l + 1) M / P (l + 1) k) := by
    have H : P (2 * l + 1) n * P ((n : ℂ) + 2 * l + 1) k = P (2 * l + 1) M := by
      dsimp only [M]
      rw [pochhammer_add]
      congr 2
      ring
    calc
      _ = K * ((P (2 * l + 1) n * P ((n : ℂ) + 2 * l + 1) k) / P (l + 1) k) := by
        simp only [coefficient, factorial_reflect hk, K, N]
        field_simp [factorial_ne_zero n, factorial_ne_zero k, factorial_ne_zero (n - k),
          hOne k, hTwo k]
      _ = _ := by rw [H]
  have hBase : commonFactor l k * coefficientTerm l n k 0 =
      K * (P (2 * l) M * P (u + 1 / 2) N / (P l k * P u N)) := by
    calc
      _ = K * (P (2 * l) M * (P (l + 1 / 2) n / P (l + 1 / 2) k) *
          ((l + n) / P (l + 1) n) / l) := by
        simp only [commonFactor, coefficientTerm, K, M, N, Nat.mul_zero, Nat.sub_zero,
          pochhammer_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
          div_eq_mul_inv, mul_inv]
        ring
      _ = _ := by
        rw [hRatio, hL, hH, mul_div_cancel_left₀ _ (hHalf k)]
        field_simp [hl₀, hl k, hU]
  have hR : P (l + n - p) p * P (l + k + 1) p /
      (P (l + n - p + 1 / 2) p * P (l + k + 1 / 2) p) =
      (u + (N : ℂ) / 2) / u * (P u N / P (u + 1 / 2) N) := by
    have H : l + (n : ℂ) - p = u + p + e := by
      dsimp only [u]
      have hn : (n : ℂ) = (k : ℂ) + 2 * p + e := by exact_mod_cast hN
      rw [hn]
      ring
    rw [H]
    have hRe : -1 / 2 < u.re := by
      simp only [u, l, add_re, ofReal_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact dougall_ratio_eq hu₀ hRe (by dsimp only [N]; omega) he
  have hA : P (2 * l) M * (u + (N : ℂ) / 2) = l * P (2 * l + 1) M := by
    have H : u + (N : ℂ) / 2 = (2 * l + (M : ℂ)) / 2 := by
      simp only [u, N, M, Nat.cast_sub hk, Nat.cast_add]
      ring
    rw [H]
    linear_combination -(1 / 2 : ℂ) * pochhammer_shift (2 * l) M
  have hB : P l k * u = l * P (l + 1) k := by
    rw [mul_comm (P l k)]
    exact (pochhammer_shift l k).symm
  change commonFactor l k * coefficientTerm l n k 0 * _ = _
  rw [hTarget, hBase, hR]
  calc
    _ = K * ((P (2 * l) M * (u + (N : ℂ) / 2)) / (P l k * u)) := by
      rw [mul_assoc]
      congr 1
      have H (A B C D E : ℂ) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
          A * B / (C * D) * (E / u * (D / B)) = A * E / (C * u) := by
        field_simp [hB, hC, hD, hu₀]
      exact H _ _ _ _ _ hUHalf (hl k) hU
    _ = _ := by rw [hA, hB, mul_div_mul_left _ _ hl₀]

/-- Each square coefficient vanishes beyond its degree. -/
theorem squareCoefficient_eq_zero {ℓ : ℂ} {m k : ℕ} (hk : m < k) :
    squareCoefficient ℓ m k = 0 := by
  simp only [squareCoefficient, DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_right hk.not_ge,
    zero_mul, zero_div]

/-- Coefficientwise Askey–Gasper expansion into Clausen squares, away from the
removable value `ℓ=0`. -/
theorem sum_squareWeights_coefficient {ℓ : ℝ} (hℓ : -1 / 2 < ℓ) (h₀ : ℓ ≠ 0)
    {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ range (n / 2 + 1), squareWeight (ℓ : ℂ) n j *
        squareCoefficient (ℓ : ℂ) (n - 2 * j) k) =
      (P (2 * (ℓ : ℂ) + 1) n / (n.factorial : ℂ)) * coefficient (ℓ : ℂ) n k := by
  by_cases hn : n = 0
  · subst n
    have H : k = 0 := by omega
    subst k
    simp only [Nat.zero_div, zero_add, sum_range_one, squareWeight, coefficient,
      squareCoefficient, Nat.mul_zero, Nat.sub_zero, pochhammer_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let p := (n - k) / 2
  let e := (n - k) % 2
  have he : e ≤ 1 := by dsimp only [e]; omega
  have hN : n = k + 2 * p + e := by dsimp only [p, e]; omega
  have hs : range (p + 1) ⊆ range (n / 2 + 1) := by
    apply range_mono
    dsimp only [p]
    omega
  have hz (j : ℕ) (hj : j ∈ range (n / 2 + 1)) (hjp : j ∉ range (p + 1)) :
      squareWeight (ℓ : ℂ) n j * squareCoefficient (ℓ : ℂ) (n - 2 * j) k = 0 := by
    have hj₁ := Finset.mem_range.mp hj
    have hj₂ : p + 1 ≤ j := Nat.le_of_not_gt fun h => hjp (Finset.mem_range.mpr h)
    rw [squareCoefficient_eq_zero (by omega : n - 2 * j < k), mul_zero]
  rw [← sum_subset hs hz]
  calc
    _ = (commonFactor (ℓ : ℂ) k * coefficientTerm (ℓ : ℂ) n k 0) *
        ∑ j ∈ range (p + 1), VeryWellPoised.coefficient (-(ℓ : ℂ) - n)
          {1 / 2, 1 / 2 - (p : ℂ) - e, -(p : ℂ)} j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have H : j ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [weight_mul_squareCoefficient (by omega) (parameter_regular ℓ hℓ h₀).1,
        coefficientTerm_eq_wellPoised hℓ h₀ hn' hN he H, mul_assoc]
    _ = _ := by
      rw [reflected_dougall_parameters hℓ h₀ hN]
      exact weighted_baseCoefficient_eq hℓ h₀ hN he

end DLMF.Hypergeometric.AskeyGasper
