/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermite perturbation coefficients for large-`q` Mathieu eigenvalues

The angular equation in the coordinate `ξ = 2√h cos z` is the harmonic oscillator with
the perturbation `(ξ² ∂² + ξ ∂)/(4h)`. The perturbation has five nonzero diagonals in the
unnormalized Hermite basis. The coefficient recursion solves for the Hermite coefficients
and the scaled energy in powers of `1/h`. A kernel calculation verifies the six rational
energy polynomials in DLMF 28.8.1.
-/

open Polynomial

namespace DLMF.Mathieu.OscillatorExpansion

/-- Dense rational polynomial coefficients in increasing degree order. -/
private abbrev RationalCoefficients := List ℚ

/-- Addition of dense coefficient lists, padding by zeros. -/
private def addCoefficients (p q : RationalCoefficients) : RationalCoefficients :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) p q

/-- Subtraction of dense coefficient lists, padding by zeros. -/
private def subCoefficients (p q : RationalCoefficients) : RationalCoefficients :=
  List.zipWithAll (fun a b => a.getD 0 - b.getD 0) p q

/-- Scalar multiplication in the dense rational representation. -/
private def scaleCoefficients (a : ℚ) (p : RationalCoefficients) : RationalCoefficients :=
  p.map (a * ·)

/-- Polynomial multiplication by recursion on the first coefficient list. -/
private def mulCoefficients : RationalCoefficients → RationalCoefficients → RationalCoefficients
  | [], _ => []
  | a :: p, q => addCoefficients (scaleCoefficients a q) (0 :: mulCoefficients p q)

/-- Natural powers of a densely represented polynomial. -/
private def powCoefficients (p : RationalCoefficients) : ℕ → RationalCoefficients
  | 0 => [1]
  | n + 1 => mulCoefficients (powCoefficients p n) p

local infixl:65 " +ₚ " => addCoefficients
local infixl:65 " -ₚ " => subCoefficients
local infixl:70 " *ₚ " => mulCoefficients

/-- Interpretation of scalar multiplication in the polynomial ring. -/
private theorem polynomial_scale (a : ℚ) (p : RationalCoefficients) :
    ofCoeffList (scaleCoefficients a p) = C a * ofCoeffList p :=
  ofCoeffList_map_mul a p

/-- Interpretation of dense multiplication in the polynomial ring. -/
private theorem polynomial_mul (p q : RationalCoefficients) :
    ofCoeffList (p *ₚ q) = ofCoeffList p * ofCoeffList q := by
  induction p with
  | nil => simp [mulCoefficients]
  | cons a p ih =>
    rw [mulCoefficients, addCoefficients, ofCoeffList_zipWithAll_add, polynomial_scale,
      ofCoeffList_zero_cons, ih, ofCoeffList_cons]
    ring1

/-- Interpretation of dense powers in the polynomial ring. -/
private theorem polynomial_pow (p : RationalCoefficients) (n : ℕ) :
    ofCoeffList (powCoefficients p n) = ofCoeffList p ^ n := by
  induction n with
  | zero => simp [powCoefficients, ofCoeffList_cons]
  | succ n ih => rw [powCoefficients, polynomial_mul, ih, pow_succ]

/-- An entrywise zero difference certifies equality as polynomials. -/
private theorem polynomial_eq_of_all_sub_zero (p q : RationalCoefficients)
    (h : (subCoefficients p q).all (· == 0) = true) : ofCoeffList p = ofCoeffList q := by
  have hz (v : List ℚ) (hv : v.all (· == 0) = true) : ofCoeffList v = 0 := by
    induction v with
    | nil => simp
    | cons a v ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hv
      simp [ofCoeffList_cons, hv.1, ih hv.2]
  apply sub_eq_zero.mp
  simpa only [subCoefficients, ofCoeffList_zipWithAll_sub] using hz (subCoefficients p q) h

/-- An energy polynomial and the coefficient polynomial at each Hermite offset. -/
private abbrev Term := RationalCoefficients × (ℤ → RationalCoefficients)

/-- The zero energy and zero Hermite coefficient family. -/
private def zeroTerm : Term := ([], fun _ => [])

/-- Look up an order in a table of perturbation terms. -/
private def termAt (r : List Term) (k : ℕ) : Term := (r[k]?).getD zeroTerm

/-- The polynomial `m + s` expressing the Hermite index in terms of its offset. -/
private def offset (s : ℤ) : RationalCoefficients := [(s : ℚ), 1]

/-- The five nonzero diagonals of the oscillator perturbation in the Hermite basis. -/
private def perturbation (v : ℤ → RationalCoefficients) (s : ℤ) : RationalCoefficients :=
  scaleCoefficients (1 / 16) (v (s - 4)) +ₚ scaleCoefficients (1 / 8) (v (s - 2)) -ₚ
    scaleCoefficients (1 / 16) ((scaleCoefficients 2 (powCoefficients (offset s) 2) +ₚ
      scaleCoefficients 2 (offset s) +ₚ [1]) *ₚ v s) -ₚ
    scaleCoefficients (1 / 8) (offset (s + 2) *ₚ offset (s + 1) *ₚ v (s + 2)) +ₚ
    scaleCoefficients (1 / 16)
      (offset (s + 4) *ₚ offset (s + 3) *ₚ offset (s + 2) *ₚ offset (s + 1) *ₚ v (s + 4))

/-- The lower-order terms in the product of energy and mode series. -/
private def convolution (r : List Term) (k : ℕ) (s : ℤ) : RationalCoefficients :=
  (List.range k).foldr (fun j rest =>
    (termAt r (j + 1)).1 *ₚ (termAt r (k - j)).2 s +ₚ rest) []

/-- The table of terms through the given order, with the central mode fixed to leading order. -/
private def terms : ℕ → List Term
  | 0 => [([1 / 2, 1], fun s => if s = 0 then [1] else [])]
  | k + 1 =>
    let r := terms k
    let v := perturbation (termAt r k).2
    r ++ [(v 0, fun s : ℤ => if s = 0 then [] else
      scaleCoefficients (-((s : ℚ)⁻¹)) (v s -ₚ convolution r k s))]

/-- The last entry of the perturbation table at the given order. -/
private def term (k : ℕ) : Term := termAt (terms k) k

/-- The scaled energy polynomials given by DLMF 28.8.1. -/
private def expectedEnergy (j : ℕ) : RationalCoefficients :=
  let s : RationalCoefficients := [1, 2]
  match j with
  | 0 => [1 / 2, 1]
  | 1 => scaleCoefficients (-(1 / 2 ^ 5)) (powCoefficients s 2 +ₚ [1])
  | 2 => scaleCoefficients (-(1 / 2 ^ 9)) (powCoefficients s 3 +ₚ scaleCoefficients 3 s)
  | 3 => scaleCoefficients (-(1 / 2 ^ 14))
      (scaleCoefficients 5 (powCoefficients s 4) +ₚ
        scaleCoefficients 34 (powCoefficients s 2) +ₚ [9])
  | 4 => scaleCoefficients (-(1 / 2 ^ 19))
      (scaleCoefficients 33 (powCoefficients s 5) +ₚ
        scaleCoefficients 410 (powCoefficients s 3) +ₚ scaleCoefficients 405 s)
  | 5 => scaleCoefficients (-(1 / 2 ^ 22))
      (scaleCoefficients 63 (powCoefficients s 6) +ₚ scaleCoefficients 1260 (powCoefficients s 4) +ₚ
        scaleCoefficients 2943 (powCoefficients s 2) +ₚ [486])
  | 6 => scaleCoefficients (-(1 / 2 ^ 27))
      (scaleCoefficients 527 (powCoefficients s 7) +ₚ
        scaleCoefficients 15617 (powCoefficients s 5) +ₚ
        scaleCoefficients 69001 (powCoefficients s 3) +ₚ scaleCoefficients 41607 s)
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The rational recursion gives the scaled energy polynomials in DLMF 28.8.1. -/
private theorem energyCertificate (j : Fin 7) :
    ofCoeffList (term j).1 = ofCoeffList (expectedEnergy j) := by
  apply polynomial_eq_of_all_sub_zero
  have h : ∀ i : Fin 7, (subCoefficients (term i).1 (expectedEnergy i)).all (· == 0) = true := by
    decide +kernel
  exact h j

/-- The order-zero entry is included in the perturbation table. -/
private theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Previously computed terms remain unchanged when the table is extended. -/
private theorem termAt_terms (k j : ℕ) (hj : j ≤ k) : termAt (terms k) j = term j := by
  induction k with
  | zero => simp [Nat.eq_zero_of_le_zero hj]; rfl
  | succ k ih =>
    by_cases h : j ≤ k
    · unfold termAt terms
      rw [List.getElem?_append_left (by rw [terms_length]; omega)]
      exact ih h
    · have hEq : j = k + 1 := by omega
      subst j
      rfl

/-- The next perturbation entry is determined by the preceding table. -/
private theorem term_succ (k : ℕ) :
    term (k + 1) = ((perturbation (term k).2) 0, fun s : ℤ =>
      if s = 0 then [] else scaleCoefficients (-((s : ℚ)⁻¹))
        (perturbation (term k).2 s -ₚ convolution (terms k) k s)) := by
  unfold term
  change termAt (terms k ++ [_]) (k + 1) = _
  unfold termAt
  simp [terms_length]

/-- Evaluation of a dense rational polynomial at the real mode number. -/
private noncomputable def evaluate (m : ℕ) (p : RationalCoefficients) : ℝ :=
  aeval (m : ℝ) (ofCoeffList p)

/-- Evaluation commutes with dense coefficient addition. -/
private theorem evaluate_add (m : ℕ) (p q : RationalCoefficients) :
    evaluate m (p +ₚ q) = evaluate m p + evaluate m q := by
  simp [evaluate, addCoefficients, ofCoeffList_zipWithAll_add]

/-- Evaluation commutes with dense coefficient subtraction. -/
private theorem evaluate_sub (m : ℕ) (p q : RationalCoefficients) :
    evaluate m (p -ₚ q) = evaluate m p - evaluate m q := by
  simp [evaluate, subCoefficients, ofCoeffList_zipWithAll_sub]

/-- Evaluation commutes with dense coefficient multiplication. -/
private theorem evaluate_mul (m : ℕ) (p q : RationalCoefficients) :
    evaluate m (p *ₚ q) = evaluate m p * evaluate m q := by
  simp [evaluate, polynomial_mul]

/-- Evaluation commutes with scaling rational coefficients. -/
private theorem evaluate_scale (m : ℕ) (a : ℚ) (p : RationalCoefficients) :
    evaluate m (scaleCoefficients a p) = (a : ℝ) * evaluate m p := by
  simp [evaluate, polynomial_scale]

/-- Evaluation commutes with natural powers of rational polynomials. -/
private theorem evaluate_pow (m : ℕ) (p : RationalCoefficients) (k : ℕ) :
    evaluate m (powCoefficients p k) = evaluate m p ^ k := by
  simp [evaluate, polynomial_pow]

/-- Evaluation of the polynomial expressing a shifted Hermite index. -/
private theorem evaluate_offset (m : ℕ) (s : ℤ) :
    evaluate m (offset s) = (m : ℝ) + (s : ℝ) := by
  simp [evaluate, offset, ofCoeffList_cons, add_comm]

/-- Coefficients of the scaled energy in inverse powers of the large Mathieu parameter. -/
noncomputable def energyCoefficient (m k : ℕ) : ℝ := evaluate m (term k).1

/-- Hermite coefficient at the integer offset from the unperturbed mode. -/
noncomputable def modeCoefficient (m k : ℕ) (s : ℤ) : ℝ := evaluate m ((term k).2 s)

/-- The diagonal and off-diagonal action of the differential perturbation. -/
noncomputable def perturbationCoefficient (m : ℕ) (v : ℤ → ℝ) (s : ℤ) : ℝ :=
  let n := (m : ℝ) + s
  v (s - 4) / 16 + v (s - 2) / 8 - (2 * n ^ 2 + 2 * n + 1) / 16 * v s -
    (n + 2) * (n + 1) / 8 * v (s + 2) +
    (n + 4) * (n + 3) * (n + 2) * (n + 1) / 16 * v (s + 4)

/-- Evaluation of the five-diagonal operator on the rational coefficient table. -/
private theorem evaluate_perturbation (m k : ℕ) (s : ℤ) :
    evaluate m (perturbation (term k).2 s) =
      perturbationCoefficient m (modeCoefficient m k) s := by
  simp only [perturbation, perturbationCoefficient, modeCoefficient, evaluate_add,
    evaluate_sub, evaluate_scale, evaluate_mul, evaluate_pow, evaluate_offset]
  simp [evaluate, ofCoeffList_cons]
  ring1

/-- The real recurrence uses the same finite convolution as the rational table. -/
private theorem evaluate_convolution (m k : ℕ) (s : ℤ) :
    evaluate m (convolution (terms k) k s) =
      ∑ j ∈ Finset.range k, energyCoefficient m (j + 1) * modeCoefficient m (k - j) s := by
  let f (j : ℕ) := (termAt (terms k) (j + 1)).1 *ₚ (termAt (terms k) (k - j)).2 s
  have he (l : List ℕ) : evaluate m (l.foldr (fun j rest => f j +ₚ rest) []) =
      (l.map fun j => evaluate m (f j)).sum := by
    induction l with
    | nil => simp [evaluate]
    | cons j l ih => simp [evaluate_add, ih]
  change evaluate m ((List.range k).foldr (fun j rest => f j +ₚ rest) []) = _
  rw [he, ← List.sum_toFinset (fun j => evaluate m (f j)) List.nodup_range, List.toFinset_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  simp [f, termAt_terms k (j + 1) (by omega), termAt_terms k (k - j) (by omega),
    evaluate_mul, energyCoefficient, modeCoefficient]

/-- The unperturbed oscillator energy. -/
@[simp] theorem energyCoefficient_zero (m : ℕ) :
    energyCoefficient m 0 = (m : ℝ) + 1 / 2 := by
  simp [energyCoefficient, term, termAt, terms, evaluate, ofCoeffList_cons, add_comm]

/-- The unperturbed wave has only the central Hermite mode. -/
@[simp] theorem modeCoefficient_zero (m : ℕ) (s : ℤ) :
    modeCoefficient m 0 s = if s = 0 then 1 else 0 := by
  split_ifs with h
  · subst s; simp [modeCoefficient, term, termAt, terms, evaluate, ofCoeffList_cons]
  · simp [modeCoefficient, term, termAt, terms, evaluate, h]

/-- The central equation determines the next energy coefficient. -/
theorem energyCoefficient_succ (m k : ℕ) :
    energyCoefficient m (k + 1) = perturbationCoefficient m (modeCoefficient m k) 0 := by
  rw [energyCoefficient, term_succ, evaluate_perturbation]

/-- The off-central oscillator equations determine the next mode. -/
theorem modeCoefficient_succ (m k : ℕ) (s : ℤ) :
    modeCoefficient m (k + 1) s = if s = 0 then 0 else
      (∑ j ∈ Finset.range k, energyCoefficient m (j + 1) * modeCoefficient m (k - j) s -
        perturbationCoefficient m (modeCoefficient m k) s) / (s : ℝ) := by
  rw [modeCoefficient, term_succ]
  dsimp only
  split_ifs with hs
  · simp [evaluate]
  · rw [evaluate_scale, evaluate_sub, evaluate_perturbation, evaluate_convolution]
    push_cast
    ring1

/-- Combined diagonal and off-diagonal equations at the next order. -/
theorem modeCoefficient_relation (m k : ℕ) (s : ℤ) :
    (s : ℝ) * modeCoefficient m (k + 1) s +
      perturbationCoefficient m (modeCoefficient m k) s =
    ∑ j ∈ Finset.range (k + 1), energyCoefficient m (j + 1) * modeCoefficient m (k - j) s := by
  rw [Finset.sum_range_succ, modeCoefficient_succ]
  by_cases hs : s = 0
  · subst s
    simp [energyCoefficient_succ, add_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : 0 < k - j := by simpa [Finset.mem_range] using hj
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
    rw [hr, modeCoefficient_succ]
    simp
  · have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    simp only [hs, ite_false, Nat.sub_self, modeCoefficient_zero, mul_zero, add_zero]
    field_simp
    ring1

/-- The coefficients have finite support, fixed parity, and nonnegative index. -/
private theorem modeCoefficient_vanishes (m k : ℕ) (s : ℤ)
    (hs : s < -4 * (k : ℤ) ∨ 4 * (k : ℤ) < s ∨ s % 2 ≠ 0 ∨ (m : ℤ) + s < 0) :
    modeCoefficient m k s = 0 := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    cases k with
    | zero =>
      rw [modeCoefficient_zero, ite_eq_right]
      intro h
      subst s
      omega
    | succ k =>
      rw [modeCoefficient_succ]
      split_ifs with h
      · rfl
      have hsum : ∑ j ∈ Finset.range k,
          energyCoefficient m (j + 1) * modeCoefficient m (k - j) s = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' : j < k := Finset.mem_range.mp hj
        rw [ih (k - j) (by omega) s (by omega), mul_zero]
      have hself' : modeCoefficient m k s = 0 := ih k (by omega) s (by omega)
      have hl₁ : modeCoefficient m k (s - 4) = 0 := ih k (by omega) _ (by omega)
      have hl₂ : modeCoefficient m k (s - 2) = 0 := ih k (by omega) _ (by omega)
      rw [hsum, perturbationCoefficient, hself', hl₁, hl₂]
      by_cases hr₂ : (m : ℤ) + (s + 2) < 0 ∨ s + 2 < -4 * (k : ℤ) ∨
          4 * (k : ℤ) < s + 2 ∨ (s + 2) % 2 ≠ 0
      · rw [ih k (by omega) (s + 2) (by omega)]
        by_cases hr₄ : (m : ℤ) + (s + 4) < 0 ∨ s + 4 < -4 * (k : ℤ) ∨
            4 * (k : ℤ) < s + 4 ∨ (s + 4) % 2 ≠ 0
        · rw [ih k (by omega) (s + 4) (by omega)]
          simp
        · have hz : (m : ℤ) + s = -1 ∨ (m : ℤ) + s = -2 ∨
              (m : ℤ) + s = -3 ∨ (m : ℤ) + s = -4 := by omega
          have hz' : ((m : ℝ) + (s : ℝ) + 4) * ((m : ℝ) + (s : ℝ) + 3) *
              ((m : ℝ) + (s : ℝ) + 2) * ((m : ℝ) + (s : ℝ) + 1) = 0 := by
            have hzR : (m : ℝ) + (s : ℝ) = -1 ∨ (m : ℝ) + (s : ℝ) = -2 ∨
                (m : ℝ) + (s : ℝ) = -3 ∨ (m : ℝ) + (s : ℝ) = -4 := by exact_mod_cast hz
            rcases hzR with he | he | he | he <;> rw [he] <;> norm_num
          rw [hz']
          simp
      · have hz : (m : ℤ) + s = -1 ∨ (m : ℤ) + s = -2 := by omega
        have hz' : (m : ℝ) + (s : ℝ) = -1 ∨ (m : ℝ) + (s : ℝ) = -2 := by exact_mod_cast hz
        rcases hz' with he | he <;> rw [he] <;> norm_num

/-- Each perturbation step shifts the index by at most four. -/
theorem modeCoefficient_eq_zero_of_not_mem (m k : ℕ) {s : ℤ}
    (hs : s ∉ Finset.Icc (-4 * (k : ℤ)) (4 * (k : ℤ))) :
    modeCoefficient m k s = 0 := by
  apply modeCoefficient_vanishes
  rw [Finset.mem_Icc] at hs
  omega

/-- The Hermite indices retain the unperturbed parity. -/
theorem modeCoefficient_eq_zero_of_odd (m k : ℕ) {s : ℤ} (hs : s % 2 ≠ 0) :
    modeCoefficient m k s = 0 := modeCoefficient_vanishes m k s (by omega)

/-- The recursion does not introduce negative Hermite indices. -/
theorem modeCoefficient_eq_zero_of_neg_index (m k : ℕ) {s : ℤ} (hs : (m : ℤ) + s < 0) :
    modeCoefficient m k s = 0 := modeCoefficient_vanishes m k s (by omega)



/-- The scaled energy truncated after order six in the inverse parameter. -/
private noncomputable def energyApproximation (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7, t ^ k * energyCoefficient m k

/-- The finite energy sum in the closed form of DLMF 28.8.1. -/
private theorem energyApproximation_explicit (m : ℕ) (t : ℝ) :
    let s : ℝ := 2 * m + 1
    energyApproximation m t = s / 2 -
      (s ^ 2 + 1) / 2 ^ 5 * t - (s ^ 3 + 3 * s) / 2 ^ 9 * t ^ 2 -
      (5 * s ^ 4 + 34 * s ^ 2 + 9) / 2 ^ 14 * t ^ 3 -
      (33 * s ^ 5 + 410 * s ^ 3 + 405 * s) / 2 ^ 19 * t ^ 4 -
      (63 * s ^ 6 + 1260 * s ^ 4 + 2943 * s ^ 2 + 486) / 2 ^ 22 * t ^ 5 -
      (527 * s ^ 7 + 15617 * s ^ 5 + 69001 * s ^ 3 + 41607 * s) / 2 ^ 27 * t ^ 6 := by
  dsimp only
  have E (k : ℕ) (hk : k < 7) : energyCoefficient m k = evaluate m (expectedEnergy k) :=
    congrArg (fun p : ℚ[X] => (aeval (m : ℝ) p : ℝ)) (energyCertificate ⟨k, hk⟩)
  simp only [energyApproximation, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [E 0 (by omega), E 1 (by omega), E 2 (by omega), E 3 (by omega),
    E 4 (by omega), E 5 (by omega), E 6 (by omega)]
  simp only [expectedEnergy, evaluate_scale, evaluate_pow, evaluate_add]
  norm_num [evaluate, ofCoeffList_cons]
  ring1

end DLMF.Mathieu.OscillatorExpansion
