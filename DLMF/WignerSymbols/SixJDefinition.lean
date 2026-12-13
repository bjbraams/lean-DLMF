/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
import DLMF.WignerSymbols.FactorialHelpers
import DLMF.GeneralizedHypergeometric.ClearedTerminating
import DLMF.WignerSymbols.RacahPochhammer
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJHahn
import DLMF.WignerSymbols.ThreeJLadder
import Mathlib.Data.Nat.Choose.Cast

/-!
# Definition of the `6j` symbol (DLMF §34.4)

Admissibility, Racah's sum and the `₄F₃` form of the `6j` symbol.

## Main results

* `wigner6j_eq_sum_threeJ`: DLMF 34.4.1.
* `triangle_conditions_of_tetrahedron`: the triangle conditions are necessary for a
  tetrahedron with the six edges (DLMF §34.4).
* `wigner6j_eq_hyp4F3`: DLMF 34.4.3.

## Implementation notes

The `₄F₃` form 34.4.3 follows from Racah's sum 34.4.2, reflected about
`s = j₁ + j₃ + l₁ + l₃` and written as a terminating balanced `₄F₃(1)` with cleared denominators
(`DLMF.Hypergeometric.generalizedClearedFiniteHG`), by Whipple's transformation 16.4.14
(`DLMF.Hypergeometric.generalizedClearedFiniteHG_whipple`).

DLMF 34.4.1 is proved by ladder invariance. The contraction of three `3j` symbols on the right
of 34.5.23 is a multiple of the `3j` symbol `(j₁ j₂ j₃; m₁ m₂ m₃)`
(`eq_mul_wigner3j_of_ladderInvariant`, in `DLMF.WignerSymbols.ThreeJLadder`), and the factor
is the right side of 34.4.1 by 34.3.18. It is therefore enough to evaluate the contraction at
`(j₁, -j₂, j₂ - j₁)` (`contraction_point`). There it is a single sum over `k = l₃ - j₁ - m₂'` of a
Racah-type sum in a second index `t`; two Sheppard transformations of the `t`-sum, the
Chu–Vandermonde sum in `k` (`sum_neg_one_pow_factorial_mul_ratInvFactorial_int`) and one Whipple
transformation turn the double sum into Racah's sum 34.4.2 reflected about
`s = j₁ + j₂ + l₁ + l₂`.

The tetrahedron statement of §34.4 is formalized in its correct direction: the four triangle
conditions are necessary for the existence of a tetrahedron with the six edge lengths. DLMF's
converse ("except in degenerate cases … equivalent to the existence of a tetrahedron") fails:
for `{3 2 2; 3 2 2}` the four triads satisfy the triangle conditions and the symbol is `1/14`,
but the Cayley–Menger determinant is `-324 < 0`, so no Euclidean tetrahedron has these edges.
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-! ## Helpers -/

/-- Product of four square roots. -/
private lemma sqrt_mul_sqrt_mul_sqrt_mul_sqrt {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt x * Real.sqrt y * Real.sqrt z * Real.sqrt w = Real.sqrt (x * y * z * w) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hx]

/-- The product of the four triangle coefficients of a `6j` symbol as one square root. -/
lemma triangleDelta_mul_four (a b c d e f g h i k l m : ℚ) :
    triangleDelta a b c * triangleDelta d e f * triangleDelta g h i * triangleDelta k l m =
      Real.sqrt ((ratFactorial (a + b - c) * ratFactorial (a - b + c) * ratFactorial (-a + b + c) /
          ratFactorial (a + b + c + 1)) *
        (ratFactorial (d + e - f) * ratFactorial (d - e + f) * ratFactorial (-d + e + f) /
            ratFactorial (d + e + f + 1)) *
        (ratFactorial (g + h - i) * ratFactorial (g - h + i) * ratFactorial (-g + h + i) /
            ratFactorial (g + h + i + 1)) *
        (ratFactorial (k + l - m) * ratFactorial (k - l + m) * ratFactorial (-k + l + m) /
          ratFactorial (k + l + m + 1))) := by
  unfold triangleDelta
  exact sqrt_mul_sqrt_mul_sqrt_mul_sqrt (by unfold ratFactorial; positivity)
      (by unfold ratFactorial; positivity)
    (by unfold ratFactorial; positivity)

/-- The four triads of a `6j` symbol, as twelve nonnegative integers. -/
theorem isAdmissible6j_iff {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} :
    IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ↔
      IsNatQ (j₁ + j₂ - j₃) ∧ IsNatQ (j₁ - j₂ + j₃) ∧ IsNatQ (-j₁ + j₂ + j₃) ∧
      IsNatQ (j₁ + l₂ - l₃) ∧ IsNatQ (j₁ - l₂ + l₃) ∧ IsNatQ (-j₁ + l₂ + l₃) ∧
      IsNatQ (l₁ + j₂ - l₃) ∧ IsNatQ (l₁ - j₂ + l₃) ∧ IsNatQ (-l₁ + j₂ + l₃) ∧
      IsNatQ (l₁ + l₂ - j₃) ∧ IsNatQ (l₁ - l₂ + j₃) ∧ IsNatQ (-l₁ + l₂ + j₃) := by
  unfold IsAdmissible6j IsTriad
  tauto

set_option hygiene false in
/-- Close `IsNatQ e` by one of the hypotheses `h1`, …, `h12` up to `ring`. -/
macro "wigner_pick" : tactic => `(tactic| first
  | (apply IsNatQ.of_eq h1; ring1)
  | (apply IsNatQ.of_eq h2; ring1)
  | (apply IsNatQ.of_eq h3; ring1)
  | (apply IsNatQ.of_eq h4; ring1)
  | (apply IsNatQ.of_eq h5; ring1)
  | (apply IsNatQ.of_eq h6; ring1)
  | (apply IsNatQ.of_eq h7; ring1)
  | (apply IsNatQ.of_eq h8; ring1)
  | (apply IsNatQ.of_eq h9; ring1)
  | (apply IsNatQ.of_eq h10; ring1)
  | (apply IsNatQ.of_eq h11; ring1)
  | (apply IsNatQ.of_eq h12; ring1))

/-- The sum of 34.4.2 may be extended beyond `s = j₁ + j₂ + l₁ + l₂`. -/
theorem sum_racahTerm6j_extend {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃) (N : ℕ)
    (hN : ⌊j₁ + j₂ + l₁ + l₂⌋.toNat ≤ N) :
    ∑ s ∈ range (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s =
      ∑ s ∈ range (N + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s := by
  have hβ : IsNatQ (j₁ + j₂ + l₁ + l₂) :=
    (((h.1.1.add h.2.2.2.1).add h.1.2.1).add h.1.2.2).of_eq (by ring)
  apply Finset.sum_subset (range_subset_range.mpr (by omega))
  intro s _ hs'
  simp only [mem_range, not_lt] at hs'
  have hlt : (j₁ + j₂ + l₁ + l₂ : ℚ) < s := by
    rw [← hβ.floor_toNat]; exact_mod_cast (by omega : ⌊j₁ + j₂ + l₁ + l₂⌋.toNat < s)
  unfold racahTerm6j
  rw [ratInvFactorial_of_neg (x := j₁ + j₂ + l₁ + l₂ - s) (by linarith)]
  ring

/-! ## The contraction of three `3j` symbols at `(j₁, -j₂, j₂ - j₁)` -/

open DLMF.Hypergeometric in
/-- Racah's sum 34.4.2 reflected about `s = b₃ = j₃ + j₁ + l₃ + l₁` (`s = b₃ - k`, with
`A₁ = j₁ + j₂ + j₃`, `N₁ = b₃ - A₁`) is a terminating balanced `₄F₃(1)` with cleared
denominators. -/
private lemma sum_reflected_racahTerm6j_eq_cleared (A1 N1 N2 N3 N4 U Q : ℕ) :
    ∑ k ∈ range (N1 + 1), ((-1 : ℂ) ^ (A1 + N1 - k) * ((A1 + N1 + 1 - k).factorial : ℂ) *
      (ratInvFactorial ((N1 : ℚ) - k) : ℂ) * (ratInvFactorial ((N2 : ℚ) - k) : ℂ) *
      (ratInvFactorial ((N3 : ℚ) - k) : ℂ) * (ratInvFactorial ((N4 : ℚ) - k) : ℂ) *
      (ratInvFactorial ((((U : ℤ) - N1 : ℤ) : ℚ) + k) : ℂ) *
      (ratInvFactorial ((((Q : ℤ) - N1 : ℤ) : ℚ) + k) : ℂ) * (ratInvFactorial (k : ℚ) : ℂ)) =
    (-1) ^ A1 * (A1 + 1).factorial / (N1.factorial * N2.factorial * N3.factorial *
      N4.factorial * U.factorial * Q.factorial) *
      generalizedClearedFiniteHG N1 {-(N1 : ℂ), -(N3 : ℂ), -(N2 : ℂ), -(N4 : ℂ)}
        {-((A1 : ℂ) + N1 + 1), (U : ℂ) - N1 + 1, (Q : ℂ) - N1 + 1} := by
  rw [generalizedClearedFiniteHG, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ratInvFactorial_natCast_sub_natCast, ratInvFactorial_natCast_sub_natCast,
    ratInvFactorial_natCast_sub_natCast, ratInvFactorial_natCast_sub_natCast,
        ratInvFactorial_of_eq (x := (k : ℚ)) rfl,
    ratInvFactorial_intCast_add_natCast _ hk' (by omega),
        ratInvFactorial_intCast_add_natCast _ hk' (by omega),
    show ((U : ℤ) - N1 + N1).toNat = U by omega, show ((Q : ℤ) - N1 + N1).toNat = Q by omega,
    natCast_factorial_sub_eq_pochhammer (M := A1 + N1 + 1) hk' (by omega),
    show A1 + N1 + 1 - N1 = A1 + 1 by omega]
  have hsg : (-1 : ℂ) ^ A1 = (-1) ^ (A1 + N1 - k) * (-1) ^ (N1 - k) := by
    rw [← pow_add, show A1 + N1 - k + (N1 - k) = A1 + 2 * (N1 - k) by omega, pow_add, pow_mul]
    norm_num
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  rw [hsg]
  push_cast
  have e : (-1 : ℂ) ^ (k * 4) = 1 := by rw [pow_mul']; norm_num
  ring_nf
  rw [e, mul_one]


open DLMF.Hypergeometric in
/-- A Racah-type sum `∑_t (-1)^t / (t! (u-t)! (R-t)! (Q-t)! (N₁-u+t)! (N₂-u+t)!)` as a terminating
`₃F₂(1)` with cleared denominators. -/
private lemma sum_racah3_eq_cleared (u R Q N₁ N₂ : ℕ) :
    ∑ t ∈ range (u + 1), (-1 : ℂ) ^ t * (ratInvFactorial (t : ℚ) : ℂ) *
      (ratInvFactorial ((u : ℚ) - t) : ℂ) * (ratInvFactorial ((R : ℚ) - t) : ℂ) *
      (ratInvFactorial ((Q : ℚ) - t) : ℂ) *
      (ratInvFactorial ((((N₁ : ℤ) - u : ℤ) : ℚ) + t) : ℂ) *
      (ratInvFactorial ((((N₂ : ℤ) - u : ℤ) : ℚ) + t) : ℂ) =
    generalizedClearedFiniteHG u {-(u : ℂ), -(R : ℂ), -(Q : ℂ)}
        {(N₁ : ℂ) - u + 1, (N₂ : ℂ) - u + 1} /
      (u.factorial * R.factorial * Q.factorial * N₁.factorial * N₂.factorial) := by
  rw [generalizedClearedFiniteHG, sum_div]
  refine sum_congr rfl fun t ht => ?_
  have ht' : t ≤ u := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [ratInvFactorial_natCast_sub_natCast, ratInvFactorial_natCast_sub_natCast,
    ratInvFactorial_natCast_sub_natCast, ratInvFactorial_of_eq (x := (t : ℚ)) rfl,
    ratInvFactorial_intCast_add_natCast _ ht' (by omega),
    ratInvFactorial_intCast_add_natCast _ ht' (by omega),
    show ((N₁ : ℤ) - u + u).toNat = N₁ by omega, show ((N₂ : ℤ) - u + u).toNat = N₂ by omega]
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  push_cast
  have e : ((-1 : ℂ) ^ t) ^ 4 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  rw [div_eq_mul_inv _ (_ * _ : ℂ), div_eq_mul_inv _ (t.factorial : ℂ)]
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (pochhammer (-(u : ℂ)) t * pochhammer (-(R : ℂ)) t *
    pochhammer (-(Q : ℂ)) t * ((t.factorial : ℂ))⁻¹ *
    pochhammer ((N₁ : ℂ) - u + 1 + t) (u - t) * pochhammer ((N₂ : ℂ) - u + 1 + t) (u - t) *
    (u.factorial : ℂ)⁻¹ * (R.factorial : ℂ)⁻¹ * (Q.factorial : ℂ)⁻¹ * (N₁.factorial : ℂ)⁻¹ *
    (N₂.factorial : ℂ)⁻¹) * e

open DLMF.Hypergeometric in
/-- Two Sheppard transformations of the Racah-type sum of `sum_racah3_eq_cleared`, expanded:
the result depends on `N₁` only through one reciprocal factorial. -/
private lemma sum_racah3_eq_sheppard (u R Q N₁ N₂ : ℕ) :
    ∑ t ∈ range (u + 1), (-1 : ℂ) ^ t * (ratInvFactorial (t : ℚ) : ℂ) *
      (ratInvFactorial ((u : ℚ) - t) : ℂ) * (ratInvFactorial ((R : ℚ) - t) : ℂ) *
      (ratInvFactorial ((Q : ℚ) - t) : ℂ) *
      (ratInvFactorial ((((N₁ : ℤ) - u : ℤ) : ℚ) + t) : ℂ) *
      (ratInvFactorial ((((N₂ : ℤ) - u : ℤ) : ℚ) + t) : ℂ) =
    (∑ i ∈ range (u + 1), pochhammer (-(u : ℂ)) i * pochhammer ((N₁ : ℂ) - u + 1 + R) i *
      pochhammer ((N₁ : ℂ) - u + 1 + Q) i / i.factorial *
      pochhammer ((N₁ : ℂ) + N₂ + R + Q + 2 - 2 * u + i) (u - i) *
      (ratInvFactorial ((((N₁ : ℤ) - u : ℤ) : ℚ) + i) : ℂ)) /
      (u.factorial * R.factorial * Q.factorial * N₂.factorial) := by
  rw [sum_racah3_eq_cleared, generalizedClearedFiniteHG_sheppard,
    generalizedClearedFiniteHG_sheppard, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  rw [show ((-1 : ℂ) ^ 2) ^ u = 1 by norm_num, one_mul, generalizedClearedFiniteHG, sum_div,
    sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [ratInvFactorial_intCast_add_natCast _ hi' (by omega),
    show ((N₁ : ℤ) - u + u).toNat = N₁ by omega]
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  push_cast
  have hN : (N₁.factorial : ℂ) ≠ 0 := by exact_mod_cast N₁.factorial_ne_zero
  field_simp
  ring_nf

/-- Chu–Vandermonde in falling-factorial form:
`∑_k (-1)^k C(Q,k) M^{(k)} (A-k)! = (A-Q)! (A-M)^{(Q)}` for `Q, M ≤ A`. -/
theorem sum_neg_one_pow_choose_descFactorial_factorial :
    ∀ (Q A M : ℕ), Q ≤ A → M ≤ A →
    ∑ k ∈ range (Q + 1), (-1 : ℤ) ^ k * (Q.choose k : ℤ) * (M.descFactorial k : ℤ) *
      ((A - k).factorial : ℤ) = ((A - Q).factorial : ℤ) * ((A - M).descFactorial Q : ℤ) := by
  intro Q
  induction Q with
  | zero => intro A M _ _; simp
  | succ Q ih =>
    intro A M hQ hM
    obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    set f : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * (Q.choose k : ℤ) * (M.descFactorial k : ℤ) *
      ((A + 1 - k).factorial : ℤ) with hf
    have hF := ih (A + 1) M (by omega) hM
    have hext : ∑ k ∈ range (Q + 1 + 1), f k = ∑ k ∈ range (Q + 1), f k := by
      rw [sum_range_succ]; simp [hf, Nat.choose_succ_self]
    have hsplit : ∑ k ∈ range (Q + 1 + 1), (-1 : ℤ) ^ k * ((Q + 1).choose k : ℤ) *
        (M.descFactorial k : ℤ) * ((A + 1 - k).factorial : ℤ) =
        ∑ k ∈ range (Q + 1 + 1), f k -
        ∑ k ∈ range (Q + 1), (-1 : ℤ) ^ k * (Q.choose k : ℤ) *
          (M.descFactorial (k + 1) : ℤ) * ((A - k).factorial : ℤ) := by
      rw [sum_range_succ' _ (Q + 1), sum_range_succ' f (Q + 1), add_sub_right_comm,
        ← sub_eq_zero]
      simp only [hf, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add,
        show ∀ k, A + 1 - (k + 1) = A - k from fun k => by omega]
      rw [add_sub_add_right_eq_sub, sub_eq_zero]
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hsplit, hext, hF]
    rcases M with _ | M
    · simp only [Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero,
        zero_mul, sum_const_zero, sub_zero, Nat.sub_zero]
      have h1 := Nat.factorial_mul_descFactorial (show Q ≤ A + 1 by omega)
      have h2 := Nat.factorial_mul_descFactorial (show Q + 1 ≤ A + 1 by omega)
      exact_mod_cast h1.trans h2.symm
    · have h2 := ih A M (by omega) (by omega)
      have e : ∀ k, ((M + 1).descFactorial (k + 1) : ℤ) = (M + 1) * (M.descFactorial k : ℤ) := by
        intro k; rw [Nat.succ_descFactorial_succ]; push_cast; ring
      simp only [e]
      have : ∑ k ∈ range (Q + 1), (-1 : ℤ) ^ k * (Q.choose k : ℤ) * ((M + 1) *
          (M.descFactorial k : ℤ)) * ((A - k).factorial : ℤ) = (M + 1) *
          ∑ k ∈ range (Q + 1), (-1 : ℤ) ^ k * (Q.choose k : ℤ) * (M.descFactorial k : ℤ) *
          ((A - k).factorial : ℤ) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      rw [this, h2, show A + 1 - (Q + 1) = A - Q by omega, show A + 1 - (M + 1) = A - M by omega,
        Nat.descFactorial_succ, show A + 1 - Q = (A - Q) + 1 by omega, Nat.factorial_succ]
      rcases le_or_gt Q (A - M) with h | h
      · push_cast [Nat.cast_sub h, Nat.cast_sub (show M ≤ A by omega),
          Nat.cast_sub (show Q ≤ A by omega)]
        ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

/-- Chu–Vandermonde with reciprocal factorials:
`∑_{k ≤ Q} (-1)^k (A-k)! / (k! (Q-k)! (M-k)!) = (A-Q)! (A-M)^{(Q)} / (Q! M!)` for `Q, M ≤ A`. -/
theorem sum_neg_one_pow_factorial_mul_ratInvFactorial (Q A M : ℕ) (hQ : Q ≤ A) (hM : M ≤ A) :
    ∑ k ∈ range (Q + 1), (-1 : ℂ) ^ k * ((A - k).factorial : ℂ) *
      (ratInvFactorial (k : ℚ) : ℂ) * (ratInvFactorial ((Q : ℚ) - k) : ℂ) *
      (ratInvFactorial ((M : ℚ) - k) : ℂ) =
    ((A - Q).factorial : ℂ) * ((A - M).descFactorial Q : ℂ) /
      (Q.factorial * M.factorial) := by
  have h := sum_neg_one_pow_choose_descFactorial_factorial Q A M hQ hM
  have h' : ((∑ k ∈ range (Q + 1), (-1 : ℤ) ^ k * (Q.choose k : ℤ) * (M.descFactorial k : ℤ) *
      ((A - k).factorial : ℤ) : ℤ) : ℂ) = (((A - Q).factorial : ℤ) * ((A - M).descFactorial Q : ℤ)
      : ℤ) := by rw [h]
  push_cast at h'
  rw [← h', sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ Q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hQf : (Q.factorial : ℂ) ≠ 0 := by exact_mod_cast Q.factorial_ne_zero
  have hMf : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  rw [ratInvFactorial_of_eq (x := (k : ℚ)) rfl,
    ratInvFactorial_of_eq (x := (Q : ℚ) - k) (n := Q - k) (by push_cast [hk']; ring),
    Nat.cast_choose ℂ hk']
  rcases le_or_gt k M with hkM | hkM
  · rw [ratInvFactorial_of_eq (x := (M : ℚ) - k) (n := M - k) (by push_cast [hkM]; ring)]
    have hd : (M.descFactorial k : ℂ) = M.factorial / (M - k).factorial := by
      rw [eq_div_iff (by exact_mod_cast (M - k).factorial_ne_zero)]
      have := Nat.factorial_mul_descFactorial hkM
      exact_mod_cast (by linarith : M.descFactorial k * (M - k).factorial = M.factorial)
    rw [hd]
    push_cast
    field_simp
  · rw [ratInvFactorial_of_neg (x := (M : ℚ) - k) (by
      have : (M : ℚ) < k := by exact_mod_cast hkM
      linarith), Nat.descFactorial_eq_zero_iff_lt.mpr hkM]
    simp

open DLMF.Hypergeometric in
/-- The single sum left after the Chu–Vandermonde step, as a terminating balanced `₄F₃(1)`
with cleared denominators. -/
private lemma sum_eq_cleared_whipple (u p₁ p₂ u₂ q₂ q₃ r₂ r₃ E : ℕ) (h₄ : q₂ + u = r₂ + p₁)
    (h₅ : u + r₃ = q₃ + p₁) :
    ∑ i ∈ range (u + 1), pochhammer (-(u : ℂ)) i * pochhammer ((u₂ : ℂ) + 1) i *
      pochhammer ((p₂ : ℂ) + 1) i / i.factorial * pochhammer ((E : ℂ) + i) (u - i) *
      ((q₃ + p₁ - i).factorial : ℂ) * (ratInvFactorial ((((q₂ : ℤ) - p₁ : ℤ) : ℚ) + i) : ℂ) *
      (ratInvFactorial ((p₁ : ℚ) - i) : ℂ) =
      (-1) ^ u * r₃.factorial / (r₂.factorial * p₁.factorial) *
        generalizedClearedFiniteHG u {-(u : ℂ), -(p₁ : ℂ), (p₂ : ℂ) + 1, (u₂ : ℂ) + 1}
          {(q₂ : ℂ) - p₁ + 1, (E : ℂ), -((q₃ : ℂ) + p₁)} := by
  rw [generalizedClearedFiniteHG, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [ratInvFactorial_intCast_add_natCast _ hi' (by omega),
    show ((q₂ : ℤ) - p₁ + u).toNat = r₂ by omega, ratInvFactorial_natCast_sub_natCast,
    natCast_factorial_sub_eq_pochhammer (M := q₃ + p₁) hi' (by omega),
    show q₃ + p₁ - u = r₃ by omega]
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  have hs : (-1 : ℂ) ^ u = (-1) ^ (u - i) * (-1) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [hs]
  push_cast
  ring

open DLMF.Hypergeometric in
/-- The single sum left after the Chu–Vandermonde step is, by Whipple's transformation, a multiple
of Racah's sum reflected about `s = A₁ + u` (`A₁ = j₁ + j₂ + j₃`, `u = l₁ + l₂ - j₃`). -/
private lemma sum_whipple_racah (u p₁ p₂ u₂ q₁ q₂ q₃ r₁ r₂ r₃ E A₁ : ℕ)
    (h₁ : q₁ + q₂ = p₁ + p₂) (h₂ : r₁ + q₂ = p₁ + u₂) (h₃ : p₁ + E = A₁ + 2)
    (h₄ : q₂ + u = r₂ + p₁) (h₅ : u + r₃ = q₃ + p₁) (h₆ : p₁ + p₂ + u₂ + q₃ + 2 = q₂ + E + u) :
    ∑ i ∈ range (u + 1), pochhammer (-(u : ℂ)) i * pochhammer ((u₂ : ℂ) + 1) i *
      pochhammer ((p₂ : ℂ) + 1) i / i.factorial * pochhammer ((E : ℂ) + i) (u - i) *
      ((q₃ + p₁ - i).factorial : ℂ) * (ratInvFactorial ((((q₂ : ℤ) - p₁ : ℤ) : ℚ) + i) : ℂ) *
      (ratInvFactorial ((p₁ : ℚ) - i) : ℂ) =
    (-1) ^ (u + A₁) * (r₃.factorial * u.factorial * q₁.factorial * r₁.factorial * q₃.factorial /
      (A₁ + 1).factorial : ℂ) *
      ∑ k ∈ range (u + 1), ((-1 : ℂ) ^ (A₁ + u - k) * ((A₁ + u + 1 - k).factorial : ℂ) *
        (ratInvFactorial ((u : ℚ) - k) : ℂ) * (ratInvFactorial ((q₁ : ℚ) - k) : ℂ) *
        (ratInvFactorial ((p₁ : ℚ) - k) : ℂ) * (ratInvFactorial ((r₁ : ℚ) - k) : ℂ) *
        (ratInvFactorial ((((q₃ : ℤ) - u : ℤ) : ℚ) + k) : ℂ) *
        (ratInvFactorial ((((r₂ : ℤ) - u : ℤ) : ℚ) + k) : ℂ) * (ratInvFactorial (k : ℚ) : ℂ)) := by
  rw [sum_reflected_racahTerm6j_eq_cleared]
  have hW := generalizedClearedFiniteHG_whipple u (-(p₁ : ℂ)) ((p₂ : ℂ) + 1) ((u₂ : ℂ) + 1)
    ((q₂ : ℂ) - p₁ + 1) (E : ℂ) (-((q₃ : ℂ) + p₁)) (by
      have : ((-(p₁ : ℤ)) + (p₂ + 1) + (u₂ + 1) - u + 1 : ℤ) = (q₂ - p₁ + 1) + E + -(q₃ + p₁) := by
        omega
      exact_mod_cast this)
  have e1 : (q₂ : ℂ) - p₁ + 1 - ((p₂ : ℂ) + 1) = -(q₁ : ℂ) := by
    have : ((q₂ : ℤ) - p₁ + 1 - (p₂ + 1) : ℤ) = -q₁ := by omega
    exact_mod_cast this
  have e2 : (q₂ : ℂ) - p₁ + 1 - ((u₂ : ℂ) + 1) = -(r₁ : ℂ) := by
    have : ((q₂ : ℤ) - p₁ + 1 - (u₂ + 1) : ℤ) = -r₁ := by omega
    exact_mod_cast this
  have e3 : -(p₁ : ℂ) - E - u + 1 = -((A₁ : ℂ) + u + 1) := by
    have : (-(p₁ : ℤ) - E - u + 1 : ℤ) = -(A₁ + u + 1) := by omega
    exact_mod_cast this
  have e4 : -(p₁ : ℂ) - -((q₃ : ℂ) + p₁) - u + 1 = (q₃ : ℂ) - u + 1 := by ring
  have e5 : (q₂ : ℂ) - p₁ + 1 = (r₂ : ℂ) - u + 1 := by
    have : ((q₂ : ℤ) - p₁ + 1 : ℤ) = r₂ - u + 1 := by omega
    exact_mod_cast this
  rw [e1, e2, e3, e4] at hW
  rw [sum_eq_cleared_whipple u p₁ p₂ u₂ q₂ q₃ r₂ r₃ E h₄ h₅, hW, e5]
  simp only [Multiset.insert_eq_cons]
  have hp : ((r₂ : ℂ) - u + 1) ::ₘ {(q₃ : ℂ) - u + 1} = ((q₃ : ℂ) - u + 1) ::ₘ {(r₂ : ℂ) - u + 1} :=
    Multiset.pair_comm _ _
  rw [Multiset.cons_swap ((r₂ : ℂ) - u + 1), hp]
  have h1 : (r₂.factorial : ℂ) ≠ 0 := by exact_mod_cast r₂.factorial_ne_zero
  have h2 : (p₁.factorial : ℂ) ≠ 0 := by exact_mod_cast p₁.factorial_ne_zero
  have h3 : ((A₁ + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (A₁ + 1).factorial_ne_zero
  have h4 : (u.factorial : ℂ) ≠ 0 := by exact_mod_cast u.factorial_ne_zero
  have h5 : (q₁.factorial : ℂ) ≠ 0 := by exact_mod_cast q₁.factorial_ne_zero
  have h6 : (r₁.factorial : ℂ) ≠ 0 := by exact_mod_cast r₁.factorial_ne_zero
  have h7 : (q₃.factorial : ℂ) ≠ 0 := by exact_mod_cast q₃.factorial_ne_zero
  have hs : (-1 : ℂ) ^ (u + A₁) * (-1) ^ A₁ = (-1) ^ u := by
    rw [← pow_add, show u + A₁ + A₁ = u + 2 * A₁ by ring, pow_add, pow_mul]; norm_num
  have key : (-1 : ℂ) ^ (u + A₁) * (r₃.factorial * u.factorial * q₁.factorial * r₁.factorial *
      q₃.factorial / (A₁ + 1).factorial : ℂ) * ((-1) ^ A₁ * (A₁ + 1).factorial /
      (u.factorial * q₁.factorial * p₁.factorial * r₁.factorial * q₃.factorial * r₂.factorial)) =
      (-1) ^ u * r₃.factorial / (r₂.factorial * p₁.factorial) := by
    rw [← hs]
    field_simp
  rw [← mul_assoc, key]

/-- A falling factorial with a reciprocal factorial: `n^{(k)} = n! / (n-k)!`, `0` for `k > n`. -/
theorem descFactorial_eq_factorial_mul_ratInvFactorial (n k : ℕ) :
    (n.descFactorial k : ℂ) = n.factorial * (ratInvFactorial ((n : ℚ) - k) : ℂ) := by
  rcases le_or_gt k n with h | h
  · rw [ratInvFactorial_of_eq (n := n - k) (by push_cast [h]; ring)]
    have := Nat.factorial_mul_descFactorial h
    have h0 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
    push_cast
    rw [eq_mul_inv_iff_mul_eq₀ h0, ← this]
    push_cast
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, ratInvFactorial_of_neg (by
      have : (n : ℚ) < k := by exact_mod_cast h
      linarith)]
    simp

open DLMF.Hypergeometric in
/-- One summand of the double sum: the Racah-type sum in `t` after two Sheppard
transformations; the factorials `(q₁+k)!`, `(r₁+k)!` cancel. -/
private lemma racah3_term_eq (u p₂ u₂ q₁ q₃ r₁ r₂ E k : ℕ)
    (h₁ : r₂ + q₁ = u + p₂) (h₂ : r₂ + r₁ = u + u₂) (h₃ : r₂ + q₃ + r₁ + q₁ + 2 = E + 2 * u)
    (hk : k ≤ q₃) :
    ((q₁ + k).factorial : ℂ) * ((r₁ + k).factorial : ℂ) *
      ∑ t ∈ range (u + 1), (-1 : ℂ) ^ t * (ratInvFactorial (t : ℚ) : ℂ) *
        (ratInvFactorial ((u : ℚ) - t) : ℂ) * (ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) : ℂ) *
        (ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) : ℂ) *
        (ratInvFactorial ((((r₂ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ) *
        (ratInvFactorial ((((q₃ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ) =
    (ratInvFactorial ((q₃ : ℚ) - k) : ℂ) / u.factorial *
      ∑ i ∈ range (u + 1), pochhammer (-(u : ℂ)) i * pochhammer ((u₂ : ℂ) + 1) i *
        pochhammer ((p₂ : ℂ) + 1) i / i.factorial * pochhammer ((E : ℂ) + i) (u - i) *
        (ratInvFactorial ((((r₂ : ℤ) - u : ℤ) : ℚ) + i - k) : ℂ) := by
  rcases le_or_gt k r₂ with hkr | hkr
  · have e1 : ∀ t : ℕ, ((((r₂ : ℤ) - u - k : ℤ) : ℚ) + t) =
        (((((r₂ - k : ℕ) : ℤ) - u : ℤ) : ℚ) + t) :=
      fun t => by push_cast [Nat.cast_sub hkr]; ring
    have e2 : ∀ t : ℕ, ((((q₃ : ℤ) - u - k : ℤ) : ℚ) + t) =
        (((((q₃ - k : ℕ) : ℤ) - u : ℤ) : ℚ) + t) :=
      fun t => by push_cast [Nat.cast_sub hk]; ring
    simp only [e1, e2]
    rw [sum_racah3_eq_sheppard, ratInvFactorial_of_eq (x := (q₃ : ℚ) - k) (n := q₃ - k)
      (by push_cast [Nat.cast_sub hk]; ring)]
    have p1 : ((r₂ - k : ℕ) : ℂ) - u + 1 + ((r₁ + k : ℕ) : ℂ) = (u₂ : ℂ) + 1 := by
      push_cast [Nat.cast_sub hkr]
      have : (r₂ : ℂ) + r₁ = u + u₂ := by exact_mod_cast h₂
      linear_combination this
    have p2 : ((r₂ - k : ℕ) : ℂ) - u + 1 + ((q₁ + k : ℕ) : ℂ) = (p₂ : ℂ) + 1 := by
      push_cast [Nat.cast_sub hkr]
      have : (r₂ : ℂ) + q₁ = u + p₂ := by exact_mod_cast h₁
      linear_combination this
    have p3 : ∀ i : ℕ, ((r₂ - k : ℕ) : ℂ) + ((q₃ - k : ℕ) : ℂ) + ((r₁ + k : ℕ) : ℂ) +
        ((q₁ + k : ℕ) : ℂ) + 2 - 2 * u + i = (E : ℂ) + i := fun i => by
      push_cast [Nat.cast_sub hkr, Nat.cast_sub hk]
      have : (r₂ : ℂ) + q₃ + r₁ + q₁ + 2 = E + 2 * u := by exact_mod_cast h₃
      linear_combination this
    have p4 : ∀ i : ℕ, (((((r₂ - k : ℕ) : ℤ) - u : ℤ) : ℚ) + i) =
        ((((r₂ : ℤ) - u : ℤ) : ℚ) + i - k) := fun i => by push_cast [Nat.cast_sub hkr]; ring
    simp only [p1, p2, p3, p4]
    have h0 : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
    have a1 := h0 (q₁ + k)
    have a2 := h0 (r₁ + k)
    have a3 := h0 u
    have a4 := h0 (q₃ - k)
    push_cast
    generalize (∑ x ∈ range (u + 1), _ : ℂ) = S
    field_simp
  · have z1 : ∀ t ∈ range (u + 1), (ratInvFactorial ((((r₂ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ) = 0 :=
      fun t ht => by
        have ht' : t ≤ u := Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [ratInvFactorial_of_neg]
        · simp
        · have : (r₂ : ℚ) < k := by exact_mod_cast hkr
          have : (t : ℚ) ≤ u := by exact_mod_cast ht'
          push_cast; linarith
    have z2 : ∀ i ∈ range (u + 1), (ratInvFactorial ((((r₂ : ℤ) - u : ℤ) : ℚ) + i - k) : ℂ) = 0 :=
      fun i hi => by
        have hi' : i ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [ratInvFactorial_of_neg]
        · simp
        · have : (r₂ : ℚ) < k := by exact_mod_cast hkr
          have : (i : ℚ) ≤ u := by exact_mod_cast hi'
          push_cast; linarith
    rw [sum_eq_zero fun t ht => by rw [z1 t ht]; ring,
      sum_eq_zero fun i hi => by rw [z2 i hi]; ring]
    simp

/-- Chu–Vandermonde with an integer lower parameter `m ≤ A` (both sides vanish for `m < 0`). -/
theorem sum_neg_one_pow_factorial_mul_ratInvFactorial_int (Q A : ℕ) (m : ℤ) (hQ : Q ≤ A)
    (hm : m ≤ A) :
    ∑ k ∈ range (Q + 1), (-1 : ℂ) ^ k * ((A - k).factorial : ℂ) *
      (ratInvFactorial (k : ℚ) : ℂ) * (ratInvFactorial ((Q : ℚ) - k) : ℂ) *
      (ratInvFactorial ((m : ℚ) - k) : ℂ) =
    ((A - Q).factorial : ℂ) / Q.factorial * (((A : ℤ) - m).toNat.factorial : ℂ) *
      (ratInvFactorial (m : ℚ) : ℂ) * (ratInvFactorial ((A : ℚ) - m - Q) : ℂ) := by
  rcases lt_or_ge m 0 with h0 | h0
  · rw [ratInvFactorial_of_neg (x := (m : ℚ)) (by exact_mod_cast h0), sum_eq_zero]
    · simp
    · intro k _
      rw [ratInvFactorial_of_neg (x := (m : ℚ) - k)]
      · simp
      · have : (m : ℚ) < 0 := by exact_mod_cast h0
        have : (0 : ℚ) ≤ k := by positivity
        linarith
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, (Int.toNat_of_nonneg h0).symm⟩
    have hM : M ≤ A := by exact_mod_cast hm
    have e : ∀ k : ℕ, ((M : ℤ) : ℚ) - k = (M : ℚ) - k := fun k => by push_cast; ring
    simp only [e]
    rw [sum_neg_one_pow_factorial_mul_ratInvFactorial Q A M hQ hM,
      descFactorial_eq_factorial_mul_ratInvFactorial, show ((A : ℤ) - M).toNat = A - M by omega,
      show (((M : ℤ) : ℚ)) = (M : ℚ) by push_cast; ring,
      show (A : ℚ) - M - Q = ((A - M : ℕ) : ℚ) - Q by push_cast [hM]; ring]
    simp only [ratInvFactorial_natCast]
    have h1 : (Q.factorial : ℂ) ≠ 0 := by exact_mod_cast Q.factorial_ne_zero
    have h2 : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
    push_cast
    field_simp

open DLMF.Hypergeometric in
/-- The double sum of the 3j contraction at the stretched point: interchange, Chu–Vandermonde
in `k`, then Whipple, give Racah's 6j sum reflected about `s = A₁ + u`. -/
private lemma double_sum_eq_racah (u p₁ p₂ u₂ q₁ q₂ q₃ r₁ r₂ r₃ E A₁ L : ℕ)
    (h₁ : q₁ + q₂ = p₁ + p₂) (h₂ : r₁ + q₂ = p₁ + u₂) (h₃ : p₁ + E = A₁ + 2)
    (h₄ : q₂ + u = r₂ + p₁) (h₅ : u + r₃ = q₃ + p₁) (h₆ : p₁ + p₂ + u₂ + q₃ + 2 = q₂ + E + u)
    (hL : L = q₂ + q₃) :
    ∑ k ∈ range (q₃ + 1), (-1 : ℂ) ^ k * ((L - k).factorial : ℂ) * (ratInvFactorial (k : ℚ) : ℂ) *
      (((q₁ + k).factorial : ℂ) * ((r₁ + k).factorial : ℂ) *
      ∑ t ∈ range (u + 1), (-1 : ℂ) ^ t * (ratInvFactorial (t : ℚ) : ℂ) *
        (ratInvFactorial ((u : ℚ) - t) : ℂ) * (ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) : ℂ) *
        (ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) : ℂ) *
        (ratInvFactorial ((((r₂ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ) *
        (ratInvFactorial ((((q₃ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ)) =
    (-1) ^ (u + A₁) * (q₂.factorial * r₃.factorial * q₁.factorial * r₁.factorial /
      (A₁ + 1).factorial : ℂ) *
      ∑ k ∈ range (u + 1), ((-1 : ℂ) ^ (A₁ + u - k) * ((A₁ + u + 1 - k).factorial : ℂ) *
        (ratInvFactorial ((u : ℚ) - k) : ℂ) * (ratInvFactorial ((q₁ : ℚ) - k) : ℂ) *
        (ratInvFactorial ((p₁ : ℚ) - k) : ℂ) * (ratInvFactorial ((r₁ : ℚ) - k) : ℂ) *
        (ratInvFactorial ((((q₃ : ℤ) - u : ℤ) : ℚ) + k) : ℂ) *
        (ratInvFactorial ((((r₂ : ℤ) - u : ℤ) : ℚ) + k) : ℂ) * (ratInvFactorial (k : ℚ) : ℂ)) := by
  set T : ℕ → ℂ := fun i => pochhammer (-(u : ℂ)) i * pochhammer ((u₂ : ℂ) + 1) i *
    pochhammer ((p₂ : ℂ) + 1) i / i.factorial * pochhammer ((E : ℂ) + i) (u - i) with hT
  have step1 : ∀ k ∈ range (q₃ + 1), (-1 : ℂ) ^ k * ((L - k).factorial : ℂ) *
      (ratInvFactorial (k : ℚ) : ℂ) *
      (((q₁ + k).factorial : ℂ) * ((r₁ + k).factorial : ℂ) *
      ∑ t ∈ range (u + 1), (-1 : ℂ) ^ t * (ratInvFactorial (t : ℚ) : ℂ) *
        (ratInvFactorial ((u : ℚ) - t) : ℂ) * (ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) : ℂ) *
        (ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) : ℂ) *
        (ratInvFactorial ((((r₂ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ) *
        (ratInvFactorial ((((q₃ : ℤ) - u - k : ℤ) : ℚ) + t) : ℂ)) =
      ∑ i ∈ range (u + 1), T i / u.factorial * ((-1 : ℂ) ^ k * ((L - k).factorial : ℂ) *
        (ratInvFactorial (k : ℚ) : ℂ) * (ratInvFactorial ((q₃ : ℚ) - k) : ℂ) *
        (ratInvFactorial (((((r₂ : ℤ) - u + i : ℤ)) : ℚ) - k) : ℂ)) := by
    intro k hk
    have hk' : k ≤ q₃ := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [racah3_term_eq u p₂ u₂ q₁ q₃ r₁ r₂ E k (by omega) (by omega) (by omega) hk', mul_sum,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show ((((r₂ : ℤ) - u + i : ℤ)) : ℚ) - k = (((r₂ : ℤ) - u : ℤ) : ℚ) + i - k by
      push_cast; ring]
    ring
  rw [sum_congr rfl step1, sum_comm]
  have step2 : ∀ i ∈ range (u + 1), ∑ k ∈ range (q₃ + 1), T i / u.factorial *
      ((-1 : ℂ) ^ k * ((L - k).factorial : ℂ) *
        (ratInvFactorial (k : ℚ) : ℂ) * (ratInvFactorial ((q₃ : ℚ) - k) : ℂ) *
        (ratInvFactorial (((((r₂ : ℤ) - u + i : ℤ)) : ℚ) - k) : ℂ)) =
      q₂.factorial / (q₃.factorial * u.factorial) * (T i * ((q₃ + p₁ - i).factorial : ℂ) *
        (ratInvFactorial ((((q₂ : ℤ) - p₁ : ℤ) : ℚ) + i) : ℂ) *
        (ratInvFactorial ((p₁ : ℚ) - i) : ℂ)) := by
    intro i hi
    have hi' : i ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [← mul_sum, sum_neg_one_pow_factorial_mul_ratInvFactorial_int q₃ L _ (by omega)
      (by omega), show L - q₃ = q₂ by omega,
      show ((L : ℤ) - (r₂ - u + i)).toNat = q₃ + p₁ - i by omega,
      show ((((r₂ : ℤ) - u + i : ℤ)) : ℚ) = (((q₂ : ℤ) - p₁ : ℤ) : ℚ) + i by
        push_cast; have : (q₂ : ℚ) + u = r₂ + p₁ := by exact_mod_cast h₄
        linarith,
      show (L : ℚ) - ((((q₂ : ℤ) - p₁ : ℤ) : ℚ) + i) - q₃ = (p₁ : ℚ) - i by
        push_cast; have : (q₂ : ℚ) + u = r₂ + p₁ := by exact_mod_cast h₄
        have : (L : ℚ) = q₂ + q₃ := by exact_mod_cast hL
        linarith]
    have a1 : (q₃.factorial : ℂ) ≠ 0 := by exact_mod_cast q₃.factorial_ne_zero
    have a2 : (u.factorial : ℂ) ≠ 0 := by exact_mod_cast u.factorial_ne_zero
    field_simp
  rw [sum_congr rfl step2, ← mul_sum, hT, sum_whipple_racah u p₁ p₂ u₂ q₁ q₂ q₃ r₁ r₂ r₃ E A₁
    h₁ h₂ h₃ h₄ h₅ h₆]
  have a1 : (q₃.factorial : ℂ) ≠ 0 := by exact_mod_cast q₃.factorial_ne_zero
  have a2 : (u.factorial : ℂ) ≠ 0 := by exact_mod_cast u.factorial_ne_zero
  generalize (∑ k ∈ range (u + 1), _ : ℂ) = S
  field_simp

/-- Racah's sum 34.2.4 has the single term `s = 0` when `m₁ = j₁`. -/
theorem sum_racahTerm3j_of_m₁_eq (a b c x : ℚ) (n : ℕ) :
    ∑ s ∈ range (n + 1), racahTerm3j a b c a x s = racahTerm3j a b c a x 0 := by
  rw [sum_range_succ', sum_eq_zero, zero_add]
  intro s _
  unfold racahTerm3j
  rw [ratInvFactorial_of_neg (x := a - a - ((s + 1 : ℕ) : ℚ)) (by push_cast; linarith)]
  ring

/-- Racah's sum 34.2.4 has the single term `s = 0` when `m₂ = -j₂`. -/
theorem sum_racahTerm3j_of_m₂_eq (a b c x : ℚ) (n : ℕ) :
    ∑ s ∈ range (n + 1), racahTerm3j a b c x (-b) s = racahTerm3j a b c x (-b) 0 := by
  rw [sum_range_succ', sum_eq_zero, zero_add]
  intro s _
  unfold racahTerm3j
  rw [ratInvFactorial_of_neg (x := b + -b - ((s + 1 : ℕ) : ℚ)) (by push_cast; linarith)]
  ring

/-- Three square roots whose radicands multiply to `Z² W`. -/
theorem sqrt_mul_sqrt_mul_sqrt_eq_mul_sqrt {a b c Z W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z)
    (h : a * b * c = Z ^ 2 * W) : Real.sqrt a * Real.sqrt b * Real.sqrt c = Z * Real.sqrt W := by
  rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb), h, Real.sqrt_mul (sq_nonneg Z),
    Real.sqrt_sq hZ]

/-- `(-1)^a = (-1)^n` for `a = n + 2m`. -/
theorem neg_one_zpow_eq_pow (a : ℤ) (n : ℕ) (m : ℤ) (h : a = n + 2 * m) :
    (-1 : ℝ) ^ a = (-1) ^ n := by
  rw [h, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
  norm_num

/-- The `s = 0` term of Racah's sum for `(j₁ l₂ l₃; j₁, x, -j₁-x)`, `x = l₃ - j₁ - k`. -/
private lemma racahTerm3j_contraction_top {j₁ l₂ l₃ x : ℚ} {q₁ q₂ q₃ k : ℕ}
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₂ : j₁ - l₂ + l₃ = q₂) (hq₃ : -j₁ + l₂ + l₃ = q₃) (hk : k ≤ q₃)
    (hx : x = l₃ - j₁ - k) :
    racahTerm3j j₁ l₂ l₃ j₁ x 0 = ((q₁.factorial : ℝ))⁻¹ * ((q₃ - k).factorial : ℝ)⁻¹ *
      (q₂.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
  have c1 : ((q₃ - k : ℕ) : ℚ) = q₃ - k := by push_cast [hk]; ring
  unfold racahTerm3j
  simp only [Nat.cast_zero, sub_zero, add_zero, pow_zero, one_mul, ratInvFactorial_zero]
  rw [ratInvFactorial_of_eq hq₁, ratInvFactorial_of_eq (x := j₁ - j₁) (n := 0) (by simp),
    ratInvFactorial_of_eq (x := l₂ + x) (n := q₃ - k) (by rw [c1]; linarith),
    ratInvFactorial_of_eq (x := l₃ - l₂ + j₁) (n := q₂) (by linarith),
    ratInvFactorial_of_eq (x := l₃ - j₁ - x) (n := k) (by linarith)]
  simp

/-- The `s = 0` term of Racah's sum for `(l₁ j₂ l₃; -m₁', -j₂, m₃')` in the contraction. -/
private lemma racahTerm3j_contraction_bottom {j₁ j₂ l₁ l₃ x : ℚ} {r₁ r₂ r₃ k : ℕ}
    (hr₁ : l₁ + j₂ - l₃ = r₁) (hr₂ : l₁ - j₂ + l₃ = r₂) (hr₃ : -l₁ + j₂ + l₃ = r₃) (hk : k ≤ r₂)
    (hx : x = l₃ - j₁ - k) :
    racahTerm3j l₁ j₂ l₃ (-(j₁ - j₂ + x)) (-j₂) 0 = ((r₁.factorial : ℝ))⁻¹ *
      ((r₂ - k).factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (r₃.factorial : ℝ)⁻¹ := by
  have c2 : ((r₂ - k : ℕ) : ℚ) = r₂ - k := by push_cast [hk]; ring
  unfold racahTerm3j
  simp only [Nat.cast_zero, sub_zero, add_zero, pow_zero, one_mul, ratInvFactorial_zero]
  rw [ratInvFactorial_of_eq hr₁,
    ratInvFactorial_of_eq (x := l₁ - -(j₁ - j₂ + x)) (n := r₂ - k) (by rw [c2]; linarith),
    ratInvFactorial_of_eq (x := j₂ + -j₂) (n := 0) (by simp),
    ratInvFactorial_of_eq (x := l₃ - j₂ + -(j₁ - j₂ + x)) (n := k) (by linarith),
    ratInvFactorial_of_eq (x := l₃ - l₁ - -j₂) (n := r₃) (by linarith)]
  simp

/-- Racah's sum for the general `3j` symbol `(l₁ l₂ j₃; m₁', -x, j₂ - j₁)` of the contraction. -/
private lemma sum_racahTerm3j_contraction {j₁ j₂ j₃ l₁ l₂ l₃ x : ℚ} {q₁ q₃ r₁ r₂ u₁ k : ℕ}
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₃ : -j₁ + l₂ + l₃ = q₃) (hr₁ : l₁ + j₂ - l₃ = r₁)
    (hr₂ : l₁ - j₂ + l₃ = r₂) (hu₁ : l₁ + l₂ - j₃ = u₁) (hx : x = l₃ - j₁ - k) :
    ∑ s ∈ range (u₁ + 1), racahTerm3j l₁ l₂ j₃ (j₁ - j₂ + x) (-x) s =
      ∑ t ∈ range (u₁ + 1), (-1 : ℝ) ^ t * ratInvFactorial (t : ℚ) *
        ratInvFactorial ((u₁ : ℚ) - t) * ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) *
        ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) *
        ratInvFactorial ((((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t) *
        ratInvFactorial ((((q₃ : ℤ) - u₁ - k : ℤ) : ℚ) + t) := by
  refine sum_congr rfl fun t _ => ?_
  unfold racahTerm3j
  rw [show l₁ + l₂ - j₃ - t = (u₁ : ℚ) - t by linarith,
    show l₁ - (j₁ - j₂ + x) - t = ((r₁ + k : ℕ) : ℚ) - t by push_cast; linarith,
    show l₂ + -x - t = ((q₁ + k : ℕ) : ℚ) - t by push_cast; linarith,
    show j₃ - l₂ + (j₁ - j₂ + x) + t = (((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t by push_cast; linarith,
    show j₃ - l₁ - -x + t = (((q₃ : ℤ) - u₁ - k : ℤ) : ℚ) + t by push_cast; linarith]

/-- The four signs of one term of the contraction. -/
private lemma contraction_sign (u₁ p₁ q₂ q₃ r₂ u₂ p₃ k : ℕ) :
    (-1 : ℝ) ^ ((u₁ : ℤ) - p₁ + 2 * q₂ + 2 * q₃ - 3 * k) * (-1) ^ ((q₂ : ℤ) - k) *
      (-1) ^ ((r₂ : ℤ) - q₂ - q₃ + k) * (-1) ^ ((u₂ : ℤ) - p₃) =
      (-1) ^ (u₁ + p₁ + q₃ + r₂ + u₂ + p₃) * (-1) ^ k := by
  rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
    ← pow_add, neg_one_zpow_eq_pow _ (u₁ + p₁ + q₃ + r₂ + u₂ + p₃ + k)
      (q₂ - p₁ - p₃ - 2 * k) (by push_cast; ring)]

/-- The three `3j` symbols of one term of the contraction are admissible. -/
private lemma contraction_admissible {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    {p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ u₁ u₂ u₃ : ℕ}
    (hp₁ : j₁ + j₂ - j₃ = p₁) (hp₂ : j₁ - j₂ + j₃ = p₂) (hp₃ : -j₁ + j₂ + j₃ = p₃)
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₂ : j₁ - l₂ + l₃ = q₂) (hq₃ : -j₁ + l₂ + l₃ = q₃)
    (hr₁ : l₁ + j₂ - l₃ = r₁) (hr₂ : l₁ - j₂ + l₃ = r₂) (hr₃ : -l₁ + j₂ + l₃ = r₃)
    (hu₁ : l₁ + l₂ - j₃ = u₁) (hu₂ : l₁ - l₂ + j₃ = u₂) (hu₃ : -l₁ + l₂ + j₃ = u₃)
    {k : ℕ} (hk₁ : k ≤ q₃) (hk₂ : k ≤ r₂) :
    IsAdmissible3j j₁ l₂ l₃ j₁ (l₃ - j₁ - k) (-(j₁ + (l₃ - j₁ - k))) ∧
      IsAdmissible3j l₁ j₂ l₃ (-(j₁ - j₂ + (l₃ - j₁ - k))) (-j₂) (j₁ + (l₃ - j₁ - k)) ∧
      IsAdmissible3j l₁ l₂ j₃ (j₁ - j₂ + (l₃ - j₁ - k)) (-(l₃ - j₁ - k)) (j₂ - j₁) := by
  have c1 : ((q₃ - k : ℕ) : ℚ) = q₃ - k := by push_cast [hk₁]; ring
  have c2 : ((r₂ - k : ℕ) : ℚ) = r₂ - k := by push_cast [hk₂]; ring
  have c3 : ((q₂ + q₃ - k : ℕ) : ℚ) = q₂ + q₃ - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨⟨⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, hq₃⟩⟩,
      ⟨⟨0, by push_cast; ring⟩, ⟨p₁ + p₂, by push_cast; linarith⟩⟩,
      ⟨⟨q₁ + k, by push_cast; linarith⟩, ⟨q₃ - k, by rw [c1]; linarith⟩⟩,
      ⟨⟨q₂ + q₃ - k, by rw [c3]; linarith⟩, ⟨k, by ring⟩⟩, by ring⟩,
    ⟨⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩⟩, ⟨⟨r₂ - k, by rw [c2]; linarith⟩, ⟨r₁ + k, by
      push_cast; linarith⟩⟩, ⟨⟨p₁ + p₃, by push_cast; linarith⟩, ⟨0, by push_cast; ring⟩⟩,
      ⟨⟨k, by ring⟩, ⟨q₂ + q₃ - k, by rw [c3]; linarith⟩⟩, by ring⟩,
    ⟨⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩, ⟨⟨r₁ + k, by push_cast; linarith⟩, ⟨r₂ - k, by
      rw [c2]; linarith⟩⟩, ⟨⟨q₃ - k, by rw [c1]; linarith⟩, ⟨q₁ + k, by push_cast; linarith⟩⟩,
      ⟨⟨p₂, by linarith⟩, ⟨p₃, by linarith⟩⟩, by ring⟩⟩

/-- The three square roots of the `3j` symbols in one term of the contraction combine to a
rational factor times `√((2j₁)!(2j₂)!(j₁-j₂+j₃)!(-j₁+j₂+j₃)!)`. -/
private lemma sqrt_contraction (p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ k : ℕ) :
    Real.sqrt (((p₁ + p₂).factorial : ℝ) * (Nat.factorial 0 : ℝ) *
      (q₃ - k).factorial * (q₁ + k).factorial * k.factorial * (q₂ + q₃ - k).factorial) *
    Real.sqrt (((r₁ + k).factorial : ℝ) * (r₂ - k).factorial * (Nat.factorial 0 : ℝ) *
      (p₁ + p₃).factorial * (q₂ + q₃ - k).factorial * k.factorial) *
    Real.sqrt (((r₂ - k).factorial : ℝ) * (r₁ + k).factorial * (q₁ + k).factorial *
      (q₃ - k).factorial * p₃.factorial * p₂.factorial) =
    ((q₃ - k).factorial : ℝ) * (q₁ + k).factorial * k.factorial * (q₂ + q₃ - k).factorial *
      (r₁ + k).factorial * (r₂ - k).factorial *
    Real.sqrt (((p₁ + p₂).factorial : ℝ) * (p₁ + p₃).factorial * p₂.factorial * p₃.factorial) :=
  sqrt_mul_sqrt_mul_sqrt_eq_mul_sqrt (by positivity) (by positivity) (by positivity)
    (by simp only [Nat.factorial_zero]; push_cast; ring)

/-- One term of the contraction of three `3j` symbols at the projections
`(j₁, -j₂, j₂ - j₁)`, with `m₂' = x = l₃ - j₁ - k`: the two stretched `3j` symbols are single
terms, the square roots combine to a rational factor times `√((2j₁)!(2j₂)!(j₁-j₂+j₃)!(-j₁+j₂+j₃)!)`.
-/
private theorem contraction_term_eq {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    {p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ u₁ u₂ u₃ : ℕ}
    (hp₁ : j₁ + j₂ - j₃ = p₁) (hp₂ : j₁ - j₂ + j₃ = p₂) (hp₃ : -j₁ + j₂ + j₃ = p₃)
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₂ : j₁ - l₂ + l₃ = q₂) (hq₃ : -j₁ + l₂ + l₃ = q₃)
    (hr₁ : l₁ + j₂ - l₃ = r₁) (hr₂ : l₁ - j₂ + l₃ = r₂) (hr₃ : -l₁ + j₂ + l₃ = r₃)
    (hu₁ : l₁ + l₂ - j₃ = u₁) (hu₂ : l₁ - l₂ + j₃ = u₂) (hu₃ : -l₁ + l₂ + j₃ = u₃)
    {k : ℕ} (hk₁ : k ≤ q₃) (hk₂ : k ≤ r₂) {x : ℚ} (hx : x = l₃ - j₁ - k) :
    signPow (l₁ + l₂ + l₃ + (j₁ - j₂ + x) + x + (j₁ + x)) * wigner3j j₁ l₂ l₃ j₁ x (-(j₁ + x)) *
      wigner3j l₁ j₂ l₃ (-(j₁ - j₂ + x)) (-j₂) (j₁ + x) *
      wigner3j l₁ l₂ j₃ (j₁ - j₂ + x) (-x) (j₂ - j₁) =
    (-1 : ℝ) ^ (u₁ + p₁ + q₃ + r₂ + u₂ + p₃) * (triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ *
      triangleDelta l₁ l₂ j₃) * Real.sqrt ((p₁ + p₂).factorial * (p₁ + p₃).factorial *
        p₂.factorial * p₃.factorial) / (q₁.factorial * q₂.factorial * r₁.factorial * r₃.factorial) *
      ((-1 : ℝ) ^ k * ((q₂ + q₃ - k).factorial : ℝ) * ratInvFactorial (k : ℚ) *
        (((q₁ + k).factorial : ℝ) * ((r₁ + k).factorial : ℝ) *
        ∑ t ∈ range (u₁ + 1), (-1 : ℝ) ^ t * ratInvFactorial (t : ℚ) *
          ratInvFactorial ((u₁ : ℚ) - t) * ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial ((((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t) *
          ratInvFactorial ((((q₃ : ℤ) - u₁ - k : ℤ) : ℚ) + t))) := by
  subst hx
  have c1 : ((q₃ - k : ℕ) : ℚ) = q₃ - k := by push_cast [hk₁]; ring
  have c2 : ((r₂ - k : ℕ) : ℚ) = r₂ - k := by push_cast [hk₂]; ring
  have c3 : ((q₂ + q₃ - k : ℕ) : ℚ) = q₂ + q₃ - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨hA, hB, hC⟩ := contraction_admissible hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ hr₁ hr₂ hr₃ hu₁ hu₂ hu₃
    hk₁ hk₂
  unfold wigner3j
  simp only [hA, hB, hC, ↓reduceIte]
  rw [sum_racahTerm3j_of_m₁_eq, sum_racahTerm3j_of_m₂_eq,
    show ⌊l₁ + l₂ - j₃⌋.toNat = u₁ by rw [hu₁, Int.floor_natCast, Int.toNat_natCast]]
  set x := l₃ - j₁ - k
  have F : ∀ (E : ℚ) (N : ℕ), E = N → ratFactorial E = (N.factorial : ℝ) :=
    fun _ _ h => ratFactorial_of_eq h
  rw [F (j₁ + j₁) (p₁ + p₂) (by push_cast; linarith), F (j₁ - j₁) 0 (by simp),
    F (l₂ + x) (q₃ - k) (by rw [c1]; linarith), F (l₂ - x) (q₁ + k) (by push_cast; linarith),
    F (l₃ + -(j₁ + x)) k (by linarith), F (l₃ - -(j₁ + x)) (q₂ + q₃ - k) (by rw [c3]; linarith),
    F (l₁ + -(j₁ - j₂ + x)) (r₁ + k) (by push_cast; linarith),
    F (l₁ - -(j₁ - j₂ + x)) (r₂ - k) (by rw [c2]; linarith), F (j₂ + -j₂) 0 (by simp),
    F (j₂ - -j₂) (p₁ + p₃) (by push_cast; linarith),
    F (l₃ + (j₁ + x)) (q₂ + q₃ - k) (by rw [c3]; linarith), F (l₃ - (j₁ + x)) k (by linarith),
    F (l₁ + (j₁ - j₂ + x)) (r₂ - k) (by rw [c2]; linarith),
    F (l₁ - (j₁ - j₂ + x)) (r₁ + k) (by push_cast; linarith),
    F (l₂ + -x) (q₁ + k) (by push_cast; linarith), F (l₂ - -x) (q₃ - k) (by rw [c1]; linarith),
    F (j₃ + (j₂ - j₁)) p₃ (by linarith), F (j₃ - (j₂ - j₁)) p₂ (by linarith)]
  have hsq := sqrt_contraction p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ k
  have S : ∀ (E : ℚ) (N : ℤ), E = N → signPow E = (-1 : ℝ) ^ N := fun _ _ h => signPow_of_eq h
  rw [sum_racahTerm3j_contraction hq₁ hq₃ hr₁ hr₂ hu₁ rfl,
    racahTerm3j_contraction_top hq₁ hq₂ hq₃ hk₁ rfl,
    racahTerm3j_contraction_bottom hr₁ hr₂ hr₃ hk₂ rfl,
    S (l₁ + l₂ + l₃ + (j₁ - j₂ + x) + x + (j₁ + x)) ((u₁ : ℤ) - p₁ + 2 * q₂ + 2 * q₃ - 3 * k)
      (by push_cast; linarith),
    S (j₁ - l₂ - -(j₁ + x)) ((q₂ : ℤ) - k) (by push_cast; linarith),
    S (l₁ - j₂ - (j₁ + x)) ((r₂ : ℤ) - q₂ - q₃ + k) (by push_cast; linarith),
    S (l₁ - l₂ - (j₂ - j₁)) ((u₂ : ℤ) - p₃) (by push_cast; linarith)]
  have hsg := contraction_sign u₁ p₁ q₂ q₃ r₂ u₂ p₃ k
  set SC := ∑ t ∈ range (u₁ + 1), (-1 : ℝ) ^ t * ratInvFactorial (t : ℚ) *
          ratInvFactorial ((u₁ : ℚ) - t) * ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial ((((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t) *
          ratInvFactorial ((((q₃ : ℤ) - u₁ - k : ℤ) : ℚ) + t)
  rw [ratInvFactorial_natCast]
  have h0 : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have := h0 q₁
  have := h0 q₂
  have := h0 r₁
  have := h0 r₃
  have := h0 k
  have := h0 (q₃ - k)
  have := h0 (r₂ - k)
  linear_combination (norm := skip) (-1 : ℝ) ^ ((u₁ : ℤ) - p₁ + 2 * q₂ + 2 * q₃ - 3 * k) *
    (-1) ^ ((q₂ : ℤ) - k) * (-1) ^ ((r₂ : ℤ) - q₂ - q₃ + k) * (-1) ^ ((u₂ : ℤ) - p₃) *
    triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ * triangleDelta l₁ l₂ j₃ *
    (((q₁.factorial : ℝ))⁻¹ * ((q₃ - k).factorial : ℝ)⁻¹ * (q₂.factorial : ℝ)⁻¹ *
      (k.factorial : ℝ)⁻¹) * (((r₁.factorial : ℝ))⁻¹ * ((r₂ - k).factorial : ℝ)⁻¹ *
      (k.factorial : ℝ)⁻¹ * (r₃.factorial : ℝ)⁻¹) * SC * hsq +
    (triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ * triangleDelta l₁ l₂ j₃) *
    Real.sqrt (((p₁ + p₂).factorial : ℝ) * (p₁ + p₃).factorial * p₂.factorial * p₃.factorial) /
      (q₁.factorial * q₂.factorial * r₁.factorial * r₃.factorial) *
      (((q₂ + q₃ - k).factorial : ℝ) * (k.factorial : ℝ)⁻¹ * (((q₁ + k).factorial : ℝ) *
        ((r₁ + k).factorial : ℝ) * SC)) * hsg
  field_simp
  ring

/-- `contraction_term_eq` without the bound `k ≤ r₂`: beyond it both sides vanish. -/
private theorem contraction_term_eq' {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    {p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ u₁ u₂ u₃ : ℕ}
    (hp₁ : j₁ + j₂ - j₃ = p₁) (hp₂ : j₁ - j₂ + j₃ = p₂) (hp₃ : -j₁ + j₂ + j₃ = p₃)
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₂ : j₁ - l₂ + l₃ = q₂) (hq₃ : -j₁ + l₂ + l₃ = q₃)
    (hr₁ : l₁ + j₂ - l₃ = r₁) (hr₂ : l₁ - j₂ + l₃ = r₂) (hr₃ : -l₁ + j₂ + l₃ = r₃)
    (hu₁ : l₁ + l₂ - j₃ = u₁) (hu₂ : l₁ - l₂ + j₃ = u₂) (hu₃ : -l₁ + l₂ + j₃ = u₃)
    {k : ℕ} (hk₁ : k ≤ q₃) {x : ℚ} (hx : x = l₃ - j₁ - k) :
    signPow (l₁ + l₂ + l₃ + (j₁ - j₂ + x) + x + (j₁ + x)) * wigner3j j₁ l₂ l₃ j₁ x (-(j₁ + x)) *
      wigner3j l₁ j₂ l₃ (-(j₁ - j₂ + x)) (-j₂) (j₁ + x) *
      wigner3j l₁ l₂ j₃ (j₁ - j₂ + x) (-x) (j₂ - j₁) =
    (-1 : ℝ) ^ (u₁ + p₁ + q₃ + r₂ + u₂ + p₃) * (triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ *
      triangleDelta l₁ l₂ j₃) * Real.sqrt ((p₁ + p₂).factorial * (p₁ + p₃).factorial *
        p₂.factorial * p₃.factorial) / (q₁.factorial * q₂.factorial * r₁.factorial * r₃.factorial) *
      ((-1 : ℝ) ^ k * ((q₂ + q₃ - k).factorial : ℝ) * ratInvFactorial (k : ℚ) *
        (((q₁ + k).factorial : ℝ) * ((r₁ + k).factorial : ℝ) *
        ∑ t ∈ range (u₁ + 1), (-1 : ℝ) ^ t * ratInvFactorial (t : ℚ) *
          ratInvFactorial ((u₁ : ℚ) - t) * ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial ((((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t) *
          ratInvFactorial ((((q₃ : ℤ) - u₁ - k : ℤ) : ℚ) + t))) := by
  rcases le_or_gt k r₂ with hk₂ | hk₂
  · exact contraction_term_eq hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ hr₁ hr₂ hr₃ hu₁ hu₂ hu₃ hk₁ hk₂ hx
  · have hkq : (r₂ : ℚ) < k := by exact_mod_cast hk₂
    rw [wigner3j_of_not (j₁ := l₁) (fun h => by
        obtain ⟨-, ⟨⟨n, hn⟩, -⟩, -⟩ := h
        have := n.cast_nonneg (α := ℚ)
        linarith), sum_eq_zero fun t ht => by
        have ht' : (t : ℚ) ≤ u₁ := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [ratInvFactorial_of_neg (x := (((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t)
          (by push_cast; linarith)]
        ring]
    ring

/-- The contraction of three `3j` symbols at `(j₁, -j₂, j₂ - j₁)` collapses to a single sum
over `m₂' = l₃ - j₁ - k`, `0 ≤ k ≤ -j₁ + l₂ + l₃`. -/
private theorem contraction_collapse {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} {q₁ q₃ r₁ r₂ q₂ : ℕ}
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₂ : j₁ - l₂ + l₃ = q₂) (hq₃ : -j₁ + l₂ + l₃ = q₃)
    (hr₁ : l₁ + j₂ - l₃ = r₁) (hr₂ : l₁ - j₂ + l₃ = r₂) :
    ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
      signPow (l₁ + l₂ + l₃ + m₁' + m₂' + m₃') * wigner3j j₁ l₂ l₃ j₁ m₂' (-m₃') *
        wigner3j l₁ j₂ l₃ (-m₁') (-j₂) m₃' * wigner3j l₁ l₂ j₃ m₁' (-m₂') (j₂ - j₁) =
    ∑ k ∈ range (q₃ + 1),
      signPow (l₁ + l₂ + l₃ + (j₁ - j₂ + (l₃ - j₁ - k)) + (l₃ - j₁ - k) + (j₁ + (l₃ - j₁ - k))) *
        wigner3j j₁ l₂ l₃ j₁ (l₃ - j₁ - k) (-(j₁ + (l₃ - j₁ - k))) *
        wigner3j l₁ j₂ l₃ (-(j₁ - j₂ + (l₃ - j₁ - k))) (-j₂) (j₁ + (l₃ - j₁ - k)) *
        wigner3j l₁ l₂ j₃ (j₁ - j₂ + (l₃ - j₁ - k)) (-(l₃ - j₁ - k)) (j₂ - j₁) := by
  have hl₁ : IsAngularMomentum l₁ := ⟨r₁ + r₂, by push_cast; linarith⟩
  have hl₃ : IsAngularMomentum l₃ := ⟨q₂ + q₃, by push_cast; linarith⟩
  set G : ℚ → ℝ := fun x => signPow (l₁ + l₂ + l₃ + (j₁ - j₂ + x) + x + (j₁ + x)) *
    wigner3j j₁ l₂ l₃ j₁ x (-(j₁ + x)) * wigner3j l₁ j₂ l₃ (-(j₁ - j₂ + x)) (-j₂) (j₁ + x) *
    wigner3j l₁ l₂ j₃ (j₁ - j₂ + x) (-x) (j₂ - j₁)
  rw [sum_comm]
  have step : ∀ x ∈ projections l₂, ∑ m₁' ∈ projections l₁, ∑ m₃' ∈ projections l₃,
      signPow (l₁ + l₂ + l₃ + m₁' + x + m₃') * wigner3j j₁ l₂ l₃ j₁ x (-m₃') *
        wigner3j l₁ j₂ l₃ (-m₁') (-j₂) m₃' * wigner3j l₁ l₂ j₃ m₁' (-x) (j₂ - j₁) = G x := by
    intro x _
    have inner : ∀ m₁' ∈ projections l₁, ∑ m₃' ∈ projections l₃,
        signPow (l₁ + l₂ + l₃ + m₁' + x + m₃') * wigner3j j₁ l₂ l₃ j₁ x (-m₃') *
          wigner3j l₁ j₂ l₃ (-m₁') (-j₂) m₃' * wigner3j l₁ l₂ j₃ m₁' (-x) (j₂ - j₁) =
        signPow (l₁ + l₂ + l₃ + m₁' + x + (j₁ + x)) * wigner3j j₁ l₂ l₃ j₁ x (-(j₁ + x)) *
          wigner3j l₁ j₂ l₃ (-m₁') (-j₂) (j₁ + x) * wigner3j l₁ l₂ j₃ m₁' (-x) (j₂ - j₁) := by
      intro m₁' _
      refine sum_eq_single (j₁ + x) (fun b _ hb => ?_) (fun hb => ?_)
      · rw [wigner3j_of_not (j₁ := j₁) (fun h => hb (by linarith [h.2.2.2.2]))]
        ring
      · rw [wigner3j_of_not (j₁ := j₁) (fun h => hb ((mem_projections_of_isAngularMomentum hl₃).2
          ⟨h.2.2.2.1.2.of_eq (by ring), h.2.2.2.1.1.of_eq (by ring)⟩))]
        ring
    rw [sum_congr rfl inner]
    refine sum_eq_single (j₁ - j₂ + x) (fun b _ hb => ?_) (fun hb => ?_)
    · rw [wigner3j_of_not (j₁ := l₁) (j₂ := j₂) (fun h => hb (by linarith [h.2.2.2.2]))]
      ring
    · rw [wigner3j_of_not (j₁ := l₁) (j₂ := l₂)
        (fun h => hb ((mem_projections_of_isAngularMomentum hl₁).2 h.2.1))]
      ring
  rw [sum_congr rfl step]
  have hP : projections l₂ = (range (q₁ + q₃ + 1)).image fun i : ℕ => -l₂ + i := by
    rw [projections_def, show 2 * l₂ = ((q₁ + q₃ : ℕ) : ℚ) by push_cast; linarith,
      Int.floor_natCast, Int.toNat_natCast]
  rw [hP, sum_image (fun a _ b _ h => by exact_mod_cast (add_left_cancel h : (a : ℚ) = b))]
  rw [← sum_subset (s₁ := range (q₃ + 1)) (range_subset_range.2 (by omega)) (fun i _ hi => by
    simp only [mem_range, not_lt] at hi
    have : (q₃ : ℚ) + 1 ≤ i := by exact_mod_cast hi
    rw [wigner3j_of_not (j₁ := j₁) (fun h => by
      obtain ⟨n, hn⟩ := h.2.2.2.1.2
      have := n.cast_nonneg (α := ℚ)
      linarith)]
    ring), ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q₃ := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show -l₂ + ((q₃ + 1 - 1 - k : ℕ) : ℚ) = l₃ - j₁ - k by
    rw [show q₃ + 1 - 1 - k = q₃ - k by omega, Nat.cast_sub hk']; linarith]

/-- Racah's sum 34.4.2, cast to `ℂ` and reflected about `s = j₁ + j₂ + l₁ + l₂`. -/
private lemma sum_racahTerm6j_eq_reflected {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} {p₁ p₂ p₃ q₁ q₃ r₁ r₂ u₁ : ℕ}
    (hp₁ : j₁ + j₂ - j₃ = p₁) (hp₂ : j₁ - j₂ + j₃ = p₂) (hp₃ : -j₁ + j₂ + j₃ = p₃)
    (hq₁ : j₁ + l₂ - l₃ = q₁) (hq₃ : -j₁ + l₂ + l₃ = q₃) (hr₁ : l₁ + j₂ - l₃ = r₁)
    (hr₂ : l₁ - j₂ + l₃ = r₂) (hu₁ : l₁ + l₂ - j₃ = u₁) :
    ((∑ s ∈ range (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s : ℝ) : ℂ) =
      ∑ k ∈ range (u₁ + 1), ((-1 : ℂ) ^ (p₁ + p₂ + p₃ + u₁ - k) *
        ((p₁ + p₂ + p₃ + u₁ + 1 - k).factorial : ℂ) *
        (ratInvFactorial ((u₁ : ℚ) - k) : ℂ) * (ratInvFactorial ((q₁ : ℚ) - k) : ℂ) *
        (ratInvFactorial ((p₁ : ℚ) - k) : ℂ) * (ratInvFactorial ((r₁ : ℚ) - k) : ℂ) *
        (ratInvFactorial ((((q₃ : ℤ) - u₁ : ℤ) : ℚ) + k) : ℂ) *
        (ratInvFactorial ((((r₂ : ℤ) - u₁ : ℤ) : ℚ) + k) : ℂ) * (ratInvFactorial (k : ℚ) : ℂ)) := by
  set A₁ := p₁ + p₂ + p₃ with hA₁
  have hA₁q : (A₁ : ℚ) = j₁ + j₂ + j₃ := by rw [hA₁]; push_cast; linarith
  rw [show ⌊j₁ + j₂ + l₁ + l₂⌋.toNat = A₁ + u₁ by
    rw [show j₁ + j₂ + l₁ + l₂ = ((A₁ + u₁ : ℕ) : ℚ) by push_cast; linarith, Int.floor_natCast,
      Int.toNat_natCast], ← Finset.sum_range_reflect,
    ← Finset.sum_subset (s₁ := range (u₁ + 1)) (range_subset_range.2 (by omega)) fun k hk hk' => by
      simp only [mem_range, not_lt] at hk hk'
      have : ((A₁ + u₁ + 1 - 1 - k : ℕ) : ℚ) < A₁ := by
        exact_mod_cast (by omega : A₁ + u₁ + 1 - 1 - k < A₁)
      unfold racahTerm6j
      rw [ratInvFactorial_of_neg (x := ((A₁ + u₁ + 1 - 1 - k : ℕ) : ℚ) - j₁ - j₂ - j₃)
        (by linarith)]
      ring, Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ u₁ := Nat.lt_succ_iff.mp (mem_range.mp hk)
  unfold racahTerm6j
  have hs : ((A₁ + u₁ + 1 - 1 - k : ℕ) : ℚ) = A₁ + u₁ - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hs, show A₁ + u₁ + 1 - 1 - k + 1 = A₁ + u₁ + 1 - k by omega,
    show A₁ + u₁ + 1 - 1 - k = A₁ + u₁ - k by omega,
    show (A₁ : ℚ) + u₁ - k - j₁ - j₂ - j₃ = (u₁ : ℚ) - k by linarith,
    show (A₁ : ℚ) + u₁ - k - j₁ - l₂ - l₃ = (r₁ : ℚ) - k by linarith,
    show (A₁ : ℚ) + u₁ - k - l₁ - j₂ - l₃ = (q₁ : ℚ) - k by linarith,
    show (A₁ : ℚ) + u₁ - k - l₁ - l₂ - j₃ = (p₁ : ℚ) - k by linarith,
    show j₁ + j₂ + l₁ + l₂ - ((A₁ : ℚ) + u₁ - k) = (k : ℚ) by linarith,
    show j₂ + j₃ + l₂ + l₃ - ((A₁ : ℚ) + u₁ - k) = (((q₃ : ℤ) - u₁ : ℤ) : ℚ) + k by
      push_cast; linarith,
    show j₃ + j₁ + l₃ + l₁ - ((A₁ : ℚ) + u₁ - k) = (((r₂ : ℤ) - u₁ : ℤ) : ℚ) + k by
      push_cast; linarith]
  push_cast
  ring

/-- The `3j` symbol at `(j₁, -j₂, j₂ - j₁)`: a single term of Racah's sum. -/
private lemma wigner3j_point_eq {j₁ j₂ j₃ : ℚ} {p₁ p₂ p₃ : ℕ} (hp₁ : j₁ + j₂ - j₃ = p₁)
    (hp₂ : j₁ - j₂ + j₃ = p₂) (hp₃ : -j₁ + j₂ + j₃ = p₃) :
    wigner3j j₁ j₂ j₃ j₁ (-j₂) (j₂ - j₁) = (-1 : ℝ) ^ ((p₂ : ℤ) - p₃) * triangleDelta j₁ j₂ j₃ *
      Real.sqrt (((p₁ + p₂).factorial : ℝ) * (p₁ + p₃).factorial * p₂.factorial * p₃.factorial) *
      (((p₁.factorial : ℝ))⁻¹ * (p₂.factorial : ℝ)⁻¹ * (p₃.factorial : ℝ)⁻¹) := by
  have hw : IsAdmissible3j j₁ j₂ j₃ j₁ (-j₂) (j₂ - j₁) :=
    ⟨⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩⟩,
      ⟨⟨0, by push_cast; ring⟩, ⟨p₁ + p₂, by push_cast; linarith⟩⟩,
      ⟨⟨p₁ + p₃, by push_cast; linarith⟩, ⟨0, by push_cast; ring⟩⟩,
      ⟨⟨p₂, by linarith⟩, ⟨p₃, by linarith⟩⟩, by ring⟩
  have F : ∀ (E : ℚ) (N : ℕ), E = N → ratFactorial E = (N.factorial : ℝ) :=
    fun _ _ h => ratFactorial_of_eq h
  have I : ∀ (E : ℚ) (N : ℕ), E = N → ratInvFactorial E = ((N.factorial : ℝ))⁻¹ :=
    fun _ _ h => ratInvFactorial_of_eq h
  unfold wigner3j
  simp only [hw, ↓reduceIte]
  rw [sum_racahTerm3j_of_m₁_eq, F (j₁ + j₁) (p₁ + p₂) (by push_cast; linarith),
    F (j₁ - j₁) 0 (by simp), F (j₂ + -j₂) 0 (by simp),
    F (j₂ - -j₂) (p₁ + p₃) (by push_cast; linarith), F (j₃ + (j₂ - j₁)) p₃ (by linarith),
    F (j₃ - (j₂ - j₁)) p₂ (by linarith),
    signPow_of_eq (n := (p₂ : ℤ) - p₃) (by push_cast; linarith)]
  unfold racahTerm3j
  simp only [Nat.cast_zero, sub_zero, add_zero, pow_zero, one_mul, ratInvFactorial_zero]
  rw [I (j₁ + j₂ - j₃) p₁ hp₁, I (j₁ - j₁) 0 (by simp), I (j₂ + -j₂) 0 (by simp),
    I (j₃ - j₂ + j₁) p₂ (by linarith), I (j₃ - j₁ - -j₂) p₃ (by linarith)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
  rw [mul_right_comm (_ * _ : ℝ) (p₃.factorial : ℝ)]

/-- The square of the triangle coefficient `Δ(j₁ j₂ j₃)`. -/
private lemma triangleDelta_mul_self_eq {j₁ j₂ j₃ : ℚ} {p₁ p₂ p₃ : ℕ} (hp₁ : j₁ + j₂ - j₃ = p₁)
    (hp₂ : j₁ - j₂ + j₃ = p₂) (hp₃ : -j₁ + j₂ + j₃ = p₃) :
    triangleDelta j₁ j₂ j₃ * triangleDelta j₁ j₂ j₃ =
      p₁.factorial * p₂.factorial * p₃.factorial / (p₁ + p₂ + p₃ + 1).factorial := by
  unfold triangleDelta
  rw [Real.mul_self_sqrt (by unfold ratFactorial; positivity), ratFactorial_of_eq hp₁,
    ratFactorial_of_eq hp₂, ratFactorial_of_eq hp₃,
    ratFactorial_of_eq (n := p₁ + p₂ + p₃ + 1) (by push_cast; linarith)]

open DLMF.Hypergeometric in
/-- The contraction of three `3j` symbols at `(j₁, -j₂, j₂ - j₁)` is the `3j` symbol there
times the `6j` symbol. -/
private theorem contraction_point {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} (h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃) :
    ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
      signPow (l₁ + l₂ + l₃ + m₁' + m₂' + m₃') * wigner3j j₁ l₂ l₃ j₁ m₂' (-m₃') *
        wigner3j l₁ j₂ l₃ (-m₁') (-j₂) m₃' * wigner3j l₁ l₂ j₃ m₁' (-m₂') (j₂ - j₁) =
    wigner3j j₁ j₂ j₃ j₁ (-j₂) (j₂ - j₁) * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ := by
  have h' := h
  obtain ⟨⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩⟩, ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, hq₃⟩⟩,
    ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩⟩, ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩⟩ := h'
  rw [contraction_collapse hq₁ hq₂ hq₃ hr₁ hr₂, sum_congr rfl fun k hk =>
    contraction_term_eq' hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ hr₁ hr₂ hr₃ hu₁ hu₂ hu₃
      (Nat.lt_succ_iff.mp (mem_range.mp hk)) rfl, ← mul_sum]
  have N : ∀ a b : ℕ, (a : ℚ) = b → a = b := fun a b h => by exact_mod_cast h
  have hD := double_sum_eq_racah u₁ p₁ p₂ u₂ q₁ q₂ q₃ r₁ r₂ r₃ (p₂ + p₃ + 2) (p₁ + p₂ + p₃)
    (q₂ + q₃) (N _ _ (by push_cast; linarith)) (N _ _ (by push_cast; linarith)) (by ring)
    (N _ _ (by push_cast; linarith)) (N _ _ (by push_cast; linarith))
    (N _ _ (by push_cast; linarith)) rfl
  have hS := sum_racahTerm6j_eq_reflected hp₁ hp₂ hp₃ hq₁ hq₃ hr₁ hr₂ hu₁
  have hDR : ∑ k ∈ range (q₃ + 1), ((-1 : ℝ) ^ k * ((q₂ + q₃ - k).factorial : ℝ) *
      ratInvFactorial (k : ℚ) * (((q₁ + k).factorial : ℝ) * ((r₁ + k).factorial : ℝ) *
        ∑ t ∈ range (u₁ + 1), (-1 : ℝ) ^ t * ratInvFactorial (t : ℚ) *
          ratInvFactorial ((u₁ : ℚ) - t) * ratInvFactorial (((r₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial (((q₁ + k : ℕ) : ℚ) - t) *
          ratInvFactorial ((((r₂ : ℤ) - u₁ - k : ℤ) : ℚ) + t) *
          ratInvFactorial ((((q₃ : ℤ) - u₁ - k : ℤ) : ℚ) + t))) =
      (-1) ^ (u₁ + (p₁ + p₂ + p₃)) * (q₂.factorial * r₃.factorial * q₁.factorial * r₁.factorial /
        (p₁ + p₂ + p₃ + 1).factorial : ℝ) *
      ∑ s ∈ range (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_div] at hS ⊢
    rw [hD, hS]
  unfold wigner6j
  simp only [h, ↓reduceIte]
  rw [hDR, wigner3j_point_eq hp₁ hp₂ hp₃]
  have hsg : (-1 : ℝ) ^ (u₁ + p₁ + q₃ + r₂ + u₂ + p₃) * (-1) ^ (u₁ + (p₁ + p₂ + p₃)) =
      (-1) ^ ((p₂ : ℤ) - p₃) := by
    rw [← pow_add, eq_comm, neg_one_zpow_eq_pow _ _ (-((q₃ + p₁ + p₃ + r₁ + r₂ : ℕ) : ℤ))]
    have : ((u₁ + p₁ + q₃ + r₂ + u₂ + p₃ + (u₁ + (p₁ + p₂ + p₃)) : ℕ) : ℚ) =
        p₂ - p₃ + 2 * (q₃ + p₁ + p₃ + r₁ + r₂ : ℕ) := by push_cast; linarith
    have : ((u₁ + p₁ + q₃ + r₂ + u₂ + p₃ + (u₁ + (p₁ + p₂ + p₃)) : ℕ) : ℤ) =
        p₂ - p₃ + 2 * (q₃ + p₁ + p₃ + r₁ + r₂ : ℕ) := by exact_mod_cast this
    omega
  have h0 : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have := h0 q₁
  have := h0 q₂
  have := h0 r₁
  have := h0 r₃
  have := h0 p₁
  have := h0 p₂
  have := h0 p₃
  have := h0 (p₁ + p₂ + p₃ + 1)
  rw [← hsg]
  linear_combination (norm := skip) (-((-1 : ℝ) ^ (u₁ + p₁ + q₃ + r₂ + u₂ + p₃) *
    (-1) ^ (u₁ + (p₁ + p₂ + p₃)) *
    Real.sqrt (((p₁ + p₂).factorial : ℝ) * (p₁ + p₃).factorial * p₂.factorial * p₃.factorial) *
    (((p₁.factorial : ℝ))⁻¹ * (p₂.factorial : ℝ)⁻¹ * (p₃.factorial : ℝ)⁻¹) *
    (triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ * triangleDelta l₁ l₂ j₃ *
      ∑ s ∈ range (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s))) *
    triangleDelta_mul_self_eq hp₁ hp₂ hp₃
  field_simp
  ring

/-- A `3j` symbol that does not vanish has a triad in its top row. -/
theorem isTriad_of_wigner3j_ne_zero {a b c x y z : ℚ} (h : wigner3j a b c x y z ≠ 0) :
    IsTriad a b c := by
  by_contra hT
  exact h (wigner3j_of_not fun h' => hT h'.1)

/-! ## §34.4 Definition -/

/-- DLMF 34.4.1: the `6j` symbol as the double sum over all projections of products of four
`3j` symbols, `∑ (-1)^{l₁+m₁'+l₂+m₂'+l₃+m₃'} (j₁ j₂ j₃; m₁ m₂ m₃)(j₁ l₂ l₃; m₁ m₂' -m₃')`
`(l₁ j₂ l₃; -m₁' m₂ m₃')(l₁ l₂ j₃; m₁' -m₂' m₃)`. (DLMF takes 34.4.1 as the definition and
34.4.2 as a consequence; here `wigner6j` is defined by 34.4.2.) -/
@[dlmf 34.4.E1]
theorem wigner6j_eq_sum_threeJ (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ =
      ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
        ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
          signPow (l₁ + m₁' + l₂ + m₂' + l₃ + m₃') * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ *
            wigner3j j₁ l₂ l₃ m₁ m₂' (-m₃') * wigner3j l₁ j₂ l₃ (-m₁') m₂ m₃' *
            wigner3j l₁ l₂ j₃ m₁' (-m₂') m₃ := by
  have hR : ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
      ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
        signPow (l₁ + m₁' + l₂ + m₂' + l₃ + m₃') * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ *
          wigner3j j₁ l₂ l₃ m₁ m₂' (-m₃') * wigner3j l₁ j₂ l₃ (-m₁') m₂ m₃' *
          wigner3j l₁ l₂ j₃ m₁' (-m₂') m₃ =
      ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
        wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * threeJContraction j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ := by
    simp only [threeJContraction_eq]
    simp only [mul_sum]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ =>
      sum_congr rfl fun μ₁ _ => sum_congr rfl fun μ₂ _ => sum_congr rfl fun μ₃ _ => ?_
    rw [show l₁ + μ₁ + l₂ + μ₂ + l₃ + μ₃ = l₁ + l₂ + l₃ + μ₁ + μ₂ + μ₃ by ring]
    ring
  rw [hR]
  by_cases h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃
  · have hE := eq_mul_wigner3j_of_ladderInvariant
      (threeJContraction_ladder_raise j₁ j₂ j₃ l₁ l₂ l₃)
      (threeJContraction_ladder_lower j₁ j₂ j₃ l₁ l₂ l₃)
      (threeJContraction_supported j₁ j₂ j₃ l₁ l₂ l₃) j₁ (-j₂) (j₂ - j₁)
    have hP : threeJContraction j₁ j₂ j₃ l₁ l₂ l₃ j₁ (-j₂) (j₂ - j₁) =
        wigner3j j₁ j₂ j₃ j₁ (-j₂) (j₂ - j₁) * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ := by
      rw [threeJContraction_eq]; exact contraction_point h
    have hw : wigner3j j₁ j₂ j₃ j₁ (-j₂) (j₂ - j₁) ≠ 0 := by
      intro hw0
      have h0 := eq_zero_of_ladderInvariant (wigner3j_ladder_raise j₁ j₂ j₃)
        (wigner3j_ladder_lower j₁ j₂ j₃) (wigner3j_supported j₁ j₂ j₃) hw0
      have := wigner3j_sum_sq h.1
      simp [h0] at this
    apply mul_left_cancel₀ hw
    rw [← hP, hE, mul_comm]
  · rw [wigner6j_of_not h]
    symm
    refine sum_eq_zero fun m₁ _ => sum_eq_zero fun m₂ _ => sum_eq_zero fun m₃ _ => ?_
    simp only [threeJContraction_eq]
    rw [mul_sum]
    refine sum_eq_zero fun μ₁ _ => ?_
    rw [mul_sum]
    refine sum_eq_zero fun μ₂ _ => ?_
    rw [mul_sum]
    refine sum_eq_zero fun μ₃ _ => ?_
    by_contra hne
    simp only [mul_ne_zero_iff] at hne
    exact h ⟨isTriad_of_wigner3j_ne_zero hne.1, isTriad_of_wigner3j_ne_zero hne.2.1.1.2,
      isTriad_of_wigner3j_ne_zero hne.2.1.2, isTriad_of_wigner3j_ne_zero hne.2.2⟩

/-- DLMF §34.4: the triangle conditions of the four triads of a `6j` symbol are necessary for
the existence of a tetrahedron with edges `j₁, j₂, j₃, l₁, l₂, l₃` (edges `jᵣ` and `lᵣ`
opposite). With vertices `A, B, C, D`, `AB = j₁`, `BC = j₂`, `CA = j₃`, `CD = l₁`, `AD = l₂`,
`BD = l₃`, the faces are the triads `(j₁ j₂ j₃)`, `(j₁ l₂ l₃)`, `(l₁ j₂ l₃)`, `(l₁ l₂ j₃)`.
The converse stated by DLMF fails in general (see the module docstring). -/
@[dlmf 34.4]
theorem triangle_conditions_of_tetrahedron {X : Type*} [PseudoMetricSpace X] {A B C D : X}
    {j₁ j₂ j₃ l₁ l₂ l₃ : ℝ} (h₁ : dist A B = j₁) (h₂ : dist B C = j₂) (h₃ : dist C A = j₃)
    (h₄ : dist C D = l₁) (h₅ : dist A D = l₂) (h₆ : dist B D = l₃) :
    (|j₁ - j₂| ≤ j₃ ∧ j₃ ≤ j₁ + j₂) ∧ (|j₁ - l₂| ≤ l₃ ∧ l₃ ≤ j₁ + l₂) ∧
      (|l₁ - j₂| ≤ l₃ ∧ l₃ ≤ l₁ + j₂) ∧ (|l₁ - l₂| ≤ j₃ ∧ j₃ ≤ l₁ + l₂) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  have t1 := dist_triangle A B C
  have t2 := dist_triangle B C A
  have t3 := dist_triangle C A B
  have t4 := dist_triangle A B D
  have t5 := dist_triangle B D A
  have t6 := dist_triangle D A B
  have t7 := dist_triangle B C D
  have t8 := dist_triangle C D B
  have t9 := dist_triangle D B C
  have t10 := dist_triangle A C D
  have t11 := dist_triangle C D A
  have t12 := dist_triangle D A C
  simp only [dist_comm] at *
  refine ⟨⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩, ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩, ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩,
    ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩⟩ <;> linarith

/-- Racah's sum 34.4.2 for the `6j` symbol, cut off between `s = A₁ = j₁ + j₂ + j₃` and
`s = A₁ + r₂ = j₁ + j₃ + l₁ + l₃` and reflected about `A₁ + r₂`. -/
private lemma sum_range_racahTerm6j_eq_reflect {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} {A1 r2 u1 : ℕ}
    (hA1q : (A1 : ℚ) = j₁ + j₂ + j₃) (hr2 : l₁ - j₂ + l₃ = r2) (hu1 : l₁ + l₂ - j₃ = u1) :
    ∑ s ∈ range (A1 + u1 + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s =
      ∑ k ∈ range (r2 + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ (A1 + r2 - k) := by
  have hz1 : ∀ s : ℕ, A1 + u1 < s → racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s = 0 := by
    intro s hs
    have : ((A1 + u1 : ℕ) : ℚ) < s := by exact_mod_cast hs
    push_cast at this
    unfold racahTerm6j
    rw [ratInvFactorial_of_neg (x := j₁ + j₂ + l₁ + l₂ - s) (by linarith)]
    ring
  have hz2 : ∀ s : ℕ, A1 + r2 < s → racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s = 0 := by
    intro s hs
    have : ((A1 + r2 : ℕ) : ℚ) < s := by exact_mod_cast hs
    push_cast at this
    unfold racahTerm6j
    rw [ratInvFactorial_of_neg (x := j₃ + j₁ + l₃ + l₁ - s) (by linarith)]
    ring
  have hz3 : ∀ s : ℕ, s < A1 → racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s = 0 := by
    intro s hs
    have : (s : ℚ) < ((A1 : ℕ) : ℚ) := by exact_mod_cast hs
    unfold racahTerm6j
    rw [ratInvFactorial_of_neg (x := s - j₁ - j₂ - j₃) (by linarith)]
    ring
  rw [Finset.sum_subset (s₂ := range (A1 + u1 + A1 + r2 + 1)) (range_subset_range.2 (by omega))
      (fun s _ hs => hz1 s (by simp only [mem_range, not_lt] at hs; omega)),
    ← Finset.sum_subset (s₁ := range (A1 + r2 + 1)) (s₂ := range (A1 + u1 + A1 + r2 + 1))
      (range_subset_range.2 (by omega))
      (fun s _ hs => hz2 s (by simp only [mem_range, not_lt] at hs; omega)),
    ← Finset.sum_range_reflect]
  refine (Finset.sum_subset (range_subset_range.2 (by omega)) fun k hk hk' => ?_).symm
  simp only [mem_range, not_lt] at hk hk'
  exact hz3 _ (by omega)

open DLMF.Hypergeometric in
/-- The reflected Racah sum of the `6j` symbol as a cleared terminating `₄F₃(1)`. -/
private lemma ofReal_sum_racahTerm6j_reflect_eq_cleared {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    {A1 p2 q2 q3 r2 u1 u2 : ℕ} (hA1q : (A1 : ℚ) = j₁ + j₂ + j₃) (hp2 : j₁ - j₂ + j₃ = p2)
    (hq2 : j₁ - l₂ + l₃ = q2) (hq3 : -j₁ + l₂ + l₃ = q3) (hr2 : l₁ - j₂ + l₃ = r2)
    (hu1 : l₁ + l₂ - j₃ = u1) (hu2 : l₁ - l₂ + j₃ = u2) :
    ((∑ k ∈ range (r2 + 1), racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ (A1 + r2 - k) : ℝ) : ℂ) =
      (-1) ^ A1 * (A1 + 1).factorial / (r2.factorial * u2.factorial * p2.factorial *
        q2.factorial * u1.factorial * q3.factorial) *
      generalizedClearedFiniteHG r2 {-(r2 : ℂ), -(p2 : ℂ), -(u2 : ℂ), -(q2 : ℂ)}
        {-((A1 : ℂ) + r2 + 1), (u1 : ℂ) - r2 + 1, (q3 : ℂ) - r2 + 1} := by
  rw [← sum_reflected_racahTerm6j_eq_cleared, Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  unfold racahTerm6j
  have hs : ((A1 + r2 - k : ℕ) : ℚ) = A1 + r2 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hs, show A1 + r2 - k + 1 = A1 + r2 + 1 - k by omega,
    show (A1 : ℚ) + r2 - k - j₁ - j₂ - j₃ = (r2 : ℚ) - k by linarith,
    show (A1 : ℚ) + r2 - k - j₁ - l₂ - l₃ = (u2 : ℚ) - k by linarith,
    show (A1 : ℚ) + r2 - k - l₁ - j₂ - l₃ = (p2 : ℚ) - k by linarith,
    show (A1 : ℚ) + r2 - k - l₁ - l₂ - j₃ = (q2 : ℚ) - k by linarith,
    show j₁ + j₂ + l₁ + l₂ - ((A1 : ℚ) + r2 - k) = (((u1 : ℤ) - r2 : ℤ) : ℚ) + k by
      push_cast; linarith,
    show j₂ + j₃ + l₂ + l₃ - ((A1 : ℚ) + r2 - k) = (((q3 : ℤ) - r2 : ℤ) : ℚ) + k by
      push_cast; linarith,
    show j₃ + j₁ + l₃ + l₁ - ((A1 : ℚ) + r2 - k) = (k : ℚ) by linarith]
  push_cast
  ring

open DLMF.Hypergeometric in
/-- Whipple's transformation carries the cleared series of the `6j` symbol to the truncated
`₄F₃(1)` of 34.4.3. -/
private lemma generalizedClearedFiniteHG_racah6j_eq_truncated {A1 p2 q1 q2 q3 r2 u1 u2 u3 : ℕ}
    (hbal : (-(p2 : ℂ)) + -u2 + -q2 - r2 + 1 =
      -((A1 : ℂ) + r2 + 1) + (u1 - r2 + 1) + (q3 - r2 + 1))
    (e1 : p2 + u1 = r2 + q1) (e2 : p2 + q3 = r2 + u3) :
    generalizedClearedFiniteHG r2 {-(r2 : ℂ), -(p2 : ℂ), -(u2 : ℂ), -(q2 : ℂ)}
        {-((A1 : ℂ) + r2 + 1), (u1 : ℂ) - r2 + 1, (q3 : ℂ) - r2 + 1} =
      (-1) ^ r2 * ((A1 + r2 + 1).descFactorial r2 : ℂ) * ((-1) ^ r2 *
        ((p2 + u1).descFactorial r2 : ℂ) * ((-1) ^ r2 * ((p2 + q3).descFactorial r2 : ℂ))) *
        generalizedHypergeometricTruncated r2 (-(r2 : ℂ) ::ₘ -(p2 : ℂ) ::ₘ
          (-((A1 : ℂ) + r2 + 1) - -(u2 : ℂ)) ::ₘ {-((A1 : ℂ) + r2 + 1) - -(q2 : ℂ)})
          (-((A1 : ℂ) + r2 + 1) ::ₘ (-(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1) ::ₘ
            {-(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1}) 1 := by
  have P1 : pochhammer (-((A1 : ℂ) + r2 + 1)) r2 = (-1) ^ r2 * (A1 + r2 + 1).descFactorial r2 := by
    rw [show -((A1 : ℂ) + r2 + 1) = -((A1 + r2 + 1 : ℕ) : ℂ) by push_cast; ring,
      pochhammer_neg_coe_nat]
  have P2 : pochhammer (-(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1) r2 =
      (-1) ^ r2 * (p2 + u1).descFactorial r2 := by
    rw [show -(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1 = -((p2 + u1 : ℕ) : ℂ) by push_cast; ring,
      pochhammer_neg_coe_nat]
  have P3 : pochhammer (-(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1) r2 =
      (-1) ^ r2 * (p2 + q3).descFactorial r2 := by
    rw [show -(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1 = -((p2 + q3 : ℕ) : ℂ) by push_cast; ring,
      pochhammer_neg_coe_nat]
  have hne : ∀ {K : ℕ}, r2 ≤ K → (-1 : ℂ) ^ r2 * (K.descFactorial r2 : ℂ) ≠ 0 := fun hK =>
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast (Nat.descFactorial_pos.mpr hK).ne')
  have hW := generalizedClearedFiniteHG_eq_mul (n := r2)
    {-(r2 : ℂ), -(p2 : ℂ), -((A1 : ℂ) + r2 + 1) - -(u2 : ℂ), -((A1 : ℂ) + r2 + 1) - -(q2 : ℂ)}
    {-((A1 : ℂ) + r2 + 1), -(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1,
      -(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1} (by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rintro y (rfl | rfl | rfl)
        · rw [P1]; exact hne (by omega)
        · rw [P2]; exact hne (by omega)
        · rw [P3]; exact hne (by omega))
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, P1, P2, P3] at hW
  rw [generalizedClearedFiniteHG_whipple r2 (-(p2 : ℂ)) (-(u2 : ℂ)) (-(q2 : ℂ))
    (-((A1 : ℂ) + r2 + 1)) ((u1 : ℂ) - r2 + 1) ((q3 : ℂ) - r2 + 1) hbal]
  simp only [Multiset.insert_eq_cons]
  rw [hW]

open DLMF.Hypergeometric in
/-- The truncated `₄F₃(1)` of 34.4.3 does not change when the truncation `min p₂ r₂` is
replaced by `r₂`. -/
private lemma generalizedHypergeometricTruncated_racah6j_min {A1 p2 q2 q3 r2 u1 u2 : ℕ} :
    generalizedHypergeometricTruncated (min p2 r2) (-(r2 : ℂ) ::ₘ -(p2 : ℂ) ::ₘ
      (-((A1 : ℂ) + r2 + 1) - -(u2 : ℂ)) ::ₘ {-((A1 : ℂ) + r2 + 1) - -(q2 : ℂ)})
      (-((A1 : ℂ) + r2 + 1) ::ₘ (-(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1) ::ₘ
        {-(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1}) 1 =
      generalizedHypergeometricTruncated r2 (-(r2 : ℂ) ::ₘ -(p2 : ℂ) ::ₘ
      (-((A1 : ℂ) + r2 + 1) - -(u2 : ℂ)) ::ₘ {-((A1 : ℂ) + r2 + 1) - -(q2 : ℂ)})
      (-((A1 : ℂ) + r2 + 1) ::ₘ (-(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1) ::ₘ
        {-(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1}) 1 := by
  rcases le_total p2 r2 with hle | hle
  · rw [min_eq_left hle,
        generalizedHypergeometricTruncated_eq_of_neg_natCast_mem _ _ (N := p2) (by simp) hle]
  · rw [min_eq_right hle]

/-- The real prefactors of Racah's sum 34.4.2 and of the `₄F₃` form 34.4.3 agree. -/
private lemma racah6j_prefactor_eq {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} {A1 p2 q1 q2 q3 r2 u1 u2 u3 : ℕ}
    (hA1q : (A1 : ℚ) = j₁ + j₂ + j₃) (hp2 : j₁ - j₂ + j₃ = p2) (hq1 : j₁ + l₂ - l₃ = q1)
    (hq2 : j₁ - l₂ + l₃ = q2) (hq3 : -j₁ + l₂ + l₃ = q3) (hr2 : l₁ - j₂ + l₃ = r2)
    (hu1 : l₁ + l₂ - j₃ = u1) (hu2 : l₁ - l₂ + j₃ = u2) (hu3 : -l₁ + l₂ + j₃ = u3)
    (e1 : p2 + u1 = r2 + q1) (e2 : p2 + q3 = r2 + u3) :
    triangleDelta j₁ j₂ j₃ * triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ *
      triangleDelta l₁ l₂ j₃ * ((-1) ^ A1 * (A1 + 1).factorial / (r2.factorial * u2.factorial *
        p2.factorial * q2.factorial * u1.factorial * q3.factorial) *
        ((-1) ^ r2 * (A1 + r2 + 1).descFactorial r2 * ((-1) ^ r2 * (p2 + u1).descFactorial r2 *
          ((-1) ^ r2 * (p2 + q3).descFactorial r2)))) =
      signPow (j₁ + j₃ + l₁ + l₃) * triangleDelta j₁ j₂ j₃ * triangleDelta j₂ l₁ l₃ *
          ratFactorial (j₁ - j₂ + l₁ + l₂) * ratFactorial (-j₂ + j₃ + l₂ + l₃) *
          ratFactorial (j₁ + j₃ + l₁ + l₃ + 1) /
          (triangleDelta j₁ l₂ l₃ * triangleDelta j₃ l₁ l₂ * ratFactorial (j₁ - j₂ + j₃) *
            ratFactorial (-j₂ + l₁ + l₃) * ratFactorial (j₁ + l₂ + l₃ + 1) *
                ratFactorial (j₃ + l₁ + l₂ + 1)) := by
  have d1 : ((A1 + r2 + 1).descFactorial r2 : ℝ) * (A1 + 1).factorial =
      (A1 + r2 + 1).factorial := by
    have := Nat.factorial_mul_descFactorial (n := A1 + r2 + 1) (k := r2) (by omega)
    rw [show A1 + r2 + 1 - r2 = A1 + 1 by omega] at this
    exact_mod_cast (by linarith : (A1 + r2 + 1).descFactorial r2 * (A1 + 1).factorial =
      (A1 + r2 + 1).factorial)
  have d2 : ((p2 + u1).descFactorial r2 : ℝ) * q1.factorial = (p2 + u1).factorial := by
    have := Nat.factorial_mul_descFactorial (n := p2 + u1) (k := r2) (by omega)
    rw [show p2 + u1 - r2 = q1 by omega] at this
    exact_mod_cast (by linarith : (p2 + u1).descFactorial r2 * q1.factorial =
      (p2 + u1).factorial)
  have d3 : ((p2 + q3).descFactorial r2 : ℝ) * u3.factorial = (p2 + q3).factorial := by
    have := Nat.factorial_mul_descFactorial (n := p2 + q3) (k := r2) (by omega)
    rw [show p2 + q3 - r2 = u3 by omega] at this
    exact_mod_cast (by linarith : (p2 + q3).descFactorial r2 * u3.factorial =
      (p2 + q3).factorial)
  have hΔ2 : triangleDelta j₁ l₂ l₃ ^ 2 = (q1.factorial : ℝ) * q2.factorial * q3.factorial /
      (q1 + q2 + q3 + 1).factorial := by
    unfold triangleDelta
    rw [ratFactorial_of_eq hq1, ratFactorial_of_eq hq2, ratFactorial_of_eq hq3,
      ratFactorial_of_eq (x := j₁ + l₂ + l₃ + 1) (n := q1 + q2 + q3 + 1) (by push_cast; linarith),
      Real.sq_sqrt (by positivity)]
  have hΔ4 : triangleDelta l₁ l₂ j₃ ^ 2 = (u1.factorial : ℝ) * u2.factorial * u3.factorial /
      (u1 + u2 + u3 + 1).factorial := by
    unfold triangleDelta
    rw [ratFactorial_of_eq hu1, ratFactorial_of_eq hu2, ratFactorial_of_eq hu3,
      ratFactorial_of_eq (x := l₁ + l₂ + j₃ + 1) (n := u1 + u2 + u3 + 1) (by push_cast; linarith),
      Real.sq_sqrt (by positivity)]
  have hΔ2' : triangleDelta j₁ l₂ l₃ ≠ 0 := by
    have hpos : 0 < triangleDelta j₁ l₂ l₃ ^ 2 := by rw [hΔ2]; positivity
    exact fun h0 => by simp [h0] at hpos
  have hΔ4' : triangleDelta l₁ l₂ j₃ ≠ 0 := by
    have hpos : 0 < triangleDelta l₁ l₂ j₃ ^ 2 := by rw [hΔ4]; positivity
    exact fun h0 => by simp [h0] at hpos
  rw [triangleDelta_comm12 j₂ l₁ l₃, show triangleDelta j₃ l₁ l₂ = triangleDelta l₁ l₂ j₃ by
      rw [triangleDelta_comm12, triangleDelta_comm23],
    signPow_of_eq (n := ((A1 + r2 : ℕ) : ℤ)) (by push_cast; linarith), zpow_natCast,
    ratFactorial_of_eq (x := j₁ - j₂ + l₁ + l₂) (n := p2 + u1) (by push_cast; linarith),
    ratFactorial_of_eq (x := -j₂ + j₃ + l₂ + l₃) (n := p2 + q3) (by push_cast; linarith),
    ratFactorial_of_eq (x := j₁ + j₃ + l₁ + l₃ + 1) (n := A1 + r2 + 1) (by push_cast; linarith),
    ratFactorial_of_eq hp2, ratFactorial_of_eq (x := -j₂ + l₁ + l₃) (n := r2) (by linarith),
    ratFactorial_of_eq (x := j₁ + l₂ + l₃ + 1) (n := q1 + q2 + q3 + 1) (by push_cast; linarith),
    ratFactorial_of_eq (x := j₃ + l₁ + l₂ + 1) (n := u1 + u2 + u3 + 1) (by push_cast; linarith),
    ← d1, ← d2, ← d3]
  have hs : ((-1 : ℝ) ^ r2) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  field_simp
  rw [hΔ2, hΔ4, pow_add, show ((-1 : ℝ) ^ r2) ^ 3 = (-1) ^ r2 by rw [pow_succ, hs, one_mul]]
  field_simp

open DLMF.Hypergeometric in
/-- DLMF 34.4.3: the `6j` symbol as a terminating `₄F₃` of unit argument,
`(-1)^{j₁+j₃+l₁+l₃} Δ(j₁j₂j₃)Δ(j₂l₁l₃)(j₁-j₂+l₁+l₂)!(-j₂+j₃+l₂+l₃)!(j₁+j₃+l₁+l₃+1)!`
`/ (Δ(j₁l₂l₃)Δ(j₃l₁l₂)(j₁-j₂+j₃)!(-j₂+l₁+l₃)!(j₁+l₂+l₃+1)!(j₃+l₁+l₂+1)!)`
`× ₄F₃(-j₁+j₂-j₃, j₂-l₁-l₃, -j₁-l₂-l₃-1, -j₃-l₁-l₂-1;`
`-j₁+j₂-l₁-l₂, j₂-j₃-l₂-l₃, -j₁-j₃-l₁-l₃-1; 1)`.
The series terminates after `n = min(j₁-j₂+j₃, -j₂+l₁+l₃)` terms
(`generalizedHypergeometricTruncated`); assumes the four triangle conditions. -/
@[dlmf 34.4.E3]
theorem wigner6j_eq_hyp4F3 {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} (h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃) :
    (wigner6j j₁ j₂ j₃ l₁ l₂ l₃ : ℂ) =
      ((signPow (j₁ + j₃ + l₁ + l₃) * triangleDelta j₁ j₂ j₃ * triangleDelta j₂ l₁ l₃ *
          ratFactorial (j₁ - j₂ + l₁ + l₂) * ratFactorial (-j₂ + j₃ + l₂ + l₃) *
          ratFactorial (j₁ + j₃ + l₁ + l₃ + 1) /
          (triangleDelta j₁ l₂ l₃ * triangleDelta j₃ l₁ l₂ * ratFactorial (j₁ - j₂ + j₃) *
            ratFactorial (-j₂ + l₁ + l₃) * ratFactorial (j₁ + l₂ + l₃ + 1) *
                ratFactorial (j₃ + l₁ + l₂ + 1)) :
          ℝ) : ℂ) *
        DLMF.Hypergeometric.generalizedHypergeometricTruncated
            (min ⌊j₁ - j₂ + j₃⌋.toNat ⌊-j₂ + l₁ + l₃⌋.toNat)
          {((-j₁ + j₂ - j₃ : ℚ) : ℂ), ((j₂ - l₁ - l₃ : ℚ) : ℂ), ((-j₁ - l₂ - l₃ - 1 : ℚ) : ℂ),
            ((-j₃ - l₁ - l₂ - 1 : ℚ) : ℂ)}
          {((-j₁ + j₂ - l₁ - l₂ : ℚ) : ℂ), ((j₂ - j₃ - l₂ - l₃ : ℚ) : ℂ),
            ((-j₁ - j₃ - l₁ - l₃ - 1 : ℚ) : ℂ)} 1 := by
  have h' := h
  obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩, ⟨p3, hp3⟩⟩, ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩⟩,
    ⟨⟨_, _⟩, ⟨r2, hr2⟩, ⟨_, _⟩⟩, ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩⟩ := h'
  -- `a₁ = j₁ + j₂ + j₃`, `b₃ = a₁ + r₂`, `b₁ = a₁ + u₁`
  have e1 : p2 + u1 = r2 + q1 := by
    have : ((p2 + u1 : ℕ) : ℚ) = ((r2 + q1 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have e2 : p2 + q3 = r2 + u3 := by
    have : ((p2 + q3 : ℕ) : ℚ) = ((r2 + u3 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = p1 + p2 + p3 := ⟨_, rfl⟩
  have hA1q : (A1 : ℚ) = j₁ + j₂ + j₃ := by rw [hA1]; push_cast; linarith
  have hbal : (-(p2 : ℂ)) + -u2 + -q2 - r2 + 1 =
      -((A1 : ℂ) + r2 + 1) + (u1 - r2 + 1) + (q3 - r2 + 1) := by
    have : (-(p2 : ℚ)) + -u2 + -q2 - r2 + 1 = -((A1 : ℚ) + r2 + 1) + (u1 - r2 + 1) +
        (q3 - r2 + 1) := by linarith
    exact_mod_cast this
  have hf0 : ⌊j₁ + j₂ + l₁ + l₂⌋.toNat = A1 + u1 := by
    rw [show j₁ + j₂ + l₁ + l₂ = ((A1 + u1 : ℕ) : ℚ) by push_cast; linarith, Int.floor_natCast,
      Int.toNat_natCast]
  have hf1 : ⌊j₁ - j₂ + j₃⌋.toNat = p2 := by rw [hp2, Int.floor_natCast, Int.toNat_natCast]
  have hf2 : ⌊-j₂ + l₁ + l₃⌋.toNat = r2 := by
    rw [show -j₂ + l₁ + l₃ = (r2 : ℚ) by linarith, Int.floor_natCast, Int.toNat_natCast]
  have c1 : ((-j₁ + j₂ - j₃ : ℚ) : ℂ) = -(p2 : ℂ) := by
    rw [show (-j₁ + j₂ - j₃ : ℚ) = -(p2 : ℚ) by linarith]; push_cast; ring
  have c2 : ((j₂ - l₁ - l₃ : ℚ) : ℂ) = -(r2 : ℂ) := by
    rw [show (j₂ - l₁ - l₃ : ℚ) = -(r2 : ℚ) by linarith]; push_cast; ring
  have c3 : ((-j₁ - l₂ - l₃ - 1 : ℚ) : ℂ) = -((A1 : ℂ) + r2 + 1) - -(u2 : ℂ) := by
    rw [show (-j₁ - l₂ - l₃ - 1 : ℚ) = -((A1 : ℚ) + r2 + 1) - -(u2 : ℚ) by linarith]
    push_cast; ring
  have c4 : ((-j₃ - l₁ - l₂ - 1 : ℚ) : ℂ) = -((A1 : ℂ) + r2 + 1) - -(q2 : ℂ) := by
    rw [show (-j₃ - l₁ - l₂ - 1 : ℚ) = -((A1 : ℚ) + r2 + 1) - -(q2 : ℚ) by linarith]
    push_cast; ring
  have c5 : ((-j₁ + j₂ - l₁ - l₂ : ℚ) : ℂ) = -(p2 : ℂ) - ((u1 : ℂ) - r2 + 1) - r2 + 1 := by
    rw [show (-j₁ + j₂ - l₁ - l₂ : ℚ) = -(p2 : ℚ) - ((u1 : ℚ) - r2 + 1) - r2 + 1 by linarith]
    push_cast; ring
  have c6 : ((j₂ - j₃ - l₂ - l₃ : ℚ) : ℂ) = -(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1 := by
    rw [show (j₂ - j₃ - l₂ - l₃ : ℚ) = -(p2 : ℚ) - ((q3 : ℚ) - r2 + 1) - r2 + 1 by linarith]
    push_cast; ring
  have c7 : ((-j₁ - j₃ - l₁ - l₃ - 1 : ℚ) : ℂ) = -((A1 : ℂ) + r2 + 1) := by
    rw [show (-j₁ - j₃ - l₁ - l₃ - 1 : ℚ) = -((A1 : ℚ) + r2 + 1) by linarith]; push_cast; ring
  rw [hf1, hf2, c1, c2, c3, c4, c5, c6, c7]
  rw [Multiset.pair_comm (-(p2 : ℂ) - ((q3 : ℂ) - r2 + 1) - r2 + 1) (-((A1 : ℂ) + r2 + 1))]
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap (-(p2 : ℂ)), Multiset.cons_swap _ (-((A1 : ℂ) + r2 + 1)),
    generalizedHypergeometricTruncated_racah6j_min]
  unfold wigner6j
  simp only [h, ↓reduceIte]
  rw [hf0, sum_range_racahTerm6j_eq_reflect hA1q hr2 hu1, Complex.ofReal_mul,
    ofReal_sum_racahTerm6j_reflect_eq_cleared hA1q hp2 hq2 hq3 hr2 hu1 hu2,
    generalizedClearedFiniteHG_racah6j_eq_truncated hbal e1 e2,
    ← racah6j_prefactor_eq hA1q hp2 hq1 hq2 hq3 hr2 hu1 hu2 hu3 e1 e2]
  push_cast
  ring

end DLMF.WignerSymbols
