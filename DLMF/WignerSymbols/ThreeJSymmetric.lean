/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
import DLMF.WignerSymbols.FactorialHelpers
import DLMF.GeneralizedHypergeometric.UnitArgument
import DLMF.GeneralizedHypergeometric.TerminatingUnitArgument
import DLMF.GeneralizedHypergeometric.ClearedTerminating
import DLMF.WignerSymbols.RacahPochhammer

/-!
# Racah's sum in symmetric form and special `3j` values

The symmetric form of Racah's sum, the `₃F₂` form of the `3j` symbol (DLMF 34.2.6) and the
special case 34.3.1.


## Main results

* `wigner3j_eq_matrixHypergeometric3F2`: DLMF 34.2.6.
* `wigner3j_j_j_zero`: DLMF 34.3.1.

## Implementation notes

The `₃F₂` form 34.2.6 follows from Racah's sum, reflected about `s = j₁ - m₁` and written as a
terminating `₃F₂(1)` with cleared denominators
(`DLMF.Hypergeometric.generalizedClearedFiniteHG`, which keeps the vanishing terms of negative
factorial arguments), by two steps of Sheppard's transformation
(`DLMF.Hypergeometric.generalizedClearedFiniteHG_sheppard`).
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-! ## Helpers: Racah's sum in symmetric form -/

/-- Shifting all arguments of `symmetricRacahSum` by an integer `t` gives the sign `(-1)^t`. -/
lemma symmetricRacahSum_add_intCast (x₁ x₂ x₃ y₁ y₂ y₃ t : ℚ) (n : ℤ) (ht : t = n) :
    symmetricRacahSum (x₁ + t) (x₂ + t) (x₃ + t) (y₁ + t) (y₂ + t) (y₃ + t) =
      (-1 : ℝ) ^ n * symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ := by
  unfold symmetricRacahSum
  rw [← finsum_comp_equiv (Equiv.addRight n), mul_finsum]
  refine finsum_congr fun s => ?_
  simp only [Equiv.coe_addRight, Int.cast_add, ← ht]
  rw [zpow_add₀ (by norm_num)]
  ring_nf

/-- `symmetricRacahSum` is invariant under `(x, y) ↦ (-y, -x)` (substitute `s ↦ -s`). -/
lemma symmetricRacahSum_neg (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ =
        symmetricRacahSum (-y₁) (-y₂) (-y₃) (-x₁) (-x₂) (-x₃) := by
  unfold symmetricRacahSum
  rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun s => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  ring_nf

/-- `symmetricRacahSum` is symmetric in the `x` and in the `y` arguments. -/
theorem symmetricRacahSum_swap_x12 (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₂ x₁ x₃ y₁ y₂ y₃ :=
  finsum_congr fun _ => by ring
/-- Symmetry of the symmetric Racah sum in `x₂ ↔ x₃`. -/
theorem symmetricRacahSum_swap_x23 (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₁ x₃ x₂ y₁ y₂ y₃ :=
  finsum_congr fun _ => by ring
/-- Symmetry of the symmetric Racah sum in `y₁ ↔ y₂`. -/
theorem symmetricRacahSum_swap_y12 (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₁ x₂ x₃ y₂ y₁ y₃ :=
  finsum_congr fun _ => by ring
/-- Symmetry of the symmetric Racah sum in `y₂ ↔ y₃`. -/
theorem symmetricRacahSum_swap_y23 (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₁ x₂ x₃ y₁ y₃ y₂ :=
  finsum_congr fun _ => by ring

/-- The finite sum of 34.2.4 as `symmetricRacahSum`. -/
private lemma sum_racahTerm3j_eq_symmetricRacahSum {j₁ j₂ j₃ m₁ m₂ : ℚ}
    (hA : IsNatQ (j₁ + j₂ - j₃)) :
    ∑ s ∈ range (⌊j₁ + j₂ - j₃⌋.toNat + 1), racahTerm3j j₁ j₂ j₃ m₁ m₂ s =
      symmetricRacahSum (j₁ + j₂ - j₃) (j₁ - m₁) (j₂ + m₂) 0 (j₂ - j₃ - m₁) (j₁ - j₃ + m₂) := by
  unfold symmetricRacahSum
  rw [finsum_eq_sum_of_support_subset _
    (s := (range (⌊j₁ + j₂ - j₃⌋.toNat + 1)).map Nat.castEmbedding) ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Nat.castEmbedding_apply, Int.cast_natCast, zpow_natCast, sub_zero]
    unfold racahTerm3j
    ring_nf
  · intro s hs
    simp only [Function.mem_support] at hs
    have h1 : ratInvFactorial ((s : ℚ) - 0) ≠ 0 := fun h0 => hs (by rw [h0]; ring)
    have h2 : ratInvFactorial (j₁ + j₂ - j₃ - s) ≠ 0 := fun h0 => hs (by rw [h0]; ring)
    rw [Ne, ratInvFactorial_eq_zero_iff_neg, not_lt] at h1 h2
    simp only [coe_map, Nat.castEmbedding_apply, coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨s.toNat, ?_, Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℚ) ≤ s))⟩
    have : (s : ℚ) ≤ ((⌊j₁ + j₂ - j₃⌋.toNat : ℕ) : ℚ) := by rw [hA.floor_toNat]; linarith
    have h3 : s ≤ (⌊j₁ + j₂ - j₃⌋.toNat : ℤ) := by exact_mod_cast this
    omega

/-- Cyclic permutations of the `x` and of the `y` arguments of `symmetricRacahSum`. -/
lemma symmetricRacahSum_cycle_x (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₂ x₃ x₁ y₁ y₂ y₃ :=
  finsum_congr fun _ => by ring
/-- Cyclic symmetry of the symmetric Racah sum in the `y` arguments. -/
lemma symmetricRacahSum_cycle_y (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₁ x₂ x₃ y₂ y₃ y₁ :=
  finsum_congr fun _ => by ring

/-- Integer powers of `-1` with exponents of the same parity. -/
lemma neg_one_zpow_eq_of_eq_add_two_mul {A B : ℤ} (k : ℤ) (h : A = B + 2 * k) :
    (-1 : ℝ) ^ A = (-1 : ℝ) ^ B := by
  rw [h, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

set_option hygiene false in
/-- Close `IsNatQ e` by one of the hypotheses `h1`, …, `h9` up to `ring`. -/
macro "wigner_pick9" : tactic => `(tactic| first
  | (apply IsNatQ.of_eq h1; ring1) | (apply IsNatQ.of_eq h2; ring1)
  | (apply IsNatQ.of_eq h3; ring1) | (apply IsNatQ.of_eq h4; ring1)
  | (apply IsNatQ.of_eq h5; ring1) | (apply IsNatQ.of_eq h6; ring1)
  | (apply IsNatQ.of_eq h7; ring1) | (apply IsNatQ.of_eq h8; ring1)
  | (apply IsNatQ.of_eq h9; ring1))

/-- Racah's formula with the prefactor as one square root and the sum in symmetric form. -/
theorem wigner3j_eq_sqrt_mul_symmetricRacahSum {j₁ j₂ j₃ m₁ m₂ m₃ : ℚ}
    (h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ m₃) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ =
      signPow (j₁ - j₂ - m₃) *
        Real.sqrt (ratFactorial (j₁ + j₂ - j₃) * ratFactorial (j₁ - j₂ + j₃) *
            ratFactorial (-j₁ + j₂ + j₃) /
          ratFactorial (j₁ + j₂ + j₃ + 1) *
              (ratFactorial (j₁ + m₁) * ratFactorial (j₁ - m₁) * ratFactorial (j₂ + m₂) *
          ratFactorial (j₂ - m₂) * ratFactorial (j₃ + m₃) * ratFactorial (j₃ - m₃))) *
        symmetricRacahSum (j₁ + j₂ - j₃) (j₁ - m₁) (j₂ + m₂) 0 (j₂ - j₃ - m₁) (j₁ - j₃ + m₂) := by
  unfold wigner3j
  simp only [h, ↓reduceIte]
  rw [sum_racahTerm3j_eq_symmetricRacahSum h.1.1, triangleDelta,
      Real.sqrt_mul (x := ratFactorial (j₁ + j₂ - j₃) *
    ratFactorial (j₁ - j₂ + j₃) * ratFactorial (-j₁ + j₂ + j₃) / ratFactorial (j₁ + j₂ + j₃ + 1))
    (by unfold ratFactorial; positivity)]
  ring

/-- The `3j` symbol vanishes unless `m₁ + m₂ + m₃ = 0`. -/
lemma wigner3j_eq_zero_of_add_add_ne_zero {j₁ j₂ j₃ m₁ m₂ m₃ : ℚ} (h : m₁ + m₂ + m₃ ≠ 0) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ = 0 := wigner3j_of_not fun h' => h h'.2.2.2.2

open DLMF.Hypergeometric in
/-- Racah's sum 34.2.4 reflected (`s = α - k`, `α = j₁ - m₁`) is a terminating `₃F₂(1)` with
cleared denominators, `(-1)^α / (α! A₂! γ! A₁! β!) ×`
`∑ₖ (-α)ₖ(-γ)ₖ(-A₂)ₖ/k! (β-α+1+k)_{α-k}(A₁-α+1+k)_{α-k}`. -/
private lemma sum_reflected_racahTerm3j_eq_cleared (A1 A2 α β γ : ℕ) :
    ∑ k ∈ range (α + 1), ((-1 : ℂ) ^ (α - k) * (ratInvFactorial ((α : ℚ) - k) : ℂ) *
      (ratInvFactorial ((((A1 : ℤ) - α : ℤ) : ℚ) + k) : ℂ) * (ratInvFactorial (k : ℚ) : ℂ) *
      (ratInvFactorial ((((β : ℤ) - α : ℤ) : ℚ) + k) : ℂ) * (ratInvFactorial ((A2 : ℚ) - k) : ℂ) *
      (ratInvFactorial ((γ : ℚ) - k) : ℂ)) =
    (-1) ^ α / (α.factorial * A2.factorial * γ.factorial * A1.factorial * β.factorial) *
      generalizedClearedFiniteHG α {-(α : ℂ), -(γ : ℂ), -(A2 : ℂ)}
        {(β : ℂ) - α + 1, (A1 : ℂ) - α + 1} := by
  rw [generalizedClearedFiniteHG, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ α := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ratInvFactorial_natCast_sub_natCast, ratInvFactorial_natCast_sub_natCast,
    ratInvFactorial_natCast_sub_natCast, ratInvFactorial_of_eq (x := (k : ℚ)) rfl,
    ratInvFactorial_intCast_add_natCast _ hk' (by omega),
        ratInvFactorial_intCast_add_natCast _ hk' (by omega),
    show ((A1 : ℤ) - α + α).toNat = A1 by omega, show ((β : ℤ) - α + α).toNat = β by omega]
  have hsg : (-1 : ℂ) ^ α = (-1) ^ (α - k) * (-1) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, hsg]
  push_cast
  have h1 : (α.factorial : ℂ) ≠ 0 := by exact_mod_cast α.factorial_ne_zero
  have h2 : (A2.factorial : ℂ) ≠ 0 := by exact_mod_cast A2.factorial_ne_zero
  have h3 : (γ.factorial : ℂ) ≠ 0 := by exact_mod_cast γ.factorial_ne_zero
  have h4 : (A1.factorial : ℂ) ≠ 0 := by exact_mod_cast A1.factorial_ne_zero
  have h5 : (β.factorial : ℂ) ≠ 0 := by exact_mod_cast β.factorial_ne_zero
  have h6 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  have e : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  linear_combination (norm := ring_nf) (pochhammer (-(α : ℂ)) k * pochhammer (-(A2 : ℂ)) k *
    pochhammer (-(γ : ℂ)) k * pochhammer ((A1 : ℂ) - α + 1 + k) (α - k) *
    pochhammer ((β : ℂ) - α + 1 + k) (α - k)) * e

/-- Racah's sum 34.2.4 may be cut off at `α = j₁ - m₁` instead of `A₁ = j₁ + j₂ - j₃`: the
terms beyond either bound vanish. -/
private lemma sum_range_racahTerm3j_triangle_eq_projection {j₁ j₂ j₃ m₁ m₂ : ℚ} {A1 α : ℕ}
    (hA1 : j₁ + j₂ - j₃ = A1) (hα : j₁ - m₁ = α) :
    ∑ s ∈ range (A1 + 1), racahTerm3j j₁ j₂ j₃ m₁ m₂ s =
      ∑ s ∈ range (α + 1), racahTerm3j j₁ j₂ j₃ m₁ m₂ s := by
  have hz1 : ∀ s : ℕ, A1 < s → racahTerm3j j₁ j₂ j₃ m₁ m₂ s = 0 := by
    intro s hs
    have : (A1 : ℚ) < s := by exact_mod_cast hs
    unfold racahTerm3j
    rw [ratInvFactorial_of_neg (x := j₁ + j₂ - j₃ - s) (by linarith)]
    ring
  have hz2 : ∀ s : ℕ, α < s → racahTerm3j j₁ j₂ j₃ m₁ m₂ s = 0 := by
    intro s hs
    have : (α : ℚ) < s := by exact_mod_cast hs
    unfold racahTerm3j
    rw [ratInvFactorial_of_neg (x := j₁ - m₁ - s) (by linarith)]
    ring
  rw [Finset.sum_subset (s₂ := range (A1 + α + 1)) (range_subset_range.2 (by omega))
      (fun s _ hs => hz1 s (by simp only [mem_range, not_lt] at hs; omega)),
    Finset.sum_subset (s₁ := range (α + 1)) (s₂ := range (A1 + α + 1))
      (range_subset_range.2 (by omega))
      (fun s _ hs => hz2 s (by simp only [mem_range, not_lt] at hs; omega))]

open DLMF.Hypergeometric in
/-- Racah's sum 34.2.4, cut off at `α = j₁ - m₁`, as a cleared terminating `₃F₂(1)`. -/
private lemma ofReal_sum_racahTerm3j_eq_cleared {j₁ j₂ j₃ m₁ m₂ m₃ : ℚ} {A1 A2 α β γ : ℕ}
    (hA1 : j₁ + j₂ - j₃ = A1) (hA2 : j₁ - j₂ + j₃ = A2) (hα : j₁ - m₁ = α)
    (hβ : j₂ + m₂ = β) (hγ : j₃ + m₃ = γ) (hm : m₁ + m₂ + m₃ = 0) :
    ((∑ s ∈ range (α + 1), racahTerm3j j₁ j₂ j₃ m₁ m₂ s : ℝ) : ℂ) =
      (-1) ^ α / (α.factorial * A2.factorial * γ.factorial * A1.factorial * β.factorial) *
        generalizedClearedFiniteHG α {-(α : ℂ), -(γ : ℂ), -(A2 : ℂ)}
          {(β : ℂ) - α + 1, (A1 : ℂ) - α + 1} := by
  rw [← sum_reflected_racahTerm3j_eq_cleared, ← Finset.sum_range_reflect, Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ α := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show α + 1 - 1 - k = α - k by omega]
  unfold racahTerm3j
  have hs : ((α - k : ℕ) : ℚ) = α - k := by rw [Nat.cast_sub hk']
  rw [hs, show j₁ + j₂ - j₃ - ((α : ℚ) - k) = (((A1 : ℤ) - α : ℤ) : ℚ) + k by
      push_cast; linarith,
    show j₁ - m₁ - ((α : ℚ) - k) = (k : ℚ) by linarith,
    show j₂ + m₂ - ((α : ℚ) - k) = (((β : ℤ) - α : ℤ) : ℚ) + k by push_cast; linarith,
    show j₃ - j₂ + m₁ + ((α : ℚ) - k) = (A2 : ℚ) - k by linarith,
    show j₃ - j₁ - m₂ + ((α : ℚ) - k) = (γ : ℚ) - k by linarith]
  push_cast
  ring

open DLMF.Hypergeometric in
/-- Two Sheppard transformations carry the reflected Racah series to Wigner's form 34.2.6. -/
private lemma generalizedClearedFiniteHG_racah_eq_wigner {A1 A2 A3 α β γ : ℕ}
    (r2 : A3 + α = β + γ) :
    generalizedClearedFiniteHG α {-(α : ℂ), -(γ : ℂ), -(A2 : ℂ)}
      {(β : ℂ) - α + 1, (A1 : ℂ) - α + 1} =
      generalizedClearedFiniteHG α {-(α : ℂ), -((A1 : ℂ) + A2 + A3 + 1), -(γ : ℂ)}
        {-((A1 : ℂ) + γ), -((A3 : ℂ) + α)} := by
  rw [generalizedClearedFiniteHG_sheppard α (-(γ : ℂ)) _ (-((A1 : ℂ) + γ)) (-((A3 : ℂ) + α))]
  conv_rhs => rw [Multiset.pair_comm (-(γ : ℂ)), Multiset.pair_comm (-((A1 : ℂ) + γ)),
    generalizedClearedFiniteHG_sheppard α (-(γ : ℂ)) (-((A1 : ℂ) + γ) - -((A1 : ℂ) + A2 + A3 + 1))
      (1 + -(γ : ℂ) - -((A3 : ℂ) + α) - α) (-((A1 : ℂ) + γ))]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have r2' : (A3 : ℂ) + α = β + γ := by exact_mod_cast r2
  rw [show (1 + -(γ : ℂ) - -((A3 : ℂ) + α) - α) - (-((A1 : ℂ) + γ) -
      -((A1 : ℂ) + A2 + A3 + 1)) = -(A2 : ℂ) by ring,
    show 1 + -(γ : ℂ) - -((A1 : ℂ) + γ) - α = (A1 : ℂ) - α + 1 by ring,
    show 1 + -(γ : ℂ) - -((A3 : ℂ) + α) - α = (β : ℂ) - α + 1 by linear_combination r2']

open DLMF.Hypergeometric in
/-- Wigner's cleared series of 34.2.6 in terms of the truncated `₃F₂(1)`. -/
private lemma generalizedClearedFiniteHG_wigner_eq_truncated {A1 A2 A3 α γ : ℕ}
    (hα : α ≤ A1 + γ) :
    generalizedClearedFiniteHG α {-(α : ℂ), -((A1 : ℂ) + A2 + A3 + 1), -(γ : ℂ)}
        {-((A1 : ℂ) + γ), -((A3 : ℂ) + α)} =
      pochhammer (-((A1 + γ : ℕ) : ℂ)) α * pochhammer (-((A3 + α : ℕ) : ℂ)) α *
        generalizedHypergeometricTruncated α {-(α : ℂ), -((A1 : ℂ) + A2 + A3 + 1), -(γ : ℂ)}
          {-((A1 : ℂ) + γ), -((A3 : ℂ) + α)} 1 := by
  have n1 := pochhammer_neg_natCast_ne_zero (N := A1 + γ) (k := α) hα
  have n2 := pochhammer_neg_natCast_ne_zero (N := A3 + α) (k := α) (by omega)
  push_cast at n1 n2 ⊢
  rw [generalizedClearedFiniteHG_eq_mul]
  · simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro y (rfl | rfl)
    exacts [n1, n2]

open DLMF.Hypergeometric in
/-- The truncated `₃F₂(1)` of 34.2.6 does not change when the truncation `min α γ` is replaced
by `α`. -/
private lemma generalizedHypergeometricTruncated_wigner_min {A1 A2 A3 α γ : ℕ} :
    generalizedHypergeometricTruncated (min α γ)
      {-((A1 : ℂ) + A2 + A3 + 1), -(α : ℂ), -(γ : ℂ)}
      {-((A1 : ℂ) + γ), -((A3 : ℂ) + α)} 1 =
      generalizedHypergeometricTruncated α {-(α : ℂ), -((A1 : ℂ) + A2 + A3 + 1), -(γ : ℂ)}
        {-((A1 : ℂ) + γ), -((A3 : ℂ) + α)} 1 := by
  rw [show ({-((A1 : ℂ) + A2 + A3 + 1), -(α : ℂ), -(γ : ℂ)} : Multiset ℂ) =
    {-(α : ℂ), -((A1 : ℂ) + A2 + A3 + 1), -(γ : ℂ)} by
      simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap _ _ _]
  rcases le_total α γ with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle,
        generalizedHypergeometricTruncated_eq_of_neg_natCast_mem _ _ (N := γ) (by simp) hle]

/-- The real prefactors of Racah's formula 34.2.4 and of Wigner's form 34.2.6 agree. -/
private lemma racah_prefactor_eq_wigner_prefactor {j₁ j₂ j₃ m₁ m₂ m₃ : ℚ}
    {A1 A2 A3 α α' β β' γ γ' : ℕ} (hA1 : j₁ + j₂ - j₃ = A1) (hA2 : j₁ - j₂ + j₃ = A2)
    (hA3 : -j₁ + j₂ + j₃ = A3) (hα : j₁ - m₁ = α) (hα' : j₁ + m₁ = α')
    (hβ' : j₂ - m₂ = β') (hβ : j₂ + m₂ = β) (hγ' : j₃ - m₃ = γ') (hγ : j₃ + m₃ = γ)
    (hm : m₁ + m₂ + m₃ = 0) (r1 : A1 + γ = α + β') :
    signPow (j₁ - j₂ - m₃) * triangleDelta j₁ j₂ j₃ *
      Real.sqrt (ratFactorial (j₁ + m₁) * ratFactorial (j₁ - m₁) * ratFactorial (j₂ + m₂) *
          ratFactorial (j₂ - m₂) *
        ratFactorial (j₃ + m₃) * ratFactorial (j₃ - m₃)) *
      ((-1) ^ α / (α.factorial * A2.factorial * γ.factorial * A1.factorial * β.factorial) *
        ((-1) ^ α * (A1 + γ).descFactorial α * ((-1) ^ α * (A3 + α).descFactorial α))) =
      signPow (j₂ - m₁ + m₃) * ratFactorial (j₁ + j₂ + m₃) * ratFactorial (j₂ + j₃ - m₁) /
          (triangleDelta j₁ j₂ j₃ * ratFactorial (j₁ + j₂ + j₃ + 1)) *
          Real.sqrt (ratFactorial (j₁ + m₁) * ratFactorial (j₃ - m₃) /
            (ratFactorial (j₁ - m₁) * ratFactorial (j₂ + m₂) * ratFactorial (j₂ - m₂) *
                ratFactorial (j₃ + m₃))) := by
  have hsign : signPow (j₁ - j₂ - m₃) = signPow (j₂ - m₁ + m₃) * (-1) ^ α := by
    rw [signPow_of_eq (n := (α' : ℤ) - β') (by push_cast; linarith),
      signPow_of_eq (n := (β' : ℤ) - α' + α) (by push_cast; linarith),
      show (α' : ℤ) - β' = ((β' : ℤ) - α' + α) + α + 2 * ((α' : ℤ) - β' - α) by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have d1 : ((A1 + γ).descFactorial α : ℝ) * β'.factorial = (A1 + γ).factorial := by
    have := Nat.factorial_mul_descFactorial (n := A1 + γ) (k := α) (by omega)
    rw [show A1 + γ - α = β' by omega] at this
    exact_mod_cast (by linarith : (A1 + γ).descFactorial α * β'.factorial = (A1 + γ).factorial)
  have d2 : ((A3 + α).descFactorial α : ℝ) * A3.factorial = (A3 + α).factorial := by
    have := Nat.factorial_mul_descFactorial (n := A3 + α) (k := α) (by omega)
    rw [show A3 + α - α = A3 by omega] at this
    exact_mod_cast (by linarith : (A3 + α).descFactorial α * A3.factorial = (A3 + α).factorial)
  have hT : 0 ≤ (A1.factorial : ℝ) * A2.factorial * A3.factorial / (A1 + A2 + A3 + 1).factorial :=
    by positivity
  have hP6 : Real.sqrt (α'.factorial * α.factorial * β.factorial * β'.factorial * γ.factorial *
      γ'.factorial) = α.factorial * β.factorial * β'.factorial * γ.factorial *
        Real.sqrt ((α'.factorial : ℝ) * γ'.factorial / (α.factorial * β.factorial *
          β'.factorial * γ.factorial)) := by
    rw [show (α'.factorial : ℝ) * α.factorial * β.factorial * β'.factorial * γ.factorial *
      γ'.factorial = ((α.factorial : ℝ) * β.factorial * β'.factorial * γ.factorial) ^ 2 *
        ((α'.factorial : ℝ) * γ'.factorial / (α.factorial * β.factorial * β'.factorial *
          γ.factorial)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold triangleDelta
  rw [ratFactorial_of_eq hα', ratFactorial_of_eq hα, ratFactorial_of_eq hβ,
      ratFactorial_of_eq hβ', ratFactorial_of_eq hγ,
    ratFactorial_of_eq hγ', ratFactorial_of_eq hA1, ratFactorial_of_eq hA2,
        ratFactorial_of_eq hA3,
    ratFactorial_of_eq (x := j₁ + j₂ + j₃ + 1) (n := A1 + A2 + A3 + 1) (by push_cast; linarith),
    ratFactorial_of_eq (x := j₁ + j₂ + m₃) (n := A1 + γ) (by push_cast; linarith),
    ratFactorial_of_eq (x := j₂ + j₃ - m₁) (n := A3 + α) (by push_cast; linarith), hP6, hsign,
    ← d1, ← d2]
  have hΔ := Real.sq_sqrt hT
  have hΔ0 : Real.sqrt ((A1.factorial : ℝ) * A2.factorial * A3.factorial /
      (A1 + A2 + A3 + 1).factorial) ≠ 0 := by positivity
  have hs : ((-1 : ℝ) ^ α) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  field_simp
  rw [hΔ, show ((-1 : ℝ) ^ α) ^ 4 = 1 by rw [← pow_mul, pow_mul']; norm_num]
  field_simp

/-! ## §34.2 The triangle conditions -/

open DLMF.Hypergeometric in
/-- DLMF 34.2.6: the `3j` symbol as a terminating `₃F₂` of unit argument,
`(-1)^{j₂-m₁+m₃} (j₁+j₂+m₃)! (j₂+j₃-m₁)! / (Δ(j₁j₂j₃) (j₁+j₂+j₃+1)!)`
`× ((j₁+m₁)!(j₃-m₃)! / ((j₁-m₁)!(j₂+m₂)!(j₂-m₂)!(j₃+m₃)!))^{1/2}`
`× ₃F₂(-j₁-j₂-j₃-1, -j₁+m₁, -j₃-m₃; -j₁-j₂-m₃, -j₂-j₃+m₁; 1)`.
The series terminates after `n = min(j₁-m₁, j₃+m₃)` terms; the lower parameters are
nonpositive integers `≤ -n`, so every retained Pochhammer denominator is nonzero
(`generalizedHypergeometricTruncated`, the convention of §16.2). Assumes 34.2.1–34.2.3. -/
@[dlmf 34.2.E6]
theorem wigner3j_eq_matrixHypergeometric3F2 {j₁ j₂ j₃ m₁ m₂ m₃ : ℚ}
    (h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ m₃) :
    (wigner3j j₁ j₂ j₃ m₁ m₂ m₃ : ℂ) =
      ((signPow (j₂ - m₁ + m₃) * ratFactorial (j₁ + j₂ + m₃) * ratFactorial (j₂ + j₃ - m₁) /
          (triangleDelta j₁ j₂ j₃ * ratFactorial (j₁ + j₂ + j₃ + 1)) *
          Real.sqrt (ratFactorial (j₁ + m₁) * ratFactorial (j₃ - m₃) /
            (ratFactorial (j₁ - m₁) * ratFactorial (j₂ + m₂) * ratFactorial (j₂ - m₂) *
                ratFactorial (j₃ + m₃))) : ℝ) : ℂ) *
        DLMF.Hypergeometric.generalizedHypergeometricTruncated (min ⌊j₁ - m₁⌋.toNat ⌊j₃ + m₃⌋.toNat)
          {((-j₁ - j₂ - j₃ - 1 : ℚ) : ℂ), ((-j₁ + m₁ : ℚ) : ℂ), ((-j₃ - m₃ : ℚ) : ℂ)}
          {((-j₁ - j₂ - m₃ : ℚ) : ℂ), ((-j₂ - j₃ + m₁ : ℚ) : ℂ)} 1 := by
  have h' := h
  obtain ⟨⟨⟨A1, hA1⟩, ⟨A2, hA2⟩, ⟨A3, hA3⟩⟩, ⟨⟨α, hα⟩, ⟨α', hα'⟩⟩, ⟨⟨β', hβ'⟩, ⟨β, hβ⟩⟩,
    ⟨⟨γ', hγ'⟩, ⟨γ, hγ⟩⟩, hm⟩ := h'
  have r1 : A1 + γ = α + β' := by
    have : ((A1 + γ : ℕ) : ℚ) = ((α + β' : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have r2 : A3 + α = β + γ := by
    have : ((A3 + α : ℕ) : ℚ) = ((β + γ : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hfloorA : ⌊j₁ + j₂ - j₃⌋.toNat = A1 := by rw [hA1, Int.floor_natCast, Int.toNat_natCast]
  have hfloor1 : ⌊j₁ - m₁⌋.toNat = α := by rw [hα, Int.floor_natCast, Int.toNat_natCast]
  have hfloor3 : ⌊j₃ + m₃⌋.toNat = γ := by rw [hγ, Int.floor_natCast, Int.toNat_natCast]
  have c1 : ((-j₁ - j₂ - j₃ - 1 : ℚ) : ℂ) = -((A1 : ℂ) + A2 + A3 + 1) := by
    rw [show (-j₁ - j₂ - j₃ - 1 : ℚ) = -((A1 : ℚ) + A2 + A3 + 1) by linarith]; push_cast; ring
  have c2 : ((-j₁ + m₁ : ℚ) : ℂ) = -(α : ℂ) := by
    rw [show (-j₁ + m₁ : ℚ) = -(α : ℚ) by linarith]; push_cast; ring
  have c3 : ((-j₃ - m₃ : ℚ) : ℂ) = -(γ : ℂ) := by
    rw [show (-j₃ - m₃ : ℚ) = -(γ : ℚ) by linarith]; push_cast; ring
  have c4 : ((-j₁ - j₂ - m₃ : ℚ) : ℂ) = -((A1 : ℂ) + γ) := by
    rw [show (-j₁ - j₂ - m₃ : ℚ) = -((A1 : ℚ) + γ) by linarith]; push_cast; ring
  have c5 : ((-j₂ - j₃ + m₁ : ℚ) : ℂ) = -((A3 : ℂ) + α) := by
    rw [show (-j₂ - j₃ + m₁ : ℚ) = -((A3 : ℚ) + α) by linarith]; push_cast; ring
  rw [hfloor1, hfloor3, c1, c2, c3, c4, c5, generalizedHypergeometricTruncated_wigner_min]
  unfold wigner3j
  simp only [h, ↓reduceIte]
  rw [hfloorA, sum_range_racahTerm3j_triangle_eq_projection hA1 hα, Complex.ofReal_mul,
    ofReal_sum_racahTerm3j_eq_cleared hA1 hA2 hα hβ hγ hm,
    generalizedClearedFiniteHG_racah_eq_wigner r2,
    generalizedClearedFiniteHG_wigner_eq_truncated (by omega), pochhammer_neg_coe_nat,
    pochhammer_neg_coe_nat,
    ← racah_prefactor_eq_wigner_prefactor hA1 hA2 hA3 hα hα' hβ' hβ hγ' hγ hm r1]
  push_cast
  ring

/-! ## §34.3(i) Special cases -/

/-- DLMF 34.3.1: `(j j 0; m -m 0) = (-1)^{j-m} / (2j+1)^{1/2}`, for every projection `m`
of `j`. -/
@[dlmf 34.3.E1]
theorem wigner3j_j_j_zero {j m : ℚ} (h : IsProjection j m) :
    wigner3j j j 0 m (-m) 0 = signPow (j - m) / Real.sqrt (2 * (j : ℝ) + 1) := by
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := h.2
  have hj : j = ((a : ℚ) + b) / 2 := by linarith
  have hm : m = ((b : ℚ) - a) / 2 := by linarith
  subst hj hm
  have hadm : IsAdmissible3j (((a : ℚ) + b) / 2) (((a : ℚ) + b) / 2) 0 (((b : ℚ) - a) / 2)
      (-(((b : ℚ) - a) / 2)) 0 :=
    ⟨⟨⟨a + b, by push_cast; ring⟩, ⟨0, by ring⟩, ⟨0, by ring⟩⟩,
      ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩,
      ⟨⟨b, by ring⟩, ⟨a, by ring⟩⟩,
      ⟨⟨0, by ring⟩, ⟨0, by ring⟩⟩, by ring⟩
  rw [wigner3j]
  simp only [hadm, ↓reduceIte]
  have hrange : ⌊((a : ℚ) + b) / 2 + ((a : ℚ) + b) / 2 - 0⌋.toNat = a + b := by
    rw [show ((a : ℚ) + b) / 2 + ((a : ℚ) + b) / 2 - 0 = ((a + b : ℕ) : ℚ) by push_cast; ring,
      Int.floor_natCast, Int.toNat_natCast]
  rw [hrange, Finset.sum_eq_single a]
  · unfold triangleDelta racahTerm3j
    ring_nf
    rw [show (1 : ℚ) + a + b = ((a + b + 1 : ℕ) : ℚ) by push_cast; ring,
      show (0 : ℚ) = ((0 : ℕ) : ℚ) by simp]
    simp only [← Nat.cast_add, ratFactorial_natCast, ratInvFactorial_natCast, signPow_natCast]
    have hf : ((a + b + 1).factorial : ℝ) = ((a : ℝ) + b + 1) * (a + b).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hpos : (0 : ℝ) < (a : ℝ) + b + 1 := by positivity
    have hA : (0 : ℝ) < (a.factorial : ℝ) := by positivity
    have hB : (0 : ℝ) < (b.factorial : ℝ) := by positivity
    have hAB : (0 : ℝ) < ((a + b).factorial : ℝ) := by positivity
    rw [hf, show ((0 : ℕ).factorial : ℝ) = 1 by simp,
      show (1 : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2 * (a.factorial : ℝ) ^ 2 =
        ((a.factorial : ℝ) * b.factorial) ^ 2 by ring,
      Real.sqrt_sq (by positivity),
      show ((a + b).factorial : ℝ) * 1 ^ 2 * ((((a : ℝ) + b + 1) * (a + b).factorial))⁻¹ =
        ((a : ℝ) + b + 1)⁻¹ by field_simp,
      Real.sqrt_inv]
    push_cast
    rw [show (1 : ℝ) + ((a : ℝ) * (1 / 2) + b * (1 / 2)) * 2 = a + b + 1 by ring]
    field_simp
  · intro s _ hs
    unfold racahTerm3j
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [ratInvFactorial_of_neg (x := 0 - ((a + b : ℚ)) / 2 + ((b : ℚ) - a) / 2 + s)]
      · ring
      · have : (s : ℚ) < a := by exact_mod_cast hlt
        linarith
    · rw [ratInvFactorial_of_neg (x := ((a + b : ℚ)) / 2 + -(((b : ℚ) - a) / 2) - s)]
      · ring
      · have : (a : ℚ) < s := by exact_mod_cast hgt
        linarith
  · intro ha'
    simp at ha'

/-- Close a cast equation. -/
macro "wigner_ring_cast" : tactic => `(tactic| first | ring1 | (push_cast; ring1))

/-- The symmetric Racah sum with `x₁ = y₁ = n` reduces to its single term `s = n`. -/
lemma symmetricRacahSum_intCast_intCast (n : ℤ) (x₂ x₃ y₂ y₃ : ℚ) :
    symmetricRacahSum n x₂ x₃ n y₂ y₃ =
      (-1 : ℝ) ^ n * (ratInvFactorial (x₂ - n) * ratInvFactorial (x₃ - n) *
          (ratInvFactorial (n - y₂) *
        ratInvFactorial (n - y₃))) := by
  unfold symmetricRacahSum
  rw [finsum_eq_single _ n]
  · simp only [sub_self]
    rw [show (0 : ℚ) = ((0 : ℕ) : ℚ) by simp, ratInvFactorial_natCast]
    simp
  · intro s hs
    rcases lt_or_gt_of_ne hs with h | h
    · rw [ratInvFactorial_of_neg (x := (s : ℚ) - n) (by
        have : (s : ℚ) < n := by exact_mod_cast h
        linarith)]
      ring
    · rw [ratInvFactorial_of_neg (x := (n : ℚ) - s) (by
        have : (n : ℚ) < s := by exact_mod_cast h
        linarith)]
      ring

end DLMF.WignerSymbols
