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
import DLMF.WignerSymbols.ThreeJSymmetric
import DLMF.WignerSymbols.ThreeJHahn

/-!
# The `3j` symbol

Statements of DLMF §34.3 (special cases, symmetry and orthogonality) for `wigner3j`, and the
zeros of §34.10. The `₃F₂` form 34.2.6 and the special case 34.3.1 are in
`DLMF.WignerSymbols.ThreeJSymmetric`. The recursion relations (§34.3(iii)) are in
`DLMF.WignerSymbols.ThreeJRecursion`, the relations to Legendre polynomials and spherical
harmonics (§34.3(vii)) in `DLMF.WignerSymbols.ThreeJLegendre`.


## Main results

* `wigner3j_j_j_one_zero`, `wigner3j_j_j_one_one`: DLMF 34.3.2–34.3.3.
* `wigner3j_zero_zero_zero_of_even`, `wigner3j_zero_zero_zero_of_odd`: DLMF 34.3.4–34.3.5.
* `wigner3j_stretched`, `wigner3j_top`: DLMF 34.3.6–34.3.7.
* `wigner3j_cycle`, `wigner3j_cycle₂`, `wigner3j_swap`, `wigner3j_neg`: the symmetries DLMF
  34.3.8–34.3.10.
* `wigner3j_regge₁`, `wigner3j_regge₂`: the Regge symmetries DLMF 34.3.11–34.3.12.
* `wigner3j_orthogonality_m`, `wigner3j_orthogonality_j`, `wigner3j_sum_sq`: DLMF
  34.3.16–34.3.18.
* `wigner3j_one_one_one_zero`: a nontrivial zero (DLMF §34.10).

## Implementation notes

The triangle conditions of §34.2 are in `DLMF.WignerSymbols.Basic.TriangleConditions`. Since
`wigner3j` is `0` outside the admissible range (34.2.1–34.2.3), the symmetry relations
34.3.8–34.3.12 are stated for all rational arguments.


The even case 34.3.4 of `wigner3j_zero_zero_zero_of_even` reduces the symmetric Racah sum
with zero magnetic numbers to Dixon's terminating sum 16.4.5
(`generalizedHypergeometric_dixon_terminating_even` in
`DLMF.GeneralizedHypergeometric.UnitArgument`).
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-- `symmetricRacahSum_intCast_intCast` with the coinciding arguments given by equations. -/
private lemma symmetricRacahSum_of_eq_intCast {x₁ x₂ x₃ y₁ y₂ y₃ : ℚ} (n : ℤ) (hx : x₁ = n)
    (hy : y₁ = n) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ =
      (-1 : ℝ) ^ n * (ratInvFactorial (x₂ - n) * ratInvFactorial (x₃ - n) *
          (ratInvFactorial (n - y₂) *
        ratInvFactorial (n - y₃))) := by
  subst hx hy; exact symmetricRacahSum_intCast_intCast n x₂ x₃ y₂ y₃

/-- The symmetric Racah sum with `x₁ = n + 1`, `y₁ = n` has the two terms `s = n, n + 1`. -/
private lemma symmetricRacahSum_of_eq_add_one {x₁ x₂ x₃ y₁ y₂ y₃ : ℚ} (n : ℤ) (hx : x₁ = n + 1)
    (hy : y₁ = n) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ =
      (-1 : ℝ) ^ n * (ratInvFactorial (x₂ - n) * ratInvFactorial (x₃ - n) *
          (ratInvFactorial (n - y₂) *
        ratInvFactorial (n - y₃)) - ratInvFactorial (x₂ - n - 1) * ratInvFactorial (x₃ - n - 1) *
        (ratInvFactorial (n + 1 - y₂) * ratInvFactorial (n + 1 - y₃))) := by
  subst hx hy
  unfold symmetricRacahSum
  rw [finsum_eq_sum_of_support_subset _ (s := {n, n + 1}) ?_,
    Finset.sum_pair (by omega)]
  · rw [zpow_add₀ (by norm_num)]
    push_cast
    simp only [sub_self, show ((n : ℚ) + 1 - n) = 1 by ring, ratInvFactorial_zero,
      ratInvFactorial_one]
    ring_nf
  · intro s hs
    simp only [Function.mem_support] at hs
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    simp only [not_or] at hne
    rcases lt_or_gt_of_ne hne.1 with h | h
    · apply hs
      rw [ratInvFactorial_of_neg (x := (s : ℚ) - n) (by
        have : (s : ℚ) < n := by exact_mod_cast h
        linarith)]
      ring
    · have h' : n + 1 < s := by omega
      apply hs
      rw [ratInvFactorial_of_neg (x := (n : ℚ) + 1 - s) (by
        have : (n : ℚ) + 1 < s := by exact_mod_cast h'
        linarith)]
      ring

/-- DLMF 34.3.2: `(j j 1; m -m 0) = (-1)^{j-m} 2m / (2j(2j+1)(2j+2))^{1/2}`, `j ≥ 1/2`. -/
@[dlmf 34.3.E2]
theorem wigner3j_j_j_one_zero {j m : ℚ} (h : IsProjection j m) (hj : 1 / 2 ≤ j) :
    wigner3j j j 1 m (-m) 0 =
      signPow (j - m) * (2 * (m : ℝ)) /
        Real.sqrt (2 * (j : ℝ) * (2 * j + 1) * (2 * j + 2)) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  obtain rfl : j = ((p : ℚ) + q) / 2 := by linarith
  obtain rfl : m = ((q : ℚ) - p) / 2 := by linarith
  rw [show (2 * ((((p : ℚ) + q) / 2 : ℚ) : ℝ) * (2 * (((p : ℚ) + q) / 2 : ℚ) + 1) *
      (2 * (((p : ℚ) + q) / 2 : ℚ) + 2)) = (((p : ℚ) + q : ℚ) : ℝ) * (((p : ℚ) + q : ℚ) + 1) *
      (((p : ℚ) + q : ℚ) + 2) by push_cast; ring]
  rcases p with _ | r
  · obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by
      have : (1 : ℚ) ≤ q := by push_cast at hj; linarith
      have : 1 ≤ q := by exact_mod_cast this
      omega⟩
    have hadm : IsAdmissible3j ((((0 : ℕ) : ℚ) + ((c + 1 : ℕ) : ℚ)) / 2)
        ((((0 : ℕ) : ℚ) + ((c + 1 : ℕ) : ℚ)) / 2) 1
        (((((c + 1 : ℕ) : ℚ) : ℚ) - (0 : ℕ)) / 2) (-(((((c + 1 : ℕ) : ℚ) : ℚ) - (0 : ℕ)) / 2)) 0 :=
      ⟨⟨⟨c, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩⟩,
          ⟨⟨0, by wigner_ring_cast⟩, ⟨c + 1, by wigner_ring_cast⟩⟩,
        ⟨⟨c + 1, by wigner_ring_cast⟩, ⟨0, by wigner_ring_cast⟩⟩,
            ⟨⟨1, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩⟩, by ring⟩
    have hR : (0 : ℝ) ≤ ((1 + c).factorial : ℝ) := by positivity
    have hY : (0 : ℝ) ≤ ((c + 1 : ℝ)) * (c + 2) * (c + 3) := by positivity
    rw [show ((((0 : ℕ) : ℚ) + ((c + 1 : ℕ) : ℚ) : ℚ) : ℝ) *
        ((((0 : ℕ) : ℚ) + ((c + 1 : ℕ) : ℚ) : ℚ) + 1) *
        ((((0 : ℕ) : ℚ) + ((c + 1 : ℕ) : ℚ) : ℚ) + 2) =
      ((c + 1 : ℝ)) * (c + 2) * (c + 3) by push_cast; ring]
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum hadm, symmetricRacahSum_swap_x12,
        symmetricRacahSum_swap_y12,
      symmetricRacahSum_of_eq_add_one ((((0 : ℕ) : ℕ) : ℤ) - 1) (by push_cast; ring)
          (by push_cast; ring),
      signPow_of_eq (n := 0) (by push_cast; ring),
      signPow_of_eq (n := (((0 : ℕ) : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
      zpow_sub_one₀ (by norm_num), zpow_natCast, zpow_zero, one_mul,
      sqrt_eq_div_sqrt_of_eq hR hY, div_mul_eq_mul_div]
    · congr 1
      wigner_cast_ring
      wigner_fin_simp
    · wigner_cast_ring
      wigner_fin_simp
  · have hadm : IsAdmissible3j ((((r + 1 : ℕ) : ℚ) + (q : ℚ)) / 2)
        ((((r + 1 : ℕ) : ℚ) + (q : ℚ)) / 2) 1
        ((((q : ℚ) : ℚ) - (r + 1 : ℕ)) / 2) (-((((q : ℚ) : ℚ) - (r + 1 : ℕ)) / 2)) 0 :=
      ⟨⟨⟨r + q, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩⟩,
          ⟨⟨r + 1, by wigner_ring_cast⟩, ⟨q, by wigner_ring_cast⟩⟩,
        ⟨⟨q, by wigner_ring_cast⟩, ⟨r + 1, by wigner_ring_cast⟩⟩,
            ⟨⟨1, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩⟩, by ring⟩
    have hR : (0 : ℝ) ≤ ((1 + r).factorial * q.factorial : ℝ) := by positivity
    have hY : (0 : ℝ) ≤ ((r + q + 1 : ℝ)) * (r + q + 2) * (r + q + 3) := by positivity
    rw [show ((((r + 1 : ℕ) : ℚ) + (q : ℚ) : ℚ) : ℝ) *
        ((((r + 1 : ℕ) : ℚ) + (q : ℚ) : ℚ) + 1) * ((((r + 1 : ℕ) : ℚ) + (q : ℚ) : ℚ) + 2) =
      ((r + q + 1 : ℝ)) * (r + q + 2) * (r + q + 3) by push_cast; ring]
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum hadm, symmetricRacahSum_swap_x12,
        symmetricRacahSum_swap_y12,
      symmetricRacahSum_of_eq_add_one ((((r + 1 : ℕ) : ℕ) : ℤ) - 1) (by push_cast; ring)
          (by push_cast; ring),
      signPow_of_eq (n := 0) (by push_cast; ring),
      signPow_of_eq (n := (((r + 1 : ℕ) : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
      zpow_sub_one₀ (by norm_num), zpow_natCast, zpow_zero, one_mul,
      sqrt_eq_div_sqrt_of_eq hR hY, div_mul_eq_mul_div]
    · congr 1
      wigner_cast_ring
      wigner_fin_simp
    · wigner_cast_ring
      wigner_fin_simp

/-- DLMF 34.3.3: `(j j 1; m -m-1 1) = (-1)^{j-m} (2(j-m)(j+m+1) / (2j(2j+1)(2j+2)))^{1/2}`,
`j ≥ 1/2`. -/
@[dlmf 34.3.E3]
theorem wigner3j_j_j_one_one {j m : ℚ} (h : IsProjection j m) (hj : 1 / 2 ≤ j) :
    wigner3j j j 1 m (-m - 1) 1 =
      signPow (j - m) * Real.sqrt (2 * ((j : ℝ) - m) * (j + m + 1) /
        (2 * (j : ℝ) * (2 * j + 1) * (2 * j + 2))) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  obtain rfl : j = ((p : ℚ) + q) / 2 := by linarith
  obtain rfl : m = ((q : ℚ) - p) / 2 := by linarith
  rcases Nat.eq_zero_or_eq_succ_pred p with h0 | h0
  · subst h0
    rw [wigner3j_of_not]
    · push_cast; simp
    · rintro ⟨-, -, ⟨-, ⟨k, hk⟩⟩, -⟩
      push_cast at hk
      have := (Nat.cast_nonneg (α := ℚ) k); linarith
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨_, h0⟩
  have hadm : IsAdmissible3j ((((r + 1 : ℕ) : ℚ) + q) / 2) ((((r + 1 : ℕ) : ℚ) + q) / 2) 1
      (((q : ℚ) - ((r + 1 : ℕ) : ℚ)) / 2) (-(((q : ℚ) - ((r + 1 : ℕ) : ℚ)) / 2) - 1) 1 :=
    ⟨⟨⟨r + q, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩, ⟨1, by wigner_ring_cast⟩⟩,
        ⟨⟨r + 1, by wigner_ring_cast⟩, ⟨q, by wigner_ring_cast⟩⟩,
      ⟨⟨q + 1, by wigner_ring_cast⟩, ⟨r, by wigner_ring_cast⟩⟩,
          ⟨⟨0, by wigner_ring_cast⟩, ⟨2, by wigner_ring_cast⟩⟩, by ring⟩
  rw [wigner3j_eq_sqrt_mul_symmetricRacahSum hadm, symmetricRacahSum_swap_x23,
      symmetricRacahSum_swap_x12, symmetricRacahSum_swap_y12,
    symmetricRacahSum_of_eq_intCast (r : ℤ) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := -1) (by push_cast; ring),
    signPow_of_eq (n := ((r + 1 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast, zpow_natCast,
    show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num]
  rw [show ∀ A X : ℝ, -1 * A * ((-1) ^ r * X) = (-1) ^ (r + 1) * (A * X) from
    fun A X => by ring]
  congr 1
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_cast_nonneg
  · wigner_cast_nonneg
  · wigner_cast_ring
    wigner_fin_simp

/-! ### Dixon's identity for the symmetric Racah sum -/

section Dixon

open DLMF.Hypergeometric

/-- `(m+1)_t = (m+t)!/m!`. -/
private lemma pochhammer_natCast_add_one (m t : ℕ) :
    pochhammer ((m : ℂ) + 1) t = ((m + t).factorial : ℂ) / m.factorial := by
  have h := Nat.factorial_mul_ascFactorial m t
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [eq_div_iff hm, pochhammer, show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring,
    ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial, ← h]
  push_cast; ring

/-- `(-M)_t = (-1)^t M!/(M-t)!` for `t ≤ M`. -/
private lemma pochhammer_neg_natCast (M t : ℕ) (ht : t ≤ M) :
    pochhammer (-(M : ℂ)) t = (-1) ^ t * ((M.factorial : ℂ) / (M - t).factorial) := by
  have h := pochhammer_reflect (((M - t : ℕ) : ℂ) + 1) t
  rw [show (1 : ℂ) - (((M - t : ℕ) : ℂ) + 1) - t = -(M : ℂ) by push_cast [ht]; ring,
    pochhammer_natCast_add_one, Nat.sub_add_cancel ht] at h
  exact h

/-- Dixon's identity in factorial form, from the even terminating Dixon sum. -/
private lemma dixon_factorial_sum (A B C : ℕ) (hB : A ≤ B) (hC : A ≤ C) :
    ∑ t ∈ range (2 * A + 1), (-1 : ℂ) ^ t / ((2 * A - t).factorial * (A + B - t).factorial *
      (A + C - t).factorial * t.factorial * (B - A + t).factorial * (C - A + t).factorial) =
      (-1) ^ A * ((A + B + C).factorial / (A.factorial * B.factorial * C.factorial *
        (A + B).factorial * (B + C).factorial * (A + C).factorial)) := by
  have hb : LowerParametersRegular
      {1 - (-((A : ℂ) + B)) - 2 * A, 1 - (-((A : ℂ) + C)) - 2 * A} := by
    intro x hx n hn
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have : ((B - A + 1 + n : ℕ) : ℂ) = 0 := by push_cast [hB]; linear_combination hn
      exact absurd (by exact_mod_cast this : B - A + 1 + n = 0) (by omega)
    · have : ((C - A + 1 + n : ℕ) : ℂ) = 0 := by push_cast [hC]; linear_combination hn
      exact absurd (by exact_mod_cast this : C - A + 1 + n = 0) (by omega)
  have hD := generalizedHypergeometric_dixon_terminating_even A (-((A : ℂ) + B)) (-((A : ℂ) + C)) hb
  have hf : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 := fun m => by exact_mod_cast m.factorial_ne_zero
  have hterm : ∀ t ∈ range (2 * A + 1),
      generalizedHypergeometricCoeff {(-(2 * A) : ℂ), -((A : ℂ) + B),
      -((A : ℂ) + C)} {1 - (-((A : ℂ) + B)) - 2 * A, 1 - (-((A : ℂ) + C)) - 2 * A} t * 1 ^ t =
      ((2 * A).factorial * (A + B).factorial * (A + C).factorial * (B - A).factorial *
        (C - A).factorial : ℂ) * ((-1 : ℂ) ^ t / ((2 * A - t).factorial *
          (A + B - t).factorial * (A + C - t).factorial * t.factorial *
            (B - A + t).factorial * (C - A + t).factorial)) := by
    intro t ht
    have ht' : t ≤ 2 * A := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have h1 := pochhammer_neg_natCast (2 * A) t ht'
    have h2 := pochhammer_neg_natCast (A + B) t (by omega)
    have h3 := pochhammer_neg_natCast (A + C) t (by omega)
    have h4 := pochhammer_natCast_add_one (B - A) t
    have h5 := pochhammer_natCast_add_one (C - A) t
    push_cast at h1 h2 h3
    rw [show ((B - A : ℕ) : ℂ) + 1 = 1 - (-((A : ℂ) + B)) - 2 * A by push_cast [hB]; ring] at h4
    rw [show ((C - A : ℕ) : ℂ) + 1 = 1 - (-((A : ℂ) + C)) - 2 * A by push_cast [hC]; ring] at h5
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
        Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, one_pow, mul_one]
    rw [h1, h2, h3, h4, h5]
    have := hf (2 * A - t); have := hf (A + B - t); have := hf (A + C - t); have := hf t
    have := hf (B - A + t); have := hf (C - A + t); have := hf (B - A); have := hf (C - A)
    have hs2 : (-1 : ℂ) ^ (t * 2) = 1 := by rw [mul_comm, pow_mul]; simp
    field_simp
    linear_combination ((2 * A).factorial * (A + B).factorial * (A + C).factorial : ℂ) * hs2
  unfold generalizedHypergeometricTruncated at hD
  rw [sum_congr rfl hterm, ← mul_sum] at hD
  have hP1 := pochhammer_neg_natCast (A + B + C) A (by omega)
  have hP2 := pochhammer_neg_natCast B A hB
  have hP3 := pochhammer_neg_natCast C A hC
  rw [show -((A + B + C : ℕ) : ℂ) = -((A : ℂ) + B) + -((A : ℂ) + C) + A by push_cast; ring,
    show A + B + C - A = B + C by omega] at hP1
  rw [show -(B : ℂ) = -((A : ℂ) + B) + A by ring] at hP2
  rw [show -(C : ℂ) = -((A : ℂ) + C) + A by ring] at hP3
  rw [hP1, hP2, hP3] at hD
  have hM : ((2 * A).factorial * (A + B).factorial * (A + C).factorial * (B - A).factorial *
      (C - A).factorial : ℂ) ≠ 0 := by
    have := hf (2 * A); have := hf (A + B); have := hf (A + C); have := hf (B - A)
    have := hf (C - A)
    positivity
  apply mul_left_cancel₀ hM
  rw [hD]
  have hs2 : (-1 : ℂ) ^ (A * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  have := hf A; have := hf B; have := hf C; have := hf (B + C); have := hf (A + B + C)
  have := hf (2 * A); have := hf (A + B); have := hf (A + C); have := hf (B - A)
  have := hf (C - A)
  field_simp
  linear_combination -hs2

/-- Dixon's identity for the symmetric Racah sum, when `A` is the smallest parameter. -/
private lemma symmetricRacahSum_dixon_of_le (A B C : ℕ) (hB : A ≤ B) (hC : A ≤ C) :
    symmetricRacahSum ((2 * A : ℕ) : ℚ) ((A + B : ℕ) : ℚ) ((A + C : ℕ) : ℚ) 0
      ((A : ℚ) - B) ((A : ℚ) - C) =
      (-1) ^ A * ((A + B + C).factorial / (A.factorial * B.factorial * C.factorial *
        (A + B).factorial * (B + C).factorial * (A + C).factorial)) := by
  unfold symmetricRacahSum
  rw [finsum_eq_sum_of_support_subset _
    (s := (range (2 * A + 1)).map Nat.castEmbedding) ?_, Finset.sum_map]
  · apply Complex.ofReal_injective
    have hD := dixon_factorial_sum A B C hB hC
    push_cast
    rw [← hD]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ≤ 2 * A := Nat.lt_succ_iff.mp (mem_range.mp ht)
    simp only [Nat.castEmbedding_apply, Int.cast_natCast, zpow_natCast]
    rw [ratInvFactorial_of_eq (n := 2 * A - t) (by push_cast [ht']; ring),
      ratInvFactorial_of_eq (n := A + B - t) (by push_cast [show t ≤ A + B by omega]; ring),
      ratInvFactorial_of_eq (n := A + C - t) (by push_cast [show t ≤ A + C by omega]; ring),
      ratInvFactorial_of_eq (n := t) (by ring),
      ratInvFactorial_of_eq (n := B - A + t) (by push_cast [hB]; ring),
      ratInvFactorial_of_eq (n := C - A + t) (by push_cast [hC]; ring)]
    push_cast
    field_simp
  · intro s hs
    simp only [Function.mem_support] at hs
    have h1 : ratInvFactorial (((2 * A : ℕ) : ℚ) - s) ≠ 0 := fun h0 => hs (by rw [h0]; ring)
    have h2 : ratInvFactorial ((s : ℚ) - 0) ≠ 0 := fun h0 => hs (by rw [h0]; ring)
    rw [Ne, ratInvFactorial_eq_zero_iff_neg, not_lt] at h1 h2
    simp only [coe_map, Nat.castEmbedding_apply, coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨s.toNat, ?_, Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℚ) ≤ s))⟩
    have : (s : ℚ) ≤ ((2 * A : ℕ) : ℚ) := by linarith
    have h3 : s ≤ ((2 * A : ℕ) : ℤ) := by exact_mod_cast this
    omega

/-- Dixon's identity for the symmetric Racah sum with parameters `a, b, c`. -/
private lemma symmetricRacahSum_dixon (a b c : ℕ) :
    symmetricRacahSum ((2 * a : ℕ) : ℚ) ((a + b : ℕ) : ℚ) ((a + c : ℕ) : ℚ) 0
      ((a : ℚ) - b) ((a : ℚ) - c) =
      (-1) ^ a * ((a + b + c).factorial / (a.factorial * b.factorial * c.factorial *
        (a + b).factorial * (b + c).factorial * (a + c).factorial)) := by
  have hswap : ∀ a b c : ℕ, symmetricRacahSum ((2 * a : ℕ) : ℚ) ((a + b : ℕ) : ℚ)
      ((a + c : ℕ) : ℚ) 0 ((a : ℚ) - b) ((a : ℚ) - c) = symmetricRacahSum ((2 * a : ℕ) : ℚ)
        ((a + c : ℕ) : ℚ) ((a + b : ℕ) : ℚ) 0 ((a : ℚ) - c) ((a : ℚ) - b) := fun a b c => by
    rw [symmetricRacahSum_swap_x23, symmetricRacahSum_swap_y23]
  have hshift : ∀ a b c : ℕ, symmetricRacahSum ((2 * a : ℕ) : ℚ) ((a + b : ℕ) : ℚ)
      ((a + c : ℕ) : ℚ) 0 ((a : ℚ) - b) ((a : ℚ) - c) = (-1 : ℝ) ^ ((a : ℤ) - b) *
        symmetricRacahSum ((2 * b : ℕ) : ℚ) ((b + a : ℕ) : ℚ) ((b + c : ℕ) : ℚ) 0
          ((b : ℚ) - a) ((b : ℚ) - c) := fun a b c => by
    rw [← symmetricRacahSum_add_intCast _ _ _ _ _ _ ((a : ℚ) - b) ((a : ℤ) - b)
        (by push_cast; ring),
      symmetricRacahSum_swap_x12, symmetricRacahSum_swap_y12]
    congr 1 <;> push_cast <;> ring
  have hK : ∀ a b c : ℕ, ((a + b + c).factorial / (a.factorial * b.factorial * c.factorial *
      (a + b).factorial * (b + c).factorial * (a + c).factorial) : ℝ) =
      (b + a + c).factorial / (b.factorial * a.factorial * c.factorial *
        (b + a).factorial * (a + c).factorial * (b + c).factorial) := fun a b c => by
    rw [Nat.add_comm b a]; ring
  have hK' : ∀ a b c : ℕ, ((a + b + c).factorial / (a.factorial * b.factorial * c.factorial *
      (a + b).factorial * (b + c).factorial * (a + c).factorial) : ℝ) =
      (a + c + b).factorial / (a.factorial * c.factorial * b.factorial *
        (a + c).factorial * (c + b).factorial * (a + b).factorial) := fun a b c => by
    rw [Nat.add_comm c b, Nat.add_right_comm a c b]; ring
  have hcase2 : ∀ a b c : ℕ, b ≤ a → b ≤ c → symmetricRacahSum ((2 * a : ℕ) : ℚ)
      ((a + b : ℕ) : ℚ) ((a + c : ℕ) : ℚ) 0 ((a : ℚ) - b) ((a : ℚ) - c) =
      (-1) ^ a * ((a + b + c).factorial / (a.factorial * b.factorial * c.factorial *
        (a + b).factorial * (b + c).factorial * (a + c).factorial)) := fun a b c hba hbc => by
    rw [hshift, symmetricRacahSum_dixon_of_le b a c hba hbc, ← hK, ← mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  rcases le_total a b with hab | hab
  · rcases le_total a c with hac | hac
    · exact symmetricRacahSum_dixon_of_le a b c hab hac
    · rw [hswap, hcase2 a c b hac (by omega), hK']
  · rcases le_total b c with hbc | hbc
    · exact hcase2 a b c hab hbc
    · rw [hswap, hcase2 a c b (by omega) (by omega), hK']

end Dixon

/-- DLMF 34.3.4–34.3.5, `J = j₁ + j₂ + j₃ = 2n` even:
`(j₁ j₂ j₃; 0 0 0) = (-1)^{J/2} ((J-2j₁)!(J-2j₂)!(J-2j₃)!/(J+1)!)^{1/2}`
`× (J/2)! / ((J/2-j₁)!(J/2-j₂)!(J/2-j₃)!)`, for integers `jᵣ` satisfying the triangle
conditions. -/
@[dlmf 34.3.E4, dlmf 34.3.E5]
theorem wigner3j_zero_zero_zero_of_even {j₁ j₂ j₃ : ℚ} (h : IsTriad j₁ j₂ j₃)
    (h₁ : IsNatQ j₁) (h₂ : IsNatQ j₂) (h₃ : IsNatQ j₃) (n : ℕ) (hJ : j₁ + j₂ + j₃ = 2 * n) :
    wigner3j j₁ j₂ j₃ 0 0 0 =
      (-1 : ℝ) ^ n * Real.sqrt (ratFactorial (2 * n - 2 * j₁) * ratFactorial (2 * n - 2 * j₂) *
        ratFactorial (2 * n - 2 * j₃) / ratFactorial (2 * n + 1)) *
        (n.factorial / (ratFactorial (n - j₁) * ratFactorial (n - j₂) *
            ratFactorial (n - j₃))) := by
  obtain ⟨p₁, rfl⟩ := h₁
  obtain ⟨p₂, rfl⟩ := h₂
  obtain ⟨p₃, rfl⟩ := h₃
  obtain ⟨⟨x₃, hx₃⟩, ⟨x₂, hx₂⟩, ⟨x₁, hx₁⟩⟩ := h
  have hJ' : p₁ + p₂ + p₃ = 2 * n := by exact_mod_cast hJ
  have e₃ : p₁ + p₂ = p₃ + x₃ := by exact_mod_cast (by linarith : (p₁ : ℚ) + p₂ = p₃ + x₃)
  have e₂ : p₁ + p₃ = p₂ + x₂ := by exact_mod_cast (by linarith : (p₁ : ℚ) + p₃ = p₂ + x₂)
  have e₁ : p₂ + p₃ = p₁ + x₁ := by exact_mod_cast (by linarith : (p₂ : ℚ) + p₃ = p₁ + x₁)
  -- the Dixon parameters `a = n - j₃`, `b = n - j₂`, `c = n - j₁`
  obtain ⟨a, b, c, rfl, rfl, rfl, rfl⟩ : ∃ a b c : ℕ, p₁ = a + b ∧ p₂ = a + c ∧ p₃ = b + c ∧
      n = a + b + c := ⟨n - p₃, n - p₂, n - p₁, by omega, by omega, by omega, by omega⟩
  have hadm : IsAdmissible3j ((a + b : ℕ) : ℚ) ((a + c : ℕ) : ℚ) ((b + c : ℕ) : ℚ) 0 0 0 :=
    ⟨⟨⟨x₃, hx₃⟩, ⟨x₂, hx₂⟩, ⟨x₁, hx₁⟩⟩, ⟨⟨a + b, by simp⟩, ⟨a + b, by simp⟩⟩,
      ⟨⟨a + c, by simp⟩, ⟨a + c, by simp⟩⟩, ⟨⟨b + c, by simp⟩, ⟨b + c, by simp⟩⟩, by ring⟩
  rw [wigner3j_eq_sqrt_mul_symmetricRacahSum hadm]
  have hS := symmetricRacahSum_dixon a b c
  rw [show symmetricRacahSum (((a + b : ℕ) : ℚ) + ((a + c : ℕ) : ℚ) - ((b + c : ℕ) : ℚ))
      (((a + b : ℕ) : ℚ) - 0) (((a + c : ℕ) : ℚ) + 0) 0 (((a + c : ℕ) : ℚ) -
        ((b + c : ℕ) : ℚ) - 0) (((a + b : ℕ) : ℚ) - ((b + c : ℕ) : ℚ) + 0) =
      symmetricRacahSum ((2 * a : ℕ) : ℚ) ((a + b : ℕ) : ℚ) ((a + c : ℕ) : ℚ) 0
        ((a : ℚ) - b) ((a : ℚ) - c) by congr 1 <;> push_cast <;> ring, hS,
    signPow_of_eq (n := (b : ℤ) - c) (by push_cast; ring)]
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by exact_mod_cast m.factorial_ne_zero
  set P : ℕ := a + b with hP
  set Q : ℕ := a + c with hQ
  set R : ℕ := b + c with hR
  set N : ℕ := a + b + c with hN
  rw [ratFactorial_of_eq (x := (P : ℚ) + Q - R) (n := 2 * a) (by push_cast [hP, hQ, hR]; ring),
    ratFactorial_of_eq (x := (P : ℚ) - Q + R) (n := 2 * b) (by push_cast [hP, hQ, hR]; ring),
    ratFactorial_of_eq (x := -(P : ℚ) + Q + R) (n := 2 * c) (by push_cast [hP, hQ, hR]; ring),
    ratFactorial_of_eq (x := (P : ℚ) + Q + R + 1) (n := 2 * N + 1)
      (by push_cast [hP, hQ, hR, hN]; ring),
    ratFactorial_of_eq (x := (P : ℚ) + 0) (n := P) (by ring),
    ratFactorial_of_eq (x := (P : ℚ) - 0) (n := P) (by ring),
    ratFactorial_of_eq (x := (Q : ℚ) + 0) (n := Q) (by ring),
    ratFactorial_of_eq (x := (Q : ℚ) - 0) (n := Q) (by ring),
    ratFactorial_of_eq (x := (R : ℚ) + 0) (n := R) (by ring),
    ratFactorial_of_eq (x := (R : ℚ) - 0) (n := R) (by ring),
    ratFactorial_of_eq (x := 2 * (N : ℚ) - 2 * P) (n := 2 * c) (by push_cast [hP, hN]; ring),
    ratFactorial_of_eq (x := 2 * (N : ℚ) - 2 * Q) (n := 2 * b) (by push_cast [hQ, hN]; ring),
    ratFactorial_of_eq (x := 2 * (N : ℚ) - 2 * R) (n := 2 * a) (by push_cast [hR, hN]; ring),
    ratFactorial_of_eq (x := 2 * (N : ℚ) + 1) (n := 2 * N + 1) (by push_cast; ring),
    ratFactorial_of_eq (x := (N : ℚ) - P) (n := c) (by push_cast [hP, hN]; ring),
    ratFactorial_of_eq (x := (N : ℚ) - Q) (n := b) (by push_cast [hQ, hN]; ring),
    ratFactorial_of_eq (x := (N : ℚ) - R) (n := a) (by push_cast [hR, hN]; ring)]
  have hX : (0 : ℝ) ≤ ((2 * a).factorial : ℝ) * (2 * b).factorial * (2 * c).factorial /
      (2 * N + 1).factorial := by positivity
  rw [show ((P.factorial : ℝ) * P.factorial * Q.factorial * Q.factorial * R.factorial *
      R.factorial) = ((P.factorial : ℝ) * Q.factorial * R.factorial) ^ 2 by ring,
    Real.sqrt_mul hX, Real.sqrt_sq (by positivity)]
  have hsgn : (-1 : ℝ) ^ ((b : ℤ) - c) * (-1) ^ a = (-1) ^ N := by
    rw [show ((b : ℤ) - c) = ((b + c : ℕ) : ℤ) - 2 * (c : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num,
      one_zpow, div_one, ← pow_add, hN]
    ring_nf
  rw [← hsgn, show ((2 * c).factorial : ℝ) * (2 * b).factorial * (2 * a).factorial =
    (2 * a).factorial * (2 * b).factorial * (2 * c).factorial by ring]
  field_simp

/-! ### Single-term evaluations -/

/-- Finish `s * √A * B = s * √C` from `A * B² = C`. -/
macro "wigner_finish" : tactic => `(tactic|
  (simp only [mul_assoc]
   congr 1
   apply sqrt_mul_eq_sqrt_of_eq (by positivity) (by positivity)
   first | (field_simp; done) | (field_simp; ring1)))

/-- The symmetric Racah sum with `x₁ = y₁ = 0`. -/
private lemma symmetricRacahSum_x₁_y₁_zero (x₂ x₃ y₂ y₃ : ℚ) :
    symmetricRacahSum 0 x₂ x₃ 0 y₂ y₃ = ratInvFactorial x₂ * ratInvFactorial x₃ *
        (ratInvFactorial (-y₂) * ratInvFactorial (-y₃)) := by
  have := symmetricRacahSum_intCast_intCast 0 x₂ x₃ y₂ y₃
  simp only [Int.cast_zero, sub_zero, zero_sub, zpow_zero, one_mul] at this
  exact this

/-- The symmetric Racah sum with `x₂ = y₁ = 0`. -/
private lemma symmetricRacahSum_x₂_y₁_zero (x₁ x₃ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ 0 x₃ 0 y₂ y₃ = ratInvFactorial x₁ * ratInvFactorial x₃ *
        (ratInvFactorial (-y₂) * ratInvFactorial (-y₃)) := by
  rw [symmetricRacahSum_swap_x12, symmetricRacahSum_x₁_y₁_zero]

/-- The symmetric Racah sum with `x₃ = y₁ = 0`. -/
private lemma symmetricRacahSum_x₃_y₁_zero (x₁ x₂ y₂ y₃ : ℚ) :
    symmetricRacahSum x₁ x₂ 0 0 y₂ y₃ = ratInvFactorial x₁ * ratInvFactorial x₂ *
        (ratInvFactorial (-y₂) * ratInvFactorial (-y₃)) := by
  rw [← symmetricRacahSum_cycle_x, symmetricRacahSum_x₁_y₁_zero]

/-- DLMF 34.3.6: the stretched case `j₃ = j₁ + j₂`,
`(j₁ j₂ j₁+j₂; m₁ m₂ -m₁-m₂) = (-1)^{j₁-j₂+m₁+m₂}`
`× ((2j₁)!(2j₂)!(j₁+j₂+m₁+m₂)!(j₁+j₂-m₁-m₂)!`
`/ ((2j₁+2j₂+1)!(j₁+m₁)!(j₁-m₁)!(j₂+m₂)!(j₂-m₂)!))^{1/2}`.
-/
@[dlmf 34.3.E6]
theorem wigner3j_stretched {j₁ j₂ m₁ m₂ : ℚ} (h₁ : IsProjection j₁ m₁)
    (h₂ : IsProjection j₂ m₂) :
    wigner3j j₁ j₂ (j₁ + j₂) m₁ m₂ (-m₁ - m₂) =
      signPow (j₁ - j₂ + m₁ + m₂) * Real.sqrt (ratFactorial (2 * j₁) * ratFactorial (2 * j₂) *
        ratFactorial (j₁ + j₂ + m₁ + m₂) * ratFactorial (j₁ + j₂ - m₁ - m₂) /
        (ratFactorial (2 * j₁ + 2 * j₂ + 1) * ratFactorial (j₁ + m₁) * ratFactorial (j₁ - m₁) *
            ratFactorial (j₂ + m₂) *
          ratFactorial (j₂ - m₂))) := by
  obtain ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ := h₁
  obtain ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ := h₂
  obtain rfl : j₁ = ((p₁ : ℚ) + q₁) / 2 := by linarith
  obtain rfl : m₁ = ((q₁ : ℚ) - p₁) / 2 := by linarith
  obtain rfl : j₂ = ((p₂ : ℚ) + q₂) / 2 := by linarith
  obtain rfl : m₂ = ((q₂ : ℚ) - p₂) / 2 := by linarith
  have hadm : IsAdmissible3j (((p₁ : ℚ) + q₁) / 2) (((p₂ : ℚ) + q₂) / 2)
      (((p₁ : ℚ) + q₁) / 2 + ((p₂ : ℚ) + q₂) / 2) (((q₁ : ℚ) - p₁) / 2)
      (((q₂ : ℚ) - p₂) / 2) (-(((q₁ : ℚ) - p₁) / 2) - ((q₂ : ℚ) - p₂) / 2) :=
    ⟨⟨⟨0, by wigner_ring_cast⟩, ⟨p₁ + q₁, by wigner_ring_cast⟩, ⟨p₂ + q₂, by wigner_ring_cast⟩⟩,
      ⟨⟨p₁, by wigner_ring_cast⟩, ⟨q₁, by wigner_ring_cast⟩⟩,
      ⟨⟨p₂, by wigner_ring_cast⟩, ⟨q₂, by wigner_ring_cast⟩⟩,
      ⟨⟨q₁ + q₂, by wigner_ring_cast⟩, ⟨p₁ + p₂, by wigner_ring_cast⟩⟩, by ring⟩
  rw [wigner3j_eq_sqrt_mul_symmetricRacahSum hadm, sub_self, symmetricRacahSum_x₁_y₁_zero]
  ring_nf
  simp only [one_add_natCast_eq, ← Nat.cast_add, ratFactorial_natCast, ratInvFactorial_natCast,
    ratFactorial_zero, one_mul]
  wigner_finish

/-- DLMF 34.3.7: `(j₁ j₂ j₃; j₁ -j₁-m₃ m₃) = (-1)^{j₁-j₂-m₃}`
`× ((2j₁)!(-j₁+j₂+j₃)!(j₁+j₂+m₃)!(j₃-m₃)!`
`/ ((j₁+j₂+j₃+1)!(j₁-j₂+j₃)!(j₁+j₂-j₃)!(-j₁+j₂-m₃)!(j₃+m₃)!))^{1/2}`,
assuming the triangle conditions and that `m₃` and `-j₁-m₃` are projections of `j₃` and `j₂`.
-/
@[dlmf 34.3.E7]
theorem wigner3j_top {j₁ j₂ j₃ m₃ : ℚ} (h : IsTriad j₁ j₂ j₃) (h₂ : IsProjection j₂ (-j₁ - m₃))
    (h₃ : IsProjection j₃ m₃) :
    wigner3j j₁ j₂ j₃ j₁ (-j₁ - m₃) m₃ =
      signPow (j₁ - j₂ - m₃) * Real.sqrt (ratFactorial (2 * j₁) * ratFactorial (-j₁ + j₂ + j₃) *
        ratFactorial (j₁ + j₂ + m₃) * ratFactorial (j₃ - m₃) /
        (ratFactorial (j₁ + j₂ + j₃ + 1) * ratFactorial (j₁ - j₂ + j₃) *
            ratFactorial (j₁ + j₂ - j₃) *
          ratFactorial (-j₁ + j₂ - m₃) * ratFactorial (j₃ + m₃))) := by
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := h₂
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := h₃
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + c + e) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + c + e) / 2 := by linarith
  obtain rfl : m₃ = ((e : ℚ) - a₂ - c) / 2 := by linarith
  have hadm : IsAdmissible3j (((a₁ : ℚ) + a₂) / 2) (((a₁ : ℚ) + c + e) / 2)
      (((a₂ : ℚ) + c + e) / 2) (((a₁ : ℚ) + a₂) / 2)
      (-(((a₁ : ℚ) + a₂) / 2) - ((e : ℚ) - a₂ - c) / 2) (((e : ℚ) - a₂ - c) / 2) :=
    ⟨⟨⟨a₁, by wigner_ring_cast⟩, ⟨a₂, by wigner_ring_cast⟩, ⟨c + e, by wigner_ring_cast⟩⟩,
      ⟨⟨0, by wigner_ring_cast⟩, ⟨a₁ + a₂, by wigner_ring_cast⟩⟩,
      ⟨⟨a₁ + e, by wigner_ring_cast⟩, ⟨c, by wigner_ring_cast⟩⟩,
      ⟨⟨a₂ + c, by wigner_ring_cast⟩, ⟨e, by wigner_ring_cast⟩⟩, by ring⟩
  rw [wigner3j_eq_sqrt_mul_symmetricRacahSum hadm]
  ring_nf
  simp only [symmetricRacahSum_x₂_y₁_zero, neg_neg, one_add_natCast_eq,
      ← Nat.cast_add, ratFactorial_natCast,
    ratInvFactorial_natCast, ratFactorial_zero, mul_one]
  wigner_finish

/-! ## §34.3(ii) Symmetry -/

/-- DLMF 34.3.8, first equality: invariance under the cyclic permutation of the columns. -/
@[dlmf 34.3.E8]
theorem wigner3j_cycle (j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ = wigner3j j₂ j₃ j₁ m₂ m₃ m₁ := by
  by_cases hm : m₁ + m₂ + m₃ = 0
  swap
  · rw [wigner3j_eq_zero_of_add_add_ne_zero hm,
        wigner3j_eq_zero_of_add_add_ne_zero (fun h => hm (by linarith))]
  obtain rfl : m₃ = -m₁ - m₂ := by linarith
  have hiff : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂) ↔
      IsAdmissible3j j₂ j₃ j₁ m₂ (-m₁ - m₂) m₁ := by
    unfold IsAdmissible3j IsTriad IsProjection
    constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, -⟩ <;>
      exact ⟨⟨by wigner_pick9, by wigner_pick9, by wigner_pick9⟩,
          ⟨by wigner_pick9, by wigner_pick9⟩,
        ⟨by wigner_pick9, by wigner_pick9⟩, ⟨by wigner_pick9, by wigner_pick9⟩, by ring⟩
  by_cases h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂)
  · have h' := hiff.mp h
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum h, wigner3j_eq_sqrt_mul_symmetricRacahSum h']
    obtain ⟨-, ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩, ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩, ⟨⟨p₃, hp₃⟩, ⟨q₃, hq₃⟩⟩, -⟩ := h
    have hpq : q₁ + q₂ + q₃ = p₁ + p₂ + p₃ := by
      exact_mod_cast (by linarith : (q₁ : ℚ) + q₂ + q₃ = p₁ + p₂ + p₃)
    have e : symmetricRacahSum (j₂ + j₃ - j₁) (j₂ - m₂) (j₃ + (-m₁ - m₂)) 0 (j₃ - j₁ - m₂)
        (j₂ - j₁ + (-m₁ - m₂)) =
        symmetricRacahSum ((j₂ + m₂) + (j₃ - j₁ - m₂)) ((j₁ + j₂ - j₃) + (j₃ - j₁ - m₂))
          ((j₁ - m₁) + (j₃ - j₁ - m₂)) ((j₁ - j₃ + m₂) + (j₃ - j₁ - m₂))
          (0 + (j₃ - j₁ - m₂)) ((j₂ - j₃ - m₁) + (j₃ - j₁ - m₂)) := by
      congr 1 <;> ring
    rw [e, symmetricRacahSum_add_intCast _ _ _ _ _ _ _ ((q₃ : ℤ) - p₁) (by push_cast; linarith),
      ← symmetricRacahSum_cycle_x, ← symmetricRacahSum_cycle_y, ← symmetricRacahSum_cycle_x,
          ← symmetricRacahSum_cycle_y,
      signPow_of_eq (x := j₁ - j₂ - (-m₁ - m₂)) (n := (q₁ : ℤ) - p₂) (by push_cast; linarith),
      signPow_of_eq (x := j₂ - j₃ - m₁) (n := (q₂ : ℤ) - p₃) (by push_cast; linarith)]
    have hs : (-1 : ℝ) ^ ((q₂ : ℤ) - p₃) * (-1) ^ ((q₃ : ℤ) - p₁) = (-1) ^ ((q₁ : ℤ) - p₂) := by
      rw [← zpow_add₀ (by norm_num)]
      exact neg_one_zpow_eq_of_eq_add_two_mul ((p₂ : ℤ) - q₁) (by omega)
    rw [← hs]
    ring_nf
  · rw [wigner3j_of_not h, wigner3j_of_not (mt hiff.mpr h)]

/-- DLMF 34.3.8, second equality. -/
@[dlmf 34.3.E8]
theorem wigner3j_cycle₂ (j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ = wigner3j j₃ j₁ j₂ m₃ m₁ m₂ := by
  rw [wigner3j_cycle, wigner3j_cycle]

/-- DLMF 34.3.9: an odd permutation of the columns gives the phase `(-1)^{j₁+j₂+j₃}`. -/
@[dlmf 34.3.E9]
theorem wigner3j_swap (j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ = signPow (j₁ + j₂ + j₃) * wigner3j j₂ j₁ j₃ m₂ m₁ m₃ := by
  by_cases hm : m₁ + m₂ + m₃ = 0
  swap
  · rw [wigner3j_eq_zero_of_add_add_ne_zero hm,
        wigner3j_eq_zero_of_add_add_ne_zero (fun h => hm (by linarith)), mul_zero]
  obtain rfl : m₃ = -m₁ - m₂ := by linarith
  have hiff : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂) ↔
      IsAdmissible3j j₂ j₁ j₃ m₂ m₁ (-m₁ - m₂) := by
    unfold IsAdmissible3j IsTriad IsProjection
    constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, -⟩ <;>
      exact ⟨⟨by wigner_pick9, by wigner_pick9, by wigner_pick9⟩,
          ⟨by wigner_pick9, by wigner_pick9⟩,
        ⟨by wigner_pick9, by wigner_pick9⟩, ⟨by wigner_pick9, by wigner_pick9⟩, by ring⟩
  by_cases h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂)
  · have h' := hiff.mp h
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum h, wigner3j_eq_sqrt_mul_symmetricRacahSum h']
    obtain ⟨⟨⟨a₁, ha₁⟩, -, -⟩, ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩, ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩,
      ⟨⟨p₃, hp₃⟩, ⟨q₃, hq₃⟩⟩, -⟩ := h
    have ha : 2 * a₁ + p₃ + q₃ = p₁ + q₁ + p₂ + q₂ := by
      exact_mod_cast (by linarith : 2 * (a₁ : ℚ) + p₃ + q₃ = p₁ + q₁ + p₂ + q₂)
    have e : symmetricRacahSum (j₂ + j₁ - j₃) (j₂ - m₂) (j₁ + m₁) 0 (j₁ - j₃ - m₂) (j₂ - j₃ + m₁) =
        symmetricRacahSum (-0 + (j₁ + j₂ - j₃)) (-(j₁ - j₃ + m₂) + (j₁ + j₂ - j₃))
          (-(j₂ - j₃ - m₁) + (j₁ + j₂ - j₃)) (-(j₁ + j₂ - j₃) + (j₁ + j₂ - j₃))
          (-(j₂ + m₂) + (j₁ + j₂ - j₃)) (-(j₁ - m₁) + (j₁ + j₂ - j₃)) := by
      congr 1 <;> ring
    rw [e, symmetricRacahSum_add_intCast _ _ _ _ _ _ _ (a₁ : ℤ) (by push_cast; linarith),
      ← symmetricRacahSum_swap_x23, ← symmetricRacahSum_swap_y23, ← symmetricRacahSum_neg,
      signPow_of_eq (x := j₁ - j₂ - (-m₁ - m₂)) (n := (q₁ : ℤ) - p₂) (by push_cast; linarith),
      signPow_of_eq (x := j₂ - j₁ - (-m₁ - m₂)) (n := (q₂ : ℤ) - p₁) (by push_cast; linarith),
      signPow_of_eq (x := j₁ + j₂ + j₃) (n := (a₁ : ℤ) + p₃ + q₃) (by push_cast; linarith)]
    have hs : (-1 : ℝ) ^ ((a₁ : ℤ) + p₃ + q₃) * ((-1) ^ ((q₂ : ℤ) - p₁) * (-1) ^ (a₁ : ℤ)) =
        (-1) ^ ((q₁ : ℤ) - p₂) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact neg_one_zpow_eq_of_eq_add_two_mul ((p₂ : ℤ) + q₂) (by omega)
    rw [← hs]
    ring_nf
  · rw [wigner3j_of_not h, wigner3j_of_not (mt hiff.mpr h), mul_zero]

/-- DLMF 34.3.10: reversing the signs of the projections gives the phase `(-1)^{j₁+j₂+j₃}`. -/
@[dlmf 34.3.E10]
theorem wigner3j_neg (j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ = signPow (j₁ + j₂ + j₃) * wigner3j j₁ j₂ j₃ (-m₁) (-m₂) (-m₃) := by
  by_cases hm : m₁ + m₂ + m₃ = 0
  swap
  · rw [wigner3j_eq_zero_of_add_add_ne_zero hm,
        wigner3j_eq_zero_of_add_add_ne_zero (fun h => hm (by linarith)), mul_zero]
  obtain rfl : m₃ = -m₁ - m₂ := by linarith
  have hiff : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂) ↔
      IsAdmissible3j j₁ j₂ j₃ (-m₁) (-m₂) (-(-m₁ - m₂)) := by
    unfold IsAdmissible3j IsTriad IsProjection
    constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, -⟩ <;>
      exact ⟨⟨by wigner_pick9, by wigner_pick9, by wigner_pick9⟩,
          ⟨by wigner_pick9, by wigner_pick9⟩,
        ⟨by wigner_pick9, by wigner_pick9⟩, ⟨by wigner_pick9, by wigner_pick9⟩, by ring⟩
  by_cases h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂)
  · have h' := hiff.mp h
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum h, wigner3j_eq_sqrt_mul_symmetricRacahSum h']
    obtain ⟨⟨⟨a₁, ha₁⟩, -, -⟩, ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩, ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩,
      ⟨⟨p₃, hp₃⟩, ⟨q₃, hq₃⟩⟩, -⟩ := h
    have ha : 2 * a₁ + p₃ + q₃ = p₁ + q₁ + p₂ + q₂ := by
      exact_mod_cast (by linarith : 2 * (a₁ : ℚ) + p₃ + q₃ = p₁ + q₁ + p₂ + q₂)
    have e : symmetricRacahSum (j₁ + j₂ - j₃) (j₁ - -m₁) (j₂ + -m₂) 0 (j₂ - j₃ - -m₁)
        (j₁ - j₃ + -m₂) =
        symmetricRacahSum (-0 + (j₁ + j₂ - j₃)) (-(j₂ - j₃ - m₁) + (j₁ + j₂ - j₃))
          (-(j₁ - j₃ + m₂) + (j₁ + j₂ - j₃)) (-(j₁ + j₂ - j₃) + (j₁ + j₂ - j₃))
          (-(j₁ - m₁) + (j₁ + j₂ - j₃)) (-(j₂ + m₂) + (j₁ + j₂ - j₃)) := by
      congr 1 <;> ring
    rw [e, symmetricRacahSum_add_intCast _ _ _ _ _ _ _ (a₁ : ℤ) (by push_cast; linarith),
        ← symmetricRacahSum_neg,
      signPow_of_eq (x := j₁ - j₂ - (-m₁ - m₂)) (n := (q₁ : ℤ) - p₂) (by push_cast; linarith),
      signPow_of_eq (x := j₁ - j₂ - -(-m₁ - m₂)) (n := (p₁ : ℤ) - q₂) (by push_cast; linarith),
      signPow_of_eq (x := j₁ + j₂ + j₃) (n := (a₁ : ℤ) + p₃ + q₃) (by push_cast; linarith)]
    have hs : (-1 : ℝ) ^ ((a₁ : ℤ) + p₃ + q₃) * ((-1) ^ ((p₁ : ℤ) - q₂) * (-1) ^ (a₁ : ℤ)) =
        (-1) ^ ((q₁ : ℤ) - p₂) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact neg_one_zpow_eq_of_eq_add_two_mul ((p₁ : ℤ) + p₂) (by omega)
    rw [← hs]
    ring_nf
  · rw [wigner3j_of_not h, wigner3j_of_not (mt hiff.mpr h), mul_zero]

/-- DLMF 34.3.4–34.3.5, `J = j₁ + j₂ + j₃` odd: `(j₁ j₂ j₃; 0 0 0) = 0`. The projections
`m = 0` require integer `jᵣ`. -/
@[dlmf 34.3.E4, dlmf 34.3.E5]
theorem wigner3j_zero_zero_zero_of_odd {j₁ j₂ j₃ : ℚ} (n : ℕ)
    (hJ : j₁ + j₂ + j₃ = 2 * n + 1) : wigner3j j₁ j₂ j₃ 0 0 0 = 0 := by
  have h := wigner3j_neg j₁ j₂ j₃ 0 0 0
  rw [neg_zero, signPow_of_eq (n := 2 * (n : ℤ) + 1) (by rw [hJ]; push_cast; ring),
    zpow_add₀ (by norm_num), zpow_mul] at h
  norm_num at h
  linarith

/-- DLMF 34.3.11: a Regge symmetry. -/
@[dlmf 34.3.E11]
theorem wigner3j_regge₁ (j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ =
      wigner3j j₁ ((j₂ + j₃ + m₁) / 2) ((j₂ + j₃ - m₁) / 2) (j₂ - j₃)
        ((j₃ - j₂ + m₁) / 2 + m₂) ((j₃ - j₂ + m₁) / 2 + m₃) := by
  by_cases hm : m₁ + m₂ + m₃ = 0
  swap
  · rw [wigner3j_eq_zero_of_add_add_ne_zero hm,
        wigner3j_eq_zero_of_add_add_ne_zero (fun h => hm (by linarith))]
  obtain rfl : m₃ = -m₁ - m₂ := by linarith
  have hiff : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂) ↔
      IsAdmissible3j j₁ ((j₂ + j₃ + m₁) / 2) ((j₂ + j₃ - m₁) / 2) (j₂ - j₃)
        ((j₃ - j₂ + m₁) / 2 + m₂) ((j₃ - j₂ + m₁) / 2 + (-m₁ - m₂)) := by
    unfold IsAdmissible3j IsTriad IsProjection
    constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, -⟩ <;>
      exact ⟨⟨by wigner_pick9, by wigner_pick9, by wigner_pick9⟩,
          ⟨by wigner_pick9, by wigner_pick9⟩,
        ⟨by wigner_pick9, by wigner_pick9⟩, ⟨by wigner_pick9, by wigner_pick9⟩, by ring⟩
  by_cases h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂)
  · have h' := hiff.mp h
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum h, wigner3j_eq_sqrt_mul_symmetricRacahSum h']
    obtain ⟨-, ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩, ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩, ⟨⟨p₃, hp₃⟩, ⟨q₃, hq₃⟩⟩, -⟩ := h
    have hpq : q₁ + q₂ + q₃ = p₁ + p₂ + p₃ := by
      exact_mod_cast (by linarith : (q₁ : ℚ) + q₂ + q₃ = p₁ + p₂ + p₃)
    have e : symmetricRacahSum (j₁ + (j₂ + j₃ + m₁) / 2 - (j₂ + j₃ - m₁) / 2) (j₁ - (j₂ - j₃))
        ((j₂ + j₃ + m₁) / 2 + ((j₃ - j₂ + m₁) / 2 + m₂)) 0
        ((j₂ + j₃ + m₁) / 2 - (j₂ + j₃ - m₁) / 2 - (j₂ - j₃))
        (j₁ - (j₂ + j₃ - m₁) / 2 + ((j₃ - j₂ + m₁) / 2 + m₂)) =
        symmetricRacahSum ((j₁ + j₂ - j₃) + (j₃ - j₂ + m₁)) ((j₁ - m₁) + (j₃ - j₂ + m₁))
          ((j₂ + m₂) + (j₃ - j₂ + m₁)) ((j₂ - j₃ - m₁) + (j₃ - j₂ + m₁))
          (0 + (j₃ - j₂ + m₁)) ((j₁ - j₃ + m₂) + (j₃ - j₂ + m₁)) := by
      congr 1 <;> ring
    rw [e, symmetricRacahSum_add_intCast _ _ _ _ _ _ _ ((p₃ : ℤ) - q₂) (by push_cast; linarith),
        ← symmetricRacahSum_swap_y12,
      signPow_of_eq (x := j₁ - j₂ - (-m₁ - m₂)) (n := (q₁ : ℤ) - p₂) (by push_cast; linarith),
      signPow_of_eq (x := j₁ - (j₂ + j₃ + m₁) / 2 - ((j₃ - j₂ + m₁) / 2 + (-m₁ - m₂)))
        (n := (p₁ : ℤ) - q₃) (by push_cast; linarith)]
    have hs : (-1 : ℝ) ^ ((p₁ : ℤ) - q₃) * (-1) ^ ((p₃ : ℤ) - q₂) = (-1) ^ ((q₁ : ℤ) - p₂) := by
      rw [← zpow_add₀ (by norm_num)]
      exact neg_one_zpow_eq_of_eq_add_two_mul 0 (by omega)
    rw [← hs]
    ring_nf
  · rw [wigner3j_of_not h, wigner3j_of_not (mt hiff.mpr h)]

/-- DLMF 34.3.12: a Regge symmetry. -/
@[dlmf 34.3.E12]
theorem wigner3j_regge₂ (j₁ j₂ j₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ =
      wigner3j ((j₁ + j₂ - m₃) / 2) ((j₂ + j₃ - m₁) / 2) ((j₁ + j₃ - m₂) / 2)
        (j₃ - (j₁ + j₂ + m₃) / 2) (j₁ - (j₂ + j₃ + m₁) / 2) (j₂ - (j₁ + j₃ + m₂) / 2) := by
  by_cases hm : m₁ + m₂ + m₃ = 0
  swap
  · rw [wigner3j_eq_zero_of_add_add_ne_zero hm,
        wigner3j_eq_zero_of_add_add_ne_zero (fun h => hm (by linarith))]
  obtain rfl : m₃ = -m₁ - m₂ := by linarith
  have hiff : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂) ↔
      IsAdmissible3j ((j₁ + j₂ - (-m₁ - m₂)) / 2) ((j₂ + j₃ - m₁) / 2) ((j₁ + j₃ - m₂) / 2)
        (j₃ - (j₁ + j₂ + (-m₁ - m₂)) / 2) (j₁ - (j₂ + j₃ + m₁) / 2)
        (j₂ - (j₁ + j₃ + m₂) / 2) := by
    unfold IsAdmissible3j IsTriad IsProjection
    constructor <;> rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, -⟩ <;>
      exact ⟨⟨by wigner_pick9, by wigner_pick9, by wigner_pick9⟩,
          ⟨by wigner_pick9, by wigner_pick9⟩,
        ⟨by wigner_pick9, by wigner_pick9⟩, ⟨by wigner_pick9, by wigner_pick9⟩, by ring⟩
  by_cases h : IsAdmissible3j j₁ j₂ j₃ m₁ m₂ (-m₁ - m₂)
  · have h' := hiff.mp h
    rw [wigner3j_eq_sqrt_mul_symmetricRacahSum h, wigner3j_eq_sqrt_mul_symmetricRacahSum h',
        symmetricRacahSum_cycle_x, symmetricRacahSum_cycle_x]
    ring_nf
  · rw [wigner3j_of_not h, wigner3j_of_not (mt hiff.mpr h)]

/-! ## §34.3(iv) Orthogonality

The summations run over the admissible values (34.2.1–34.2.3): `mᵣ ∈ projections jᵣ`, and
`j₃` over the half-integers `0, 1/2, …, j₁ + j₂` (`halfIntegersUpTo`); the summands vanish
outside the admissible range. -/

/-- Swapping spins multiplies the degree pairing by the two Wigner phases. -/
private theorem threeJProjectionPairing_swap (j₁ j₂ j₃ j₃' m : ℚ) :
    threeJProjectionPairing j₁ j₂ j₃ j₃' m =
      signPow (j₁ + j₂ + j₃) * signPow (j₁ + j₂ + j₃') *
        threeJProjectionPairing j₂ j₁ j₃ j₃' m := by
  unfold threeJProjectionPairing
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun m₂ _ => sum_congr rfl fun m₁ _ => ?_
  rw [wigner3j_swap j₁ j₂ j₃ m₁ m₂ m, wigner3j_swap j₁ j₂ j₃' m₁ m₂ m]
  ring

/-- Reversing the projections multiplies the pairing by the two Wigner phases. -/
private theorem threeJProjectionPairing_neg {j₁ j₂ : ℚ}
    (hj₁ : IsAngularMomentum j₁) (hj₂ : IsAngularMomentum j₂) (j₃ j₃' m : ℚ) :
    threeJProjectionPairing j₁ j₂ j₃ j₃' m =
      signPow (j₁ + j₂ + j₃) * signPow (j₁ + j₂ + j₃') *
        threeJProjectionPairing j₁ j₂ j₃ j₃' (-m) := by
  unfold threeJProjectionPairing
  let F (a b : ℚ) : ℝ := (2 * (j₃ : ℝ) + 1) * wigner3j j₁ j₂ j₃ a b (-m) *
    wigner3j j₁ j₂ j₃' a b (-m)
  let c := signPow (j₁ + j₂ + j₃) * signPow (j₁ + j₂ + j₃')
  change _ = c * ∑ a ∈ projections j₁, ∑ b ∈ projections j₂, F a b
  calc
    _ = c * ∑ a ∈ projections j₁, ∑ b ∈ projections j₂, F (-a) (-b) := by
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [wigner3j_neg j₁ j₂ j₃ a b m, wigner3j_neg j₁ j₂ j₃' a b m]
      unfold F c
      ring
    _ = _ := by
      congr 1
      have h : ∀ a : ℚ, (∑ b ∈ projections j₂, F a (-b)) = ∑ b ∈ projections j₂, F a b :=
        fun a => sum_projections_neg hj₂ (F a)
      simp only [h]
      exact sum_projections_neg hj₁ (fun a => ∑ b ∈ projections j₂, F a b)

/-- The degree pairing for ordered spins and either sign of the projection. -/
private theorem threeJProjectionPairing_of_ordered_spins {j₁ j₂ j₃ j₃' m : ℚ}
    (h : IsTriad j₁ j₂ j₃) (hm : IsProjection j₃ m)
    (h' : IsTriad j₁ j₂ j₃') (hm' : IsProjection j₃' m) (hj : j₂ ≤ j₁) :
    threeJProjectionPairing j₁ j₂ j₃ j₃' m = if j₃ = j₃' then 1 else 0 := by
  by_cases hm0 : m ≤ 0
  · exact threeJProjectionPairing_ordered h hm h' hm' hj hm0
  have hj₁ : IsAngularMomentum j₁ := (h.1.add h.2.1).of_eq (by ring)
  have hj₂ : IsAngularMomentum j₂ := (h.1.add h.2.2).of_eq (by ring)
  rw [threeJProjectionPairing_neg hj₁ hj₂, threeJProjectionPairing_ordered h
    (isProjection_neg_swap hm) h' (isProjection_neg_swap hm') hj (by linarith),
    signPow_mul_pairing_delta]

/-- The degree pairing for arbitrary admissible spins and projections. -/
private theorem threeJProjectionPairing_eq {j₁ j₂ j₃ j₃' m : ℚ}
    (h : IsTriad j₁ j₂ j₃) (hm : IsProjection j₃ m)
    (h' : IsTriad j₁ j₂ j₃') (hm' : IsProjection j₃' m) :
    threeJProjectionPairing j₁ j₂ j₃ j₃' m = if j₃ = j₃' then 1 else 0 := by
  rcases le_total j₂ j₁ with hj | hj
  · exact threeJProjectionPairing_of_ordered_spins h hm h' hm' hj
  · rw [threeJProjectionPairing_swap, threeJProjectionPairing_of_ordered_spins h.symm12 hm
      h'.symm12 hm' hj, signPow_mul_pairing_delta]

/-- The phases cancel in the projection pairing after swapping spins. -/
private theorem threeJDegreePairing_swap (j₁ j₂ m₁ m₂ m₁' m₂' : ℚ) :
    threeJDegreePairing j₁ j₂ m₁ m₂ m₁' m₂' = threeJDegreePairing j₂ j₁ m₂ m₁ m₂' m₁' := by
  unfold threeJDegreePairing
  rw [add_comm j₂ j₁]
  refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
  rw [wigner3j_swap j₁ j₂ j m₁ m₂ m, wigner3j_swap j₁ j₂ j m₁' m₂' m]
  have h := signPow_sq (j₁ + j₂ + j)
  linear_combination ((2 * (j : ℝ) + 1) * wigner3j j₂ j₁ j m₂ m₁ m *
    wigner3j j₂ j₁ j m₂' m₁' m) * h

/-- The phases cancel in the projection pairing after negating projections. -/
private theorem threeJDegreePairing_neg (j₁ j₂ m₁ m₂ m₁' m₂' : ℚ) :
    threeJDegreePairing j₁ j₂ m₁ m₂ m₁' m₂' =
      threeJDegreePairing j₁ j₂ (-m₁) (-m₂) (-m₁') (-m₂') := by
  unfold threeJDegreePairing
  refine sum_congr rfl fun j hj => ?_
  have hJ := angularMomentum_of_mem_halfIntegers hj
  rw [← sum_projections_neg hJ (fun m => (2 * (j : ℝ) + 1) *
    wigner3j j₁ j₂ j (-m₁) (-m₂) m * wigner3j j₁ j₂ j (-m₁') (-m₂') m)]
  refine sum_congr rfl fun m _ => ?_
  rw [wigner3j_neg j₁ j₂ j m₁ m₂ m, wigner3j_neg j₁ j₂ j m₁' m₂' m]
  have h := signPow_sq (j₁ + j₂ + j)
  linear_combination ((2 * (j : ℝ) + 1) * wigner3j j₁ j₂ j (-m₁) (-m₂) (-m) *
    wigner3j j₁ j₂ j (-m₁') (-m₂') (-m)) * h

/-- The projection pairing for ordered spins and either total-projection sign. -/
private theorem threeJDegreePairing_of_ordered_spins {j₁ j₂ m₁ m₂ m₁' m₂' : ℚ}
    (h₁ : IsProjection j₁ m₁) (h₂ : IsProjection j₂ m₂)
    (h₁' : IsProjection j₁ m₁') (h₂' : IsProjection j₂ m₂')
    (h12 : m₁ + m₂ = m₁' + m₂') (hj : j₂ ≤ j₁) :
    threeJDegreePairing j₁ j₂ m₁ m₂ m₁' m₂' =
      if m₁ = m₁' ∧ m₂ = m₂' then 1 else 0 := by
  by_cases hm : 0 ≤ m₁ + m₂
  · exact threeJDegreePairing_ordered h₁ h₂ h₁' h₂' h12 hj hm
  rw [threeJDegreePairing_neg, threeJDegreePairing_ordered (isProjection_neg_swap h₁)
    (isProjection_neg_swap h₂) (isProjection_neg_swap h₁') (isProjection_neg_swap h₂')
      (by linarith) hj (by linarith)]
  simp

/-- The projection pairing for arbitrary admissible spins and projection pairs. -/
private theorem threeJDegreePairing_eq {j₁ j₂ m₁ m₂ m₁' m₂' : ℚ}
    (h₁ : IsProjection j₁ m₁) (h₂ : IsProjection j₂ m₂)
    (h₁' : IsProjection j₁ m₁') (h₂' : IsProjection j₂ m₂')
    (h12 : m₁ + m₂ = m₁' + m₂') :
    threeJDegreePairing j₁ j₂ m₁ m₂ m₁' m₂' =
      if m₁ = m₁' ∧ m₂ = m₂' then 1 else 0 := by
  rcases le_total j₂ j₁ with hj | hj
  · exact threeJDegreePairing_of_ordered_spins h₁ h₂ h₁' h₂' h12 hj
  · rw [threeJDegreePairing_swap, threeJDegreePairing_of_ordered_spins h₂ h₁ h₂' h₁'
      (by linarith) hj]
    simp only [and_comm]

/-- DLMF 34.3.16. -/
@[dlmf 34.3.E16]
theorem wigner3j_orthogonality_m {j₁ j₂ j₃ m₃ : ℚ} (h : IsTriad j₁ j₂ j₃)
    (hm : IsProjection j₃ m₃) (j₃' m₃' : ℚ) :
    ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂,
        (2 * (j₃ : ℝ) + 1) * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner3j j₁ j₂ j₃' m₁ m₂ m₃' =
      if j₃ = j₃' ∧ m₃ = m₃' then 1 else 0 := by
  by_cases hmag : m₃ = m₃'
  · subst m₃'
    simp only [and_true]
    by_cases h' : IsTriad j₁ j₂ j₃' ∧ IsProjection j₃' m₃
    · exact threeJProjectionPairing_eq h hm h'.1 h'.2
    · have hne : j₃ ≠ j₃' := fun he => h' (he ▸ ⟨h, hm⟩)
      rw [ite_eq_right hne]
      refine sum_eq_zero fun m₁ _ => sum_eq_zero fun m₂ _ => ?_
      rw [wigner3j_of_not (fun hh => h' ⟨hh.1, hh.2.2.2.1⟩), mul_zero]
  · have hne : ¬ (j₃ = j₃' ∧ m₃ = m₃') := fun h => hmag h.2
    rw [ite_eq_right hne]
    refine sum_eq_zero fun m₁ _ => sum_eq_zero fun m₂ _ => ?_
    by_cases hh : m₁ + m₂ + m₃ = 0
    · rw [wigner3j_eq_zero_of_add_add_ne_zero (show m₁ + m₂ + m₃' ≠ 0 by
        intro he
        exact hmag (by linarith)), mul_zero]
    · rw [wigner3j_eq_zero_of_add_add_ne_zero hh, mul_zero, zero_mul]

/-- DLMF 34.3.17. -/
@[dlmf 34.3.E17]
theorem wigner3j_orthogonality_j {j₁ j₂ m₁ m₂ : ℚ} (h₁ : IsProjection j₁ m₁)
    (h₂ : IsProjection j₂ m₂) (m₁' m₂' : ℚ) :
    ∑ j₃ ∈ halfIntegersUpTo (j₁ + j₂), ∑ m₃ ∈ projections j₃,
        (2 * (j₃ : ℝ) + 1) * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner3j j₁ j₂ j₃ m₁' m₂' m₃ =
      if m₁ = m₁' ∧ m₂ = m₂' then 1 else 0 := by
  by_cases h' : IsProjection j₁ m₁' ∧ IsProjection j₂ m₂'
  · by_cases h12 : m₁ + m₂ = m₁' + m₂'
    · exact threeJDegreePairing_eq h₁ h₂ h'.1 h'.2 h12
    · have hne : ¬ (m₁ = m₁' ∧ m₂ = m₂') := fun h => h12 (by rw [h.1, h.2])
      rw [ite_eq_right hne]
      refine sum_eq_zero fun j _ => sum_eq_zero fun m _ => ?_
      by_cases h : m₁ + m₂ + m = 0
      · rw [wigner3j_eq_zero_of_add_add_ne_zero (show m₁' + m₂' + m ≠ 0 by
          intro H; exact h12 (by linarith)), mul_zero]
      · rw [wigner3j_eq_zero_of_add_add_ne_zero h, mul_zero, zero_mul]
  · have hne : ¬ (m₁ = m₁' ∧ m₂ = m₂') := by
      rintro ⟨rfl, rfl⟩
      exact h' ⟨h₁, h₂⟩
    rw [ite_eq_right hne]
    refine sum_eq_zero fun j _ => sum_eq_zero fun m _ => ?_
    rw [wigner3j_of_not (show ¬ IsAdmissible3j j₁ j₂ j m₁' m₂' m by
      intro H; exact h' ⟨H.2.1, H.2.2.1⟩), mul_zero]

/-- DLMF 34.3.18. -/
@[dlmf 34.3.E18]
theorem wigner3j_sum_sq {j₁ j₂ j₃ : ℚ} (h : IsTriad j₁ j₂ j₃) :
    ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
        wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ = 1 := by
  let d : ℝ := 2 * (j₃ : ℝ) + 1
  let S (m : ℚ) : ℝ := ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂,
    wigner3j j₁ j₂ j₃ m₁ m₂ m * wigner3j j₁ j₂ j₃ m₁ m₂ m
  have hJ : IsAngularMomentum j₃ := (h.2.1.add h.2.2).of_eq (by ring)
  obtain ⟨J, hJ'⟩ := hJ
  have hJR : (2 : ℝ) * (j₃ : ℝ) = J := by exact_mod_cast hJ'
  have hd : d ≠ 0 := by
    dsimp only [d]
    rw [hJR]
    positivity
  have hdiag (m : ℚ) (hm : m ∈ projections j₃) : S m = d⁻¹ := by
    have H := wigner3j_orthogonality_m h
      ((mem_projections_of_isAngularMomentum ⟨J, hJ'⟩).mp hm) j₃ m
    simp only [and_self, ite_true, mul_assoc] at H
    have hdS : d * S m = 1 := by
      simpa only [d, S, Finset.mul_sum] using H
    calc
      S m = d⁻¹ * (d * S m) := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      _ = _ := by rw [hdS, mul_one]
  have hcard : (projections j₃).card = J + 1 := by
    rw [projections_def, hJ', Int.floor_natCast, Int.toNat_natCast,
      card_image_of_injective, card_range]
    intro a b he
    have he' : (a : ℚ) = b := by linarith
    exact_mod_cast he'
  calc
    _ = ∑ m₁ ∈ projections j₁, ∑ m₃ ∈ projections j₃, ∑ m₂ ∈ projections j₂,
        wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ m₃ ∈ projections j₃, S m₃ := sum_comm
    _ = ∑ _m₃ ∈ projections j₃, d⁻¹ := sum_congr rfl hdiag
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, hcard]
      push_cast
      change ((J : ℝ) + 1) * d⁻¹ = 1
      rw [← hJR]
      exact mul_inv_cancel₀ hd

/-! ## §34.10 Zeros -/

/-- DLMF §34.10: a nontrivial zero. The triangle conditions hold for `(1, 1, 1)` and
`0 + 0 + 0 = 0`, but `(1 1 1; 0 0 0) = 0`. -/
@[dlmf 34.10]
theorem wigner3j_one_one_one_zero : IsAdmissible3j 1 1 1 0 0 0 ∧ wigner3j 1 1 1 0 0 0 = 0 := by
  refine ⟨⟨⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩, ⟨⟨1, by norm_num⟩,
    ⟨1, by norm_num⟩⟩, ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩, ⟨⟨1, by norm_num⟩,
    ⟨1, by norm_num⟩⟩, by norm_num⟩, ?_⟩
  exact wigner3j_zero_zero_zero_of_odd 1 (by norm_num)

end DLMF.WignerSymbols
