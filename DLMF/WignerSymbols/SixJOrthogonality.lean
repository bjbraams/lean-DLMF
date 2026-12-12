/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
import DLMF.Gamma.Pochhammer
import DLMF.GeneralizedHypergeometric.UnitArgumentDougall
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.WignerSymbols.SixJDefinition
import DLMF.WignerSymbols.SixJRecursion
import DLMF.WignerSymbols.SixJValues

/-!
# Orthogonality of the `6j` symbol

The normalized three-term recurrence gives pairwise orthogonality of the columns.
Interchanging rows and columns gives the corresponding row identity.
A saturated triangle reduces Racah's formula to one term. Dougall's terminating
`₅F₄` sum evaluates the squared norm of this column, whose entries are all nonzero.
Associativity of the weighted finite sums gives the normalization of every column.
The zero-spin column then gives DLMF 34.5.18.
-/

public noncomputable section

open Finset Complex DLMF.Hypergeometric

namespace DLMF.WignerSymbols

/-- Casimir eigenvalue for a spin. -/
private def spinCasimir (x : ℚ) : ℝ := (x : ℝ) * ((x : ℝ) + 1)

/-- Dimension weight for a spin. -/
private def spinWeight (x : ℚ) : ℝ := 2 * (x : ℝ) + 1

/-- Off-diagonal coefficient in the symmetric 6j recurrence. -/
private def offDiagonal (a b d e x : ℚ) : ℝ :=
  sixJRecursionE b a e d x / (2 * (x : ℝ))

/-- Diagonal coefficient of the 6j recurrence. -/
private def diagonal (a b d e x : ℚ) : ℝ :=
  if x = 0 then spinCasimir b + spinCasimir e else
    -((spinCasimir a + spinCasimir b - spinCasimir x) *
        (spinCasimir d + spinCasimir e - spinCasimir x) -
      2 * (spinCasimir a * spinCasimir d + spinCasimir b * spinCasimir e)) /
      (2 * spinCasimir x)

/-- The first entry of an admissible triad is nonnegative. -/
private theorem triad_first_nonneg {a b c : ℚ} (h : IsTriad a b c) : 0 ≤ a := by
  have := h.1.nonneg
  have := h.2.1.nonneg
  linarith

/-- Twice the first entry of an admissible triad is a natural number. -/
private theorem triad_first_halfInteger {a b c : ℚ} (h : IsTriad a b c) :
    IsNatQ (2 * a) :=
  (h.1.add h.2.1).of_eq (by ring)

/-- A spin in an admissible triad belongs to the half-integers up to the sum of the others. -/
private theorem triad_mem_halfIntegersUpTo {x a b : ℚ} (h : IsTriad x a b) :
    x ∈ halfIntegersUpTo (a + b) := by
  obtain ⟨k, hk⟩ := triad_first_halfInteger h
  have hb : (k : ℚ) ≤ 2 * (a + b) := by
    have := h.2.2.nonneg
    linarith
  rw [halfIntegersUpTo_def, Finset.mem_image]
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by linarith⟩
  have hkfloor : (k : ℤ) ≤ ⌊2 * (a + b)⌋ := Int.le_floor.2 (by exact_mod_cast hb)
  omega

/-- Jacobi recurrence for the 6j symbol at positive spin. -/
private theorem sixJ_jacobi_pos {a b d e x y : ℚ}
    (h : IsAdmissible6j x b a y e d) (hx : 0 < x) :
    spinWeight x * (spinCasimir y - diagonal a b d e x) * wigner6j x b a y e d =
      offDiagonal a b d e (x + 1) * wigner6j (x + 1) b a y e d +
      offDiagonal a b d e x * wigner6j (x - 1) b a y e d := by
  have hrec := wigner6j_recursion h
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hxp : (x : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hrec
  simp only [diagonal, ite_eq_right hx.ne', spinCasimir, spinWeight, offDiagonal, Rat.cast_add,
    Rat.cast_one]
  field_simp [hx'.ne', hxp]
  linear_combination hrec

/-- A zero spin forces equality of the other two spins. -/
private theorem triad_zero_first_eq {a b : ℚ} (h : IsTriad 0 a b) : a = b := by
  have := h.1.nonneg
  have := h.2.1.nonneg
  linarith

/-- A zero spin and two equal nonnegative half-integer spins form an admissible triad. -/
private theorem triad_zero_pair {b : ℚ} (hb : IsNatQ (2 * b)) : IsTriad 0 b b :=
  ⟨(isNatQ_natCast 0).of_eq (by push_cast; ring),
    (isNatQ_natCast 0).of_eq (by push_cast; ring), hb.of_eq (by ring)⟩

/-- A unit spin and two equal positive half-integer spins form an admissible triad. -/
private theorem triad_one_pair {b : ℚ} (hb : IsNatQ (2 * b)) (hbpos : 0 < b) :
    IsTriad 1 b b := by
  obtain ⟨n, hn⟩ := hb
  have hn' : 1 ≤ n := by
    have hn0 : (0 : ℚ) < n := by linarith
    have : 0 < n := by exact_mod_cast hn0
    omega
  refine ⟨(isNatQ_natCast 1).of_eq (by push_cast; ring),
    (isNatQ_natCast 1).of_eq (by push_cast; ring), ⟨n - 1, ?_⟩⟩
  rw [Nat.cast_sub hn']
  push_cast
  linarith

/-- Reorientation of the 6j symbol by the column and flip symmetries. -/
private theorem wigner6j_flip_first_then_last (x b a y e d : ℚ) :
    wigner6j x b a y e d = wigner6j y a e x d b := by
  rw [wigner6j_flip_first_two x b a y e d, wigner6j_swap_columns_two_three]

/-- Explicit value of the off-diagonal coefficient adjacent to spin zero. -/
private theorem sixJ_jacobi_zero_coefficient (b e : ℚ) :
    offDiagonal b b e e 1 = 2 * Real.sqrt (spinCasimir b * spinCasimir e) := by
  simp only [offDiagonal, sixJRecursionE_def, spinCasimir, Rat.cast_one]
  push_cast
  rw [show (1 ^ 2 - ((b : ℝ) - b) ^ 2) * (((b : ℝ) + b + 1) ^ 2 - 1 ^ 2) *
        (1 ^ 2 - ((e : ℝ) - e) ^ 2) * (((e : ℝ) + e + 1) ^ 2 - 1 ^ 2) =
      16 * ((b : ℝ) * (b + 1) * ((e : ℝ) * (e + 1))) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]
  ring

/-- The Casimir eigenvalue is nonnegative for nonnegative spin. -/
private theorem spinCasimir_nonneg {a : ℚ} (ha : 0 ≤ a) : 0 ≤ spinCasimir a := by
  have : (0 : ℝ) ≤ a := by exact_mod_cast ha
  unfold spinCasimir
  positivity

/-- The Casimir eigenvalue is positive for positive spin. -/
private theorem spinCasimir_pos {a : ℚ} (ha : 0 < a) : 0 < spinCasimir a := by
  have : (0 : ℝ) < a := by exact_mod_cast ha
  unfold spinCasimir
  positivity

/-- The dimension weight is positive for nonnegative spin. -/
private theorem spinWeight_pos {a : ℚ} (ha : 0 ≤ a) : 0 < spinWeight a := by
  have : (0 : ℝ) ≤ a := by exact_mod_cast ha
  unfold spinWeight
  positivity

/-- Jacobi recurrence for the 6j symbol at the zero-spin endpoint. -/
private theorem sixJ_jacobi_zero {a b d e y : ℚ}
    (h : IsAdmissible6j 0 b a y e d) :
    spinWeight 0 * (spinCasimir y - diagonal a b d e 0) * wigner6j 0 b a y e d =
      offDiagonal a b d e (0 + 1) * wigner6j (0 + 1) b a y e d +
      offDiagonal a b d e 0 * wigner6j (0 - 1) b a y e d := by
  have hab := triad_zero_first_eq h.1
  have hde := triad_zero_first_eq h.2.1
  subst a
  subst d
  have htriad : IsTriad y b e := h.2.2.1
  have hb := triad_first_nonneg htriad.cycle
  have he := triad_first_nonneg htriad.cycle.cycle
  have hoff : offDiagonal b b e e 0 = 0 := by simp [offDiagonal]
  have hw : spinWeight 0 = 1 := by norm_num [spinWeight]
  rw [zero_add, hoff, zero_mul, add_zero, hw, one_mul, diagonal, ite_eq_left rfl,
    sixJ_jacobi_zero_coefficient b e, wigner6j_flip_first_then_last,
    wigner6j_zero htriad]
  by_cases hb0 : b = 0
  · have hy : y = e := triad_zero_first_eq (hb0 ▸ htriad.symm12)
    subst b
    subst y
    simp [spinCasimir]
  by_cases he0 : e = 0
  · have hy : y = b := triad_zero_first_eq (he0 ▸ htriad.cycle.cycle)
    subst e
    subst y
    simp [spinCasimir]
  have hbpos := lt_of_le_of_ne hb (Ne.symm hb0)
  have hepos := lt_of_le_of_ne he (Ne.symm he0)
  have htb := triad_one_pair (triad_first_halfInteger htriad.cycle) hbpos
  have hte := triad_one_pair (triad_first_halfInteger htriad.cycle.cycle) hepos
  have h₁ : IsAdmissible6j y b e 1 e b :=
    ⟨htriad, htriad.symm23, htb, hte⟩
  have hp := spinCasimir_pos hbpos
  have hq := spinCasimir_pos hepos
  have hwb := spinWeight_pos hb
  have hwe := spinWeight_pos he
  have hd : (((2 * b) * (2 * b + 1) * (2 * b + 2) *
      (2 * e) * (2 * e + 1) * (2 * e + 2) : ℚ) : ℝ) =
      (16 * (spinCasimir b * spinCasimir e)) *
        (spinWeight b * spinWeight e) := by
    simp only [spinCasimir, spinWeight]
    push_cast
    ring
  have hs : signPow (y + b + e + 1) = -signPow (y + b + e) := by
    simpa using signPow_add_intCast (y + b + e) 1
  rw [wigner6j_flip_first_then_last, wigner6j_one_zero_zero h₁, hd, hs,
    Real.sqrt_mul (by positivity : 0 ≤ 16 * (spinCasimir b * spinCasimir e)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]
  push_cast
  change _ * (signPow (y + b + e) / Real.sqrt (spinWeight b * spinWeight e)) = _
  field_simp [ne_of_gt (Real.sqrt_pos.2 (mul_pos hp hq)),
    ne_of_gt (Real.sqrt_pos.2 (mul_pos hwb hwe))]
  simp only [spinCasimir]
  ring

/-- Jacobi recurrence for the 6j symbol including the zero-spin endpoint. -/
private theorem sixJ_jacobi {a b d e x y : ℚ}
    (h : IsAdmissible6j x b a y e d) :
    spinWeight x * (spinCasimir y - diagonal a b d e x) * wigner6j x b a y e d =
      offDiagonal a b d e (x + 1) * wigner6j (x + 1) b a y e d +
      offDiagonal a b d e x * wigner6j (x - 1) b a y e d := by
  rcases (triad_first_nonneg h.1).eq_or_lt with rfl | hx
  · exact sixJ_jacobi_zero h
  · exact sixJ_jacobi_pos h hx

/-- Index shift interchanging adjacent terms in a finite weighted pairing. -/
private theorem sum_adjacent_mul_swap (S : Finset ℚ) (C f g : ℚ → ℝ)
    (hf : ∀ x ∉ S, f x = 0) (hg : ∀ x ∉ S, g x = 0) :
    (∑ x ∈ S, C (x + 1) * f (x + 1) * g x) = ∑ x ∈ S, C x * g (x - 1) * f x := by
  classical
  calc
    _ = ∑ x ∈ S, ∑ z ∈ S, if z = x + 1 then C z * f z * g x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [hf _ h, mul_zero, zero_mul]
    _ = ∑ z ∈ S, ∑ x ∈ S, if x = z - 1 then C z * g x * f z else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : z = x + 1
      · simp only [ite_eq_left h, ite_eq_left (show x = z - 1 by linarith)]
        ring
      · simp only [ite_eq_right h, ite_eq_right (show x ≠ z - 1 by
          intro h'
          exact h (by linarith))]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [hg _ h, mul_zero, zero_mul]

/-- Distinct nonnegative spins have distinct Casimir eigenvalues. -/
private theorem spinCasimir_ne {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    spinCasimir a ≠ spinCasimir b := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  intro h
  have h' : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1) = 0 := by
    unfold spinCasimir at h
    linarith
  rcases mul_eq_zero.mp h' with h₁ | h₂
  · exact hab (by exact_mod_cast (sub_eq_zero.mp h₁))
  · linarith

/-- Orthogonality of solutions of the finite Jacobi recurrence at distinct eigenvalues. -/
private theorem pairwise_of_jacobi (S : Finset ℚ) (C D f g : ℚ → ℝ)
    {α β : ℝ} (hαβ : α ≠ β) (hf₀ : ∀ x ∉ S, f x = 0) (hg₀ : ∀ x ∉ S, g x = 0)
    (hf : ∀ x ∈ S, spinWeight x * (α - D x) * f x =
      C (x + 1) * f (x + 1) + C x * f (x - 1))
    (hg : ∀ x ∈ S, spinWeight x * (β - D x) * g x =
      C (x + 1) * g (x + 1) + C x * g (x - 1)) :
    ∑ x ∈ S, spinWeight x * f x * g x = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hαβ)
  calc
    (α - β) * (∑ x ∈ S, spinWeight x * f x * g x) =
        ∑ x ∈ S, ((C (x + 1) * f (x + 1) * g x) + (C x * f (x - 1) * g x) -
          (C (x + 1) * g (x + 1) * f x) - (C x * g (x - 1) * f x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      linear_combination g x * hf x hx - f x * hg x hx
    _ = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [sum_adjacent_mul_swap S C f g hf₀ hg₀, sum_adjacent_mul_swap S C g f hg₀ hf₀]
      ring

/-- Finite set of intermediate spins allowed by the two triad constraints. -/
private def allowedSpins (a b d e : ℚ) : Finset ℚ := by
  classical
  exact (halfIntegersUpTo (a + b)).filter fun x => IsTriad x b a ∧ IsTriad x e d

/-- Membership in the allowed spins is equivalent to the two triad constraints. -/
private theorem mem_allowedSpins {a b d e x : ℚ} :
    x ∈ allowedSpins a b d e ↔ IsTriad x b a ∧ IsTriad x e d := by
  simp only [allowedSpins, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    exact ⟨triad_mem_halfIntegersUpTo h.1.symm23, h⟩

/-- Admissibility of a 6j symbol is equivalent to the two intermediate spins being allowed. -/
private theorem sixJ_admissible_iff {a b d e x y : ℚ} :
    IsAdmissible6j x b a y e d ↔
      x ∈ allowedSpins a b d e ∧ y ∈ allowedSpins a e d b := by
  simp only [mem_allowedSpins, IsAdmissible6j]
  tauto

/-- The symbol vanishes outside the allowed left spins. -/
private theorem sixJ_zero_of_not_allowed_left {a b d e x y : ℚ}
    (hx : x ∉ allowedSpins a b d e) : wigner6j x b a y e d = 0 :=
  wigner6j_of_not (fun h => hx (sixJ_admissible_iff.mp h).1)

/-- The symbol vanishes outside the allowed right spins. -/
private theorem sixJ_zero_of_not_allowed_right {a b d e x y : ℚ}
    (hy : y ∉ allowedSpins a e d b) : wigner6j x b a y e d = 0 :=
  wigner6j_of_not (fun h => hy (sixJ_admissible_iff.mp h).2)

/-- Distinct 6j columns are orthogonal with the spin weights. -/
private theorem sixJ_orthogonal_columns {a b d e y z : ℚ}
    (hy : y ∈ allowedSpins a e d b) (hz : z ∈ allowedSpins a e d b) (hyz : y ≠ z) :
    ∑ x ∈ allowedSpins a b d e, spinWeight x * wigner6j x b a y e d * wigner6j x b a z e d = 0 := by
  have hc := spinCasimir_ne (triad_first_nonneg (mem_allowedSpins.mp hy).1)
    (triad_first_nonneg (mem_allowedSpins.mp hz).1) hyz
  apply pairwise_of_jacobi _ (offDiagonal a b d e) (diagonal a b d e) _ _ hc
  · exact fun _ hx => sixJ_zero_of_not_allowed_left hx
  · exact fun _ hx => sixJ_zero_of_not_allowed_left hx
  · exact fun _ hx => sixJ_jacobi (sixJ_admissible_iff.mpr ⟨hx, hy⟩)
  · exact fun _ hx => sixJ_jacobi (sixJ_admissible_iff.mpr ⟨hx, hz⟩)

/-- Distinct 6j rows are orthogonal with the spin weights. -/
private theorem sixJ_orthogonal_rows {a b d e x z : ℚ}
    (hx : x ∈ allowedSpins a b d e) (hz : z ∈ allowedSpins a b d e) (hxz : x ≠ z) :
    ∑ y ∈ allowedSpins a e d b, spinWeight y * wigner6j x b a y e d * wigner6j z b a y e d = 0 := by
  simpa only [wigner6j_flip_first_two x b a, wigner6j_flip_first_two z b a] using
    (sixJ_orthogonal_columns (a := a) (b := e) (d := d) (e := b) hx hz hxz)

/-- Row and column normalization factors agree after multiplication by the common entry. -/
private theorem rowNorm_mul_eq_colNorm_mul (X Y : Finset ℚ) (F : ℚ → ℚ → ℝ)
    (hrow : ∀ x ∈ X, ∀ z ∈ X, x ≠ z →
      ∑ y ∈ Y, spinWeight y * F x y * F z y = 0)
    (hcol : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
      ∑ x ∈ X, spinWeight x * F x y * F x z = 0)
    {x y : ℚ} (hx : x ∈ X) (hy : y ∈ Y) :
    (spinWeight x * ∑ z ∈ Y, spinWeight z * F x z ^ 2) * F x y =
      F x y * (spinWeight y * ∑ z ∈ X, spinWeight z * F z y ^ 2) := by
  classical
  calc
    _ = ∑ z ∈ X, spinWeight z * F z y * ∑ t ∈ Y, spinWeight t * F x t * F z t := by
      rw [Finset.sum_eq_single_of_mem x hx]
      · rw [show (∑ t ∈ Y, spinWeight t * F x t * F x t) =
            ∑ t ∈ Y, spinWeight t * F x t ^ 2 by
          exact Finset.sum_congr rfl fun _ _ => by ring]
        ring
      · intro z hz hne
        rw [hrow x hx z hz hne.symm, mul_zero]
    _ = ∑ t ∈ Y, spinWeight t * F x t *
        ∑ z ∈ X, spinWeight z * F z y * F z t := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem y hy]
      · rw [show (∑ z ∈ X, spinWeight z * F z y * F z y) =
            ∑ z ∈ X, spinWeight z * F z y ^ 2 by
          exact Finset.sum_congr rfl fun _ _ => by ring]
        ring
      · intro z hz hne
        rw [hcol y hy z hz hne.symm, mul_zero]

/-- Half of a natural number regarded as a rational spin. -/
private def halfNat (n : ℕ) : ℚ := (n : ℚ) / 2

/-- Every index up to the smaller truncation bound gives an allowed spin at saturation. -/
private theorem mem_allowedSpins_saturation {n m p q r : ℕ} (hn : r ≤ n) (hm : r ≤ m) :
    halfNat (p + q) + r ∈ allowedSpins (halfNat n) (halfNat (n + p + q))
      (halfNat (m + p)) (halfNat (m + q)) := by
  apply mem_allowedSpins.mpr
  refine ⟨⟨⟨p + q + r, ?_⟩, ⟨r, ?_⟩, ⟨n - r, ?_⟩⟩,
    ⟨⟨q + r, ?_⟩, ⟨p + r, ?_⟩, ⟨m - r, ?_⟩⟩⟩ <;>
    simp only [halfNat, Nat.cast_add, Nat.cast_sub hn, Nat.cast_sub hm] <;> ring

/-- Enumeration of all allowed spins in the saturated parametrization. -/
private theorem allowedSpins_saturation (n m p q : ℕ) :
    allowedSpins (halfNat n) (halfNat (n + p + q)) (halfNat (m + p)) (halfNat (m + q)) =
      (range (min n m + 1)).image (fun r : ℕ => halfNat (p + q) + r) := by
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨h₁, h₂⟩ := mem_allowedSpins.mp hx
    obtain ⟨r, hr⟩ := h₁.2.1
    have hrx : halfNat (p + q) + r = x := by
      simp only [halfNat, Nat.cast_add] at hr ⊢
      linarith
    have hn' := h₁.2.2.nonneg
    have hm' := h₂.2.2.nonneg
    rw [← hrx] at hn' hm'
    simp only [halfNat, Nat.cast_add] at hn' hm'
    have hn : (r : ℚ) ≤ n := by linarith
    have hm : (r : ℚ) ≤ m := by linarith
    exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_min (by exact_mod_cast hn) (by exact_mod_cast hm))), hrx⟩
  · rintro ⟨r, hr, rfl⟩
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    exact mem_allowedSpins_saturation (h.trans (min_le_left _ _)) (h.trans (min_le_right _ _))

/-- The endpoint spin on the right is allowed in the saturated parametrization. -/
private theorem mem_allowedSpins_saturation_right (n m p q : ℕ) :
    halfNat n + halfNat (m + q) ∈ allowedSpins (halfNat n) (halfNat (m + q))
      (halfNat (m + p)) (halfNat (n + p + q)) := by
  apply mem_allowedSpins.mpr
  refine ⟨⟨⟨m + q, ?_⟩, ⟨n, ?_⟩, ⟨0, ?_⟩⟩,
    ⟨⟨n + q, ?_⟩, ⟨m, ?_⟩, ⟨p, ?_⟩⟩⟩ <;>
    simp only [halfNat, Nat.cast_add, Nat.cast_zero] <;> ring

/-- An ordered difference of natural-valued rationals is natural-valued. -/
private theorem isNatQ_sub_of_le {x y : ℚ} (hx : IsNatQ x) (hy : IsNatQ y) (hle : y ≤ x) :
    IsNatQ (x - y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m - n, (Nat.cast_sub (by exact_mod_cast hle)).symm⟩

/-- Natural parameters for the allowed spins in a saturated column. -/
private theorem allowedSpins_sat_reparam {a b d e y : ℚ}
    (hy : y ∈ allowedSpins a e d b) (h₁ : a + e ≤ b + d) (h₂ : d - e ≤ b - a) :
    ∃ n m p q : ℕ, a = halfNat n ∧ b = halfNat (n + p + q) ∧
      d = halfNat (m + p) ∧ e = halfNat (m + q) := by
  obtain ⟨hA, hB⟩ := mem_allowedSpins.mp hy
  have hn : IsNatQ (2 * a) := triad_first_halfInteger hA.cycle.cycle
  have hpy := hA.2.2
  have hps : IsNatQ (b + d - (a + e)) :=
    (isNatQ_sub_of_le hB.2.2 hpy (by linarith)).of_eq (by ring)
  have hms : IsNatQ (a + e - b + d) := (hB.2.1.add hpy).of_eq (by ring)
  have hqs : IsNatQ (b - a - (d - e)) :=
    (isNatQ_sub_of_le (hB.1.add hpy) hn (by linarith)).of_eq (by ring)
  obtain ⟨n, hN⟩ := hn
  obtain ⟨m, hM⟩ := hms
  obtain ⟨p, hP⟩ := hps
  obtain ⟨q, hQ⟩ := hqs
  refine ⟨n, m, p, q, ?_, ?_, ?_, ?_⟩ <;> simp only [halfNat, Nat.cast_add] <;> linarith

/-- Common factorial scale for the saturated weights. -/
private def saturationScale (n m p q : ℕ) : ℝ :=
  ((n + m + p + q + 1).factorial : ℝ) * (n + q).factorial * n.factorial *
      m.factorial * (m + q).factorial /
    ((n + m + q).factorial * p.factorial)

/-- Factorial weight of a term in the norm of the saturated column. -/
private def saturationWeight (n m p q r : ℕ) : ℝ :=
  ((p + q + 2 * r + 1 : ℕ) : ℝ) * saturationScale n m p q *
    ((p + q + r).factorial : ℝ) * (p + r).factorial *
    ratInvFactorial ((n : ℚ) - r) * ratInvFactorial ((m : ℚ) - r) /
    ((r.factorial : ℝ) * (q + r).factorial *
      (n + p + q + r + 1).factorial * (m + p + q + r + 1).factorial)

/-- Hypergeometric coefficient corresponding to a saturated weight. -/
private def saturationCoeff (n m p q r : ℕ) : ℂ :=
  let A : ℂ := (p + q + 1 : ℕ)
  let B : ℂ := (p + 1 : ℕ)
  generalizedHypergeometricCoeff {A, A / 2 + 1, B, -(m : ℂ), -(n : ℂ)}
    {A / 2, ((q + 1 : ℕ) : ℂ), ((m + p + q + 2 : ℕ) : ℂ), ((n + p + q + 2 : ℕ) : ℂ)} r

/-- Rising factorial of a positive integer as a factorial quotient. -/
private theorem pochhammer_nat_succ (n r : ℕ) :
    pochhammer ((n + 1 : ℕ) : ℂ) r = ((n + r).factorial : ℂ) / n.factorial := by
  have H (t : ℕ) : pochhammer (1 + (n : ℂ)) t = ((n + t).factorial : ℂ) / n.factorial := by
    induction t with
    | zero => simp [pochhammer_zero, Nat.factorial_ne_zero]
    | succ t ih =>
      rw [pochhammer_succ, ih, show n + (t + 1) = n + t + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
  simpa only [Nat.cast_add, Nat.cast_one, add_comm (n : ℂ)] using H r

/-- A complex number with positive real part avoids the nonpositive integers. -/
private theorem re_nat_sub_ne_neg (z : ℂ) (h : 0 < z.re) (r : ℕ) : z ≠ -(r : ℂ) := by
  intro H
  rw [H, neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) r]

/-- Factorial ratio expression for the saturated hypergeometric coefficient. -/
private theorem saturationCoeff_eq_ratios (n m p q r : ℕ) :
    saturationCoeff n m p q r =
      (((p + q + 1 : ℕ) : ℂ) + 2 * (r : ℂ)) / ((p + q + 1 : ℕ) : ℂ) *
        (pochhammer ((p + q + 1 : ℕ) : ℂ) r * pochhammer ((p + 1 : ℕ) : ℂ) r *
          pochhammer (-(m : ℂ)) r * pochhammer (-(n : ℂ)) r) /
        (pochhammer ((q + 1 : ℕ) : ℂ) r * pochhammer ((m + p + q + 2 : ℕ) : ℂ) r *
          pochhammer ((n + p + q + 2 : ℕ) : ℂ) r * r.factorial) := by
  let A : ℂ := (p + q + 1 : ℕ)
  have hA : 0 < A.re := by
    dsimp only [A]
    rw [natCast_re]
    positivity
  have hh : 0 < (A / 2).re := by
    rw [show (2 : ℂ) = (2 : ℝ) by norm_num, div_ofReal_re]
    positivity
  have ha : A ≠ 0 := by
    intro h
    simp [h] at hA
  have hc : pochhammer (A / 2) r ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (re_nat_sub_ne_neg _ hh) r
  have hs : pochhammer (A / 2 + 1) r =
      (A + 2 * (r : ℂ)) / A * pochhammer (A / 2) r := by
    have H := pochhammer_succ_left_mul (A / 2) r
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination 2 * H
  simp only [saturationCoeff, generalizedHypergeometricCoeff, pochhammerProduct_def,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  change pochhammer A r * (pochhammer (A / 2 + 1) r * _) / (pochhammer (A / 2) r * _ * _) = _
  rw [hs]
  calc
    _ = pochhammer (A / 2) r * (((A + 2 * (r : ℂ)) / A) *
        (pochhammer A r * pochhammer ((p + 1 : ℕ) : ℂ) r *
          pochhammer (-(m : ℂ)) r * pochhammer (-(n : ℂ)) r)) /
          (pochhammer (A / 2) r * (pochhammer ((q + 1 : ℕ) : ℂ) r *
            pochhammer ((m + p + q + 2 : ℕ) : ℂ) r *
            pochhammer ((n + p + q + 2 : ℕ) : ℂ) r * r.factorial)) := by ring
    _ = _ := mul_div_mul_left _ _ hc

/-- Evaluation of the terminating sum of saturated coefficients. -/
private theorem saturationCoeff_sum (n m p q : ℕ) :
    ∑ r ∈ range (n + 1), saturationCoeff n m p q r =
      (((n + p + q + 1).factorial : ℂ) / (p + q + 1).factorial) *
        (((m + q + n).factorial : ℂ) / (m + q).factorial) /
        ((((q + n).factorial : ℂ) / q.factorial) *
          (((m + p + q + 1 + n).factorial : ℂ) / (m + p + q + 1).factorial)) := by
  let A : ℂ := (p + q + 1 : ℕ)
  let B : ℂ := (p + 1 : ℕ)
  let C : ℂ := -(m : ℂ)
  have hq : A - B + 1 = ((q + 1 : ℕ) : ℂ) := by unfold A B; push_cast; ring
  have hm : A - C + 1 = ((m + p + q + 1 + 1 : ℕ) : ℂ) := by
    unfold A C
    push_cast
    ring
  have hn : A + n + 1 = ((n + p + q + 2 : ℕ) : ℂ) := by unfold A; push_cast; ring
  have hA : 0 < A.re := by
    dsimp only [A]
    rw [natCast_re]
    positivity
  have hh : 0 < (A / 2).re := by
    rw [show (2 : ℂ) = (2 : ℝ) by norm_num, div_ofReal_re]
    positivity
  have hr : LowerParametersRegular {A / 2, A - B + 1, A - C + 1, A + n + 1} := by
    rw [hq, hm, hn]
    intro z hz k
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact re_nat_sub_ne_neg _ hh k
    all_goals
      apply re_nat_sub_ne_neg
      rw [natCast_re]
      positivity
  have H := generalizedHypergeometric_dougall_5F4_terminating n A B C hr
  have hab : A + 1 = (((p + q + 1) + 1 : ℕ) : ℂ) := by simp [A]
  have habc : A - B - C + 1 = (((m + q) + 1 : ℕ) : ℂ) := by unfold A B C; push_cast; ring
  rw [hq, hm, hn, hab, habc, pochhammer_nat_succ, pochhammer_nat_succ, pochhammer_nat_succ,
    pochhammer_nat_succ] at H
  simpa only [generalizedHypergeometricTruncated, one_pow, mul_one, saturationCoeff, A, B, C,
    Nat.add_left_comm n, Nat.add_comm n, Nat.add_assoc] using H

/-- Negative integer rising factorial in terms of a reciprocal factorial. -/
private theorem pochhammer_neg_nat_eq_invFactorial (n r : ℕ) :
    pochhammer (-(n : ℂ)) r = (-1 : ℂ) ^ r * n.factorial *
      (ratInvFactorial ((n : ℚ) - r) : ℂ) := by
  rw [DLMF.Gamma.pochhammer_neg_nat_eq]
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr, ← Nat.cast_sub hr, ratInvFactorial_natCast, ofReal_inv, ofReal_natCast,
      div_eq_mul_inv]
  · have hlt : (n : ℚ) < r := by exact_mod_cast Nat.lt_of_not_ge hr
    rw [ite_eq_right hr, ratInvFactorial_of_neg (sub_neg.2 hlt), ofReal_zero, mul_zero]

/-- A natural factorial cast to the complex numbers is nonzero. -/
private theorem cast_factorial_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Evaluation of the initial saturated weight. -/
private theorem saturationWeight_zero (n m p q : ℕ) :
    saturationWeight n m p q 0 =
      ((p + q + 1).factorial : ℝ) * (n + q).factorial * (m + q).factorial /
        ((q.factorial : ℝ) * (n + p + q + 1).factorial * (m + p + q + 1).factorial) *
      ((n + m + p + q + 1).factorial : ℝ) / (n + m + q).factorial := by
  simp only [saturationWeight, saturationScale, mul_zero, add_zero, Nat.cast_zero, sub_zero,
    ratInvFactorial_natCast, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [Nat.factorial_succ (n := p + q)]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- A saturated weight is the initial weight times the hypergeometric coefficient. -/
private theorem saturationWeight_eq_coeff (n m p q r : ℕ) :
    (saturationWeight n m p q r : ℂ) =
      (saturationWeight n m p q 0 : ℂ) * saturationCoeff n m p q r := by
  rw [saturationCoeff_eq_ratios]
  simp only [saturationWeight, mul_zero, add_zero, Nat.cast_zero, sub_zero, ratInvFactorial_natCast,
    Nat.factorial_zero, Nat.cast_one, one_mul, ofReal_mul, ofReal_div, ofReal_inv, ofReal_natCast]
  rw [show m + p + q + 2 = m + p + q + 1 + 1 by omega,
    show n + p + q + 2 = n + p + q + 1 + 1 by omega,
    pochhammer_nat_succ, pochhammer_nat_succ, pochhammer_nat_succ, pochhammer_nat_succ,
    pochhammer_nat_succ, pochhammer_neg_nat_eq_invFactorial, pochhammer_neg_nat_eq_invFactorial]
  have hs : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hcancel (X Y U V W T : ℂ) :
      X * Y * ((-1 : ℂ) ^ r * U * V) * ((-1 : ℂ) ^ r * W * T) =
        X * Y * (U * V) * (W * T) := by
    calc
      _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (X * Y * (U * V) * (W * T)) := by ring
      _ = _ := by rw [hs, one_mul]
  rw [hcancel]
  have hpq : (((p + q + 1 : ℕ) : ℂ)) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  simp only [show n + p + q + 1 + r = n + p + q + r + 1 by omega,
    show m + p + q + 1 + r = m + p + q + r + 1 by omega]
  rw [show (((p + q + 2 * r + 1 : ℕ) : ℂ)) =
    (((p + q + 1 : ℕ) : ℂ)) + 2 * (r : ℂ) by push_cast; ring]
  field_simp (disch := first | exact hpq | simp [Nat.factorial_ne_zero])

/-- The saturated weights sum to one. -/
private theorem saturationWeight_sum (n m p q : ℕ) :
    ∑ r ∈ range (min n m + 1), saturationWeight n m p q r = 1 := by
  have H : (∑ r ∈ range (min n m + 1), saturationWeight n m p q r) =
      ∑ r ∈ range (n + 1), saturationWeight n m p q r := by
    apply Finset.sum_subset
    · exact Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))
    · intro r hr hr'
      have hlt : m < r := by
        simp only [Finset.mem_range] at hr hr'
        omega
      have hlt' : (m : ℚ) < r := by exact_mod_cast hlt
      simp only [saturationWeight, ratInvFactorial_of_neg (sub_neg.2 hlt'), mul_zero, zero_div]
  rw [H]
  apply Complex.ofReal_inj.mp
  rw [ofReal_sum, ofReal_one]
  rw [show (∑ r ∈ range (n + 1), (saturationWeight n m p q r : ℂ)) =
      ∑ r ∈ range (n + 1), (saturationWeight n m p q 0 : ℂ) * saturationCoeff n m p q r by
    exact Finset.sum_congr rfl fun r _ => saturationWeight_eq_coeff n m p q r,
    ← Finset.mul_sum]
  rw [saturationCoeff_sum, saturationWeight_zero]
  push_cast
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  field_simp [cast_factorial_ne_zero]
  apply div_self
  repeat' first | apply mul_ne_zero | exact cast_factorial_ne_zero _

/-- Symmetry putting a 6j symbol in the ordering used for saturation. -/
private theorem sixJ_to_saturation (a b d e x y : ℚ) :
    wigner6j x b a y e d = wigner6j d b y a e x := by
  rw [wigner6j_swap_columns_two_three x b a y e d, wigner6j_flip_first_two,
    wigner6j_swap_columns, wigner6j_swap_columns_two_three]

/-- Squared 6j symbol with one saturated triangle in factorial form. -/
private theorem wigner6j_saturation_square (n m p q r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    let a := halfNat n
    let b := halfNat (n + p + q)
    let d := halfNat (m + p)
    let e := halfNat (m + q)
    let x := halfNat (p + q) + r
    let y := a + e
    spinWeight x * spinWeight y * wigner6j x b a y e d ^ 2 =
      saturationWeight n m p q r := by
  let a := halfNat n
  let b := halfNat (n + p + q)
  let d := halfNat (m + p)
  let e := halfNat (m + q)
  let x := halfNat (p + q) + r
  let y := a + e
  change spinWeight x * spinWeight y * wigner6j x b a y e d ^ 2 = _
  have hx := mem_allowedSpins_saturation (p := p) (q := q) hn hm
  have hy := mem_allowedSpins_saturation_right n m p q
  obtain ⟨htx, htx', hty, hty'⟩ :
      IsAdmissible6j x b a y e d := sixJ_admissible_iff.mpr ⟨hx, hy⟩
  have ht : IsAdmissible6j d b y a e x :=
    ⟨hty.symm23.cycle, htx'.symm23.cycle, htx.symm23.cycle, hty'.symm23.cycle⟩
  let N := n + m + p + q
  have hN : d + b + y = N := by simp only [N, d, b, y, a, e, halfNat, Nat.cast_add]; ring
  have hN' : d + b + a + e = N := by rw [← hN]; unfold y; ring
  rw [sixJ_to_saturation, wigner6j_eq_single_term ht N hN hN',
    triangleDelta_mul_four]
  have hsign : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [mul_pow, hsign, one_mul]
  rw [Real.sq_sqrt]
  swap
  · unfold ratFactorial
    positivity
  have wx : spinWeight x = ((p + q + 2 * r + 1 : ℕ) : ℝ) := by
    simp only [spinWeight, x, halfNat]
    push_cast
    ring
  have wy : spinWeight y = ((n + m + q + 1 : ℕ) : ℝ) := by
    simp only [spinWeight, y, a, e, halfNat]
    push_cast
    ring
  have hNplus := congrArg (· + 1) hN
  rw [wx, wy]
  rw [ratFactorial_of_eq (n := p) (by simp only [d, b, y, a, e, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := m) (by simp only [d, b, y, a, e, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := n + q) (by simp only [d, b, y, a, e, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := N + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hNplus),
    ratFactorial_of_eq (n := m - r) (by
      simp only [d, e, x, halfNat, Nat.cast_add, Nat.cast_sub hm]; ring),
    ratFactorial_of_eq (n := p + r) (by simp only [d, e, x, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := q + r) (by simp only [d, e, x, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := m + p + q + r + 1) (by
      simp only [d, e, x, halfNat, Nat.cast_add, Nat.cast_one]; ring)]
  rw [ratFactorial_of_eq (n := n - r) (by
      simp only [a, b, x, halfNat, Nat.cast_add, Nat.cast_sub hn]; ring),
    ratFactorial_of_eq (n := r) (by simp only [a, b, x, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := p + q + r) (by simp only [a, b, x, halfNat, Nat.cast_add]; ring),
    ratFactorial_of_eq (n := n + p + q + r + 1) (by
      simp only [a, b, x, halfNat, Nat.cast_add, Nat.cast_one]; ring),
    ratFactorial_of_eq (n := 0) (by simp only [y, Nat.cast_zero]; ring),
    ratFactorial_of_eq (n := n) (by simp only [a, e, y, halfNat]; ring),
    ratFactorial_of_eq (n := m + q) (by simp only [a, e, y, halfNat]; ring),
    ratFactorial_of_eq (n := n + m + q + 1) (by
      simp only [a, e, y, halfNat, Nat.cast_add, Nat.cast_one]; ring)]
  rw [ratInvFactorial_of_eq (n := n - r) (by
      simp only [N, d, e, x, halfNat, Nat.cast_sub hn, Nat.cast_add]; ring),
    ratInvFactorial_of_eq (n := m - r) (by
      simp only [N, a, b, x, halfNat, Nat.cast_sub hm, Nat.cast_add]; ring),
    ratInvFactorial_of_eq (n := p) (by
      simp only [N, a, e, y, halfNat, Nat.cast_add]; ring),
    ratInvFactorial_of_eq (n := q + r) (by
      simp only [N, b, e, x, y, a, halfNat, Nat.cast_add]; ring),
    ratInvFactorial_of_eq (n := r) (by
      simp only [N, d, a, x, y, e, halfNat, Nat.cast_add]; ring)]
  rw [saturationWeight, saturationScale, ← Nat.cast_sub hn, ← Nat.cast_sub hm,
    ratInvFactorial_natCast, ratInvFactorial_natCast, Nat.factorial_succ (n := n + m + q)]
  simp only [N, Nat.factorial_zero, Nat.cast_one, one_mul]
  field_simp (disch := positivity)
  push_cast
  ring

/-- Each saturated weight in the summation range is positive. -/
private theorem saturationWeight_pos {n m p q r : ℕ} (hn : r ≤ n) (hm : r ≤ m) :
    0 < saturationWeight n m p q r := by
  rw [saturationWeight, saturationScale, ← Nat.cast_sub hn, ← Nat.cast_sub hm,
    ratInvFactorial_natCast, ratInvFactorial_natCast]
  positivity

/-- Weighted squared column norm including the spin weight of its column index. -/
private def sixJColumnNorm (a b d e y : ℚ) : ℝ :=
  spinWeight y * ∑ x ∈ allowedSpins a b d e, spinWeight x * wigner6j x b a y e d ^ 2

/-- The saturated column is normalized and has no zero entries at allowed spins. -/
private theorem saturatedColumn_normalized {a b d e y₀ : ℚ}
    (hy₀ : y₀ ∈ allowedSpins a e d b) (h₁ : a + e ≤ b + d) (h₂ : d - e ≤ b - a) :
    let y := a + e
    y ∈ allowedSpins a e d b ∧ sixJColumnNorm a b d e y = 1 ∧
      ∀ x ∈ allowedSpins a b d e, wigner6j x b a y e d ≠ 0 := by
  obtain ⟨n, m, p, q, rfl, rfl, rfl, rfl⟩ := allowedSpins_sat_reparam hy₀ h₁ h₂
  dsimp only
  refine ⟨mem_allowedSpins_saturation_right n m p q, ?_, ?_⟩
  · rw [sixJColumnNorm, allowedSpins_saturation, Finset.sum_image]
    · rw [Finset.mul_sum, ← saturationWeight_sum n m p q]
      apply Finset.sum_congr rfl
      intro r hr
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      simpa only [mul_assoc, mul_left_comm] using
        wigner6j_saturation_square n m p q r (h.trans (min_le_left _ _))
          (h.trans (min_le_right _ _))
    · intro r _ s _ hrs
      have h : (r : ℚ) = s := by linarith
      exact_mod_cast h
  · intro x hx hzero
    rw [allowedSpins_saturation, Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hn := h.trans (min_le_left _ _)
    have hm := h.trans (min_le_right _ _)
    have he := wigner6j_saturation_square n m p q r hn hm
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at he
    exact (ne_of_gt (saturationWeight_pos (p := p) (q := q) hn hm)) he.symm

/-- Swapping the entries in both spin pairs preserves the allowed spins. -/
private theorem allowedSpins_swap_pair (a b d e : ℚ) :
    allowedSpins a b d e = allowedSpins b a e d := by
  ext x
  simp only [mem_allowedSpins]
  exact ⟨fun h => ⟨h.1.symm23, h.2.symm23⟩, fun h => ⟨h.1.symm23, h.2.symm23⟩⟩

/-- Interchanging the two spin pairs preserves the allowed spins. -/
private theorem allowedSpins_flip_pair (a b d e : ℚ) :
    allowedSpins a b d e = allowedSpins d e a b := by
  ext x
  simp only [mem_allowedSpins, and_comm]

/-- Transport of a normalized saturated column along symmetries preserving the allowed sets. -/
private theorem saturatedColumn_transport {a b d e a' b' d' e' y : ℚ}
    (hX : allowedSpins a b d e = allowedSpins a' b' d' e')
    (hY : allowedSpins a e d b = allowedSpins a' e' d' b')
    (hF : ∀ x, wigner6j x b a y e d = wigner6j x b' a' y e' d')
    (H : y ∈ allowedSpins a' e' d' b' ∧ sixJColumnNorm a' b' d' e' y = 1 ∧
      ∀ x ∈ allowedSpins a' b' d' e', wigner6j x b' a' y e' d' ≠ 0) :
    y ∈ allowedSpins a e d b ∧ sixJColumnNorm a b d e y = 1 ∧
      ∀ x ∈ allowedSpins a b d e, wigner6j x b a y e d ≠ 0 := by
  simpa only [sixJColumnNorm, hX, hY, hF] using H

/-- When the first pair sum is smaller it supplies a normalized saturated column. -/
private theorem saturatedColumn_of_le {a b d e y₀ : ℚ}
    (hy₀ : y₀ ∈ allowedSpins a e d b) (h₁ : a + e ≤ b + d) :
    let y := a + e
    y ∈ allowedSpins a e d b ∧ sixJColumnNorm a b d e y = 1 ∧
      ∀ x ∈ allowedSpins a b d e, wigner6j x b a y e d ≠ 0 := by
  dsimp only
  by_cases h₂ : d - e ≤ b - a
  · exact saturatedColumn_normalized hy₀ h₁ h₂
  have hX : allowedSpins a b d e = allowedSpins e d b a :=
    (allowedSpins_flip_pair a b d e).trans (allowedSpins_swap_pair d e a b)
  have hY : allowedSpins a e d b = allowedSpins e a b d := allowedSpins_swap_pair a e d b
  apply saturatedColumn_transport hX hY
  · intro x
    rw [wigner6j_flip x b a (a + e) e d, wigner6j_swap_columns_two_three]
  · have H := saturatedColumn_normalized (hY ▸ hy₀)
      (by linarith : e + a ≤ d + b) (le_of_not_ge h₂)
    simpa only [add_comm a e] using H

/-- Existence of a normalized column with no zeros on the allowed spins. -/
private theorem saturatedColumn_exists {a b d e y₀ : ℚ}
    (hy₀ : y₀ ∈ allowedSpins a e d b) :
    ∃ y ∈ allowedSpins a e d b, sixJColumnNorm a b d e y = 1 ∧
      ∀ x ∈ allowedSpins a b d e, wigner6j x b a y e d ≠ 0 := by
  by_cases h₁ : a + e ≤ b + d
  · exact ⟨a + e, saturatedColumn_of_le hy₀ h₁⟩
  have hX := allowedSpins_swap_pair a b d e
  have hY := (allowedSpins_flip_pair a e d b).trans (allowedSpins_swap_pair d b a e)
  refine ⟨b + d, saturatedColumn_transport hX hY (fun x => ?_) ?_⟩
  · exact wigner6j_swap_columns_two_three x b a (b + d) e d
  · exact saturatedColumn_of_le (hY ▸ hy₀) (le_of_not_ge h₁)

/-- Every allowed column has unit weighted squared norm. -/
private theorem sixJColumnNorm_eq_one {a b d e y : ℚ} (hy : y ∈ allowedSpins a e d b) :
    sixJColumnNorm a b d e y = 1 := by
  obtain ⟨v, hv, hnv, hvne⟩ := saturatedColumn_exists hy
  have hx₀ : (allowedSpins a b d e).Nonempty := by
    by_contra h
    simp only [sixJColumnNorm, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty,
      mul_zero] at hnv
    norm_num at hnv
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨u, hu, _, hune⟩ := saturatedColumn_exists (a := a) (b := e) (d := d) (e := b) hx₀
  let rowNorm (x : ℚ) := spinWeight x * ∑ z ∈ allowedSpins a e d b,
    spinWeight z * wigner6j x b a z e d ^ 2
  have hId {x z : ℚ} (hx : x ∈ allowedSpins a b d e) (hz : z ∈ allowedSpins a e d b) :
      rowNorm x * wigner6j x b a z e d = wigner6j x b a z e d * sixJColumnNorm a b d e z :=
    rowNorm_mul_eq_colNorm_mul _ _ (fun x y => wigner6j x b a y e d)
      (fun _ hx _ hx' h => sixJ_orthogonal_rows hx hx' h)
      (fun _ hy _ hy' h => sixJ_orthogonal_columns hy hy' h) hx hz
  have huOne : rowNorm u = 1 := by
    apply mul_right_cancel₀ (hvne u hu)
    simpa only [one_mul, hnv, mul_one] using hId hu hv
  apply mul_left_cancel₀ (a := wigner6j u b a y e d)
  · simpa only [wigner6j_flip_first_two u b a] using hune y hy
  · simpa only [huOne, one_mul, mul_one] using (hId hu hy).symm

/-- Orthogonality identity for 6j symbols with allowed intermediate spins. -/
private theorem sixJ_orthogonality_allowed {a b d e y : ℚ}
    (hy : y ∈ allowedSpins a e d b) (z : ℚ) :
    ∑ x ∈ halfIntegersUpTo (a + b),
        spinWeight x * spinWeight y * wigner6j x b a y e d * wigner6j x b a z e d =
      if y = z then 1 else 0 := by
  classical
  calc
    _ = ∑ x ∈ allowedSpins a b d e,
        spinWeight x * spinWeight y * wigner6j x b a y e d * wigner6j x b a z e d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      rw [sixJ_zero_of_not_allowed_left hx (y := y), mul_zero, zero_mul]
    _ = spinWeight y * ∑ x ∈ allowedSpins a b d e,
        spinWeight x * wigner6j x b a y e d * wigner6j x b a z e d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      by_cases hyz : y = z
      · subst z
        rw [ite_eq_left rfl, ← sixJColumnNorm_eq_one hy, sixJColumnNorm]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [ite_eq_right hyz]
      by_cases hz : z ∈ allowedSpins a e d b
      · rw [sixJ_orthogonal_columns hy hz hyz, mul_zero]
      · simp only [sixJ_zero_of_not_allowed_right hz, mul_zero, Finset.sum_const_zero]

/-- Interchange of the first and third columns preserves the 6j symbol. -/
private theorem wigner6j_swap_columns_one_three (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = wigner6j j₃ j₂ j₁ l₃ l₂ l₁ := by
  rw [wigner6j_swap_columns j₁ j₂ j₃ l₁ l₂ l₃, wigner6j_swap_columns_two_three,
    wigner6j_swap_columns]

/-- DLMF 34.5.14: `∑_{j₃} (2j₃+1)(2l₃+1) {j₁ j₂ j₃; l₁ l₂ l₃}{j₁ j₂ j₃; l₁ l₂ l₃'} = δ_{l₃,l₃'}`,
for `l₃` admissible (the triads `(j₁ l₂ l₃)` and `(l₁ j₂ l₃)` satisfy the triangle
conditions). -/
@[dlmf 34.5.E14]
theorem wigner6j_orthogonality {j₁ j₂ l₁ l₂ l₃ : ℚ} (h₁ : IsTriad j₁ l₂ l₃)
    (h₂ : IsTriad l₁ j₂ l₃) (l₃' : ℚ) :
    ∑ j₃ ∈ halfIntegersUpTo (j₁ + j₂),
        (2 * (j₃ : ℝ) + 1) * (2 * (l₃ : ℝ) + 1) * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ *
          wigner6j j₁ j₂ j₃ l₁ l₂ l₃' =
      if l₃ = l₃' then 1 else 0 := by
  have h : l₃ ∈ allowedSpins j₁ l₂ l₁ j₂ :=
    mem_allowedSpins.mpr ⟨h₁.cycle.cycle.symm23, h₂.cycle.cycle.symm23⟩
  simpa only [spinWeight, wigner6j_swap_columns_one_three j₁ j₂ _ l₁ l₂] using
    (sixJ_orthogonality_allowed h l₃')

/-- DLMF 34.5.18: `∑_j (-1)^{j₁+j₂+j} (2j+1) {j₁ j₂ j; j₂ j₁ j'}`
`= ((2j₁+1)(2j₂+1))^{1/2} δ_{j',0}`, for `(j₁ j₁ j')` and `(j₂ j₂ j')` triads. -/
@[dlmf 34.5.E18]
theorem wigner6j_sum_signed_mul_dimension_swap {j₁ j₂ j' : ℚ} (h₁ : IsTriad j₁ j₁ j') (h₂ : IsTriad
    j₂ j₂ j') :
    ∑ j ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (j₁ + j₂ + j) * (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₂ j₁ j' =
      if j' = 0 then Real.sqrt ((2 * (j₁ : ℝ) + 1) * (2 * j₂ + 1)) else 0 := by
  let R := Real.sqrt ((2 * (j₁ : ℝ) + 1) * (2 * (j₂ : ℝ) + 1))
  have hz₁ := (triad_zero_pair (triad_first_halfInteger h₁)).cycle
  have hz₂ := (triad_zero_pair (triad_first_halfInteger h₂)).cycle
  have ha : (0 : ℝ) ≤ j₁ := by exact_mod_cast triad_first_nonneg h₁
  have hb : (0 : ℝ) ≤ j₂ := by exact_mod_cast triad_first_nonneg h₂
  have hR : R ≠ 0 := by dsimp only [R]; positivity
  have H := wigner6j_orthogonality hz₁ hz₂ j'
  have H' := congrArg (R * ·) H
  simp only [Finset.mul_sum, Rat.cast_zero, mul_zero, zero_add, mul_one] at H'
  have hs (j : ℚ) (hj : IsTriad j₁ j₂ j) :
      wigner6j j₁ j₂ j j₂ j₁ 0 = signPow (j₁ + j₂ + j) / R := by
    rw [wigner6j_swap_columns_one_three, wigner6j_zero hj.cycle.cycle.symm23]
    rw [show j + j₂ + j₁ = j₁ + j₂ + j by ring]
    simp only [R, mul_comm (2 * (j₂ : ℝ) + 1)]
  have he : (∑ j ∈ halfIntegersUpTo (j₁ + j₂),
      R * ((2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₂ j₁ 0 *
        wigner6j j₁ j₂ j j₂ j₁ j')) =
      ∑ j ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (j₁ + j₂ + j) * (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₂ j₁ j' := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : IsTriad j₁ j₂ j
    · rw [hs _ hj]
      field_simp [hR]
    · have hzero (l : ℚ) : wigner6j j₁ j₂ j j₂ j₁ l = 0 :=
        wigner6j_of_not (fun Hadm => hj Hadm.1)
      simp only [hzero, mul_zero]
  rw [← he]
  simpa only [ite_mul, mul_ite, mul_one, mul_zero, eq_comm (a := (0 : ℚ)), R] using H'

end DLMF.WignerSymbols
