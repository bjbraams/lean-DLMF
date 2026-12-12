/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DLMFMathlib.Analysis.Integral.LaplaceSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The lattice sectors of the Weierstrass integral representations

Opposite pairs of nonzero lattice points split into horizontal and vertical
integer wedges and their two diagonals. Even and odd diagonal coordinates
give the two geometric series in each wedge. Splitting each diagonal evenly
between adjacent wedges yields the squared hyperbolic cosine in the kernel.
Inverse fourth powers of the decay margins justify exchanging the sums of
Laplace transforms with their integrals.
-/

public noncomputable section

open Complex Function MeasureTheory Set

namespace DLMF.Weierstrass.IntegralRepresentation

/-- Parity and two natural coordinates parametrizing an open lattice wedge. -/
private abbrev WedgeIndex := Fin 2 × (ℕ × ℕ)

/-- Lattice point in the wedge strictly about the positive horizontal axis. -/
private def horizontalPoint (u : WedgeIndex) : ℤ × ℤ :=
  ((u.2.1 : ℤ) + (u.2.2 : ℤ) + 1 + (u.1.val : ℤ), (u.2.1 : ℤ) - (u.2.2 : ℤ))

/-- Lattice point obtained by interchanging horizontal and vertical coordinates. -/
private def verticalPoint (u : WedgeIndex) : ℤ × ℤ := (horizontalPoint u).swap

/-- Nonzero point on the positive diagonal ray. -/
private def plusDiagonal (n : ℕ) : ℤ × ℤ := ((n : ℤ) + 1, (n : ℤ) + 1)

/-- Nonzero point on the descending diagonal with positive first coordinate. -/
private def minusDiagonal (n : ℕ) : ℤ × ℤ := ((n : ℤ) + 1, -((n : ℤ) + 1))

/-- Uniqueness of the horizontal wedge coordinates. -/
private theorem injective_horizontalPoint : Injective horizontalPoint := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [horizontalPoint] at h₁ h₂
  have hi := i.isLt
  have hi' := i'.isLt
  have hI : i = i' := Fin.ext (by omega)
  have hj : j = j' := by omega
  have hk : k = k' := by omega
  rw [hI, hj, hk]

/-- The horizontal coordinate strictly dominates the absolute vertical coordinate. -/
private theorem horizontalPoint_bounds (u : WedgeIndex) :
    |(horizontalPoint u).2| < (horizontalPoint u).1 := by
  rw [abs_lt]
  simp only [horizontalPoint]
  constructor <;> omega

/-- Recover wedge coordinates from strict horizontal dominance. -/
private theorem eq_horizontalPoint_of_abs_lt {m n : ℤ} (h : |n| < m) :
    ∃ u, horizontalPoint u = (m, n) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  have hu : 0 < m + n := by omega
  have hv : 0 < m - n := by omega
  let i : Fin 2 := if (m + n) % 2 = 0 then 1 else 0
  let J := (m + n - 1 - (i.val : ℤ)) / 2
  let K := (m - n - 1 - (i.val : ℤ)) / 2
  have hJ : 0 ≤ J := by dsimp only [J, i]; split_ifs <;> norm_num <;> omega
  have hK : 0 ≤ K := by dsimp only [K, i]; split_ifs <;> norm_num <;> omega
  refine ⟨⟨i, J.toNat, K.toNat⟩, ?_⟩
  simp only [horizontalPoint, Int.toNat_of_nonneg hJ, Int.toNat_of_nonneg hK]
  apply Prod.ext <;> dsimp only [J, K, i] <;> split_ifs <;> norm_num <;> omega

/-- The dominant coordinate is positive, breaking ties in favor of the first. -/
private def IsPositiveSector (u : ℤ × ℤ) : Prop :=
  if |u.2| ≤ |u.1| then 0 < u.1 else 0 < u.2

/-- Classify a positive representative by its dominant coordinate. -/
private theorem isPositiveSector_cases {u : ℤ × ℤ} (hu : IsPositiveSector u) :
    |u.2| < u.1 ∨ |u.1| < u.2 ∨ (0 < u.1 ∧ u.2 = u.1) ∨ (0 < u.1 ∧ u.2 = -u.1) := by
  unfold IsPositiveSector at hu
  split_ifs at hu with h
  · rw [abs_of_pos hu] at h
    rcases h.lt_or_eq with h' | h'
    · exact Or.inl h'
    rcases abs_choice u.2 with h₂ | h₂
    · exact Or.inr (Or.inr (Or.inl ⟨hu, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu, by omega⟩))
  · rw [← abs_of_pos hu]
    exact Or.inr (Or.inl (lt_of_not_ge h))

/-- Horizontal wedge points are positive representatives. -/
private theorem isPositiveSector_horizontal (u : WedgeIndex) :
    IsPositiveSector (horizontalPoint u) := by
  have h := horizontalPoint_bounds u
  have hm := (abs_nonneg _).trans_lt h
  simp [IsPositiveSector, abs_of_pos hm, h.le, hm]

/-- Vertical wedge points are positive representatives. -/
private theorem isPositiveSector_vertical (u : WedgeIndex) :
    IsPositiveSector (verticalPoint u) := by
  have h := horizontalPoint_bounds u
  have hm := (abs_nonneg _).trans_lt h
  simp [IsPositiveSector, verticalPoint, abs_of_pos hm, h.not_ge, hm]

/-- Points of the rising diagonal ray are positive representatives. -/
private theorem isPositiveSector_plusDiagonal (n : ℕ) :
    IsPositiveSector (plusDiagonal n) := by
  simp [IsPositiveSector, plusDiagonal]

/-- Points of the descending diagonal ray are positive representatives. -/
private theorem isPositiveSector_minusDiagonal (n : ℕ) :
    IsPositiveSector (minusDiagonal n) := by
  change (if |(-((n : ℤ) + 1))| ≤ |(n : ℤ) + 1| then 0 < (n : ℤ) + 1 else _)
  rw [abs_neg, ite_eq_left le_rfl]
  omega

/-- The origin lies outside the positive sectors. -/
private theorem not_isPositiveSector_zero : ¬ IsPositiveSector (0 : ℤ × ℤ) := by
  simp [IsPositiveSector]

/-- A positive representative excludes its negative. -/
private theorem not_isPositiveSector_neg {u : ℤ × ℤ} (h : IsPositiveSector u) :
    ¬ IsPositiveSector (-u) := by
  rcases u with ⟨m, n⟩
  by_cases h' : |n| ≤ |m|
  · simp only [IsPositiveSector, Prod.fst_neg, Prod.snd_neg, abs_neg, ite_eq_left h'] at h ⊢
    omega
  · simp only [IsPositiveSector, Prod.fst_neg, Prod.snd_neg, abs_neg, ite_eq_right h'] at h ⊢
    omega

/-- Every nonzero pair has a positive representative up to sign. -/
private theorem isPositiveSector_or_neg {u : ℤ × ℤ} (hu : u ≠ 0) :
    IsPositiveSector u ∨ IsPositiveSector (-u) := by
  rcases u with ⟨m, n⟩
  by_cases h : |n| ≤ |m|
  · have hm : m ≠ 0 := by
      intro hz
      have hn : n = 0 := by simpa [hz] using h
      exact hu (by simp [hz, hn])
    simp only [IsPositiveSector, Prod.fst_neg, Prod.snd_neg, abs_neg, ite_eq_left h]
    omega
  · have hn : n ≠ 0 := by
      intro hz
      exact h (by simp [hz])
    simp only [IsPositiveSector, Prod.fst_neg, Prod.snd_neg, abs_neg, ite_eq_right h]
    omega

/-- Disjoint union of two wedge indices and two diagonal indices. -/
private abbrev SectorIndex := (WedgeIndex ⊕ WedgeIndex) ⊕ (ℕ ⊕ ℕ)

/-- Lattice point associated with a positive sector index. -/
private def sectorPoint : SectorIndex → ℤ × ℤ
  | .inl (.inl u) => horizontalPoint u
  | .inl (.inr u) => verticalPoint u
  | .inr (.inl n) => plusDiagonal n
  | .inr (.inr n) => minusDiagonal n

/-- Classify lattice points by their wedge or diagonal. -/
private def sectorKind (p : ℤ × ℤ) : Fin 4 :=
  if |p.2| < p.1 then 0 else if |p.1| < p.2 then 1 else if p.2 = p.1 then 2 else 3

/-- Label the four summands of the positive sector index. -/
private def sectorIndexKind : SectorIndex → Fin 4
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- The point and its index have the same sector label. -/
private theorem sectorKind_sectorPoint (p : SectorIndex) :
    sectorKind (sectorPoint p) = sectorIndexKind p := by
  rcases p with (u | u) | (n | n)
  · exact ite_eq_left (horizontalPoint_bounds u)
  · have h := horizontalPoint_bounds u
    have hu : ¬|(horizontalPoint u).1| < (horizontalPoint u).2 := by
      exact not_lt_of_ge ((le_abs_self _).trans (h.le.trans (le_abs_self _)))
    change (if |(horizontalPoint u).1| < (horizontalPoint u).2 then (0 : Fin 4)
      else if |(horizontalPoint u).2| < (horizontalPoint u).1 then 1 else _) = 1
    rw [ite_eq_right hu, ite_eq_left h]
  · have h : (0 : ℤ) < (n : ℤ) + 1 := by omega
    simp [sectorKind, sectorPoint, plusDiagonal, sectorIndexKind, abs_of_pos h]
  · have h : (0 : ℤ) < (n : ℤ) + 1 := by omega
    have hne : -((n : ℤ) + 1) ≠ (n : ℤ) + 1 := by omega
    have hnlt : ¬ (n : ℤ) + 1 < -((n : ℤ) + 1) := by omega
    simp only [sectorKind, sectorPoint, minusDiagonal, abs_neg, abs_of_pos h, lt_self_iff_false,
      ite_false, ite_eq_right hnlt, sectorIndexKind]
    split_ifs with hp
    · exact (hne hp).elim
    · rfl

/-- All points from the parametrization are positive representatives. -/
private theorem isPositiveSector_sectorPoint (u : SectorIndex) : IsPositiveSector (sectorPoint
  u) := by
  rcases u with (u | u) | (n | n)
  · exact isPositiveSector_horizontal u
  · exact isPositiveSector_vertical u
  · exact isPositiveSector_plusDiagonal n
  · exact isPositiveSector_minusDiagonal n

/-- Positive sector indices determine distinct points. -/
private theorem injective_sectorPoint : Injective sectorPoint := by
  intro u v h
  have hk := congrArg sectorKind h
  rw [sectorKind_sectorPoint, sectorKind_sectorPoint] at hk
  rcases u with (u | u) | (u | u) <;> rcases v with (v | v) | (v | v) <;>
    simp only [sectorIndexKind] at hk <;> try contradiction
  · exact congrArg (Sum.inl ∘ Sum.inl) (injective_horizontalPoint h)
  · exact congrArg (Sum.inl ∘ Sum.inr)
      (injective_horizontalPoint (congrArg Prod.swap h))
  · have h₁ := congrArg Prod.fst h
    change (u : ℤ) + 1 = (v : ℤ) + 1 at h₁
    have huv : u = v := by omega
    rw [huv]
  · have h₁ := congrArg Prod.fst h
    change (u : ℤ) + 1 = (v : ℤ) + 1 at h₁
    have huv : u = v := by omega
    rw [huv]

/-- Every positive representative has a sector index. -/
private theorem eq_sectorPoint_of_isPositiveSector {p : ℤ × ℤ}
    (h : IsPositiveSector p) : ∃ u, sectorPoint u = p := by
  rcases p with ⟨m, n⟩
  rcases isPositiveSector_cases h with h | h | ⟨h, hmn⟩ | ⟨h, hmn⟩
  · obtain ⟨u, hu⟩ := eq_horizontalPoint_of_abs_lt h
    exact ⟨.inl (.inl u), hu⟩
  · obtain ⟨u, he⟩ := eq_horizontalPoint_of_abs_lt h
    exact ⟨.inl (.inr u), congrArg Prod.swap he⟩
  · change n = m at hmn
    subst n
    refine ⟨.inr (.inl (m - 1).toNat), ?_⟩
    simp only [sectorPoint, plusDiagonal, Int.toNat_of_nonneg (show 0 ≤ m - 1 by omega)]
    congr <;> omega
  · change n = -m at hmn
    subst n
    refine ⟨.inr (.inr (m - 1).toNat), ?_⟩
    simp only [sectorPoint, minusDiagonal, Int.toNat_of_nonneg (show 0 ≤ m - 1 by omega)]
    congr <;> omega

/-- Extend the sector parametrization by sign and the origin. -/
private def fullSectorPoint : Unit ⊕ (SectorIndex × Bool) → ℤ × ℤ
  | .inl _ => 0
  | .inr (p, false) => sectorPoint p
  | .inr (p, true) => -sectorPoint p

/-- The signed sector parametrization covers the lattice exactly once. -/
private theorem fullSectorPoint_bijective : Bijective fullSectorPoint := by
  have hnz (u : SectorIndex) : sectorPoint u ≠ 0 := by
    intro h
    exact not_isPositiveSector_zero (h ▸ isPositiveSector_sectorPoint u)
  constructor
  · intro a b h
    rcases a with ⟨⟩ | ⟨a, a₀⟩ <;> rcases b with ⟨⟩ | ⟨b, b₀⟩
    · rfl
    · cases b₀
      · exact (hnz b h.symm).elim
      · exact (neg_ne_zero.mpr (hnz b) h.symm).elim
    · cases a₀
      · exact (hnz a h).elim
      · exact (neg_ne_zero.mpr (hnz a) h).elim
    · cases a₀ <;> cases b₀
      · exact congrArg (fun p => Sum.inr (p, false)) (injective_sectorPoint h)
      · change sectorPoint a = -sectorPoint b at h
        exact False.elim (not_isPositiveSector_neg (isPositiveSector_sectorPoint b)
          (h ▸ isPositiveSector_sectorPoint a))
      · change -sectorPoint a = sectorPoint b at h
        exact False.elim (not_isPositiveSector_neg (isPositiveSector_sectorPoint a)
          (h.symm ▸ isPositiveSector_sectorPoint b))
      · have hab : sectorPoint a = sectorPoint b := neg_injective h
        exact congrArg (fun p => Sum.inr (p, true)) (injective_sectorPoint hab)
  · intro p
    by_cases hz : p = 0
    · exact ⟨.inl (), hz.symm⟩
    rcases isPositiveSector_or_neg hz with h | h
    · obtain ⟨i, hi⟩ := eq_sectorPoint_of_isPositiveSector h
      exact ⟨.inr (i, false), hi⟩
    · obtain ⟨i, hi⟩ := eq_sectorPoint_of_isPositiveSector h
      exact ⟨.inr (i, true), by simp only [fullSectorPoint, hi, neg_neg]⟩

/-- Split an absolutely convergent sum over a disjoint union. -/
private theorem tsum_split_sum {α β : Type*} {f : α ⊕ β → ℂ} (h : Summable f) :
    (∑' u, f u) = (∑' u, f (.inl u)) + (∑' u, f (.inr u)) :=
  Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

/-- Decompose a lattice sum into signed sectors. -/
private theorem tsum_tensor_sectors {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    (∑' p, f p) = f 0 +
      ((∑' u : WedgeIndex, (f (horizontalPoint u) + f (-horizontalPoint u))) +
        (∑' u : WedgeIndex, (f (verticalPoint u) + f (-verticalPoint u))) +
        (∑' n : ℕ, (f (plusDiagonal n) + f (-plusDiagonal n))) +
        (∑' n : ℕ, (f (minusDiagonal n) + f (-minusDiagonal n)))) := by
  let e := Equiv.ofBijective fullSectorPoint fullSectorPoint_bijective
  have hs : Summable (fun u => f (fullSectorPoint u)) := hf.comp_injective
    fullSectorPoint_bijective.1
  let F : SectorIndex × Bool → ℂ := fun u => f (fullSectorPoint (.inr u))
  have hF : Summable F := hs.comp_injective Sum.inr_injective
  let P : SectorIndex → ℂ := fun u => f (sectorPoint u) + f (-sectorPoint u)
  have hP : Summable P := by
    exact (hF.comp_injective (i := fun u => (u, false)) (fun _ _ h => congrArg Prod.fst h)).add
      (hF.comp_injective (i := fun u => (u, true)) (fun _ _ h => congrArg Prod.fst h))
  calc
    _ = ∑' u, f (fullSectorPoint u) := (e.tsum_eq f).symm
    _ = f 0 + ∑' u, F u := by
      rw [tsum_split_sum hs, tsum_fintype]
      simp only [F, fullSectorPoint, Finset.univ_unique, Finset.sum_singleton]
    _ = f 0 + ∑' u, P u := by
      rw [hF.tsum_prod' (fun u => hasSum_fintype (fun x => F (u, x)) |>.summable)]
      simp only [tsum_bool, F, fullSectorPoint, P]
    _ = _ := by
      have hL : Summable (fun u => P (.inl u)) := hP.comp_injective Sum.inl_injective
      have hR : Summable (fun u => P (.inr u)) := hP.comp_injective Sum.inr_injective
      rw [tsum_split_sum hP, tsum_split_sum hL, tsum_split_sum hR]
      simp only [P, sectorPoint]
      abel

/-- Summability of reciprocal powers of shifted natural numbers. -/
private theorem summable_inv_succ_nat_pow (a : ℕ) (ha : 1 < a) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ a) := by
  refine ((Real.summable_one_div_nat_pow.2 ha).comp_injective Nat.succ_injective).congr ?_
  intro n
  change 1 / ((n.succ : ℕ) : ℝ) ^ a = _
  rw [Nat.cast_succ]

/-- Fourth-power summability from linear growth. -/
private theorem summable_inverse_fourth_of_linear {δ : ℝ} (hδ : 0 < δ)
    {A : ℕ → ℝ} (hA : ∀ n : ℕ, δ * ((n : ℝ) + 1) ≤ A n) :
    Summable (fun n => 1 / (A n) ^ 4) := by
  refine ((summable_inv_succ_nat_pow 4 (by norm_num)).mul_left (1 / δ ^ 4)).of_norm_bounded ?_
  intro n
  have ha := (mul_pos hδ (by positivity : 0 < (n : ℝ) + 1)).trans_le (hA n)
  rw [Real.norm_of_nonneg (by positivity), div_mul_div_comm, ← mul_pow, one_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (hA n) _)

/-- Summability of the product of two shifted reciprocal squares. -/
private theorem summable_inv_succ_sq_prod :
    Summable (fun u : ℕ × ℕ => (1 / ((u.1 : ℝ) + 1) ^ 2) * (1 / ((u.2 : ℝ) + 1) ^ 2)) := by
  let f (n : ℕ) := 1 / ((n : ℝ) + 1) ^ 2
  have hf : Summable f := summable_inv_succ_nat_pow 2 (by norm_num)
  rw [summable_prod_of_nonneg (fun _ => by positivity)]
  change (∀ n, Summable (fun m => f n * f m)) ∧ Summable (fun n => ∑' m, f n * f m)
  exact ⟨fun n => hf.mul_left (f n), (hf.mul_right _).congr (fun n => (tsum_mul_left).symm)⟩

/-- Fourth-power summability on an open wedge. -/
private theorem summable_inverse_fourth_on_wedge {δ : ℝ} (hδ : 0 < δ)
    {A : Fin 2 × (ℕ × ℕ) → ℝ}
    (hA : ∀ u, δ * (1 + (u.2.1 : ℝ) + (u.2.2 : ℝ)) ≤ A u) :
    Summable (fun u => 1 / (A u) ^ 4) := by
  rw [summable_prod_of_nonneg (fun _ => by positivity)]
  refine ⟨?_, (hasSum_fintype _).summable⟩
  intro i
  refine (summable_inv_succ_sq_prod.mul_left (1 / δ ^ 4)).of_norm_bounded ?_
  intro p
  have h₀ : 0 < δ * (1 + (p.1 : ℝ) + (p.2 : ℝ)) := by positivity
  have hA₀ := h₀.trans_le (hA (i, p))
  rw [Real.norm_of_nonneg (by positivity), div_mul_div_comm, div_mul_div_comm,
    one_mul, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have hp₁ : δ * ((p.1 : ℝ) + 1) ≤ A (i, p) := by
    refine (mul_le_mul_of_nonneg_left ?_ hδ.le).trans (hA (i, p))
    linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
  have hp₂ : δ * ((p.2 : ℝ) + 1) ≤ A (i, p) := by
    refine (mul_le_mul_of_nonneg_left ?_ hδ.le).trans (hA (i, p))
    linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
  calc
    _ = (δ * ((p.1 : ℝ) + 1)) ^ 2 * (δ * ((p.2 : ℝ) + 1)) ^ 2 := by ring
    _ ≤ (A (i, p)) ^ 2 * (A (i, p)) ^ 2 := by gcongr
    _ = _ := by ring

/-- Exponential decay rate attached to a wedge point. -/
private def wedgeRate (a d : ℂ) (u : WedgeIndex) : ℂ :=
  a + (u.1.val : ℂ) * a + (u.2.1 : ℂ) * (a + d) + (u.2.2 : ℂ) * (a - d)

/-- Exponential with the negative rate times the real argument. -/
private def decayExp (a : ℂ) (s : ℝ) : ℂ := cexp (-(a * s))

/-- Geometric series density for a diagonal ray. -/
private def diagonalDensity (a : ℂ) (s : ℝ) : ℂ := decayExp a s / (1 - decayExp a s)

/-- Product of the two geometric denominators of a wedge. -/
private def wedgeDenominator (a d : ℂ) (s : ℝ) : ℂ :=
  (1 - decayExp (a + d) s) * (1 - decayExp (a - d) s)

/-- Sum of the two parity contributions to the wedge density. -/
private def wedgeDensity (a d : ℂ) (s : ℝ) : ℂ :=
  (decayExp a s + decayExp a s ^ 2) / wedgeDenominator a d s

/-- Strict contraction for positive argument and positive real part of the rate. -/
private theorem norm_decayExp_lt_one {a : ℂ} (ha : 0 < a.re) {s : ℝ} (hs : 0 < s) :
    ‖decayExp a s‖ < 1 := by
  simp only [decayExp, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos ha hs))

/-- A geometric denominator with positive decay cannot vanish. -/
private theorem one_sub_decayExp_ne_zero {a : ℂ} (ha : 0 < a.re) {s : ℝ} (hs : 0 < s) :
    1 - decayExp a s ≠ 0 := by
  intro H
  have he := sub_eq_zero.mp H
  simpa only [← he, norm_one, lt_self_iff_false] using norm_decayExp_lt_one ha hs

/-- Addition of rates multiplies the decay factors. -/
private theorem decayExp_add (a b : ℂ) (s : ℝ) :
    decayExp (a + b) s = decayExp a s * decayExp b s := by
  unfold decayExp
  rw [← Complex.exp_add]
  congr 1
  ring

/-- A natural multiple of the rate gives a natural power. -/
private theorem decayExp_nat_mul (a : ℂ) (s : ℝ) (n : ℕ) :
    decayExp ((n : ℂ) * a) s = decayExp a s ^ n := by
  unfold decayExp
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Sum the exponential series along a diagonal. -/
private theorem hasSum_diagonalDensity {a : ℂ} (ha : 0 < a.re) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ => decayExp (((n : ℂ) + 1) * a) s) (diagonalDensity a s) := by
  have h := (hasSum_geometric_of_norm_lt_one (norm_decayExp_lt_one ha hs)).mul_left (decayExp a s)
  have he (n : ℕ) : decayExp (((n : ℂ) + 1) * a) s =
      decayExp a s * decayExp a s ^ n := by
    rw [add_mul, one_mul, decayExp_add, decayExp_nat_mul, mul_comm]
  simpa only [he, diagonalDensity, div_eq_mul_inv] using h

/-- Multiply two absolutely convergent series using the product index. -/
private theorem hasSum_prod_mul {α β : Type*} {f : α → ℂ} {g : β → ℂ} {u v : ℂ}
    (hu : HasSum f u) (hv : HasSum g v) (hf : Summable (fun x => ‖f x‖))
    (hg : Summable (fun y => ‖g y‖)) :
    HasSum (fun p : α × β => f p.1 * g p.2) (u * v) := by
  have hN : Summable (fun p : α × β => ‖f p.1‖ * ‖g p.2‖) := by
    refine (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      ⟨fun x => hg.mul_left ‖f x‖, ?_⟩
    exact (hf.mul_right (∑' y, ‖g y‖)).congr (fun x => tsum_mul_left.symm)
  have h : Summable (fun p : α × β => f p.1 * g p.2) :=
    hN.of_norm_bounded (fun _ => norm_mul _ _ |>.le)
  have H := h.hasSum
  rw [h.tsum_prod' (fun x => hv.summable.mul_left (f x))] at H
  simp only [tsum_mul_left, tsum_mul_right, hu.tsum_eq, hv.tsum_eq] at H
  exact H

/-- Sum the two parity classes of the exponential series on the wedge. -/
private theorem hasSum_wedgeDensity {a d : ℂ} (hd₁ : 0 < (a + d).re) (hd₂ : 0 < (a - d).re)
    {s : ℝ} (hs : 0 < s) :
    HasSum (fun u : WedgeIndex => decayExp (wedgeRate a d u) s) (wedgeDensity a d s) := by
  let A := decayExp (a + d) s
  let B := decayExp (a - d) s
  let E := decayExp a s
  have hA := norm_decayExp_lt_one hd₁ hs
  have hB := norm_decayExp_lt_one hd₂ hs
  have hAN : Summable (fun n : ℕ => ‖A ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg A) hA
  have hBN : Summable (fun n : ℕ => ‖B ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg B) hB
  have hP := hasSum_prod_mul (hasSum_geometric_of_norm_lt_one hA)
    (hasSum_geometric_of_norm_lt_one hB) hAN hBN
  have hPN : Summable (fun p : ℕ × ℕ => ‖A ^ p.1 * B ^ p.2‖) := by
    simp only [norm_mul]
    refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr
      ⟨fun j => hBN.mul_left ‖A ^ j‖, ?_⟩
    exact (hAN.mul_right (∑' n : ℕ, ‖B ^ n‖)).congr (fun _ => tsum_mul_left.symm)
  let F (i : Fin 2) := E * E ^ i.val
  have hF : HasSum F (E + E ^ 2) := by
    convert hasSum_fintype F using 1
    rw [Fin.sum_univ_two]
    simp only [F, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, pow_two]
  have hW := hasSum_prod_mul hF hP (hasSum_fintype _).summable hPN
  convert hW using 1
  · funext u
    simp only [wedgeRate, decayExp_add, decayExp_nat_mul, F, E]
    ring
  · simp only [wedgeDensity, wedgeDenominator, E, div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Lower bound for the real part of a wedge rate. -/
private theorem wedgeRate_re_ge {c : ℝ} (hc : 0 ≤ c) {a d : ℂ}
    (ha : c ≤ a.re) (h₁ : c ≤ (a + d).re) (h₂ : c ≤ (a - d).re)
    (u : WedgeIndex) : c * (1 + (u.2.1 : ℝ) + (u.2.2 : ℝ)) ≤ (wedgeRate a d u).re := by
  simp only [wedgeRate, add_re]
  have hm (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = (n : ℝ) * z.re := by simp [mul_re]
  rw [hm, hm, hm]
  have h0 : 0 ≤ (u.1.val : ℝ) * a.re := mul_nonneg (Nat.cast_nonneg _) (hc.trans ha)
  have hu := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) u.2.1)
  have hv := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) u.2.2)
  linarith

/-- Continuity of the diagonal density on the positive axis. -/
private theorem continuousOn_diagonalDensity {a : ℂ} (ha : 0 < a.re) :
    ContinuousOn (diagonalDensity a) (Ioi 0) := by
  unfold diagonalDensity
  exact ContinuousOn.div (by unfold decayExp; fun_prop) (by unfold decayExp; fun_prop)
    (fun s hs => one_sub_decayExp_ne_zero ha hs)

/-- Continuity of the wedge density on the positive axis. -/
private theorem continuousOn_wedgeDensity {a d : ℂ} (h₁ : 0 < (a + d).re) (h₂ : 0 < (a - d).re) :
    ContinuousOn (wedgeDensity a d) (Ioi 0) := by
  unfold wedgeDensity wedgeDenominator
  exact ContinuousOn.div (by unfold decayExp; fun_prop) (by unfold decayExp; fun_prop)
    (fun s hs => mul_ne_zero (one_sub_decayExp_ne_zero h₁ hs) (one_sub_decayExp_ne_zero h₂ hs))

/-- Density of a lattice sector with half weight on each of its two boundary diagonals. -/
def sectorDensity (a d : ℂ) (s : ℝ) : ℂ :=
  2 * decayExp a s * Complex.cosh (d * s / 2) ^ 2 / wedgeDenominator a d s

/-- Double-angle identity for the square of the hyperbolic cosine. -/
private theorem four_mul_cosh_half_sq (u : ℂ) :
    4 * Complex.cosh (u / 2) ^ 2 = cexp u + cexp (-u) + 2 := by
  have h₁ : cexp (u / 2) ^ 2 = cexp u := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h₂ : cexp (-(u / 2)) ^ 2 = cexp (-u) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h₃ : cexp (u / 2) * cexp (-(u / 2)) = 1 := by rw [← Complex.exp_add]; simp
  rw [Complex.cosh]
  calc
    _ = cexp (u / 2) ^ 2 + cexp (-(u / 2)) ^ 2 +
        2 * (cexp (u / 2) * cexp (-(u / 2))) := by ring
    _ = _ := by rw [h₁, h₂, h₃, mul_one]

/-- Combine the decay factors for the sum and difference of two rates. -/
private theorem decayExp_add_mul_sub (a d : ℂ) (s : ℝ) :
    decayExp (a + d) s * decayExp (a - d) s = decayExp a s ^ 2 := by
  rw [← decayExp_add, show a + d + (a - d) = a + a by ring, decayExp_add, sq]

/-- Combine a wedge density with its diagonal contributions. -/
private theorem wedgeDensity_add_diagonals {a d : ℂ} (ha : 0 < (a + d).re) (hb : 0 < (a - d).re)
    {s : ℝ} (hs : 0 < s) :
    wedgeDensity a d s + diagonalDensity (a + d) s / 2 + diagonalDensity (a - d) s / 2 =
      sectorDensity a d s := by
  have hA := one_sub_decayExp_ne_zero ha hs
  have hB := one_sub_decayExp_ne_zero hb hs
  have hc : 2 * decayExp a s * Complex.cosh (d * s / 2) ^ 2 =
      decayExp a s + (decayExp (a + d) s + decayExp (a - d) s) / 2 := by
    rw [decayExp_add a d s, sub_eq_add_neg a d, decayExp_add a (-d) s]
    simp only [decayExp, neg_mul, neg_neg]
    linear_combination cexp (-(a * s)) / 2 * four_mul_cosh_half_sq (d * s)
  rw [sectorDensity, hc, wedgeDensity, diagonalDensity, diagonalDensity, wedgeDenominator,
    ← decayExp_add_mul_sub a d s]
  field_simp [hA, hB]
  ring

/-- Alternative expression for the product of geometric denominators. -/
private theorem wedgeDenominator_eq (a d : ℂ) (s : ℝ) :
    wedgeDenominator a d s =
      1 - 2 * decayExp a s * Complex.cosh (d * s) + decayExp (2 * a) s := by
  have hsum : decayExp (a + d) s + decayExp (a - d) s =
      2 * decayExp a s * Complex.cosh (d * s) := by
    rw [decayExp_add a d s, sub_eq_add_neg a d, decayExp_add a (-d) s, Complex.cosh]
    simp only [decayExp, neg_mul, neg_neg]
    ring
  calc
    _ = 1 - (decayExp (a + d) s + decayExp (a - d) s) +
        decayExp (a + d) s * decayExp (a - d) s := by unfold wedgeDenominator; ring
    _ = _ := by rw [hsum, decayExp_add_mul_sub, two_mul a, decayExp_add, sq]

/-- The factorized geometric density written in terms of a hyperbolic cosine. -/
theorem sectorDensity_formula (a d : ℂ) (s : ℝ) :
    sectorDensity a d s =
      2 * cexp (-(a * s)) * Complex.cosh (d * s / 2) ^ 2 /
        (1 - 2 * cexp (-(a * s)) * Complex.cosh (d * s) + cexp (-((2 * a) * s))) := by
  rw [sectorDensity, wedgeDenominator_eq]
  rfl

/-- Lower bound for the real part of a shifted wedge rate. -/
private theorem wedgeRate_re_sub_ge {a d : ℂ} {c r : ℝ} (hr : 0 ≤ r) (hrc : r < c)
    (ha : c ≤ a.re) (h₁ : c ≤ (a + d).re) (h₂ : c ≤ (a - d).re) (u : WedgeIndex) :
    (c - r) * (1 + (u.2.1 : ℝ) + (u.2.2 : ℝ)) ≤ (wedgeRate a d u).re - r := by
  have hc := hr.trans hrc.le
  have H := wedgeRate_re_ge hc ha h₁ h₂ u
  linarith [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) u.2.1),
    mul_nonneg hr (Nat.cast_nonneg (α := ℝ) u.2.2)]

/-- Lower bound for the real part of a shifted diagonal rate. -/
private theorem diagonalRate_re_sub_ge {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) : (a.re - r) * ((n : ℝ) + 1) ≤ (((n : ℂ) + 1) * a).re - r := by
  have he : (((n : ℂ) + 1) * a).re = ((n : ℝ) + 1) * a.re := by simp [mul_re]
  rw [he]
  linarith [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) n)]

/-- Lower bound for the real part of the sector Laplace exponent. -/
private theorem laplace_sector_re_lower {a d : ℂ} {c r : ℝ} (hr : 0 ≤ r) (hrc : r < c)
    (ha : c ≤ a.re) (h₁ : c ≤ (a + d).re) (h₂ : c ≤ (a - d).re)
    (u : WedgeIndex) : r < (wedgeRate a d u).re := by
  have H := wedgeRate_re_sub_ge hr hrc ha h₁ h₂ u
  have hpos : 0 < (c - r) * (1 + (u.2.1 : ℝ) + (u.2.2 : ℝ)) :=
    mul_pos (sub_pos.2 hrc) (by positivity)
  linarith

/-- Lower bound for the real part of the diagonal Laplace exponent. -/
private theorem laplace_diagonal_re_lower {a : ℂ} {r : ℝ} (hr : 0 ≤ r) (hra : r < a.re)
    (n : ℕ) : r < (((n : ℂ) + 1) * a).re := by
  have H := diagonalRate_re_sub_ge (a := a) hr n
  have hpos : 0 < (a.re - r) * ((n : ℝ) + 1) := mul_pos (sub_pos.2 hra) (by positivity)
  linarith

/-- Evaluate a diagonal sum by Laplace integration. -/
private theorem integral_of_laplace_diagonal {g : ℝ → ℂ} {C r : ℝ} (hr : 0 ≤ r)
    (hg : Continuous g) (hbound : ∀ s > 0, ‖g s‖ ≤ C * s ^ 3 * Real.exp (r * s))
    {a : ℂ} (ha : r < a.re) :
    IntegrableOn (fun s => diagonalDensity a s * g s) (Ioi 0) ∧
      HasSum (fun n : ℕ => ∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * a) s * g s)
        (∫ s in Ioi (0 : ℝ), diagonalDensity a s * g s) := by
  have hap := hr.trans_lt ha
  exact integrableOn_mul_and_hasSum_integral_laplace_series hg hbound (laplace_diagonal_re_lower
    hr ha)
    (summable_inverse_fourth_of_linear (sub_pos.2 ha) (diagonalRate_re_sub_ge (a := a) hr))
    (continuousOn_diagonalDensity hap) (fun _ hs => hasSum_diagonalDensity hap hs)

/-- Evaluate a wedge sum by Laplace integration. -/
private theorem integral_of_laplace_wedge {g : ℝ → ℂ} {C r c : ℝ} (hr : 0 ≤ r)
    (hg : Continuous g) (hbound : ∀ s > 0, ‖g s‖ ≤ C * s ^ 3 * Real.exp (r * s))
    {a d : ℂ} (hrc : r < c) (ha : c ≤ a.re) (h₁ : c ≤ (a + d).re) (h₂ : c ≤ (a - d).re) :
    IntegrableOn (fun s => wedgeDensity a d s * g s) (Ioi 0) ∧
      HasSum (fun u : WedgeIndex => ∫ s in Ioi (0 : ℝ), decayExp (wedgeRate a d u) s * g s)
        (∫ s in Ioi (0 : ℝ), wedgeDensity a d s * g s) := by
  have h₁p := hr.trans_lt (hrc.trans_le h₁)
  have h₂p := hr.trans_lt (hrc.trans_le h₂)
  exact integrableOn_mul_and_hasSum_integral_laplace_series hg hbound (laplace_sector_re_lower
    hr hrc ha h₁ h₂)
    (summable_inverse_fourth_on_wedge (sub_pos.2 hrc) (wedgeRate_re_sub_ge hr hrc ha h₁ h₂))
    (continuousOn_wedgeDensity h₁p h₂p) (fun _ hs => hasSum_wedgeDensity h₁p h₂p hs)

/-- Combine the wedge and diagonal Laplace integrals. -/
private theorem integral_of_laplace_sector {g : ℝ → ℂ} {C r c : ℝ} (hr : 0 ≤ r)
    (hg : Continuous g) (hbound : ∀ s > 0, ‖g s‖ ≤ C * s ^ 3 * Real.exp (r * s))
    {a d : ℂ} (hrc : r < c) (ha : c ≤ a.re) (h₁ : c ≤ (a + d).re) (h₂ : c ≤ (a - d).re) :
    IntegrableOn (fun s => sectorDensity a d s * g s) (Ioi 0) ∧
      (∑' u : WedgeIndex, ∫ s in Ioi (0 : ℝ), decayExp (wedgeRate a d u) s * g s) +
        (1 / 2) * (∑' n : ℕ, ∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * (a + d)) s * g s) +
        (1 / 2) * (∑' n : ℕ, ∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * (a - d)) s * g s) =
        ∫ s in Ioi (0 : ℝ), sectorDensity a d s * g s := by
  obtain ⟨hW, HW⟩ := integral_of_laplace_wedge hr hg hbound hrc ha h₁ h₂
  obtain ⟨hD₁, HD₁⟩ := integral_of_laplace_diagonal hr hg hbound (hrc.trans_le h₁)
  obtain ⟨hD₂, HD₂⟩ := integral_of_laplace_diagonal hr hg hbound (hrc.trans_le h₂)
  let W (s : ℝ) := wedgeDensity a d s * g s
  let D₁ (s : ℝ) := (1 / 2 : ℂ) * (diagonalDensity (a + d) s * g s)
  let D₂ (s : ℝ) := (1 / 2 : ℂ) * (diagonalDensity (a - d) s * g s)
  have hD₁' : IntegrableOn D₁ (Ioi 0) := hD₁.const_mul _
  have hD₂' : IntegrableOn D₂ (Ioi 0) := hD₂.const_mul _
  have hF (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : W s + D₁ s + D₂ s = sectorDensity a d s * g s := by
    have H := wedgeDensity_add_diagonals (hr.trans_lt (hrc.trans_le h₁))
      (hr.trans_lt (hrc.trans_le h₂)) hs
    dsimp only [W, D₁, D₂]
    linear_combination g s * H
  have hI : IntegrableOn (fun s => W s + D₁ s) (Ioi 0) := hW.add hD₁'
  refine ⟨(hI.add hD₂').congr_fun hF measurableSet_Ioi, ?_⟩
  rw [HW.tsum_eq, HD₁.tsum_eq, HD₂.tsum_eq, ← integral_const_mul, ← integral_const_mul]
  change ((∫ s in Ioi (0 : ℝ), W s) + (∫ s in Ioi (0 : ℝ), D₁ s)) +
    (∫ s in Ioi (0 : ℝ), D₂ s) = _
  rw [← integral_add hW hD₁', ← integral_add hI hD₂']
  exact setIntegral_congr_fun measurableSet_Ioi hF

/-- Integer coordinates in the lattice with generators `1` and `τ`. -/
@[expose]
def latticeCoordinate (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * τ

/-- Negating both indices negates the lattice coordinate. -/
private theorem latticeCoordinate_neg (τ : ℂ) (p : ℤ × ℤ) :
    latticeCoordinate τ (-p) = -latticeCoordinate τ p := by
  simp only [latticeCoordinate, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

/-- Lattice coordinate in horizontal wedge parameters. -/
private theorem latticeCoordinate_horizontal (τ : ℂ) (u : WedgeIndex) :
    latticeCoordinate τ (horizontalPoint u) = wedgeRate 1 τ u := by
  simp only [latticeCoordinate, horizontalPoint, wedgeRate]
  push_cast
  ring

/-- Lattice coordinate in vertical wedge parameters. -/
private theorem latticeCoordinate_vertical (τ : ℂ) (u : WedgeIndex) :
    -I * latticeCoordinate τ (verticalPoint u) = wedgeRate (-I * τ) (-I) u := by
  simp only [latticeCoordinate, verticalPoint, horizontalPoint, Prod.swap, wedgeRate]
  push_cast
  ring

/-- Lattice coordinate along the rising diagonal. -/
private theorem latticeCoordinate_plusDiagonal (τ : ℂ) (n : ℕ) :
    latticeCoordinate τ (plusDiagonal n) = ((n : ℂ) + 1) * (1 + τ) := by
  simp only [latticeCoordinate, plusDiagonal]
  push_cast
  ring

/-- Lattice coordinate along the descending diagonal. -/
private theorem latticeCoordinate_minusDiagonal (τ : ℂ) (n : ℕ) :
    latticeCoordinate τ (minusDiagonal n) = ((n : ℂ) + 1) * (1 - τ) := by
  simp only [latticeCoordinate, minusDiagonal]
  push_cast
  ring

/-- Real part after rotation by a negative right angle. -/
private theorem neg_I_mul_re (w : ℂ) : (-I * w).re = w.im := by simp [mul_re]

/-- Absolute real part after rotation by a negative right angle. -/
private theorem abs_neg_I_mul_re (w : ℂ) : |(-I * w).re| = |w.im| := by rw [neg_I_mul_re]

/-- Pair contributions from opposite lattice points in the integral. -/
private theorem tsum_pairs_integral {ι : Type*} {T : ι → ℂ} {g : ℝ → ℂ} {rate : ι → ℂ}
    {M : ℂ} (h : ∀ i, T i = M * ∫ s in Ioi (0 : ℝ), decayExp (rate i) s * g s) :
    (∑' i, T i) = M * ∑' i, ∫ s in Ioi (0 : ℝ), decayExp (rate i) s * g s := by
  simp_rw [h, tsum_mul_left]

/-- A summable lattice series with Laplace representations for opposite pairs
sums to the origin and the integrals over its two positive sectors. -/
theorem tsum_latticeCoordinate_eq_integrals {τ : ℂ} {F : ℂ → ℂ}
    (hF : Summable (fun p : ℤ × ℤ => F (latticeCoordinate τ p)))
    {g₁ g₂ : ℝ → ℂ} {C₁ C₂ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hre : r₁ + |τ.re| < 1) (him : r₂ < τ.im)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hb₁ : ∀ s > 0, ‖g₁ s‖ ≤ C₁ * s ^ 3 * Real.exp (r₁ * s))
    (hb₂ : ∀ s > 0, ‖g₂ s‖ ≤ C₂ * s ^ 3 * Real.exp (r₂ * s))
    {M₁ M₂ : ℂ}
    (hPair₁ : ∀ w : ℂ, r₁ < w.re → F w + F (-w) =
      M₁ * ∫ s in Ioi (0 : ℝ), cexp (-(w * s)) * g₁ s)
    (hPair₂ : ∀ w : ℂ, r₂ < w.im → F w + F (-w) =
      M₂ * ∫ s in Ioi (0 : ℝ), cexp (-((-I * w) * s)) * g₂ s) :
    IntegrableOn (fun s => sectorDensity 1 τ s * g₁ s) (Ioi 0) ∧
    IntegrableOn (fun s => sectorDensity (-I * τ) (-I) s * g₂ s) (Ioi 0) ∧
    (∑' p : ℤ × ℤ, F (latticeCoordinate τ p)) = F 0 +
      M₁ * (∫ s in Ioi (0 : ℝ), sectorDensity 1 τ s * g₁ s) +
      M₂ * (∫ s in Ioi (0 : ℝ), sectorDensity (-I * τ) (-I) s * g₂ s) := by
  let c := 1 - |τ.re|
  have hrc : r₁ < c := by unfold c; linarith
  have ha : c ≤ (1 : ℂ).re := by simp [c]
  have h₁ : c ≤ ((1 : ℂ) + τ).re := by simp only [c, add_re, one_re]; linarith [neg_le_abs τ.re]
  have h₂ : c ≤ ((1 : ℂ) - τ).re := by simp only [c, sub_re, one_re]; linarith [le_abs_self τ.re]
  have hv : τ.im = (-I * τ).re := (neg_I_mul_re τ).symm
  have hv₁ : τ.im = (-I * τ + -I).re := by simp
  have hv₂ : τ.im = (-I * τ - -I).re := by simp
  obtain ⟨hIH, IH⟩ := integral_of_laplace_sector hr₁ hg₁ hb₁ hrc ha h₁ h₂
  obtain ⟨hIV, IV⟩ := integral_of_laplace_sector hr₂ hg₂ hb₂ him hv.le hv₁.le hv₂.le
  refine ⟨hIH, hIV, ?_⟩
  have hW₁ (u : WedgeIndex) :
      F (latticeCoordinate τ (horizontalPoint u)) + F (latticeCoordinate τ (-horizontalPoint u)) =
        M₁ * ∫ s in Ioi (0 : ℝ), decayExp (wedgeRate 1 τ u) s * g₁ s := by
    rw [latticeCoordinate_neg, latticeCoordinate_horizontal]
    exact hPair₁ _ (laplace_sector_re_lower hr₁ hrc ha h₁ h₂ u)
  have hW₂ (u : WedgeIndex) :
      F (latticeCoordinate τ (verticalPoint u)) + F (latticeCoordinate τ (-verticalPoint u)) =
        M₂ * ∫ s in Ioi (0 : ℝ), decayExp (wedgeRate (-I * τ) (-I) u) s * g₂ s := by
    have H := laplace_sector_re_lower hr₂ him hv.le hv₁.le hv₂.le u
    rw [← latticeCoordinate_vertical, neg_I_mul_re] at H
    rw [latticeCoordinate_neg, hPair₂ _ H, latticeCoordinate_vertical]
    rfl
  have hp (n : ℕ) := latticeCoordinate_plusDiagonal τ n
  have hm (n : ℕ) := latticeCoordinate_minusDiagonal τ n
  have hp' (n : ℕ) :
      -I * (latticeCoordinate τ (plusDiagonal n)) = ((n : ℂ) + 1) * (-I * τ + -I) := by
    rw [hp]
    ring
  have hm' (n : ℕ) :
      -I * (-latticeCoordinate τ (minusDiagonal n)) = ((n : ℂ) + 1) * (-I * τ - -I) := by
    rw [hm]
    ring
  have hD₁ (n : ℕ) :
      F (latticeCoordinate τ (plusDiagonal n)) + F (latticeCoordinate τ (-plusDiagonal n)) =
        M₁ * (∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * (1 + τ)) s * g₁ s) / 2 +
          M₂ * (∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * (-I * τ + -I)) s * g₂ s) / 2 := by
    have h := laplace_diagonal_re_lower hr₁ (hrc.trans_le h₁) n
    have h' := laplace_diagonal_re_lower hr₂ (him.trans_eq hv₁) n
    rw [← hp] at h
    rw [← hp', neg_I_mul_re] at h'
    have hH := hPair₁ _ h
    have hV := hPair₂ _ h'
    rw [hp'] at hV
    rw [hp] at hH hV
    rw [latticeCoordinate_neg, hp]
    unfold decayExp
    linear_combination (1 / 2 : ℂ) * hH + (1 / 2 : ℂ) * hV
  have hD₂ (n : ℕ) :
      F (latticeCoordinate τ (minusDiagonal n)) + F (latticeCoordinate τ (-minusDiagonal n)) =
        M₁ * (∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * (1 - τ)) s * g₁ s) / 2 +
          M₂ * (∫ s in Ioi (0 : ℝ), decayExp (((n : ℂ) + 1) * (-I * τ - -I)) s * g₂ s) / 2 := by
    have h := laplace_diagonal_re_lower hr₁ (hrc.trans_le h₂) n
    have h' := laplace_diagonal_re_lower hr₂ (him.trans_eq hv₂) n
    rw [← hm] at h
    rw [← hm', neg_I_mul_re] at h'
    have hH := hPair₁ _ h
    have hV := hPair₂ _ h'
    rw [hm', neg_neg] at hV
    rw [hm] at hH hV
    rw [latticeCoordinate_neg, hm]
    unfold decayExp
    linear_combination (1 / 2 : ℂ) * hH + (1 / 2 : ℂ) * hV
  have hs₁ := (integral_of_laplace_diagonal hr₁ hg₁ hb₁ (hrc.trans_le h₁)).2
  have hs₂ := (integral_of_laplace_diagonal hr₁ hg₁ hb₁ (hrc.trans_le h₂)).2
  have hs₃ := (integral_of_laplace_diagonal hr₂ hg₂ hb₂ (him.trans_eq hv₁)).2
  have hs₄ := (integral_of_laplace_diagonal hr₂ hg₂ hb₂ (him.trans_eq hv₂)).2
  rw [tsum_tensor_sectors hF, tsum_pairs_integral hW₁, tsum_pairs_integral hW₂]
  rw [show latticeCoordinate τ 0 = 0 by simp [latticeCoordinate]]
  simp_rw [hD₁, hD₂]
  rw [Summable.tsum_add, Summable.tsum_add]
  · simp only [tsum_div_const, tsum_mul_left]
    linear_combination M₁ * IH + M₂ * IV
  all_goals
    apply Summable.div_const
    apply Summable.mul_left
    first | exact hs₁.summable | exact hs₂.summable | exact hs₃.summable | exact hs₄.summable

end DLMF.Weierstrass.IntegralRepresentation
