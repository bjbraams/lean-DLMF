/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.WignerSymbols.Basic.SpinMatrices
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJHahn
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The Clebsch–Gordan change of basis for normalized spin matrices

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
§5.4, (5.112)–(5.122). The rectangular coefficient matrix
identifies the product magnetic basis with the direct sum of every allowed spin.

## Main definitions

* `degree`: twice the coupled spin, with `k=0,…,min(N₁,N₂)`, Rao–Lakshminarayanan (5.112)–(5.122).
* `CoupledIndex`: the allowed total-spin blocks and their magnetic coordinates, Rao–Lakshminarayanan
  (5.112)–(5.122).
* `coefficientMatrix`: the Clebsch–Gordan change-of-basis matrix in decreasing magnetic order,
  Rao–Lakshminarayanan (5.112)–(5.122).

## Main results

* `card_coupledIndex`: the coupled spin blocks exhaust the dimension of the product,
  Rao–Lakshminarayanan (5.112)–(5.122).
* `coefficientMatrix_unitary`: orthogonality and completeness of all Clebsch–Gordan coefficients,
  Rao–Lakshminarayanan (5.112)–(5.122).
* `coefficientMatrix_intertwines_spinComponent`: the coefficient matrix intertwines total product
  angular momentum with each coupled spin block, Rao–Lakshminarayanan (5.112)–(5.122).
-/

public noncomputable section

open Complex Finset

namespace DLMF.WignerSymbols.SpinCoupling

/-- Twice the coupled spin, with `k=0,…,min(N₁,N₂)`,
Rao–Lakshminarayanan (5.112)–(5.122). -/
@[expose]
def degree (N₁ N₂ k : ℕ) : ℕ := N₁ + N₂ - 2 * k

/-- The allowed total-spin blocks and their magnetic coordinates,
Rao–Lakshminarayanan (5.112)–(5.122). -/
abbrev CoupledIndex (N₁ N₂ : ℕ) :=
  Σ k : Fin (min N₁ N₂ + 1), Fin (degree N₁ N₂ k.val + 1)

/-- The explicit allowed doubled-spin degree, Rao–Lakshminarayanan (5.112)–(5.122). -/
theorem degree_def (N₁ N₂ k : ℕ) : degree N₁ N₂ k = N₁ + N₂ - 2 * k := rfl

/-- The Clebsch–Gordan change-of-basis matrix in decreasing magnetic order,
Rao–Lakshminarayanan (5.112)–(5.122). -/
@[expose]
def coefficientMatrix (N₁ N₂ : ℕ) :
    Matrix (Fin (N₁ + 1) × Fin (N₂ + 1)) (CoupledIndex N₁ N₂) ℂ :=
  fun p q => (clebschGordan ((N₁ : ℚ) / 2) ((N₁ : ℚ) / 2 - p.1.val)
    ((N₂ : ℚ) / 2) ((N₂ : ℚ) / 2 - p.2.val)
    ((degree N₁ N₂ q.1.val : ℚ) / 2)
    ((degree N₁ N₂ q.1.val : ℚ) / 2 - q.2.val) : ℂ)

/-- The explicit Clebsch–Gordan entries in the product magnetic basis, Rao–Lakshminarayanan
(5.112)–(5.122). -/
theorem coefficientMatrix_def (N₁ N₂ : ℕ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) (q : CoupledIndex N₁ N₂) :
    coefficientMatrix N₁ N₂ p q =
      (clebschGordan ((N₁ : ℚ) / 2) ((N₁ : ℚ) / 2 - p.1.val)
        ((N₂ : ℚ) / 2) ((N₂ : ℚ) / 2 - p.2.val)
        ((degree N₁ N₂ q.1.val : ℚ) / 2)
        ((degree N₁ N₂ q.1.val : ℚ) / 2 - q.2.val) : ℂ) := rfl

/-- The coupled spin blocks exhaust the dimension of the product,
Rao–Lakshminarayanan (5.112)–(5.122). -/
theorem card_coupledIndex (N₁ N₂ : ℕ) :
    Fintype.card (CoupledIndex N₁ N₂) = (N₁ + 1) * (N₂ + 1) := by
  let M := min N₁ N₂
  change Fintype.card (Σ k : Fin (M + 1), Fin (degree N₁ N₂ k.val + 1)) = _
  simp only [Fintype.card_sigma, Fintype.card_fin]
  apply Nat.cast_injective (R := ℤ)
  have hd (k : Fin (M + 1)) :
      ((degree N₁ N₂ k.val + 1 : ℕ) : ℤ) = (N₁ : ℤ) + N₂ + 1 - 2 * (k.val : ℤ) := by
    have hk : k.val ≤ M := Nat.le_of_lt_succ k.isLt
    have h₁ : k.val ≤ N₁ := hk.trans (min_le_left _ _)
    have h₂ : k.val ≤ N₂ := hk.trans (min_le_right _ _)
    rw [degree_def, Nat.cast_add, Nat.cast_sub (show 2 * k.val ≤ N₁ + N₂ by omega)]
    push_cast
    ring
  simp only [Nat.cast_sum, hd, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (n : ℤ))]
  have hSum : 2 * (∑ k ∈ range (M + 1), (k : ℤ)) = ((M : ℤ) + 1) * M := by
    have h := Finset.sum_range_id_mul_two (M + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at h'
    linear_combination h'
  rw [hSum]
  push_cast
  rcases le_total N₁ N₂ with h | h
  · rw [show M = N₁ from min_eq_left h]
    ring
  · rw [show M = N₂ from min_eq_right h]
    ring

/-- Half of a natural number is an angular momentum. -/
private theorem isAngularMomentum_half (N : ℕ) : IsAngularMomentum ((N : ℚ) / 2) :=
  ⟨N, by ring⟩

/-- The descending magnetic basis enumerates the allowed projections. -/
private theorem isProjection_half_sub (N : ℕ) (i : Fin (N + 1)) :
    IsProjection ((N : ℚ) / 2) ((N : ℚ) / 2 - i.val) := by
  refine ⟨⟨i.val, by ring⟩, ⟨N - i.val, ?_⟩⟩
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  ring

/-- Each coupled degree gives an admissible angular momentum triad. -/
private theorem isTriad_half_degree (N₁ N₂ : ℕ) (k : Fin (min N₁ N₂ + 1)) :
    IsTriad ((N₁ : ℚ) / 2) ((N₂ : ℚ) / 2) ((degree N₁ N₂ k.val : ℚ) / 2) := by
  have hk : k.val ≤ min N₁ N₂ := Nat.le_of_lt_succ k.isLt
  have h₁ : k.val ≤ N₁ := hk.trans (min_le_left _ _)
  have h₂ : k.val ≤ N₂ := hk.trans (min_le_right _ _)
  have hd : (degree N₁ N₂ k.val : ℚ) = (N₁ : ℚ) + N₂ - 2 * (k.val : ℚ) := by
    rw [degree_def, Nat.cast_sub (show 2 * k.val ≤ N₁ + N₂ by omega)]
    push_cast
    rfl
  refine ⟨⟨k.val, ?_⟩, ⟨N₁ - k.val, ?_⟩, ⟨N₂ - k.val, ?_⟩⟩
  · rw [hd]; ring
  · rw [hd, Nat.cast_sub h₁]; ring
  · rw [hd, Nat.cast_sub h₂]; ring

/-- Reindex a sum over magnetic coordinates by its rational projections. -/
private theorem sum_half_sub_eq_projections (N : ℕ) (f : ℚ → ℝ) :
    ∑ i : Fin (N + 1), f ((N : ℚ) / 2 - i.val) = ∑ m ∈ projections ((N : ℚ) / 2), f m := by
  rw [← sum_projections_neg (isAngularMomentum_half N) f, projections_def,
    show (2 : ℚ) * ((N : ℚ) / 2) = N by ring]
  simp only [Int.floor_natCast, Int.toNat_natCast]
  rw [Finset.sum_image (fun a _ b _ hab => by exact_mod_cast add_left_cancel hab),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => f ((N : ℚ) / 2 - n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  ring

/-- The projection orthogonality of 3j symbols, with Clebsch–Gordan normalization. -/
private theorem clebschGordan_pairing {j₁ j₂ J M : ℚ} (ht : IsTriad j₁ j₂ J)
    (hM : IsProjection J M) (J' M' : ℚ) :
    ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂,
        clebschGordan j₁ m₁ j₂ m₂ J M * clebschGordan j₁ m₁ j₂ m₂ J' M' =
      if J = J' ∧ M = M' then 1 else 0 := by
  let B := ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂,
    wigner3j j₁ j₂ J m₁ m₂ (-M) * wigner3j j₁ j₂ J' m₁ m₂ (-M')
  let C := (signPow (j₁ - j₂ + M) * Real.sqrt (2 * (J : ℝ) + 1)) *
    (signPow (j₁ - j₂ + M') * Real.sqrt (2 * (J' : ℝ) + 1))
  have hB : (2 * (J : ℝ) + 1) * B = if J = J' ∧ M = M' then 1 else 0 := by
    simpa only [B, Finset.mul_sum, ← mul_assoc, neg_inj] using
      wigner3j_orthogonality_m ht (isProjection_neg_swap hM) J' (-M')
  have hJ : 0 ≤ J := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hM
    linarith [Nat.cast_nonneg (α := ℚ) a, Nat.cast_nonneg (α := ℚ) b]
  have hJ' : 0 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hp : 0 < 2 * (J : ℝ) + 1 := by linarith
  calc
    _ = C * B := by
      simp only [B, Finset.mul_sum, clebschGordan_def]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      unfold C
      ring
    _ = _ := by
      by_cases h : J = J' ∧ M = M'
      · rcases h with ⟨rfl, rfl⟩
        have hC : C = 2 * (J : ℝ) + 1 := by
          unfold C
          rw [show (signPow (j₁ - j₂ + M) * Real.sqrt (2 * (J : ℝ) + 1)) *
              (signPow (j₁ - j₂ + M) * Real.sqrt (2 * (J : ℝ) + 1)) =
              (signPow (j₁ - j₂ + M) * signPow (j₁ - j₂ + M)) *
                (Real.sqrt (2 * (J : ℝ) + 1)) ^ 2 by ring,
            signPow_sq, Real.sq_sqrt hp.le, one_mul]
        rwa [hC]
      · have hb : B = 0 := by
          rw [ite_eq_right h] at hB
          exact (mul_eq_zero.mp hB).resolve_left hp.ne'
        rw [hb, mul_zero, ite_eq_right h]

/-- The total spin and its magnetic projection determine the coupled index. -/
private theorem coupled_numbers_eq (N₁ N₂ : ℕ) (q r : CoupledIndex N₁ N₂) :
    let J (q : CoupledIndex N₁ N₂) : ℚ := (degree N₁ N₂ q.1.val : ℚ) / 2
    let M (q : CoupledIndex N₁ N₂) : ℚ := J q - q.2.val
    J q = J r ∧ M q = M r ↔ q = r := by
  dsimp only
  constructor
  · rcases q with ⟨k, a⟩
    rcases r with ⟨m, b⟩
    intro ⟨hJ, hM⟩
    have he : degree N₁ N₂ k.val = degree N₁ N₂ m.val := by
      change (degree N₁ N₂ k.val : ℚ) / 2 = (degree N₁ N₂ m.val : ℚ) / 2 at hJ
      exact_mod_cast (show (degree N₁ N₂ k.val : ℚ) = (degree N₁ N₂ m.val : ℚ) by linarith)
    have hk₁ : k.val ≤ N₁ := (Nat.le_of_lt_succ k.isLt).trans (min_le_left _ _)
    have hk₂ : k.val ≤ N₂ := (Nat.le_of_lt_succ k.isLt).trans (min_le_right _ _)
    have hm₁ : m.val ≤ N₁ := (Nat.le_of_lt_succ m.isLt).trans (min_le_left _ _)
    have hm₂ : m.val ≤ N₂ := (Nat.le_of_lt_succ m.isLt).trans (min_le_right _ _)
    have hkm : k = m := Fin.ext (by unfold degree at he; omega)
    subst m
    have hab : a = b := by
      apply Fin.ext
      change (degree N₁ N₂ k.val : ℚ) / 2 - (a.val : ℚ) =
        (degree N₁ N₂ k.val : ℚ) / 2 - (b.val : ℚ) at hM
      exact_mod_cast sub_right_inj.mp hM
    subst b
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- Orthogonality and completeness of all Clebsch–Gordan coefficients,
Rao–Lakshminarayanan (5.112)–(5.122). -/
theorem coefficientMatrix_unitary (N₁ N₂ : ℕ) :
    (coefficientMatrix N₁ N₂).conjTranspose * coefficientMatrix N₁ N₂ = 1 ∧
      coefficientMatrix N₁ N₂ * (coefficientMatrix N₁ N₂).conjTranspose = 1 := by
  have h : (coefficientMatrix N₁ N₂).conjTranspose * coefficientMatrix N₁ N₂ = 1 := by
    classical
    ext q r
    let J (q : CoupledIndex N₁ N₂) : ℚ := (degree N₁ N₂ q.1.val : ℚ) / 2
    let M (q : CoupledIndex N₁ N₂) : ℚ := J q - q.2.val
    let C (m₁ m₂ : ℚ) (q : CoupledIndex N₁ N₂) : ℝ :=
      clebschGordan ((N₁ : ℚ) / 2) m₁ ((N₂ : ℚ) / 2) m₂ (J q) (M q)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coefficientMatrix_def,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    rw [Fintype.sum_prod_type]
    change ((∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
      C ((N₁ : ℚ) / 2 - i.val) ((N₂ : ℚ) / 2 - j.val) q *
      C ((N₁ : ℚ) / 2 - i.val) ((N₂ : ℚ) / 2 - j.val) r : ℝ) : ℂ) = _
    have hr (m₁ : ℚ) := sum_half_sub_eq_projections N₂ (fun m₂ => C m₁ m₂ q * C m₁ m₂ r)
    simp_rw [hr]
    rw [sum_half_sub_eq_projections N₁ (fun m₁ =>
      ∑ m₂ ∈ projections ((N₂ : ℚ) / 2), C m₁ m₂ q * C m₁ m₂ r)]
    have hp := clebschGordan_pairing (isTriad_half_degree N₁ N₂ q.1)
      (isProjection_half_sub (degree N₁ N₂ q.1.val) q.2) (J r) (M r)
    change (∑ m₁ ∈ projections ((N₁ : ℚ) / 2), ∑ m₂ ∈ projections ((N₂ : ℚ) / 2),
      C m₁ m₂ q * C m₁ m₂ r) = (if J q = J r ∧ M q = M r then 1 else 0) at hp
    have hqr : J q = J r ∧ M q = M r ↔ q = r := coupled_numbers_eq N₁ N₂ q r
    rw [hp]
    by_cases he : q = r <;> simp [hqr, he]
  have hc : Fintype.card (CoupledIndex N₁ N₂) = Fintype.card (Fin (N₁ + 1) × Fin (N₂ + 1)) := by
    rw [card_coupledIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact ⟨h, (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp h⟩

/-- The reciprocal factorial on integers, extended by zero to negative integers. -/
private def invFactorial (n : ℤ) : ℝ := ratInvFactorial (n : ℚ)

/-- Reciprocal factorials vanish at negative indices. -/
private theorem invFactorial_of_neg {n : ℤ} (hn : n < 0) : invFactorial n = 0 :=
  ratInvFactorial_of_neg (by exact_mod_cast hn)

/-- Multiplication by the index lowers the reciprocal factorial. -/
private theorem mul_invFactorial (n : ℤ) : (n : ℝ) * invFactorial n = invFactorial (n - 1) := by
  by_cases hn : 0 < n
  · let d := (n - 1).toNat
    have hd : (d : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
    have he : n = ((d + 1 : ℕ) : ℤ) := by omega
    rw [he]
    have hsub : ((d + 1 : ℕ) : ℤ) - 1 = d := by omega
    rw [hsub]
    simp only [invFactorial, Int.cast_natCast, ratInvFactorial_natCast, Nat.factorial_succ]
    push_cast
    field_simp
  · by_cases he : n = 0
    · subst n
      rw [invFactorial_of_neg (by norm_num : (0 : ℤ) - 1 < 0), Int.cast_zero, zero_mul]
    · rw [invFactorial_of_neg (by omega : n < 0), invFactorial_of_neg (by omega : n - 1 < 0),
        mul_zero]

/-- The two reciprocal factorials in a single binomial factor. -/
private def factorialPair (A : ℕ) (p : ℤ) : ℝ := invFactorial p * invFactorial ((A : ℤ) - p)

/-- Successor relation for paired factorials. -/
private theorem mul_factorialPair_succ (A : ℕ) (p : ℤ) :
    ((p + 1 : ℤ) : ℝ) * factorialPair A (p + 1) =
      (((A : ℤ) - p : ℤ) : ℝ) * factorialPair A p := by
  unfold factorialPair
  rw [← mul_assoc, mul_invFactorial, Int.add_sub_cancel]
  rw [show (A : ℤ) - (p + 1) = (A : ℤ) - p - 1 by omega]
  linear_combination -invFactorial p * mul_invFactorial ((A : ℤ) - p)

/-- A summand of the finite Racah kernel in descending magnetic coordinates. -/
private def couplingTerm (A B k : ℕ) (p q : ℤ) (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ s * invFactorial (s : ℤ) * invFactorial ((k : ℤ) - s) *
    factorialPair A (p - s) * factorialPair B (q - k + s)

/-- The finite Racah kernel with its magnetic normalization factored out. -/
private def couplingKernel (A B k : ℕ) (p q : ℤ) : ℝ :=
  ∑ s ∈ range (k + 1), couplingTerm A B k p q s

/-- The raising relation for the finite Racah kernel. The cross terms telescope. -/
private theorem couplingKernel_raising (A B k : ℕ) (p q : ℤ) :
    ((p + 1 : ℤ) : ℝ) * couplingKernel A B k (p + 1) q +
      ((q + 1 : ℤ) : ℝ) * couplingKernel A B k p (q + 1) =
    ((((A : ℤ) + B + k - p - q) : ℤ) : ℝ) * couplingKernel A B k p q := by
  let E (s : ℕ) := (s : ℝ) * couplingTerm A B k (p + 1) q s
  have hShift (s : ℕ) : E (s + 1) =
      -(((k : ℤ) - s : ℤ) : ℝ) * couplingTerm A B k p (q + 1) s := by
    have h₁ : ((s + 1 : ℕ) : ℝ) * invFactorial ((s + 1 : ℕ) : ℤ) = invFactorial (s : ℤ) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add,
        Int.cast_one, add_sub_cancel_right] using
        mul_invFactorial ((s + 1 : ℕ) : ℤ)
    have h₂ := mul_invFactorial ((k : ℤ) - (s : ℤ))
    rw [show (k : ℤ) - s - 1 = (k : ℤ) - ((s + 1 : ℕ) : ℤ) by omega] at h₂
    simp only [E, couplingTerm, pow_succ, show p + 1 - ((s + 1 : ℕ) : ℤ) = p - s by omega,
      show q - (k : ℤ) + ((s + 1 : ℕ) : ℤ) = q + 1 - k + s by omega]
    let c := (-1 : ℝ) ^ s * factorialPair A (p - s) * factorialPair B (q + 1 - k + s)
    linear_combination -c * invFactorial ((k : ℤ) - ((s + 1 : ℕ) : ℤ)) * h₁ +
      c * invFactorial (s : ℤ) * h₂
  have hStep (s : ℕ) :
      ((p + 1 : ℤ) : ℝ) * couplingTerm A B k (p + 1) q s +
        ((q + 1 : ℤ) : ℝ) * couplingTerm A B k p (q + 1) s =
      ((((A : ℤ) + B + k - p - q) : ℤ) : ℝ) * couplingTerm A B k p q s + E s - E (s + 1) := by
    rw [hShift]
    simp only [E, couplingTerm, show p + 1 - (s : ℤ) = p - s + 1 by omega,
      show q + 1 - (k : ℤ) + s = q - k + s + 1 by omega]
    have h₁ := mul_factorialPair_succ A (p - s)
    have h₂ := mul_factorialPair_succ B (q - k + s)
    push_cast at h₁ h₂ ⊢
    let c := (-1 : ℝ) ^ s * invFactorial (s : ℤ) * invFactorial ((k : ℤ) - s)
    linear_combination c * factorialPair B (q - k + s) * h₁ +
      c * factorialPair A (p - s) * h₂
  have hEnds : E 0 = 0 ∧ E (k + 1) = 0 := by
    constructor
    · simp [E]
    · rw [hShift k, sub_self, Int.cast_zero, neg_zero, zero_mul]
  have hsum := Finset.sum_congr (s₁ := range (k + 1)) rfl (fun s _ => hStep s)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  have he : (∑ s ∈ range (k + 1), E s) - ∑ s ∈ range (k + 1), E (s + 1) = 0 := by
    rw [← sum_sub_distrib]
    rw [Finset.sum_range_sub', hEnds.1, hEnds.2, sub_zero]
  unfold couplingKernel
  linear_combination hsum + he


/-- Left boundary vanishing of the coupling kernel. -/
private theorem couplingKernel_zero_left (A B k : ℕ) (p q : ℤ) (hp : (A : ℤ) + k < p) :
    couplingKernel A B k p q = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  have hs' := Finset.mem_range.mp hs
  unfold couplingTerm factorialPair
  rw [invFactorial_of_neg (by omega : (A : ℤ) - (p - (s : ℤ)) < 0), mul_zero, mul_zero, zero_mul]

/-- Right boundary vanishing of the coupling kernel. -/
private theorem couplingKernel_zero_right (A B k : ℕ) (p q : ℤ) (hq : (B : ℤ) + k < q) :
    couplingKernel A B k p q = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  unfold couplingTerm factorialPair
  rw [invFactorial_of_neg (by omega : (B : ℤ) - (q - (k : ℤ) + (s : ℤ)) < 0), mul_zero, mul_zero]

/-- The coupling kernel vanishes below the required total degree. -/
private theorem couplingKernel_zero_of_small_sum (A B k : ℕ) (p q : ℤ) (hpq : p + q < k) :
    couplingKernel A B k p q = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  unfold couplingTerm factorialPair
  by_cases hs : p - (s : ℤ) < 0
  · rw [invFactorial_of_neg hs, zero_mul, mul_zero, zero_mul]
  · rw [invFactorial_of_neg (by omega : q - (k : ℤ) + (s : ℤ) < 0), zero_mul, mul_zero]

/-- Rational form of the coupled degree. -/
private theorem degree_cast_rat (N₁ N₂ : ℕ) (k : Fin (min N₁ N₂ + 1)) :
    (degree N₁ N₂ k.val : ℚ) = (N₁ : ℚ) + N₂ - 2 * (k.val : ℚ) := by
  have hk : k.val ≤ min N₁ N₂ := Nat.le_of_lt_succ k.isLt
  have h₁ : k.val ≤ N₁ := hk.trans (min_le_left _ _)
  have h₂ : k.val ≤ N₂ := hk.trans (min_le_right _ _)
  rw [degree_def, Nat.cast_sub (show 2 * k.val ≤ N₁ + N₂ by omega)]
  push_cast
  rfl

/-- The factorial normalization for a magnetic coordinate. -/
private def magneticFactor (N p : ℕ) : ℝ :=
  Real.sqrt ((p.factorial : ℝ) * ((N - p).factorial : ℝ))

/-- The part of the Clebsch–Gordan normalization that depends only on the spins. -/
private def couplingScale (N₁ N₂ k : ℕ) : ℝ :=
  Real.sqrt ((degree N₁ N₂ k : ℝ) + 1) *
    triangleDelta ((N₁ : ℚ) / 2) ((N₂ : ℚ) / 2) ((degree N₁ N₂ k : ℚ) / 2)

/-- Conversion between magnetic sums and integer coordinates. -/
private theorem half_magnetic_sums (N : ℕ) (p : Fin (N + 1)) :
    (N : ℚ) / 2 + ((N : ℚ) / 2 - p.val) = ((N - p.val : ℕ) : ℚ) ∧
      (N : ℚ) / 2 - ((N : ℚ) / 2 - p.val) = p.val := by
  rw [Nat.cast_sub (Nat.le_of_lt_succ p.isLt)]
  constructor <;> ring

/-- Racah’s formula separates into the kernel and its factorial normalizations. -/
private theorem coefficientMatrix_eq_kernel (N₁ N₂ : ℕ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) (q : CoupledIndex N₁ N₂)
    (h : p.1.val + p.2.val = q.1.val + q.2.val) :
    coefficientMatrix N₁ N₂ p q =
      ((couplingScale N₁ N₂ q.1.val * magneticFactor N₁ p.1.val * magneticFactor N₂ p.2.val *
        magneticFactor (degree N₁ N₂ q.1.val) q.2.val *
        couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
          (p.1.val : ℤ) (p.2.val : ℤ) : ℝ) : ℂ) := by
  let k := q.1.val
  let D := degree N₁ N₂ k
  let j₁ := (N₁ : ℚ) / 2
  let j₂ := (N₂ : ℚ) / 2
  let J := (D : ℚ) / 2
  let m₁ := j₁ - p.1.val
  let m₂ := j₂ - p.2.val
  let M := J - q.2.val
  have hJ : J = j₁ + j₂ - (k : ℚ) := by
    change (degree N₁ N₂ q.1.val : ℚ) / 2 = _
    rw [degree_cast_rat]
    dsimp only [j₁, j₂, k]
    ring
  have hh : (p.1.val : ℚ) + p.2.val = (k : ℚ) + q.2.val := by exact_mod_cast h
  have hM : m₁ + m₂ + (-M) = 0 := by
    dsimp only [m₁, m₂, M]
    linarith
  have ha : IsAdmissible3j j₁ j₂ J m₁ m₂ (-M) :=
    ⟨isTriad_half_degree N₁ N₂ q.1, isProjection_half_sub N₁ p.1, isProjection_half_sub N₂ p.2,
      isProjection_neg_swap (isProjection_half_sub D q.2), hM⟩
  have hk : k ≤ min N₁ N₂ := Nat.le_of_lt_succ q.1.isLt
  have hk₁ : k ≤ N₁ := hk.trans (min_le_left _ _)
  have hk₂ : k ≤ N₂ := hk.trans (min_le_right _ _)
  have hTerm (s : ℕ) : racahTerm3j j₁ j₂ J m₁ m₂ s =
      couplingTerm (N₁ - k) (N₂ - k) k (p.1.val : ℤ) (p.2.val : ℤ) s := by
    simp only [racahTerm3j_def, couplingTerm, factorialPair, invFactorial, Int.cast_natCast,
      Int.cast_sub, Int.cast_add, Nat.cast_sub hk₁, Nat.cast_sub hk₂, hJ, m₁, m₂, j₁, j₂]
    ring_nf
  have hK : j₁ + j₂ - J = (k : ℚ) := by linarith
  have hs : (∑ s ∈ range (⌊j₁ + j₂ - J⌋.toNat + 1), racahTerm3j j₁ j₂ J m₁ m₂ s) =
      couplingKernel (N₁ - k) (N₂ - k) k (p.1.val : ℤ) (p.2.val : ℤ) := by
    simp only [hK, Int.floor_natCast, Int.toNat_natCast, hTerm, couplingKernel]
  obtain ⟨h₁, h₂⟩ := half_magnetic_sums N₁ p.1
  obtain ⟨h₃, h₄⟩ := half_magnetic_sums N₂ p.2
  obtain ⟨h₅, h₆⟩ := half_magnetic_sums D q.2
  change j₁ + m₁ = _ at h₁
  change j₁ - m₁ = _ at h₂
  change j₂ + m₂ = _ at h₃
  change j₂ - m₂ = _ at h₄
  change J + M = _ at h₅
  change J - M = _ at h₆
  have hNorm : Real.sqrt (ratFactorial (j₁ + m₁) * ratFactorial (j₁ - m₁) *
      ratFactorial (j₂ + m₂) * ratFactorial (j₂ - m₂) * ratFactorial (J + (-M)) *
        ratFactorial (J - (-M))) = magneticFactor N₁ p.1.val * magneticFactor N₂ p.2.val *
          magneticFactor D q.2.val := by
    rw [h₁, h₂, h₃, h₄, ← sub_eq_add_neg, h₆, sub_neg_eq_add, h₅]
    simp only [ratFactorial_natCast, magneticFactor]
    rw [show (((N₁ - p.1.val).factorial : ℝ) * p.1.val.factorial *
        ((N₂ - p.2.val).factorial : ℝ) * p.2.val.factorial * q.2.val.factorial *
          ((D - q.2.val).factorial : ℝ)) =
        ((p.1.val.factorial : ℝ) * (N₁ - p.1.val).factorial) *
        ((p.2.val.factorial : ℝ) * (N₂ - p.2.val).factorial) *
        ((q.2.val.factorial : ℝ) * (D - q.2.val).factorial) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [coefficientMatrix_def]
  apply congrArg ofReal
  change clebschGordan j₁ m₁ j₂ m₂ J M = _
  rw [clebschGordan_def, wigner3j, ite_eq_left ha, hs, hNorm, sub_neg_eq_add]
  have hD : 2 * (J : ℝ) + 1 = (D : ℝ) + 1 := by
    dsimp only [J]
    push_cast
    ring
  rw [hD]
  unfold couplingScale
  linear_combination Real.sqrt ((D : ℝ) + 1) * triangleDelta j₁ j₂ J *
    magneticFactor N₁ p.1.val * magneticFactor N₂ p.2.val * magneticFactor D q.2.val *
    couplingKernel (N₁ - k) (N₂ - k) k (p.1.val : ℤ) (p.2.val : ℤ) * signPow_sq (j₁ - j₂ + M)


/-- The product and coupled magnetic numbers must agree for a nonzero entry. -/
private theorem coefficientMatrix_eq_zero_of_not_number (N₁ N₂ : ℕ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) (q : CoupledIndex N₁ N₂)
    (h : p.1.val + p.2.val ≠ q.1.val + q.2.val) : coefficientMatrix N₁ N₂ p q = 0 := by
  rw [coefficientMatrix_def, clebschGordan_def]
  rw [wigner3j_of_not (fun ha => ?_), mul_zero, ofReal_zero]
  apply h
  have he := ha.2.2.2.2
  rw [degree_cast_rat] at he
  have he' : (p.1.val : ℚ) + p.2.val = (q.1.val : ℚ) + q.2.val := by linarith
  exact_mod_cast he'

/-- Successor normalization for magnetic factors. -/
private theorem sqrt_mul_magneticFactor_succ (N p : ℕ) (hp : p < N) :
    Real.sqrt (((p : ℝ) + 1) * ((N : ℝ) - p)) * magneticFactor N (p + 1) =
      ((p : ℝ) + 1) * magneticFactor N p := by
  have hp0 : 0 ≤ (N : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp.le)
  have hf : (((N - p).factorial : ℕ) : ℝ) = ((N : ℝ) - p) * ((N - (p + 1)).factorial : ℝ) := by
    have he : N - p = N - (p + 1) + 1 := by omega
    have he' : ((N - (p + 1) + 1 : ℕ) : ℝ) = ((N : ℝ) - p) := by
      rw [← he, Nat.cast_sub hp.le]
    rw [he, Nat.factorial_succ, Nat.cast_mul, he']
  unfold magneticFactor
  calc
    _ = Real.sqrt ((((p : ℝ) + 1) ^ 2) * ((p.factorial : ℝ) * (N - p).factorial)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Reflection symmetry of magnetic factors. -/
private theorem magneticFactor_sub (N p : ℕ) (hp : p ≤ N) :
    magneticFactor N (N - p) = magneticFactor N p := by
  unfold magneticFactor
  rw [show N - (N - p) = p by omega, mul_comm]

/-- Predecessor normalization for magnetic factors. -/
private theorem sqrt_mul_magneticFactor_pred (N p : ℕ) (hp : 0 < p) (hN : p ≤ N) :
    Real.sqrt ((p : ℝ) * ((N : ℝ) + 1 - p)) * magneticFactor N (p - 1) =
      ((N : ℝ) + 1 - p) * magneticFactor N p := by
  have h := sqrt_mul_magneticFactor_succ N (N - p) (by omega)
  rw [show N - p + 1 = N - (p - 1) by omega,
    magneticFactor_sub N (p - 1) (by omega), magneticFactor_sub N p hN, Nat.cast_sub hN] at h
  rw [show ((N : ℝ) - p + 1) * ((N : ℝ) - ((N : ℝ) - p)) =
      (p : ℝ) * ((N : ℝ) + 1 - p) by ring,
    show (N : ℝ) - p + 1 = (N : ℝ) + 1 - p by ring] at h
  exact h

/-- Successor magnetic coordinate with a boundary convention. -/
private def magneticNext {N : ℕ} (p : Fin (N + 1)) (h : p.val < N) : Fin (N + 1) :=
  ⟨p.val + 1, by omega⟩

/-- Predecessor in coupled magnetic coordinates. -/
private def coupledPrev {N₁ N₂ : ℕ} (q : CoupledIndex N₁ N₂) (h : 0 < q.2.val) :
    CoupledIndex N₁ N₂ := ⟨q.1, ⟨q.2.val - 1, Nat.lt_of_le_of_lt (by omega) q.2.isLt⟩⟩

/-- Index pair for the product spin basis. -/
private abbrev ProductIndex (N₁ N₂ : ℕ) := Fin (N₁ + 1) × Fin (N₂ + 1)

/-- Spin action on the first tensor factor. -/
private def productSpinLeft {N₁ : ℕ} (N₂ : ℕ) (A : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℂ) :
    Matrix (ProductIndex N₁ N₂) (ProductIndex N₁ N₂) ℂ := Matrix.kronecker A 1

/-- Spin action on the second tensor factor. -/
private def productSpinRight {N₂ : ℕ} (N₁ : ℕ) (A : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℂ) :
    Matrix (ProductIndex N₁ N₂) (ProductIndex N₁ N₂) ℂ := Matrix.kronecker 1 A

/-- Entry formula for left raising against the coefficient matrix. -/
private theorem raising_left_apply (N₁ N₂ : ℕ) (p : Fin (N₁ + 1) × Fin (N₂ + 1))
    (q : CoupledIndex N₁ N₂) :
    (productSpinLeft N₂ (spinRaising N₁) * coefficientMatrix N₁ N₂) p q =
      if hp : p.1.val < N₁ then
        (Real.sqrt (((p.1.val : ℝ) + 1) * ((N₁ : ℝ) - p.1.val)) : ℂ) *
          coefficientMatrix N₁ N₂ (magneticNext p.1 hp, p.2) q else 0 := by
  classical
  rcases p with ⟨i, j⟩
  rw [Matrix.mul_apply]
  by_cases hi : i.val < N₁
  · rw [dite_eq_left hi, Finset.sum_eq_single (magneticNext i hi, j)]
    · simp [productSpinLeft, spinRaising_def, magneticNext]
    · rintro ⟨r, s⟩ _ hne
      by_cases hr : i.val + 1 = r.val
      · have hs : j ≠ s := fun hs => hne (Prod.ext (Fin.ext hr.symm) hs.symm)
        simp [productSpinLeft, spinRaising_def, hs]
      · simp [productSpinLeft, spinRaising_def, hr]
    · simp
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    rintro ⟨r, s⟩ _
    have hr : i.val + 1 ≠ r.val := by have := r.isLt; omega
    simp [productSpinLeft, spinRaising_def, hr]

/-- Entry formula for right raising against the coefficient matrix. -/
private theorem raising_right_apply (N₁ N₂ : ℕ) (p : Fin (N₁ + 1) × Fin (N₂ + 1))
    (q : CoupledIndex N₁ N₂) :
    (productSpinRight N₁ (spinRaising N₂) * coefficientMatrix N₁ N₂) p q =
      if hp : p.2.val < N₂ then
        (Real.sqrt (((p.2.val : ℝ) + 1) * ((N₂ : ℝ) - p.2.val)) : ℂ) *
          coefficientMatrix N₁ N₂ (p.1, magneticNext p.2 hp) q else 0 := by
  classical
  rcases p with ⟨i, j⟩
  rw [Matrix.mul_apply]
  by_cases hj : j.val < N₂
  · rw [dite_eq_left hj, Finset.sum_eq_single (i, magneticNext j hj)]
    · simp [productSpinRight, spinRaising_def, magneticNext]
    · rintro ⟨r, s⟩ _ hne
      by_cases hs : j.val + 1 = s.val
      · have hr : i ≠ r := fun hr => hne (Prod.ext hr.symm (Fin.ext hs.symm))
        simp [productSpinRight, spinRaising_def, hr]
      · simp [productSpinRight, spinRaising_def, hs]
    · simp
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    rintro ⟨r, s⟩ _
    have hs : j.val + 1 ≠ s.val := by have := s.isLt; omega
    simp [productSpinRight, spinRaising_def, hs]

/-- Entry formula for raising in the coupled basis. -/
private theorem raising_coupled_apply (N₁ N₂ : ℕ) (p : Fin (N₁ + 1) × Fin (N₂ + 1))
    (q : CoupledIndex N₁ N₂) :
    (coefficientMatrix N₁ N₂ * Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
      spinRaising (degree N₁ N₂ k.val))) p q =
      if hq : 0 < q.2.val then
        coefficientMatrix N₁ N₂ p (coupledPrev q hq) *
          (Real.sqrt ((q.2.val : ℝ) * ((degree N₁ N₂ q.1.val : ℝ) + 1 - q.2.val)) : ℂ)
      else 0 := by
  classical
  rcases q with ⟨k, m⟩
  rw [Matrix.mul_apply]
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm, Finset.sum_eq_single (coupledPrev ⟨k, m⟩ hm)]
    · have h : m.val - 1 + 1 = m.val := by omega
      simp [coupledPrev, Matrix.blockDiagonal'_apply_eq, spinRaising_def, h]
    · rintro ⟨l, n⟩ _ hne
      by_cases hl : l = k
      · subst l
        have hn : n.val + 1 ≠ m.val := by
          intro h
          apply hne
          have he : n = (coupledPrev ⟨k, m⟩ hm).2 := Fin.ext (by dsimp [coupledPrev]; omega)
          exact congrArg (Sigma.mk k) he
        simp [Matrix.blockDiagonal'_apply_eq, spinRaising_def, hn]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl]
    · simp
  · rw [dite_eq_right hm]
    apply Finset.sum_eq_zero
    rintro ⟨l, n⟩ _
    by_cases hl : l = k
    · subst l
      have hn : n.val + 1 ≠ m.val := by omega
      simp [Matrix.blockDiagonal'_apply_eq, spinRaising_def, hn]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl]

/-- The normalization common to all nonzero terms of the raising relation. -/
private def raisingScale (N₁ N₂ : ℕ) (p : ProductIndex N₁ N₂) (q : CoupledIndex N₁ N₂) : ℝ :=
  couplingScale N₁ N₂ q.1.val * magneticFactor N₁ p.1.val * magneticFactor N₂ p.2.val *
    magneticFactor (degree N₁ N₂ q.1.val) q.2.val

/-- Kernel evaluation of the left raising contribution. -/
private theorem raising_left_value (N₁ N₂ : ℕ) (p : ProductIndex N₁ N₂)
    (q : CoupledIndex N₁ N₂) (h : p.1.val + p.2.val + 1 = q.1.val + q.2.val) :
    (productSpinLeft N₂ (spinRaising N₁) * coefficientMatrix N₁ N₂) p q =
      ((raisingScale N₁ N₂ p q * (((p.1.val : ℝ) + 1) *
        couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
          ((p.1.val : ℤ) + 1) p.2.val) : ℝ) : ℂ) := by
  rw [raising_left_apply]
  by_cases hp : p.1.val < N₁
  · have hs : (magneticNext p.1 hp).val + p.2.val = q.1.val + q.2.val := by
      dsimp [magneticNext]
      omega
    rw [dite_eq_left hp, coefficientMatrix_eq_kernel N₁ N₂ _ q hs]
    simp only [magneticNext, Fin.val_mk, Nat.cast_add, Nat.cast_one, ← ofReal_mul]
    apply congrArg ofReal
    unfold raisingScale
    linear_combination couplingScale N₁ N₂ q.1.val * magneticFactor N₂ p.2.val *
      magneticFactor (degree N₁ N₂ q.1.val) q.2.val *
      couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val ((p.1.val : ℤ) + 1) p.2.val *
      sqrt_mul_magneticFactor_succ N₁ p.1.val hp
  · rw [dite_eq_right hp]
    have hk : q.1.val ≤ N₁ := (Nat.le_of_lt_succ q.1.isLt).trans (min_le_left _ _)
    have he := couplingKernel_zero_left (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
      ((p.1.val : ℤ) + 1) (p.2.val : ℤ) (by rw [Nat.cast_sub hk]; omega)
    rw [he, mul_zero, mul_zero, ofReal_zero]

/-- Kernel evaluation of the right raising contribution. -/
private theorem raising_right_value (N₁ N₂ : ℕ) (p : ProductIndex N₁ N₂)
    (q : CoupledIndex N₁ N₂) (h : p.1.val + p.2.val + 1 = q.1.val + q.2.val) :
    (productSpinRight N₁ (spinRaising N₂) * coefficientMatrix N₁ N₂) p q =
      ((raisingScale N₁ N₂ p q * (((p.2.val : ℝ) + 1) *
        couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
          p.1.val ((p.2.val : ℤ) + 1)) : ℝ) : ℂ) := by
  rw [raising_right_apply]
  by_cases hp : p.2.val < N₂
  · have hs : p.1.val + (magneticNext p.2 hp).val = q.1.val + q.2.val := by
      dsimp [magneticNext]
      omega
    rw [dite_eq_left hp, coefficientMatrix_eq_kernel N₁ N₂ _ q hs]
    simp only [magneticNext, Fin.val_mk, Nat.cast_add, Nat.cast_one, ← ofReal_mul]
    apply congrArg ofReal
    unfold raisingScale
    linear_combination couplingScale N₁ N₂ q.1.val * magneticFactor N₁ p.1.val *
      magneticFactor (degree N₁ N₂ q.1.val) q.2.val *
      couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val p.1.val ((p.2.val : ℤ) + 1) *
      sqrt_mul_magneticFactor_succ N₂ p.2.val hp
  · rw [dite_eq_right hp]
    have hk : q.1.val ≤ N₂ := (Nat.le_of_lt_succ q.1.isLt).trans (min_le_right _ _)
    have he := couplingKernel_zero_right (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
      (p.1.val : ℤ) ((p.2.val : ℤ) + 1) (by rw [Nat.cast_sub hk]; omega)
    rw [he, mul_zero, mul_zero, ofReal_zero]

/-- Kernel evaluation of the coupled raising contribution. -/
private theorem raising_coupled_value (N₁ N₂ : ℕ) (p : ProductIndex N₁ N₂)
    (q : CoupledIndex N₁ N₂) (h : p.1.val + p.2.val + 1 = q.1.val + q.2.val) :
    (coefficientMatrix N₁ N₂ * Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
      spinRaising (degree N₁ N₂ k.val))) p q =
      ((raisingScale N₁ N₂ p q * (((degree N₁ N₂ q.1.val : ℝ) + 1 - q.2.val) *
        couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val p.1.val p.2.val) : ℝ) : ℂ) := by
  rw [raising_coupled_apply]
  by_cases hq : 0 < q.2.val
  · have hs : p.1.val + p.2.val = (coupledPrev q hq).1.val + (coupledPrev q hq).2.val := by
      dsimp [coupledPrev]
      omega
    rw [dite_eq_left hq, coefficientMatrix_eq_kernel N₁ N₂ p _ hs, ← ofReal_mul]
    apply congrArg ofReal
    unfold raisingScale
    dsimp only [coupledPrev]
    linear_combination couplingScale N₁ N₂ q.1.val * magneticFactor N₁ p.1.val *
      magneticFactor N₂ p.2.val * couplingKernel (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
        p.1.val p.2.val * sqrt_mul_magneticFactor_pred (degree N₁ N₂ q.1.val) q.2.val hq
        (Nat.le_of_lt_succ q.2.isLt)
  · rw [dite_eq_right hq]
    have he := couplingKernel_zero_of_small_sum (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
      (p.1.val : ℤ) (p.2.val : ℤ) (by omega)
    rw [he, mul_zero, mul_zero, ofReal_zero]

/-- The finite Racah raising identity intertwines the product and coupled ladders. -/
private theorem spinRaising_intertwines (N₁ N₂ : ℕ) :
    (productSpinLeft N₂ (spinRaising N₁) + productSpinRight N₁ (spinRaising N₂)) *
      coefficientMatrix N₁ N₂ =
    coefficientMatrix N₁ N₂ * Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
      spinRaising (degree N₁ N₂ k.val)) := by
  ext p q
  rw [Matrix.add_mul, Matrix.add_apply]
  by_cases h : p.1.val + p.2.val + 1 = q.1.val + q.2.val
  · rw [raising_left_value _ _ _ _ h, raising_right_value _ _ _ _ h,
      raising_coupled_value _ _ _ _ h, ← ofReal_add]
    apply congrArg ofReal
    have hk₁ : q.1.val ≤ N₁ := (Nat.le_of_lt_succ q.1.isLt).trans (min_le_left _ _)
    have hk₂ : q.1.val ≤ N₂ := (Nat.le_of_lt_succ q.1.isLt).trans (min_le_right _ _)
    have hD : (degree N₁ N₂ q.1.val : ℝ) = (N₁ : ℝ) + N₂ - 2 * (q.1.val : ℝ) := by
      exact_mod_cast degree_cast_rat N₁ N₂ q.1
    have hR : (p.1.val : ℝ) + p.2.val + 1 = (q.1.val : ℝ) + q.2.val := by exact_mod_cast h
    have he : ((N₁ - q.1.val : ℕ) : ℝ) + ((N₂ - q.1.val : ℕ) : ℝ) + (q.1.val : ℝ) -
        (p.1.val : ℝ) - (p.2.val : ℝ) = (degree N₁ N₂ q.1.val : ℝ) + 1 - q.2.val := by
      rw [Nat.cast_sub hk₁, Nat.cast_sub hk₂, hD]
      linarith
    have hK := couplingKernel_raising (N₁ - q.1.val) (N₂ - q.1.val) q.1.val
      (p.1.val : ℤ) (p.2.val : ℤ)
    push_cast at hK
    rw [he] at hK
    linear_combination raisingScale N₁ N₂ p q * hK
  · rw [raising_left_apply, raising_right_apply, raising_coupled_apply]
    have h₁ : (if hp : p.1.val < N₁ then
        (Real.sqrt (((p.1.val : ℝ) + 1) * ((N₁ : ℝ) - p.1.val)) : ℂ) *
          coefficientMatrix N₁ N₂ (magneticNext p.1 hp, p.2) q else 0) = 0 := by
      split_ifs with hp
      · rw [coefficientMatrix_eq_zero_of_not_number]
        · exact mul_zero _
        · dsimp [magneticNext]; omega
      · rfl
    have h₂ : (if hp : p.2.val < N₂ then
        (Real.sqrt (((p.2.val : ℝ) + 1) * ((N₂ : ℝ) - p.2.val)) : ℂ) *
          coefficientMatrix N₁ N₂ (p.1, magneticNext p.2 hp) q else 0) = 0 := by
      split_ifs with hp
      · rw [coefficientMatrix_eq_zero_of_not_number]
        · exact mul_zero _
        · dsimp [magneticNext]; omega
      · rfl
    have h₃ : (if hq : 0 < q.2.val then
        coefficientMatrix N₁ N₂ p (coupledPrev q hq) *
          (Real.sqrt ((q.2.val : ℝ) * ((degree N₁ N₂ q.1.val : ℝ) + 1 - q.2.val)) : ℂ)
      else 0) = 0 := by
      split_ifs with hq
      · rw [coefficientMatrix_eq_zero_of_not_number]
        · exact zero_mul _
        · dsimp [coupledPrev]; omega
      · rfl
    rw [h₁, h₂, h₃, zero_add]


/-- Family of spin matrices indexed by twice the spin. -/
private abbrev SpinFamily := (N : ℕ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ

/-- Sum of the two product spin actions. -/
private def productSpin (N₁ N₂ : ℕ) (S : SpinFamily) :
    Matrix (ProductIndex N₁ N₂) (ProductIndex N₁ N₂) ℂ :=
  productSpinLeft N₂ (S N₁) + productSpinRight N₁ (S N₂)

/-- Spin action in the coupled basis. -/
private def coupledSpin (N₁ N₂ : ℕ) (S : SpinFamily) :
    Matrix (CoupledIndex N₁ N₂) (CoupledIndex N₁ N₂) ℂ :=
  Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) => S (degree N₁ N₂ k.val))

/-- The lowering relation follows from the adjoint of the raising relation. -/
private theorem spinLowering_intertwines (N₁ N₂ : ℕ) :
    productSpin N₁ N₂ spinLowering * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ * coupledSpin N₁ N₂ spinLowering := by
  let C := coefficientMatrix N₁ N₂
  let A := productSpin N₁ N₂ spinLowering
  let B := coupledSpin N₁ N₂ spinLowering
  have hLeft : (productSpinLeft N₂ (spinRaising N₁)).conjTranspose =
      productSpinLeft N₂ (spinLowering N₁) := by
    ext ⟨i, j⟩ ⟨r, s⟩
    by_cases h : j = s
    · subst s
      simp [productSpinLeft, Matrix.conjTranspose_apply, spinLowering_def]
    · simp [productSpinLeft, Matrix.conjTranspose_apply, spinLowering_def, h, Ne.symm h]
  have hRight : (productSpinRight N₁ (spinRaising N₂)).conjTranspose =
      productSpinRight N₁ (spinLowering N₂) := by
    ext ⟨i, j⟩ ⟨r, s⟩
    by_cases h : i = r
    · subst r
      simp [productSpinRight, Matrix.conjTranspose_apply, spinLowering_def]
    · simp [productSpinRight, Matrix.conjTranspose_apply, spinLowering_def, h, Ne.symm h]
  have h := congrArg Matrix.conjTranspose (spinRaising_intertwines N₁ N₂)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, hLeft, hRight,
    Matrix.blockDiagonal'_conjTranspose, ← spinLowering_def] at h
  change C.conjTranspose * A = B * C.conjTranspose at h
  obtain ⟨hl, hr⟩ := coefficientMatrix_unitary N₁ N₂
  change C.conjTranspose * C = 1 at hl
  change C * C.conjTranspose = 1 at hr
  change A * C = C * B
  calc
    A * C = ((C * C.conjTranspose) * A) * C := by rw [hr, Matrix.one_mul]
    _ = (C * (C.conjTranspose * A)) * C := by rw [Matrix.mul_assoc C C.conjTranspose A]
    _ = (C * (B * C.conjTranspose)) * C := by rw [h]
    _ = C * B := by
      rw [← Matrix.mul_assoc C B C.conjTranspose, Matrix.mul_assoc, hl, Matrix.mul_one]

/-- The diagonal component follows from magnetic selection. -/
private theorem spinZ_intertwines (N₁ N₂ : ℕ) :
    productSpin N₁ N₂ spinZ * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ * coupledSpin N₁ N₂ spinZ := by
  classical
  let zm (p : ProductIndex N₁ N₂) : ℂ :=
    ((N₁ : ℂ) / 2 - p.1.val) + ((N₂ : ℂ) / 2 - p.2.val)
  let zc (q : CoupledIndex N₁ N₂) : ℂ := (degree N₁ N₂ q.1.val : ℂ) / 2 - q.2.val
  have hA : productSpin N₁ N₂ spinZ = Matrix.diagonal zm := by
    ext ⟨i, j⟩ ⟨r, s⟩
    by_cases h₁ : i = r <;> by_cases h₂ : j = s <;>
      simp [productSpin, productSpinLeft, productSpinRight, spinZ_def, zm, h₁, h₂]
  have hB : coupledSpin N₁ N₂ spinZ = Matrix.diagonal zc := by
    ext ⟨k, i⟩ ⟨l, j⟩
    by_cases hk : k = l
    · subst l
      by_cases hj : i = j <;>
        simp [coupledSpin, spinZ_def, zc, Matrix.blockDiagonal'_apply_eq, hj]
    · have hne : (⟨k, i⟩ : CoupledIndex N₁ N₂) ≠ ⟨l, j⟩ :=
        fun he => hk (congrArg Sigma.fst he)
      simp [coupledSpin, Matrix.blockDiagonal'_apply_ne _ _ _ hk, hne]
  rw [hA, hB]
  ext p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : p.1.val + p.2.val = q.1.val + q.2.val
  · have h' : (p.1.val : ℚ) + p.2.val = (q.1.val : ℚ) + q.2.val := by exact_mod_cast h
    have he : (((N₁ : ℚ) / 2 - p.1.val) + ((N₂ : ℚ) / 2 - p.2.val)) =
        (degree N₁ N₂ q.1.val : ℚ) / 2 - q.2.val := by
      rw [degree_cast_rat]
      linarith
    have he' : zm p = zc q := by
      have hc := congrArg (fun r : ℚ => (r : ℂ)) he
      push_cast at hc
      exact hc
    rw [he', mul_comm]
  · rw [coefficientMatrix_eq_zero_of_not_number _ _ _ _ h, mul_zero, zero_mul]

/-- The product action respects linear combinations. -/
private theorem productSpin_linear (N₁ N₂ : ℕ) (A B : SpinFamily) (c d : ℂ) :
    productSpin N₁ N₂ (fun n => c • A n + d • B n) =
      c • productSpin N₁ N₂ A + d • productSpin N₁ N₂ B := by
  ext ⟨i, j⟩ ⟨r, s⟩
  simp [productSpin, productSpinLeft, productSpinRight, smul_eq_mul]
  ring

/-- The coupled action respects linear combinations. -/
private theorem coupledSpin_linear (N₁ N₂ : ℕ) (A B : SpinFamily) (c d : ℂ) :
    coupledSpin N₁ N₂ (fun n => c • A n + d • B n) =
      c • coupledSpin N₁ N₂ A + d • coupledSpin N₁ N₂ B := by
  change Matrix.blockDiagonal' ((c • fun k : Fin (min N₁ N₂ + 1) => A (degree N₁ N₂ k.val)) +
    (d • fun k : Fin (min N₁ N₂ + 1) => B (degree N₁ N₂ k.val))) = _
  rw [Matrix.blockDiagonal'_add, Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_smul]
  rfl

/-- Intertwining passes to linear combinations of spin actions. -/
private theorem spin_linear_intertwines (N₁ N₂ : ℕ) (c d : ℂ) :
    productSpin N₁ N₂ (fun n => c • spinRaising n + d • spinLowering n) * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ *
        coupledSpin N₁ N₂ (fun n => c • spinRaising n + d • spinLowering n) := by
  have hR : productSpin N₁ N₂ spinRaising * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ * coupledSpin N₁ N₂ spinRaising := spinRaising_intertwines N₁ N₂
  rw [productSpin_linear, coupledSpin_linear, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hR, spinLowering_intertwines]

/-- The coefficient matrix intertwines total product angular momentum with each coupled
spin block, Rao–Lakshminarayanan (5.112)–(5.122).
Together with unitarity this is the normalized direct-sum decomposition. -/
theorem coefficientMatrix_intertwines_spinComponent (N₁ N₂ : ℕ) (a : Fin 3) :
    (Matrix.kronecker (spinComponent N₁ a) 1 +
      Matrix.kronecker 1 (spinComponent N₂ a)) * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ *
        Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
          spinComponent (degree N₁ N₂ k.val) a) := by
  change productSpin N₁ N₂ (fun n => spinComponent n a) * coefficientMatrix N₁ N₂ =
    coefficientMatrix N₁ N₂ * coupledSpin N₁ N₂ (fun n => spinComponent n a)
  fin_cases a
  · change productSpin N₁ N₂ spinX * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ * coupledSpin N₁ N₂ spinX
    have h : spinX = fun n => (2 : ℂ)⁻¹ • spinRaising n + (2 : ℂ)⁻¹ • spinLowering n := by
      funext n
      rw [spinX_def, smul_add]
    rw [h, spin_linear_intertwines]
  · change productSpin N₁ N₂ spinY * coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ * coupledSpin N₁ N₂ spinY
    have h : spinY = fun n => (-(I / 2)) • spinRaising n + (I / 2) • spinLowering n := by
      funext n
      simp [spinY_def, sub_eq_add_neg, neg_smul]
    rw [h, spin_linear_intertwines]
  · exact spinZ_intertwines N₁ N₂

end DLMF.WignerSymbols.SpinCoupling
