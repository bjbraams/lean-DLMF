/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Discriminants of classical orthogonal polynomials

The discriminants of the Jacobi, Laguerre and Hermite polynomials (DLMF 18.16.19–18.16.21),
in terms of the root lists of the polynomials (`rootDiscriminant`, DLMF 18.2.20).

## Main definitions

* `laguerrePolynomial`, `hermitePolynomial`: the Laguerre and Hermite polynomials as elements of
`ℂ[X]`.
* `laguerreRootProd`, `hermiteRootProd`: the products of `L_m^{(α)}` (resp. `H_m`) over the
  zeros of `L_{m+1}^{(α)}` (resp. `H_{m+1}`).

## Main results

* `jacobi_discriminant`: the Jacobi discriminant (DLMF 18.16.19), from the AAR form.
* `laguerrePolynomialL_discriminant`: the Laguerre discriminant (DLMF 18.16.20).
* `hermitePolynomialH_discriminant`: the Hermite discriminant (DLMF 18.16.21).
* `laguerrePolynomial_eq_nodal`, `hermitePolynomial_eq_nodal`: `L_n^{(α)}` and `H_n` as leading
coefficient times the
  product over their real zeros.

## Implementation notes

The Laguerre and Hermite discriminants follow Stieltjes: the three-term recurrence evaluated
at the zeros gives a recursion for the root products `laguerreRootProd` and
`hermiteRootProd`, which have closed forms.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-! ### Helpers for the discriminant formulas -/

/-- For real `c`, the real part of `(c)_n` is `∏_{k<n} (c + k)`. -/
theorem re_pochhammer_ofReal (c : ℝ) (n : ℕ) :
    (pochhammer (c : ℂ) n).re = ∏ k ∈ Finset.range n, (c + k) := by
  have h := pochhammer_mul_pow (c : ℂ) 1 n
  simp only [one_pow, mul_one] at h
  rw [h]
  have : (∏ k ∈ Finset.range n, ((c : ℂ) + k)) = ((∏ k ∈ Finset.range n, (c + k) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- `∏_{j=1}^n f(j) = ∏_{k<n} f(k+1)`. -/
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, f j = ∏ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- The per-factor identity converting the AAR form of the Jacobi discriminant into the DLMF
form. -/
theorem jacobiDisc_factor {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {m k : ℕ} (hk : k ≤ m) :
    ((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 2) *
        (((k + 1 : ℕ) : ℝ) + α) ^ (k + 1 - 1) * (((k + 1 : ℕ) : ℝ) + β) ^ (k + 1 - 1) *
        (((m + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + α + β) ^ (m + 1 - (k + 1)) =
      ((((m + 1 : ℕ) : ℝ) + α + β + 1 + k) ^ (2 * m) / ((k : ℝ) + 1) ^ (2 * m)) *
        (((k : ℝ) + 1) ^ (k + 1) * ((k : ℝ) + 1 + α) ^ k * ((k : ℝ) + 1 + β) ^ k /
          (((m + 1 : ℕ) : ℝ) + k + 1 + α + β) ^ (m + 1 + k - 1)) := by
  have hB : ((k : ℝ) + 1) ≠ 0 := by positivity
  set a : ℝ := ((m + 1 : ℕ) : ℝ) + α + β + 1 + k with ha
  have ha0 : a ≠ 0 := by
    have : (0 : ℝ) < a := by rw [ha]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact this.ne'
  have h1 : ((m + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + α + β = a := by rw [ha]; push_cast; ring
  have h2 : ((m + 1 : ℕ) : ℝ) + k + 1 + α + β = a := by rw [ha]; ring
  have hz : ((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 2) =
      ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1) ^ (2 * m) := by
    rw [show (((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 2) =
      ((k + 1 : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) by push_cast; ring]
    rw [zpow_sub₀ (by push_cast; exact hB), zpow_natCast, zpow_natCast]
    push_cast; ring
  rw [hz, h1, h2, show m + 1 - (k + 1) = m - k by omega, show m + 1 + k - 1 = m + k by omega,
    show k + 1 - 1 = k by omega, show 2 * m = (m + k) + (m - k) by omega, pow_add a]
  push_cast
  field_simp

/-- The discriminant of the Jacobi polynomial, for `α, β > -1` and `n > 0`, in terms of a complete
list of its distinct zeros (DLMF 18.16.19): `rootDiscriminant ((pochhammer (n + α + β + 1) n).re
/ (2 ^ n * n.factorial)) x = (2 : ℝ)⁻¹ ^ (n * (n - 1)) * ∏ j ∈ Finset.Icc 1 n, (j : ℝ) ^ ((j :
ℤ) - 2 * n + 2) * (j + α) ^ (j - 1) * (j + β) ^ (j - 1) * (n + j + α + β) ^ (n - j)`. -/
@[dlmf 18.16.E19]
theorem jacobi_discriminant {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hinj : Function.Injective x) (hroot : ∀ i, jacobiPolynomialP α β n (x i) = 0) :
    rootDiscriminant ((pochhammer (n + α + β + 1) n).re / (2 ^ n * n.factorial)) x =
      (2 : ℝ)⁻¹ ^ (n * (n - 1)) * ∏ j ∈ Finset.Icc 1 n,
        (j : ℝ) ^ ((j : ℤ) - 2 * n + 2) * (j + α) ^ (j - 1) * (j + β) ^ (j - 1) *
          (n + j + α + β) ^ (n - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hD := jacobiPolynomialP_prod_sq_sub (n := m + 1) (Nat.succ_ne_zero m) hα hβ x hroot hinj
  have hL : (Finset.univ.prod fun i : Fin (m + 1) => Finset.univ.prod fun j : Fin (m + 1) =>
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ (2 : ℕ) else (1 : ℂ)) =
      ((∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
        if i.val < j.val then (x i - x j) ^ 2 else (1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hL] at hD
  have hDR : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then (x i - x j) ^ 2 else (1 : ℝ)) =
      (2 : ℝ) ^ ((m + 1) * (m + 1 - 1)) * ∏ j : Fin (m + 1), ((j : ℝ) + 1) ^ (j.val + 1) *
        ((j : ℝ) + 1 + α) ^ j.val * ((j : ℝ) + 1 + β) ^ j.val /
          (((m + 1 : ℕ) : ℝ) + j + 1 + α + β) ^ (m + 1 + j.val - 1) := by
    exact_mod_cast hD
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => ((k : ℝ) + 1) ^ (k + 1) *
    ((k : ℝ) + 1 + α) ^ k * ((k : ℝ) + 1 + β) ^ k /
      (((m + 1 : ℕ) : ℝ) + k + 1 + α + β) ^ (m + 1 + k - 1)) (m + 1)] at hDR
  have hc : (((m + 1 : ℕ) : ℂ) + α + β + 1) = ((((m + 1 : ℕ) : ℝ) + α + β + 1 : ℝ) : ℂ) := by
    push_cast; ring
  unfold rootDiscriminant
  simp only [Fin.lt_def]
  rw [hDR, hc, re_pochhammer_ofReal, prod_Icc_one_eq_prod_range,
    show (2 * ((m + 1 : ℕ) : ℤ) - 2) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    ← Finset.prod_range_add_one_eq_factorial]
  rw [Finset.prod_congr rfl fun k hk => jacobiDisc_factor hα hβ
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow, Nat.succ_eq_add_one]
  push_cast

  have h2 : (2 : ℝ)⁻¹ ^ ((m + 1) * m) = 2 ^ ((m + 1) * m) / (2 ^ (m + 1)) ^ (2 * m) := by
    rw [← pow_mul, inv_pow, show (m + 1) * (2 * m) = (m + 1) * m + (m + 1) * m by ring, pow_add]
    field_simp
  rw [h2]
  ring_nf
  simp only [one_div]
  ring

/-! ### The discriminant of a Laguerre polynomial

Schur's route as for Jacobi: `laguerreRootProd m = ∏ L_m(y)` over the zeros of `L_{m+1}` satisfies a
first-order recursion from the three-term recurrence, and `x L_{m+1}'(x) = -(m+α+1) L_m(x)` at
the zeros, with `L_{m+1}(0) = (α+1)_{m+1}/(m+1)!`, expresses the discriminant through
`laguerreRootProd`. -/

namespace LaguerreDiscriminant

open Polynomial Finset JacobiDiscriminant DLMF.Confluent

/-- Coefficient of `x^j` in `L_n^{(a)}`. -/
@[expose]
def laguerreCoefficient (a : ℂ) (n j : ℕ) : ℂ := pochhammer (a + 1) n / n ! *
    kummerMCoeff (-(n : ℂ)) (a + 1) j

/-- `laguerreCoefficient` unfolds to its defining formula. -/
theorem laguerreCoefficient_def (a : ℂ) (n j : ℕ) :
    laguerreCoefficient a n j =
      pochhammer (a + 1) n / n ! * kummerMCoeff (-(n : ℂ)) (a + 1) j := rfl

/-- The Laguerre polynomial as an element of `ℂ[X]`. -/
@[expose]
def laguerrePolynomial (a : ℂ) (n : ℕ) : ℂ[X] := ∑ j ∈ range (n + 1),
    C (laguerreCoefficient a n j) * X ^ j

/-- `laguerrePolynomial` unfolds to its defining formula. -/
theorem laguerrePolynomial_def (a : ℂ) (n : ℕ) :
    laguerrePolynomial a n = ∑ j ∈ range (n + 1), C (laguerreCoefficient a n j) * X ^ j := rfl

/-- The leading coefficient `(-1)^n / n!`. -/
@[expose]
def laguerreLeadingCoeff (n : ℕ) : ℂ := (-1) ^ n / n !

/-- `laguerreLeadingCoeff` unfolds to its defining formula. -/
theorem laguerreLeadingCoeff_def (n : ℕ) :
    laguerreLeadingCoeff n = (-1) ^ n / n ! := rfl

/-- `laguerrePolynomial a n` evaluates to `L_n^{(a)}`. -/
theorem eval_laguerrePolynomial (a : ℂ) (n : ℕ) (x : ℂ) : (laguerrePolynomial a n).eval x =
    laguerrePolynomialL a n x := by
  rw [laguerrePolynomialL_eq_sum_coeff]
  simp [laguerrePolynomial, eval_finsetSum, laguerreCoefficient]

/-- The coefficients of `laguerrePolynomial a n`. -/
theorem coeff_laguerrePolynomial (a : ℂ) (n k : ℕ) :
    (laguerrePolynomial a n).coeff k = if k < n + 1 then laguerreCoefficient a n k else 0 := by
  simp only [laguerrePolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

variable {α : ℝ}

/-- For `α > -1`, `(α+1)_n ≠ 0`. -/
theorem pochhammer_ne_zero' (hα : -1 < α) (n : ℕ) : pochhammer ((α : ℂ) + 1) n ≠ 0 :=
  pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) _

/-- The leading coefficient of `L_n^{(α)}` is `(-1)ⁿ/n!`. -/
theorem laguerreCoefficient_self (hα : -1 < α) (n : ℕ) : laguerreCoefficient α n n =
    laguerreLeadingCoeff n := by
  have hp := pochhammer_ne_zero' hα n
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [laguerreCoefficient, kummerMCoeff, pochhammer_neg_coe_nat, Nat.descFactorial_self,
      laguerreLeadingCoeff]
  field_simp

/-- `(-1)ⁿ/n! ≠ 0`. -/
theorem laguerreLeadingCoeff_ne_zero (n : ℕ) : laguerreLeadingCoeff n ≠ 0 := by
  unfold laguerreLeadingCoeff
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)

/-- For `α > -1`, `laguerrePolynomial α n` has degree `n`. -/
theorem natDegree_laguerrePolynomial (hα : -1 < α) (n : ℕ) : (laguerrePolynomial α n).natDegree =
    n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_laguerrePolynomial]
    split_ifs with h
    · omega
    · rfl
  · rw [coeff_laguerrePolynomial]
    split_ifs with h
    · rw [laguerreCoefficient_self hα]; exact laguerreLeadingCoeff_ne_zero n
    · omega

/-- For `α > -1`, the leading coefficient of `laguerrePolynomial α n` is `(-1)ⁿ/n!`. -/
theorem leadingCoeff_laguerrePolynomial (hα : -1 <
    α) (n : ℕ) : (laguerrePolynomial α n).leadingCoeff =
    laguerreLeadingCoeff n := by
  rw [leadingCoeff, natDegree_laguerrePolynomial hα, coeff_laguerrePolynomial]
  split_ifs with h
  · exact laguerreCoefficient_self hα n
  · omega

/-- For `α > -1`, `laguerrePolynomial α n ≠ 0`. -/
theorem laguerrePolynomial_ne_zero (hα : -1 < α) (n : ℕ) : laguerrePolynomial α n ≠ 0 := by
  intro h
  have := leadingCoeff_laguerrePolynomial hα n
  rw [h, leadingCoeff_zero] at this
  exact laguerreLeadingCoeff_ne_zero n this.symm

/-- If `x` lists `n` distinct real zeros of `L_n^{(α)}`, they are all its complex roots. -/
theorem roots_laguerrePolynomial_eq (hα : -1 < α) {n : ℕ} (x : Fin n → ℝ)
    (hroot : ∀ i, laguerrePolynomialL α n (x i) = 0) (hinj : Function.Injective x) :
    (laguerrePolynomial α n).roots = (univ.val.map fun i => (x i : ℂ)) := by
  have hne := laguerrePolynomial_ne_zero hα n
  have hnd : (univ.val.map fun i => (x i : ℂ)).Nodup :=
    Multiset.Nodup.map (fun i j h => hinj (by exact_mod_cast h)) univ.nodup
  have hle : (univ.val.map fun i => (x i : ℂ)) ≤ (laguerrePolynomial α n).roots := by
    rw [Multiset.le_iff_subset hnd]
    intro y hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hy
    rw [mem_roots hne, IsRoot, eval_laguerrePolynomial]
    exact hroot i
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_laguerrePolynomial hα, Multiset.card_map,
    card_val, card_univ, Fintype.card_fin]

/-- `L_n^{(α)} = (-1)ⁿ/n! ∏ (X - xᵢ)` over its `n` distinct real zeros. -/
theorem laguerrePolynomial_eq_nodal (hα : -1 < α) {n : ℕ} (x : Fin n → ℝ)
    (hroot : ∀ i, laguerrePolynomialL α n (x i) = 0) (hinj : Function.Injective x) :
    laguerrePolynomial α n = C (laguerreLeadingCoeff n) * Lagrange.nodal univ fun i => (x i : ℂ) :=
        by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := laguerrePolynomial α n))]
  rw [leadingCoeff_laguerrePolynomial hα, roots_laguerrePolynomial_eq hα x hroot hinj,
      Multiset.map_map]
  rfl
/-- `∏ L_m(y)` over the zeros `y` of `L_{m+1}`. -/
@[expose]
def laguerreRootProd (a : ℂ) (m : ℕ) : ℂ :=
    ((laguerrePolynomial a (m + 1)).roots.map fun y => (laguerrePolynomial a m).eval y).prod

/-- `laguerreRootProd` unfolds to its defining formula. -/
theorem laguerreRootProd_def (a : ℂ) (m : ℕ) :
    laguerreRootProd a m =
      ((laguerrePolynomial a (m + 1)).roots.map fun y => (laguerrePolynomial a m).eval y).prod :=
  rfl

/-- `laguerreRootProd a 0 = 1`. -/
theorem laguerreRootProd_zero (a : ℂ) : laguerreRootProd a 0 = 1 := by
  simp [laguerreRootProd, laguerrePolynomial, laguerreCoefficient, pochhammer_zero, kummerMCoeff]

/-- At a zero of `L_{m+1}^{(α)}` the three-term recurrence gives
`L_{m+2}^{(α)} = -(m+α+1)/(m+2) L_m^{(α)}`. -/
theorem eval_laguerrePolynomial_two_of_root (hα : -1 < α) (m : ℕ) {y : ℂ}
    (hy : (laguerrePolynomial α (m + 1)).eval y = 0) :
    (laguerrePolynomial α (m + 2)).eval y = -((m : ℂ) + α + 1) / (m + 2) *
        (laguerrePolynomial α m).eval y := by
  have hα' : -1 < (α : ℂ).re := by simpa using hα
  rw [eval_laguerrePolynomial] at hy ⊢
  rw [eval_laguerrePolynomial]
  have h := laguerrePolynomialL_recurrence hα' m y
  rw [hy] at h
  have h2 : (m + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  field_simp
  linear_combination h

/-- The recursion for the product of `L_m^{(α)}` over the zeros of `L_{m+1}^{(α)}`. -/
theorem laguerreRootProd_succ (hα : -1 < α) (m : ℕ) :
    laguerreRootProd α (m + 1) = (-1) ^ (m + 1) * ((m : ℂ) + 1 + α) ^ (m + 1) / ((m + 1) ! : ℂ) *
        laguerreRootProd α m := by
  have key := lc_pow_mul_prod_roots_eval (laguerrePolynomial α (m + 2)) (laguerrePolynomial α (m +
      1))
  rw [natDegree_laguerrePolynomial hα, natDegree_laguerrePolynomial hα,
      leadingCoeff_laguerrePolynomial hα,
    leadingCoeff_laguerrePolynomial hα] at key
  have hne := laguerrePolynomial_ne_zero hα (m + 1)
  have hmap : ((laguerrePolynomial α (m + 1)).roots.map fun y =>
      (laguerrePolynomial α (m + 2)).eval y) =
      ((laguerrePolynomial α (m + 1)).roots.map fun y =>
        (-((m : ℂ) + α + 1) / (m + 2)) * (laguerrePolynomial α m).eval y) := by
    refine Multiset.map_congr rfl fun y hy => ?_
    exact eval_laguerrePolynomial_two_of_root hα m ((mem_roots hne).mp hy)
  rw [hmap, prod_map_const_mul, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_laguerrePolynomial hα] at key
  change laguerreLeadingCoeff (m + 2) ^ (m + 1) * laguerreRootProd α (m + 1) = _ *
      (_ * laguerreRootProd α m) at key
  have he : Even ((m + 2) * (m + 1)) := by
    rw [mul_comm]; exact Nat.even_mul_succ_self (m + 1)
  rw [he.neg_one_pow, one_mul] at key
  have hK := laguerreLeadingCoeff_ne_zero (m + 2)
  simp only [laguerreLeadingCoeff] at key hK
  have h2 : (m + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  have hf1 : ((m + 1) ! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  have hfac : ((m + 2) ! : ℂ) = (m + 2) * (m + 1) ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac] at key
  have e1 : ((-1 : ℂ) ^ (m + 2)) ^ (m + 1) = 1 := by
    rw [← pow_mul]; exact he.neg_one_pow
  have e2 : ((-1 : ℂ) ^ (m + 1)) ^ (m + 2) = 1 := by
    rw [← pow_mul, mul_comm]; exact he.neg_one_pow
  rw [div_pow, div_pow, e1, e2] at key
  field_simp at key
  rw [← mul_pow, show ((m : ℂ) + 2) * ((m + 1)! : ℂ) * -(((m : ℂ) + α + 1) / (m + 2)) =
    -((m : ℂ) + α + 1) * (m + 1)! by field_simp, mul_pow, neg_pow] at key
  rw [div_mul_eq_mul_div, eq_div_iff hf1]
  apply mul_right_cancel₀ (pow_ne_zero (m + 1) hf1)
  linear_combination key

/-- Closed form of the product of `L_m^{(α)}` over the zeros of `L_{m+1}^{(α)}`. -/
theorem laguerreRootProd_eq (hα : -1 < α) (m : ℕ) :
    laguerreRootProd α m = ∏ k ∈ range m, (-1) ^ (k + 1) * ((k : ℂ) + 1 + α) ^ (k + 1) /
        ((k + 1) ! : ℂ) := by
  induction m with
  | zero => simp [laguerreRootProd_zero]
  | succ m ih => rw [laguerreRootProd_succ hα, ih, prod_range_succ]; ring

/-- The Laguerre discriminant expressed through `laguerreRootProd`. -/
theorem disc_eq (hα : -1 < α) (m : ℕ) (x : Fin (m + 1) → ℝ)
    (hroot : ∀ i, laguerrePolynomialL α (m + 1) (x i) = 0) (hinj : Function.Injective x) :
    (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) *
        (laguerreLeadingCoeff (m + 1) ^ (m + 1) * pochhammer ((α : ℂ) + 1) (m + 1)) =
      (-1) ^ (m + 1).choose 2 * (-((m : ℂ) + α + 1)) ^ (m + 1) * laguerreRootProd α m := by
  have hα' : -1 < (α : ℂ).re := by simpa using hα
  set xc : Fin (m + 1) → ℂ := fun i => (x i : ℂ) with hxc
  set K := laguerreLeadingCoeff (m + 1) with hK
  have hnodal := laguerrePolynomial_eq_nodal hα x hroot hinj
  have hder : ∀ i, deriv (laguerrePolynomialL α (m + 1)) (xc i) =
      K * ∏ j ∈ univ.erase i, (xc i - xc j) := by
    intro i
    have hfun : laguerrePolynomialL α (m + 1) = fun z => (laguerrePolynomial α (m + 1)).eval z :=
      funext fun z => (eval_laguerrePolynomial _ _ z).symm
    rw [hfun, Polynomial.deriv, hnodal, derivative_C_mul, eval_mul, eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  have hrel : ∀ i, xc i * (K * ∏ j ∈ univ.erase i, (xc i - xc j)) =
      -((m : ℂ) + α + 1) * laguerrePolynomialL α m (xc i) := by
    intro i
    rw [← hder i, laguerrePolynomialL_derivative hα' m]
    have h := laguerrePolynomialL_mul_argument hα' m (xc i)
    rw [hroot i] at h
    linear_combination -h
  have hprod := congrArg (fun f : Fin (m + 1) → ℂ => ∏ i, f i) (funext hrel)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
  have hSS : ∏ i, laguerrePolynomialL α m (xc i) = laguerreRootProd α m := by
    unfold laguerreRootProd
    rw [roots_laguerrePolynomial_eq hα x hroot hinj, Multiset.map_map]
    simp only [Function.comp_def, eval_laguerrePolynomial]
    rfl
  have h0 : K * ∏ i, (0 - xc i) = pochhammer ((α : ℂ) + 1) (m + 1) / (m + 1)! := by
    have := congrArg (fun p => p.eval 0) hnodal
    simp only [eval_mul, eval_C, Lagrange.eval_nodal, eval_laguerrePolynomial] at this
    rw [← this, laguerrePolynomialL_at_zero]
  have hneg : ∏ i, (0 - xc i) = (-1) ^ (m + 1) * ∏ i, xc i := by
    have hc : ∏ _i : Fin (m + 1), (-1 : ℂ) = (-1) ^ (m + 1) := by simp
    rw [← hc, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have hx : ∏ i, xc i = pochhammer ((α : ℂ) + 1) (m + 1) := by
    rw [hneg, hK, laguerreLeadingCoeff] at h0
    have hf : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
    have hs : ((-1 : ℂ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    field_simp at h0
    linear_combination h0 - (∏ i, xc i) * hs
  have hpair := prod_prod_erase_sub xc
  have hLHS : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) =
      ∏ i, ∏ j, (if i.val < j.val then (xc i - xc j) ^ 2 else 1) := by
    simp [hxc]
  rw [hLHS]
  rw [hSS, hx, hpair] at hprod
  have hσ : ((-1 : ℂ) ^ (m + 1).choose 2) * (-1) ^ (m + 1).choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination ((-1 : ℂ) ^ (m + 1).choose 2) * hprod -
    ((∏ i, ∏ j, (if i.val < j.val then (xc i - xc j) ^ 2 else (1 : ℂ))) *
      (K ^ (m + 1) * pochhammer ((α : ℂ) + 1) (m + 1))) * hσ

/-- Reindexing identity for the products `∏ (k+1+c)^{k+1}`. -/
theorem prod_pow_succ_shift (c : ℂ) (m : ℕ) :
    (∏ k ∈ range m, ((k : ℂ) + 1 + c) ^ (k + 1)) * ((m : ℂ) + 1 + c) ^ (m + 1) =
      (∏ k ∈ range (m + 1), ((k : ℂ) + 1 + c) ^ k) * ∏ k ∈ range (m + 1), ((k : ℂ) + 1 + c) := by
  rw [← prod_mul_distrib]
  simp_rw [← pow_succ]
  rw [prod_range_succ]

/-- `((m+1)!)^{m+1} = ∏_{k<m} (k+1)! · ∏_{k ≤ m} (k+1)^{k+1}`. -/
theorem factorial_pow_eq (m : ℕ) :
    (((m + 1)! : ℕ) : ℂ) ^ (m + 1) =
      (∏ k ∈ range m, (((k + 1)! : ℕ) : ℂ)) * ∏ k ∈ range (m + 1), ((k : ℂ) + 1) ^ (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ (fun k => ((k : ℂ) + 1) ^ (k + 1)) (m + 1)]
    rw [show (m + 1 + 1)! = (m + 2) * (m + 1)! from Nat.factorial_succ (m + 1)]
    push_cast at ih ⊢
    rw [mul_pow, pow_succ (((m + 1)! : ℂ)), ih]
    ring

/-- `∏_{k<m} (-1)^{k+1} = (-1)^{C(m+1,2)}`. -/
theorem prod_neg_one_pow_succ (m : ℕ) :
    ∏ k ∈ range m, (-1 : ℂ) ^ (k + 1) = (-1) ^ (m + 1).choose 2 := by
  rw [prod_pow_eq_pow_sum]
  congr 1
  rw [Nat.choose_two_right, ← Finset.sum_range_id (m + 1), Finset.sum_range_succ']
  simp

/-- `(c)_n = ∏_{k<n} (c + k)`. -/
theorem pochhammer_eq_prod (c : ℂ) (n : ℕ) : pochhammer c n = ∏ k ∈ range n, (c + k) := by
  have h := pochhammer_mul_pow c 1 n
  simp only [one_pow, mul_one] at h
  exact h

/-- Closed form of the discriminant of the Laguerre polynomial `L_{m+1}^{(α)}` (Stieltjes). -/
theorem disc_closed (hα : -1 < α) (m : ℕ) (x : Fin (m + 1) → ℝ)
    (hroot : ∀ i, laguerrePolynomialL α (m + 1) (x i) = 0) (hinj : Function.Injective x) :
    laguerreLeadingCoeff (m + 1) ^ (2 * m) * (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) =
      ∏ k ∈ range (m + 1), ((k : ℂ) + 1) ^ (k + 1) / ((k : ℂ) + 1) ^ (2 * m) *
        ((k : ℂ) + 1 + α) ^ k := by
  have hD := disc_eq hα m x hroot hinj
  generalize (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) = D at hD ⊢
  rw [laguerreRootProd_eq hα, prod_div_distrib, prod_mul_distrib, prod_neg_one_pow_succ] at hD
  have hQ : pochhammer ((α : ℂ) + 1) (m + 1) = ∏ k ∈ range (m + 1), ((k : ℂ) + 1 + α) := by
    rw [pochhammer_eq_prod]; exact prod_congr rfl fun k _ => by ring
  rw [hQ] at hD
  rw [prod_mul_distrib, prod_div_distrib, prod_pow]
  have hfN : (∏ k ∈ range (m + 1), ((k : ℂ) + 1)) = (((m + 1)! : ℕ) : ℂ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  rw [hfN]
  have hP1 := prod_pow_succ_shift (α : ℂ) m
  have hP2 := factorial_pow_eq m
  have hQ0 : (∏ k ∈ range (m + 1), ((k : ℂ) + 1 + α)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hF0 : (∏ k ∈ range m, (((k + 1)! : ℕ) : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => by exact_mod_cast (k + 1).factorial_ne_zero
  have hN0 : (((m + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  have hσ : ((-1 : ℂ) ^ (m + 1).choose 2) * (-1) ^ (m + 1).choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hs2 : ((-1 : ℂ) ^ (m + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsN : ((-1 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ (m + 1)) ^ (m + 1) = 1 := by
    rw [← pow_succ', ← pow_mul]
    exact (Nat.even_mul_succ_self (m + 1)).neg_one_pow
  have hK2 : laguerreLeadingCoeff (m + 1) ^ (2 * m) = 1 / (((m + 1)! : ℕ) : ℂ) ^ (2 * m) := by
    rw [laguerreLeadingCoeff, div_pow, pow_mul, hs2, one_pow]
  have hKN : laguerreLeadingCoeff (m + 1) ^ (m + 1) = ((-1 : ℂ) ^ (m + 1)) ^ (m + 1) /
      (((m + 1)! : ℕ) : ℂ) ^ (m + 1) := by
    rw [laguerreLeadingCoeff, div_pow]
  rw [hK2]
  rw [hKN] at hD
  rw [show (m : ℂ) + α + 1 = (m : ℂ) + 1 + α by ring, neg_pow ((m : ℂ) + 1 + α)] at hD
  set sg := (-1 : ℂ) ^ (m + 1) with hsg
  set σ := (-1 : ℂ) ^ (m + 1).choose 2 with hσdef
  set A := ∏ k ∈ range m, ((k : ℂ) + 1 + α) ^ (k + 1)
  set F := ∏ k ∈ range m, (((k + 1)! : ℕ) : ℂ)
  set Q := ∏ k ∈ range (m + 1), ((k : ℂ) + 1 + α)
  set Nf := (((m + 1)! : ℕ) : ℂ)
  set c := (m : ℂ) + 1 + α
  set Ak := ∏ k ∈ range (m + 1), ((k : ℂ) + 1 + α) ^ k
  set Bp := ∏ k ∈ range (m + 1), ((k : ℂ) + 1) ^ (k + 1)
  clear_value sg σ A F Q Nf c Ak Bp
  have h1 : D * sg ^ (m + 1) * Q * F = sg * (A * c ^ (m + 1)) * Nf ^ (m + 1) := by
    have hNm : Nf ^ (m + 1) ≠ 0 := pow_ne_zero _ hN0
    calc D * sg ^ (m + 1) * Q * F
        = (D * (sg ^ (m + 1) / Nf ^ (m + 1) * Q)) * (Nf ^ (m + 1) * F) := by
          field_simp
      _ = (σ * (sg * c ^ (m + 1)) * (σ * A / F)) * (Nf ^ (m + 1) * F) := by rw [hD]
      _ = (σ * σ) * (sg * (A * c ^ (m + 1)) * Nf ^ (m + 1)) := by field_simp
      _ = sg * (A * c ^ (m + 1)) * Nf ^ (m + 1) := by rw [hσ, one_mul]
  rw [hP1, hP2] at h1
  have h2 : D * sg ^ (m + 1) = sg * (Ak * Bp) := by
    apply mul_right_cancel₀ (mul_ne_zero hQ0 hF0)
    linear_combination h1
  have h3 : D = Bp * Ak := by
    linear_combination sg * h2 - D * hsN + (Ak * Bp) * hs2
  rw [h3]
  field_simp

end LaguerreDiscriminant

/-- The discriminant of the Laguerre polynomial, for `α > -1` and `n > 0`, in terms of a complete
list of its distinct zeros (DLMF 18.16.20): `rootDiscriminant ((-1 : ℝ) ^ n / n.factorial) x = ∏
j ∈ Finset.Icc 1 n, (j : ℝ) ^ ((j : ℤ) - 2 * n + 2) * (j + α) ^ (j - 1)`. -/
@[dlmf 18.16.E20]
theorem laguerrePolynomialL_discriminant {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hinj : Function.Injective x) (hroot : ∀ i, laguerrePolynomialL α n (x i) = 0) :
    rootDiscriminant ((-1 : ℝ) ^ n / n.factorial) x =
      ∏ j ∈ Finset.Icc 1 n, (j : ℝ) ^ ((j : ℤ) - 2 * n + 2) * (j + α) ^ (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hC := LaguerreDiscriminant.disc_closed hα m x hroot hinj
  have hL : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else (1 : ℂ)) =
      ((∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
        if i.val < j.val then (x i - x j) ^ 2 else (1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hL, LaguerreDiscriminant.laguerreLeadingCoeff] at hC
  have hCR : ((-1 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) ^ (2 * m) *
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
        if i.val < j.val then (x i - x j) ^ 2 else (1 : ℝ)) =
      ∏ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1) ^ (2 * m) *
        ((k : ℝ) + 1 + α) ^ k := by
    have hR : (∏ k ∈ Finset.range (m + 1), ((k : ℂ) + 1) ^ (k + 1) / ((k : ℂ) + 1) ^ (2 * m) *
        ((k : ℂ) + 1 + α) ^ k) = ((∏ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) ^ (k + 1) /
          ((k : ℝ) + 1) ^ (2 * m) * ((k : ℝ) + 1 + α) ^ k : ℝ) : ℂ) := by
      push_cast; rfl
    have hK : ((-1 : ℂ) ^ (m + 1) / ((m + 1)! : ℂ)) =
        (((-1 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hR, hK, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hC
    exact Complex.ofReal_injective hC
  unfold rootDiscriminant
  simp only [Fin.lt_def]
  rw [show (2 * ((m + 1 : ℕ) : ℤ) - 2) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hCR,
    prod_Icc_one_eq_prod_range]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hB : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [show (((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 2) =
    ((k + 1 : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) by push_cast; ring,
    zpow_sub₀ (by push_cast; exact hB), zpow_natCast, zpow_natCast, show k + 1 - 1 = k by omega]
  push_cast
  ring

/-! ### The discriminant of a Hermite polynomial

Schur's route again: `H_{m+2} = -2(m+1) H_m` at the zeros of `H_{m+1}` and
`H_{m+1}' = 2(m+1) H_m`. -/

namespace HermiteDiscriminant

open Polynomial Finset JacobiDiscriminant

/-- `H_n` has degree at most `n` and leading coefficient `2ⁿ`. -/
theorem coeff_hermitePolynomialH_self (n : ℕ) :
    (hermitePolynomialH n).natDegree ≤ n ∧ (hermitePolynomialH n).coeff n = 2 ^ n := by
  induction n with
  | zero => simp [hermitePolynomialH_zero]
  | succ n ih =>
    obtain ⟨hd, hc⟩ := ih
    rw [hermitePolynomialH_succ]
    refine ⟨?_, ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_mul_le).trans ?_
        have : (2 * X : ℤ[X]).natDegree ≤ 1 := by
          refine (natDegree_mul_le).trans ?_
          simp
        omega
      · exact (natDegree_derivative_le _).trans (by omega)
    · have h1 : (derivative (hermitePolynomialH n)).coeff (n + 1) = 0 := by
        rw [coeff_derivative]
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [coeff_sub, h1, sub_zero, mul_assoc, show (2 : ℤ[X]) = C 2 by rfl, coeff_C_mul,
        coeff_X_mul, hc, pow_succ]
      ring

/-- The Hermite polynomial over `ℂ`. -/
@[expose]
def hermitePolynomial (n : ℕ) : ℂ[X] := (hermitePolynomialH n).map (Int.castRingHom ℂ)

/-- `hermitePolynomial` unfolds to its defining formula. -/
theorem hermitePolynomial_def (n : ℕ) :
    hermitePolynomial n = (hermitePolynomialH n).map (Int.castRingHom ℂ) := rfl

/-- The complex Hermite polynomial `H_n` has degree `n`. -/
theorem natDegree_hermitePolynomial (n : ℕ) : (hermitePolynomial n).natDegree = n := by
  obtain ⟨hd, hc⟩ := coeff_hermitePolynomialH_self n
  have hne : (hermitePolynomialH n).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; positivity)
  rw [hermitePolynomial, natDegree_map_eq_of_injective (RingHom.injective_int _), hne]

/-- The leading coefficient of `H_n` is `2ⁿ`. -/
theorem leadingCoeff_hermitePolynomial (n : ℕ) : (hermitePolynomial n).leadingCoeff = 2 ^ n := by
  rw [leadingCoeff, natDegree_hermitePolynomial, hermitePolynomial, coeff_map,
      (coeff_hermitePolynomialH_self n).2]
  simp

/-- The complex Hermite polynomial is nonzero. -/
theorem hermitePolynomial_ne_zero (n : ℕ) : hermitePolynomial n ≠ 0 := by
  intro h
  have := leadingCoeff_hermitePolynomial n
  rw [h, leadingCoeff_zero] at this
  exact (pow_ne_zero n two_ne_zero) this.symm

/-- At a real point the complex Hermite polynomial takes the real value of `H_n`. -/
theorem eval_hermitePolynomial_ofReal (n : ℕ) (r : ℝ) :
    (hermitePolynomial n).eval (r : ℂ) = ((aeval r (hermitePolynomialH n) : ℝ) : ℂ) := by
  rw [hermitePolynomial, eval_map, aeval_def]
  have h := Polynomial.hom_eval₂ (hermitePolynomialH n) (algebraMap ℤ ℝ) Complex.ofRealHom r
  rw [show Complex.ofRealHom.comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ from
    RingHom.ext_int _ _] at h
  exact h.symm

/-- The Hermite recurrence `H_{n+2} = 2X H_{n+1} - 2(n+1) H_n`. -/
theorem hermitePolynomial_recurrence (n : ℕ) :
    hermitePolynomial (n + 2) = 2 * X * hermitePolynomial (n + 1) - C (2 * (n + 1) : ℂ) *
        hermitePolynomial n := by
  simp only [hermitePolynomial, hermitePolynomialH_recurrence, Polynomial.map_sub,
      Polynomial.map_mul,
    Polynomial.map_ofNat, map_X, map_C]
  simp

/-- `H_{n+1}' = 2(n+1) H_n`. -/
theorem derivative_hermitePolynomial (n : ℕ) : derivative (hermitePolynomial (n + 1)) =
    C (2 * (n + 1) : ℂ) * hermitePolynomial n := by
  simp only [hermitePolynomial, derivative_map, hermitePolynomialH_derivative, Polynomial.map_mul,
      map_C]
  simp

/-- If `x` lists `n` distinct real zeros of `H_n`, they are all its complex roots. -/
theorem roots_hermitePolynomial_eq {n : ℕ} (x : Fin n → ℝ)
    (hroot : ∀ i, (aeval (x i) (hermitePolynomialH n) : ℝ) = 0) (hinj : Function.Injective x) :
    (hermitePolynomial n).roots = (univ.val.map fun i => (x i : ℂ)) := by
  have hne := hermitePolynomial_ne_zero n
  have hnd : (univ.val.map fun i => (x i : ℂ)).Nodup :=
    Multiset.Nodup.map (fun i j h => hinj (by exact_mod_cast h)) univ.nodup
  have hle : (univ.val.map fun i => (x i : ℂ)) ≤ (hermitePolynomial n).roots := by
    rw [Multiset.le_iff_subset hnd]
    intro y hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hy
    rw [mem_roots hne, IsRoot, eval_hermitePolynomial_ofReal, hroot i, Complex.ofReal_zero]
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_hermitePolynomial, Multiset.card_map,
    card_val, card_univ, Fintype.card_fin]

/-- `H_n = 2ⁿ ∏ (X - xᵢ)` over its `n` distinct real zeros. -/
theorem hermitePolynomial_eq_nodal {n : ℕ} (x : Fin n → ℝ)
    (hroot : ∀ i, (aeval (x i) (hermitePolynomialH n) : ℝ) = 0) (hinj : Function.Injective x) :
    hermitePolynomial n = C (2 ^ n) * Lagrange.nodal univ fun i => (x i : ℂ) := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := hermitePolynomial n))]
  rw [leadingCoeff_hermitePolynomial, roots_hermitePolynomial_eq x hroot hinj, Multiset.map_map]
  rfl

/-- `∏ H_m(y)` over the zeros `y` of `H_{m+1}`. -/
@[expose]
def hermiteRootProd (m : ℕ) : ℂ :=
    ((hermitePolynomial (m + 1)).roots.map fun y => (hermitePolynomial m).eval y).prod

/-- `hermiteRootProd` unfolds to its defining formula. -/
theorem hermiteRootProd_def (m : ℕ) :
    hermiteRootProd m =
      ((hermitePolynomial (m + 1)).roots.map fun y => (hermitePolynomial m).eval y).prod := rfl

/-- `hermiteRootProd 0 = 1`. -/
theorem hermiteRootProd_zero : hermiteRootProd 0 = 1 := by
  simp [hermiteRootProd, hermitePolynomial, hermitePolynomialH_zero]

/-- The recursion for the product of `H_m` over the zeros of `H_{m+1}`. -/
theorem hermiteRootProd_succ (m : ℕ) : hermiteRootProd (m + 1) = (-(2 * ((m : ℂ) + 1))) ^ (m + 1) *
    hermiteRootProd m := by
  have key := lc_pow_mul_prod_roots_eval (hermitePolynomial (m + 2)) (hermitePolynomial (m + 1))
  rw [natDegree_hermitePolynomial, natDegree_hermitePolynomial, leadingCoeff_hermitePolynomial,
      leadingCoeff_hermitePolynomial] at key
  have hne := hermitePolynomial_ne_zero (m + 1)
  have hmap : ((hermitePolynomial (m + 1)).roots.map fun y => (hermitePolynomial (m + 2)).eval y) =
      ((hermitePolynomial (m + 1)).roots.map fun y => (-(2 * ((m : ℂ) + 1))) *
          (hermitePolynomial m).eval y) := by
    refine Multiset.map_congr rfl fun y hy => ?_
    have h0 := (mem_roots hne).mp hy
    rw [IsRoot] at h0
    rw [hermitePolynomial_recurrence, eval_sub, eval_mul, h0, mul_zero, zero_sub, eval_mul, eval_C]
    ring
  rw [hmap, prod_map_const_mul, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_hermitePolynomial] at key
  change ((2 : ℂ) ^ (m + 2)) ^ (m + 1) * hermiteRootProd (m + 1) = _ *
      (_ * hermiteRootProd m) at key
  have he : Even ((m + 2) * (m + 1)) := by
    rw [mul_comm]; exact Nat.even_mul_succ_self (m + 1)
  rw [he.neg_one_pow, one_mul, ← pow_mul, ← pow_mul, mul_comm (m + 1) (m + 2)] at key
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) key

/-- Closed form of the product of `H_m` over the zeros of `H_{m+1}`. -/
theorem hermiteRootProd_eq (m : ℕ) : hermiteRootProd m = ∏ k ∈ range m,
    (-(2 * ((k : ℂ) + 1))) ^ (k + 1) := by
  induction m with
  | zero => simp [hermiteRootProd_zero]
  | succ m ih => rw [hermiteRootProd_succ, ih, prod_range_succ]; ring

/-- The Hermite discriminant expressed through `hermiteRootProd`. -/
theorem disc_eq (m : ℕ) (x : Fin (m + 1) → ℝ)
    (hroot : ∀ i, (aeval (x i) (hermitePolynomialH (m + 1)) : ℝ) = 0)
        (hinj : Function.Injective x) :
    (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) * (2 ^ (m + 1)) ^ (m + 1) =
      (-1) ^ (m + 1).choose 2 * (2 * ((m : ℂ) + 1)) ^ (m + 1) * hermiteRootProd m := by
  set xc : Fin (m + 1) → ℂ := fun i => (x i : ℂ) with hxc
  have hnodal := hermitePolynomial_eq_nodal x hroot hinj
  have hder : ∀ i, (2 : ℂ) ^ (m + 1) * ∏ j ∈ univ.erase i, (xc i - xc j) =
      2 * ((m : ℂ) + 1) * (hermitePolynomial m).eval (xc i) := by
    intro i
    have h := congrArg (fun p => (derivative p).eval (xc i)) hnodal
    rw [derivative_hermitePolynomial, derivative_C_mul, eval_mul, eval_mul, eval_C, eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal] at h
    rw [h]
  have hprod := congrArg (fun f : Fin (m + 1) → ℂ => ∏ i, f i) (funext hder)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
  have hSS : ∏ i, (hermitePolynomial m).eval (xc i) = hermiteRootProd m := by
    unfold hermiteRootProd
    rw [roots_hermitePolynomial_eq x hroot hinj, Multiset.map_map]
    rfl
  have hpair := prod_prod_erase_sub xc
  have hLHS : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) =
      ∏ i, ∏ j, (if i.val < j.val then (xc i - xc j) ^ 2 else 1) := by
    simp [hxc]
  rw [hLHS]
  rw [hSS, hpair] at hprod
  have hσ : ((-1 : ℂ) ^ (m + 1).choose 2) * (-1) ^ (m + 1).choose 2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [mul_pow]
  linear_combination ((-1 : ℂ) ^ (m + 1).choose 2) * hprod -
    ((∏ i, ∏ j, (if i.val < j.val then (xc i - xc j) ^ 2 else (1 : ℂ))) *
      ((2 : ℂ) ^ (m + 1)) ^ (m + 1)) * hσ

/-- `∑_{k<m} (k+1) = C(m+1, 2)`. -/
theorem sum_range_succ_eq_choose (m : ℕ) : ∑ k ∈ range m, (k + 1) = (m + 1).choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id (m + 1), Finset.sum_range_succ']
  simp

/-- Closed form of the discriminant of the Hermite polynomial `H_{m+1}` (Stieltjes). -/
theorem disc_closed (m : ℕ) (x : Fin (m + 1) → ℝ)
    (hroot : ∀ i, (aeval (x i) (hermitePolynomialH (m + 1)) : ℝ) = 0)
        (hinj : Function.Injective x) :
    ((2 : ℂ) ^ (m + 1)) ^ (2 * m) * (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) =
      (2 : ℂ) ^ (3 * (m + 1).choose 2) * ∏ k ∈ range (m + 1), ((k : ℂ) + 1) ^ (k + 1) := by
  have hD := disc_eq m x hroot hinj
  generalize (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else 1) = D at hD ⊢
  have hS : hermiteRootProd m = (-1) ^ (m + 1).choose 2 * 2 ^ (m + 1).choose 2 *
      ∏ k ∈ range m, ((k : ℂ) + 1) ^ (k + 1) := by
    rw [hermiteRootProd_eq]
    have : ∀ k ∈ range m, (-(2 * ((k : ℂ) + 1))) ^ (k + 1) =
        (-1) ^ (k + 1) * 2 ^ (k + 1) * ((k : ℂ) + 1) ^ (k + 1) := fun k _ => by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
    rw [prod_congr rfl this, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum, sum_range_succ_eq_choose]
  rw [hS] at hD
  set C2 := (m + 1).choose 2 with hC2
  have hC : 2 * C2 = (m + 1) * m := by
    rw [hC2, Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (m + 1))
  have hσ : ((-1 : ℂ) ^ C2) * (-1) ^ C2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hprod : ∏ k ∈ range (m + 1), ((k : ℂ) + 1) ^ (k + 1) =
      (∏ k ∈ range m, ((k : ℂ) + 1) ^ (k + 1)) * ((m : ℂ) + 1) ^ (m + 1) := prod_range_succ _ _
  rw [hprod]
  have hexp : (m + 1) * (2 * m) + (m + 1) + C2 = 3 * C2 + (m + 1) * (m + 1) := by
    nlinarith [hC]
  have h2 : ((2 : ℂ) ^ (m + 1)) ^ (2 * m) * 2 ^ (m + 1) * 2 ^ C2 =
      2 ^ (3 * C2) * ((2 : ℂ) ^ (m + 1)) ^ (m + 1) := by
    simp only [← pow_mul, ← pow_add, hexp]
  have h2N : ((2 : ℂ) ^ (m + 1)) ^ (m + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  set P := ∏ k ∈ range m, ((k : ℂ) + 1) ^ (k + 1)
  have hD' : D * ((2 : ℂ) ^ (m + 1)) ^ (m + 1) =
      2 ^ (m + 1) * 2 ^ C2 * (((m : ℂ) + 1) ^ (m + 1) * P) := by
    rw [hD, mul_pow]
    linear_combination ((2 : ℂ) ^ (m + 1) * ((m : ℂ) + 1) ^ (m + 1) * 2 ^ C2 * P) * hσ
  apply mul_right_cancel₀ h2N
  calc ((2 : ℂ) ^ (m + 1)) ^ (2 * m) * D * ((2 : ℂ) ^ (m + 1)) ^ (m + 1)
      = ((2 : ℂ) ^ (m + 1)) ^ (2 * m) * (D * ((2 : ℂ) ^ (m + 1)) ^ (m + 1)) := by ring
    _ = ((2 : ℂ) ^ (m + 1)) ^ (2 * m) * 2 ^ (m + 1) * 2 ^ C2 *
        (((m : ℂ) + 1) ^ (m + 1) * P) := by rw [hD']; ring
    _ = 2 ^ (3 * C2) * ((2 : ℂ) ^ (m + 1)) ^ (m + 1) * (((m : ℂ) + 1) ^ (m + 1) * P) := by
        rw [h2]
    _ = _ := by ring

end HermiteDiscriminant

/-- The discriminant of the Hermite polynomial, for `n > 0`, in terms of a complete list of its
distinct zeros (DLMF 18.16.21): `rootDiscriminant (2 ^ n) x = (2 : ℝ) ^ (3 * n * (n - 1) / 2) *
∏ j ∈ Finset.Icc 1 n, (j : ℝ) ^ j`. -/
@[dlmf 18.16.E21]
theorem hermitePolynomialH_discriminant {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hinj : Function.Injective x)
    (hroot : ∀ i, (aeval (x i) (hermitePolynomialH n) : ℝ) = 0) :
    rootDiscriminant (2 ^ n) x = (2 : ℝ) ^ (3 * n * (n - 1) / 2) *
      ∏ j ∈ Finset.Icc 1 n, (j : ℝ) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hC := HermiteDiscriminant.disc_closed m x hroot hinj
  have hL : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i.val < j.val then ((x i - x j : ℝ) : ℂ) ^ 2 else (1 : ℂ)) =
      ((∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
        if i.val < j.val then (x i - x j) ^ 2 else (1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hR : (2 : ℂ) ^ (3 * (m + 1).choose 2) *
      ∏ k ∈ Finset.range (m + 1), ((k : ℂ) + 1) ^ (k + 1) =
      (((2 : ℝ) ^ (3 * (m + 1).choose 2) *
        ∏ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) ^ (k + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hL, hR, show ((2 : ℂ) ^ (m + 1)) ^ (2 * m) = (((2 : ℝ) ^ (m + 1)) ^ (2 * m) : ℝ) by
    push_cast; rfl, ← Complex.ofReal_mul] at hC
  have hCR := Complex.ofReal_injective hC
  have hexp : 3 * (m + 1) * (m + 1 - 1) / 2 = 3 * (m + 1).choose 2 := by
    rw [Nat.choose_two_right, mul_assoc,
      Nat.mul_div_assoc 3 (Nat.even_mul_pred_self (m + 1)).two_dvd]
  unfold rootDiscriminant
  simp only [Fin.lt_def]
  rw [show (2 * ((m + 1 : ℕ) : ℤ) - 2) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hCR,
    hexp, prod_Icc_one_eq_prod_range]
  push_cast
  rfl

end DLMF.OrthogonalPolynomials

end
end
