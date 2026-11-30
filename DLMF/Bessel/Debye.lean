/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Core.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Debye polynomials and uniform scaled-order modified Bessel expansions

The rational polynomials are defined by an actual finite coefficient algorithm,
which is the termwise zero-constant integration in the Debye recurrence. The
argument may range over an unbounded proper closed right subsector while the
positive real order tends to infinity. Source: Olver, *Asymptotics and Special
Functions*, Chapter 10, §7, pp. 374–378; DLMF §§10.41(ii)–(iii).
-/

public noncomputable section

open Complex Polynomial DLMF.Core
open scoped Real

namespace DLMF.Bessel.Debye

/-- The rational Debye polynomial `U_n`. Each coefficient `a*t^k` contributes
`(k/2+1/(8(k+1)))*a*t^(k+1)-(k/2+5/(8(k+3)))*a*t^(k+3)`.
This is the polynomial form of the zero-constant integral recurrence.
Olver, Chapter 10, §7, pp. 374–375. -/
@[expose]
def polynomialU : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => (polynomialU n).sum fun k a =>
      monomial (k + 1) (((k : ℚ) / 2 + 1 / (8 * (k + 1))) * a) -
        monomial (k + 3) (((k : ℚ) / 2 + 5 / (8 * (k + 3))) * a)

/-- The initial Debye polynomial. -/
@[simp] theorem polynomialU_zero : polynomialU 0 = 1 := rfl

/-- The finite coefficient recursion defining the Debye polynomials. -/
theorem polynomialU_succ (n : ℕ) :
    polynomialU (n + 1) = (polynomialU n).sum fun k a =>
      monomial (k + 1) (((k : ℚ) / 2 + 1 / (8 * (k + 1))) * a) -
        monomial (k + 3) (((k : ℚ) / 2 + 5 / (8 * (k + 3))) * a) := rfl

/-- The derivative Debye polynomials, with the same normalization `V_0=1`.
Olver, Chapter 10, §7, p. 377. -/
@[expose]
def polynomialV : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => polynomialU (n + 1) +
      C (1 / 2) * X * (X ^ 2 - 1) * polynomialU n +
        X ^ 2 * (X ^ 2 - 1) * (polynomialU n).derivative

/-- The initial derivative Debye polynomial. -/
@[simp] theorem polynomialV_zero : polynomialV 0 = 1 := rfl

/-- The defining derivative-polynomial recursion. -/
theorem polynomialV_succ (n : ℕ) :
    polynomialV (n + 1) = polynomialU (n + 1) +
      C (1 / 2) * X * (X ^ 2 - 1) * polynomialU n +
        X ^ 2 * (X ^ 2 - 1) * (polynomialU n).derivative := rfl

/-- Complex evaluation of the rational Debye polynomial. -/
@[expose]
def coefficientU (n : ℕ) (t : ℂ) : ℂ := (polynomialU n).eval₂ (algebraMap ℚ ℂ) t

/-- The defining complex evaluation of `U_n`. -/
theorem coefficientU_def (n : ℕ) (t : ℂ) :
    coefficientU n t = (polynomialU n).eval₂ (algebraMap ℚ ℂ) t := rfl

/-- Complex evaluation of the derivative Debye polynomial. -/
@[expose]
def coefficientV (n : ℕ) (t : ℂ) : ℂ := (polynomialV n).eval₂ (algebraMap ℚ ℂ) t

/-- The defining complex evaluation of `V_n`. -/
theorem coefficientV_def (n : ℕ) (t : ℂ) :
    coefficientV n t = (polynomialV n).eval₂ (algebraMap ℚ ℂ) t := rfl

/-- The principal Debye phase, continued from positive real arguments.
The expansion theorems use `Re z>0`, avoiding the turning points `+i,-i`.
Olver, Chapter 10, §7, p. 374. -/
@[expose]
def phase (z : ℂ) : ℂ := sqrt (1 + z ^ 2) + log (z / (1 + sqrt (1 + z ^ 2)))

/-- The defining square-root and logarithm expression for the Debye phase. -/
theorem phase_def (z : ℂ) :
    phase z = sqrt (1 + z ^ 2) + log (z / (1 + sqrt (1 + z ^ 2))) := rfl

/-- The exact integral recurrence, with the primitive normalized to vanish at zero.
Olver, Chapter 10, §7, pp. 374–375. -/
theorem coefficientU_succ (n : ℕ) (t : ℂ) :
    coefficientU (n + 1) t = t ^ 2 * (1 - t ^ 2) / 2 * deriv (coefficientU n) t +
      segmentIntegral (fun v => (1 - 5 * v ^ 2) * coefficientU n v) 0 t / 8 := by
  let p : Polynomial ℚ := polynomialU n
  let a : ℕ → ℂ := fun k => algebraMap ℚ ℂ (p.coeff k)
  let g : ℂ → ℂ := fun z => ∑ k ∈ p.support,
    (a k / (k + 1) * z ^ (k + 1) - 5 * a k / (k + 3) * z ^ (k + 3))
  have heval (z : ℂ) : (∑ k ∈ p.support, a k * z ^ k) = coefficientU n z := by
    rw [coefficientU_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hd : deriv (coefficientU n) t =
      ∑ k ∈ p.support, a k * ((k : ℂ) * t ^ (k - 1)) := by
    have h := HasDerivAt.fun_sum (u := p.support) (fun k _ =>
      (hasDerivAt_pow k t).const_mul (a k))
    have he : (fun z : ℂ => ∑ k ∈ p.support, a k * z ^ k) = coefficientU n :=
      funext heval
    rw [he] at h
    exact h.deriv
  have hg (z : ℂ) : HasDerivAt g ((1 - 5 * z ^ 2) * coefficientU n z) z := by
    have hmon (k : ℕ) : HasDerivAt
        (fun w : ℂ => a k / (k + 1) * w ^ (k + 1) -
          5 * a k / (k + 3) * w ^ (k + 3))
        (a k * z ^ k - 5 * a k * z ^ (k + 2)) z := by
      have h1 := (hasDerivAt_pow (k + 1) z).const_mul (a k / (k + 1))
      have h3 := (hasDerivAt_pow (k + 3) z).const_mul (5 * a k / (k + 3))
      convert h1.sub h3 using 1
      simp only [Nat.add_sub_cancel, show k + 3 - 1 = k + 2 by omega,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
      have hk3 : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
      field_simp [hk1, hk3]
    have h := HasDerivAt.fun_sum (u := p.support) (fun k _ => hmon k)
    convert h using 1
    rw [← heval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hseg : segmentIntegral (fun v => (1 - 5 * v ^ 2) * coefficientU n v) 0 t = g t := by
    rw [segmentIntegral_eq_sub hg, hg0, sub_zero]
  rw [hd, hseg]
  dsimp only [g]
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [coefficientU_def, polynomialU_succ, Polynomial.eval₂_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [eval₂_sub, eval₂_monomial, map_mul, map_add, map_div₀, map_natCast, map_ofNat, map_one]
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hk3 : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
  by_cases hk0 : k = 0
  · subst k
    norm_num [a, p]
    ring
  · dsimp only [a, p]
    rw [show k + 1 = (k - 1) + 2 by omega,
      show k + 3 = (k - 1) + 4 by omega]
    simp only [pow_add]
    field_simp [hk1, hk3]
    ring

/-- The first explicit Debye polynomial. Olver, Chapter 10, §7, p. 375. -/
theorem polynomialU_one :
    polynomialU 1 = C (1 / 24) * (3 * X - 5 * X ^ 3) := by
  rw [polynomialU_succ, polynomialU_zero, ← C_1]
  rw [sum_C_index (by simp)]
  norm_num
  simp only [← C_mul_X_pow_eq_monomial]
  ext k
  norm_num [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X]
  split_ifs <;> norm_num

/-- The second explicit Debye polynomial. Olver, Chapter 10, §7, p. 375. -/
theorem polynomialU_two :
    polynomialU 2 = C (1 / 1152) * (81 * X ^ 2 - 462 * X ^ 4 + 385 * X ^ 6) := by
  have h1 : polynomialU 1 = monomial 1 (1 / 8) + monomial 3 (-5 / 24) := by
    rw [polynomialU_one]
    simp only [← C_mul_X_pow_eq_monomial]
    norm_num
    ext k
    norm_num [coeff_C_mul, coeff_sub, coeff_add, coeff_X_pow, coeff_X]
    split_ifs <;> norm_num
  rw [polynomialU_succ, h1]
  rw [sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by
    simp only [mul_add, map_add]
    abel)]
  rw [sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
  norm_num
  simp only [← C_mul_X_pow_eq_monomial]
  ext k
  norm_num [coeff_C_mul, coeff_sub, coeff_add, coeff_X_pow]
  split_ifs <;> norm_num

/-- The Debye polynomial has exact degree `3n`, including `n=0`.
Olver, Chapter 10, §7, p. 375. -/
theorem natDegree_polynomialU (n : ℕ) : (polynomialU n).natDegree = 3 * n := by
  have hp (m : ℕ) : polynomialU m ≠ 0 ∧ (polynomialU m).natDegree = 3 * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hcoeff : (polynomialU m).coeff (3 * m) ≠ 0 := by
        rw [← ih.2, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr ih.1
      have hmem : 3 * m ∈ (polynomialU m).support := mem_support_iff.mpr hcoeff
      have hbound : (polynomialU (m + 1)).natDegree ≤ 3 * (m + 1) := by
        rw [polynomialU_succ, Polynomial.sum_def]
        apply natDegree_sum_le_of_forall_le
        intro k hk
        have hkdeg := le_natDegree_of_mem_supp k hk
        rw [ih.2] at hkdeg
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · exact (natDegree_monomial_le _).trans (by omega)
        · exact (natDegree_monomial_le _).trans (by omega)
      have htop : (polynomialU (m + 1)).coeff (3 * (m + 1)) =
          -(((3 * m : ℕ) : ℚ) / 2 + 5 / (8 * ((3 * m : ℕ) + 3))) *
            (polynomialU m).coeff (3 * m) := by
        rw [polynomialU_succ, coeff_sum, Polynomial.sum_def]
        rw [Finset.sum_eq_single (3 * m)]
        · simp only [coeff_sub, coeff_monomial, Finsupp.single_apply]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          ring
        · intro k hk hkm
          have hkdeg := le_natDegree_of_mem_supp k hk
          rw [ih.2] at hkdeg
          simp only [coeff_sub, coeff_monomial, Finsupp.single_apply]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
        · exact fun hnot => (hnot hmem).elim
      have htopne : (polynomialU (m + 1)).coeff (3 * (m + 1)) ≠ 0 := by
        rw [htop]
        apply mul_ne_zero
        · apply neg_ne_zero.mpr
          apply ne_of_gt
          positivity
        · exact hcoeff
      refine ⟨?_, natDegree_eq_of_le_of_coeff_ne_zero hbound htopne⟩
      intro he
      exact htopne (by rw [he, coeff_zero])
  exact (hp n).2

end DLMF.Bessel.Debye

namespace DLMF.Bessel

/-- The all-orders Debye expansion for the modified first kind is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E3 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_besselI_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * Real.pi * ν) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp (-(ν : ℂ) * Debye.phase z) * besselI (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  sorry

/-- The all-orders Debye expansion for the modified second kind is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E4 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_besselK_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * ν / Real.pi) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * besselK (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  sorry

/-- The all-orders Debye expansion for the modified first-kind derivative is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E5 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_deriv_besselI_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * Real.pi * ν) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
          exp (-(ν : ℂ) * Debye.phase z) * deriv (besselI (ν : ℂ)) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, Debye.coefficientV n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  sorry

/-- The all-orders Debye expansion for the modified second-kind derivative is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E6 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_deriv_besselK_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖-(Real.sqrt (2 * ν / Real.pi) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * deriv (besselK (ν : ℂ)) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientV n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  sorry

end DLMF.Bessel
