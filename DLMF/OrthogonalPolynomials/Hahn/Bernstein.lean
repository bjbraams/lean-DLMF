/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import Mathlib.Data.Nat.Choose.Basic

import DLMF.OrthogonalPolynomials.Hahn.DiscreteSums
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner
import DLMF.OrthogonalPolynomials.Hahn.Orthogonality

/-!
# Hahn polynomials in a finite binomial form

The binomial form is convenient when the integer parameters come from
angular-momentum coordinates. Pascal's rule gives its forward difference;
the value at zero and DLMF 18.22.19 identify the normalization. Discrete
summation by parts with the shifted weights gives the squared norms in
`sum_hahnBernstein_mul`. Off the diagonal the result is Table 18.19.1.
-/

public noncomputable section

open Complex DLMF.Hypergeometric Finset

namespace DLMF.OrthogonalPolynomials

/-- The alternating inverse-factorial coefficient of the binomial Hahn form. -/
@[expose]
def hahnBernsteinCoefficient (α β n k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k / (((α + k).factorial : ℂ) * (β + n - k).factorial)

/-- The binomial form of the Hahn polynomial on the finite integer grid. -/
@[expose]
def hahnBernstein (α β N n x : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), hahnBernsteinCoefficient α β n k * x.choose k * (N - x).choose (n - k)

/-- Pascal’s identity in the first factor of the binomial product. -/
private theorem sum_binomial_pascal_left (A : ℕ → ℂ) (x y n : ℕ) :
    (∑ k ∈ range (n + 2), A k * (x + 1).choose k * y.choose (n + 1 - k)) =
      (∑ k ∈ range (n + 2), A k * x.choose k * y.choose (n + 1 - k)) +
        ∑ k ∈ range (n + 1), A (k + 1) * x.choose k * y.choose (n - k) := by
  rw [sum_range_succ' (fun k => A k * (x + 1).choose k * y.choose (n + 1 - k)) (n + 1),
    sum_range_succ' (fun k => A k * x.choose k * y.choose (n + 1 - k)) (n + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
  have h : (∑ k ∈ range (n + 1), A (k + 1) * (x + 1).choose (k + 1) *
        y.choose (n + 1 - (k + 1))) =
      (∑ k ∈ range (n + 1), A (k + 1) * x.choose (k + 1) * y.choose (n + 1 - (k + 1))) +
        ∑ k ∈ range (n + 1), A (k + 1) * x.choose k * y.choose (n - k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [h]
  ring

/-- Pascal’s identity in the second factor of the binomial product. -/
private theorem sum_binomial_pascal_right (A : ℕ → ℂ) (x y n : ℕ) :
    (∑ k ∈ range (n + 2), A k * x.choose k * (y + 1).choose (n + 1 - k)) =
      (∑ k ∈ range (n + 2), A k * x.choose k * y.choose (n + 1 - k)) +
        ∑ k ∈ range (n + 1), A k * x.choose k * y.choose (n - k) := by
  rw [sum_range_succ (fun k => A k * x.choose k * (y + 1).choose (n + 1 - k)) (n + 1),
    sum_range_succ (fun k => A k * x.choose k * y.choose (n + 1 - k)) (n + 1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h : (∑ k ∈ range (n + 1), A k * x.choose k * (y + 1).choose (n + 1 - k)) =
      (∑ k ∈ range (n + 1), A k * x.choose k * y.choose (n + 1 - k)) +
        ∑ k ∈ range (n + 1), A k * x.choose k * y.choose (n - k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h : n + 1 - k = n - k + 1 := by have := mem_range.mp hk; omega
    rw [h, Nat.choose_succ_succ', Nat.cast_add]
    ring
  rw [h]
  ring

/-- The coefficient difference raises both factorial offsets. -/
private theorem hahnBernsteinCoefficient_sub (α β n k : ℕ) (hk : k ≤ n) :
    hahnBernsteinCoefficient α β (n + 1) (k + 1) - hahnBernsteinCoefficient α β (n + 1) k =
      -((α : ℂ) + β + n + 2) * hahnBernsteinCoefficient (α + 1) (β + 1) n k := by
  unfold hahnBernsteinCoefficient
  rw [show α + (k + 1) = α + k + 1 by omega,
    show β + (n + 1) - (k + 1) = β + n - k by omega,
    show β + (n + 1) - k = (β + n - k) + 1 by omega,
    show α + 1 + k = α + k + 1 by omega,
    show β + 1 + n - k = (β + n - k) + 1 by omega,
    pow_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have ha : ((α + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : ((β + n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hα : (α : ℂ) + k + 1 ≠ 0 := by
    exact_mod_cast (show α + k + 1 ≠ 0 by omega)
  have hβ : ((β + n - k : ℕ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show β + n - k + 1 ≠ 0 by omega)
  field_simp [ha, hb, hα, hβ]
  have H : ((β + n - k : ℕ) : ℂ) = (β : ℂ) + n - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  rw [H]
  ring

/-- Taking a forward difference lowers the degree and raises both offsets. -/
private theorem hahnBernstein_sub (α β N n x : ℕ) (hx : x ≤ N) :
    hahnBernstein α β (N + 1) (n + 1) (x + 1) - hahnBernstein α β (N + 1) (n + 1) x =
      -((α : ℂ) + β + n + 2) * hahnBernstein (α + 1) (β + 1) N n x := by
  let A := hahnBernsteinCoefficient α β (n + 1)
  simp only [hahnBernstein, show (N + 1) - x = (N - x) + 1 by omega, Nat.add_sub_add_right]
  rw [sum_binomial_pascal_left A, sum_binomial_pascal_right A,
    add_sub_add_left_eq_sub, ← sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h := hahnBernsteinCoefficient_sub α β n k (by have := mem_range.mp hk; omega)
  have he :
      A (k + 1) * (x.choose k : ℂ) * (N - x).choose (n - k) -
        A k * x.choose k * (N - x).choose (n - k) =
        (A (k + 1) - A k) * x.choose k * (N - x).choose (n - k) := by ring
  rw [he, h]
  ring

/-- Only the zeroth term contributes at the left endpoint. -/
private theorem hahnBernstein_at_zero (α β N n : ℕ) :
    hahnBernstein α β N n 0 = (N.choose n : ℂ) / ((α.factorial : ℂ) * (β + n).factorial) := by
  unfold hahnBernstein
  rw [Finset.sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · simp [hahnBernsteinCoefficient, div_eq_mul_inv, mul_comm]
  · have hk' : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    obtain ⟨t, rfl⟩ := hk'
    simp [Nat.choose_zero_succ]

/-- The normalized hypergeometric Hahn polynomial is one at zero. -/
private theorem hahn_at_zero (α β : ℂ) (N n : ℕ) : hahn α β N n 0 = 1 := by
  rw [HahnRecurrence.hahn_eq_sum α β N n n le_rfl]
  rw [Finset.sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · simp [HahnRecurrence.hahnCoefficient, HahnRecurrence.dualBasis, pochhammer_zero]
  · have hk' : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    obtain ⟨t, rfl⟩ := hk'
    simp

/-- The degree-zero polynomial is constant. -/
private theorem hahnBernstein_zero_degree (α β N x : ℕ) :
    hahnBernstein α β N 0 x =
      (N.choose 0 : ℂ) / ((α.factorial : ℂ) * (β + 0).factorial) * hahn α β N 0 x := by
  simp [hahnBernstein, hahnBernsteinCoefficient, hahn, terminatingHypergeometric, pochhammer_zero]

/-- The normalization changes by the successive binomial-coefficient ratio. -/
private theorem hahnBernstein_scale (α β N n : ℕ) :
    ((N + 1).choose (n + 1) : ℂ) / (α.factorial * (β + (n + 1)).factorial) *
        (((n : ℂ) + 1) / (((α : ℂ) + 1) * ((N : ℂ) + 1))) =
      (N.choose n : ℂ) / ((α + 1).factorial * (β + 1 + n).factorial) := by
  have ha : (α.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : ((β + n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha1 : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast α.succ_ne_zero
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
  have he : ((N + 1).choose (n + 1) : ℂ) * (n + 1) = ((N : ℂ) + 1) * (N.choose n) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N n).symm
  rw [show β + (n + 1) = β + n + 1 by omega,
    show β + 1 + n = β + n + 1 by omega, Nat.factorial_succ α]
  push_cast
  field_simp [ha, hb, ha1, hN1]
  linear_combination he

/-- The binomial form and the Hahn polynomial have the same normalized difference. -/
theorem hahnBernstein_eq_hahn (α β N n x : ℕ) (hn : n ≤ N) (hx : x ≤ N) :
    hahnBernstein α β N n x =
      (N.choose n : ℂ) / ((α.factorial : ℂ) * (β + n).factorial) * hahn α β N n x := by
  induction n generalizing α β N x with
  | zero => exact hahnBernstein_zero_degree α β N x
  | succ n ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hn' : n ≤ N := by omega
    let C : ℂ := ((N + 1).choose (n + 1) : ℂ) / ((α.factorial : ℂ) * (β + (n + 1)).factorial)
    let C' : ℂ := (N.choose n : ℂ) / (((α + 1).factorial : ℂ) * (β + 1 + n).factorial)
    have hC : C * (((n : ℂ) + 1) / (((α : ℂ) + 1) * ((N : ℂ) + 1))) = C' :=
      hahnBernstein_scale α β N n
    change hahnBernstein α β (N + 1) (n + 1) x = C * hahn α β (N + 1) (n + 1) (x : ℂ)
    induction x with
    | zero => rw [Nat.cast_zero, hahn_at_zero, mul_one, hahnBernstein_at_zero]
    | succ x hprev =>
      have hx' : x ≤ N := by omega
      have h := hahnBernstein_sub α β N n x hx'
      rw [ih (α + 1) (β + 1) N x hn' hx'] at h
      push_cast at h
      have hα : -1 < (α : ℂ).re := by
        simp only [natCast_re]
        have H : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
        linarith
      have hf := hahn_forward_difference (α := (α : ℂ)) (β := (β : ℂ))
        (N := N) (n := n) hα (x : ℂ)
      rw [hprev (by omega)] at h
      have hprod :
          C * (-(((n + 1 : ℕ) : ℂ) * (n + (α : ℂ) + β + 2)) /
            (((α : ℂ) + 1) * ((N + 1 : ℕ) : ℂ))) =
          -((α : ℂ) + β + n + 2) * C' := by
        push_cast
        calc
          _ = -((α : ℂ) + β + n + 2) *
              (C * (((n : ℂ) + 1) / (((α : ℂ) + 1) * ((N : ℂ) + 1)))) := by ring
          _ = _ := by rw [hC]
      push_cast at hprod
      have hcon := congrArg (fun w : ℂ => C * w) hf
      rw [mul_sub, ← mul_assoc, hprod] at hcon
      push_cast
      linear_combination h - hcon

/-- The Hahn weight with its two parameter factorials included. -/
@[expose]
def hahnRawWeight (α β N x : ℕ) : ℂ :=
  ((α + x).factorial : ℂ) * (β + N - x).factorial / (x.factorial * (N - x).factorial)

/-- A forward difference factor shifts the Hahn weight. -/
private theorem hahnRawWeight_mul_birth (α β N x : ℕ) (hx : x ≤ N) :
    hahnRawWeight α β (N + 1) x * (((x : ℂ) + α + 1) * (N + 1 - x)) =
      hahnRawWeight (α + 1) (β + 1) N x := by
  unfold hahnRawWeight
  rw [show N + 1 - x = (N - x) + 1 by omega,
    show α + 1 + x = α + x + 1 by omega, show β + (N + 1) - x = β + 1 + N - x by omega,
    Nat.factorial_succ (N - x), Nat.factorial_succ (α + x)]
  push_cast
  have he : ((N - x : ℕ) : ℂ) = (N : ℂ) - x := Nat.cast_sub hx
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : ((N - x : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (N - x).succ_ne_zero
  field_simp [hf, hn]
  rw [he]
  ring

/-- The backward difference factor obeys the same shifted-weight relation. -/
private theorem hahnRawWeight_mul_death (α β N x : ℕ) (hx : x ≤ N) :
    hahnRawWeight α β (N + 1) (x + 1) * (((x : ℂ) + 1) * (N + 1 + β + 1 - (x + 1))) =
      hahnRawWeight (α + 1) (β + 1) N x := by
  unfold hahnRawWeight
  rw [show α + (x + 1) = α + 1 + x by omega, Nat.add_sub_add_right,
    show β + (N + 1) - (x + 1) = β + N - x by omega,
    show β + 1 + N - x = (β + N - x) + 1 by omega,
    Nat.factorial_succ x, Nat.factorial_succ (β + N - x)]
  push_cast
  have he : ((β + N - x : ℕ) : ℂ) = (β : ℂ) + N - x := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast x.succ_ne_zero
  field_simp [hf, hn]
  rw [he]
  ring

/-- The squared norm of the binomial Hahn form on the finite grid. -/
private def hahnBernsteinNorm (α β N n : ℕ) : ℂ :=
  ∑ x ∈ range (N + 1), hahnRawWeight α β N x * hahnBernstein α β N n x ^ 2

/-- The factorial formula for the squared norm in the binomial normalization. -/
@[expose]
def hahnBernsteinNormFactorial (α β N n : ℕ) : ℂ :=
  ((α + β + N + n + 1).factorial : ℂ) /
    (((α + β + 2 * n + 1 : ℕ) : ℂ) * (α + β + n).factorial * n.factorial *
      (N - n).factorial * (α + n).factorial * (β + n).factorial)

/-- Summation by parts lowers the degree in the squared norm. -/
private theorem hahnBernsteinNorm_step (α β N n : ℕ) (hn : n ≤ N) :
    (((n : ℂ) + 1) * hahnBernsteinNorm α β (N + 1) (n + 1)) =
      ((α : ℂ) + β + n + 2) * hahnBernsteinNorm (α + 1) (β + 1) N n := by
  let c : ℂ := (α : ℂ) + β + n + 2
  let w := hahnRawWeight α β (N + 1)
  let B (z : ℂ) := (z + α + 1) * (N + 1 - z)
  let D (z : ℂ) := z * (N + 1 + β + 1 - z)
  let C : ℂ := ((N + 1).choose (n + 1) : ℂ) / ((α.factorial : ℂ) * (β + (n + 1)).factorial)
  let f (z : ℂ) := C * hahn α β (N + 1) (n + 1) z
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (show α + β + n + 2 ≠ 0 by omega)
  have hB : B ((N + 1 : ℕ) : ℂ) = 0 := by simp [B]
  have hD : D 0 = 0 := by simp [D]
  have hP (x : ℕ) (hx : x < N + 1) : w (x + 1) * D ((x : ℂ) + 1) = w x * B x :=
    (hahnRawWeight_mul_death α β N x (by omega)).trans
      (hahnRawWeight_mul_birth α β N x (by omega)).symm
  have h := DiscreteOrthogonality.sum_range_mul_differenceOperator (N + 1) w B D f f hD hB hP
  have hf (x : ℕ) (hx : x ≤ N + 1) : f x = hahnBernstein α β (N + 1) (n + 1) x :=
    (hahnBernstein_eq_hahn α β (N + 1) (n + 1) x (by omega) hx).symm
  have hE (x : ℂ) : DiscreteOrthogonality.differenceOperator B D f x = -((n + 1) * c) * f x := by
    have hα : -1 < (α : ℂ).re := by
      simp only [natCast_re]
      have hα0 : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
      linarith
    have H := hahn_difference_equation (α := (α : ℂ)) (β := (β : ℂ))
      (N := N + 1) (n := n + 1) hα (by omega) x
    simp only [DiscreteOrthogonality.differenceOperator, B, D, f, c]
    push_cast at H
    linear_combination -C * H
  have hLeft : (∑ x ∈ range (N + 1 + 1), w x * f x *
      DiscreteOrthogonality.differenceOperator B D f x) =
        -((n + 1) * c) * hahnBernsteinNorm α β (N + 1) (n + 1) := by
    rw [hahnBernsteinNorm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hE, hf x (by have := mem_range.mp hx; omega)]
    unfold w
    ring
  have hRight :
      (∑ x ∈ range (N + 1), w x * B x * (f ((x : ℂ) + 1) - f x) *
        (f ((x : ℂ) + 1) - f x)) = c ^ 2 * hahnBernsteinNorm (α + 1) (β + 1) N n := by
    rw [hahnBernsteinNorm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x ≤ N := by have := mem_range.mp hx; omega
    rw [show w x * B x = hahnRawWeight (α + 1) (β + 1) N x from
      hahnRawWeight_mul_birth α β N x hx', ← Nat.cast_succ, hf (x + 1) (by omega),
      hf x (by omega), hahnBernstein_sub α β N n x hx']
    unfold c
    ring
  rw [hLeft, hRight] at h
  apply mul_left_cancel₀ hc
  linear_combination -h

/-- A natural rising factorial is the quotient of two factorials. -/
private theorem pochhammer_add_nat_one_mul_factorial (n k : ℕ) :
    pochhammer ((n : ℂ) + 1) k * n.factorial = ((n + k).factorial : ℂ) := by
  rw [pochhammer, ← Nat.cast_one, ← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial,
    ← Nat.cast_mul, mul_comm, Nat.factorial_mul_ascFactorial]

/-- The factorial weight is a constant multiple of the Pochhammer weight. -/
private theorem hahnRawWeight_eq (α β N x : ℕ) (hx : x ≤ N) :
    hahnRawWeight α β N x = ((α.factorial : ℂ) * β.factorial) *
      (pochhammer ((α : ℂ) + 1) x * pochhammer ((β : ℂ) + 1) (N - x) /
        ((x.factorial : ℂ) * (N - x).factorial)) := by
  have he : β + N - x = β + (N - x) := by omega
  rw [hahnRawWeight, he, ← pochhammer_add_nat_one_mul_factorial α x,
    ← pochhammer_add_nat_one_mul_factorial β (N - x)]
  ring

/-- The constant Hahn form uses the total mass of the weight. -/
private theorem hahnBernsteinNorm_zero_degree (α β N : ℕ) :
    hahnBernsteinNorm α β N 0 = hahnBernsteinNormFactorial α β N 0 := by
  have he : ∀ x ≤ N, hahnBernstein α β N 0 x = ((α.factorial : ℂ) * β.factorial)⁻¹ := by
    intro x _
    simp [hahnBernstein, hahnBernsteinCoefficient]
  have hraw : (∑ x ∈ range (N + 1), hahnRawWeight α β N x) =
      ((α.factorial : ℂ) * β.factorial) * (pochhammer ((α : ℂ) + β + 2) N / N.factorial) := by
    rw [← hahn_weight_sum, mul_sum]
    exact sum_congr rfl fun x hx => hahnRawWeight_eq α β N x (by have := mem_range.mp hx; omega)
  have hS : hahnBernsteinNorm α β N 0 =
      (((α.factorial : ℂ) * β.factorial)⁻¹) ^ 2 * ∑ x ∈ range (N + 1), hahnRawWeight α β N x := by
    rw [hahnBernsteinNorm, mul_sum]
    exact sum_congr rfl fun x hx => by rw [he x (by have := mem_range.mp hx; omega), mul_comm]
  rw [hS, hraw, hahnBernsteinNormFactorial]
  have H := pochhammer_add_nat_one_mul_factorial (α + β + 1) N
  push_cast at H
  rw [show α + β + 1 + N = α + β + N + 1 by omega, Nat.factorial_succ (α + β)] at H
  push_cast at H
  simp only [add_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero]
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (α : ℂ) + β + 1 ≠ 0 := by exact_mod_cast (show α + β + 1 ≠ 0 by omega)
  push_cast
  field_simp [hf, h1]
  rw [show (α : ℂ) + β + 1 + 1 = α + β + 2 by ring] at H
  linear_combination H

/-- The factorial norm satisfies the same recurrence as summation by parts. -/
private theorem hahnBernsteinNormFactorial_step (α β N n : ℕ) :
    ((n : ℂ) + 1) * hahnBernsteinNormFactorial α β (N + 1) (n + 1) =
      ((α : ℂ) + β + n + 2) * hahnBernsteinNormFactorial (α + 1) (β + 1) N n := by
  unfold hahnBernsteinNormFactorial
  rw [show α + (n + 1) = α + 1 + n by omega,
    show β + (n + 1) = β + 1 + n by omega,
    show α + β + (N + 1) + (n + 1) + 1 = α + 1 + (β + 1) + N + n + 1 by omega,
    show α + β + 2 * (n + 1) + 1 = α + 1 + (β + 1) + 2 * n + 1 by omega,
    show α + 1 + (β + 1) + n = (α + β + (n + 1)) + 1 by omega,
    Nat.factorial_succ (α + β + (n + 1)), Nat.factorial_succ n, Nat.add_sub_add_right]
  push_cast
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hα : (α : ℂ) + β + (n + 1) + 1 ≠ 0 := by
    exact_mod_cast (show α + β + (n + 1) + 1 ≠ 0 by omega)
  have hδ : (α : ℂ) + 1 + ((β : ℂ) + 1) + 2 * n + 1 ≠ 0 := by
    exact_mod_cast (show α + 1 + (β + 1) + 2 * n + 1 ≠ 0 by omega)
  field_simp [hf, hn, hα, hδ]
  ring

/-- The squared norm is the factorial expression on the full degree range. -/
private theorem hahnBernsteinNorm_eq (α β N n : ℕ) (hn : n ≤ N) :
    hahnBernsteinNorm α β N n = hahnBernsteinNormFactorial α β N n := by
  induction n generalizing α β N with
  | zero => exact hahnBernsteinNorm_zero_degree α β N
  | succ n ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have H := hahnBernsteinNorm_step α β N n (by omega)
    rw [ih (α + 1) (β + 1) N (by omega), ← hahnBernsteinNormFactorial_step α β N n] at H
    exact mul_left_cancel₀ (by exact_mod_cast n.succ_ne_zero : (n : ℂ) + 1 ≠ 0) H

/-- The binomial Hahn forms are orthogonal with the factorial squared norms. -/
theorem sum_hahnBernstein_mul (α β N m n : ℕ) (hm : m ≤ N) (hn : n ≤ N) :
    (∑ x ∈ range (N + 1), hahnRawWeight α β N x * hahnBernstein α β N m x *
      hahnBernstein α β N n x) = if m = n then hahnBernsteinNormFactorial α β N m else 0 := by
  by_cases h : m = n
  · subst n
    rw [ite_eq_left rfl, ← hahnBernsteinNorm_eq α β N m hm, hahnBernsteinNorm]
    refine sum_congr rfl fun x _ => ?_
    ring
  · rw [ite_eq_right h]
    let C (k : ℕ) : ℂ := (N.choose k : ℂ) / (((α.factorial : ℕ) : ℂ) * (β + k).factorial)
    let w (x : ℕ) : ℂ := pochhammer ((α : ℂ) + 1) x * pochhammer ((β : ℂ) + 1) (N - x) /
      (x.factorial * (N - x).factorial)
    have hα : (-1 : ℝ) < α := by have H : 0 ≤ (α : ℝ) := Nat.cast_nonneg _; linarith
    have hβ : (-1 : ℝ) < β := by have H : 0 ≤ (β : ℝ) := Nat.cast_nonneg _; linarith
    have H := hahn_orthogonal hα hβ hm hn h
    push_cast at H
    have h0 : (∑ x ∈ range (N + 1), hahn α β N m x * hahn α β N n x * w x) = 0 := by
      convert H using 1
      unfold w
      exact sum_congr rfl fun x _ => by ring
    let K : ℂ := ((α.factorial : ℂ) * β.factorial) * C m * C n
    have hsum : (∑ x ∈ range (N + 1), hahnRawWeight α β N x * hahnBernstein α β N m x *
        hahnBernstein α β N n x) =
        K * ∑ x ∈ range (N + 1), hahn α β N m x * hahn α β N n x * w x := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x ≤ N := by have := mem_range.mp hx; omega
      rw [hahnRawWeight_eq α β N x hx', hahnBernstein_eq_hahn α β N m x hm hx',
        hahnBernstein_eq_hahn α β N n x hn hx']
      unfold K w C
      ring
    rw [hsum, h0, mul_zero]

end DLMF.OrthogonalPolynomials
