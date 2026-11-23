/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Binomial substitution in formal power series

The binomial series of exponent `-1/2` at a product with constant coefficient one
factors into the corresponding binomial series of its linear factors. A multinomial
formula gives the coefficients when the inner series is a finite sum of positive-degree
monomials. The finite coefficient formula for substitution is from TauCeti's
`PowerSeries.coeff_subst_eq_sum_range`.

## Main results

* `PowerSeries.binomialSeries_neg_half_subst_prod_one_sub_monomial`: inverse square
  roots of finite products of linear factors.
* `PowerSeries.coeff_subst_sum_monomial_succ`: coefficients of a substitution indexed by
  the total degree of a monomial product.
-/

public noncomputable section

open scoped PowerSeries

namespace PowerSeries

/-- The inverse square root of a finite product of linear factors with constant coefficient
one equals the product of their inverse square roots, as formal power series. -/
theorem binomialSeries_neg_half_subst_prod_one_sub_monomial {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (z : Fin n → K) :
    let p : K⟦X⟧ := ∏ j, (1 - monomial 1 (z j))
    let b := PowerSeries.binomialSeries K (-(1 / 2) : K)
    b.subst (p - 1) = ∏ j, rescale (-z j) b := by
  intro p b
  let q : K⟦X⟧ := ∏ j, rescale (-z j) b
  have hp : p.constantCoeff = 1 := by
    simp only [p, map_prod, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply,
      coeff_monomial, Nat.zero_ne_one, ite_false, sub_zero, Finset.prod_const_one]
  have hz : (p - 1).constantCoeff = 0 := by rw [map_sub, hp, map_one, sub_self]
  have hsub : HasSubst (p - 1) := HasSubst.of_constantCoeff_zero hz
  have hb : b ^ 2 * (1 + X) = 1 := by
    have hOne : PowerSeries.binomialSeries K (1 : K) = 1 + X := by
      simpa only [Nat.cast_one, pow_one] using binomialSeries_nat (R := K) (A := K) 1
    dsimp only [b]
    rw [pow_two, ← binomialSeries_add, ← hOne, ← binomialSeries_add]
    convert binomialSeries_zero (R := K) (A := K) using 1; norm_num
  have hL : (b.subst (p - 1)) ^ 2 * p = 1 := by
    have h := congrArg (substAlgHom (R := K) hsub) hb
    have he : 1 + (p - 1) = p := by abel
    simpa only [map_mul, map_pow, map_add, map_one, substAlgHom_X, he, coe_substAlgHom]
      using h
  have hR : q ^ 2 * p = 1 := by
    simp only [q, p, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    have h := congrArg (rescale (-z j)) hb
    simp only [map_mul, map_pow, map_add, map_one] at h
    simpa only [rescale_X, ← sub_eq_add_neg, monomial_eq_C_mul_X_pow, pow_one,
      map_neg, neg_mul] using h
  have hq : q.constantCoeff = 1 := by
    simp only [q, map_prod, ← coeff_zero_eq_constantCoeff_apply (rescale _ _),
      coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
      b, binomialSeries_constantCoeff, Finset.prod_const_one]
  have hne : p ≠ 0 := by intro hz; simp [hz] at hp
  have hs := mul_right_cancel₀ hne (hL.trans hR.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh | hh
  · exact hh
  · have h0 : PowerSeries.constantCoeff (b.subst (p - 1)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range b hz]
      simp [b]
    have hc := congrArg (PowerSeries.constantCoeff (R := K)) hh
    simp only [h0, map_neg, hq] at hc
    norm_num at hc


/-- The coefficient of degree `N` in a substitution by `∑ⱼ dⱼ X^{j+1}` is a sum over
multiplicities with `∑ⱼ (j+1)mⱼ = N`. -/
theorem coeff_subst_sum_monomial_succ {R : Type*} [CommRing R] {n : ℕ}
    (N : ℕ) (d : Fin n → R) (f : R⟦X⟧) :
    coeff N (f.subst (∑ j : Fin n, monomial ((j : ℕ) + 1) (d j))) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (N + 1)).filter
        (fun m => ∑ j : Fin n, ((j : ℕ) + 1) * m j = N),
        coeff (∑ j, m j) f * (Nat.multinomial Finset.univ m : R) * ∏ j, d j ^ m j := by
  classical
  let p : R⟦X⟧ := ∑ j : Fin n, monomial ((j : ℕ) + 1) (d j)
  have hp : p.constantCoeff = 0 := by
    simp only [p, map_sum, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial,
      Nat.zero_ne_add_one, ite_false, Finset.sum_const_zero]
  rw [coeff_subst_eq_sum_range f hp]
  let degree : (Fin n → ℕ) → ℕ := fun m => ∑ j : Fin n, ((j : ℕ) + 1) * m j
  let weight : (Fin n → ℕ) → ℕ := fun m => ∑ j, m j
  let S := (Fintype.piFinset fun _ : Fin n => Finset.range (N + 1)).filter
    (fun m => degree m = N)
  have weight_le_degree (m : Fin n → ℕ) : weight m ≤ degree m := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hfilter (M : ℕ) (hM : M ∈ Finset.range (N + 1)) :
      (Finset.piAntidiag (Finset.univ : Finset (Fin n)) M).filter (fun m => degree m = N) =
        S.filter (fun m => weight m = M) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      S, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨hm, hn⟩
      refine ⟨⟨fun j => ?_, hn⟩, hm⟩
      have hj : m j ≤ weight m := Finset.single_le_sum (f := m) (by simp) (by simp)
      rw [show weight m = M from hm] at hj
      exact hj.trans_lt (Finset.mem_range.mp hM)
    · rintro ⟨⟨_, hm⟩, h⟩
      exact ⟨h, hm⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (N + 1)) (g := weight)
    (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((weight_le_degree m).trans (le_of_eq (Finset.mem_filter.mp hm).2))))]
  refine Finset.sum_congr rfl fun M hM => ?_
  dsimp only [p]
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, smul_eq_mul, Finset.mul_sum, ← hfilter _ hM,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ j, m j = M := (Finset.mem_piAntidiag.mp hm).1
  have hD : ∑ j : Fin n, ((j : ℕ) + 1) * m j = degree m := rfl
  simp only [PowerSeries.monomial_pow, PowerSeries.prod_monomial, mul_comm (m _), hD, hw]
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, coeff_monomial]
  by_cases hd : degree m = N
  · rw [ite_eq_left hd, ite_eq_left hd.symm]
    ring
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd), mul_zero, mul_zero]

end PowerSeries

end
