/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Dyson and Morris constant-term identities

Andrews, Askey and Roy, *Special Functions*, Theorems 8.8.1–8.8.2,
pp. 426–428. A finite multivariate Laurent
polynomial is represented by the canonical additive monoid algebra of finitely
supported integer exponent vectors. The coefficient at the zero vector is its
constant term; no convergence or formal infinite expansion is involved.
-/

public noncomputable section

open Finset
open scoped Classical Pointwise

namespace DysonConstantTerm

open AddMonoidAlgebra

variable {K : Type*} [Field K]

private abbrev Laurent (n : ℕ) := AddMonoidAlgebra K (Fin n →₀ ℤ)

private def variableExponent {n : ℕ} (i : Fin n) : Fin n →₀ ℤ := Finsupp.single i 1

private def factor {n : ℕ} (i j : Fin n) : Laurent (K := K) n :=
  if i = j then 1 else 1 - single (variableExponent i - variableExponent j) 1

private def row {n : ℕ} (i : Fin n) : Laurent (K := K) n := ∏ j : Fin n, factor i j

private def product {n : ℕ} (a : Fin n → ℕ) : Laurent (K := K) n :=
  ∏ i : Fin n, row i ^ a i

private theorem single_ne_zero {n : ℕ} (v : Fin n →₀ ℤ) :
    (single v 1 : Laurent (K := K) n) ≠ 0 := by
  intro h
  have he := congrArg (fun f : Laurent (K := K) n => f.coeff v) h
  simp at he

private theorem variableMonomials_injective {n : ℕ} :
    Function.Injective (fun i : Fin n => (single (variableExponent i) 1 : Laurent (K := K) n)) := by
  intro i j h
  by_contra hne
  have hv : variableExponent i ≠ variableExponent j := by
    intro he
    have hc := congrArg (fun v : Fin n →₀ ℤ => v i) he
    simp [variableExponent, Ne.symm hne] at hc
  have hc := congrArg (fun f : Laurent (K := K) n => f.coeff (variableExponent i)) h
  simp [hv.symm] at hc

private theorem sum_inv_map_row {n : ℕ} (hn : 0 < n) :
    let ψ := algebraMap (Laurent (K := K) n) (FractionRing (Laurent (K := K) n))
    (∑ i : Fin n, (ψ (row i))⁻¹) = 1 ∧ ∀ i : Fin n, ψ (row i) ≠ 0 := by
  intro ψ
  -- Evaluate the Lagrange basis at zero in the fraction field of the Laurent polynomial ring.
  let v : Fin n → FractionRing (Laurent (K := K) n) :=
    fun i => ψ (single (variableExponent i) 1)
  have hv0 (i : Fin n) : v i ≠ 0 := fun h =>
    single_ne_zero _ (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hvinj : Function.Injective v := fun _ _ h => variableMonomials_injective
    (IsFractionRing.injective _ _ h)
  have hquot (i j : Fin n) :
      ψ (single (variableExponent i - variableExponent j) 1) = v i / v j := by
    apply (eq_div_iff (hv0 j)).2
    change ψ (single (variableExponent i - variableExponent j) 1) *
      ψ (single (variableExponent j) 1) = ψ (single (variableExponent i) 1)
    rw [← map_mul, single_mul_single, sub_add_cancel, one_mul]
  have hrow (i : Fin n) : ψ (row i) =
      ∏ j ∈ univ.erase i, (1 - v i / v j) := by
    rw [row, ← mul_prod_erase _ _ (mem_univ i), map_mul, factor, ite_eq_left rfl,
      map_one, one_mul, map_prod]
    refine prod_congr rfl fun j hj => ?_
    have hij := (ne_of_mem_erase hj).symm
    rw [factor, ite_eq_right hij, map_sub, map_one, hquot]
  have hvdiv (i j : Fin n) (hij : i ≠ j) : 1 - v i / v j ≠ 0 := by
    intro h
    have he := (eq_div_iff (hv0 j)).1 (sub_eq_zero.mp h)
    exact hij (hvinj (by simpa using he.symm))
  refine ⟨?_, fun i => by
    rw [hrow]
    exact prod_ne_zero_iff.mpr (fun j hj => hvdiv i j (ne_of_mem_erase hj).symm)⟩
  have hsum := Lagrange.sum_basis hvinj.injOn
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  have h0 := congrArg (Polynomial.eval 0) hsum
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h0
  rw [← h0]
  refine sum_congr rfl fun i _ => ?_
  rw [hrow, ← prod_inv_distrib, Lagrange.basis, Polynomial.eval_prod]
  refine prod_congr rfl fun j hj => ?_
  have hne := sub_ne_zero.mpr (hvinj.ne (ne_of_mem_erase hj).symm)
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hne' := sub_ne_zero.mpr (hvinj.ne (ne_of_mem_erase hj))
  field_simp [hv0 j, hne, hne']
  ring

private theorem product_update_mul_row {n : ℕ} (a : Fin n → ℕ) {i : Fin n} (hi : 0 < a i) :
    product (K := K) (Function.update a i (a i - 1)) * row i = product a := by
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  have heq : ∏ j ∈ univ.erase i, row j ^ Function.update a i (a i - 1) j =
      ∏ j ∈ univ.erase i, row (K := K) j ^ a j := by
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [heq, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hi]

private theorem product_eq_sum_update {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) :
    product (K := K) a = ∑ i, product (Function.update a i (a i - 1)) := by
  let ψ := algebraMap (Laurent (K := K) n) (FractionRing (Laurent (K := K) n))
  have hs := sum_inv_map_row (K := K) hn
  apply IsFractionRing.injective (Laurent (K := K) n) (FractionRing (Laurent (K := K) n))
  change ψ (product a) = ψ (∑ i, product (Function.update a i (a i - 1)))
  rw [map_sum, ← one_mul (ψ (product a)), ← hs.1, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← div_eq_mul_inv, eq_comm, eq_div_iff (hs.2 i), ← map_mul]
  exact congrArg ψ (product_update_mul_row a (ha i))

/-- Every nonconstant monomial has strictly negative degree in the removed variable. -/
private def NegativeDegree {n : ℕ} (k : Fin n) (p : Laurent (K := K) n) : Prop :=
  ∀ m ∈ p.coeff.support, m = 0 ∨ m k < 0

private theorem negativeDegree_one {n : ℕ} (k : Fin n) :
    NegativeDegree k (1 : Laurent (K := K) n) := by
  intro m hm
  left
  simpa [AddMonoidAlgebra.one_def] using hm

private theorem negativeDegree_mul {n : ℕ} {k : Fin n} {p q : Laurent (K := K) n}
    (hp : NegativeDegree k p) (hq : NegativeDegree k q) :
    NegativeDegree k (p * q) := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset p q hm)
  rcases hp x hx with rfl | hx' <;> rcases hq y hy with rfl | hy'
  · simp
  · exact Or.inr (by simpa using hy')
  · exact Or.inr (by simpa using hx')
  · exact Or.inr (by simp only [Finsupp.add_apply]; omega)

private theorem negativeDegree_factor {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    NegativeDegree k (factor (K := K) i k) := by
  intro m hm
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right
    have hm' : m = variableExponent i - variableExponent k := by
      by_contra h
      rw [Finsupp.mem_support_iff] at hm
      apply hm
      simp [factor, hik, AddMonoidAlgebra.one_def, Ne.symm hm0, Ne.symm h]
    rw [hm']
    simp [variableExponent, hik.symm]

private theorem coeff_zero_mul_of_negativeDegree {n : ℕ} {k : Fin n}
    {p q : Laurent (K := K) n} (hp : ∀ m ∈ p.coeff.support, m k = 0)
    (hq : NegativeDegree k q) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  have uniq : UniqueAdd p.coeff.support q.coeff.support 0 0 := by
    intro x y hx hy he
    have hdeg := congrArg (fun m : Fin n →₀ ℤ => m k) he
    simp only [Finsupp.add_apply, hp x hx, zero_add, Finsupp.zero_apply] at hdeg
    have hy0 : y = 0 := (hq y hy).resolve_right (by rw [hdeg]; exact lt_irrefl _)
    subst y
    simpa using he
  simpa using coeff_mul_add_of_uniqueAdd uniq

private theorem coeff_zero_mul_negativeDegrees {n : ℕ} {k : Fin n}
    {p q : Laurent (K := K) n} (hp : NegativeDegree k p) (hq : NegativeDegree k q) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  have uniq : UniqueAdd p.coeff.support q.coeff.support 0 0 := by
    intro x y hx hy he
    have hdeg := congrArg (fun m : Fin n →₀ ℤ => m k) he
    simp only [Finsupp.add_apply, Finsupp.zero_apply, add_zero] at hdeg
    rcases hp x hx with rfl | hneg <;> rcases hq y hy with rfl | hneg'
    · simp
    · simp only [Finsupp.zero_apply, zero_add] at hdeg
      omega
    · simp only [Finsupp.zero_apply, add_zero] at hdeg
      omega
    · omega
  simpa using coeff_mul_add_of_uniqueAdd uniq

private theorem support_and_coeff_zero_factor {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    NegativeDegree k (factor (K := K) i k) ∧ (factor (K := K) i k).coeff 0 = 1 := by
  refine ⟨negativeDegree_factor hik, ?_⟩
  have hne : variableExponent i - variableExponent k ≠ 0 := by
    intro h
    have := congrArg (fun m : Fin n →₀ ℤ => m k) h
    simp [variableExponent, hik.symm] at this
  simp [factor, hik, AddMonoidAlgebra.one_def, hne.symm]

private theorem support_and_coeff_zero_pow {n : ℕ} {k : Fin n} {p : Laurent (K := K) n}
    (hp : NegativeDegree k p ∧ p.coeff 0 = 1) (m : ℕ) :
    NegativeDegree k (p ^ m) ∧ (p ^ m).coeff 0 = 1 := by
  induction m with
  | zero => exact ⟨by simpa only [pow_zero] using negativeDegree_one k, by simp [one_def]⟩
  | succ m hm =>
    rw [pow_succ]
    exact ⟨negativeDegree_mul hm.1 hp.1, by rw [coeff_zero_mul_negativeDegrees hm.1 hp.1,
      hm.2, hp.2, one_mul]⟩

private theorem support_and_coeff_zero_prod {ι : Type*} {n : ℕ} {k : Fin n}
    (S : Finset ι) (p : ι → Laurent (K := K) n)
    (hp : ∀ i ∈ S, NegativeDegree k (p i) ∧ (p i).coeff 0 = 1) :
    NegativeDegree k (∏ i ∈ S, p i) ∧ (∏ i ∈ S, p i).coeff 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simpa only [prod_empty] using negativeDegree_one k, by simp [one_def]⟩
  | insert i S hi ih =>
    rw [prod_insert hi]
    have hpi := hp i (mem_insert_self i S)
    have hS := ih (fun j hj => hp j (mem_insert_of_mem hj))
    exact ⟨negativeDegree_mul hpi.1 hS.1, by rw [coeff_zero_mul_negativeDegrees hpi.1 hS.1,
      hpi.2, hS.2, one_mul]⟩

private theorem coeff_zero_product_of_eq_zero {n : ℕ} (a : Fin (n + 1) → ℕ)
    {k : Fin (n + 1)} (hk : a k = 0) :
    (product (K := K) a).coeff 0 = (product (K := K) (a ∘ k.succAbove)).coeff 0 := by
  -- The factors with the removed variable in the denominator have only negative degrees there,
  -- apart from their constant term one.
  let ρ := mapDomainRingHom K (Finsupp.embDomain.addMonoidHom (M := ℤ) k.succAboveEmb)
  let A := ρ (product (K := K) (a ∘ k.succAbove))
  let B : Laurent (K := K) (n + 1) :=
    ∏ i : Fin n, factor (k.succAbove i) k ^ a (k.succAbove i)
  have hfactor (i j : Fin n) :
      ρ (factor (K := K) i j) = factor (K := K) (k.succAbove i) (k.succAbove j) := by
    by_cases h : i = j
    · subst j
      simp [factor]
    have hij := k.succAboveEmb.injective.ne h
    rw [factor, ite_eq_right h, factor,
      ite_eq_right (show k.succAbove i ≠ k.succAbove j from hij), map_sub, map_one]
    rw [show ρ (single (variableExponent i - variableExponent j) 1) =
        single (Finsupp.embDomain.addMonoidHom (M := ℤ) k.succAboveEmb
          (variableExponent i - variableExponent j)) 1 by
      exact mapDomain_single]
    rw [map_sub]
    simp [variableExponent]
  have hA : A = ∏ i : Fin n, (∏ j : Fin n, factor (k.succAbove i) (k.succAbove j)) ^
      a (k.succAbove i) := by
    simp [A, product, row, hfactor]
  have hAB : product (K := K) a = A * B := by
    rw [product, Fin.prod_univ_succAbove _ k, hk, pow_zero, one_mul, hA]
    unfold B
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [row, Fin.prod_univ_succAbove _ k, mul_pow, mul_comm]
  have hB := support_and_coeff_zero_prod (k := k) univ
    (fun i : Fin n => factor (K := K) (k.succAbove i) k ^ a (k.succAbove i))
    (fun i _ => support_and_coeff_zero_pow (support_and_coeff_zero_factor (k.succAbove_ne i)) _)
  let emb : (Fin n →₀ ℤ) ↪ (Fin (n + 1) →₀ ℤ) :=
    ⟨Finsupp.embDomain k.succAboveEmb, Finsupp.embDomain_injective _⟩
  have hc : A.coeff = Finsupp.embDomain emb (product (K := K) (a ∘ k.succAbove)).coeff := by
    rw [Finsupp.embDomain_eq_mapDomain]
    simp only [A, ρ, mapDomainRingHom_apply, coeff_mapDomain]
    rfl
  have hAdeg : ∀ m ∈ A.coeff.support, m k = 0 := by
    intro m hm
    rw [hc, Finsupp.support_embDomain] at hm
    obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hm
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨i, hi⟩
    exact k.succAbove_ne i hi
  rw [hAB, coeff_zero_mul_of_negativeDegree hAdeg hB.1, show B.coeff 0 = 1 from hB.2, mul_one, hc]
  have he : emb (0 : Fin n →₀ ℤ) = 0 := Finsupp.embDomain_zero _
  rw [← he, Finsupp.embDomain_apply_self]

private def multinomial {n : ℕ} (a : Fin n → ℕ) : K :=
  ((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)

private theorem multinomial_of_eq_zero {n : ℕ} (a : Fin (n + 1) → ℕ) {k : Fin (n + 1)}
    (hk : a k = 0) : multinomial (K := K) a = multinomial (K := K) (a ∘ k.succAbove) := by
  rw [multinomial, multinomial, Fin.sum_univ_succAbove _ k, Fin.prod_univ_succAbove _ k, hk]
  simp

private theorem update_sum_add_one {n : ℕ} (a : Fin n → ℕ) {i : Fin n} (hi : 0 < a i) :
    (∑ j, Function.update a i (a i - 1) j) + 1 = ∑ j, a j := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  have hsum : ∑ j ∈ univ.erase i, Function.update a i (a i - 1) j = ∑ j ∈ univ.erase i, a j :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  rw [hsum]
  omega

private theorem update_factorial_product {n : ℕ} (a : Fin n → ℕ) {i : Fin n} (hi : 0 < a i) :
    (∏ j, ((Function.update a i (a i - 1) j).factorial : K)) * a i =
      ∏ j, ((a j).factorial : K) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  have hprod : ∏ j ∈ univ.erase i, ((Function.update a i (a i - 1) j).factorial : K) =
      ∏ j ∈ univ.erase i, ((a j).factorial : K) := by
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hprod, mul_right_comm]
  congr 1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hm, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_comm]

variable [CharZero K]

private theorem multinomial_eq_sum_update {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) :
    multinomial (K := K) a = ∑ i, multinomial (Function.update a i (a i - 1)) := by
  let S := ∑ i, a i
  have hS : S ≠ 0 := by
    have := (ha ⟨0, hn⟩).trans_le (single_le_sum (fun i _ => Nat.zero_le _)
      (mem_univ (⟨0, hn⟩ : Fin n)))
    exact this.ne'
  have hS' : (S : K) ≠ 0 := Nat.cast_ne_zero.mpr hS
  have hmul (i : Fin n) : multinomial (K := K) (Function.update a i (a i - 1)) * S =
      multinomial a * a i := by
    rw [multinomial, multinomial]
    have hsum := update_sum_add_one a (ha i)
    have hprod := update_factorial_product (K := K) a (ha i)
    have hn0 (m : ℕ) : ((m.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change (↑(∑ j, Function.update a i (a i - 1) j).factorial /
          ∏ j, ((Function.update a i (a i - 1) j).factorial : K)) * S =
      (↑S.factorial / ∏ j, ((a j).factorial : K)) * a i
    rw [← hprod]
    have heq : S.factorial = S * (∑ j, Function.update a i (a i - 1) j).factorial := by
      have hSt : S = (∑ j, Function.update a i (a i - 1) j) + 1 := hsum.symm
      nth_rw 1 2 [hSt]
      exact Nat.factorial_succ _
    rw [heq, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (ha i).ne', prod_ne_zero_iff.mpr (fun _ _ => hn0 _)]
  have heq (i : Fin n) : multinomial (K := K) (Function.update a i (a i - 1)) =
      multinomial a * a i / S := (eq_div_iff hS').2 (hmul i)
  simp_rw [heq, div_eq_mul_inv, ← sum_mul, ← mul_sum, ← Nat.cast_sum]
  rw [← div_eq_mul_inv]
  exact (mul_div_cancel_right₀ _ hS').symm

private theorem coeff_zero_product {n : ℕ} (a : Fin n → ℕ) :
    (product (K := K) a).coeff 0 = multinomial a := by
  induction n with
  | zero => simp [product, multinomial, one_def]
  | succ n ih =>
    suffices ∀ S, ∀ b : Fin (n + 1) → ℕ, (∑ i, b i) = S →
        (product (K := K) b).coeff 0 = multinomial b from this _ a rfl
    intro S
    induction S using Nat.strong_induction_on with
    | _ S hS =>
      intro b hb
      by_cases hz : ∃ k, b k = 0
      · obtain ⟨k, hk⟩ := hz
        rw [coeff_zero_product_of_eq_zero b hk, multinomial_of_eq_zero b hk, ih]
      · have hbpos (i : Fin (n + 1)) : 0 < b i := Nat.pos_of_ne_zero (fun h => hz ⟨i, h⟩)
        rw [product_eq_sum_update (Nat.succ_pos n) b hbpos,
          multinomial_eq_sum_update (Nat.succ_pos n) b hbpos]
        simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine sum_congr rfl fun i _ => hS _ ?_ _ rfl
        have := update_sum_add_one b (hbpos i)
        omega

end DysonConstantTerm

namespace AddMonoidAlgebra

/-- Dyson's constant-term identity over a characteristic-zero field.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.8.1, pp. 426–427.
The empty-variable case has constant term one. -/
theorem coeff_zero_dyson {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (a : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i = j then (1 : AddMonoidAlgebra K (Fin n →₀ ℤ)) else
        (1 - single (Finsupp.single i (1 : ℤ) - Finsupp.single j (1 : ℤ)) (1 : K)) ^ a i).coeff 0 =
      ((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K) := by
  have heq : (∏ i : Fin n, ∏ j : Fin n,
      if i = j then (1 : AddMonoidAlgebra K (Fin n →₀ ℤ)) else
        (1 - single (Finsupp.single i (1 : ℤ) - Finsupp.single j (1 : ℤ)) (1 : K)) ^ a i) =
      DysonConstantTerm.product (K := K) a := by
    unfold DysonConstantTerm.product DysonConstantTerm.row
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [DysonConstantTerm.factor, DysonConstantTerm.variableExponent, h]
  rw [heq]
  exact DysonConstantTerm.coeff_zero_product (K := K) a

/-- Morris's three-parameter constant-term identity.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.8.2, pp. 427–428.
All exponents are natural numbers, so the
expression is a finite Laurent polynomial, including when a parameter is zero. -/
theorem coeff_zero_morris {K : Type*} [Field K] [CharZero K]
    (n p q r : ℕ) :
    ((∏ i : Fin n,
      ((1 - single (Finsupp.single i (1 : ℤ)) (1 : K)) ^ p *
        (1 - single (Finsupp.single i (-1)) (1 : K)) ^ q)) *
      ∏ i : Fin n, ∏ j : Fin n,
        if i = j then (1 : AddMonoidAlgebra K (Fin n →₀ ℤ)) else
          (1 - single (Finsupp.single i (1 : ℤ) - Finsupp.single j (1 : ℤ)) (1 : K)) ^ r).coeff 0 =
      ∏ j ∈ range n,
        (((p + q + j * r).factorial : K) * ((j + 1) * r).factorial /
          (((p + j * r).factorial : K) * (q + j * r).factorial * r.factorial)) := by
  sorry

end AddMonoidAlgebra
