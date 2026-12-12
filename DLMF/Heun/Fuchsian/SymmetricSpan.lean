/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Data.Sym.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Bounded-degree symmetric polynomial spans

The span of the symmetrized monomials with coordinate exponents at most `d` has
dimension at most `(N + d).choose N`, since the generators are indexed by unordered
`N`-tuples of exponents. Products of a degree-`d` univariate polynomial in all
coordinates belong to this span, as does each symmetric polynomial for sufficiently
large `d`.
-/

public noncomputable section

open Set Polynomial
open scoped BigOperators

namespace DLMF.Heun

/-- The linear average over permutations of the `N` real coordinates. -/
private def symmetrize (N : ℕ) : ((Fin N → ℝ) → ℂ) →ₗ[ℂ] ((Fin N → ℝ) → ℂ) where
  toFun f := (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ •
    ∑ τ : Equiv.Perm (Fin N), fun z => f (z ∘ τ)
  map_add' f g := by
    funext z
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    funext z
    simp [← Finset.mul_sum, mul_left_comm]

/-- Averaging fixes functions invariant under all coordinate permutations. -/
private theorem symmetrize_of_invariant {N : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : ∀ (τ : Equiv.Perm (Fin N)) z, f (z ∘ τ) = f z) : symmetrize N f = f := by
  funext z
  have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [symmetrize, hf, nsmul_eq_mul, hc]

/-- The monomial with exponent vector `a`, evaluated at real coordinates in `ℂ`. -/
private def coordinateMonomial {N : ℕ} (a : Fin N → ℕ) (z : Fin N → ℝ) : ℂ :=
  ∏ i, (z i : ℂ) ^ a i

/-- Permuting the exponents leaves the averaged monomial unchanged. -/
private theorem symmetrize_coordinateMonomial_perm {N : ℕ} (a : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    symmetrize N (coordinateMonomial (a ∘ σ)) = symmetrize N (coordinateMonomial a) := by
  funext z
  simp only [symmetrize, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.sum_apply]
  congr 1
  let e : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) := Equiv.mulRight σ⁻¹
  refine Fintype.sum_equiv e _ _ fun τ => ?_
  unfold coordinateMonomial
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp [e, Function.comp_apply]

/-- The symmetric average of a monomial whose exponents are bounded by `d`. -/
private def symmetrizedMonomial (N d : ℕ) (a : Fin N → Fin (d + 1)) : (Fin N → ℝ) → ℂ :=
  symmetrize N (coordinateMonomial fun i => (a i).val)

/-- The symmetric average depends only on the multiset of exponents. -/
private theorem symmetrizedMonomial_eq_of_ofFn_eq {N d : ℕ} {a b : Fin N → Fin (d + 1)}
    (h : Sym.ofFn a = Sym.ofFn b) : symmetrizedMonomial N d a = symmetrizedMonomial N d b := by
  obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp h
  exact (symmetrize_coordinateMonomial_perm (fun i => (a i).val) σ).symm

/-- Symmetric polynomial functions with coordinate exponents bounded by `d`. -/
def stieltjesSymmetricSpan (N d : ℕ) : Submodule ℂ ((Fin N → ℝ) → ℂ) :=
  Submodule.span ℂ (Set.range (symmetrizedMonomial N d))

/-- Symmetrized monomials with each exponent at most `d` span a finite-dimensional complex space.
-/
theorem finiteDimensional_stieltjesSymmetricSpan (N d : ℕ) :
    FiniteDimensional ℂ (stieltjesSymmetricSpan N d) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

/-- The dimension of the symmetric span is bounded by the number of multisets of `N` exponents
from zero through `d`. -/
theorem finrank_stieltjesSymmetricSpan_le (N d : ℕ) :
    Module.finrank ℂ (stieltjesSymmetricSpan N d) ≤ Fintype.card (Sym (Fin (d + 1)) N) := by
  let g (s : Sym (Fin (d + 1)) N) := symmetrizedMonomial N d (Sym.ofFn_surjective s).choose
  have he : Set.range (symmetrizedMonomial N d) = Set.range g := by
    apply Subset.antisymm
    · rintro x ⟨a, rfl⟩
      refine ⟨Sym.ofFn a, ?_⟩
      exact symmetrizedMonomial_eq_of_ofFn_eq (Sym.ofFn_surjective (Sym.ofFn a)).choose_spec
    · rintro x ⟨s, rfl⟩
      exact ⟨(Sym.ofFn_surjective s).choose, rfl⟩
  rw [stieltjesSymmetricSpan, he]
  exact finrank_range_le_card g

/-- A product of the same polynomial in all coordinates belongs to the symmetric span. -/
theorem prod_polynomial_eval_mem_stieltjesSymmetricSpan {N d : ℕ} (p : ℂ[X])
    (hp : p.natDegree ≤ d) :
    (fun z : Fin N → ℝ => ∏ i, p.eval (z i : ℂ)) ∈ stieltjesSymmetricSpan N d := by
  let f (z : Fin N → ℝ) := ∏ i, p.eval (z i : ℂ)
  have hf : symmetrize N f = f := symmetrize_of_invariant (fun τ z => by
    exact Fintype.prod_equiv τ _ _ (fun _ => rfl))
  have he : f = ∑ a : Fin N → Fin (d + 1), (∏ i, p.coeff (a i).val) •
      coordinateMonomial (fun i => (a i).val) := by
    funext z
    have hcoeff (x : ℂ) : p.eval x = ∑ k : Fin (d + 1), p.coeff k.val * x ^ k.val := by
      exact (Polynomial.eval_eq_sum_range' (by omega : p.natDegree < d + 1) x).trans
        (Fin.sum_univ_eq_sum_range (fun k : ℕ => p.coeff k * x ^ k) (d + 1)).symm
    simp only [f, hcoeff, Finset.sum_apply, Pi.smul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [coordinateMonomial, smul_eq_mul, Finset.prod_mul_distrib]
  change f ∈ stieltjesSymmetricSpan N d
  rw [← hf]
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Every symmetric polynomial function belongs to a bounded-degree span. -/
theorem eval_mem_stieltjesSymmetricSpan_of_isSymmetric {N : ℕ}
    (p : MvPolynomial (Fin N) ℂ) (hp : ∀ τ : Equiv.Perm (Fin N), MvPolynomial.rename τ p = p) :
    (fun z : Fin N → ℝ => p.eval (fun j => (z j : ℂ))) ∈
      stieltjesSymmetricSpan N p.totalDegree := by
  classical
  let f (z : Fin N → ℝ) := p.eval (fun j => (z j : ℂ))
  have hf : symmetrize N f = f := symmetrize_of_invariant (fun τ z => by
    change p.eval ((fun j => (z j : ℂ)) ∘ τ) = _
    rw [← MvPolynomial.eval_rename, hp τ])
  have he : f = ∑ a ∈ p.support, (p.coeff a) • coordinateMonomial a := by
    funext z
    change p.eval _ = _
    conv_lhs => rw [p.as_sum]
    simp only [MvPolynomial.eval, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← MvPolynomial.eval, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    · rfl
    · simp
  change f ∈ stieltjesSymmetricSpan N p.totalDegree
  rw [← hf, he, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i ha).trans
    (p.degreeOf_le_totalDegree i))⟩, rfl⟩

/-- The gap counts encoded by a multiset of gap labels and one extra label for unused degree. -/
def stieltjesIndexOfSym {N d : ℕ} (s : Sym (Fin (N + 1)) d) (i : Fin N) : ℕ :=
  (s : Multiset (Fin (N + 1))).count i.castSucc

/-- The gap counts and unused degree together account for all `d` labels. -/
private theorem sum_stieltjesIndexOfSym_add_last {N d : ℕ} (s : Sym (Fin (N + 1)) d) :
    (∑ i, stieltjesIndexOfSym s i) + (s : Multiset (Fin (N + 1))).count (Fin.last N) = d := by
  have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (s : Multiset (Fin (N + 1))))
    (fun i _ => Finset.mem_univ i)
  rw [Fin.sum_univ_castSucc] at h
  exact h.trans s.2

/-- The total of the gap counts is at most the available degree `d`. -/
theorem sum_stieltjesIndexOfSym_le {N d : ℕ} (s : Sym (Fin (N + 1)) d) :
    ∑ i, stieltjesIndexOfSym s i ≤ d := by
  have := sum_stieltjesIndexOfSym_add_last s
  omega

/-- The gap counts determine the multiset because its size fixes the unused degree. -/
theorem injective_stieltjesIndexOfSym (N d : ℕ) :
    Function.Injective (stieltjesIndexOfSym (N := N) (d := d)) := by
  intro s t h
  apply Sym.coe_injective
  apply Multiset.count_injective
  funext i
  refine Fin.lastCases ?_ (fun j => congrFun h j) i
  have hs := sum_stieltjesIndexOfSym_add_last s
  have ht := sum_stieltjesIndexOfSym_add_last t
  rw [h] at hs
  change (s : Multiset (Fin (N + 1))).count (Fin.last N) =
    (t : Multiset (Fin (N + 1))).count (Fin.last N)
  omega

/-- Degree-`d` multisets of gap labels including the unused label are equinumerous with multisets
of `N` exponents between zero and `d`. -/
theorem card_stieltjesSymmetricIndices (N d : ℕ) :
    Fintype.card (Sym (Fin (N + 1)) d) = Fintype.card (Sym (Fin (d + 1)) N) := by
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin,
    show N + 1 + d - 1 = N + d by omega, show d + 1 + N - 1 = N + d by omega]
  exact Nat.choose_symm_of_eq_add (Nat.add_comm N d)

end DLMF.Heun
