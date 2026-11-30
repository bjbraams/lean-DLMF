/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
import DLMF.GeneralizedHypergeometric.ClearedTerminating
import DLMFMathlib.Analysis.Complex.IntegerLattice
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite balanced hypergeometric transformations

Andrews, Askey and Roy, *Special Functions*, Theorem 3.3.3 and Corollary 3.3.4,
pp. 140–143. The finite sums exclude denominator zeros only through their
terminating index, retaining poles that occur strictly after termination.

Whipple and Sheppard follow from the cleared terminating series transformations.
Gauss polynomial reflection follows by continuity of the finite sums, using
Mathlib's finite-sum limit theorem and the discreteness of the complex integer lattice.

## Main results

* `balanced_fourFThree_of_finite_regular`: Whipple's terminating balanced `4F3` transformation with
  finite regularity
* `sheppard_of_finite_regular`: Sheppard's terminating `3F2` transformation with finite regularity
* `terminating_gauss_one_sub_of_finite_regular`: Reflection of a terminating Gauss polynomial about
  one, with only finite denominator regularity
-/

public section

open Filter Complex Finset
open scoped Topology

namespace DLMF.Hypergeometric

/-- Whipple's terminating balanced `4F3` transformation with finite regularity.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.3.3, pp. 140–142. Also Rao–Lakshminarayanan,
Chapter 6, (6.76), after permuting the three nonterminating upper parameters.
Both finite expressions have their displayed regular domains. -/
theorem balanced_fourFThree_of_finite_regular (n : ℕ) (a b c d e f : ℂ)
    (hbal : d + e + f = 1 + a + b + c - n)
    (hleft : ∀ k ≤ n, pochhammerProduct {d, e, f} k ≠ 0)
    (hright : ∀ k ≤ n,
      pochhammerProduct {d, 1 + a - n - e, 1 + a - n - f} k ≠ 0) :
    generalizedHypergeometricTruncated n {-(n : ℂ), a, b, c} {d, e, f} 1 =
      pochhammer (e - a) n * pochhammer (f - a) n /
        (pochhammer e n * pochhammer f n) *
          generalizedHypergeometricTruncated n {-(n : ℂ), a, d - b, d - c}
            {d, 1 + a - n - e, 1 + a - n - f} 1 := by
  have hs {s : Multiset ℂ} {x : ℂ} (h : pochhammerProduct s n ≠ 0) (hx : x ∈ s) :
      pochhammer x n ≠ 0 := fun h0 => h
    (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x, hx, h0⟩))
  have H := generalizedClearedFiniteHG_whipple n a b c d e f (by linear_combination -hbal)
  have he : a - e - n + 1 = 1 + a - n - e := by ring
  have hf : a - f - n + 1 = 1 + a - n - f := by ring
  rw [he, hf, generalizedClearedFiniteHG_eq_mul _ _ (fun _ hx => hs (hleft n le_rfl) hx),
    generalizedClearedFiniteHG_eq_mul _ _ (fun _ hx => hs (hright n le_rfl) hx)] at H
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at H
  rw [show 1 + a - n - e = 1 - (e - a) - n by ring,
    show 1 + a - n - f = 1 - (f - a) - n by ring,
    pochhammer_reflect, pochhammer_reflect] at H
  rw [show 1 - (e - a) - n = 1 + a - n - e by ring,
    show 1 - (f - a) - n = 1 + a - n - f by ring] at H
  have hsign : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hd := hs (hleft n le_rfl) (show d ∈ ({d, e, f} : Multiset ℂ) by simp)
  have he0 := hs (hleft n le_rfl) (show e ∈ ({d, e, f} : Multiset ℂ) by simp)
  have hf0 := hs (hleft n le_rfl) (show f ∈ ({d, e, f} : Multiset ℂ) by simp)
  field_simp [he0, hf0]
  apply mul_left_cancel₀ hd
  linear_combination H + pochhammer d n * pochhammer (e - a) n * pochhammer (f - a) n *
    generalizedHypergeometricTruncated n {-(n : ℂ), a, d - b, d - c}
      {d, 1 + a - n - e, 1 + a - n - f} 1 * hsign

/-- Sheppard's terminating `3F2` transformation with finite regularity.
Andrews–Askey–Roy, *Special Functions*, Corollary 3.3.4, pp. 142–143. No denominator is restricted
after degree `n`. -/
theorem sheppard_of_finite_regular (n : ℕ) (a b d e : ℂ)
    (hleft : ∀ k ≤ n, pochhammerProduct {d, e} k ≠ 0)
    (hright : ∀ k ≤ n, pochhammerProduct {d, 1 + a - n - e} k ≠ 0) :
    generalizedHypergeometricTruncated n {-(n : ℂ), a, b} {d, e} 1 =
      pochhammer (e - a) n / pochhammer e n *
        generalizedHypergeometricTruncated n {-(n : ℂ), a, d - b}
          {d, 1 + a - n - e} 1 := by
  have hs {s : Multiset ℂ} {x : ℂ} (h : pochhammerProduct s n ≠ 0) (hx : x ∈ s) :
      pochhammer x n ≠ 0 := fun h0 => h
    (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x, hx, h0⟩))
  have H := generalizedClearedFiniteHG_sheppard n a b d e
  have hab : ({-(n : ℂ), b, a} : Multiset ℂ) = {-(n : ℂ), a, b} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
    rw [Multiset.cons_swap b a]
  have harg : 1 + a - e - n = 1 + a - n - e := by ring
  rw [hab, harg, generalizedClearedFiniteHG_eq_mul _ _ (fun _ hx => hs (hleft n le_rfl) hx),
    generalizedClearedFiniteHG_eq_mul _ _ (fun _ hx => hs (hright n le_rfl) hx)] at H
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at H
  rw [show 1 + a - n - e = 1 - (e - a) - n by ring, pochhammer_reflect] at H
  rw [show 1 - (e - a) - n = 1 + a - n - e by ring] at H
  have hsign : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hd := hs (hleft n le_rfl) (show d ∈ ({d, e} : Multiset ℂ) by simp)
  have he := hs (hleft n le_rfl) (show e ∈ ({d, e} : Multiset ℂ) by simp)
  field_simp [he]
  apply mul_left_cancel₀ hd
  linear_combination H + pochhammer d n * pochhammer (e - a) n *
    generalizedHypergeometricTruncated n {-(n : ℂ), a, d - b} {d, 1 + a - n - e} 1 * hsign


/-- Reflection of a terminating Gauss polynomial about one, with only finite denominator
regularity. Andrews–Askey–Roy, *Special Functions*, Corollary 2.3.3, pp. 83–84. The identity is
polynomial in the complex argument. -/
theorem terminating_gauss_one_sub_of_finite_regular (n : ℕ) (b c z : ℂ)
    (hc : ∀ k ≤ n, pochhammer c k ≠ 0)
    (hd : ∀ k ≤ n, pochhammer (b + 1 - c - n) k ≠ 0) :
    generalizedHypergeometricTruncated n {-(n : ℂ), b} {c} z =
      pochhammer (c - b) n / pochhammer c n *
        generalizedHypergeometricTruncated n {-(n : ℂ), b}
          {b + 1 - c - n} (1 - z) := by
  let d (t : ℂ) := b + 1 - t - n
  let F (t w : ℂ) := generalizedHypergeometricTruncated n {-(n : ℂ), b} {t} w
  have hP (k : ℕ) : Continuous (fun t : ℂ => pochhammer t k) :=
    (ascPochhammer ℂ k).continuous
  have hF {t : ℂ} (ht : ∀ k ≤ n, pochhammer t k ≠ 0) (w : ℂ) :
      ContinuousAt (fun u : ℂ => F u w) t := by
    simp only [F, generalizedHypergeometricTruncated, generalizedHypergeometricCoeff,
      pochhammerProduct, Multiset.map_singleton, Multiset.prod_singleton]
    apply tendsto_finsetSum
    intro k hk
    exact (continuousAt_const.div
      (((hP k).mul continuous_const).continuousAt)
      (mul_ne_zero (ht k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        (Nat.cast_ne_zero.mpr k.factorial_ne_zero))).mul continuousAt_const
  have hdc : Continuous d := by dsimp only [d]; fun_prop
  have hR : ContinuousAt (fun t : ℂ => pochhammer (t - b) n / pochhammer t n *
      F (d t) (1 - z)) c := by
    have hpc : Continuous (fun t : ℂ => pochhammer (t - b) n) :=
      (hP n).comp (by fun_prop)
    have hC : ContinuousAt (fun u : ℂ => F u (1 - z)) (d c) := hF hd (1 - z)
    exact (hpc.continuousAt.div (hP n).continuousAt (hc n le_rfl)).mul
      (hC.comp (f := d) hdc.continuousAt)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hF hc z).tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℂ => F t z) (𝓝[≠] c) (𝓝 (F c z)))
    (hR.tendsto.mono_left nhdsWithin_le_nhds) ?_
  have hdt : Tendsto d (𝓝[≠] c) (𝓝[≠] d c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hdc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro he
    have he' := Set.mem_singleton_iff.mp he
    exact ht (Set.mem_singleton_iff.mpr
      (by dsimp only [d] at he'; linear_combination -he'))
  have hbridge (t w : ℂ) : F t w = ordinaryHypergeometric (-(n : ℂ)) b t w := by
    rw [ordinaryHypergeometric_eq_sum_neg_nat]
    simp only [F, generalizedHypergeometricTruncated, generalizedHypergeometricCoeff,
      gaussHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  filter_upwards [eventually_mem_integerComplement_nhdsNE c,
    hdt.eventually (eventually_mem_integerComplement_nhdsNE (d c))] with t ht hdt'
  have hnon {u : ℂ} (hu : u ∈ integerComplement) (k : ℕ) : u ≠ -(k : ℂ) := fun h =>
    (mem_integerComplement_iff.mp hu) ⟨-(k : ℤ), by simpa using h.symm⟩
  simp only [hbridge]
  have harg : d t = b - t - n + 1 := by dsimp only [d]; ring
  rw [harg]
  exact terminating_one_sub n (hnon ht) (harg ▸ hnon hdt')

end DLMF.Hypergeometric
