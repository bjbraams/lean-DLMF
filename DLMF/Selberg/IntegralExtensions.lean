/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Basic.Parameters
public import DLMF.Selberg.Basic.Integrands

import DLMF.Selberg.AomotoRecurrence
import DLMF.Selberg.ContinuationAndAomoto
import DLMF.Selberg.IntegrationByParts
import DLMF.Selberg.InterlacingCoordinates
import Mathlib.LinearAlgebra.Lagrange

/-!
# Mixed Selberg moments, simplex moments and the Dixon–Anderson integral

Andrews, Askey and Roy, *Special Functions*, §§8.1–8.4. Complex powers of positive real
bases are principal powers (the real logarithm).

## Main results

* `laguerre_selberg_moment`: the Laguerre–Selberg moment integral on the whole convergence
  domain (AAR Corollary 8.2.2 and Theorem 8.3.3).
* `selberg_elementary_symmetric_moment`: inserting `e_k(t)` multiplies Aomoto's moment by
  `n.choose k` (AAR Theorem 8.1.2).
* `selberg_mixed_moment`, `selberg_mixed_moment_canceled`: the mixed Selberg moment with
  overlapping inserted factors (AAR Theorem 8.3.1), at regular denominators and in canceled form.
* `simplex_selberg_moment`: the Selberg moment over the simplex (AAR Theorem 8.3.3, with the
  missing factor restored).
* `dixon_anderson_integral`, `interlacing_partial_fractions`: the Dixon–Anderson integral and the
  partial-fraction residues of interlacing roots (AAR Lemmas 8.4.1–8.4.2, Theorem 8.4.4).

`selberg_elementary_symmetric_moment` and `interlacing_partial_fractions` are proved, and
`selberg_mixed_moment` is derived from `selberg_mixed_moment_canceled`; the other
results of this file are admitted.
-/

public section

open MeasureTheory Finset Set Complex

noncomputable section

namespace DLMF.Selberg

/-- The Laguerre–Selberg moment integral on the full convergence domain.
Andrews–Askey–Roy, *Special Functions*, Corollary 8.2.2 and Theorem 8.3.3,
pp. 406–410. For `n = 1`, coupling has no effect. -/
theorem laguerre_selberg_moment {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a c : ℂ} (ha : 0 < a.re)
    (hc : n = 1 ∨ (-1 / (n : ℝ) < c.re ∧
      0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re)) :
    (∫ t : Fin n → ℝ in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)),
      (∏ i ∈ initialSegment n k, (t i : ℂ)) *
        (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) *
        vandermondeAbsPow n c t) =
      (Finset.prod (Finset.range k) (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c)) *
        ∏ j ∈ Finset.range n, Gamma (a + j * c) *
          (if j = 0 then 1 else Gamma (1 + (j + 1) * c) / Gamma (1 + c)) := by
  sorry

/-- On its domain of convergence, the Selberg integrand is integrable on the unit cube. -/
theorem integrableOn_selbergIntegrand {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : c ∈ selbergConvergenceDomain n a b) :
    IntegrableOn (selbergIntegrand n a b c) (unitCube n) := by
  refine (integrableOn_selbergWeightReal_mul_vandermondeSq_rpow ha hb
    (mem_selbergConvergenceDomain_re hc)).mono'
    (measurable_selbergIntegrand n a b c).aestronglyMeasurable ?_
  filter_upwards [ae_unitCube_good n] with t ht
  exact (norm_selbergIntegrand_eq a b c ht.1 ht.2.1).le

/-- Two finite subsets of `Fin n` of equal cardinality are related by a permutation. -/
theorem exists_perm_map_eq {n : ℕ} {S T : Finset (Fin n)} (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun x hx => ?_) (by simp [h])⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact e.extendSubtype_mem y hy

/-- Inserting an elementary symmetric polynomial in Selberg's integral multiplies the
single-monomial Aomoto moment by `n.choose k`. Andrews–Askey–Roy, *Special Functions*,
Theorem 8.1.2, pp. 404–405. -/
theorem selberg_elementary_symmetric_moment {n k : ℕ} (hk : k ≤ n)
    {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : c ∈ selbergConvergenceDomain n a b) :
    (∫ t in unitCube n,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, monomialProduct S t) *
        selbergIntegrand n a b c t) =
      (n.choose k : ℂ) * aomotoIntegral n a b c (initialSegment n k) := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun S _ => (integrableOn_selbergIntegrand ha hb hc).bdd_mul
    (c := 1) (measurable_monomialProduct S).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_unitCube n)).mpr
      (Filter.Eventually.of_forall fun t ht => norm_monomialProduct_le S ht))]
  have h : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∫ t in unitCube n, monomialProduct S t * selbergIntegrand n a b c t =
        aomotoIntegral n a b c (initialSegment n k) := by
    intro S hS
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq
      ((card_initialSegment hk).trans (mem_powersetCard.mp hS).2.symm)
    rw [← hσ, ← aomotoIntegral_map_perm a b c _ σ, aomotoIntegral_def]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]


/-- The Selberg moment over the simplex `tᵢ > 0`, `∑ tᵢ < 1`:
`∫ t₁ ⋯ t_k ∏ᵢ tᵢ^{a-1} (1 - ∑ᵢ tᵢ)^{b-1} ∏_{i<j} |tᵢ - tⱼ|^{2c} dt
  = Γ(b) ∏_{i<k} (a + (n-1-i)c) / Γ(b + k + na + n(n-1)c)
    ∏_{j<n} Γ(a + jc) Γ(1 + (j+1)c) / Γ(1 + c)`
for `ℜa, ℜb > 0` and `c` in the convergence domain (Andrews–Askey–Roy, *Special Functions*,
Theorem 8.3.3, p. 410). The product `∏_{i<k} (a + (n-1-i)c)` is missing from the printed right
side (for `n = k = 1`, `a = 2`, `b = 1`, `c = 0` the integral is `1/3`). -/
theorem simplex_selberg_moment {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : n = 1 ∨ (-1 / (n : ℝ) < c.re ∧
      0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re)) :
    (∫ t : Fin n → ℝ in {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1},
      monomialProduct (initialSegment n k) t *
        (∏ i, (t i : ℂ) ^ (a - 1)) *
        (1 - (∑ i, t i : ℝ) : ℂ) ^ (b - 1) * vandermondeAbsPow n c t) =
      Gamma b * (Finset.prod (Finset.range k) (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c)) /
        Gamma (b + k + n * a + n * (n - 1 : ℕ) * c) *
        ∏ j ∈ Finset.range n, Gamma (a + j * c) *
          (if j = 0 then 1 else Gamma (1 + (j + 1) * c) / Gamma (1 + c)) := by
  sorry

/-- Dixon–Anderson's interlacing integral, with complex exponents of positive real bases.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.4.4, p. 414. -/
theorem dixon_anderson_integral (n : ℕ) (a : Fin (n + 1) → ℝ) (ha : StrictAnti a)
    (s : Fin (n + 1) → ℂ) (hs : ∀ j, 0 < (s j).re) :
    (∫ t : Fin n → ℝ in {t | ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc},
      (∏ i, ∏ j, if i < j then ((t i - t j : ℝ) : ℂ) else 1) *
        ∏ i : Fin n, ∏ j : Fin (n + 1), ((|t i - a j| : ℝ) : ℂ) ^ (s j - 1)) =
      (∏ j, Gamma (s j)) / Gamma (∑ j, s j) *
        ∏ i, ∏ j, if i < j then ((a i - a j : ℝ) : ℂ) ^ (s i + s j - 1) else 1 := by
  sorry

/-- Interlacing roots determine positive partial-fraction residues with sum one.
Andrews–Askey–Roy, *Special Functions*, Lemmas 8.4.1–8.4.2, pp. 411–413. -/
theorem interlacing_partial_fractions (n : ℕ) (a : Fin (n + 1) → ℝ)
    (ha : StrictAnti a) (t : Fin n → ℝ)
    (ht : ∀ i : Fin n, a i.succ < t i ∧ t i < a i.castSucc) :
    ∃ u : Fin (n + 1) → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j) = 1 ∧
      ∀ z : ℂ, (∀ j, z ≠ (a j : ℂ)) →
        (∏ i : Fin n, (z - (t i : ℂ))) /
          (∏ j : Fin (n + 1), (z - (a j : ℂ))) =
          ∑ j, (u j : ℂ) / (z - (a j : ℂ)) := by
  obtain ⟨hpos, hsum⟩ := interlacingResidue_pos_sum a ha t ht
  refine ⟨interlacingResidue a t, hpos, hsum, fun z hz => ?_⟩
  have hinj : Set.InjOn (fun j => (a j : ℂ)) (univ : Finset (Fin (n + 1))) :=
    fun x _ y _ h => ha.injective (Complex.ofReal_injective h)
  set P : Polynomial ℂ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (t i : ℂ)) with hPdef
  have hdeg : P.degree < #(univ : Finset (Fin (n + 1))) := by
    rw [hPdef, Polynomial.degree_prod, card_univ, Fintype.card_fin]
    simp only [Polynomial.degree_X_sub_C, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact_mod_cast n.lt_succ_self
  have h := Lagrange.eval_interpolate_not_at_node (s := univ) (v := fun j => (a j : ℂ))
    (fun j => P.eval (a j : ℂ)) (x := z) (fun j _ => hz j)
  rw [← Lagrange.eq_interpolate hinj hdeg] at h
  have hnz : ∏ j : Fin (n + 1), (z - (a j : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)
  have hP : P.eval z = ∏ i : Fin n, (z - (t i : ℂ)) := by simp [hPdef, Polynomial.eval_prod]
  rw [hP, Lagrange.eval_nodal] at h
  rw [h, mul_div_cancel_left₀ _ hnz]
  refine sum_congr rfl fun j _ => ?_
  rw [Lagrange.nodalWeight, interlacingResidue_def, prod_inv_distrib, ← filter_ne']
  simp [hPdef, Polynomial.eval_prod, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The mixed Selberg moment with its overlapping denominator factors canceled first.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.3.1, p. 408. This includes every parameter in the
convergence domain;
no exclusion of a removable rational factor is imposed. -/
theorem selberg_mixed_moment_canceled {n : ℕ} {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain n a b)
    (S T : Finset (Fin n)) :
    let r := S.card + T.card - n
    (∫ t in unitCube n, monomialProduct S t * (∏ i ∈ T, (1 - (t i : ℂ))) *
      selbergIntegrand n a b c t) =
      selbergIntegral n a b c *
        (∏ i ∈ Finset.Ico r (S ∩ T).card, (a + b + ((n : ℂ) - i - 2) * c)) /
          (∏ i ∈ Finset.range (S ∩ T).card,
            (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) *
        ((∏ i ∈ Finset.range S.card, (a + ((n : ℂ) - i - 1) * c)) *
          (∏ i ∈ Finset.range T.card, (b + ((n : ℂ) - i - 1) * c))) /
          (∏ i ∈ Finset.range (min (S.card + T.card) n),
            (a + b + ((2 * n : ℂ) - i - 2) * c)) := by
  sorry

/-- The canceled form of the mixed-moment factor equals the uncanceled one at regular
denominators: the factors `a + b + (2n - i - 2)c` with `n ≤ i < |S| + |T|` cancel the first
`|S| + |T| - n` numerator factors. -/
theorem mixed_factor_eq {n : ℕ} (a b c I X : ℂ) (S T : Finset (Fin n))
    (hden : ∀ i < S.card + T.card, a + b + ((2 * n : ℂ) - i - 2) * c ≠ 0) :
    I * (∏ i ∈ Finset.Ico (S.card + T.card - n) (S ∩ T).card, (a + b + ((n : ℂ) - i - 2) * c)) /
        (∏ i ∈ Finset.range (S ∩ T).card, (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) * X /
        (∏ i ∈ Finset.range (min (S.card + T.card) n), (a + b + ((2 * n : ℂ) - i - 2) * c)) =
      I * (∏ i ∈ Finset.range (S ∩ T).card,
          (a + b + ((n : ℂ) - i - 2) * c) / (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) * X /
        (∏ i ∈ Finset.range (S.card + T.card), (a + b + ((2 * n : ℂ) - i - 2) * c)) := by
  have hrm : S.card + T.card - n ≤ (S ∩ T).card := by
    have h1 := card_union_add_card_inter S T
    have h2 : (S ∪ T).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  set N := S.card + T.card
  set m := (S ∩ T).card
  set D : ℕ → ℂ := fun i => a + b + ((2 * n : ℂ) - i - 2) * c
  set E : ℕ → ℂ := fun i => a + b + ((n : ℂ) - i - 2) * c
  have hsplit : ∏ i ∈ range N, D i = (∏ i ∈ range (min N n), D i) * ∏ i ∈ range (N - n), E i := by
    have hN : min N n + (N - n) = N := by omega
    conv_lhs => rw [← hN]
    rw [prod_range_add]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have : min N n = n := by have := mem_range.mp hi; omega
      simp only [D, E, this]; push_cast; ring
  have hE : ∏ i ∈ range (N - n), E i ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have hi := mem_range.mp hi
    have := hden (n + i) (by omega)
    convert this using 2; push_cast; ring
  have hD : ∏ i ∈ range (min N n), D i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => hden i (by have := mem_range.mp hi; omega)
  rw [hsplit, prod_div_distrib, ← prod_range_mul_prod_Ico E hrm]
  field_simp
  congr 3
  ext; ring

/-- The mixed Selberg moment with arbitrary overlapping sets of inserted factors.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.3.1, p. 408. The displayed rational expression is
evaluated at regular
denominators; removable parameter values require its canceled continuation. -/
theorem selberg_mixed_moment {n : ℕ} {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : c ∈ selbergConvergenceDomain n a b)
    (S T : Finset (Fin n))
    (hden : ∀ i < S.card + T.card, a + b + ((2 * n : ℂ) - i - 2) * c ≠ 0)
    (hoverlap : ∀ i < (S ∩ T).card,
      a + b + 1 + ((2 * n : ℂ) - i - 2) * c ≠ 0) :
    (∫ t in unitCube n, monomialProduct S t * (∏ i ∈ T, (1 - (t i : ℂ))) *
      selbergIntegrand n a b c t) =
      selbergIntegral n a b c *
        (∏ i ∈ Finset.range (S ∩ T).card,
          (a + b + ((n : ℂ) - i - 2) * c) /
            (a + b + 1 + ((2 * n : ℂ) - i - 2) * c)) *
        ((Finset.prod (Finset.range S.card) (fun i => a + ((n : ℂ) - i - 1) * c)) *
          (Finset.prod (Finset.range T.card) (fun i => b + ((n : ℂ) - i - 1) * c))) /
        (Finset.prod (Finset.range (S.card + T.card))
          (fun i => a + b + ((2 * n : ℂ) - i - 2) * c)) := by
  -- hoverlap is not needed: the canceled form holds on the whole convergence domain.
  clear hoverlap
  rw [selberg_mixed_moment_canceled ha hb hc S T]
  exact mixed_factor_eq a b c _ _ S T hden

end DLMF.Selberg
