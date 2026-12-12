/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import DLMF.Heun.Fuchsian.Polynomials
import DLMF.Heun.Fuchsian.SymmetricSpan
import DLMF.Heun.Fuchsian.Weight
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Completeness of Stieltjes products

Orthogonality and the dimension bound show that the finite sets of Stieltjes products span
the bounded-degree symmetric polynomial functions. On the compact closed box the coordinates
are ordered by the gaps, so symmetric polynomials separate points. Stone–Weierstrass and
vanishing of the integrals against continuous functions give completeness in weighted mean
square.
-/

public noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped BoundedContinuousFunction Topology BigOperators

namespace DLMF.Heun

/-- Continuity of products of Stieltjes polynomials. -/
private theorem continuous_stieltjesProduct {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) :
    Continuous (stieltjesProduct a γ m) := by
  unfold stieltjesProduct
  exact continuous_finsetProd _ fun j _ => (stieltjesPoly a γ m).continuous.comp
    (continuous_ofReal.comp (continuous_apply j))

/-- Conjugation rule for the Stieltjes polynomial product. -/
private theorem stieltjesProduct_conj_eq {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) (m : Fin N → ℕ) (z : Fin N → ℝ) :
    (starRingEnd ℂ) (stieltjesProduct a γ m z) = stieltjesProduct a γ m z := by
  simp only [stieltjesProduct, map_prod, stieltjesPoly_eval_conj_eq ha hγ m]

/-- Linear independence of the indexed Stieltjes products. -/
private theorem linearIndependent_stieltjesProducts {N : ℕ} {ι : Type*} [Fintype ι]
    {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) {m : ι → Fin N → ℕ}
    (hm : Function.Injective m) : LinearIndependent ℂ (fun i => stieltjesProduct a γ (m i)) := by
  classical
  let P (i : ι) := stieltjesProduct a γ (m i)
  let W z := (stieltjesWeight a γ z : ℂ)
  let μ := volume.restrict (stieltjesBox a)
  change LinearIndependent ℂ P
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hC (i : ι) : Continuous (P i) := continuous_stieltjesProduct _ _ _
  have hInt (i : ι) :
      Integrable (fun z => P i z * (starRingEnd ℂ) (P j z) * W z) μ :=
    integrableOn_mul_stieltjesWeight_complex ha hγ ((hC i).mul (continuous_star.comp (hC j)))
  have he (z : Fin N → ℝ) : (∑ i, c i * P i z) * (starRingEnd ℂ) (P j z) * W z =
      ∑ i, c i * (P i z * (starRingEnd ℂ) (P j z) * W z) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hzero (z : Fin N → ℝ) : ∑ i, c i * P i z = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc z
  have hz : (∫ z, (∑ i, c i * P i z) * (starRingEnd ℂ) (P j z) * W z ∂μ) = 0 := by
    simp only [hzero, zero_mul, integral_zero]
  simp_rw [he] at hz
  rw [integral_finsetSum _ (fun i _ => (hInt i).const_mul _)] at hz
  simp only [integral_const_mul] at hz
  change (∑ i, c i * stieltjesInner a γ (P i) (P j)) = 0 at hz
  rw [Finset.sum_eq_single j (fun i _ h => by
    rw [stieltjesProduct_orthogonal ha hγ (hm.ne h), mul_zero]) (by simp)] at hz
  exact (mul_eq_zero.mp hz).resolve_right (fun h => by
    have := stieltjesProduct_norm_pos ha hγ (m j)
    change 0 < (stieltjesInner a γ (P j) (P j)).re at this
    simp [h] at this)

/-- The products span the prescribed symmetric polynomial space. -/
private theorem span_stieltjesProduct_eq_symmetricSpan {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) (d : ℕ) :
    Submodule.span ℂ (Set.range (fun s : Sym (Fin (N + 1)) d =>
      stieltjesProduct a γ (stieltjesIndexOfSym s))) = stieltjesSymmetricSpan N d := by
  let S := stieltjesSymmetricSpan N d
  let ι := Sym (Fin (N + 1)) d
  let P (s : ι) := stieltjesProduct a γ (stieltjesIndexOfSym s)
  let : FiniteDimensional ℂ S := finiteDimensional_stieltjesSymmetricSpan N d
  have hP (s : ι) : P s ∈ S := by
    obtain ⟨V, hV⟩ := (isStieltjesOfIndex_stieltjesPoly ha hγ (stieltjesIndexOfSym s)).2.1
    exact prod_polynomial_eval_mem_stieltjesSymmetricSpan _
      (hV.2.1.le.trans (sum_stieltjesIndexOfSym_le s))
  let p (s : ι) : S := ⟨P s, hP s⟩
  have hli : LinearIndependent ℂ p := LinearIndependent.of_comp S.subtype
    (linearIndependent_stieltjesProducts ha hγ (injective_stieltjesIndexOfSym N d))
  have hcard : Fintype.card ι = Module.finrank ℂ S := le_antisymm hli.fintype_card_le_finrank
    ((finrank_stieltjesSymmetricSpan_le N d).trans_eq (card_stieltjesSymmetricIndices N d).symm)
  change Submodule.span ℂ (Set.range P) = S
  rw [show Set.range P = S.subtype '' Set.range p from Set.range_comp S.subtype p,
    Submodule.span_image, hli.span_eq_top_of_card_eq_finrank' hcard,
    Submodule.map_top, Submodule.range_subtype]

/-- Evaluation of symmetric polynomials as continuous maps on a set. -/
private def symmetricContinuousEval {N : ℕ} (K : Set (Fin N → ℝ)) :
    MvPolynomial.symmetricSubalgebra (Fin N) ℝ →ₐ[ℝ] C(K, ℝ) :=
  (MvPolynomial.aeval (fun i => (⟨fun z : K => z.1 i,
    (continuous_apply i).comp continuous_subtype_val⟩ : C(K, ℝ)))).comp
      (MvPolynomial.symmetricSubalgebra (Fin N) ℝ).val

/-- Pointwise evaluation of the continuous realization of a symmetric polynomial. -/
private theorem symmetricContinuousEval_apply {N : ℕ} {K : Set (Fin N → ℝ)}
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) (z : K) :
    symmetricContinuousEval K p z = p.1.eval z.1 := by
  let c (i : Fin N) : C(K, ℝ) :=
    ⟨fun z : K => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  have he : (ContinuousMap.evalAlgHom ℝ ℝ z : C(K, ℝ) →ₐ[ℝ] ℝ).comp
      (MvPolynomial.aeval c) = MvPolynomial.aeval z.1 := by
    ext i
    simp [c]
  exact congrArg (fun e : MvPolynomial (Fin N) ℝ →ₐ[ℝ] ℝ => e p.1) he

/-- Roots of a product of linear factors indexed by coordinates. -/
private theorem roots_prod_sub_coord {N : ℕ} (z : Fin N → ℝ) :
    (∏ i, (X - C (z i))).roots = (List.ofFn z : Multiset ℝ) := by
  rw [← Fin.univ_val_map, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map z),
    Multiset.map_map, Finset.prod_map_val]
  rfl

/-- Symmetric polynomials separate points of any set of ordered coordinate tuples. -/
private theorem symmetricContinuousEval_separatesPoints {N : ℕ} {K : Set (Fin N → ℝ)}
    (hK : ∀ z ∈ K, Monotone z) : (symmetricContinuousEval K).range.SeparatesPoints := by
  classical
  intro x y hxy
  by_contra! h
  let p (r : ℝ) : MvPolynomial (Fin N) ℝ :=
    ∏ j, (MvPolynomial.C r - MvPolynomial.X j)
  have hp (r : ℝ) : (p r).IsSymmetric := by
    intro σ
    simp only [p, map_prod, map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X]
    exact Fintype.prod_equiv σ _ _ fun _ => rfl
  have he (r : ℝ) : (∏ j, (r - x.1 j)) = ∏ j, (r - y.1 j) := by
    let P : MvPolynomial.symmetricSubalgebra (Fin N) ℝ := ⟨p r, hp r⟩
    let F := symmetricContinuousEval K P
    have e := h (F : K → ℝ) ⟨F, ⟨P, rfl⟩, rfl⟩
    simpa only [F, symmetricContinuousEval_apply, P, p, map_prod, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X] using e
  have hpoly : (∏ j, (X - C (x.1 j))) = ∏ j, (X - C (y.1 j)) := by
    apply Polynomial.funext
    intro r
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact he r
  have hperm : (List.ofFn x.1).Perm (List.ofFn y.1) := Multiset.coe_eq_coe.mp
    (by rw [← roots_prod_sub_coord, ← roots_prod_sub_coord, hpoly])
  have hxsort : (List.ofFn x.1).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => hK x.1 x.2 h.le
  have hysort : (List.ofFn y.1).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => hK y.1 y.2 h.le
  exact hxy (Subtype.ext (List.ofFn_injective (hperm.eq_of_pairwise' hxsort hysort)))

/-- DLMF §31.15(iii): the normalized products 31.15.8 form an orthonormal basis of `L²_ρ(Q)`;
stated as completeness: a function `f` with `|f|²ρ` integrable on `Q` that is orthogonal to every
product `S_𝐦(z_0) ⋯ S_𝐦(z_{N-1})` vanishes almost everywhere on `Q`. -/
@[dlmf 31.15.iii]
theorem stieltjesProduct_complete {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ j, 0 < γ j) {f : (Fin N → ℝ) → ℂ}
    (hf : MeasureTheory.IntegrableOn (fun z => ‖f z‖ ^ 2 * stieltjesWeight a γ z)
      (stieltjesBox a))
    (hfm : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (stieltjesBox a)))
    (horth : ∀ m, stieltjesInner a γ f (stieltjesProduct a γ m) = 0) :
    ∀ᵐ z ∂(MeasureTheory.volume.restrict (stieltjesBox a)), f z = 0 := by
  classical
  let Z := Fin N → ℝ
  let Q := stieltjesBox a
  let μ := (volume : Measure Z).restrict Q
  let w := stieltjesWeight a γ
  let F (z : Z) := f z * (w z : ℂ)
  have hQ : MeasurableSet Q := (isOpen_stieltjesBox a).measurableSet
  have hw : Integrable w μ := by
    simpa only [w, μ, Q, IntegrableOn, one_mul] using
      integrableOn_mul_stieltjesWeight ha hγ (F := fun _ => 1) continuous_const
  have hF : Integrable F μ := by
    have hc : ContinuousOn (fun z : Z => (w z : ℂ)) Q :=
      continuous_ofReal.comp_continuousOn (continuousOn_stieltjesWeight ha)
    refine (hf.add hw).mono' (hfm.mul (hc.aestronglyMeasurable hQ)) ?_
    filter_upwards [ae_restrict_mem hQ] with z hz
    have hwp : 0 ≤ w z := (stieltjesWeight_pos ha hz).le
    change ‖f z * (w z : ℂ)‖ ≤ ‖f z‖ ^ 2 * w z + w z
    rw [norm_mul, norm_real, Real.norm_of_nonneg hwp]
    have hn : ‖f z‖ ≤ ‖f z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖f z‖ - 1), norm_nonneg (f z)]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hn hwp
  let K := Set.univ.pi (fun j : Fin N => Icc (a j.castSucc) (a j.succ))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hQK : Q ⊆ K := fun _ hz j hj => Ioo_subset_Icc_self (hz j hj)
  have hKmon (z : Z) (hz : z ∈ K) : Monotone z := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have h : i.succ ≤ j.castSucc := Fin.le_def.mpr (Fin.lt_def.mp hij)
      exact (hz i (mem_univ i)).2.trans ((ha.monotone h).trans (hz j (mem_univ j)).1)
  have hI {g : Z → ℂ} (hg : Continuous g) : Integrable (fun z => g z * F z) μ :=
    IntegrableOn.continuousOn_mul_of_subset hg.continuousOn hF hK hQ hQK
  let L : Submodule ℂ (Z → ℂ) :=
    { carrier := {g | Integrable (fun z => g z * F z) μ ∧ ∫ z, g z * F z ∂μ = 0}
      zero_mem' := by simp
      add_mem' := by
        intro g h hg hh
        obtain ⟨hgI, hg₀⟩ := hg
        obtain ⟨hhI, hh₀⟩ := hh
        constructor
        · simpa only [Pi.add_apply, add_mul] using hgI.fun_add hhI
        · simp only [Pi.add_apply, add_mul, integral_add hgI hhI, hg₀, hh₀, add_zero]
      smul_mem' := by
        intro c g hg
        obtain ⟨hgI, hg₀⟩ := hg
        constructor
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hgI.const_mul c
        · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hg₀, mul_zero] }
  have hP (m : Fin N → ℕ) : stieltjesProduct a γ m ∈ L := by
    refine ⟨hI (continuous_stieltjesProduct _ _ _), ?_⟩
    have hm := horth m
    rw [stieltjesInner] at hm
    simp_rw [stieltjesProduct_conj_eq ha hγ] at hm
    rw [← hm]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by dsimp only [F, w]; ring
  have hSym (p : MvPolynomial (Fin N) ℂ) (hp : p.IsSymmetric) :
      (fun z : Z => p.eval (fun j => (z j : ℂ))) ∈ L := by
    have h := eval_mem_stieltjesSymmetricSpan_of_isSymmetric p hp
    rw [← span_stieltjesProduct_eq_symmetricSpan ha hγ p.totalDegree] at h
    exact (Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hP _)) h
  have hSymℝ (p : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) :
      Integrable (fun z : Z => p.1.eval z • F z) μ ∧ ∫ z, p.1.eval z • F z ∂μ = 0 := by
    have h := hSym (MvPolynomial.map Complex.ofRealHom p.1) (p.2.map Complex.ofRealHom)
    have he (z : Z) :
        (MvPolynomial.map Complex.ofRealHom p.1).eval (fun j => (z j : ℂ)) = (p.1.eval z : ℂ) := by
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ Complex.ofRealHom (fun j => (z j : ℂ)) p.1 =
        Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) z p.1)
      simpa only [RingHom.comp_id, Complex.ofRealHom_eq_coe] using
        (MvPolynomial.hom_eval₂ p.1 (RingHom.id ℝ) Complex.ofRealHom z).symm
    change Integrable (fun z : Z => (MvPolynomial.map _ _).eval _ * F z) μ ∧ _ at h
    simpa only [he, Complex.real_smul] using h
  have hF₀ : F =ᵐ[μ] 0 := by
    apply hF.ae_eq_zero_of_forall_integral_smul_eq_zero
    intro φ
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    simp only [zero_add]
    let B : ℝ := ∫ z, ‖F z‖ ∂μ
    have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
    let δ := ε / (B + 1)
    have hB₁ : 0 < B + 1 := by linarith
    have hδ : 0 < δ := div_pos hε hB₁
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A := (symmetricContinuousEval K).range
    have hsep : A.SeparatesPoints := symmetricContinuousEval_separatesPoints hKmon
    let g : C(K, ℝ) := ⟨fun z => φ z.1, φ.continuous.comp continuous_subtype_val⟩
    obtain ⟨P, hPδ⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep g δ hδ
    obtain ⟨p, hp⟩ := P.2
    have happrox (z : Z) (hz : z ∈ K) : ‖φ z - p.1.eval z‖ ≤ δ := by
      have ht := (ContinuousMap.norm_coe_le_norm (f := (P : C(K, ℝ)) - g) ⟨z, hz⟩).trans
        hPδ.le
      have hpe : (P : C(K, ℝ)) ⟨z, hz⟩ = p.1.eval z := by
        rw [← hp]
        exact symmetricContinuousEval_apply p ⟨z, hz⟩
      simpa only [ContinuousMap.sub_apply, hpe, g, ContinuousMap.coe_mk, norm_sub_rev] using ht
    have hφI : Integrable (fun z => φ z • F z) μ :=
      hF.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => φ.norm_coe_le_norm z)
    obtain ⟨hpI, hp₀⟩ := hSymℝ p
    have he : (∫ z, (φ z - p.1.eval z) • F z ∂μ) = ∫ z, φ z • F z ∂μ := by
      simp only [sub_smul, integral_sub hφI hpI, hp₀, sub_zero]
    rw [← he]
    have hbnd : ∀ᵐ z ∂μ, ‖(φ z - p.1.eval z) • F z‖ ≤ δ * ‖F z‖ := by
      filter_upwards [ae_restrict_mem hQ] with z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (happrox z (hQK hz)) (norm_nonneg _)
    have hnorm := norm_integral_le_of_norm_le (hF.norm.const_mul δ) hbnd
    rw [integral_const_mul] at hnorm
    exact hnorm.trans (calc
      δ * B ≤ δ * (B + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ hB₁.ne')
  filter_upwards [hF₀, ae_restrict_mem hQ] with z hz hzQ
  change f z * (w z : ℂ) = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_right (ofReal_ne_zero.mpr (stieltjesWeight_pos ha hzQ).ne')

end DLMF.Heun
