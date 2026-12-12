/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Spectral.Basic
import DLMF.AlgebraicAnalytic.Spectral.RegularProblems
import DLMF.AlgebraicAnalytic.ODE.SturmLiouville
import DLMFMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Self-adjoint extensions and Weyl's alternative (DLMF §1.18(ix))

The operators `T : E →ₗ.[ℂ] E` are partially defined linear maps on a complex Hilbert space.
The extension criterion uses TauCeti's `LinearPMap` results on formal adjoints.
For the Schrödinger equation, square integrability is taken near an endpoint.

## Main results

* `operatorSpectrum_eq_union`, `IsSelfAdjoint.operatorSpectrum_real`,
  `IsSymmetricOperator.exists_selfAdjoint_extension_iff`, `IsSymmetricOperator.adjoint_domain_eq`:
  spectra, deficiency indices and von Neumann's theory (§1.18(ix)).
* `allSolutionsL2Left_of_exists`, `rank_l2SolutionSpace_left`, `rank_l2SolutionSpace_add_two`,
  `limitPoint_iff_wronskian_tendsto_zero`: Weyl's alternative (§1.18(ix), 1.18.71).
-/

public noncomputable section

open Set Filter MeasureTheory Complex intervalIntegral
open scoped Topology InnerProductSpace ComplexConjugate

namespace DLMF.AlgebraicAnalytic

/-! ## §1.18(ix): mathematical background -/

section Background

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- §1.18(ix): the spectrum is the disjoint union of the point, continuous and residual
spectra. -/
@[dlmf 1.18.ix]
theorem operatorSpectrum_eq_union (T : E →ₗ.[ℂ] E) :
    operatorSpectrum T =
        operatorPointSpectrum T ∪ operatorContinuousSpectrum T ∪ operatorResidualSpectrum T ∧
      Disjoint (operatorPointSpectrum T) (operatorContinuousSpectrum T) ∧
      Disjoint (operatorPointSpectrum T) (operatorResidualSpectrum T) ∧
      Disjoint (operatorContinuousSpectrum T) (operatorResidualSpectrum T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    simp only [operatorSpectrum, operatorResolventSet, operatorPointSpectrum,
        operatorContinuousSpectrum,
      operatorResidualSpectrum, mem_compl_iff, mem_ofPred_eq, mem_union]
    tauto
  · exact Set.disjoint_left.mpr fun z h1 h2 => h1 h2.1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h1 h2.1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2.1

/-- §1.18(ix): the spectrum of a self-adjoint operator is a closed subset of `ℝ` and its
residual spectrum is empty. -/
@[dlmf 1.18.ix]
theorem IsSelfAdjoint.operatorSpectrum_real {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) :
    IsClosed (operatorSpectrum T) ∧ (∀ z ∈ operatorSpectrum T, z.im = 0) ∧
        operatorResidualSpectrum T = ∅ := by
  have hres : operatorResolventSet T =
      {z : ℂ | ∃ K : ℝ, 0 < K ∧
        ∀ v : T.domain, K * ‖(v : E)‖ ≤ ‖z • (v : E) - T v‖} := by
    ext z
    constructor
    · rintro ⟨_, _, C, hC⟩
      let D : ℝ := max C 1
      have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨D⁻¹, inv_pos.mpr hD, fun v => ?_⟩
      rw [inv_mul_le_iff₀ hD]
      exact (hC v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _))
    · rintro ⟨K, hK, hb⟩
      refine ⟨?_, ?_, K⁻¹, fun v => ?_⟩
      · exact LinearPMap.smul_sub_injective_of_norm_le hK hb
      · exact hT.denseRange_smul_sub_of_norm_le hK hb
      · rw [le_inv_mul_iff₀ hK]
        exact hb v
  refine ⟨?_, ?_, ?_⟩
  · exact (by rw [operatorSpectrum, hres]; exact
      (LinearPMap.isOpen_setOf_exists_pos_mul_norm_le_smul_sub T).isClosed_compl)
  · intro z hz
    by_contra hi
    apply hz
    refine ⟨hT.smul_sub_bijective hi |>.1, hT.denseRange_smul_sub hi, |z.im|⁻¹, ?_⟩
    intro v
    exact hT.isFormalAdjoint.norm_le_inv_abs_im_mul_norm_smul_sub hi v
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz.2 (hT.denseRange_smul_sub_of_injective hz.1)

/-- §1.18(ix): eigenvectors of a self-adjoint operator for distinct eigenvalues are
orthogonal. -/
@[dlmf 1.18.ix]
theorem IsSelfAdjoint.inner_eigenvectors_eq_zero {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    {z w : ℂ} (u v : T.domain) (hu : (u : E) ≠ 0) (hTu : T u = z • (u : E))
    (hTv : T v = w • (v : E)) (hzw : z ≠ w) : ⟪(u : E), (v : E)⟫_ℂ = 0 :=
  IsSymmetricOperator.inner_eq_zero ⟨hT.dense_domain, isFormalAdjoint_self_of_isSelfAdjoint hT⟩ u
      v hu hTu hTv hzw

/-- A symmetric operator is contained in its adjoint. -/
theorem IsSymmetricOperator.le_adjoint {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T) :
    T ≤ T.adjoint :=
  hT.2.le_adjoint hT.1

/-- The adjoint of a symmetric operator is densely defined. -/
theorem IsSymmetricOperator.dense_adjoint_domain {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) : Dense (T.adjoint.domain : Set E) :=
  hT.1.mono hT.le_adjoint.1

/-- A symmetric operator is contained in its closure `T**`. -/
theorem IsSymmetricOperator.le_adjoint_adjoint {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) : T ≤ T.adjoint.adjoint :=
  (LinearPMap.adjoint_isFormalAdjoint hT.1).le_adjoint hT.dense_adjoint_domain

/-- For a symmetric operator, `T** ≤ T*`. -/
theorem IsSymmetricOperator.adjoint_adjoint_le {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) : T.adjoint.adjoint ≤ T.adjoint := by
  refine LinearPMap.IsFormalAdjoint.le_adjoint hT.1 fun x y => ?_
  have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_adjoint_domain y ⟨x, hT.le_adjoint.1 x.2⟩
  rw [← hT.le_adjoint.2 rfl] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

/-- The closure `T**` of a symmetric operator is symmetric. -/
theorem IsSymmetricOperator.isFormalAdjoint_adjoint_adjoint {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) : T.adjoint.adjoint.IsFormalAdjoint T.adjoint.adjoint :=
  fun x y => by
    rw [LinearPMap.adjoint_isFormalAdjoint hT.dense_adjoint_domain x
        ⟨y, hT.adjoint_adjoint_le.1 y.2⟩,
      hT.adjoint_adjoint_le.2 (x := y) (y := ⟨y, hT.adjoint_adjoint_le.1 y.2⟩) rfl]

/-- Membership in the deficiency subspace `N_z = ker(T* - z)`. -/
theorem mem_deficiencySubspace_iff {T : E →ₗ.[ℂ] E} {z : ℂ} {y : E} :
    y ∈ deficiencySubspace T z ↔ ∃ hy : y ∈ T.adjoint.domain, T.adjoint ⟨y, hy⟩ = z • y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have hx' := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    exact hx'
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, LinearMap.mem_ker.mpr (sub_eq_zero.mpr h), rfl⟩

/-- The decomposition step of von Neumann's formula: every `x ∈ 𝓓(T*)` is `w + a + b` with
`w ∈ 𝓓(T**)`, `a ∈ N_i` and `b ∈ N_{-i}`. -/
theorem exists_decomposition_adjoint_domain {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T)
    {x : E} (hx : x ∈ T.adjoint.domain) :
    ∃ w ∈ T.adjoint.adjoint.domain, ∃ a ∈ deficiencySubspace T I,
      ∃ b ∈ deficiencySubspace T (-I), x = w + a + b := by
  let B := T.adjoint.adjoint
  let K : Submodule ℂ E := LinearMap.range (shiftedOperator B (-I))
  have hK : IsClosed (K : Set E) := by
    have h := hT.isFormalAdjoint_adjoint_adjoint.isClosed_range_smul_sub
      (LinearPMap.adjoint_isClosed hT.dense_adjoint_domain) (c := -I) (by simp)
    convert h using 1
    ext y
    simp [K, B, shiftedOperator_def]
  have : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨k, hk, n, hn, hkn⟩ := K.exists_add_mem_mem_orthogonal ((-I) • x - T.adjoint ⟨x, hx⟩)
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hk
  obtain ⟨hnA, hAn⟩ := LinearPMap.exists_adjoint_apply_eq_of_inner_smul_sub_eq_zero hT.1
    (c := -I) (y := n)
    fun t => by
      have h := (K.mem_orthogonal' n).mp hn _
        (LinearMap.mem_range_self (shiftedOperator B (-I)) ⟨t, hT.le_adjoint_adjoint.1 t.2⟩)
      have hTt : T t = T.adjoint.adjoint ⟨t, hT.le_adjoint_adjoint.1 t.2⟩ :=
        hT.le_adjoint_adjoint.2 rfl
      rw [hTt]
      exact h
  have hBA := hT.adjoint_adjoint_le
  have hkn' : -I • x - T.adjoint ⟨x, hx⟩ = (-I • (w : E) - B w) + n := by
    rw [hkn]; rfl
  have hAn' : T.adjoint ⟨n, hnA⟩ = I • n := by rw [hAn]; simp
  have ha : (I / 2) • n ∈ T.adjoint.domain := Submodule.smul_mem _ _ hnA
  have hAa : T.adjoint ⟨(I / 2) • n, ha⟩ = I • (I / 2) • n := by
    rw [show (⟨(I / 2) • n, ha⟩ : T.adjoint.domain) = (I / 2) • ⟨n, hnA⟩ from rfl,
      LinearPMap.map_smul, hAn', smul_comm]
  have hb : x - w - (I / 2) • n ∈ T.adjoint.domain :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hx (hBA.1 w.2)) ha
  refine ⟨w, w.2, (I / 2) • n, mem_deficiencySubspace_iff.mpr ⟨ha, hAa⟩, x - w - (I / 2) • n,
    mem_deficiencySubspace_iff.mpr ⟨hb, ?_⟩, by abel⟩
  have hBw : T.adjoint ⟨w, hBA.1 w.2⟩ = B w := (hBA.2 rfl).symm
  rw [show (⟨x - w - (I / 2) • n, hb⟩ : T.adjoint.domain) =
      ⟨x, hx⟩ - ⟨w, hBA.1 w.2⟩ - ⟨(I / 2) • n, ha⟩ from rfl,
    LinearPMap.map_sub, LinearPMap.map_sub, hBw, hAa, smul_smul,
    show I * (I / 2) = -(1 / 2) by linear_combination I_sq / 2]
  linear_combination (norm := module) -hkn' - I_sq • ((1 / 2 : ℂ) • n)

/-- For a symmetric `T`, the deficiency subspace `N_z = ker(T* - z)` is the orthogonal complement
of the range of `conj z - T`. -/
theorem IsSymmetricOperator.deficiencySubspace_eq_orthogonal {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) (z : ℂ) :
    deficiencySubspace T z = (LinearMap.range (shiftedOperator T (starRingEnd ℂ z)))ᗮ := by
  ext y
  constructor
  · intro hy
    obtain ⟨hy, hAy⟩ := mem_deficiencySubspace_iff.mp hy
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨t, rfl⟩
    have h := LinearPMap.adjoint_isFormalAdjoint hT.1 ⟨y, hy⟩ t
    rw [hAy, inner_smul_left] at h
    simp only [shiftedOperator_def, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, inner_sub_right, inner_smul_right]
    rw [sub_eq_zero]
    exact h
  · intro hy
    obtain ⟨hyA, hAy⟩ := LinearPMap.exists_adjoint_apply_eq_of_inner_smul_sub_eq_zero hT.1
      (c := starRingEnd ℂ z) (y := y) fun t =>
        (Submodule.mem_orthogonal' _ _).mp hy _ (LinearMap.mem_range_self _ t)
    exact mem_deficiencySubspace_iff.mpr ⟨hyA, by rw [hAy, RCLike.conj_conj]⟩

/-- If `‖z - w‖ < |ℑ w|`, a vector of `N_z` orthogonal to `N_w` vanishes. -/
theorem IsSymmetricOperator.eq_zero_of_mem_deficiencySubspace_of_mem_orthogonal
    {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T) {z w : ℂ} (hzw : ‖z - w‖ < |w.im|) {u : E}
    (hu : u ∈ deficiencySubspace T z) (hu' : u ∈ (deficiencySubspace T w)ᗮ) : u = 0 := by
  have hw : w.im ≠ 0 := abs_pos.mp ((norm_nonneg _).trans_lt hzw)
  set r := ‖z - w‖ * |w.im|⁻¹ with hr
  have hr1 : r < 1 := by
    rw [hr, mul_inv_lt_iff₀ (abs_pos.mpr hw), one_mul]; exact hzw
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨hu, hAu⟩ := mem_deficiencySubspace_iff.mp hu
  rw [hT.deficiencySubspace_eq_orthogonal, Submodule.orthogonal_orthogonal_eq_closure] at hu'
  let S : Set E := {k | ‖⟪u, k⟫_ℂ‖ ≤ r * ‖u‖ * ‖k‖}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hKS : (LinearMap.range (shiftedOperator T (starRingEnd ℂ w)) : Set E) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    have h := LinearPMap.adjoint_isFormalAdjoint hT.1 ⟨u, hu⟩ t
    rw [hAu, inner_smul_left] at h
    have hb := hT.2.norm_le_inv_abs_im_mul_norm_smul_sub (c := starRingEnd ℂ w)
      (by simpa using hw) t
    simp only [RCLike.im_to_complex, conj_im, abs_neg] at hb
    have h' : ⟪u, T t⟫_ℂ = starRingEnd ℂ z * ⟪u, (t : E)⟫_ℂ := h.symm
    have he : shiftedOperator T (starRingEnd ℂ w) t = starRingEnd ℂ w • (t : E) - T t := rfl
    have hk : ⟪u, starRingEnd ℂ w • (t : E) - T t⟫_ℂ =
        starRingEnd ℂ (w - z) * ⟪u, (t : E)⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, h', _root_.map_sub, sub_mul]
    simp only [S, Set.mem_ofPred_eq]
    rw [he, hk, norm_mul, RCLike.norm_conj]
    calc ‖w - z‖ * ‖⟪u, (t : E)⟫_ℂ‖ ≤ ‖w - z‖ * (‖u‖ * ‖(t : E)‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ ‖w - z‖ * (‖u‖ * (|w.im|⁻¹ * ‖starRingEnd ℂ w • (t : E) - T t‖)) := by gcongr
      _ = r * ‖u‖ * ‖starRingEnd ℂ w • (t : E) - T t‖ := by rw [hr, norm_sub_rev]; ring
  have hcl : u ∈ closure (LinearMap.range (shiftedOperator T (starRingEnd ℂ w)) : Set E) := by
    rw [← Submodule.topologicalClosure_coe]; exact hu'
  have huS : u ∈ S := closure_minimal hKS hS hcl
  simp only [S, Set.mem_ofPred_eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm] at huS
  have h0 : ‖u‖ ^ 2 * (1 - r) ≤ 0 := by nlinarith
  have h1 : ‖u‖ ^ 2 ≤ 0 := by
    by_contra h
    exact absurd h0 (not_le.mpr (mul_pos (lt_of_not_ge h) (by linarith)))
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _)))

/-- If `‖z - w‖ < |ℑ w|`, then `dim N_z ≤ dim N_w` (orthogonal projection onto `N_w` is
injective on `N_z`). -/
theorem IsSymmetricOperator.rank_deficiencySubspace_le {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) {z w : ℂ} (hzw : ‖z - w‖ < |w.im|) :
    Module.rank ℂ (deficiencySubspace T z) ≤ Module.rank ℂ (deficiencySubspace T w) := by
  have hc : IsClosed (deficiencySubspace T w : Set E) := by
    rw [hT.deficiencySubspace_eq_orthogonal]; exact Submodule.isClosed_orthogonal _
  have : CompleteSpace (deficiencySubspace T w) := hc.completeSpace_coe
  refine LinearMap.rank_le_of_injective
    ((deficiencySubspace T w).orthogonalProjectionOnto.toLinearMap ∘ₗ
      (deficiencySubspace T z).subtype) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  exact Subtype.ext (hT.eq_zero_of_mem_deficiencySubspace_of_mem_orthogonal hzw u.2
    (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hu))

/-- `dim N_z` is locally constant off the real axis. -/
theorem IsSymmetricOperator.eventually_rank_deficiencySubspace_eq {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᶠ w in nhds z, Module.rank ℂ (deficiencySubspace T w) =
      Module.rank ℂ (deficiencySubspace T z) := by
  have hz' : 0 < |z.im| / 2 := by positivity
  filter_upwards [Metric.ball_mem_nhds z hz'] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have him : |z.im| - |w.im| ≤ ‖w - z‖ := by
    have := abs_sub_abs_le_abs_sub z.im w.im
    have h2 := Complex.abs_im_le_norm (z - w)
    rw [Complex.sub_im] at h2
    rw [norm_sub_rev]; linarith
  refine le_antisymm (hT.rank_deficiencySubspace_le (by linarith))
    (hT.rank_deficiencySubspace_le (by rw [norm_sub_rev]; linarith))

/-- `dim N_z` is constant on each of the convex sets `s` avoiding the real axis. -/
theorem IsSymmetricOperator.rank_deficiencySubspace_eq_of_isPreconnected {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) {s : Set ℂ} (hs : IsPreconnected s)
    (hs0 : ∀ z ∈ s, z.im ≠ 0) {z w : ℂ} (hz : z ∈ s) (hw : w ∈ s) :
    Module.rank ℂ (deficiencySubspace T z) = Module.rank ℂ (deficiencySubspace T w) := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hlc : IsLocallyConstant fun v : s => Module.rank ℂ (deficiencySubspace T v) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    exact (continuous_subtype_val.tendsto v).eventually
      (hT.eventually_rank_deficiencySubspace_eq (hs0 v v.2))
  exact hlc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩

/-- §1.18(ix): for a symmetric operator, `dim N_z` is constant on the upper and on the lower
half-plane, so the deficiency indices `n₊ = dim N_i`, `n₋ = dim N_{-i}` describe all `N_z`. -/
@[dlmf 1.18.ix]
theorem IsSymmetricOperator.rank_deficiencySubspace {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T)
    {z : ℂ} (hz : z.im ≠ 0) :
    Module.rank ℂ (deficiencySubspace T z) =
      if 0 < z.im then (deficiencyIndices T).1 else (deficiencyIndices T).2 := by
  split_ifs with h
  · exact hT.rank_deficiencySubspace_eq_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      (fun v hv => (show (0 : ℝ) < v.im from hv).ne') h (by simp)
  · exact hT.rank_deficiencySubspace_eq_of_isPreconnected (convex_halfSpace_im_lt 0).isPreconnected
      (fun v hv => (show v.im < 0 from hv).ne) (lt_of_le_of_ne (not_lt.mp h) hz)
      (by simp)

/-- §1.18(ix) (von Neumann's formula): `𝓓(T*) = 𝓓(T**) + N_i + N_{-i}`, a direct sum. -/
@[dlmf 1.18.ix]
theorem IsSymmetricOperator.adjoint_domain_eq {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T) :
    T.adjoint.domain = T.adjoint.adjoint.domain ⊔ deficiencySubspace T I ⊔
        deficiencySubspace T (-I) ∧
      Disjoint T.adjoint.adjoint.domain (deficiencySubspace T I ⊔ deficiencySubspace T (-I)) ∧
      Disjoint (deficiencySubspace T I) (deficiencySubspace T (-I)) := by
  have hAd := hT.dense_adjoint_domain
  have hBA := hT.adjoint_adjoint_le
  have hle (z : ℂ) : deficiencySubspace T z ≤ T.adjoint.domain := fun y hy =>
    (mem_deficiencySubspace_iff.mp hy).1
  refine ⟨le_antisymm ?_ (sup_le (sup_le hBA.1 (hle I)) (hle (-I))), ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, a, ha, b, hb, hxe⟩ := exists_decomposition_adjoint_domain hT hx
    rw [hxe]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hw ha) hb
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv'
    obtain ⟨ha', hAa⟩ := mem_deficiencySubspace_iff.mp ha
    obtain ⟨hb', hAb⟩ := mem_deficiencySubspace_iff.mp hb
    have hBv : T.adjoint.adjoint ⟨a + b, hv⟩ = I • a - I • b := by
      rw [hBA.2 (x := ⟨a + b, hv⟩) (y := ⟨a, ha'⟩ + ⟨b, hb'⟩) rfl, LinearPMap.map_add, hAa, hAb,
        _root_.neg_smul, ← sub_eq_add_neg]
    have h1 := LinearPMap.adjoint_isFormalAdjoint hAd ⟨a + b, hv⟩ ⟨a, ha'⟩
    have h2 := LinearPMap.adjoint_isFormalAdjoint hAd ⟨a + b, hv⟩ ⟨b, hb'⟩
    rw [hBv, hAa] at h1
    rw [hBv, hAb] at h2
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_right, conj_I] at h1 h2
    have ha0 : ⟪a, a⟫_ℂ = 0 := by linear_combination (I / 2) * h1 + ⟪a, a⟫_ℂ * I_sq
    have hb0 : ⟪b, b⟫_ℂ = 0 := by linear_combination (-I / 2) * h2 + ⟪b, b⟫_ℂ * I_sq
    rw [inner_self_eq_zero.mp ha0, inner_self_eq_zero.mp hb0, add_zero]
  · rw [Submodule.disjoint_def]
    intro y h1 h2
    obtain ⟨hy, hAy⟩ := mem_deficiencySubspace_iff.mp h1
    obtain ⟨_, hAy'⟩ := mem_deficiencySubspace_iff.mp h2
    have h := hAy.symm.trans hAy'
    rw [← sub_eq_zero, ← sub_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by
      rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

/-- Adjoints reverse inclusions of densely defined operators. -/
theorem adjoint_le_adjoint_of_le {T S : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (h : T ≤ S) :
    S.adjoint ≤ T.adjoint := by
  refine LinearPMap.IsFormalAdjoint.le_adjoint hT fun t x => ?_
  have hx := LinearPMap.adjoint_isFormalAdjoint (hT.mono h.1) x ⟨t, h.1 t.2⟩
  rw [← h.2 rfl] at hx
  rw [← inner_conj_symm, ← hx, inner_conj_symm]

/-- The boundary form of `T*` on `𝓓(T**) + N_i + N_{-i}`:
`⟪T* p, q⟫ - ⟪p, T* q⟫ = -2i (⟪a, a'⟫ - ⟪b, b'⟫)` for `p = v + a + b`, `q = v' + a' + b'`. -/
theorem IsSymmetricOperator.inner_adjoint_sub_inner_adjoint {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) {v a b v' a' b' : E} (hv : v ∈ T.adjoint.adjoint.domain)
    (ha : a ∈ deficiencySubspace T I) (hb : b ∈ deficiencySubspace T (-I))
    (hv' : v' ∈ T.adjoint.adjoint.domain)
    (ha' : a' ∈ deficiencySubspace T I) (hb' : b' ∈ deficiencySubspace T (-I))
    (hp : v + a + b ∈ T.adjoint.domain) (hq : v' + a' + b' ∈ T.adjoint.domain) :
    ⟪T.adjoint ⟨v + a + b, hp⟩, v' + a' + b'⟫_ℂ - ⟪v + a + b, T.adjoint ⟨v' + a' + b', hq⟩⟫_ℂ =
      -2 * I * (⟪a, a'⟫_ℂ - ⟪b, b'⟫_ℂ) := by
  have hAd := hT.dense_adjoint_domain
  have hBA := hT.adjoint_adjoint_le
  obtain ⟨ha1, hAa⟩ := mem_deficiencySubspace_iff.mp ha
  obtain ⟨hb1, hAb⟩ := mem_deficiencySubspace_iff.mp hb
  obtain ⟨ha1', hAa'⟩ := mem_deficiencySubspace_iff.mp ha'
  obtain ⟨hb1', hAb'⟩ := mem_deficiencySubspace_iff.mp hb'
  have hsplit {v a b : E} (hv : v ∈ T.adjoint.adjoint.domain) (ha1 : a ∈ T.adjoint.domain)
      (hb1 : b ∈ T.adjoint.domain) (hp : v + a + b ∈ T.adjoint.domain) :
      T.adjoint ⟨v + a + b, hp⟩ =
        T.adjoint.adjoint ⟨v, hv⟩ + T.adjoint ⟨a, ha1⟩ + T.adjoint ⟨b, hb1⟩ := by
    rw [show (⟨v + a + b, hp⟩ : T.adjoint.domain) = ⟨v, hBA.1 hv⟩ + ⟨a, ha1⟩ + ⟨b, hb1⟩ from rfl,
      LinearPMap.map_add, LinearPMap.map_add, ← hBA.2 (x := ⟨v, hv⟩) (y := ⟨v, hBA.1 hv⟩) rfl]
  rw [hsplit hv ha1 hb1 hp, hsplit hv' ha1' hb1' hq, hAa, hAb, hAa', hAb']
  have h1 := hT.isFormalAdjoint_adjoint_adjoint ⟨v, hv⟩ ⟨v', hv'⟩
  have h2 := LinearPMap.adjoint_isFormalAdjoint hAd ⟨v, hv⟩ ⟨a', ha1'⟩
  have h3 := LinearPMap.adjoint_isFormalAdjoint hAd ⟨v, hv⟩ ⟨b', hb1'⟩
  have h4 : ⟪a, T.adjoint.adjoint ⟨v', hv'⟩⟫_ℂ = ⟪I • a, v'⟫_ℂ := by
    rw [← hAa, ← inner_conj_symm, LinearPMap.adjoint_isFormalAdjoint hAd ⟨v', hv'⟩ ⟨a, ha1⟩,
      inner_conj_symm]
  have h5 : ⟪b, T.adjoint.adjoint ⟨v', hv'⟩⟫_ℂ = ⟪-I • b, v'⟫_ℂ := by
    rw [← hAb, ← inner_conj_symm, LinearPMap.adjoint_isFormalAdjoint hAd ⟨v', hv'⟩ ⟨b, hb1⟩,
      inner_conj_symm]
  rw [hAa'] at h2
  rw [hAb'] at h3
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_I,
    _root_.map_neg, neg_neg] at h1 h2 h3 h4 h5 ⊢
  linear_combination h1 + h2 + h3 - h4 - h5

omit [CompleteSpace E] in
/-- For a symmetric `S` and `x ∈ 𝓓(S)`, `‖-i x - S x‖ = ‖i x - S x‖`. -/
theorem norm_neg_I_smul_sub_eq {S : E →ₗ.[ℂ] E} (hS : S.IsFormalAdjoint S) (x : S.domain) :
    ‖(-I) • (x : E) - S x‖ = ‖I • (x : E) - S x‖ := by
  have h1 := hS.norm_smul_sub_sq (-I) x
  have h2 := hS.norm_smul_sub_sq I x
  simp only [RCLike.im_to_complex, RCLike.re_to_complex, neg_im, neg_re, I_im, I_re,
    neg_zero, neg_one_sq, one_pow] at h1 h2
  rw [← h2] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- For a self-adjoint extension `S` of a symmetric `T`, every `a ∈ N_i` has a unique partner
`b ∈ N_{-i}` with `a + b ∈ 𝓓(S)`, and `‖b‖ = ‖a‖`; symmetrically for `b ∈ N_{-i}`. -/
theorem IsSymmetricOperator.deficiency_partner {T S : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) (hTS : T ≤ S) (hS : IsSelfAdjoint S) :
    S ≤ T.adjoint ∧ T.adjoint.adjoint ≤ S ∧
      (∀ c : ℂ, c.im ≠ 0 → ∀ y ∈ deficiencySubspace T c, y ∈ S.domain → y = 0) ∧
      (∀ a ∈ deficiencySubspace T I, ∃ b ∈ deficiencySubspace T (-I), a + b ∈ S.domain) ∧
      (∀ b ∈ deficiencySubspace T (-I), ∃ a ∈ deficiencySubspace T I, a + b ∈ S.domain) ∧
      (∀ a ∈ deficiencySubspace T I, ∀ b ∈ deficiencySubspace T (-I), a + b ∈ S.domain →
        ‖b‖ = ‖a‖) := by
  have hSd : Dense (S.domain : Set E) := hT.1.mono hTS.1
  have hSs : S.adjoint = S := LinearPMap.isSelfAdjoint_def.mp hS
  have hSA : S ≤ T.adjoint := by
    have := adjoint_le_adjoint_of_le hT.1 hTS; rwa [hSs] at this
  have hBS : T.adjoint.adjoint ≤ S := by
    have := adjoint_le_adjoint_of_le hSd hSA; rwa [hSs] at this
  refine ⟨hSA, hBS, ?_, ?_, ?_, ?_⟩
  · intro c hc y hy hyS
    obtain ⟨hyA, hAy⟩ := mem_deficiencySubspace_iff.mp hy
    exact hS.isFormalAdjoint.eq_zero_of_apply_eq_smul (x := ⟨y, hyS⟩) hc
      (by rw [hSA.2 (y := ⟨y, hyA⟩) rfl]; exact hAy)
  · intro a ha
    obtain ⟨haA, hAa⟩ := mem_deficiencySubspace_iff.mp ha
    obtain ⟨x, hx⟩ := hS.smul_sub_surjective (c := -I) (by simp) ((-2 * I) • a)
    have hxa : (x : E) - a ∈ T.adjoint.domain := Submodule.sub_mem _ (hSA.1 x.2) haA
    refine ⟨x - a, mem_deficiencySubspace_iff.mpr ⟨hxa, ?_⟩,
      by simpa only [add_sub_cancel] using x.2⟩
    rw [show (⟨x - a, hxa⟩ : T.adjoint.domain) = ⟨x, hSA.1 x.2⟩ - ⟨a, haA⟩ from rfl,
      LinearPMap.map_sub, ← hSA.2 rfl, hAa]
    linear_combination (norm := module) -hx
  · intro b hb
    obtain ⟨hbA, hAb⟩ := mem_deficiencySubspace_iff.mp hb
    obtain ⟨x, hx⟩ := hS.smul_sub_surjective (c := I) (by simp) ((2 * I) • b)
    have hxb : (x : E) - b ∈ T.adjoint.domain := Submodule.sub_mem _ (hSA.1 x.2) hbA
    refine ⟨x - b, mem_deficiencySubspace_iff.mpr ⟨hxb, ?_⟩,
      by simpa only [sub_add_cancel] using x.2⟩
    rw [show (⟨x - b, hxb⟩ : T.adjoint.domain) = ⟨x, hSA.1 x.2⟩ - ⟨b, hbA⟩ from rfl,
      LinearPMap.map_sub, ← hSA.2 rfl, hAb]
    linear_combination (norm := module) -hx
  · intro a ha b hb hab
    obtain ⟨haA, hAa⟩ := mem_deficiencySubspace_iff.mp ha
    obtain ⟨hbA, hAb⟩ := mem_deficiencySubspace_iff.mp hb
    have hSx : S ⟨a + b, hab⟩ = I • a - I • b := by
      rw [hSA.2 (y := ⟨a, haA⟩ + ⟨b, hbA⟩) rfl, LinearPMap.map_add, hAa, hAb, _root_.neg_smul,
        ← sub_eq_add_neg]
    have h := norm_neg_I_smul_sub_eq hS.isFormalAdjoint ⟨a + b, hab⟩
    rw [hSx] at h
    have e1 : (-I) • (a + b) - (I • a - I • b) = (-2 * I) • a := by module
    have e2 : I • (a + b) - (I • a - I • b) = (2 * I) • b := by module
    rw [e1, e2, norm_smul, norm_smul] at h
    have h2 : ‖-2 * I‖ = ‖2 * I‖ := by simp
    rw [h2] at h
    exact (mul_left_cancel₀ (by simp) h).symm

/-- The boundary form of `T*` (`inner_adjoint_sub_inner_adjoint`) for vectors given through
their decompositions. -/
theorem IsSymmetricOperator.inner_adjoint_sub_inner_adjoint_of_eq {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) {p q v a b v' a' b' : E} (hp : p ∈ T.adjoint.domain)
    (hq : q ∈ T.adjoint.domain) (hv : v ∈ T.adjoint.adjoint.domain)
    (ha : a ∈ deficiencySubspace T I) (hb : b ∈ deficiencySubspace T (-I))
    (hv' : v' ∈ T.adjoint.adjoint.domain)
    (ha' : a' ∈ deficiencySubspace T I) (hb' : b' ∈ deficiencySubspace T (-I))
    (hpe : p = v + a + b) (hqe : q = v' + a' + b') :
    ⟪T.adjoint ⟨p, hp⟩, q⟫_ℂ - ⟪p, T.adjoint ⟨q, hq⟩⟫_ℂ = -2 * I * (⟪a, a'⟫_ℂ - ⟪b, b'⟫_ℂ) := by
  subst hpe hqe
  exact hT.inner_adjoint_sub_inner_adjoint hv ha hb hv' ha' hb' hp hq

/-- Every self-adjoint extension `S` of a symmetric `T` is the restriction of `T*` to
`{v + w + U w : v ∈ 𝓓(T**), w ∈ N_i}` for a linear isometry `U` of `N_i` onto `N_{-i}`. -/
theorem IsSymmetricOperator.exists_isometry_of_isSelfAdjoint {T S : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) (hTS : T ≤ S) (hS : IsSelfAdjoint S) :
    ∃ U : deficiencySubspace T I ≃ₗᵢ[ℂ] deficiencySubspace T (-I),
      S ≤ T.adjoint ∧ ∀ x : E, x ∈ S.domain ↔
        ∃ v ∈ T.adjoint.adjoint.domain, ∃ w : deficiencySubspace T I,
          x = v + (w : E) + (U w : E) := by
  obtain ⟨hSA, hBS, hzero, hex, hex', hnorm⟩ := hT.deficiency_partner hTS hS
  choose f hf hfS using hex
  have huniq {a b b' : E} (hb : b ∈ deficiencySubspace T (-I))
      (hb' : b' ∈ deficiencySubspace T (-I)) (h : a + b ∈ S.domain) (h' : a + b' ∈ S.domain) :
      b = b' := by
    refine sub_eq_zero.mp (hzero (-I) (by simp) (b - b') (Submodule.sub_mem _ hb hb') ?_)
    rw [← add_sub_add_left_eq_sub b b' a]
    exact Submodule.sub_mem _ h h'
  let L : deficiencySubspace T I →ₗ[ℂ] deficiencySubspace T (-I) :=
    { toFun := fun a => ⟨f a a.2, hf a a.2⟩
      map_add' := fun a a' => Subtype.ext <| huniq (hf _ (a + a').2)
          (Submodule.add_mem _ (hf a a.2) (hf a' a'.2)) (hfS _ (a + a').2) (by
            convert Submodule.add_mem _ (hfS a a.2) (hfS a' a'.2) using 1
            simp only [Submodule.coe_add]
            abel)
      map_smul' := fun c a => Subtype.ext <| huniq (hf _ (c • a).2)
          (Submodule.smul_mem _ c (hf a a.2)) (hfS _ (c • a).2) (by
            convert Submodule.smul_mem _ c (hfS a a.2) using 1
            simp only [Submodule.coe_smul, RingHom.id_apply, smul_add]) }
  have hLn (a : deficiencySubspace T I) : ‖L a‖ = ‖a‖ := hnorm a a.2 _ (hf a a.2) (hfS a a.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [← norm_eq_zero, ← hLn, ha, norm_zero]
  have hsurj : Function.Surjective L := by
    intro b
    obtain ⟨a, ha, hab⟩ := hex' b b.2
    exact ⟨⟨a, ha⟩, Subtype.ext (huniq (hf a ha) b.2 (hfS a ha) hab)⟩
  let U : deficiencySubspace T I ≃ₗᵢ[ℂ] deficiencySubspace T (-I) :=
    { LinearEquiv.ofBijective L ⟨hinj, hsurj⟩ with norm_map' := hLn }
  refine ⟨U, hSA, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨v, hv, a, ha, b, hb, hxe⟩ := exists_decomposition_adjoint_domain hT (hSA.1 hx)
    have hab : a + b ∈ S.domain := by
      rw [show a + b = x - v by rw [hxe]; abel]
      exact Submodule.sub_mem _ hx (hBS.1 hv)
    refine ⟨v, hv, ⟨a, ha⟩, ?_⟩
    rw [hxe, huniq hb (hf a ha) hab (hfS a ha)]
    rfl
  · rintro ⟨v, hv, w, rfl⟩
    rw [add_assoc]
    exact Submodule.add_mem _ (hBS.1 hv) (hfS w w.2)

/-- Conversely, the restriction of `T*` to `{v + w + U w : v ∈ 𝓓(T**), w ∈ N_i}` for a linear
isometry `U` of `N_i` onto `N_{-i}` is a self-adjoint extension of `T`. -/
theorem IsSymmetricOperator.isSelfAdjoint_of_isometry {T S : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T)
    (U : deficiencySubspace T I ≃ₗᵢ[ℂ] deficiencySubspace T (-I)) (hSA : S ≤ T.adjoint)
    (hdom : ∀ x : E, x ∈ S.domain ↔ ∃ v ∈ T.adjoint.adjoint.domain,
      ∃ w : deficiencySubspace T I, x = v + (w : E) + (U w : E)) :
    T ≤ S ∧ IsSelfAdjoint S := by
  have hTA := hT.le_adjoint
  have hTS : T ≤ S := ⟨fun t ht => (hdom t).mpr ⟨t, hT.le_adjoint_adjoint.1 ht, 0, by simp⟩,
    fun x y hxy => by
      rw [hSA.2 (x := y) (y := ⟨y, hSA.1 y.2⟩) rfl]
      exact hTA.2 hxy⟩
  have hSd : Dense (S.domain : Set E) := hT.1.mono hTS.1
  have hUi (w w' : deficiencySubspace T I) :
      ⟪(U w : E), (U w' : E)⟫_ℂ = ⟪(w : E), (w' : E)⟫_ℂ := by
    rw [← Submodule.coe_inner, ← Submodule.coe_inner, U.inner_map_map]
  have hsym : S.IsFormalAdjoint S := fun x y => by
    obtain ⟨v, hv, w, hx⟩ := (hdom x).mp x.2
    obtain ⟨v', hv', w', hy⟩ := (hdom y).mp y.2
    rw [hSA.2 (x := x) (y := ⟨x, hSA.1 x.2⟩) rfl, hSA.2 (x := y) (y := ⟨y, hSA.1 y.2⟩) rfl]
    have h := hT.inner_adjoint_sub_inner_adjoint_of_eq (hSA.1 x.2) (hSA.1 y.2) hv w.2 (U w).2
      hv' w'.2 (U w').2 hx hy
    rw [hUi, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h
  have hS'A : S.adjoint ≤ T.adjoint := adjoint_le_adjoint_of_le hT.1 hTS
  have hS'S : S.adjoint ≤ S := by
    have hdomS : ∀ y ∈ S.adjoint.domain, y ∈ S.domain := by
      intro y hy
      obtain ⟨v, hv, a, ha, b, hb, hye⟩ := exists_decomposition_adjoint_domain hT (hS'A.1 hy)
      have key (w : deficiencySubspace T I) :
          ⟪(U w : E), b - (U ⟨a, ha⟩ : E)⟫_ℂ = 0 := by
        have hx : (0 : E) + w + U w ∈ S.domain := (hdom _).mpr ⟨0, Submodule.zero_mem _, w, rfl⟩
        have h := hT.inner_adjoint_sub_inner_adjoint_of_eq (hSA.1 hx) (hS'A.1 hy)
          (Submodule.zero_mem _) w.2 (U w).2 hv ha hb rfl hye
        have h2 := LinearPMap.adjoint_isFormalAdjoint hSd ⟨y, hy⟩ ⟨_, hx⟩
        rw [← hSA.2 (x := ⟨_, hx⟩) rfl, ← hS'A.2 (x := ⟨y, hy⟩) rfl, ← inner_conj_symm,
          ← h2, inner_conj_symm, sub_self, eq_comm, mul_eq_zero] at h
        have h3 : ⟪(w : E), a⟫_ℂ - ⟪(U w : E), b⟫_ℂ = 0 := h.resolve_left (by simp)
        rw [inner_sub_right, ← sub_eq_zero.mp h3, hUi w ⟨a, ha⟩]
        exact sub_self _
      have hb' : b - (U ⟨a, ha⟩ : E) ∈ deficiencySubspace T (-I) :=
        Submodule.sub_mem _ hb (U ⟨a, ha⟩).2
      have h0 := key (U.symm ⟨_, hb'⟩)
      rw [LinearIsometryEquiv.apply_symm_apply, inner_self_eq_zero, sub_eq_zero] at h0
      exact (hdom y).mpr ⟨v, hv, ⟨a, ha⟩, by rw [hye, h0]⟩
    refine ⟨hdomS, fun x y hxy => ?_⟩
    rw [hS'A.2 (x := x) (y := ⟨x, hS'A.1 x.2⟩) rfl, hSA.2 (x := y) (y := ⟨y, hSA.1 y.2⟩) rfl]
    congr 1
    exact Subtype.ext hxy
  exact ⟨hTS, LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hS'S (hsym.le_adjoint hSd))⟩

/-- §1.18(ix): with equal deficiency indices, the self-adjoint extensions of a symmetric `T`
are the restrictions of `T*` to `{v + w + Uw : v ∈ 𝓓(T**), w ∈ N_i}` for the linear
isometries `U : N_i → N_{-i}` onto `N_{-i}`. -/
@[dlmf 1.18.ix]
theorem IsSymmetricOperator.selfAdjoint_extension_iff {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T)
    (S : E →ₗ.[ℂ] E) :
    (T ≤ S ∧ IsSelfAdjoint S) ↔
      ∃ U : deficiencySubspace T I ≃ₗᵢ[ℂ] deficiencySubspace T (-I),
        S ≤ T.adjoint ∧ ∀ x : E, x ∈ S.domain ↔
          ∃ v ∈ T.adjoint.adjoint.domain, ∃ w : deficiencySubspace T I,
            x = v + (w : E) + (U w : E) := by
  refine ⟨fun h => hT.exists_isometry_of_isSelfAdjoint h.1 h.2, ?_⟩
  rintro ⟨U, hSA, hdom⟩
  exact hT.isSelfAdjoint_of_isometry U hSA hdom

/-- §1.18(ix) (von Neumann): a symmetric operator `T` has a self-adjoint extension if and only
if its deficiency indices are equal, that is, if and only if there is a linear isometry of `N_i`
onto `N_{-i}`. DLMF's deficiency indices are Hilbert dimensions; the Hamel ranks
`deficiencyIndices T` determine them only for separable `E`, so the criterion is stated with the
isometry. The forward implication with `deficiencyIndices` is
`IsSymmetricOperator.deficiencyIndices_eq_of_selfAdjoint_extension`. -/
@[dlmf 1.18.ix]
theorem IsSymmetricOperator.exists_selfAdjoint_extension_iff {T : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) :
    (∃ S : E →ₗ.[ℂ] E, T ≤ S ∧ IsSelfAdjoint S) ↔
      Nonempty (deficiencySubspace T I ≃ₗᵢ[ℂ] deficiencySubspace T (-I)) := by
  constructor
  · rintro ⟨S, hTS, hS⟩
    obtain ⟨U, -⟩ := hT.exists_isometry_of_isSelfAdjoint hTS hS
    exact ⟨U⟩
  · rintro ⟨U⟩
    let F : (T.adjoint.adjoint.domain × deficiencySubspace T I) →ₗ[ℂ] E :=
      T.adjoint.adjoint.domain.subtype.comp (LinearMap.fst ℂ _ _) +
        (deficiencySubspace T I).subtype.comp (LinearMap.snd ℂ _ _) +
        (deficiencySubspace T (-I)).subtype.comp
          (U.toLinearEquiv.toLinearMap.comp (LinearMap.snd ℂ _ _))
    have hdom (x : E) : x ∈ LinearMap.range F ↔ ∃ v ∈ T.adjoint.adjoint.domain,
        ∃ w : deficiencySubspace T I, x = v + (w : E) + (U w : E) := by
      constructor
      · rintro ⟨⟨v, w⟩, rfl⟩
        exact ⟨v, v.2, w, rfl⟩
      · rintro ⟨v, hv, w, rfl⟩
        exact ⟨(⟨v, hv⟩, w), rfl⟩
    have hle : LinearMap.range F ≤ T.adjoint.domain := fun x hx => by
      obtain ⟨v, hv, w, rfl⟩ := (hdom x).mp hx
      exact add_mem (add_mem (hT.adjoint_adjoint_le.1 hv) (mem_deficiencySubspace_iff.mp w.2).1)
        (mem_deficiencySubspace_iff.mp (U w).2).1
    have hS := hT.isSelfAdjoint_of_isometry (S := T.adjoint.domRestrict (LinearMap.range F)) U
      (T.adjoint.domRestrict_le) (fun x => by
        rw [LinearPMap.domRestrict_domain, Submodule.mem_inf, hdom]
        exact ⟨fun h => h.1, fun h => ⟨h, hle ((hdom x).mpr h)⟩⟩)
    exact ⟨_, hS⟩

/-- The easy half of von Neumann's criterion: a symmetric operator with a self-adjoint
extension has equal deficiency indices. -/
theorem IsSymmetricOperator.deficiencyIndices_eq_of_selfAdjoint_extension {T S : E →ₗ.[ℂ] E}
    (hT : IsSymmetricOperator T) (hTS : T ≤ S) (hS : IsSelfAdjoint S) :
    (deficiencyIndices T).1 = (deficiencyIndices T).2 := by
  obtain ⟨U, -⟩ := hT.exists_isometry_of_isSelfAdjoint hTS hS
  exact U.toLinearEquiv.rank_eq

end Background

/-- Solutions on `(a, b)`, `b > c`, of `w'' = (q(min x c) - z) w` solve `-w'' + q w = z w` on
`(a, c]`, with `deriv w = w'` there. -/
theorem isSchrodingerSolutionOn_of_min {q : ℝ → ℝ} {a b c : ℝ} {z : ℂ} (hcb : c < b)
    {w w' : ℝ → ℂ}
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t ∧ HasDerivAt w' (((q (min t c) : ℂ) - z) * w t) t) :
    IsSchrodingerSolutionOn q z w (Ioc a c) ∧ ∀ t ∈ Ioc a c, deriv w t = w' t := by
  have hmem (t : ℝ) (ht : t ∈ Ioc a c) : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_lt hcb⟩
  refine ⟨fun t ht => ?_, fun t ht => (hw t (hmem t ht)).1.deriv⟩
  have he : deriv w =ᶠ[𝓝 t] w' := by
    filter_upwards [Ioo_mem_nhds (hmem t ht).1 (hmem t ht).2] with s hs using (hw s hs).1.deriv
  refine ⟨by rw [he.eq_of_nhds]; exact (hw t (hmem t ht)).1, ?_⟩
  have h2 := (hw t (hmem t ht)).2.congr_of_eventuallyEq he
  rwa [min_eq_left ht.2] at h2

/-- §1.18(ix), Weyl's alternative (part 1): if all solutions of `-f'' + q f = z f` are square
integrable near the end point `a` for one `z ∈ ℂ`, then so for every `z ∈ ℂ` (limit circle
case). Here `q` is real and continuous on `(a, c]`. -/
@[dlmf 1.18.ix]
theorem allSolutionsL2Left_of_exists {q : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hq : ContinuousOn q (Ioc a c)) {z₀ : ℂ} (h : AllSolutionsL2Left q z₀ a c) :
    IsLimitCircleLeft q a c := by
  intro z f hf
  obtain ⟨b, hcb, u, v, u', v', hu, hv, hW⟩ := exists_schrodinger_fundamental hac hq z₀
  obtain ⟨hus, -⟩ := isSchrodingerSolutionOn_of_min hcb hu
  obtain ⟨hvs, -⟩ := isSchrodingerSolutionOn_of_min hcb hv
  have hu2 := h u hus
  have hv2 := h v hvs
  have hmem (t : ℝ) (ht : t ∈ Ioc a c) : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_lt hcb⟩
  set W0 := u c * v' c - u' c * v c
  have hWt (t : ℝ) (ht : t ∈ Ioc a c) : u t * v' t - u' t * v t = W0 :=
    wronskian_eq_of_ode (S := Ioo a b) ht.2 (fun s hs => ⟨ht.1.trans_le hs.1,
      hs.2.trans_lt hcb⟩) hu hv
  have hfc : ContinuousOn f (Ioc a c) := fun t ht => (hf t ht).1.continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ioc a c) := fun t ht =>
    (hv t (hmem t ht)).1.continuousAt.continuousWithinAt
  have huc : ContinuousOn u (Ioc a c) := fun t ht =>
    (hu t (hmem t ht)).1.continuousAt.continuousWithinAt
  -- the variation of the Wronskians `W(f, v)`, `W(f, u)`
  have hvar (w w' : ℝ → ℂ)
      (hw : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t ∧ HasDerivAt w' (((q (min t c) : ℂ) - z₀) * w t) t)
      (hwc : ContinuousOn w (Ioc a c)) (d : ℝ) (hd : d ∈ Ioc a c) (t : ℝ) (ht : t ∈ Ioc a d) :
      ‖f t * w' t - deriv f t * w t‖ ≤ ‖f d * w' d - deriv f d * w d‖ +
        ‖z - z₀‖ * ∫ s in Ioc t d, ‖f s‖ * ‖w s‖ := by
    have hsub : uIcc t d ⊆ Ioc a c := by
      rw [uIcc_of_le ht.2]; exact fun s hs => ⟨ht.1.trans_le hs.1, hs.2.trans hd.2⟩
    have hder (s : ℝ) (hs : s ∈ uIcc t d) : HasDerivAt (fun s => f s * w' s - deriv f s * w s)
        ((z - z₀) * (f s * w s)) s := by
      have hs' := hsub hs
      have := ((hf s hs').1.mul (hw s (hmem s hs')).2).sub ((hf s hs').2.mul (hw s (hmem s hs')).1)
      convert this using 1
      rw [min_eq_left hs'.2]
      ring
    have hint : IntervalIntegrable (fun s => (z - z₀) * (f s * w s)) volume t d :=
      (continuousOn_const.mul ((hfc.mul hwc).mono hsub)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    rw [intervalIntegral.integral_of_le ht.2] at hftc
    have hn : ‖∫ s in Ioc t d, (z - z₀) * (f s * w s)‖ ≤
        ‖z - z₀‖ * ∫ s in Ioc t d, ‖f s‖ * ‖w s‖ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_mul]
      exact MeasureTheory.integral_const_mul _ _
    have := norm_sub_norm_le (f t * w' t - deriv f t * w t) (f d * w' d - deriv f d * w d)
    have e : f t * w' t - deriv f t * w t - (f d * w' d - deriv f d * w d) =
        -∫ s in Ioc t d, (z - z₀) * (f s * w s) := by rw [hftc]; ring
    rw [e, norm_neg] at this
    linarith
  set κ := z - z₀
  have hW0 : 0 < ‖W0‖ := norm_pos_iff.mpr hW
  set ρ := ‖W0‖ / (4 * (‖κ‖ + 1))
  have hρ : 0 < ρ := by positivity
  have hg : IntegrableOn (fun s => ‖u s‖ ^ 2 + ‖v s‖ ^ 2) (Ioc a c) :=
    ((memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).mp hu2).add
      ((memLp_two_iff_integrable_sq_norm hv2.aestronglyMeasurable).mp hv2)
  have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (f := fun s => ‖u s‖ ^ 2 + ‖v s‖ ^ 2) (a := a) (b := c)
    (by rw [uIcc_of_le hac.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hg)
  have htend : Tendsto (fun x => ∫ s in a..x, (‖u s‖ ^ 2 + ‖v s‖ ^ 2)) (𝓝[>] a) (𝓝 0) := by
    have h1 := hcont a left_mem_uIcc
    rw [uIcc_of_le hac.le, ContinuousWithinAt, intervalIntegral.integral_same] at h1
    exact h1.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hac))
  obtain ⟨d, hdρ, hd⟩ := ((htend.eventually (gt_mem_nhds hρ)).and (Ioo_mem_nhdsGT hac)).exists
  rw [intervalIntegral.integral_of_le hd.1.le] at hdρ
  have hdc : d ∈ Ioc a c := ⟨hd.1, hd.2.le⟩
  have hsubd : Ioc a d ⊆ Ioc a c := Ioc_subset_Ioc le_rfl hd.2.le
  have hres {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Ioc a c))) :
      MemLp w 2 (volume.restrict (Ioc a d)) := hw.mono_measure (Measure.restrict_mono hsubd le_rfl)
  have hsmall : 2 * ‖κ‖ * ∫ s in Ioc a d, (‖u s‖ ^ 2 + ‖v s‖ ^ 2) ≤ ‖W0‖ / 2 := by
    have : 2 * ‖κ‖ * ρ ≤ ‖W0‖ / 2 := by
      simp only [ρ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg κ]
    exact le_trans (by gcongr) this
  have hI := integrableOn_sq_of_variation (f := f) (u := u) (v := v)
    (P := fun t => f t * v' t - deriv f t * v t) (Q := fun t => f t * u' t - deriv f t * u t)
    (W0 := W0) (κ := κ) hd.1 hW (hfc.mono hsubd) (hres hu2) (hres hv2)
    (fun t ht => by rw [← hWt t (hsubd ht)]; ring)
    (fun t ht => hvar v v' hv hvc d hdc t ht) (fun t ht => hvar u u' hu huc d hdc t ht) hsmall
  have hI2 : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioc d c) :=
    (((hfc.mono fun s (hs : s ∈ Icc d c) => ⟨hd.1.trans_le hs.1, hs.2⟩).norm.pow 2
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (memLp_two_iff_integrable_sq_norm (hfc.aestronglyMeasurable measurableSet_Ioc)).mpr ?_
  rw [← Ioc_union_Ioc_eq_Ioc hd.1.le hd.2.le]
  exact hI.union hI2

open Classical in
/-- §1.18(ix), Weyl's alternative (part 2): for `ℑz ≠ 0` there is always a nonzero solution
square integrable near `a`; so `dim N_z = 1` on `(a, c)` (limit point) or `2` (limit
circle). -/
@[dlmf 1.18.ix]
theorem rank_l2SolutionSpace_left {q : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hq : ContinuousOn q (Ioc a c)) {z : ℂ} (hz : z.im ≠ 0) :
    Module.rank ℂ (l2SolutionSpace q z (Ioo a c)) =
      if IsLimitCircleLeft q a c then 2 else 1 := by
  sorry

/-- §1.18(ix): the deficiency indices of `𝓛` on `(a, b)` are `n₁ + n₂ - 2`, where `n₁, n₂`
are the dimensions of the `L²` solution spaces on `(a, c)` and `(c, b)` (independent of `c`):
`dim N_z(a, b) + 2 = dim N_z(a, c) + dim N_z(c, b)` for `ℑz ≠ 0`. -/
@[dlmf 1.18.ix]
theorem rank_l2SolutionSpace_add_two {q : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hq : ContinuousOn q (Ioo a b)) {z : ℂ} (hz : z.im ≠ 0) :
    Module.rank ℂ (l2SolutionSpace q z (Ioo a b)) + 2 =
      Module.rank ℂ (l2SolutionSpace q z (Ioo a c)) +
        Module.rank ℂ (l2SolutionSpace q z (Ioo c b)) := by
  sorry

/-- §1.18(ix): in the limit point case at `a` the Lagrange bracket of any two elements of the
maximal domain vanishes at `a` (so there are no nonzero boundary values 1.18.71 at `a`); in the
limit circle case there are elements with nonzero bracket. -/
@[dlmf 1.18.ix, dlmf 1.18.E71]
theorem limitPoint_iff_wronskian_tendsto_zero {q : ℝ → ℝ} {a b c : ℝ} (hac : a < c)
    (hcb : c < b) (hq : ContinuousOn q (Ioo a b)) :
    ¬ IsLimitCircleLeft q a c ↔ ∀ f ∈ schrodingerMaxDomainC2 q a b,
      ∀ g ∈ schrodingerMaxDomainC2 q a b,
        Tendsto (wronskianC f (fun x => conj (g x))) (𝓝[>] a) (𝓝 0) := by
  sorry

end DLMF.AlgebraicAnalytic
