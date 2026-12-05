/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Spectral.Basic
import DLMF.Bessel.Basic.Equation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Function.L2Space
import DLMFMathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import DLMFMathlib.Analysis.Fourier.DirichletKernel
public import DLMFMathlib.Analysis.Fourier.PoissonKernel
import DLMFMathlib.Analysis.InnerProductSpace.LinearPMap.Spectrum
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.HilbertBasis
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Norm
import DLMF.AlgebraicAnalytic.Spectral.RegularProblems
import DLMF.AlgebraicAnalytic.ODE.SturmLiouville

/-!
# Linear second-order differential operators and eigenfunction expansions (DLMF §1.18)

DLMF §1.18 surveys the spectral theory of `𝓛 = -d²/dx² + q(x)` (1.18.28). The Hilbert-space
facts of §1.18(i)–(ii) are Mathlib's (`HilbertBasis`, `lp`, `MeasureTheory.L2`; pointers in
`DLMF.AlgebraicAnalytic.Spectral.MathlibCoverage`). The `L²` expansions, the regular problems
and the trigonometric examples live in `DLMF.AlgebraicAnalytic.Spectral.RegularProblems`.

## Main results

* `hermiteFunction_eigen`, `hermiteFunction_hilbertBasis`: the Hermite example
  (DLMF 1.18.41–1.18.43).
* `IsEigenfunctionTransform.integral_norm_sq`, `IsEigenfunctionTransform.ae_eq_integral`,
  `IsDiagonalizedBy.inner_apply`, `IsDiagonalizedBy.inner_resolvent`: expansions over
  continuous and mixed spectra (DLMF 1.18.46–1.18.52, 1.18.64–1.18.66).
* `tendsto_stieltjes_inversion`, `tendsto_sokhotski_plemelj`: DLMF 1.18.53, 1.18.54.
* `besselOperator_sqrt_mul_besselJ`, `tendsto_hankel_kernel`, `tendsto_fourier_cos_sin`: the Hankel
  and Fourier integral theorems (DLMF 1.18.55–1.18.59).
* `exists_bound_state_of_integral_nonpos`: Simon's bound-state theorem (§1.18(viii)).
* `operatorSpectrum_eq_union`, `IsSelfAdjoint.operatorSpectrum_real`,
  `IsSymmetricOperator.exists_selfAdjoint_extension_iff`, `IsSymmetricOperator.adjoint_domain_eq`:
  spectra, deficiency indices and von Neumann's theory (§1.18(ix)).
* `allSolutionsL2Left_of_exists`, `rank_l2SolutionSpace_left`, `rank_l2SolutionSpace_add_two`,
  `limitPoint_iff_wronskian_tendsto_zero`: Weyl's alternative (§1.18(ix), 1.18.71).

## Implementation notes

The Hermite results use the TauCeti Hermite-function API; `ofReal_hermiteFunction`
identifies the DLMF normalization.

DLMF's `⟨u, v⟩` is linear in `u`, Mathlib's `⟪u, v⟫` in `v`: DLMF's `⟨f, φₙ⟩` is `⟪φₙ, f⟫`.
-/

public noncomputable section

open Set Filter MeasureTheory Complex intervalIntegral
open scoped Topology InnerProductSpace ComplexConjugate

namespace DLMF.AlgebraicAnalytic

/-! ### Hermite's equation on `ℝ` -/

/-- DLMF 1.18.41–1.18.42: the Hermite functions satisfy
`-φₙ'' + x² φₙ = (2n + 1) φₙ`. -/
@[dlmf 1.18.E41, dlmf 1.18.E42]
theorem hermiteFunction_eigen (n : ℕ) (x : ℝ) :
    hermiteOperator (fun x : ℝ => (TauCeti.hermiteFunction n x : ℂ)) x =
      (2 * n + 1 : ℂ) * TauCeti.hermiteFunction n x := by
  have hd : deriv (fun x : ℝ => (TauCeti.hermiteFunction n x : ℂ)) =
      fun x : ℝ => ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
    funext y
    exact ((TauCeti.hasDerivAt_hermiteFunction n y).differentiableAt.hasDerivAt.ofReal_comp).deriv
  rw [hermiteOperator, schrodingerOperator, hd,
    (TauCeti.hasDerivAt_deriv_hermiteFunction n x).ofReal_comp.deriv]
  push_cast
  ring

/-- DLMF 1.18.42–1.18.43: the Hermite functions are an orthonormal basis of `L²(ℝ)`; hence
`f = Σₙ (∫ φₙ(y) f(y) dy) φₙ` in `L²` for `f ∈ L²(ℝ)` (1.18.43, convergence as in §1.18(ii)). -/
@[dlmf 1.18.E42, dlmf 1.18.E43]
theorem hermiteFunction_hilbertBasis :
    ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℂ) =ᵐ[volume] fun x => (TauCeti.hermiteFunction n x : ℂ) := by
  refine ⟨TauCeti.hermiteHilbertBasis ℂ, fun n => ?_⟩
  rw [congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) n]
  simpa using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n

/-! ## §1.18(vi), §1.18(viii): continuous and mixed spectra -/

section Transform

variable {X : Set ℝ} {ν : Measure ℝ} {φ : ℝ → ℝ → ℂ}
  {U : Lp ℂ 2 (volume.restrict X) ≃ₗᵢ[ℂ] Lp ℂ 2 ν}

/-- DLMF 1.18.48 and 1.18.65 (Plancherel): `∫_X |f|² = ∫ |f̂(λ)|² dν(λ)`, that is
`∫_X |f|² = ∫_{σ_c} |f̂(λ)|² dλ + Σ_{σ_p} |f̂(lam)|²` for the spectral measure `ν` of
`IsEigenfunctionTransform`, for compactly supported continuous `f`. -/
@[dlmf 1.18.E48, dlmf 1.18.E65]
theorem IsEigenfunctionTransform.integral_norm_sq (hU : IsEigenfunctionTransform X ν φ U)
    (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict X)) (hc : Continuous f)
    (hcs : HasCompactSupport f) (hX : tsupport f ⊆ X) :
    ∫ x in X, ‖f x‖ ^ 2 = ∫ μ, ‖eigenCoeff X φ f μ‖ ^ 2 ∂ν := by
  rw [hf.integral_norm_sq_eq_norm_toLp_sq, ← U.norm_map (hf.toLp f),
    ← Lp.integral_norm_sq_eq_norm_sq (U (hf.toLp f))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hU f hf hc hcs hX] with t ht
  rw [ht]

/-- The coefficient of a real test function: `conj ĥ(λ) = ∫ h φ_λ`. -/
theorem conj_eigenCoeff_ofReal {h : ℝ → ℝ} (hhX : tsupport h ⊆ X) (μ : ℝ) :
    conj (eigenCoeff X φ (fun x => (h x : ℂ)) μ) = ∫ x in tsupport h, (h x : ℂ) * φ μ x := by
  have hz (x : ℝ) (hx : x ∉ tsupport h) : (h x : ℂ) = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [eigenCoeff_def, ← integral_conj,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [hz x fun h' => hx (hhX h')]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
  simp only [map_mul, conj_ofReal, conj_conj]

/-- Weak form of the expansion 1.18.46: tested against a real continuous compactly supported
`h`, the inverse transform of `f̂` gives `f`. -/
theorem IsEigenfunctionTransform.integral_mul_eq [SFinite ν]
    (hU : IsEigenfunctionTransform X ν φ U)
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict X)) (hc : Continuous f)
    (hcs : HasCompactSupport f) (hX : tsupport f ⊆ X)
    {h : ℝ → ℝ} (hhc : Continuous h) (hhs : HasCompactSupport h) (hhX : tsupport h ⊆ X)
    (hint : Integrable (fun p : ℝ × ℝ => eigenCoeff X φ f p.1 * φ p.1 p.2)
      (ν.prod (volume.restrict (tsupport h)))) :
    Integrable (fun x => (h x : ℂ) * ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν) ∧
      ∫ x, (h x : ℂ) * ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν = ∫ x, (h x : ℂ) * f x := by
  set K := tsupport h
  have hz (x : ℝ) (hx : x ∉ K) : (h x : ℂ) = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨C, hC⟩ := hhc.bounded_above_of_compact_support hhs
  have hint' : Integrable (fun p : ℝ × ℝ => (h p.2 : ℂ) * (eigenCoeff X φ f p.1 * φ p.1 p.2))
      (ν.prod (volume.restrict K)) :=
    hint.bdd_mul (c := C) (continuous_ofReal.comp (hhc.comp continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa using hC p.2)
  have hsupp : Function.support (fun x => (h x : ℂ) * ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν) ⊆ K :=
    fun x hx => by_contra fun h' => hx (by simp only [hz x h', zero_mul])
  have hgi : IntegrableOn (fun x => (h x : ℂ) * ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν) K := by
    have := hint'.integral_prod_right
    simp only [MeasureTheory.integral_const_mul] at this
    exact this
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hgi, ?_⟩
  have hfL := hU f hf hc hcs hX
  have hhm : MemLp (fun x => (h x : ℂ)) 2 (volume.restrict X) :=
    ((continuous_ofReal.comp hhc).memLp_of_hasCompactSupport (hhs.comp_left ofReal_zero)).restrict X
  have hhL := hU _ hhm (continuous_ofReal.comp hhc) (hhs.comp_left ofReal_zero)
    ((tsupport_comp_subset ofReal_zero h).trans hhX)
  calc ∫ x, (h x : ℂ) * ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν
      = ∫ x in K, ∫ μ, (h x : ℂ) * (eigenCoeff X φ f μ * φ μ x) ∂ν := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [MeasureTheory.integral_const_mul, hz x hx, zero_mul])]
        simp only [MeasureTheory.integral_const_mul]
    _ = ∫ μ, (∫ x in K, (h x : ℂ) * (eigenCoeff X φ f μ * φ μ x)) ∂ν := by
        exact integral_integral_swap (f := fun x μ => (h x : ℂ) * (eigenCoeff X φ f μ * φ μ x))
          hint'.swap
    _ = ∫ μ, conj (eigenCoeff X φ (fun x => (h x : ℂ)) μ) * eigenCoeff X φ f μ ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun μ => ?_)
        simp only [conj_eigenCoeff_ofReal hhX, ← MeasureTheory.integral_mul_const]
        congr 1 with x
        ring
    _ = ∫ x in X, conj ((h x : ℂ)) * f x := by
        have e := U.inner_map_map (hhm.toLp _) (hf.toLp f)
        rw [L2.inner_def, L2.inner_def] at e
        have e2 : ∫ μ, conj (eigenCoeff X φ (fun x => (h x : ℂ)) μ) * eigenCoeff X φ f μ ∂ν =
            ∫ μ, ⟪(U (hhm.toLp _) : ℝ → ℂ) μ, (U (hf.toLp f) : ℝ → ℂ) μ⟫_ℂ ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hhL, hfL] with μ h1 h2
          simp only [RCLike.inner_apply', h1, h2]
        rw [e2, e]
        refine integral_congr_ae ?_
        filter_upwards [hhm.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
        simp only [RCLike.inner_apply', h1, h2]
    _ = ∫ x, (h x : ℂ) * f x := by
        simp only [conj_ofReal]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [hz x fun h' => hx (hhX h'), zero_mul])

/-- DLMF 1.18.46 and 1.18.64 (eigenfunction expansion):
`f(x) = ∫_{σ_c} f̂(λ) φ_λ(x) dλ + Σ_{σ_p} f̂(lam) φ_{lam}(x)` for almost every `x ∈ X`, for
compactly supported continuous `f` such that `(λ, x) ↦ f̂(λ) φ_λ(x)` is jointly integrable on
`σ × K` for every compact `K ⊆ X`. This includes joint measurability of `(λ, x) ↦ φ_λ(x)`
where `f̂ ≠ 0`; it holds when `φ` is jointly measurable and bounded on each `σ × K` and `f̂` is
`ν`-integrable. The boundary of `X` is assumed null, as it is for an interval. -/
@[dlmf 1.18.E46, dlmf 1.18.E64]
theorem IsEigenfunctionTransform.ae_eq_integral [SFinite ν]
    (hU : IsEigenfunctionTransform X ν φ U) (hXf : volume (frontier X) = 0)
    (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict X)) (hc : Continuous f)
    (hcs : HasCompactSupport f) (hX : tsupport f ⊆ X)
    (hint : ∀ K : Set ℝ, IsCompact K → K ⊆ X →
      Integrable (fun p : ℝ × ℝ => eigenCoeff X φ f p.1 * φ p.1 p.2) (ν.prod (volume.restrict K))) :
    ∀ᵐ x ∂(volume.restrict X), f x = ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν := by
  have hO : IsOpen (interior X) := isOpen_interior
  have hloc : LocallyIntegrableOn
      (fun x => f x - ∫ μ, eigenCoeff X φ f μ * φ μ x ∂ν) (interior X) volume := by
    refine (hc.locallyIntegrable.locallyIntegrableOn _).sub fun x hx => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
    have hsub : Metric.closedBall x (ε / 2) ⊆ X :=
      ((Metric.closedBall_subset_ball (by linarith)).trans hball).trans interior_subset
    exact ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by positivity)),
      (hint _ (isCompact_closedBall x _) hsub).integral_prod_right⟩
  have hmain := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgs hgO => by
    have hgX := hgO.trans interior_subset
    obtain ⟨hi, he⟩ := hU.integral_mul_eq hf hc hcs hX hg.continuous hgs hgX
      (hint _ hgs.isCompact hgX)
    have hfi : Integrable (fun x => (g x : ℂ) * f x) :=
      ((continuous_ofReal.comp hg.continuous).mul hc).integrable_of_hasCompactSupport
        (hgs.comp_left ofReal_zero).mul_right
    simp only [real_smul, mul_sub]
    rw [integral_sub hfi hi, he, sub_self]
  have hint0 : ∀ᵐ x ∂(volume.restrict X), x ∈ interior X := by
    rw [ae_restrict_iff (p := fun x => x ∈ interior X) hO.measurableSet]
    refine measure_mono_null (fun x hx => ?_) hXf
    have hx' := not_imp.mp hx
    exact ⟨subset_closure hx'.1, hx'.2⟩
  filter_upwards [hint0, ae_restrict_of_ae hmain] with x h1 h2
  exact sub_eq_zero.mp (h2 h1)

/-- DLMF 1.18.49 and 1.18.51 with `F(λ) = λ`: if `U` diagonalizes `T`, then
`⟨Tf, f⟩ = ∫ λ |f̂(λ)|² dν(λ)` for `f ∈ 𝓓(T)` (in Mathlib's convention
`⟨Tf, f⟩ = ⟪f, Tf⟫`). -/
@[dlmf 1.18.E49, dlmf 1.18.E51]
theorem IsDiagonalizedBy.inner_apply
    {T : Lp ℂ 2 (volume.restrict X) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict X)}
    (hT : IsDiagonalizedBy T U) (f : T.domain) :
    ⟪(f : Lp ℂ 2 (volume.restrict X)), T f⟫_ℂ =
      ∫ μ, (μ : ℂ) * ‖(U f : ℝ → ℂ) μ‖ ^ 2 ∂ν := by
  rw [← U.inner_map_map, L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hT f] with t ht
  rw [ht, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rfl

/-- DLMF 1.18.52 and 1.18.66 (matrix elements of the resolvent): if `U` diagonalizes `T`,
`z ∉ σ` and `(z - T)u = f`, then `⟨(z - T)⁻¹ f, f⟩ = ⟨u, f⟩ = ∫ |f̂(λ)|² dν(λ)/(z - λ)`, which
for the mixed spectral measure is
`Σ_{σ_p} |f̂(lam)|²/(z - lam) + ∫_{σ_c} |f̂(λ)|² dλ/(z - λ)`. -/
@[dlmf 1.18.E52, dlmf 1.18.E66]
theorem IsDiagonalizedBy.inner_resolvent
    {T : Lp ℂ 2 (volume.restrict X) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict X)}
    (hT : IsDiagonalizedBy T U) {z : ℂ} (hz : ∀ᵐ t ∂ν, z ≠ ((t : ℝ) : ℂ)) (u : T.domain)
    (f : Lp ℂ 2 (volume.restrict X)) (hf : z • (u : Lp ℂ 2 (volume.restrict X)) - T u = f) :
    ⟪f, (u : Lp ℂ 2 (volume.restrict X))⟫_ℂ =
      ∫ μ, ‖(U f : ℝ → ℂ) μ‖ ^ 2 / (z - μ) ∂ν := by
  have hUf : U f = z • U (u : Lp ℂ 2 (volume.restrict X)) - U (T u) := by
    rw [← hf]
    simp only [map_sub, map_smul]
  rw [← U.inner_map_map, L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hz, hT u,
    Lp.coeFn_sub (z • U (u : Lp ℂ 2 (volume.restrict X))) (U (T u)),
    Lp.coeFn_smul z (U (u : Lp ℂ 2 (volume.restrict X)))] with t hzt hTu hsub hsmul
  have hval : (U f : ℝ → ℂ) t = (z - t) * (U u : ℝ → ℂ) t := by
    rw [hUf, hsub, Pi.sub_apply, hsmul, hTu]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hu : (U u : ℝ → ℂ) t = (U f : ℝ → ℂ) t / (z - t) := by
    rw [hval]
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr hzt)).symm
  rw [hu, div_eq_inv_mul, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rw [mul_comm]
  rfl

end Transform

/-- DLMF 1.18.53 (Stieltjes inversion): for `h ∈ L¹(ℝ)` continuous at `μ` and
`G(z) = ∫ h(λ) dλ/(z - λ)` (the right side of 1.18.52 with `h = |f̂|²`),
`lim_{ν→0+} (2πi)⁻¹ (G(μ - iν) - G(μ + iν)) = h(μ)`; in particular it is `0` when `h`
vanishes near `μ` (`μ ∉ σ_c`). -/
@[dlmf 1.18.E53]
theorem tendsto_stieltjes_inversion {h : ℝ → ℝ} (hh : Integrable h) {μ : ℝ}
    (hc : ContinuousAt h μ) :
    Tendsto (fun ν : ℝ => (1 / (2 * Real.pi * I)) *
      ((∫ t : ℝ, (h t : ℂ) / ((μ : ℂ) - ν * I - t)) -
        ∫ t : ℝ, (h t : ℂ) / ((μ : ℂ) + ν * I - t))) (𝓝[>] 0) (𝓝 (h μ)) := by
  have hg : Integrable fun t => (h t : ℂ) := hh.ofReal
  have hcc : Tendsto (fun t => (h t : ℂ)) (𝓝 μ) (𝓝 (h μ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hc.tendsto
  have hP := Real.tendsto_integral_poissonKernelLine_mul hg (hcc.mono_left nhdsWithin_le_nhds)
    (hcc.mono_left nhdsWithin_le_nhds)
  rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at hP
  refine hP.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hint : ∀ c : ℂ, c.im ≠ 0 → Integrable fun t : ℝ => (h t : ℂ) / (c - t) := by
    intro c hc0
    have hne : ∀ t : ℝ, c - t ≠ 0 := fun t ht => hc0 (by simpa using congrArg Complex.im ht)
    have hb := hg.bdd_mul (c := 1 / |c.im|)
      (f := fun t : ℝ => (c - t)⁻¹) (Continuous.inv₀ (by fun_prop) hne).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [norm_inv, ← one_div]
        gcongr
        simpa using Complex.abs_im_le_norm (c - t))
    refine hb.congr (Eventually.of_forall fun t => ?_)
    simp only; rw [div_eq_inv_mul]
  have h1 : ((μ : ℂ) - ν * I).im ≠ 0 := by simp; exact hν.ne'
  have h2 : ((μ : ℂ) + ν * I).im ≠ 0 := by simp; exact hν.ne'
  rw [← MeasureTheory.integral_sub (hint _ h1) (hint _ h2), ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have d1 : (μ : ℂ) - ν * I - t ≠ 0 := fun ht => h1 (by simpa using congrArg Complex.im ht)
  have d2 : (μ : ℂ) + ν * I - t ≠ 0 := fun ht => h2 (by simpa using congrArg Complex.im ht)
  have hprod : ((μ : ℂ) - ν * I - t) * ((μ : ℂ) + ν * I - t) = ((t - μ) ^ 2 + ν ^ 2 : ℝ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hpos : (((t - μ) ^ 2 + ν ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Real.poissonKernelLine]
  rw [div_sub_div _ _ d1 d2, hprod]
  push_cast
  field_simp
  ring_nf

/-- The integral of an odd function vanishes. -/
private lemma integral_eq_zero_of_odd {F : ℝ → ℂ} (hF : ∀ u, F (-u) = -F u) :
    ∫ u, F u = 0 := by
  have h := integral_neg_eq_self F volume
  simp only [hF, MeasureTheory.integral_neg] at h
  linear_combination -h / 2

/-- The integral of an odd function over a symmetric set vanishes. -/
private lemma integral_indicator_eq_zero_of_odd {T : Set ℝ} (hT : ∀ u, -u ∈ T ↔ u ∈ T)
    {k : ℝ → ℂ} (hk : ∀ u, k (-u) = -k u) : ∫ u, T.indicator k u = 0 :=
  integral_eq_zero_of_odd fun u => by
    by_cases hu : u ∈ T
    · rw [indicator_of_mem ((hT u).2 hu), indicator_of_mem hu, hk]
    · rw [indicator_of_notMem (mt (hT u).1 hu), indicator_of_notMem hu, neg_zero]

/-- DLMF 1.18.54 (Sokhotski–Plemelj):
`lim_{ε→0+} ∫ f(y)/(x ± iε - y) dy = ⨍ f(y)/(x - y) dy ∓ iπ f(x)`.

DLMF assumes only `f ∈ C(X)`; continuity alone does not make the principal value exist, and
the statement is made for continuously differentiable `f` with compact support on `X = ℝ`
(Hölder continuity at `x` and integrability suffice). The principal value is the limit of
the integrals over `|x - y| > δ`. -/
@[dlmf 1.18.E54]
theorem tendsto_sokhotski_plemelj {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f)
    (x : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ pv : ℂ, Tendsto (fun δ : ℝ => ∫ y in {y : ℝ | δ < |x - y|}, f y / (x - y)) (𝓝[>] 0)
        (𝓝 pv) ∧
      Tendsto (fun ε : ℝ => ∫ y : ℝ, f y / ((x : ℂ) + s * ε * I - y)) (𝓝[>] 0)
        (𝓝 (pv - s * Real.pi * I * f x)) := by
  have hfc : Continuous f := hf.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hf one_ne_zero
  obtain ⟨R, hR0, hRs⟩ : ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, R < |u| → f (x - u) = 0 := by
    obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall x
    refine ⟨max r 1, by positivity, fun u hu => ?_⟩
    by_contra hne
    have h1 := hr (subset_tsupport f hne)
    rw [Metric.mem_closedBall, Real.dist_eq, show x - u - x = -u by ring, abs_neg] at h1
    linarith [le_max_left r 1]
  set G : ℝ → ℂ := fun u => (f (x - u) - f x) / u with hG
  have hGb : ∀ u, ‖G u‖ ≤ L := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hG]
    have h := hL.dist_le_mul (x - u) x
    rw [dist_eq_norm, dist_eq_norm, show x - u - x = -u by ring, norm_neg,
      Real.norm_eq_abs] at h
    simp only [hG, norm_div, Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (abs_pos.2 hu)]
    exact h
  have hGm : Measurable G := by simp only [hG]; fun_prop
  set B : Set ℝ := Icc (-R) R with hB
  have hBm : MeasurableSet B := measurableSet_Icc
  have hBi : ∀ c : ℝ, Integrable (B.indicator fun _ : ℝ => c) :=
    fun c => (integrable_indicator_iff hBm).2 (integrableOn_const measure_Icc_lt_top.ne)
  have hBG : ∀ (S : Set ℝ), MeasurableSet S → ∀ k : ℝ → ℂ, Measurable k → (∀ u, ‖k u‖ ≤ 1) →
      Integrable ((S ∩ B).indicator fun u => G u * k u) := by
    intro S hS k hk hk1
    refine (hBi L).mono' ((hGm.mul hk).indicator (hS.inter hBm)).aestronglyMeasurable ?_
    · refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ S ∩ B
      · rw [indicator_of_mem hu, indicator_of_mem hu.2, norm_mul]
        simpa using mul_le_mul (hGb u) (hk1 u) (norm_nonneg _) (by
          have := hGb u; exact (norm_nonneg _).trans this)
      · rw [indicator_of_notMem hu, norm_zero]
        by_cases hb : u ∈ B
        · rw [indicator_of_mem hb]
          exact L.2
        · rw [indicator_of_notMem hb]
  set pv : ℂ := ∫ u, B.indicator G u with hpv
  have hBsymm : ∀ u, -u ∈ B ↔ u ∈ B := fun u => by
    simp only [hB, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlimG : ∀ (k : ℝ → ℝ → ℂ), (∀ δ, 0 < δ → Measurable (k δ)) →
      (∀ δ, 0 < δ → ∀ u, ‖k δ u‖ ≤ 1) →
      (∀ u, u ≠ 0 → Tendsto (fun δ => k δ u) (𝓝[>] 0) (𝓝 1)) →
      ∀ (T : ℝ → Set ℝ), (∀ δ, 0 < δ → MeasurableSet (T δ)) →
      (∀ u, u ≠ 0 → ∀ᶠ δ in 𝓝[>] 0, u ∈ T δ) →
      Tendsto (fun δ => ∫ u, (T δ ∩ B).indicator (fun u => G u * k δ u) u) (𝓝[>] 0)
        (𝓝 pv) := by
    intro k hkm hk1 hk T hTm hT
    refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun _ => (L : ℝ))
      ?_ ?_ (hBi L) ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (hBG _ (hTm δ hδ) _ (hkm δ hδ) (hk1 δ hδ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ T δ ∩ B
      · rw [indicator_of_mem hu, indicator_of_mem hu.2, norm_mul]
        calc ‖G u‖ * ‖k δ u‖ ≤ L * 1 :=
              mul_le_mul (hGb u) (hk1 δ hδ u) (norm_nonneg _) L.2
          _ = L := mul_one _
      · rw [indicator_of_notMem hu, norm_zero]
        by_cases hb : u ∈ B
        · rw [indicator_of_mem hb]; exact L.2
        · rw [indicator_of_notMem hb]
    · filter_upwards [Measure.ae_ne volume 0] with u hu
      by_cases hb : u ∈ B
      · have h := (hk u hu).const_mul (G u)
        rw [mul_one] at h
        rw [indicator_of_mem hb]
        refine h.congr' ?_
        filter_upwards [hT u hu] with δ hδ
        rw [indicator_of_mem (show u ∈ T δ ∩ B from ⟨hδ, hb⟩)]
      · rw [indicator_of_notMem hb]
        exact tendsto_const_nhds.congr fun δ =>
          (indicator_of_notMem (fun (h : u ∈ T δ ∩ B) => hb h.2) _).symm
  refine ⟨pv, ?_, ?_⟩
  · set T : ℝ → Set ℝ := fun δ => {u : ℝ | δ < |u|} with hT
    have hTm : ∀ δ, MeasurableSet (T δ) := fun δ =>
      measurableSet_lt measurable_const continuous_abs.measurable
    have h := hlimG (fun _ _ => 1) (fun _ _ => measurable_const) (fun _ _ _ => by simp)
      (fun _ _ => tendsto_const_nhds) T (fun δ _ => hTm δ) (fun u hu => by
        filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hu)] with δ hδ
        exact hδ.2)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR0] with δ hδ
    have hS : MeasurableSet {y : ℝ | δ < |x - y|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [← MeasureTheory.integral_indicator hS, ← integral_sub_left_eq_self
      ({y : ℝ | δ < |x - y|}.indicator fun y => f y / ((x : ℂ) - y)) volume x]
    have hi2 : Integrable ((T δ ∩ B).indicator fun u => f x / u) := by
      refine (hBi (‖f x‖ / δ)).mono'
        ((by fun_prop : Measurable fun u : ℝ => f x / u).indicator
          ((hTm δ).inter hBm)).aestronglyMeasurable ?_
      refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ T δ ∩ B
      · rw [indicator_of_mem hu, indicator_of_mem hu.2, norm_div, Complex.norm_real,
          Real.norm_eq_abs]
        have h1 : δ < |u| := hu.1
        exact div_le_div_of_nonneg_left (norm_nonneg _) hδ.1 h1.le
      · rw [indicator_of_notMem hu, norm_zero]
        by_cases hb : u ∈ B
        · rw [indicator_of_mem hb]; exact div_nonneg (norm_nonneg _) hδ.1.le
        · rw [indicator_of_notMem hb]
    have hodd := integral_indicator_eq_zero_of_odd (T := T δ ∩ B)
      (fun u => by simp only [mem_inter_iff, hT, mem_ofPred_eq, abs_neg, hBsymm])
      (k := fun u => f x / u) (fun u => by push_cast; ring)
    rw [← add_zero (∫ u, (T δ ∩ B).indicator (fun u => G u * 1) u), ← hodd,
      ← MeasureTheory.integral_add (hBG _ (hTm δ) _ measurable_const (fun _ => by simp)) hi2]
    congr 1; funext u
    simp only [mul_one]
    by_cases hu : u ∈ T δ
    · have hu' : δ < |u| := hu
      have hu0 : u ≠ 0 := fun h => by rw [h, abs_zero] at hu'; linarith [hδ.1]
      have hmem : x - u ∈ {y : ℝ | δ < |x - y|} := by simpa using hu'
      rw [indicator_of_mem hmem]
      by_cases hb : u ∈ B
      · rw [indicator_of_mem (show u ∈ T δ ∩ B from ⟨hu, hb⟩),
          indicator_of_mem (show u ∈ T δ ∩ B from ⟨hu, hb⟩)]
        have : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0
        simp only [hG]
        rw [← add_div, sub_add_cancel]
        push_cast
        ring
      · rw [indicator_of_notMem (fun (h : u ∈ T δ ∩ B) => hb h.2),
          indicator_of_notMem (fun (h : u ∈ T δ ∩ B) => hb h.2)]
        have hbu : R < |u| := by
          simp only [hB, mem_Icc, not_and_or, not_le] at hb
          rcases hb with hb | hb
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hRs u hbu, zero_div, add_zero]
    · have hu' : ¬ δ < |u| := hu
      have hmem : x - u ∉ {y : ℝ | δ < |x - y|} := by simpa using hu'
      rw [indicator_of_notMem hmem, indicator_of_notMem (fun (h : u ∈ T δ ∩ B) => hu h.1),
        indicator_of_notMem (fun (h : u ∈ T δ ∩ B) => hu h.1), add_zero]
  · have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    set k : ℝ → ℝ → ℂ := fun ε u => ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ) with hk
    have hkm : ∀ ε, 0 < ε → Measurable (k ε) := fun ε _ => by simp only [hk]; fun_prop
    have hk1 : ∀ ε, 0 < ε → ∀ u, ‖k ε u‖ ≤ 1 := by
      intro ε hε u
      simp only [hk, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg ε]
    have hk0 : ∀ u, u ≠ 0 → Tendsto (fun ε => k ε u) (𝓝[>] 0) (𝓝 1) := by
      intro u hu
      have hpos : 0 < u ^ 2 := by positivity
      have hc : ContinuousAt (fun ε : ℝ => ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) 0 :=
        (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
          fun ε => by positivity)).continuousAt
      have h := hc.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        div_self hpos.ne', ofReal_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h1 := hlimG k hkm hk1 hk0 (fun _ => univ) (fun _ _ => MeasurableSet.univ)
      (fun _ _ => Eventually.of_forall fun _ => mem_univ _)
    simp only [univ_inter] at h1
    -- the Poisson part
    have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hcs
    have hgi : Integrable fun u => f (x - u) := hfi.comp_sub_left x
    have hgc : Tendsto (fun u => f (x - u)) (𝓝 0) (𝓝 (f x)) := by
      have := ((by fun_prop : Continuous fun u : ℝ => f (x - u)).tendsto 0)
      simpa using this
    have h3 := Real.tendsto_integral_poissonKernelLine_mul hgi
      (hgc.mono_left nhdsWithin_le_nhds) (hgc.mono_left nhdsWithin_le_nhds)
    rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h3
    have hlim := h1.sub (h3.const_mul ((s : ℂ) * Real.pi * I))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    -- the odd part
    have hi2 : Integrable (B.indicator fun u => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by
      refine (hBi (‖f x‖ / ε)).mono'
        ((by fun_prop : Measurable fun u : ℝ => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)).indicator
          hBm).aestronglyMeasurable ?_
      refine Eventually.of_forall fun u => ?_
      by_cases hb : u ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem hb, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2),
          div_eq_mul_inv (‖f x‖)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hε]
        nlinarith [sq_nonneg (|u| - ε), sq_abs u]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb, norm_zero]
    have hodd := integral_indicator_eq_zero_of_odd (T := B) hBsymm
      (k := fun u => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) (fun u => by push_cast; ring)
    have hi3 : Integrable fun u => (Real.poissonKernelLine 0 ε u : ℂ) * f (x - u) :=
      hgi.bdd_mul (c := 1 / (Real.pi * ε))
        (Complex.continuous_ofReal.comp
          (Real.continuous_poissonKernelLine 0 hε)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.poissonKernelLine_nonneg 0 hε t)]
          exact Real.poissonKernelLine_le 0 hε t)
    have hi1 := hBG univ MeasurableSet.univ (k ε) (hkm ε hε) (hk1 ε hε)
    simp only [univ_inter] at hi1
    have hi12 : Integrable fun u => B.indicator (fun u => G u * k ε u) u +
        B.indicator (fun u => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) u := hi1.add hi2
    rw [← add_zero (∫ u, B.indicator (fun u => G u * k ε u) u), ← hodd,
      ← MeasureTheory.integral_add hi1 hi2, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub hi12
        (hi3.const_mul _), ← integral_sub_left_eq_self
        (fun y => f y / ((x : ℂ) + s * ε * I - y)) volume x]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    have hD : ((u ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; positivity
    have hden : (x : ℂ) + s * ε * I - ((x - u : ℝ) : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      rcases hs with rfl | rfl <;> simp at this <;> linarith
    have hinv : 1 / ((x : ℂ) + s * ε * I - ((x - u : ℝ) : ℂ)) =
        (u - s * ε * I) / ((u ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_div_iff hden hD]
      push_cast
      ring_nf
      rw [I_sq, hs2]
      ring
    have hGu : G u * (u : ℂ) ^ 2 = (f (x - u) - f x) * u := by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      have : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
      simp only [hG]
      field_simp
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [div_eq_mul_one_div, hinv]
    by_cases hb : u ∈ B
    · rw [indicator_of_mem hb, indicator_of_mem hb]
      clear_value G
      generalize G u = g at hGu ⊢
      simp only [hk, Real.poissonKernelLine, sub_zero]
      push_cast at hD ⊢
      field_simp
      linear_combination hGu
    · rw [indicator_of_notMem hb, indicator_of_notMem hb]
      have hbu : R < |u| := by
        simp only [hB, mem_Icc, not_and_or, not_le] at hb
        rcases hb with hb | hb
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hRs u hbu]
      ring

/-- DLMF 1.18.55: `√x J_ν(x√λ)` is an eigenfunction of the Bessel operator with eigenvalue
`λ ≥ 0` on `(0, ∞)` (real `ν`, Mathlib's `Complex.besselJ`, principal powers). -/
@[dlmf 1.18.E55]
theorem besselOperator_sqrt_mul_besselJ (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 < x) :
    besselOperator ν (fun y => (Real.sqrt y : ℂ) * Complex.besselJ ν (y * Real.sqrt t)) x =
      (t : ℂ) * ((Real.sqrt x : ℂ) * Complex.besselJ ν (x * Real.sqrt t)) := by
  set s := Real.sqrt t with hs
  set J := Complex.besselJ (ν : ℂ) with hJ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  have hst : (s : ℂ) ^ 2 = t := by
    rw [← Complex.ofReal_pow, hs, Real.sq_sqrt ht]
  -- derivatives of `y ↦ J(ys)` and `y ↦ J'(ys)`, also valid for `s = 0`
  have hcomp : ∀ (G : ℂ → ℂ), (∀ w ∈ slitPlane, AnalyticAt ℂ G w) → ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y : ℝ => G (y * s)) (deriv G (y * s) * s) y := by
    intro G hG y hy
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [Complex.ofReal_zero, mul_zero]
      exact hasDerivAt_const _ _
    · have hw : (y : ℂ) * s ∈ slitPlane := by
        rw [← Complex.ofReal_mul]; exact Complex.ofReal_mem_slitPlane.mpr (mul_pos hy hpos)
      have h := (hG _ hw).differentiableAt.hasDerivAt.comp (y : ℂ)
        ((hasDerivAt_id (y : ℂ)).mul_const (s : ℂ))
      simp only [id, one_mul] at h
      exact h.comp_ofReal
  have hJa : ∀ w ∈ slitPlane, AnalyticAt ℂ J w := fun w hw => analyticAt_besselJ _ hw
  have hJ'a : ∀ w ∈ slitPlane, AnalyticAt ℂ (deriv J) w := fun w hw => (hJa w hw).deriv
  have hsq : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y : ℝ => (Real.sqrt y : ℂ)) (((1 / (2 * Real.sqrt y) : ℝ)) : ℂ) y :=
    fun y hy => (Real.hasDerivAt_sqrt hy.ne').ofReal_comp
  set g1 : ℝ → ℂ := fun y => ((1 / (2 * Real.sqrt y) : ℝ) : ℂ) * J (y * s) +
    (Real.sqrt y : ℂ) * (deriv J (y * s) * s) with hg1
  have hfirst : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y => (Real.sqrt y : ℂ) * J (y * s)) (g1 y) y :=
    fun y hy => (hsq y hy).mul (hcomp J hJa y hy)
  have hderiv : deriv (fun y => (Real.sqrt y : ℂ) * J (y * s)) =ᶠ[𝓝 x] g1 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hfirst y hy).deriv
  have hr : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hinv : HasDerivAt (fun y : ℝ => ((1 / (2 * Real.sqrt y) : ℝ) : ℂ))
      (((0 * (2 * Real.sqrt x) - 1 * (2 * (1 / (2 * Real.sqrt x)))) /
        (2 * Real.sqrt x) ^ 2 : ℝ) : ℂ) x :=
    ((hasDerivAt_const x (1 : ℝ)).div ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
      (by positivity)).ofReal_comp
  have hsecond : HasDerivAt g1 _ x := (hinv.mul (hcomp J hJa x hx)).add
    ((hsq x hx).mul ((hcomp (deriv J) hJ'a x hx).mul_const (s : ℂ)))
  have hode : ((x : ℂ) * s) ^ 2 * deriv (deriv J) (x * s) + (x * s) * deriv J (x * s) +
      (((x : ℂ) * s) ^ 2 - (ν : ℂ) ^ 2) * J (x * s) = 0 := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [Complex.ofReal_zero, mul_zero, hJ, Complex.besselJ_zero]
      split_ifs with h <;> simp [h]
    · have hw : (x : ℂ) * s ∈ slitPlane := by
        rw [← Complex.ofReal_mul]; exact Complex.ofReal_mem_slitPlane.mpr (mul_pos hx hpos)
      have := DLMF.Bessel.besselJ_ode (ν := (ν : ℂ)) hw
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using this
  unfold besselOperator schrodingerOperator
  rw [hderiv.deriv_eq, hsecond.deriv]
  have hxr : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have hr0 : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← hst]
  push_cast
  rw [← hxr] at hode ⊢
  field_simp
  linear_combination (-16 : ℂ) * hode

/-- DLMF 1.18.56–1.18.58 (Hankel transform): for `ν > -1`, `x > 0` and `f` piecewise
continuously differentiable on `(0, ∞)` (here: `C¹` on each side of `x` near `x`, with one-sided
limits `f(x±)`, locally integrable) satisfying 1.18.58,
`lim_{R→∞} ∫_0^∞ f(y) (∫_0^R √(xt) J_ν(xt) √(yt) J_ν(yt) dt) dy = ½(f(x+) + f(x-))`
(Li and Wong 2008, §3, Thm. 1); this is the meaning of the completeness relation 1.18.56. -/
@[dlmf 1.18.E56, dlmf 1.18.E57, dlmf 1.18.E58]
theorem tendsto_hankel_kernel {ν : ℝ} (hν : -1 < ν) {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    {fm fp : ℂ} (hloc : LocallyIntegrableOn f (Ioi 0))
    (h1 : IntegrableOn (fun y => ‖f y‖ / y) (Ioi 1))
    (h2 : IntegrableOn (fun y => (1 + y ^ (ν + 1 / 2)) * ‖f y‖) (Ioc 0 1))
    (hpw : ∃ δ > 0, ContDiffOn ℝ 1 f (Ioo (x - δ) x) ∧ ContDiffOn ℝ 1 f (Ioo x (x + δ)) ∧
      BddAbove ((fun y => ‖deriv f y‖) '' (Ioo (x - δ) x ∪ Ioo x (x + δ))))
    (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun R : ℝ => ∫ y in Ioi 0, f y * ∫ t in (0 : ℝ)..R,
      (Real.sqrt (x * t) : ℂ) * Complex.besselJ ν (x * t) * (Real.sqrt (y * t) : ℂ) *
        Complex.besselJ ν (y * t)) atTop (𝓝 ((1 / 2 : ℂ) * (fp + fm))) := by
  sorry

/-- `∫₀^R (cos(xt) cos(yt) + sin(xt) sin(yt)) dt = sin(R(x - y))/(x - y)` for `x ≠ y`. -/
private lemma integral_cos_mul_cos_add_sin_mul_sin {x y : ℝ} (h : x - y ≠ 0) (R : ℝ) :
    ∫ t in (0 : ℝ)..R, (Real.cos (x * t) * Real.cos (y * t) + Real.sin (x * t) *
      Real.sin (y * t)) = Real.sin (R * (x - y)) / (x - y) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => Real.sin ((x - y) * t) / (x - y))
      (Real.cos (x * t) * Real.cos (y * t) + Real.sin (x * t) * Real.sin (y * t)) t := by
    intro t _
    convert ((hasDerivAt_id t).const_mul (x - y)).sin.div_const (x - y) using 1
    simp only [id]
    rw [sub_mul, Real.cos_sub]
    field_simp
    simp only [id, mul_comm t y]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun t => Real.cos (x * t) * Real.cos (y * t) +
      Real.sin (x * t) * Real.sin (y * t)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  rw [mul_comm R]

/-- DLMF 1.18.59 (Fourier integral theorem in cosine–sine form, Titchmarsh 1962a, pp. 71–72):
`f(x) = π⁻¹ ∫ (∫_0^∞ cos(xt) cos(yt) dt) f(y) dy + π⁻¹ ∫ (∫_0^∞ sin(xt) sin(yt) dt) f(y) dy`,
with the inner integrals over `[0, R]` and `R → ∞`, for `f ∈ L¹(ℝ)` differentiable at `x`. -/
@[dlmf 1.18.E59]
theorem tendsto_fourier_cos_sin {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hx : DifferentiableAt ℝ f x) :
    Tendsto (fun R : ℝ => (1 / Real.pi : ℂ) * ∫ y, ((∫ t in (0 : ℝ)..R,
        Real.cos (x * t) * Real.cos (y * t) + Real.sin (x * t) * Real.sin (y * t) : ℝ) : ℂ) *
          f y) atTop (𝓝 (f x)) := by
  refine (Real.tendsto_integral_mul_sin_div_of_differentiableAt hf hx).congr fun R => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume x] with y hy
  rw [integral_cos_mul_cos_add_sin_mul_sin (sub_ne_zero.2 (Ne.symm hy))]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (x : ℂ) - y ≠ 0 := by exact_mod_cast sub_ne_zero.2 (Ne.symm hy)
  push_cast
  field_simp

/-- §1.18(viii), Example 1 (Simon 1976, Thm. 2.5): in one dimension a potential with
`∫ (1 + x²)|q| < ∞`, `q ≢ 0` and `∫ q ≤ 0` has a bound state: there are `λ < 0` and a nonzero
`f ∈ L²(ℝ)` with `-f'' + q f = λ f`. -/
@[dlmf 1.18.viii]
theorem exists_bound_state_of_integral_nonpos {q : ℝ → ℝ} (hq : Continuous q)
    (hint : Integrable fun x => (1 + x ^ 2) * q x) (hne : q ≠ 0) (hle : ∫ x, q x ≤ 0) :
    ∃ t : ℝ, t < 0 ∧ ∃ f : ℝ → ℂ, f ≠ 0 ∧ MemLp f 2 ∧ IsSchrodingerSolutionOn q t f univ := by
  sorry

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
