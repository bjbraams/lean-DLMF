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
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Eigenfunction expansions and integral transforms (DLMF §1.18)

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

## Implementation notes

The Hermite results use the TauCeti Hermite-function API; `ofReal_hermiteFunction`
identifies the DLMF normalization.

DLMF's `⟨u, v⟩` is linear in `u`, Mathlib's `⟪u, v⟫` in `v`: DLMF's `⟨f, φₙ⟩` is `⟪φₙ, f⟫`.

The symmetric integral in the Sokhotski–Plemelj argument vanishes by TauCeti's
`MeasureTheory.integral_eq_zero_of_odd`.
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

/-- The integral of an odd function over a symmetric set vanishes. -/
private lemma integral_indicator_eq_zero_of_odd {T : Set ℝ} (hT : ∀ u, -u ∈ T ↔ u ∈ T)
    {k : ℝ → ℂ} (hk : ∀ u, k (-u) = -k u) : ∫ u, T.indicator k u = 0 :=
  MeasureTheory.integral_eq_zero_of_odd fun u => by
    by_cases hu : u ∈ T
    · rw [indicator_of_mem ((hT u).2 hu), indicator_of_mem hu, hk]
    · rw [indicator_of_notMem (mt (hT u).1 hu), indicator_of_notMem hu, neg_zero]

/-- A function with compact support vanishes at `x - u` for all `|u|` beyond some `R > 0`. -/
private lemma exists_pos_forall_lt_abs_eq_zero {f : ℝ → ℂ} (hcs : HasCompactSupport f) (x : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, R < |u| → f (x - u) = 0 := by
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall x
  refine ⟨max r 1, by positivity, fun u hu => ?_⟩
  by_contra hne
  have h1 := hr (subset_tsupport f hne)
  rw [Metric.mem_closedBall, Real.dist_eq, show x - u - x = -u by ring, abs_neg] at h1
  linarith [le_max_left r 1]

/-- For an `L`-Lipschitz `f`, the difference quotient `(f(x - u) - f(x))/u` is bounded by `L`
(it is `0` at `u = 0` by Lean's convention `a / 0 = 0`). -/
private lemma norm_sub_div_le_of_lipschitzWith {f : ℝ → ℂ} {L : NNReal} (hL : LipschitzWith L f)
    (x u : ℝ) : ‖(f (x - u) - f x) / u‖ ≤ L := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have h := hL.dist_le_mul (x - u) x
  rw [dist_eq_norm, dist_eq_norm, show x - u - x = -u by ring, norm_neg,
    Real.norm_eq_abs] at h
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [div_le_iff₀ (abs_pos.2 hu)]
  exact h

/-- The interval `[-R, R]` is symmetric under `u ↦ -u`. -/
private lemma neg_mem_Icc_neg_iff (R u : ℝ) : -u ∈ Icc (-R) R ↔ u ∈ Icc (-R) R := by
  simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A point outside `[-R, R]` satisfies `R < |u|`. -/
private lemma lt_abs_of_notMem_Icc_neg {R u : ℝ} (hb : u ∉ Icc (-R) R) : R < |u| := by
  simp only [mem_Icc, not_and_or, not_le] at hb
  rcases hb with hb | hb
  · exact lt_abs.2 (Or.inr (by linarith))
  · exact lt_abs.2 (Or.inl hb)

/-- A measurable function bounded on a measurable subset `A` of `[-R, R]` has an integrable
indicator on `A`. -/
private lemma integrable_indicator_of_subset_Icc {A : Set ℝ} {R c : ℝ} (hA : MeasurableSet A)
    (hAR : A ⊆ Icc (-R) R) {g : ℝ → ℂ} (hg : Measurable g) (hc : ∀ u ∈ A, ‖g u‖ ≤ c) :
    Integrable (A.indicator g) :=
  (integrable_indicator_iff hA).2 (Measure.integrableOn_of_bounded
    ((measure_mono hAR).trans_lt measure_Icc_lt_top).ne hg.aestronglyMeasurable
    ((ae_restrict_iff' hA).2 (Eventually.of_forall hc)))

/-- Dominated convergence for the Sokhotski–Plemelj integrals: for `G` measurable and bounded
by `L`, weights `k δ` bounded by `1` with `k δ u → 1` and sets `T δ` eventually containing every
`u ≠ 0`, the integrals of `G · k δ` over `T δ ∩ [-R, R]` tend to `∫_{-R}^{R} G` as `δ → 0+`. -/
private lemma tendsto_integral_indicator_inter_Icc_mul {G : ℝ → ℂ} (hGm : Measurable G)
    {L : ℝ} (hGb : ∀ u, ‖G u‖ ≤ L) (R : ℝ) (k : ℝ → ℝ → ℂ)
    (hkm : ∀ δ, 0 < δ → Measurable (k δ)) (hk1 : ∀ δ, 0 < δ → ∀ u, ‖k δ u‖ ≤ 1)
    (hk : ∀ u, u ≠ 0 → Tendsto (fun δ => k δ u) (𝓝[>] 0) (𝓝 1))
    (T : ℝ → Set ℝ) (hTm : ∀ δ, 0 < δ → MeasurableSet (T δ))
    (hT : ∀ u, u ≠ 0 → ∀ᶠ δ in 𝓝[>] 0, u ∈ T δ) :
    Tendsto (fun δ => ∫ u, (T δ ∩ Icc (-R) R).indicator (fun u => G u * k δ u) u) (𝓝[>] 0)
      (𝓝 (∫ u, (Icc (-R) R).indicator G u)) := by
  set B := Icc (-R) R with hB
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hGb 0)
  refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun _ => (L : ℝ))
    ?_ ?_ ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const measure_Icc_lt_top.ne)) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact ((hGm.mul (hkm δ hδ)).indicator
      ((hTm δ hδ).inter measurableSet_Icc)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ T δ ∩ B
    · rw [indicator_of_mem hu, indicator_of_mem hu.2, norm_mul]
      calc ‖G u‖ * ‖k δ u‖ ≤ L * 1 :=
            mul_le_mul (hGb u) (hk1 δ hδ u) (norm_nonneg _) hL0
        _ = L := mul_one _
    · rw [indicator_of_notMem hu, norm_zero]
      by_cases hb : u ∈ B
      · rw [indicator_of_mem hb]; exact hL0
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

/-- The truncated principal-value integral `∫_{|x - y| > δ} f(y)/(x - y) dy` of a continuous `f`
vanishing at `x - u` for `|u| > R` equals the integral of the difference quotient
`(f(x - u) - f(x))/u` over `δ < |u| ≤ R`: the remaining term `f(x)/u` is odd. -/
private lemma integral_principalValue_eq_integral_indicator {f : ℝ → ℂ} (hfc : Continuous f)
    {x R L : ℝ} (hRs : ∀ u : ℝ, R < |u| → f (x - u) = 0)
    (hGb : ∀ u, ‖(f (x - u) - f x) / u‖ ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y in {y : ℝ | δ < |x - y|}, f y / (x - y) =
      ∫ u, ({u : ℝ | δ < |u|} ∩ Icc (-R) R).indicator (fun u => (f (x - u) - f x) / u) u := by
  set T : Set ℝ := {u : ℝ | δ < |u|} with hT
  set B : Set ℝ := Icc (-R) R with hB
  have hTm : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have hS : MeasurableSet {y : ℝ | δ < |x - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← MeasureTheory.integral_indicator hS, ← integral_sub_left_eq_self
    ({y : ℝ | δ < |x - y|}.indicator fun y => f y / ((x : ℂ) - y)) volume x]
  have hi1 : Integrable ((T ∩ B).indicator fun u => (f (x - u) - f x) / u) :=
    integrable_indicator_of_subset_Icc (hTm.inter measurableSet_Icc) inter_subset_right
      (by fun_prop) fun u _ => hGb u
  have hi2 : Integrable ((T ∩ B).indicator fun u => f x / u) := by
    refine integrable_indicator_of_subset_Icc (c := ‖f x‖ / δ) (hTm.inter measurableSet_Icc)
      inter_subset_right (by fun_prop) fun u hu => ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (show δ < |u| from hu.1).le
  have hodd := integral_indicator_eq_zero_of_odd (T := T ∩ B)
    (fun u => by simp only [mem_inter_iff, hT, mem_ofPred_eq, abs_neg, hB,
      neg_mem_Icc_neg_iff])
    (k := fun u => f x / u) (fun u => by push_cast; ring)
  rw [← add_zero (∫ u, (T ∩ B).indicator (fun u => (f (x - u) - f x) / u) u), ← hodd,
    ← MeasureTheory.integral_add hi1 hi2]
  congr 1; funext u
  by_cases hu : u ∈ T
  · have hu' : δ < |u| := hu
    have hmem : x - u ∈ {y : ℝ | δ < |x - y|} := by simpa using hu'
    rw [indicator_of_mem hmem]
    by_cases hb : u ∈ B
    · rw [indicator_of_mem (show u ∈ T ∩ B from ⟨hu, hb⟩),
        indicator_of_mem (show u ∈ T ∩ B from ⟨hu, hb⟩), ← add_div, sub_add_cancel]
      push_cast
      ring
    · rw [indicator_of_notMem (fun (h : u ∈ T ∩ B) => hb h.2),
        indicator_of_notMem (fun (h : u ∈ T ∩ B) => hb h.2),
        hRs u (lt_abs_of_notMem_Icc_neg hb), zero_div, add_zero]
  · have hmem : x - u ∉ {y : ℝ | δ < |x - y|} := by simpa using (show ¬ δ < |u| from hu)
    rw [indicator_of_notMem hmem, indicator_of_notMem (fun (h : u ∈ T ∩ B) => hu h.1),
      indicator_of_notMem (fun (h : u ∈ T ∩ B) => hu h.1), add_zero]

/-- Pointwise splitting of the Cauchy kernel `1/(x ± iε - y)` at `y = x - u` into the
regularized difference quotient, an odd term and the Poisson kernel:
`f(x - u)/(u ± iε) = G(u) u²/(u² + ε²) + f(x) u/(u² + ε²) ∓ iπ P_ε(u) f(x - u)`,
where `G(u) = (f(x - u) - f(x))/u`. -/
private lemma add_sub_poissonKernelLine_eq_div {f : ℝ → ℂ} {x s ε : ℝ} (hs : s = 1 ∨ s = -1)
    (hε : 0 < ε) (u : ℝ) :
    (f (x - u) - f x) / u * ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ) +
        f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ) -
        s * Real.pi * I * ((Real.poissonKernelLine 0 ε u : ℂ) * f (x - u)) =
      f (x - u) / ((x : ℂ) + s * ε * I - ((x - u : ℝ) : ℂ)) := by
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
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
  have hGu : (f (x - u) - f x) / u * (u : ℂ) ^ 2 = (f (x - u) - f x) * u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
    field_simp
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_eq_mul_one_div (f (x - u)), hinv]
  generalize (f (x - u) - f x) / u = g at hGu ⊢
  simp only [Real.poissonKernelLine, sub_zero]
  push_cast at hD ⊢
  field_simp
  linear_combination hGu

/-- For fixed `ε > 0`, the Cauchy integral `∫ f(y)/(x ± iε - y) dy` of a compactly supported
continuous `f` vanishing at `x - u` for `|u| > R` is the integral over `[-R, R]` of the
regularized difference quotient `G(u) u²/(u² + ε²)` minus `± iπ` times the Poisson integral
`∫ P_ε(u) f(x - u) du`; the odd term `f(x) u/(u² + ε²)` integrates to `0`. -/
private lemma integral_indicator_sub_poisson_eq {f : ℝ → ℂ} (hfc : Continuous f)
    (hcs : HasCompactSupport f) {x R L s ε : ℝ} (hRs : ∀ u : ℝ, R < |u| → f (x - u) = 0)
    (hGb : ∀ u, ‖(f (x - u) - f x) / u‖ ≤ L) (hs : s = 1 ∨ s = -1) (hε : 0 < ε) :
    (∫ u, (Icc (-R) R).indicator
        (fun u => (f (x - u) - f x) / u * ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) u) -
        s * Real.pi * I * ∫ u, (Real.poissonKernelLine 0 ε u : ℂ) * f (x - u) =
      ∫ y : ℝ, f y / ((x : ℂ) + s * ε * I - y) := by
  set B : Set ℝ := Icc (-R) R with hB
  have hgi : Integrable fun u => f (x - u) :=
    (hfc.integrable_of_hasCompactSupport hcs).comp_sub_left x
  have hi1 : Integrable (B.indicator
      fun u => (f (x - u) - f x) / u * ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by
    refine integrable_indicator_of_subset_Icc (c := L) measurableSet_Icc subset_rfl
      (by fun_prop) fun u _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hGb u)
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ε]
  have hi2 : Integrable (B.indicator fun u => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by
    refine integrable_indicator_of_subset_Icc (c := ‖f x‖ / ε) measurableSet_Icc subset_rfl
      (by fun_prop) fun u _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2), div_eq_mul_inv (‖f x‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hε]
    nlinarith [sq_nonneg (|u| - ε), sq_abs u]
  have hodd := integral_indicator_eq_zero_of_odd (T := B) (neg_mem_Icc_neg_iff R)
    (k := fun u => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) (fun u => by push_cast; ring)
  have hi3 : Integrable fun u => (Real.poissonKernelLine 0 ε u : ℂ) * f (x - u) :=
    hgi.bdd_mul (c := 1 / (Real.pi * ε))
      (Complex.continuous_ofReal.comp
        (Real.continuous_poissonKernelLine 0 hε)).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.poissonKernelLine_nonneg 0 hε t)]
        exact Real.poissonKernelLine_le 0 hε t)
  have hi12 : Integrable fun u =>
      B.indicator (fun u => (f (x - u) - f x) / u * ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) u +
        B.indicator (fun u => f x * ((u / (u ^ 2 + ε ^ 2) : ℝ) : ℂ)) u := hi1.add hi2
  rw [← add_zero (∫ u, B.indicator _ u), ← hodd, ← MeasureTheory.integral_add hi1 hi2,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hi12 (hi3.const_mul _),
    ← integral_sub_left_eq_self (fun y => f y / ((x : ℂ) + s * ε * I - y)) volume x]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  by_cases hb : u ∈ B
  · rw [indicator_of_mem hb, indicator_of_mem hb]
    exact add_sub_poissonKernelLine_eq_div hs hε u
  · rw [indicator_of_notMem hb, indicator_of_notMem hb,
      hRs u (lt_abs_of_notMem_Icc_neg hb)]
    simp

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
  obtain ⟨R, -, hRs⟩ := exists_pos_forall_lt_abs_eq_zero hcs x
  set G : ℝ → ℂ := fun u => (f (x - u) - f x) / u with hG
  have hGb : ∀ u, ‖G u‖ ≤ L := norm_sub_div_le_of_lipschitzWith hL x
  have hGm : Measurable G := by simp only [hG]; fun_prop
  refine ⟨∫ u, (Icc (-R) R).indicator G u, ?_, ?_⟩
  · have h := tendsto_integral_indicator_inter_Icc_mul hGm hGb R (fun _ _ => 1)
      (fun _ _ => measurable_const) (fun _ _ _ => by simp) (fun _ _ => tendsto_const_nhds)
      (fun δ => {u : ℝ | δ < |u|})
      (fun δ _ => measurableSet_lt measurable_const continuous_abs.measurable)
      (fun u hu => by
        filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hu)] with δ hδ
        exact hδ.2)
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (integral_principalValue_eq_integral_indicator hfc hRs hGb hδ).symm
  · set k : ℝ → ℝ → ℂ := fun ε u => ((u ^ 2 / (u ^ 2 + ε ^ 2) : ℝ) : ℂ) with hk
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
    have h1 := tendsto_integral_indicator_inter_Icc_mul hGm hGb R k hkm hk1 hk0 (fun _ => univ)
      (fun _ _ => MeasurableSet.univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _)
    simp only [univ_inter] at h1
    -- the Poisson part
    have hgi : Integrable fun u => f (x - u) :=
      (hfc.integrable_of_hasCompactSupport hcs).comp_sub_left x
    have hgc : Tendsto (fun u => f (x - u)) (𝓝 0) (𝓝 (f x)) := by
      simpa using (by fun_prop : Continuous fun u : ℝ => f (x - u)).tendsto 0
    have h3 := Real.tendsto_integral_poissonKernelLine_mul hgi
      (hgc.mono_left nhdsWithin_le_nhds) (hgc.mono_left nhdsWithin_le_nhds)
    rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h3
    refine (h1.sub (h3.const_mul ((s : ℂ) * Real.pi * I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact integral_indicator_sub_poisson_eq hfc hcs hRs hGb hs hε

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

end DLMF.AlgebraicAnalytic
