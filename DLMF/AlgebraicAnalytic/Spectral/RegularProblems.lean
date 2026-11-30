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
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `L²` expansions and regular eigenvalue problems (DLMF §1.18)

Mean-square convergence, eigenfunction and resolvent expansions, and the trigonometric examples.

## Main results

* `tendsto_integral_sq_sub_partialSum`: `L²` mean convergence (DLMF 1.18.13–1.18.16).
* `IsSymmetricOperator.eigenvalue_real`, `IsSymmetricOperator.inner_eq_zero`: reality of eigenvalues
  and orthogonality of eigenvectors of symmetric operators (DLMF 1.18.24).
* `integral_deriv2_mul_eq`, `integral_deriv2_mul_eq_of_dirichlet`: integration by parts and
  formal self-adjointness (DLMF 1.18.25–1.18.27).
* `hasSum_eigen_expansion`, `hasSum_resolvent_expansion`: eigenfunction expansions for a
  self-adjoint operator with an orthonormal basis of eigenvectors (DLMF 1.18.29–1.18.35).
* `sinEigenfunction_hilbertBasis`, `cosEigenfunction_hilbertBasis`,
  `expEigenfunction_hilbertBasis`: the trigonometric examples (DLMF 1.18.36–1.18.40).

## Implementation notes

The Neumann cosine basis uses TauCeti's `chebyshevCosineHilbertBasis`, with its exact
normalization and Lebesgue measure transferred from `(0, π]` to `(0, π)`. The Dirichlet
sine basis combines TauCeti's sine orthogonality and its completeness theorem for real
integrable functions, applied to both components of a complex function. The periodic
exponential basis uses Mathlib's `fourierCoeffOn` normalization together with TauCeti's
Fourier-monomial orthogonality and complex integrable-function uniqueness.
-/

public noncomputable section

open Set Filter MeasureTheory Complex intervalIntegral
open scoped Topology InnerProductSpace ComplexConjugate

namespace DLMF.AlgebraicAnalytic

/-! ## §1.18(ii): `L²` convergence in the mean -/

/-- DLMF 1.18.13–1.18.16: for an orthonormal basis `φₙ` of `L²(X)` and `f ∈ L²(X)`, with
`cₙ = ⟨f, φₙ⟩ = ∫ f conj(φₙ)` (1.18.13), `lim_m ∫_X |f - Σ_{n≤m} cₙ φₙ|² = 0` (1.18.16, the
sense of 1.18.15). -/
@[dlmf 1.18.E13, dlmf 1.18.E15, dlmf 1.18.E16]
theorem tendsto_integral_sq_sub_partialSum {X : Set ℝ}
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict X))) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict X)) :
    Tendsto (fun m : ℕ => ∫ x in X, ‖f x - ∑ n ∈ Finset.range (m + 1),
        (∫ y in X, f y * conj ((b n : ℝ → ℂ) y)) * (b n : ℝ → ℂ) x‖ ^ 2) atTop (𝓝 0) := by
  let v := hf.toLp f
  let S : ℕ → Lp ℂ 2 (volume.restrict X) :=
    fun m => ∑ n ∈ Finset.range (m + 1), b.repr v n • b n
  have hcoef (n : ℕ) : b.repr v n = ∫ y in X, f y * conj ((b n : ℝ → ℂ) y) := by
    rw [b.repr_apply_apply, L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [show v y = f y from hy, RCLike.inner_apply]
  have hS : Tendsto S atTop (𝓝 v) :=
    (b.hasSum_repr v).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun m => ‖v - S m‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).sub hS).norm.pow 2
  convert ht using 1
  funext m
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  apply MeasureTheory.integral_congr_ae
  have hsum := (Lp.coeFn_finsetSum (Finset.range (m + 1))
    (fun n => b.repr v n • b n)).trans
      (eventuallyEq_sum fun n _ => Lp.coeFn_smul (b.repr v n) (b n))
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_sub v (S m), hsum] with x hfx hsub hsumx
  have hsx : (S m : ℝ → ℂ) x = ∑ n ∈ Finset.range (m + 1),
      (∫ y in X, f y * conj ((b n : ℝ → ℂ) y)) * (b n : ℝ → ℂ) x := by
    simpa only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoef] using hsumx
  rw [hsub, Pi.sub_apply, show v x = f x from hfx, hsx]

/-! ## §1.18(iii): symmetric operators and integration by parts -/

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- DLMF 1.18.24: the eigenvalues of a symmetric operator are real. -/
@[dlmf 1.18.E24]
theorem IsSymmetricOperator.eigenvalue_real {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T) {z : ℂ}
    (u : T.domain) (hu : (u : E) ≠ 0) (h : T u = z • (u : E)) : conj z = z := by
  have h1 := hT.2 u u
  rw [h, inner_smul_left, inner_smul_right] at h1
  have h2 : (⟪(u : E), (u : E)⟫_ℂ) ≠ 0 := inner_self_ne_zero.mpr hu
  exact mul_right_cancel₀ h2 h1

omit [CompleteSpace E] in
/-- DLMF 1.18.24: eigenvectors of a symmetric operator for distinct eigenvalues are
orthogonal, `⟨u_λ, u_t⟩ = 0` for `λ ≠ t`. -/
@[dlmf 1.18.E24]
theorem IsSymmetricOperator.inner_eq_zero {T : E →ₗ.[ℂ] E} (hT : IsSymmetricOperator T) {z w : ℂ}
    (u v : T.domain) (hu : (u : E) ≠ 0) (hTu : T u = z • (u : E)) (hTv : T v = w • (v : E))
    (hzw : z ≠ w) : ⟪(u : E), (v : E)⟫_ℂ = 0 := by
  have hz := hT.eigenvalue_real u hu hTu
  have h1 := hT.2 u v
  rw [hTu, hTv, inner_smul_left, inner_smul_right, hz] at h1
  have : (z - w) * ⟪(u : E), (v : E)⟫_ℂ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hzw)

end Symmetric

/-- DLMF 1.18.25–1.18.26: for `T = d²/dx²` on `[a, b]`,
`∫_a^b f'' g = [f' g]_a^b - [f g']_a^b + ∫_a^b f g''` (here for complex `f, g` with continuous
second derivatives on a neighbourhood of `[a, b]`). -/
@[dlmf 1.18.E25, dlmf 1.18.E26]
theorem integral_deriv2_mul_eq {a b : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    ∫ x in a..b, deriv (deriv f) x * g x =
      (deriv f b * g b - deriv f a * g a) - (f b * deriv g b - f a * deriv g a) +
        ∫ x in a..b, f x * deriv (deriv g) x := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.iterate_deriv' 1 1
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.iterate_deriv' 1 1
  have hdf : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x => ((hf.differentiable (by norm_num)) x).hasDerivAt
  have hdg : ∀ x, HasDerivAt g (deriv g x) x :=
    fun x => ((hg.differentiable (by norm_num)) x).hasDerivAt
  have hdf' : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun x => ((hf1.differentiable (by norm_num)) x).hasDerivAt
  have hdg' : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    fun x => ((hg1.differentiable (by norm_num)) x).hasDerivAt
  have hF : ∀ x ∈ uIcc a b, HasDerivAt (fun x => deriv f x * g x - f x * deriv g x)
      (deriv (deriv f) x * g x - f x * deriv (deriv g) x) x := by
    intro x _
    have := ((hdf' x).mul (hdg x)).sub ((hdf x).mul (hdg' x))
    convert this using 1
    ring
  have hcont1 : Continuous fun x => deriv (deriv f) x * g x :=
    (hf1.continuous_deriv le_rfl).mul hg.continuous
  have hcont2 : Continuous fun x => f x * deriv (deriv g) x :=
    hf.continuous.mul (hg1.continuous_deriv le_rfl)
  have hint := integral_eq_sub_of_hasDerivAt hF
    ((hcont1.sub hcont2).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable a b)
    (hcont2.intervalIntegrable a b)] at hint
  linear_combination hint

/-- DLMF 1.18.27 and §1.18(iii): with the boundary conditions `f(a) = f(b) = 0`,
`g(a) = g(b) = 0` the boundary terms of 1.18.26 vanish and `T = d²/dx²` is symmetric:
`∫_a^b f'' g = ∫_a^b f g''`. -/
@[dlmf 1.18.E27, dlmf 1.18.iii]
theorem integral_deriv2_mul_eq_of_dirichlet {a b : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0) :
    ∫ x in a..b, deriv (deriv f) x * g x = ∫ x in a..b, f x * deriv (deriv g) x := by
  rw [integral_deriv2_mul_eq hf hg, hfa, hfb, hga, hgb]
  ring

/-! ## §1.18(v): point spectra and eigenfunction expansions -/

section PointSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*}

/-- A self-adjoint operator is symmetric. -/
lemma isFormalAdjoint_self_of_isSelfAdjoint {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) :
    T.IsFormalAdjoint T := by
  have h := LinearPMap.adjoint_isFormalAdjoint (T := T) hT.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hT] at h
  exact h

/-- DLMF 1.18.29–1.18.34: let `T` be self-adjoint with an orthonormal basis of eigenvectors
`φₙ`, `T φₙ = lam φₙ` (1.18.29, completeness 1.18.30). Then for `f ∈ 𝓓(T)`
`Tf = Σ lam f̂(lam) φₙ` with `f̂(lam) = ⟨f, φₙ⟩` (1.18.32, 1.18.34); the expansion of `f` itself
(1.18.31) and Parseval (1.18.33) are Mathlib's `HilbertBasis.hasSum_repr` and
`HilbertBasis.tsum_inner_mul_inner`. -/
@[dlmf 1.18.E29, dlmf 1.18.E30, dlmf 1.18.E31, dlmf 1.18.E34]
theorem hasSum_eigen_expansion {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (hmem : ∀ i, b i ∈ T.domain)
    (hb : ∀ i, T ⟨b i, hmem i⟩ = (lam i : ℂ) • b i) (f : T.domain) :
    HasSum (fun i => ((lam i : ℂ) * ⟪b i, (f : E)⟫_ℂ) • b i) (T f) := by
  have hs := b.hasSum_repr (T f)
  refine hs.congr_fun fun i => ?_
  rw [b.repr_apply_apply]
  congr 1
  have h := isFormalAdjoint_self_of_isSelfAdjoint hT ⟨b i, hmem i⟩ f
  simp only at h
  rw [← h, hb, inner_smul_left, conj_ofReal]

/-- DLMF 1.18.35 for the resolvent `F(λ) = (z - λ)⁻¹`: if `(z - T)u = f` with `z` not an
eigenvalue, then `u = Σ (z - lam)⁻¹ f̂(lam) φₙ`. -/
@[dlmf 1.18.E35]
theorem hasSum_resolvent_expansion {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (hmem : ∀ i, b i ∈ T.domain)
    (hb : ∀ i, T ⟨b i, hmem i⟩ = (lam i : ℂ) • b i) {z : ℂ} (hz : ∀ i, z ≠ lam i)
    (u : T.domain) (f : E) (hf : z • (u : E) - T u = f) :
    HasSum (fun i => ((z - lam i)⁻¹ * ⟪b i, f⟫_ℂ) • b i) (u : E) := by
  have hs := b.hasSum_repr (u : E)
  refine hs.congr_fun fun i => ?_
  rw [b.repr_apply_apply]
  congr 1
  have h := isFormalAdjoint_self_of_isSelfAdjoint hT ⟨b i, hmem i⟩ u
  simp only at h
  have hne : z - lam i ≠ 0 := sub_ne_zero.mpr (hz i)
  rw [← hf, inner_sub_right, inner_smul_right, ← h, hb, inner_smul_left, conj_ofReal]
  field_simp

end PointSpectrum

/-! ### Example 1: `q = 0` on `[0, π]` -/

/-- `d/dx e^{cx} = c e^{cx}` on the real line, for complex `c`. -/
private lemma deriv_cexp_mul_ofReal (c : ℂ) :
    deriv (fun x : ℝ => cexp (c * x)) = fun x : ℝ => c * cexp (c * x) := by
  ext x
  have h : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul c
  have := h.cexp
  rw [this.deriv]; ring

/-- `d/dx sin(cx) = c cos(cx)` on the real line, for complex `c`. -/
private lemma deriv_csin_mul_ofReal (c : ℂ) :
    deriv (fun x : ℝ => Complex.sin (c * x)) = fun x : ℝ => c * Complex.cos (c * x) := by
  ext x
  have h : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul c
  rw [show (fun x : ℝ => Complex.sin (c * x)) = Complex.sin ∘ fun x : ℝ => c * (x : ℂ)
    from rfl, ((Complex.hasDerivAt_sin (c * x)).comp x h).deriv]
  ring

/-- `d/dx cos(cx) = -c sin(cx)` on the real line, for complex `c`. -/
private lemma deriv_ccos_mul_ofReal (c : ℂ) :
    deriv (fun x : ℝ => Complex.cos (c * x)) = fun x : ℝ => -(c * Complex.sin (c * x)) := by
  ext x
  have h : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul c
  rw [show (fun x : ℝ => Complex.cos (c * x)) = Complex.cos ∘ fun x : ℝ => c * (x : ℂ)
    from rfl, ((Complex.hasDerivAt_cos (c * x)).comp x h).deriv]
  ring

/-- DLMF 1.18.36 (Case 1): `√(2/π) sin(nx)` satisfies `-φ'' = n² φ` with `φ(0) = φ(π) = 0`. -/
@[dlmf 1.18.E36]
theorem sinEigenfunction_spec (n : ℕ) :
    (∀ x, schrodingerOperator 0 (sinEigenfunction n) x = (n : ℂ) ^ 2 * sinEigenfunction n x) ∧
      sinEigenfunction n 0 = 0 ∧ sinEigenfunction n Real.pi = 0 := by
  have hf : sinEigenfunction n = fun x : ℝ =>
      (Real.sqrt (2 / Real.pi) : ℂ) * Complex.sin ((n : ℂ) * x) := by
    ext x; simp [sinEigenfunction]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [schrodingerOperator, hf]
    simp only [deriv_const_mul_field', deriv_csin_mul_ofReal, deriv_ccos_mul_ofReal]
    simp
    ring
  · simp [sinEigenfunction]
  · simp only [sinEigenfunction, Complex.ofReal_eq_zero, mul_eq_zero]
    right
    exact_mod_cast Real.sin_nat_mul_pi n

/-- DLMF 1.18.36: the functions `√(2/π) sin(nx)`, `n ≥ 1`, are an orthonormal basis of
`L²(0, π)`. -/
@[dlmf 1.18.E36]
theorem sinEigenfunction_hilbertBasis :
    ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioo 0 Real.pi))),
      ∀ n, (b n : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] sinEigenfunction (n + 1) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  let μ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  have hmem (n : ℕ) : MemLp (sinEigenfunction (n + 1)) 2 μ :=
    (by unfold sinEigenfunction; fun_prop : Continuous (sinEigenfunction (n + 1))).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  let v : ℕ → Lp ℂ 2 μ := fun n => (hmem n).toLp (sinEigenfunction (n + 1))
  have hv (n : ℕ) : (v n : ℝ → ℂ) =ᵐ[μ] sinEigenfunction (n + 1) := (hmem n).coeFn_toLp
  have hinner (m n : ℕ) : inner ℂ (v m) (v n) = if m = n then 1 else 0 := by
    rw [L2.inner_def]
    have he : (fun x => inner ℂ ((v m : ℝ → ℂ) x) ((v n : ℝ → ℂ) x)) =ᵐ[μ]
        fun x => ((2 / Real.pi) *
          (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) : ℝ) := by
      filter_upwards [hv m, hv n] with x hm hn
      rw [hm, hn]
      simp only [sinEigenfunction, RCLike.inner_apply, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Nat.cast_add, Nat.cast_one]
      have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      have hreal :
          (Real.sqrt (2 / Real.pi) * Real.sin (((n : ℝ) + 1) * x)) *
              (Real.sqrt (2 / Real.pi) * Real.sin (((m : ℝ) + 1) * x)) =
            2 / Real.pi * (Real.sin (((m : ℝ) + 1) * x) *
              Real.sin (((n : ℝ) + 1) * x)) := by
        calc
          _ = Real.sqrt (2 / Real.pi) ^ 2 *
              (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by ring
          _ = _ := by rw [hs]
      exact congrArg Complex.ofReal hreal
    rw [integral_congr_ae he]
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ]
    split_ifs <;> norm_num
  have hon : Orthonormal ℂ v := orthonormal_iff_ite.mpr hinner
  have hsp : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro g hg
    have hgint : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
    have hgi (n : ℕ) : Integrable
        (fun x => g x * (Real.sin (((n : ℝ) + 1) * x) : ℂ)) μ := by
      apply hgint.mul_bdd (by fun_prop : Continuous _).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one _
    have hzero (n : ℕ) : ∫ x, g x * (Real.sin (((n : ℝ) + 1) * x) : ℂ) ∂μ = 0 := by
      have hi : inner ℂ (v n) g = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span (mem_range_self n))
      rw [L2.inner_def] at hi
      have he : (fun x => inner ℂ ((v n : ℝ → ℂ) x) (g x)) =ᵐ[μ]
          fun x => (Real.sqrt (2 / Real.pi) : ℂ) *
            (g x * (Real.sin (((n : ℝ) + 1) * x) : ℂ)) := by
        filter_upwards [hv n] with x hx
        rw [hx]
        simp only [sinEigenfunction, RCLike.inner_apply, Complex.conj_ofReal,
          Complex.ofReal_mul, map_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [integral_congr_ae he, MeasureTheory.integral_const_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (by positivity)).ne')
    have hcomplete (F : ℝ → ℝ) (hF : Integrable F μ)
        (hFzero : ∀ n : ℕ, ∫ x in (0 : ℝ)..Real.pi,
          F x * Real.sin (((n : ℝ) + 1) * x) = 0) : F =ᵐ[μ] 0 := by
      apply TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
        (a := 0) (b := Real.pi) (g := F) hF
      intro k hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have harg (x : ℝ) : ((n + 1 : ℕ) : ℝ) * Real.pi * (x - 0) /
          (Real.pi - 0) = ((n : ℝ) + 1) * x := by
        push_cast
        field_simp
        ring
      simpa only [harg] using hFzero n
    have hreal : (fun x => (g x).re) =ᵐ[μ] 0 := by
      apply hcomplete _ hgint.re
      intro n
      have h := (integral_re (hgi n)).trans (congrArg Complex.re (hzero n))
      simpa only [μ, intervalIntegral.integral_of_le Real.pi_pos.le,
        RCLike.re_to_complex, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] using h
    have himag : (fun x => (g x).im) =ᵐ[μ] 0 := by
      apply hcomplete _ hgint.im
      intro n
      have h := (integral_im (hgi n)).trans (congrArg Complex.im (hzero n))
      simpa only [μ, intervalIntegral.integral_of_le Real.pi_pos.le,
        RCLike.im_to_complex, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.zero_im] using h
    apply Lp.ext
    filter_upwards [hreal, himag, Lp.coeFn_zero ℂ 2 μ] with x hr hi hz
    rw [hz]
    exact Complex.ext hr hi
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hsp, fun n => ?_⟩
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using hv n

/-- DLMF 1.18.37 (Case 2): `1/√π` and `√(2/π) cos(nx)` satisfy `-φ'' = n² φ` with
`φ'(0) = φ'(π) = 0`. -/
@[dlmf 1.18.E37]
theorem cosEigenfunction_spec (n : ℕ) :
    (∀ x, schrodingerOperator 0 (cosEigenfunction n) x = (n : ℂ) ^ 2 * cosEigenfunction n x) ∧
      deriv (cosEigenfunction n) 0 = 0 ∧ deriv (cosEigenfunction n) Real.pi = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cosEigenfunction 0 = fun _ => ((1 / Real.sqrt Real.pi : ℝ) : ℂ) := by
      ext x; simp [cosEigenfunction]
    simp [h0, schrodingerOperator]
  have hf : cosEigenfunction n = fun x : ℝ =>
      (Real.sqrt (2 / Real.pi) : ℂ) * Complex.cos ((n : ℂ) * x) := by
    ext x; simp [cosEigenfunction, hn.ne']
  have hd : deriv (cosEigenfunction n) = fun x : ℝ =>
      (Real.sqrt (2 / Real.pi) : ℂ) * -((n : ℂ) * Complex.sin ((n : ℂ) * x)) := by
    rw [hf]; ext x; simp only [deriv_const_mul_field', deriv_ccos_mul_ofReal]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [schrodingerOperator, hd, hf]
    simp
    rw [deriv_csin_mul_ofReal]
    ring
  · simp [hd]
  · rw [hd]
    have : Complex.sin ((n : ℂ) * (Real.pi : ℝ)) = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact_mod_cast Real.sin_nat_mul_pi n
    simp [this]

/-- DLMF 1.18.37: the functions `1/√π`, `√(2/π) cos(nx)` (`n ≥ 1`) are an orthonormal basis
of `L²(0, π)`. -/
@[dlmf 1.18.E37]
theorem cosEigenfunction_hilbertBasis :
    ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioo 0 Real.pi))),
      ∀ n, (b n : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] cosEigenfunction n := by
  -- TauCeti supplies the normalized cosine basis on the equivalent half-open interval.
  have hm : TauCeti.chebyshevAngleMeasure = volume.restrict (Ioo 0 Real.pi) := by
    rw [TauCeti.chebyshevAngleMeasure_def, restrict_Ioo_eq_restrict_Ioc]
  rw [← hm]
  refine ⟨TauCeti.chebyshevCosineHilbertBasis ℂ, fun n => ?_⟩
  filter_upwards [TauCeti.coeFn_chebyshevCosineHilbertBasis ℂ n] with x hx
  rw [hx]
  by_cases hn : n = 0
  · subst n
    simp [TauCeti.normalizedChebyshevCosine_zero, cosEigenfunction]
  · rw [TauCeti.normalizedChebyshevCosine_of_ne_zero hn]
    have hs : (Real.sqrt (Real.pi / 2))⁻¹ = Real.sqrt (2 / Real.pi) := by
      rw [← Real.sqrt_inv, inv_div]
    rw [cosEigenfunction, ite_eq_right hn]
    apply congrArg Complex.ofReal
    rw [div_eq_mul_inv, hs, mul_comm]
    simp

/-- DLMF 1.18.38 (Case 3, periodic boundary conditions): `e^{±2inx}/√π` satisfies
`-φ'' = (2n)² φ` with `φ(0) = φ(π)`, `φ'(0) = φ'(π)`; each eigenvalue `4n²` with `n ≠ 0` has
multiplicity two. (DLMF does not print the eigenvalue of Case 3; it is `(2n)²`.) -/
@[dlmf 1.18.E38]
theorem expEigenfunction_spec (n : ℤ) :
    (∀ x, schrodingerOperator 0 (expEigenfunction n) x = (2 * n : ℂ) ^ 2 * expEigenfunction n x) ∧
      expEigenfunction n 0 = expEigenfunction n Real.pi ∧
      deriv (expEigenfunction n) 0 = deriv (expEigenfunction n) Real.pi := by
  have hf : expEigenfunction n = fun x : ℝ =>
      (1 / Real.sqrt Real.pi : ℂ) * cexp ((2 * I * n) * x) := by
    ext x; simp only [expEigenfunction]; ring_nf
  have hd : deriv (expEigenfunction n) = fun x : ℝ =>
      (1 / Real.sqrt Real.pi : ℂ) * ((2 * I * n) * cexp ((2 * I * n) * x)) := by
    rw [hf]; ext x
    rw [deriv_const_mul _ (by fun_prop), deriv_cexp_mul_ofReal]
  have hpi : cexp ((2 * I * n) * (Real.pi : ℝ)) = 1 := by
    rw [show (2 * I * n) * ((Real.pi : ℝ) : ℂ) = n * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have hdd : deriv (deriv (expEigenfunction n)) x =
        (1 / Real.sqrt Real.pi : ℂ) * ((2 * I * n) * ((2 * I * n) * cexp ((2 * I * n) * x))) := by
      rw [hd, deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop),
        deriv_cexp_mul_ofReal]
    rw [schrodingerOperator, hdd, hf]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
    ring_nf; rw [I_sq]; ring
  · rw [hf]; simp [hpi]
  · rw [hd]; simp [hpi]

/-- DLMF 1.18.38–1.18.40: the functions `e^{2inx}/√π`, `n ∈ ℤ`, are an orthonormal basis of
`L²(0, π)`; hence `f = Σ f̂(lam) e^{2inx}/√π` in `L²` with
`f̂(lam) = π^{-1/2} ∫_0^π f(y) e^{-2iny} dy` (1.18.40), the meaning of the completeness relation
`δ(x - y) = π⁻¹ Σ e^{2in(x-y)}` (1.18.39). On the circle `ℝ/πℤ` this is Mathlib's
`fourierBasis`. -/
@[dlmf 1.18.E38, dlmf 1.18.E39, dlmf 1.18.E40]
theorem expEigenfunction_hilbertBasis :
    ∃ b : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Ioo 0 Real.pi))),
      ∀ n, (b n : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] expEigenfunction n := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  let μ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let c : ℝ := (Real.sqrt Real.pi)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcsq : c * c = Real.pi⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt Real.pi_pos.le]
  have hfour (n : ℤ) (x : ℝ) : expEigenfunction n x =
      (c : ℂ) * fourier n (x : AddCircle Real.pi) := by
    dsimp only [expEigenfunction, c]
    rw [ofReal_inv, fourier_coe_apply, div_eq_mul_inv, mul_comm]
    congr 1
    congr 1
    field_simp
  have hmem (n : ℤ) : MemLp (expEigenfunction n) 2 μ :=
    (by unfold expEigenfunction; fun_prop : Continuous (expEigenfunction n)).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  let v : ℤ → Lp ℂ 2 μ := fun n => (hmem n).toLp (expEigenfunction n)
  have hv (n : ℤ) : (v n : ℝ → ℂ) =ᵐ[μ] expEigenfunction n := (hmem n).coeFn_toLp
  have hinner (m n : ℤ) : inner ℂ (v m) (v n) = if m = n then 1 else 0 := by
    have hcoef := TauCeti.fourierCoeffOn_fourier Real.pi_pos n m
    have heq : inner ℂ (v m) (v n) =
        fourierCoeffOn Real.pi_pos (fun t : ℝ => fourier n (t : AddCircle (Real.pi - 0))) m := by
      rw [L2.inner_def, fourierCoeffOn_eq_integral,
        intervalIntegral.integral_of_le Real.pi_pos.le]
      simp only [sub_zero, smul_eq_mul, real_smul]
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hv m, hv n] with x hm hn
      rw [hm, hn, hfour, hfour, RCLike.inner_apply, map_mul, conj_ofReal, ← fourier_neg]
      have hcsq' := congrArg Complex.ofReal hcsq
      push_cast at hcsq'
      simp only [one_div, ofReal_inv, fourier_coe_apply, sub_zero]
      linear_combination (exp (2 * Real.pi * I * ((-m : ℤ) : ℂ) * x / Real.pi) *
        exp (2 * Real.pi * I * n * x / Real.pi)) * hcsq'
    rw [heq, hcoef]
    simp only [Pi.single_apply]
  have hon : Orthonormal ℂ v := orthonormal_iff_ite.mpr hinner
  have hsp : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro g hg
    have hgint : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
    have hcoeff (n : ℤ) : fourierCoeffOn Real.pi_pos g n = 0 := by
      have hi : inner ℂ (v n) g = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span (mem_range_self n))
      rw [L2.inner_def] at hi
      have he : (fun x => inner ℂ ((v n : ℝ → ℂ) x) (g x)) =ᵐ[μ]
          fun x => (c : ℂ) * (fourier (-n) (x : AddCircle Real.pi) * g x) := by
        filter_upwards [hv n] with x hx
        rw [hx, hfour, RCLike.inner_apply, map_mul, conj_ofReal, ← fourier_neg]
        ring
      rw [integral_congr_ae he, MeasureTheory.integral_const_mul] at hi
      have hzero := (mul_eq_zero.mp hi).resolve_left (ofReal_ne_zero.mpr hc)
      rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le Real.pi_pos.le]
      simpa only [μ, fourier_coe_apply, sub_zero, smul_eq_mul, real_smul, mul_zero] using
        congrArg (fun z : ℂ => ((1 / Real.pi : ℝ) : ℂ) * z) hzero
    have hzero := MeasureTheory.IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero
      Real.pi_pos hgint hcoeff
    apply Lp.ext
    exact hzero.trans (Lp.coeFn_zero ℂ 2 μ).symm
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hsp, fun n => ?_⟩
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using hv n

end DLMF.AlgebraicAnalytic
