/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Calculus.Basic
import DLMF.AlgebraicAnalytic.Calculus.Vectors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import DLMF.AlgebraicAnalytic.Calculus.SeveralVariables
import DLMF.AlgebraicAnalytic.Calculus.PartialDerivatives
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.ClassicalWeights
import DLMF.OrthogonalPolynomials.ClassicalInstances
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Path, line and surface integrals; Gauss's theorem (DLMF §1.6(iv)–(v))

Paths are `c : ℝ → ℝ³`, surfaces are parametrized by `Φ : ℝ × ℝ → ℝ³` on a parameter set
`D ⊆ ℝ²` (definitions in `DLMF.AlgebraicAnalytic.Calculus.Basic`). Green's theorem in the
plane (1.6.43–1.6.44) and Stokes's theorem (1.6.57) are in
`DLMF.AlgebraicAnalytic.Calculus.GreenStokes`. Reparametrization uses Mathlib’s Jacobian
change-of-variables formula and the determinant law of the tangent cross product.

## Main results

* `lineIntegral_comp`, `lineIntegral_comp_reverse`, `pathIntegral_comp`: reparametrization
  invariance (DLMF 1.6.39–1.6.41).
* `lineIntegral_grad`: the gradient theorem (DLMF 1.6.42).
* `tangent_dotProduct_cross`, `vecNorm_tangent_cross`: the normal `T_u × T_v` and the area
  element in terms of Jacobians (DLMF 1.6.49).
* `vecNorm_tangent_cross_sphere`, `surfaceArea_graph`, `surfaceArea_revolution_x`,
  `surfaceArea_revolution_y`: the sphere, graphs and surfaces of revolution
  (DLMF 1.6.50–1.6.53).
* `surfaceArea_comp_diffeomorph`, `fluxIntegral_comp_diffeomorph`: invariance under
  reparametrization (§1.6(v), 1.6.56).
* `integral_divergence_eq_sum_fluxIntegral`: Gauss's divergence theorem (DLMF 1.6.58) for a
  compact `V` whose boundary is covered by finitely many smooth parametrized patches with
  outward normals.
* `integral_green_first_identity`, `integral_green_second_identity`: Green's identities
  (DLMF 1.6.59–1.6.60).
* `HermiteKernel.tendsto_integral_hermite_kernel_mul`: the Hermite representation of the Dirac
  delta (DLMF 1.17.24), proved here from Green's identity in one variable.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix

namespace DLMF.AlgebraicAnalytic

/-! ### §1.6(iv) Path and line integrals -/

/-- `vecNorm (r • v) = |r| vecNorm v`. -/
private lemma vecNorm_smul (r : ℝ) (v : Fin 3 → ℝ) : vecNorm (r • v) = |r| * vecNorm v := by
  rw [vecNorm, vecNorm, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs]

/-- The derivative of a reparametrized `C¹` path: `(c ∘ h)' = h' c' ∘ h`. -/
private lemma deriv_path_comp {c : ℝ → Fin 3 → ℝ} {h : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (hh : ContDiff ℝ 1 h) (t : ℝ) : deriv (c ∘ h) t = deriv h t • deriv c (h t) :=
  ((hc.differentiable one_ne_zero (h t)).hasDerivAt.scomp t
    (hh.differentiable one_ne_zero t).hasDerivAt).deriv

/-- Continuity of the indicated function: `Continuous fun s => F (c s) ⬝ᵥ deriv c s`. -/
private lemma continuous_dotProduct_deriv {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {c : ℝ → Fin 3 → ℝ}
    (hF : Continuous F) (hc : ContDiff ℝ 1 c) :
    Continuous fun s => F (c s) ⬝ᵥ deriv c s := by
  have h1 : Continuous fun s => F (c s) := hF.comp hc.continuous
  have h2 : Continuous (deriv c) := hc.continuous_deriv le_rfl
  simp only [dotProduct]
  fun_prop

/-- DLMF 1.6.39: line integrals are invariant under a `C¹` reparametrization
`t' = h(t)` with `h(a) = a'`, `h(b) = b'`; monotonicity of `h` is not needed. -/
@[dlmf 1.6.E39]
theorem lineIntegral_comp {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {c : ℝ → Fin 3 → ℝ} {h : ℝ → ℝ}
    (hF : Continuous F) (hc : ContDiff ℝ 1 c) (hh : ContDiff ℝ 1 h) (a b : ℝ) :
    lineIntegral F (c ∘ h) a b = lineIntegral F c (h a) (h b) := by
  unfold lineIntegral
  simp_rw [deriv_path_comp hc hh, dotProduct_smul, smul_eq_mul]
  have := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (f := h) (f' := deriv h)
    (g := fun s => F (c s) ⬝ᵥ deriv c s)
    (fun x _ => (hh.differentiable one_ne_zero x).hasDerivAt)
    (hh.continuous_deriv le_rfl).continuousOn (continuous_dotProduct_deriv hF hc)
  rw [← this]
  exact intervalIntegral.integral_congr fun t _ => by simp [Function.comp, mul_comm]

/-- DLMF 1.6.40: for an orientation-reversing `C¹` reparametrization (`h(a) = b'`,
`h(b) = a'`) the line integral changes sign. -/
@[dlmf 1.6.E40]
theorem lineIntegral_comp_reverse {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {c : ℝ → Fin 3 → ℝ}
    {h : ℝ → ℝ} (hF : Continuous F) (hc : ContDiff ℝ 1 c) (hh : ContDiff ℝ 1 h)
    {a b a' b' : ℝ} (ha : h a = b') (hb : h b = a') :
    lineIntegral F (c ∘ h) a b = -lineIntegral F c a' b' := by
  rw [lineIntegral_comp hF hc hh, ha, hb, lineIntegral, lineIntegral,
    intervalIntegral.integral_symm]

/-- DLMF 1.6.41: path integrals of a continuous `f` are invariant under monotone `C¹`
reparametrizations, orientation preserving (`h` nondecreasing) or reversing
(`h` nonincreasing). -/
@[dlmf 1.6.E41]
theorem pathIntegral_comp {f : (Fin 3 → ℝ) → ℝ} {c : ℝ → Fin 3 → ℝ} {h : ℝ → ℝ}
    (hf : Continuous f) (hc : ContDiff ℝ 1 c) (hh : ContDiff ℝ 1 h) (a b : ℝ) :
    (Monotone h → pathIntegral f (c ∘ h) a b = pathIntegral f c (h a) (h b)) ∧
      (Antitone h → pathIntegral f (c ∘ h) a b = pathIntegral f c (h b) (h a)) := by
  have hg : Continuous fun s => f (c s) * vecNorm (deriv c s) := by
    have h1 : Continuous fun s => f (c s) := hf.comp hc.continuous
    have h2 : Continuous (deriv c) := hc.continuous_deriv le_rfl
    simp only [vecNorm, dotProduct]
    fun_prop
  have key := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (f := h)
    (f' := deriv h) (g := fun s => f (c s) * vecNorm (deriv c s))
    (fun x _ => (hh.differentiable one_ne_zero x).hasDerivAt)
    (hh.continuous_deriv le_rfl).continuousOn hg
  unfold pathIntegral
  simp_rw [deriv_path_comp hc hh, vecNorm_smul]
  constructor
  · intro hm
    rw [← key]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Function.comp, abs_of_nonneg (hm.deriv_nonneg (x := t))]
    ring
  · intro ha
    rw [intervalIntegral.integral_symm (h a) (h b), ← key, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : deriv h t ≤ 0 := by
      have := (ha.neg).deriv_nonneg (x := t)
      rwa [deriv.fun_neg, neg_nonneg] at this
    simp only [Function.comp, abs_of_nonpos this]
    ring

/-- DLMF 1.6.42 (gradient theorem): for `f` and the path `c` continuously differentiable,
`∫_c ∇f · ds = f(c(b)) - f(c(a))`. -/
@[dlmf 1.6.E42]
theorem lineIntegral_grad {f : (Fin 3 → ℝ) → ℝ} {c : ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : ContDiff ℝ 1 c) (a b : ℝ) :
    lineIntegral (grad f) c a b = f (c b) - f (c a) := by
  have hfd : ∀ y, DifferentiableAt ℝ f y := fun y => hf.differentiable one_ne_zero y
  have hgrad : grad f = fun y i => fderiv ℝ f y (Pi.single i 1) := by
    funext y i
    exact partialDeriv_eq_fderiv i (hfd y)
  have hderiv : ∀ t, HasDerivAt (fun s => f (c s)) (grad f (c t) ⬝ᵥ deriv c t) t := by
    intro t
    have := hasDerivAt_comp_pi (hfd (c t)) (hc.differentiable one_ne_zero t)
    refine this.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
    rw [((hasDerivAt_pi.mp (hc.differentiable one_ne_zero t).hasDerivAt) i).deriv]
    rfl
  have hcont : Continuous fun t => grad f (c t) ⬝ᵥ deriv c t := by
    refine continuous_dotProduct_deriv (F := grad f) ?_ hc
    rw [hgrad]
    have := hf.continuous_fderiv one_ne_zero
    exact continuous_pi fun i => this.clm_apply continuous_const
  unfold lineIntegral
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable a b)

/-! ### §1.6(v) Surfaces -/

/-- DLMF §1.6(v): the vector `T_u × T_v` is normal to the surface, i.e. orthogonal to both
tangent vectors. -/
@[dlmf 1.6.v]
theorem tangent_dotProduct_cross (Φ : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) :
    tangentU Φ p ⬝ᵥ (tangentU Φ p ⨯₃ tangentV Φ p) = 0 ∧
      tangentV Φ p ⬝ᵥ (tangentU Φ p ⨯₃ tangentV Φ p) = 0 := by
  exact ⟨dot_self_cross _ _, dot_cross_self _ _⟩

/-- The components of the tangent vector `T_u = ∂Φ/∂u` are the partial derivatives of the
components of `Φ`, where `Φ` is differentiable in `u`. -/
private lemma tangentU_apply {Φ : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun u => Φ (u, p.2)) p.1) (i : Fin 3) :
    tangentU Φ p i = deriv (fun u => Φ (u, p.2) i) p.1 :=
  ((hasDerivAt_pi.mp hu.hasDerivAt) i).deriv.symm

/-- The components of the tangent vector `T_v = ∂Φ/∂v` are the partial derivatives of the
components of `Φ`, where `Φ` is differentiable in `v`. -/
private lemma tangentV_apply {Φ : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hv : DifferentiableAt ℝ (fun v => Φ (p.1, v)) p.2) (i : Fin 3) :
    tangentV Φ p i = deriv (fun v => Φ (p.1, v) i) p.2 :=
  ((hasDerivAt_pi.mp hv.hasDerivAt) i).deriv.symm

/-- DLMF 1.6.49: `‖T_u × T_v‖² = (∂(x,y)/∂(u,v))² + (∂(y,z)/∂(u,v))² + (∂(x,z)/∂(u,v))²`,
at a point where both sections of `Φ = (x, y, z)` are differentiable. -/
@[dlmf 1.6.E49]
theorem vecNorm_tangent_cross {Φ : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun u => Φ (u, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun v => Φ (p.1, v)) p.2) :
    vecNorm (tangentU Φ p ⨯₃ tangentV Φ p) =
      Real.sqrt (jacobianDet2 (fun q => Φ q 0) (fun q => Φ q 1) p ^ 2 +
        jacobianDet2 (fun q => Φ q 1) (fun q => Φ q 2) p ^ 2 +
        jacobianDet2 (fun q => Φ q 0) (fun q => Φ q 2) p ^ 2) := by
  rw [vecNorm]
  congr 1
  simp only [dotProduct_fin_three, cross_apply, jacobianDet2, Matrix.det_fin_two_of,
    tangentU_apply hu, tangentV_apply hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- `HasDerivAt` for a vector `![u₀, u₁, u₂]` of scalar functions. -/
private lemma hasDerivAt_vecCons_three {u₀ u₁ u₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ} (h₀ : HasDerivAt u₀ d₀ t)
    (h₁ : HasDerivAt u₁ d₁ t) (h₂ : HasDerivAt u₂ d₂ t) :
    HasDerivAt (fun s => ![u₀ s, u₁ s, u₂ s]) ![d₀, d₁, d₂] t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i <;> simpa

/-- DLMF 1.6.50: for the sphere `Φ(θ, φ) = ρ (sin θ cos φ, sin θ sin φ, cos θ)`,
`‖T_θ × T_φ‖ = ρ² |sin θ|`. -/
@[dlmf 1.6.E50]
theorem vecNorm_tangent_cross_sphere (ρ θ φ : ℝ) :
    let Φ : ℝ × ℝ → Fin 3 → ℝ := fun q =>
      ![ρ * Real.sin q.1 * Real.cos q.2, ρ * Real.sin q.1 * Real.sin q.2, ρ * Real.cos q.1]
    vecNorm (tangentU Φ (θ, φ) ⨯₃ tangentV Φ (θ, φ)) = ρ ^ 2 * |Real.sin θ| := by
  intro Φ
  have hu : tangentU Φ (θ, φ) = ![ρ * Real.cos θ * Real.cos φ, ρ * Real.cos θ * Real.sin φ,
      -(ρ * Real.sin θ)] := by
    refine HasDerivAt.deriv ?_
    refine hasDerivAt_vecCons_three ?_ ?_ ?_
    · simpa using ((Real.hasDerivAt_sin θ).const_mul ρ).mul_const (Real.cos φ)
    · simpa using ((Real.hasDerivAt_sin θ).const_mul ρ).mul_const (Real.sin φ)
    · simpa using (Real.hasDerivAt_cos θ).const_mul ρ
  have hv : tangentV Φ (θ, φ) = ![-(ρ * Real.sin θ * Real.sin φ), ρ * Real.sin θ * Real.cos φ,
      0] := by
    refine HasDerivAt.deriv ?_
    refine hasDerivAt_vecCons_three ?_ ?_ ?_
    · simpa using (Real.hasDerivAt_cos φ).const_mul (ρ * Real.sin θ)
    · simpa using (Real.hasDerivAt_sin φ).const_mul (ρ * Real.sin θ)
    · exact hasDerivAt_const φ (ρ * Real.cos θ)
  rw [hu, hv, vecNorm]
  have e : ![ρ * Real.cos θ * Real.cos φ, ρ * Real.cos θ * Real.sin φ, -(ρ * Real.sin θ)] ⨯₃
      ![-(ρ * Real.sin θ * Real.sin φ), ρ * Real.sin θ * Real.cos φ, 0] ⬝ᵥ
      (![ρ * Real.cos θ * Real.cos φ, ρ * Real.cos θ * Real.sin φ, -(ρ * Real.sin θ)] ⨯₃
        ![-(ρ * Real.sin θ * Real.sin φ), ρ * Real.sin θ * Real.cos φ, 0]) =
      (ρ ^ 2 * Real.sin θ) ^ 2 := by
    simp only [cross_apply, dotProduct_fin_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination ρ ^ 4 * Real.sin θ ^ 2 *
      ((Real.sin θ ^ 2 + Real.cos θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2 + 1)) *
          Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ)
  rw [e, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ρ)]

/-- DLMF 1.6.51 (pointwise): for the graph `Φ(x, y) = (x, y, f(x, y))`,
`‖T_x × T_y‖ = √(1 + f_x² + f_y²)` where both sections of `f` are differentiable. -/
@[dlmf 1.6.E51]
theorem vecNorm_tangent_cross_graph {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : DifferentiableAt ℝ (fun t => f (t, p.2)) p.1)
    (hy : DifferentiableAt ℝ (fun t => f (p.1, t)) p.2) :
    vecNorm (tangentU (fun q => ![q.1, q.2, f q]) p ⨯₃ tangentV (fun q => ![q.1, q.2, f q]) p) =
      Real.sqrt (1 + deriv (fun t => f (t, p.2)) p.1 ^ 2 +
        deriv (fun t => f (p.1, t)) p.2 ^ 2) := by
  have hu : tangentU (fun q => ![q.1, q.2, f q]) p =
      ![1, 0, deriv (fun t => f (t, p.2)) p.1] :=
    (hasDerivAt_vecCons_three (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2) hx.hasDerivAt).deriv
  have hv : tangentV (fun q => ![q.1, q.2, f q]) p =
      ![0, 1, deriv (fun t => f (p.1, t)) p.2] :=
    (hasDerivAt_vecCons_three (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2) hy.hasDerivAt).deriv
  rw [hu, hv, vecNorm]
  congr 1
  simp only [cross_apply, dotProduct_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- DLMF 1.6.51: the area of the graph `z = f(x, y)` over `D` is
`∬_D √(1 + f_x² + f_y²) dA`, for `f` with differentiable sections. -/
@[dlmf 1.6.E51]
theorem surfaceArea_graph {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ∀ p ∈ D, DifferentiableAt ℝ (fun t => f (t, p.2)) p.1)
    (hy : ∀ p ∈ D, DifferentiableAt ℝ (fun t => f (p.1, t)) p.2) (hD : MeasurableSet D) :
    surfaceArea (fun q => ![q.1, q.2, f q]) D =
      ∫ p in D, Real.sqrt (1 + deriv (fun t => f (t, p.2)) p.1 ^ 2 +
        deriv (fun t => f (p.1, t)) p.2 ^ 2) :=
  setIntegral_congr_fun hD fun p hp => vecNorm_tangent_cross_graph (hx p hp) (hy p hp)

/-- An integral over `(a, b) × (0, c)` of a function of the first coordinate. -/
private lemma setIntegral_Ioo_prod_Ioo_fst (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ p in Ioo a b ×ˢ Ioo 0 c, g p.1 = c * ∫ x in a..b, g x := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := integral_prod_mul (μ := volume.restrict (Ioo a b)) (ν := volume.restrict (Ioo 0 c))
    g (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [this, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  simp [hc, mul_comm]

/-- DLMF 1.6.52 (pointwise): for the surface of revolution of `y = f(x)` about the `x`-axis,
`Φ(x, t) = (x, f(x) cos t, f(x) sin t)`, `‖T_x × T_t‖ = |f(x)| √(1 + f'(x)²)`. -/
@[dlmf 1.6.E52]
theorem vecNorm_tangent_cross_revolution_x {f : ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    vecNorm (tangentU (fun q => ![q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2]) (x, t) ⨯₃
      tangentV (fun q => ![q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2]) (x, t)) =
      |f x| * Real.sqrt (1 + deriv f x ^ 2) := by
  have hu : tangentU (fun q => ![q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2]) (x, t) =
      ![1, deriv f x * Real.cos t, deriv f x * Real.sin t] :=
    (hasDerivAt_vecCons_three (hasDerivAt_id' x) (hf.hasDerivAt.mul_const (Real.cos t))
      (hf.hasDerivAt.mul_const (Real.sin t))).deriv
  have hv : tangentV (fun q => ![q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2]) (x, t) =
      ![0, -(f x * Real.sin t), f x * Real.cos t] := by
    refine (hasDerivAt_vecCons_three (hasDerivAt_const t x) ?_
      ((Real.hasDerivAt_sin t).const_mul (f x))).deriv
    simpa using (Real.hasDerivAt_cos t).const_mul (f x)
  rw [hu, hv, vecNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [cross_apply, dotProduct_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (f x ^ 2 * deriv f x ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2 + 1) +
    f x ^ 2) * Real.sin_sq_add_cos_sq t

/-- DLMF 1.6.52: the area of the surface of revolution of `y = f(x)`, `x ∈ [a, b]`, about the
`x`-axis is `2π ∫ₐᵇ |f(x)| √(1 + f'(x)²) dx`, for `f` differentiable (both sides vanish
together when the integrand is not integrable). -/
@[dlmf 1.6.E52]
theorem surfaceArea_revolution_x {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, DifferentiableAt ℝ f x) :
    surfaceArea (fun q => ![q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2])
        (Ioo a b ×ˢ Ioo 0 (2 * Real.pi)) =
      2 * Real.pi * ∫ x in a..b, |f x| * Real.sqrt (1 + deriv f x ^ 2) := by
  rw [surfaceArea, ← setIntegral_Ioo_prod_Ioo_fst _ hab (by positivity)]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
  obtain ⟨x, t⟩ := p
  exact vecNorm_tangent_cross_revolution_x (hf x)

/-- DLMF 1.6.53 (pointwise): for the surface of revolution of `y = f(x)` about the `y`-axis,
`Φ(x, t) = (x cos t, f(x), x sin t)`, `‖T_x × T_t‖ = |x| √(1 + f'(x)²)`. -/
@[dlmf 1.6.E53]
theorem vecNorm_tangent_cross_revolution_y {f : ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    vecNorm (tangentU (fun q => ![q.1 * Real.cos q.2, f q.1, q.1 * Real.sin q.2]) (x, t) ⨯₃
      tangentV (fun q => ![q.1 * Real.cos q.2, f q.1, q.1 * Real.sin q.2]) (x, t)) =
      |x| * Real.sqrt (1 + deriv f x ^ 2) := by
  have hu : tangentU (fun q => ![q.1 * Real.cos q.2, f q.1, q.1 * Real.sin q.2]) (x, t) =
      ![Real.cos t, deriv f x, Real.sin t] := by
    refine (hasDerivAt_vecCons_three ?_ hf.hasDerivAt ?_).deriv
    · simpa using (hasDerivAt_id x).mul_const (Real.cos t)
    · simpa using (hasDerivAt_id x).mul_const (Real.sin t)
  have hv : tangentV (fun q => ![q.1 * Real.cos q.2, f q.1, q.1 * Real.sin q.2]) (x, t) =
      ![-(x * Real.sin t), 0, x * Real.cos t] := by
    refine (hasDerivAt_vecCons_three ?_ (hasDerivAt_const t (f x))
      ((Real.hasDerivAt_sin t).const_mul x)).deriv
    simpa using (Real.hasDerivAt_cos t).const_mul x
  rw [hu, hv, vecNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [cross_apply, dotProduct_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (x ^ 2 * deriv f x ^ 2 +
    x ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2 + 1)) * Real.sin_sq_add_cos_sq t

/-- DLMF 1.6.53: the area of the surface of revolution of `y = f(x)`, `x ∈ [a, b]`, about the
`y`-axis is `2π ∫ₐᵇ |x| √(1 + f'(x)²) dx`, for `f` differentiable (both sides vanish together
when the integrand is not integrable). -/
@[dlmf 1.6.E53]
theorem surfaceArea_revolution_y {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, DifferentiableAt ℝ f x) :
    surfaceArea (fun q => ![q.1 * Real.cos q.2, f q.1, q.1 * Real.sin q.2])
        (Ioo a b ×ˢ Ioo 0 (2 * Real.pi)) =
      2 * Real.pi * ∫ x in a..b, |x| * Real.sqrt (1 + deriv f x ^ 2) := by
  rw [surfaceArea, ← setIntegral_Ioo_prod_Ioo_fst _ hab (by positivity)]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
  obtain ⟨x, t⟩ := p
  exact vecNorm_tangent_cross_revolution_y (hf x)

/-- Reparametrization multiplies the oriented tangent area element by the Jacobian determinant. -/
private lemma cross_tangentU_tangentV_comp {Φ : ℝ × ℝ → Fin 3 → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} (hΦ : DifferentiableAt ℝ Φ (ψ p)) (hψ : DifferentiableAt ℝ ψ p) :
    tangentU (Φ ∘ ψ) p ⨯₃ tangentV (Φ ∘ ψ) p =
      (fderiv ℝ ψ p).det • (tangentU Φ (ψ p) ⨯₃ tangentV Φ (ψ p)) := by
  have hdet (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]
  have hlin (A : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) (x : ℝ × ℝ) :
      A x = x.1 • A (1, 0) + x.2 • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [tangentU_eq_fderiv (hΦ.comp p hψ), tangentV_eq_fderiv (hΦ.comp p hψ),
    tangentU_eq_fderiv hΦ, tangentV_eq_fderiv hΦ, fderiv_comp p hΦ hψ]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hdet, hlin _ ((fderiv ℝ ψ p) (1, 0)), hlin _ ((fderiv ℝ ψ p) (0, 1))]
  ext i
  fin_cases i
  · simp only [crossProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add,
      map_smul, Fin.zero_eta, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mk₂_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_cons, Matrix.smul_empty,
      Matrix.cons_val_zero]
    ring
  · simp only [crossProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add,
      map_smul, Fin.mk_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mk₂_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_cons, Matrix.smul_empty,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · simp only [crossProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add,
      map_smul, Fin.reduceFinMk, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mk₂_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_cons, Matrix.smul_empty,
      Matrix.cons_val]
    ring

/-- DLMF §1.6(v): the area is independent of the parametrization: if `Φ₁ = Φ₂ ∘ ψ` with `ψ : D₁ →
D₂` a `C¹` diffeomorphism of open sets and `Φ₂` of class `C¹`, then `A(Φ₁(D₁)) = A(Φ₂(D₂))`.
Stronger than DLMF, which additionally assumes `∀ p ∈ D₁, (fderiv ℝ ψ p).det ≠ 0`. -/
@[dlmf 1.6.v "stronger than DLMF: redundant hypotheses omitted"]
theorem surfaceArea_comp_diffeomorph' {Φ : ℝ × ℝ → Fin 3 → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} (hD₁ : IsOpen D₁) (hΦ : ContDiff ℝ 1 Φ) (hψ : ContDiffOn ℝ 1 ψ D₁)
    (hbij : BijOn ψ D₁ D₂)  :
    surfaceArea (Φ ∘ ψ) D₁ = surfaceArea Φ D₂ := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hψd (p : ℝ × ℝ) (hp : p ∈ D₁) : DifferentiableAt ℝ ψ p :=
    ((hψ.differentiableOn one_ne_zero) p hp).differentiableAt (hD₁.mem_nhds hp)
  rw [surfaceArea, surfaceArea, ← hbij.image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume hD₁.measurableSet
      (fun p hp => (hψd p hp).hasFDerivAt.hasFDerivWithinAt) hbij.injOn]
  apply setIntegral_congr_fun hD₁.measurableSet
  intro p hp
  dsimp only
  rw [cross_tangentU_tangentV_comp (hΦ.differentiable one_ne_zero _) (hψd p hp), vecNorm_smul,
    smul_eq_mul]

-- `_hdet` is a hypothesis of the source statement (DLMF 1.6.v); the proof does not use it.
/-- DLMF §1.6(v): the area is independent of the parametrization: if `Φ₁ = Φ₂ ∘ ψ` with
`ψ : D₁ → D₂` a `C¹` diffeomorphism of open sets and `Φ₂` of class `C¹`, then
`A(Φ₁(D₁)) = A(Φ₂(D₂))`. -/
@[dlmf 1.6.v]
theorem surfaceArea_comp_diffeomorph {Φ : ℝ × ℝ → Fin 3 → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} (hD₁ : IsOpen D₁) (hΦ : ContDiff ℝ 1 Φ) (hψ : ContDiffOn ℝ 1 ψ D₁)
    (hbij : BijOn ψ D₁ D₂) (_hdet : ∀ p ∈ D₁, (fderiv ℝ ψ p).det ≠ 0) :
    surfaceArea (Φ ∘ ψ) D₁ = surfaceArea Φ D₂ := by
  exact surfaceArea_comp_diffeomorph' (Φ := Φ) (ψ := ψ) (D₁ := D₁) (D₂ := D₂) (hD₁ := hD₁) (hΦ :=
    hΦ) (hψ := hψ) (hbij := hbij)

/-- DLMF 1.6.56: the flux is invariant under orientation-preserving reparametrizations and changes
sign under orientation-reversing ones: for `Φ₁ = Φ₂ ∘ ψ` with `ψ : D₁ → D₂` a `C¹`
diffeomorphism of open sets and `F` continuous, the fluxes agree if `det Dψ > 0` on `D₁` (then
`T_u × T_v` has the same direction for both) and are opposite if `det Dψ < 0`.
Stronger than DLMF, which additionally assumes `Continuous F`. -/
@[dlmf 1.6.E56 "stronger than DLMF: redundant hypotheses omitted"]
theorem fluxIntegral_comp_diffeomorph' {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {Φ : ℝ × ℝ → Fin 3 → ℝ}
    {ψ : ℝ × ℝ → ℝ × ℝ} {D₁ D₂ : Set (ℝ × ℝ)}  (hD₁ : IsOpen D₁)
    (hΦ : ContDiff ℝ 1 Φ) (hψ : ContDiffOn ℝ 1 ψ D₁) (hbij : BijOn ψ D₁ D₂) :
    ((∀ p ∈ D₁, 0 < (fderiv ℝ ψ p).det) → fluxIntegral F (Φ ∘ ψ) D₁ = fluxIntegral F Φ D₂) ∧
      ((∀ p ∈ D₁, (fderiv ℝ ψ p).det < 0) →
        fluxIntegral F (Φ ∘ ψ) D₁ = -fluxIntegral F Φ D₂) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hψd (p : ℝ × ℝ) (hp : p ∈ D₁) : DifferentiableAt ℝ ψ p :=
    ((hψ.differentiableOn one_ne_zero) p hp).differentiableAt (hD₁.mem_nhds hp)
  constructor
  · intro hpos
    rw [fluxIntegral, fluxIntegral, ← hbij.image_eq,
      integral_image_eq_integral_abs_det_fderiv_smul volume hD₁.measurableSet
        (fun p hp => (hψd p hp).hasFDerivAt.hasFDerivWithinAt) hbij.injOn]
    apply setIntegral_congr_fun hD₁.measurableSet
    intro p hp
    dsimp only
    rw [cross_tangentU_tangentV_comp (hΦ.differentiable one_ne_zero _) (hψd p hp), dotProduct_smul,
      smul_eq_mul, smul_eq_mul, abs_of_pos (hpos p hp)]
    rfl
  · intro hneg
    rw [fluxIntegral, fluxIntegral, ← hbij.image_eq,
      integral_image_eq_integral_abs_det_fderiv_smul volume hD₁.measurableSet
        (fun p hp => (hψd p hp).hasFDerivAt.hasFDerivWithinAt) hbij.injOn,
      ← integral_neg]
    apply setIntegral_congr_fun hD₁.measurableSet
    intro p hp
    dsimp only
    rw [cross_tangentU_tangentV_comp (hΦ.differentiable one_ne_zero _) (hψd p hp), dotProduct_smul,
      smul_eq_mul, smul_eq_mul, abs_of_neg (hneg p hp)]
    simp only [neg_mul, neg_neg]
    rfl

-- `_hF` is a hypothesis of the source statement (DLMF 1.6.E56); the proof does not use it.
/-- DLMF 1.6.56: the flux is invariant under orientation-preserving reparametrizations and
changes sign under orientation-reversing ones: for `Φ₁ = Φ₂ ∘ ψ` with `ψ : D₁ → D₂` a `C¹`
diffeomorphism of open sets and `F` continuous, the fluxes agree if `det Dψ > 0` on `D₁`
(then `T_u × T_v` has the same direction for both) and are opposite if `det Dψ < 0`. -/
@[dlmf 1.6.E56]
theorem fluxIntegral_comp_diffeomorph {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {Φ : ℝ × ℝ → Fin 3 → ℝ}
    {ψ : ℝ × ℝ → ℝ × ℝ} {D₁ D₂ : Set (ℝ × ℝ)} (_hF : Continuous F) (hD₁ : IsOpen D₁)
    (hΦ : ContDiff ℝ 1 Φ) (hψ : ContDiffOn ℝ 1 ψ D₁) (hbij : BijOn ψ D₁ D₂) :
    ((∀ p ∈ D₁, 0 < (fderiv ℝ ψ p).det) → fluxIntegral F (Φ ∘ ψ) D₁ = fluxIntegral F Φ D₂) ∧
      ((∀ p ∈ D₁, (fderiv ℝ ψ p).det < 0) →
        fluxIntegral F (Φ ∘ ψ) D₁ = -fluxIntegral F Φ D₂) := by
  exact fluxIntegral_comp_diffeomorph' (F := F) (Φ := Φ) (ψ := ψ) (D₁ := D₁) (D₂ := D₂) (hD₁ := hD₁)
    (hΦ := hΦ) (hψ := hψ) (hbij := hbij)

/-! ### Gauss's theorem and Green's identities -/

/-- DLMF 1.6.58 (Gauss's or divergence theorem): if the piecewise smooth surface
`S = ⋃ Φ i (D i)` is the complete boundary of the compact set `V`, oriented by outward
normals, and `F` is continuously differentiable on an open set containing `V`, then
`∭_V ∇ · F dV = ∬_S F · dS`. -/
@[dlmf 1.6.E58]
theorem integral_divergence_eq_sum_fluxIntegral {V : Set (Fin 3 → ℝ)} {ι : Type*} [Fintype ι]
    {Φ : ι → ℝ × ℝ → Fin 3 → ℝ} {D : ι → Set (ℝ × ℝ)}
    (hV : HasPiecewiseSmoothBoundary V ι Φ D) {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (hVU : V ⊆ U) {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in V, divergence F x = ∑ i, fluxIntegral F (Φ i) (D i) := by
  sorry

/-- The gradient of a `C²` function on an open set is `C¹` there. -/
private lemma contDiffOn_grad {g : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) : ContDiffOn ℝ 1 (grad g) U := by
  have hfd := hg.fderiv_of_isOpen hU (m := 1) (by norm_num)
  refine contDiffOn_pi.mpr fun i => ?_
  refine (hfd.clm_apply (contDiffOn_const (c := (Pi.single i 1 : Fin 3 → ℝ)))).congr
    fun y hy => ?_
  exact partialDeriv_eq_fderiv i
    ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))

/-- DLMF 1.6.59 (Green's first identity): under the hypotheses of Gauss's theorem, for `f`, `g`
twice continuously differentiable on an open set containing `V`,
`∭_V (f ∇²g + ∇f · ∇g) dV = ∬_S f ∂g/∂n dA`; the right side is the flux of `f ∇g`, since
`n dA = (T_u × T_v) du dv`. -/
@[dlmf 1.6.E59]
theorem integral_green_first_identity {V : Set (Fin 3 → ℝ)} {ι : Type*} [Fintype ι]
    {Φ : ι → ℝ × ℝ → Fin 3 → ℝ} {D : ι → Set (ℝ × ℝ)}
    (hV : HasPiecewiseSmoothBoundary V ι Φ D) {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (hVU : V ⊆ U) {f g : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hg : ContDiffOn ℝ 2 g U) :
    ∫ x in V, (f x * laplacian g x + grad f x ⬝ᵥ grad g x) =
      ∑ i, fluxIntegral (fun y => f y • grad g y) (Φ i) (D i) := by
  have hF : ContDiffOn ℝ 1 (fun y => f y • grad g y) U :=
    (hf.of_le (by norm_num)).smul (contDiffOn_grad hU hg)
  rw [← integral_divergence_eq_sum_fluxIntegral hV hU hVU hF]
  refine setIntegral_congr_fun hV.compact.isClosed.measurableSet fun x hx => ?_
  have hfx := hf.contDiffAt (hU.mem_nhds (hVU hx))
  have hgx := hg.contDiffAt (hU.mem_nhds (hVU hx))
  have hdg : DifferentiableAt ℝ (grad g) x :=
    differentiableAt_pi.mpr fun j => differentiableAt_partialDeriv j hgx
  rw [divergence_smul (hfx.differentiableAt (by simp)) hdg, laplacian_eq_divergence_grad,
    dotProduct_comm]

/-- DLMF 1.6.60 (Green's second identity): under the hypotheses of Gauss's theorem, for `f`,
`g` twice continuously differentiable on an open set containing `V`,
`∭_V (f ∇²g - g ∇²f) dV = ∬_S (f ∂g/∂n - g ∂f/∂n) dA`. -/
@[dlmf 1.6.E60]
theorem integral_green_second_identity {V : Set (Fin 3 → ℝ)} {ι : Type*} [Fintype ι]
    {Φ : ι → ℝ × ℝ → Fin 3 → ℝ} {D : ι → Set (ℝ × ℝ)}
    (hV : HasPiecewiseSmoothBoundary V ι Φ D) {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (hVU : V ⊆ U) {f g : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hg : ContDiffOn ℝ 2 g U) :
    ∫ x in V, (f x * laplacian g x - g x * laplacian f x) =
      ∑ i, fluxIntegral (fun y => f y • grad g y - g y • grad f y) (Φ i) (D i) := by
  have hF : ContDiffOn ℝ 1 (fun y => f y • grad g y - g y • grad f y) U :=
    ((hf.of_le (by norm_num)).smul (contDiffOn_grad hU hg)).sub
      ((hg.of_le (by norm_num)).smul (contDiffOn_grad hU hf))
  rw [← integral_divergence_eq_sum_fluxIntegral hV hU hVU hF]
  refine setIntegral_congr_fun hV.compact.isClosed.measurableSet fun x hx => ?_
  exact (divergence_smul_grad_sub (hf.contDiffAt (hU.mem_nhds (hVU hx)))
    (hg.contDiffAt (hU.mem_nhds (hVU hx)))).symm

/-! ### Hermite series of test functions

Helpers for DLMF 1.17.24 (`tendsto_hermite_kernel` in
`DLMF.AlgebraicAnalytic.Distributions.DiracDelta`): the Hermite coefficients of a smooth
compactly supported function decay like `k⁻²` relative to `√(2^k k!)`, by Green's identity for
`(e^{-x²} u')'`, and completeness of the Hermite polynomials identifies the sum. The pointwise
bound used is DLMF 18.14.9 (`hermitePolynomialH_bound`). -/

namespace HermiteKernel

open Complex Polynomial DLMF.OrthogonalPolynomials

/-- `|H_k(x)| ≤ √(2^k k!) e^{x²/2}` (DLMF 18.14.9). -/
theorem abs_eval_hermite_le (k : ℕ) (x : ℝ) :
    |(hermiteRealPolynomial k).eval x| ≤
      Real.sqrt (2 ^ k * k.factorial) * Real.exp (x ^ 2 / 2) := by
  have h := hermitePolynomialH_bound k x
  rw [aeval_hermitePolynomialH_eq_eval] at h
  have he : Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos (x ^ 2 / 2), Real.exp_pos (-(x ^ 2) / 2),
    abs_nonneg ((hermiteRealPolynomial k).eval x)]

/-- Orthogonality of the Hermite polynomials, cast to `ℂ`. -/
theorem integral_exp_mul_hermite_mul (j k : ℕ) :
    ∫ x, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial j).eval x : ℝ) *
      ((hermiteRealPolynomial k).eval x : ℝ) =
      if j = k then ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ) else 0 := by
  have h := hermitePolynomialH_orthogonality j k
  simp only [aeval_hermitePolynomialH_eq_eval] at h
  rw [show (if j = k then ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ) else 0) =
    (((if j = k then Real.sqrt Real.pi * 2 ^ k * k.factorial else 0 : ℝ)) : ℂ) by
      split_ifs <;> simp, ← h, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  push_cast
  ring

/-- The Hermite operator `(Tψ)(x) = -(ψ''(x) - 2x ψ'(x))`, so that `(e^{-x²} ψ')' = -e^{-x²} Tψ`. -/
def hermiteOperator (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(deriv (deriv ψ) x - 2 * x * deriv ψ x)

/-- The Hermite operator maps smooth functions to smooth functions. -/
theorem contDiff_hermiteOperator {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (hermiteOperator ψ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) := by
    simpa [Function.iterate_succ_apply'] using hψ.iterate_deriv 2
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  unfold hermiteOperator
  exact (h2.sub ((contDiff_const.mul hc).mul h1)).neg

/-- The Hermite operator preserves vanishing near a point. -/
theorem hermiteOperator_eventuallyEq_zero {ψ : ℝ → ℂ} {x : ℝ} (h : ψ =ᶠ[𝓝 x] 0) :
    hermiteOperator ψ =ᶠ[𝓝 x] 0 := by
  have h1 : deriv ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy using by rw [hy.deriv_eq]; simp
  have h2 : deriv (deriv ψ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h1.eventuallyEq_nhds] with y hy using by rw [hy.deriv_eq]; simp
  filter_upwards [h1, h2] with y hy1 hy2
  simp [hermiteOperator, hy1, hy2]

/-- Hermite's equation for the real Hermite polynomial. -/
theorem hermite_ode (k : ℕ) (x : ℝ) :
    (derivative (derivative (hermiteRealPolynomial k))).eval x -
      2 * x * (derivative (hermiteRealPolynomial k)).eval x +
        2 * k * (hermiteRealPolynomial k).eval x = 0 := by
  have h := congrArg (fun q : ℤ[X] => (q.map (Int.castRingHom ℝ)).eval x)
    (hermitePolynomialH_differential_equation k)
  simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, derivative_map] using h

/-- The derivative of `(e^{-x²} H_k'(x) : ℂ)` is `-2k e^{-x²} H_k(x)`. -/
theorem hasDerivAt_hermiteFlux (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.exp (-y ^ 2) *
        (derivative (hermiteRealPolynomial k)).eval y : ℝ) : ℂ))
      (-(2 * k : ℂ) * Real.exp (-x ^ 2) * ((hermiteRealPolynomial k).eval x : ℝ)) x := by
  set p := hermiteRealPolynomial k
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (-(2 * x) * Real.exp (-x ^ 2)) x := by
    have h2 : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    convert h2.exp using 1; ring
  have hode := hermite_ode k x
  have h' : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2) * (derivative p).eval y)
      (-(2 * k : ℝ) * Real.exp (-x ^ 2) * p.eval x) x := by
    refine (he.mul ((derivative p).hasDerivAt x)).congr_deriv ?_
    linear_combination Real.exp (-x ^ 2) * hode
  convert h'.ofReal_comp using 1
  push_cast
  ring

/-- The derivative of `e^{-x²} ψ'(x)` is `-e^{-x²} (Tψ)(x)`. -/
theorem hasDerivAt_flux {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.exp (-y ^ 2) : ℂ) * deriv ψ y)
      (-(Real.exp (-x ^ 2) : ℂ) * hermiteOperator ψ x) x := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have hd := (h1.differentiable (by simp) x).hasDerivAt
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (-(2 * x) * Real.exp (-x ^ 2)) x := by
    have h2 : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    convert h2.exp using 1; ring
  convert he.ofReal_comp.mul hd using 1
  unfold hermiteOperator
  push_cast
  ring

/-- Green's identity on `[a, b]`: if `F = w f'` and `G = w g'` (so that `f' G = g' F`) and the
boundary terms agree, then `∫ₐᵇ f G' = ∫ₐᵇ g F'`. -/
theorem integral_mul_deriv_flux_eq {a b : ℝ} {f g f' g' F G F' G' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hG : ∀ x, HasDerivAt G (G' x) x)
    (hf' : Continuous f') (hg' : Continuous g') (hF' : Continuous F') (hG' : Continuous G')
    (hsym : ∀ x, f' x * G x = g' x * F x)
    (hbd : f b * G b - f a * G a = g b * F b - g a * F a) :
    ∫ x in a..b, f x * G' x = ∫ x in a..b, g x * F' x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hG x)
      (hf'.intervalIntegrable _ _) (hG'.intervalIntegrable _ _),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hg x) (fun x _ => hF x)
      (hg'.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
  simp_rw [hsym]
  linear_combination hbd

/-- Self-adjointness of the Hermite operator against `H_k` on `[-R, R]`, for `ψ` vanishing near
`±R`: `2k ∫ e^{-x²} H_k ψ = ∫ e^{-x²} H_k Tψ`. -/
theorem integral_hermiteOperator_mul {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R : ℝ}
    (h0 : ψ =ᶠ[𝓝 (-R)] 0) (hR : ψ =ᶠ[𝓝 R] 0) (k : ℕ) :
    (2 * k : ℂ) * ∫ x in (-R)..R,
        (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial k).eval x : ℝ) * ψ x =
      ∫ x in (-R)..R,
        (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial k).eval x : ℝ) * hermiteOperator ψ x := by
  set p := hermiteRealPolynomial k
  have hd0 : deriv ψ (-R) = 0 := by rw [h0.deriv_eq]; simp
  have hdR : deriv ψ R = 0 := by rw [hR.deriv_eq]; simp
  have h := integral_mul_deriv_flux_eq (a := -R) (b := R)
    (fun x => (hψ.differentiable (by simp) x).hasDerivAt)
    (fun x => (p.hasDerivAt x).ofReal_comp) (hasDerivAt_flux hψ) (hasDerivAt_hermiteFlux k)
    (hψ.continuous_deriv (by simp)) (by fun_prop)
    (by have := (contDiff_hermiteOperator hψ).continuous; fun_prop) (by fun_prop)
    (fun x => by push_cast; ring) (by simp [h0.self_of_nhds, hR.self_of_nhds, hd0, hdR])
  have e1 : ∫ x in (-R)..R, ψ x * (-(2 * k : ℂ) * Real.exp (-x ^ 2) * ((p.eval x : ℝ) : ℂ)) =
      -(2 * k : ℂ) * ∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) * ((p.eval x : ℝ) : ℂ) * ψ x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have e2 : ∫ x in (-R)..R, ((p.eval x : ℝ) : ℂ) *
      (-(Real.exp (-x ^ 2) : ℂ) * hermiteOperator ψ x) =
      -∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) * ((p.eval x : ℝ) : ℂ) * hermiteOperator ψ x := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  rw [e1, e2] at h
  linear_combination -h

/-- `|∫_{-R}^R e^{-x²} H_k F| ≤ √(2^k k!) ∫_{-R}^R e^{-x²/2} |F|` (DLMF 18.14.9). -/
theorem norm_integral_exp_mul_hermite_le {F : ℝ → ℂ} (hF : Continuous F) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) :
    ‖∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial k).eval x : ℝ) * F x‖ ≤
      Real.sqrt (2 ^ k * k.factorial) * ∫ x in (-R)..R, Real.exp (-x ^ 2 / 2) * ‖F x‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ((by fun_prop :
    Continuous fun x : ℝ => Real.sqrt (2 ^ k * k.factorial) * (Real.exp (-x ^ 2 / 2) * ‖F x‖)
      ).intervalIntegrable _ _)
  filter_upwards [] with x _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have he : Real.exp (-x ^ 2) * Real.exp (x ^ 2 / 2) = Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-x ^ 2) * |(hermiteRealPolynomial k).eval x| ≤
      Real.exp (-x ^ 2) * (Real.sqrt (2 ^ k * k.factorial) * Real.exp (x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (abs_eval_hermite_le k x) (Real.exp_pos _).le
    _ = _ := by rw [← he]; ring

/-- The normalized Hermite coefficients `c_k / (√π 2^k k!)`, `c_k = ∫ e^{-x²} H_k ψ`, of a smooth
`ψ` vanishing near `±R` satisfy `∑ |c_k| √(2^k k!) / (√π 2^k k!) < ∞`. -/
theorem summable_norm_hermiteCoeff {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : 0 ≤ R) (h0 : ψ =ᶠ[𝓝 (-R)] 0) (hR' : ψ =ᶠ[𝓝 R] 0) :
    Summable fun k : ℕ => ‖(∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) *
      ((hermiteRealPolynomial k).eval x : ℝ) * ψ x) /
        ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ)‖ * Real.sqrt (2 ^ k * k.factorial) := by
  set A := ∫ x in (-R)..R, Real.exp (-x ^ 2 / 2) * ‖hermiteOperator (hermiteOperator ψ) x‖
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (A / Real.sqrt Real.pi)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with k hk
  set I := ∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial k).eval x : ℝ) * ψ x
  set s := Real.sqrt (2 ^ k * k.factorial)
  have hT := contDiff_hermiteOperator hψ
  have h2 : (2 * k : ℂ) ^ 2 * I = ∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) *
      ((hermiteRealPolynomial k).eval x : ℝ) * hermiteOperator (hermiteOperator ψ) x := by
    rw [sq, mul_assoc, integral_hermiteOperator_mul hψ h0 hR' k,
      integral_hermiteOperator_mul hT (hermiteOperator_eventuallyEq_zero h0)
        (hermiteOperator_eventuallyEq_zero hR') k]
  have hb := norm_integral_exp_mul_hermite_le (contDiff_hermiteOperator hT).continuous hR k
  rw [← h2, norm_mul, norm_pow, show (2 * k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring,
    Complex.norm_natCast] at hb
  have hN : (0 : ℝ) < 2 ^ k * k.factorial := by positivity
  have hs2 : s ^ 2 = 2 ^ k * k.factorial := Real.sq_sqrt hN.le
  have hs : 0 < s := Real.sqrt_pos.mpr hN
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  rw [norm_mul, norm_norm, Real.norm_of_nonneg hs.le, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  push_cast at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hI : ‖I‖ * (4 * k ^ 2) ≤ s * A := by nlinarith
  have hRHS : A / Real.sqrt Real.pi * ((k : ℝ) ^ 2)⁻¹ * (Real.sqrt Real.pi * 2 ^ k * k.factorial)
      = A * s ^ 2 / k ^ 2 := by rw [hs2]; field_simp
  rw [hRHS, le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right hI hs.le
  nlinarith [norm_nonneg I, mul_nonneg (norm_nonneg I) hs.le]

/-- The Hermite series `∑ d_k H_k(x)`. -/
def hermiteSeries (d : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' k, d k * ((hermiteRealPolynomial k).eval x : ℝ)

section Series

variable {d : ℕ → ℂ}

/-- `|d_k H_k(x)| ≤ |d_k| √(2^k k!) e^{x²/2}`. -/
theorem norm_hermite_term_le (k : ℕ) (x : ℝ) :
    ‖d k * ((hermiteRealPolynomial k).eval x : ℝ)‖ ≤
      ‖d k‖ * Real.sqrt (2 ^ k * k.factorial) * Real.exp (x ^ 2 / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_eval_hermite_le k x) (norm_nonneg _)

/-- `|∑ d_k H_k(x)| ≤ (∑ |d_k| √(2^k k!)) e^{x²/2}`. -/
theorem norm_hermiteSeries_le (hd : Summable fun k => ‖d k‖ * Real.sqrt (2 ^ k * k.factorial))
    (x : ℝ) :
    ‖hermiteSeries d x‖ ≤
      (∑' k, ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)) * Real.exp (x ^ 2 / 2) := by
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded (hd.mul_right _).hasSum fun k => norm_hermite_term_le k x

/-- The Hermite series is continuous. -/
theorem continuous_hermiteSeries
    (hd : Summable fun k => ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)) :
    Continuous (hermiteSeries d) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  set T := |x| + 1
  have hT : ContinuousOn (hermiteSeries d) (Ioo (-T) T) := by
    refine continuousOn_tsum (fun k => by fun_prop) (hd.mul_right (Real.exp (T ^ 2 / 2)))
      fun k y hy => (norm_hermite_term_le k y).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : y ^ 2 ≤ T ^ 2 := by nlinarith [hy.1, hy.2, abs_nonneg x]
    linarith
  exact hT.continuousAt (Ioo_mem_nhds (by linarith [abs_nonneg x, neg_abs_le x])
    (by linarith [le_abs_self x]))

end Series

/-- The finite measure `e^{-x²/2} dx` on `ℝ`. -/
def gaussHalfMeasure : Measure ℝ :=
  weightMeasure univ fun x => Real.exp (-x ^ 2 / 2)

/-- The measure `e^{-x²/2} dx` has an exponential moment. -/
theorem exists_integrable_exp_gaussHalfMeasure :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) gaussHalfMeasure := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  rw [gaussHalfMeasure, integrable_weightMeasure_iff MeasurableSet.univ (by fun_prop)
    (fun x _ => (Real.exp_pos _).le), integrableOn_univ]
  refine ((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul
    (Real.exp (1 / 4))).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

/-- Integration against `e^{-x²/2} dx` for complex integrands. -/
theorem integral_gaussHalfMeasure (f : ℝ → ℂ) :
    ∫ x, f x ∂gaussHalfMeasure = ∫ x, (Real.exp (-x ^ 2 / 2) : ℂ) * f x := by
  rw [gaussHalfMeasure, weightMeasure_def, integral_withDensity_eq_integral_smul (by fun_prop),
    Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul]

/-- A polynomial times `e^{-x²/2}` is integrable on `ℝ`. -/
theorem integrable_exp_mul_eval (q : ℝ[X]) :
    Integrable (fun x => Real.exp (-x ^ 2 / 2) * q.eval x) := by
  obtain ⟨a, ha, hi⟩ := exists_integrable_exp_gaussHalfMeasure
  have : IsFiniteMeasure gaussHalfMeasure := hi.isFiniteMeasure_of_one_le_norm <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
  have hint := (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) ⟨a, ha, hi⟩ q).integrable
    (by norm_num)
  rw [gaussHalfMeasure, integrable_weightMeasure_iff MeasurableSet.univ (by fun_prop)
    (fun x _ => (Real.exp_pos _).le), integrableOn_univ] at hint
  simpa using hint

/-- Termwise integration of a Hermite series against `e^{-x²} H_j`. -/
theorem integral_exp_mul_hermite_mul_hermiteSeries {d : ℕ → ℂ}
    (hd : Summable fun k => ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)) (j : ℕ) :
    ∫ x, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial j).eval x : ℝ) * hermiteSeries d x =
      d j * ((Real.sqrt Real.pi * 2 ^ j * j.factorial : ℝ) : ℂ) := by
  set pj := hermiteRealPolynomial j
  set F : ℕ → ℝ → ℂ := fun k x => (Real.exp (-x ^ 2) : ℂ) * ((pj.eval x : ℝ) : ℂ) *
    (d k * ((hermiteRealPolynomial k).eval x : ℝ))
  have hg := (integrable_exp_mul_eval pj).norm
  have hb (k : ℕ) (x : ℝ) : ‖F k x‖ ≤
      ‖d k‖ * Real.sqrt (2 ^ k * k.factorial) * ‖Real.exp (-x ^ 2 / 2) * pj.eval x‖ := by
    have h1 := norm_hermite_term_le (d := d) k x
    have he : Real.exp (-x ^ 2) * Real.exp (x ^ 2 / 2) = Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h1 ⊢
    calc Real.exp (-x ^ 2) * |pj.eval x| * (‖d k‖ * |(hermiteRealPolynomial k).eval x|)
        ≤ Real.exp (-x ^ 2) * |pj.eval x| *
          (‖d k‖ * Real.sqrt (2 ^ k * k.factorial) * Real.exp (x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [← he]; ring
  have hInt (k : ℕ) : Integrable (F k) :=
    (hg.const_mul _).mono' (by fun_prop : Continuous (F k)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb k))
  have hsum : Summable fun k => ∫ x, ‖F k x‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
      (fun k => ?_) (hd.mul_right (∫ x, ‖Real.exp (-x ^ 2 / 2) * pj.eval x‖))
    rw [← integral_const_mul]
    exact integral_mono (hInt k).norm (hg.const_mul _) (hb k)
  have hF : ∀ x, (Real.exp (-x ^ 2) : ℂ) * ((pj.eval x : ℝ) : ℂ) * hermiteSeries d x =
      ∑' k, F k x := fun x => by
    rw [hermiteSeries, ← tsum_mul_left]
  simp_rw [hF]
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  have hk (k : ℕ) : ∫ x, F k x =
      d k * if j = k then ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ) else 0 := by
    rw [← integral_exp_mul_hermite_mul j k, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F]
    ring
  simp_rw [hk, mul_ite, mul_zero]
  rw [tsum_eq_single j fun k hk => by simp [Ne.symm hk]]
  simp

/-- `e^{-x²} H_n(x) ∑ d_k H_k(x)` is integrable on `ℝ`. -/
theorem integrable_exp_mul_hermite_mul_hermiteSeries {d : ℕ → ℂ}
    (hd : Summable fun k => ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)) (n : ℕ) :
    Integrable (fun x => (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial n).eval x : ℝ) *
      hermiteSeries d x) := by
  set pn := hermiteRealPolynomial n
  set S := ∑' k, ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)
  refine ((integrable_exp_mul_eval pn).norm.const_mul S).mono'
    (by have := continuous_hermiteSeries hd; fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 := norm_hermiteSeries_le hd x
  have he : Real.exp (-x ^ 2) * Real.exp (x ^ 2 / 2) = Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-x ^ 2) * |pn.eval x| * ‖hermiteSeries d x‖ ≤
      Real.exp (-x ^ 2) * |pn.eval x| * (S * Real.exp (x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [← he]; ring

/-- **Completeness step.** If a continuous `ψ` with `e^{-x²/2} |ψ|` bounded has the Hermite
coefficients `d_j √π 2^j j!`, and `∑ |d_j| √(2^j j!) < ∞`, then `ψ` is the sum of its Hermite
series. -/
theorem eq_hermiteSeries {d : ℕ → ℂ}
    (hd : Summable fun k => ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)) {ψ : ℝ → ℂ}
    (hψc : Continuous ψ) {B : ℝ} (hψb : ∀ x, Real.exp (-x ^ 2 / 2) * ‖ψ x‖ ≤ B)
    (hψi : ∀ j, Integrable (fun x => (Real.exp (-x ^ 2) : ℂ) *
      ((hermiteRealPolynomial j).eval x : ℝ) * ψ x))
    (hψj : ∀ j, ∫ x, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial j).eval x : ℝ) * ψ x =
      d j * ((Real.sqrt Real.pi * 2 ^ j * j.factorial : ℝ) : ℂ)) :
    ψ = hermiteSeries d := by
  set G := hermiteSeries d
  set S := ∑' k, ‖d k‖ * Real.sqrt (2 ^ k * k.factorial)
  set g : ℝ → ℂ := fun x => (Real.exp (-x ^ 2 / 2) : ℂ) * (ψ x - G x)
  obtain ⟨a, ha, hi⟩ := exists_integrable_exp_gaussHalfMeasure
  have : IsFiniteMeasure gaussHalfMeasure := hi.isFiniteMeasure_of_one_le_norm <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
  have hgc : Continuous g := by have := continuous_hermiteSeries hd; fun_prop
  have hbound : ∀ x, ‖g x‖ ≤ B + S := fun x => by
    have h1 := norm_hermiteSeries_le hd x
    have he : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-x ^ 2 / 2) * ‖ψ x - G x‖ ≤ Real.exp (-x ^ 2 / 2) * (‖ψ x‖ + ‖G x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ ≤ B + Real.exp (-x ^ 2 / 2) * (S * Real.exp (x ^ 2 / 2)) := by
          rw [mul_add]
          exact add_le_add (hψb x) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      _ = B + S := by rw [mul_left_comm, he, mul_one]
  have hL2 : MemLp g 2 gaussHalfMeasure :=
    MemLp.of_bound hgc.aestronglyMeasurable (B + S) (Filter.Eventually.of_forall hbound)
  have hcoeff (n : ℕ) : ∫ x, g x * (((hermiteRealPolynomial n).eval x : ℝ) : ℂ)
      ∂gaussHalfMeasure = 0 := by
    rw [integral_gaussHalfMeasure]
    have hpt : ∀ x : ℝ, (Real.exp (-x ^ 2 / 2) : ℂ) *
        (g x * (((hermiteRealPolynomial n).eval x : ℝ) : ℂ)) =
        (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial n).eval x : ℝ) * ψ x -
          (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial n).eval x : ℝ) * G x := fun x => by
      have he : (Real.exp (-x ^ 2 / 2) : ℂ) * Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      simp only [g]
      linear_combination (((hermiteRealPolynomial n).eval x : ℝ) : ℂ) * (ψ x - G x) * he
    simp_rw [hpt]
    rw [integral_sub (hψi n) (integrable_exp_mul_hermite_mul_hermiteSeries hd n), hψj n,
      integral_exp_mul_hermite_mul_hermiteSeries hd n, sub_self]
  have hint (q : ℝ[X]) :
      Integrable (fun x => g x * ((q.eval x : ℝ) : ℂ)) gaussHalfMeasure := by
    simpa [Pi.mul_def] using hL2.integrable_mul
      (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℂ) ⟨a, ha, hi⟩ q)
  have hall (q : ℝ[X]) : ∫ x, g x * ((q.eval x : ℝ) : ℂ) ∂gaussHalfMeasure = 0 := by
    have hq : q ∈ Submodule.span ℝ (Set.range hermiteRealPolynomial) := by
      rw [hermite_isOrthogonalPolynomials.span_range_eq_top]; trivial
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact hcoeff n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [eval_add, Complex.ofReal_add, mul_add]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul r x _ hx =>
      simp only [eval_smul, smul_eq_mul, Complex.ofReal_mul]
      have : (fun a => g a * ((r : ℂ) * ((x.eval a : ℝ) : ℂ))) =
          fun a => (r : ℂ) * (g a * ((x.eval a : ℝ) : ℂ)) := funext fun a => by ring
      rw [this, integral_const_mul, hx, mul_zero]
  have h0 : g =ᵐ[gaussHalfMeasure] 0 :=
    TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp ⟨a, ha, hi⟩ hL2
      fun n => by simpa [mul_comm] using hall (X ^ n)
  have h1 := ae_of_ae_weightMeasure MeasurableSet.univ (by fun_prop)
    (fun x _ => Real.exp_pos (-x ^ 2 / 2)) h0
  refine (hψc.ae_eq_iff_eq volume (continuous_hermiteSeries hd)).mp ?_
  filter_upwards [h1] with x hx
  have := hx (mem_univ x)
  simp only [g, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
    (Real.exp_pos _).ne', false_or, sub_eq_zero] at this
  exact this

/-- An integral over `ℝ` of a function vanishing outside `[-R, R]` is an interval integral. -/
theorem integral_eq_intervalIntegral_of_vanish {F : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ x, R < |x| → F x = 0) (hF' : F (-R) = 0) :
    ∫ x, F x = ∫ x in (-R)..R, F x := by
  rw [intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx | hx
  · rcases hx.lt_or_eq with hx | rfl
    · exact hF x (by rw [abs_of_neg (by linarith)]; linarith)
    · exact hF'
  · exact hF x (by rw [abs_of_pos (by linarith)]; exact hx)

/-- The tested Hermite kernel is `e^{-a²/2}` times the partial sum of the Hermite series of
`e^{x²/2} φ` at `a`, for `φ` vanishing outside `(-R, R)`. -/
theorem integral_hermite_kernel_mul {φ : ℝ → ℂ} (hφ : Continuous φ) {R : ℝ} (hR0 : 0 ≤ R)
    (hzero : ∀ x, R ≤ |x| → φ x = 0) (a : ℝ) (N : ℕ) :
    ∫ x : ℝ, ((Real.exp (-(x ^ 2 + a ^ 2) / 2) / Real.sqrt Real.pi : ℝ) *
      ∑ k ∈ Finset.range N, ((hermiteRealPolynomial k).eval x *
        (hermiteRealPolynomial k).eval a / (2 ^ k * k.factorial) : ℝ) : ℂ) * φ x =
      (Real.exp (-a ^ 2 / 2) : ℂ) * ∑ k ∈ Finset.range N,
        (∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial k).eval x : ℝ) *
          ((Real.exp (x ^ 2 / 2) : ℂ) * φ x)) /
            ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ) *
          ((hermiteRealPolynomial k).eval a : ℝ) := by
  rw [integral_eq_intervalIntegral_of_vanish hR0 (fun x hx => by simp [hzero x hx.le])
    (by simp [hzero (-R) (by rw [abs_neg, abs_of_nonneg hR0])]), Finset.mul_sum]
  have hterm (k : ℕ) : (Real.exp (-a ^ 2 / 2) : ℂ) * ((∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) *
      ((hermiteRealPolynomial k).eval x : ℝ) * ((Real.exp (x ^ 2 / 2) : ℂ) * φ x)) /
        ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ) *
          ((hermiteRealPolynomial k).eval a : ℝ)) =
      ∫ x in (-R)..R, ((Real.exp (-a ^ 2 / 2) : ℂ) * ((hermiteRealPolynomial k).eval a : ℝ) /
          ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ)) *
        ((Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial k).eval x : ℝ) *
          ((Real.exp (x ^ 2 / 2) : ℂ) * φ x)) := by
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum fun k _ =>
      ((by fun_prop : Continuous fun x : ℝ => (Real.exp (-x ^ 2) : ℂ) *
        ((hermiteRealPolynomial k).eval x : ℝ) * ((Real.exp (x ^ 2 / 2) : ℂ) * φ x)).const_mul
          _).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun x _ => ?_
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : cexp (-((x : ℂ) ^ 2 + (a : ℂ) ^ 2) / 2) =
      cexp (-(a : ℂ) ^ 2 / 2) * cexp (-(x : ℂ) ^ 2) * cexp ((x : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [he]
  field_simp

/-- DLMF 1.17.24 for smooth compactly supported `φ`: the tested Hermite kernels
`π^{-1/2} e^{-(x²+a²)/2} ∑_{k<N} H_k(x) H_k(a)/(2^k k!)` tend to `φ(a)`. -/
theorem tendsto_integral_hermite_kernel_mul {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcs : HasCompactSupport φ) (a : ℝ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ, ((Real.exp (-(x ^ 2 + a ^ 2) / 2) / Real.sqrt Real.pi : ℝ) *
      ∑ k ∈ Finset.range N,
        (((hermitePolynomialH k).map (Int.castRingHom ℝ)).eval x *
          ((hermitePolynomialH k).map (Int.castRingHom ℝ)).eval a /
            (2 ^ k * k.factorial) : ℝ) : ℂ) * φ x) atTop (𝓝 (φ a)) := by
  obtain ⟨M, hM⟩ := (hcs : IsCompact (tsupport φ)).isBounded.subset_closedBall 0
  set R := |M| + 1
  have hR0 : 0 ≤ R := by positivity
  have hzero' : ∀ x, |M| < |x| → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hM h
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  have hzero : ∀ x, R ≤ |x| → φ x = 0 := fun x hx => hzero' x (by linarith)
  have hev : ∀ y : ℝ, R ≤ |y| → φ =ᶠ[𝓝 y] 0 := fun y hy => by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show |M| < |y| by linarith)] with z hz
    exact hzero' z hz
  set ψ : ℝ → ℂ := fun x => (Real.exp (x ^ 2 / 2) : ℂ) * φ x
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2))).mul hφ
  have hψ0 : ψ =ᶠ[𝓝 (-R)] 0 := by
    filter_upwards [hev (-R) (by rw [abs_neg, abs_of_nonneg hR0])] with x hx; simp [ψ, hx]
  have hψR : ψ =ᶠ[𝓝 R] 0 := by
    filter_upwards [hev R (by rw [abs_of_nonneg hR0])] with x hx; simp [ψ, hx]
  set d : ℕ → ℂ := fun k => (∫ x in (-R)..R, (Real.exp (-x ^ 2) : ℂ) *
    ((hermiteRealPolynomial k).eval x : ℝ) * ψ x) /
      ((Real.sqrt Real.pi * 2 ^ k * k.factorial : ℝ) : ℂ)
  have hd : Summable fun k => ‖d k‖ * Real.sqrt (2 ^ k * k.factorial) :=
    summable_norm_hermiteCoeff hψ hR0 hψ0 hψR
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hcs
  have hψi (j : ℕ) : Integrable (fun x => (Real.exp (-x ^ 2) : ℂ) *
      ((hermiteRealPolynomial j).eval x : ℝ) * ψ x) :=
    Continuous.integrable_of_hasCompactSupport (by have := hψ.continuous; fun_prop)
      hcs.mul_left.mul_left
  have hψj (j : ℕ) : ∫ x, (Real.exp (-x ^ 2) : ℂ) * ((hermiteRealPolynomial j).eval x : ℝ) *
      ψ x = d j * ((Real.sqrt Real.pi * 2 ^ j * j.factorial : ℝ) : ℂ) := by
    have hne : ((Real.sqrt Real.pi * 2 ^ j * j.factorial : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.mpr Real.pi_pos
      exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt Real.pi * 2 ^ j * j.factorial).ne'
    rw [div_mul_cancel₀ _ hne]
    exact integral_eq_intervalIntegral_of_vanish hR0 (fun x hx => by simp [ψ, hzero x hx.le])
      (by simp [ψ, hzero (-R) (by rw [abs_neg, abs_of_nonneg hR0])])
  have hψb : ∀ x, Real.exp (-x ^ 2 / 2) * ‖ψ x‖ ≤ C := fun x => by
    have he : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, he, one_mul]
    exact hC x
  have heq := eq_hermiteSeries hd hψ.continuous hψb hψi hψj
  have hsa : Summable fun k => d k * ((hermiteRealPolynomial k).eval a : ℝ) :=
    Summable.of_norm_bounded (hd.mul_right (Real.exp (a ^ 2 / 2)))
      fun k => norm_hermite_term_le k a
  have hlim := (hsa.hasSum.tendsto_sum_nat).const_mul (Real.exp (-a ^ 2 / 2) : ℂ)
  have hA : ∑' k, d k * (((hermiteRealPolynomial k).eval a : ℝ) : ℂ) = ψ a :=
    (congrFun heq a).symm
  rw [hA] at hlim
  have hφa : (Real.exp (-a ^ 2 / 2) : ℂ) * ψ a = φ a := by
    simp only [ψ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf; simp
  rw [hφa] at hlim
  exact hlim.congr fun N => (integral_hermite_kernel_mul hφ.continuous hR0 hzero a N).symm

end HermiteKernel

end DLMF.AlgebraicAnalytic
