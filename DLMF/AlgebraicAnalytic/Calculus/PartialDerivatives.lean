/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Calculus.Basic
import DLMFMathlib.Analysis.Calculus.TaylorRemainder
import DLMFMathlib.Analysis.Calculus.SecondDerivativeTest
import DLMFMathlib.Analysis.Calculus.Deriv.Prod
import DLMFMathlib.Analysis.Calculus.Deriv.Polar
import Mathlib.Analysis.Calculus.Deriv.Pow
import DLMFMathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import DLMFMathlib.Analysis.Calculus.Deriv.CompCurve

/-!
# Partial derivatives and coordinate systems (DLMF §1.5(i)–(ii))

Partial and Fréchet derivatives, continuity in two variables, chain rules and coordinate systems.

## Main results

* `partialDeriv_eq_fderiv`, `partialDeriv_partialDeriv`: partial derivatives and Fréchet
  derivatives (DLMF 1.5.3).
* `partialDeriv_comm`, `deriv_section_comm`: symmetry of mixed partials (DLMF 1.5.5–1.5.6).
* `hasDerivAt_comp_prod`, `deriv_comp_prod_section`, `hasDerivAt_comp_pi`: chain rules
  (DLMF 1.5.7–1.5.9).
* `exists_implicitFunction`: the implicit function theorem (§1.5(i)).
* `partialDeriv_polar`, `laplacian_polar`, `laplacian_cylindrical`, `laplacian_spherical`:
  coordinates and Laplacians (DLMF 1.5.11–1.5.17).

-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DLMF.AlgebraicAnalytic

/-! ### Partial derivatives and Fréchet derivatives -/

/-- DLMF 1.5.3: at a point of differentiability the partial derivative `∂f/∂xᵢ` (derivative of
the section) is the Fréchet derivative applied to the `i`-th unit vector. -/
@[dlmf 1.5.E3]
theorem hasDerivAt_partialDeriv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (Function.update x i t)) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
  have hu := hasDerivAt_update x i (x i)
  have hf' : DifferentiableAt ℝ f (Function.update x i (x i)) := by
    rwa [Function.update_eq_self]
  have := hf'.hasFDerivAt.comp_hasDerivAt (x i) hu
  simpa [Function.comp_def] using this

/-- DLMF 1.5.3: `∂f/∂xᵢ = Df(x) eᵢ` at a point of differentiability. -/
@[dlmf 1.5.E3]
theorem partialDeriv_eq_fderiv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) :=
  (hasDerivAt_partialDeriv i hf).deriv

/-- If `f` is differentiable near `x`, then near `x` the function `partialDeriv j f` is
`y ↦ Df(y) eⱼ`. -/
theorem partialDeriv_eventuallyEq_fderiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (j : Fin n)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    (fun y => partialDeriv j f y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Pi.single j 1) := by
  filter_upwards [hf] with y hy using partialDeriv_eq_fderiv j hy

/-- Second partial derivatives of a `C²` function are second Fréchet derivatives:
`∂²f/∂xᵢ∂xⱼ = D²f(x) eᵢ eⱼ`. -/
theorem partialDeriv_partialDeriv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (i j : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (fun y => partialDeriv j f y) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x :=
    hd.clm_apply (differentiableAt_const _)
  have hsec : (fun t => partialDeriv j f (Function.update x i t)) =ᶠ[𝓝 (x i)]
      fun t => fderiv ℝ f (Function.update x i t) (Pi.single j 1) := by
    have hc : ContinuousAt (Function.update x i) (x i) :=
      (hasDerivAt_update x i (x i)).continuousAt
    have := (partialDeriv_eventuallyEq_fderiv j hev)
    rw [← Function.update_eq_self i x] at this
    exact hc.eventually this
  -- unfold the outer `partialDeriv i` into a derivative along the coordinate line
  change deriv (fun t => partialDeriv j f (Function.update x i t)) (x i) = _
  rw [hsec.deriv_eq]
  have := (hasDerivAt_partialDeriv (f := fun y => fderiv ℝ f y (Pi.single j 1)) i hg).deriv
  rw [this, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- DLMF 1.5.6 (for `n` variables): for `f` of class `C²` at `x` the mixed partial derivatives
agree, `∂²f/∂xᵢ∂xⱼ = ∂²f/∂xⱼ∂xᵢ`. -/
@[dlmf 1.5.E6]
theorem partialDeriv_comm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (i j : Fin n) (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (fun y => partialDeriv j f y) x =
      partialDeriv j (fun y => partialDeriv i f y) x := by
  rw [partialDeriv_partialDeriv i j hf, partialDeriv_partialDeriv j i hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-! ### §1.5(i) Continuity and partial derivatives in two variables -/

/-- DLMF 1.5.1–1.5.2: `f(x, y)` is continuous at `(a, b)` iff for every `ε > 0` there is
`δ > 0` with `|f(a + α, b + β) - f(a, b)| < ε` whenever `|α|, |β| < δ`. -/
@[dlmf 1.5.E1, dlmf 1.5.E2]
theorem continuousAt_prod_iff_eps_delta {f : ℝ × ℝ → ℝ} {a b : ℝ} :
    ContinuousAt f (a, b) ↔ ∀ ε > 0, ∃ δ > 0, ∀ α β : ℝ, |α| < δ → |β| < δ →
      |f (a + α, b + β) - f (a, b)| < ε := by
  rw [Metric.continuousAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun α β hα hβ => ?_⟩
    have := h (x := (a + α, b + β)) (by simp [Prod.dist_eq, hα, hβ])
    simpa [Real.dist_eq] using this
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun {q} hq => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
    have := h (q.1 - a) (q.2 - b) hq.1 hq.2
    simpa [Real.dist_eq] using this

/-- DLMF 1.5.3: at a point of differentiability of `f(x, y)` the section `t ↦ f(t, y)` has
derivative `∂f/∂x = Df(x, y)(1, 0)`. -/
@[dlmf 1.5.E3]
theorem hasDerivAt_section_fst {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (t, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  exact hf.hasDerivAt_section_fst

/-- DLMF 1.5.4: at a point of differentiability of `f(x, y)` the section `t ↦ f(x, t)` has
derivative `∂f/∂y = Df(x, y)(0, 1)`. -/
@[dlmf 1.5.E4]
theorem hasDerivAt_section_snd {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 := by
  exact hf.hasDerivAt_section_snd

/-- DLMF 1.5.5–1.5.6: for `f(x, y)` of class `C²` at `p` the mixed partial derivatives agree,
`∂/∂y (∂f/∂x) = ∂/∂x (∂f/∂y)`. -/
@[dlmf 1.5.E5, dlmf 1.5.E6]
theorem deriv_section_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    deriv (fun s => deriv (fun t => f (t, s)) p.1) p.2 =
      deriv (fun t => deriv (fun s => f (t, s)) p.2) p.1 := by
  rw [hf.deriv_deriv_section_snd_fst (a := p.1) (b := p.2),
    hf.deriv_deriv_section_fst_snd (a := p.1) (b := p.2)]
  exact hf.isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0)

/-- DLMF 1.5.7 (chain rule): `d/dt f(x(t), y(t)) = f_x x'(t) + f_y y'(t)`, the partial
derivatives taken at `(x(t), y(t))`. -/
@[dlmf 1.5.E7]
theorem hasDerivAt_comp_prod {f : ℝ × ℝ → ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x t, y t)) (hx : DifferentiableAt ℝ x t)
    (hy : DifferentiableAt ℝ y t) :
    HasDerivAt (fun s => f (x s, y s))
      (deriv (fun u => f (u, y t)) (x t) * deriv x t +
        deriv (fun v => f (x t, v)) (y t) * deriv y t) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt.prodMk hy.hasDerivAt)
  rw [(hasDerivAt_section_fst (p := (x t, y t)) hf).deriv,
    (hasDerivAt_section_snd (p := (x t, y t)) hf).deriv]
  have : (deriv x t, deriv y t) =
      deriv x t • ((1 : ℝ), (0 : ℝ)) + deriv y t • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h.congr_deriv (by ring)

/-- DLMF 1.5.8 (chain rule): `∂/∂u f(x(u, v), y(u, v)) = f_x ∂x/∂u + f_y ∂y/∂u`. -/
@[dlmf 1.5.E8]
theorem deriv_comp_prod_section {f : ℝ × ℝ → ℝ} {x y : ℝ × ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f (x (u, v), y (u, v)))
    (hx : DifferentiableAt ℝ (fun u => x (u, v)) u)
    (hy : DifferentiableAt ℝ (fun u => y (u, v)) u) :
    deriv (fun u => f (x (u, v), y (u, v))) u =
      deriv (fun s => f (s, y (u, v))) (x (u, v)) * deriv (fun u => x (u, v)) u +
        deriv (fun s => f (x (u, v), s)) (y (u, v)) * deriv (fun u => y (u, v)) u :=
  (hasDerivAt_comp_prod (x := fun u => x (u, v)) (y := fun u => y (u, v)) hf hx hy).deriv

/-- DLMF 1.5.9 (chain rule in `n` variables, stated for paths): for `f` differentiable at
`c(t)`, `d/dt f(c(t)) = ∑ᵢ ∂f/∂xᵢ (c(t)) cᵢ'(t)`; for `n = 3` and `c(v) = (x, y, z)(u, v)` this
is 1.5.9. -/
@[dlmf 1.5.E9]
theorem hasDerivAt_comp_pi {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (c t)) (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun s => f (c s))
      (∑ i, partialDeriv i f (c t) * deriv (fun s => c s i) t) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have hsum : deriv c t = ∑ i, deriv (fun s => c s i) t • (Pi.single i 1 : Fin n → ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact ((hasDerivAt_pi.mp hc.hasDerivAt) j).deriv.symm
  rw [hsum, map_sum] at h
  refine h.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, smul_eq_mul, partialDeriv_eq_fderiv i hf, mul_comm]

/-- The partial derivatives of a function on `ℝ × ℝ` differentiable at `q` in terms of its
Fréchet derivative. -/
private theorem deriv_partial_fst {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hF : DifferentiableAt ℝ F q) :
    deriv (fun t => F (t, q.2)) q.1 = fderiv ℝ F q (1, 0) := by
  have h : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have := hF.hasFDerivAt.comp_hasDerivAt (x := q.1) (f := fun t : ℝ => (t, q.2)) h
  exact this.deriv

/-- The second partial derivative in terms of the Fréchet derivative. -/
private theorem deriv_partial_snd {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hF : DifferentiableAt ℝ F q) :
    deriv (fun t => F (q.1, t)) q.2 = fderiv ℝ F q (0, 1) := by
  have h : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have := hF.hasFDerivAt.comp_hasDerivAt (x := q.2) (f := fun t : ℝ => (q.1, t)) h
  exact this.deriv

/-- DLMF §1.5(i) (implicit function theorem): if `F(x, y)` is continuously differentiable near
`(a, b)`, `F(a, b) = 0` and `∂F/∂y ≠ 0` at `(a, b)`, then near `(a, b)` the equation `F = 0`
defines a continuously differentiable `y = g(x)` with `F(x, g(x)) = 0`, `g(a) = b` and
`g'(x) = -F_x/F_y` at `(x, g(x))`; every zero of `F` near `(a, b)` lies on the graph of `g`. -/
@[dlmf 1.5.i]
theorem exists_implicitFunction {F : ℝ × ℝ → ℝ} {a b : ℝ} (hF : ContDiffAt ℝ 1 F (a, b))
    (h0 : F (a, b) = 0) (hy : deriv (fun t => F (a, t)) b ≠ 0) :
    ∃ g : ℝ → ℝ, g a = b ∧ ContDiffAt ℝ 1 g a ∧ (∀ᶠ x in 𝓝 a, F (x, g x) = 0) ∧
      (∀ᶠ x in 𝓝 a, HasDerivAt g
        (-(deriv (fun t => F (t, g x)) x) / deriv (fun t => F (x, t)) (g x)) x) ∧
      ∀ᶠ q in 𝓝 (a, b), F q = 0 → q.2 = g q.1 := by
  have hdF : DifferentiableAt ℝ F (a, b) := hF.differentiableAt one_ne_zero
  have hc : fderiv ℝ F (a, b) (0, 1) ≠ 0 := by
    rw [← deriv_partial_snd hdF]; exact hy
  have if₂ : (fderiv ℝ F (a, b) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hc), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    simp
  set g := hF.implicitFunction one_ne_zero if₂ with hgdef
  have hga : g a = b := hF.implicitFunction_apply_self one_ne_zero if₂
  have hgc : ContDiffAt ℝ 1 g a := hF.contDiffAt_implicitFunction one_ne_zero if₂
  have hzero : ∀ᶠ x in 𝓝 a, F (x, g x) = 0 := by
    have := hF.eventually_apply_implicitFunction one_ne_zero if₂
    simpa [h0] using this
  have huniq : ∀ᶠ q in 𝓝 (a, b), F q = 0 → q.2 = g q.1 := by
    filter_upwards [hF.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂] with q hq h
    rw [h0] at hq
    exact (hq.1 h).symm
  refine ⟨g, hga, hgc, hzero, ?_, huniq⟩
  -- the derivative formula near `a`
  have hgcont : Tendsto (fun x => (x, g x)) (𝓝 a) (𝓝 (a, b)) := by
    have := (continuousAt_id.prodMk hgc.continuousAt).tendsto
    simpa [hga] using this
  have hFev : ∀ᶠ q in 𝓝 (a, b), ContDiffAt ℝ 1 F q := hF.eventually (by simp)
  have hFy : ∀ᶠ q in 𝓝 (a, b), fderiv ℝ F q (0, 1) ≠ 0 := by
    have hcont : ContinuousAt (fun q => fderiv ℝ F q (0, 1)) (a, b) :=
      ((hF.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
    exact hcont.eventually_ne hc
  filter_upwards [hgc.eventually (by simp), hgcont.eventually hFev, hgcont.eventually hFy,
    hzero.eventually_nhds] with x hgx hFx hFyx hzx
  have hgd : DifferentiableAt ℝ g x := hgx.differentiableAt one_ne_zero
  have hFd : DifferentiableAt ℝ F (x, g x) := hFx.differentiableAt one_ne_zero
  have hpath : HasDerivAt (fun x' => (x', g x')) (1, deriv g x) x :=
    (hasDerivAt_id x).prodMk hgd.hasDerivAt
  have hcomp := hFd.hasFDerivAt.comp_hasDerivAt (x := x) (f := fun x' => (x', g x')) hpath
  have hd0 : deriv (fun x' => F (x', g x')) x = 0 := by
    have hev : (fun x' => F (x', g x')) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hzx
    rw [hev.deriv_eq]
    simp
  have hsplit : fderiv ℝ F (x, g x) (1, deriv g x) =
      fderiv ℝ F (x, g x) (1, 0) + deriv g x * fderiv ℝ F (x, g x) (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hcd : deriv (fun x' => F (x', g x')) x = fderiv ℝ F (x, g x) (1, deriv g x) :=
    hcomp.deriv
  rw [hcd, hsplit] at hd0
  have hfx := deriv_partial_fst (q := (x, g x)) hFd
  have hfy := deriv_partial_snd (q := (x, g x)) hFd
  simp only at hfx hfy
  rw [hfx, hfy]
  convert hgd.hasDerivAt using 1
  field_simp
  linarith

/-! ### §1.5(ii) Coordinate systems -/

/-- DLMF 1.5.11–1.5.12: in polar coordinates `x = r cos φ`, `y = r sin φ` (1.5.10), with
`F(r, φ) = f(r cos φ, r sin φ)` and `r ≠ 0`,
`∂f/∂x = cos φ ∂F/∂r - (sin φ / r) ∂F/∂φ` and `∂f/∂y = sin φ ∂F/∂r + (cos φ / r) ∂F/∂φ`. -/
@[dlmf 1.5.E11, dlmf 1.5.E12]
theorem partialDeriv_polar {f : ℝ × ℝ → ℝ} {r φ : ℝ} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f (r * Real.cos φ, r * Real.sin φ)) :
    let F : ℝ × ℝ → ℝ := fun q => f (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    deriv (fun t => f (t, r * Real.sin φ)) (r * Real.cos φ) =
        Real.cos φ * deriv (fun t => F (t, φ)) r -
          Real.sin φ / r * deriv (fun t => F (r, t)) φ ∧
      deriv (fun t => f (r * Real.cos φ, t)) (r * Real.sin φ) =
        Real.sin φ * deriv (fun t => F (t, φ)) r +
          Real.cos φ / r * deriv (fun t => F (r, t)) φ := by
  intro F
  have hr' : deriv (fun t => F (t, φ)) r =
      deriv (fun u => f (u, r * Real.sin φ)) (r * Real.cos φ) * Real.cos φ +
        deriv (fun v => f (r * Real.cos φ, v)) (r * Real.sin φ) * Real.sin φ := by
    have := hasDerivAt_comp_prod (x := fun t => t * Real.cos φ) (y := fun t => t * Real.sin φ)
      (t := r) hf (by fun_prop) (by fun_prop)
    simp only [F]
    rw [this.deriv]
    simp
  have hφ : deriv (fun t => F (r, t)) φ =
      deriv (fun u => f (u, r * Real.sin φ)) (r * Real.cos φ) * (-(r * Real.sin φ)) +
        deriv (fun v => f (r * Real.cos φ, v)) (r * Real.sin φ) * (r * Real.cos φ) := by
    have := hasDerivAt_comp_prod (x := fun t => r * Real.cos t) (y := fun t => r * Real.sin t)
      (t := φ) hf (by fun_prop) (by fun_prop)
    simp only [F]
    rw [this.deriv]
    simp [mul_comm]
  rw [hr', hφ]
  have hcs := Real.sin_sq_add_cos_sq φ
  set A := deriv (fun u => f (u, r * Real.sin φ)) (r * Real.cos φ)
  set B := deriv (fun v => f (r * Real.cos φ, v)) (r * Real.sin φ)
  have e1 : Real.sin φ / r * (A * -(r * Real.sin φ) + B * (r * Real.cos φ)) =
      -A * Real.sin φ ^ 2 + B * Real.sin φ * Real.cos φ := by
    field_simp
  have e2 : Real.cos φ / r * (A * -(r * Real.sin φ) + B * (r * Real.cos φ)) =
      -A * Real.sin φ * Real.cos φ + B * Real.cos φ ^ 2 := by
    field_simp
  constructor
  · rw [e1]
    linear_combination (-A) * hcs
  · rw [e2]
    linear_combination (-B) * hcs

/-- DLMF 1.5.13: the Laplacian in polar coordinates. For `f` of class `C²` at
`(r cos φ, r sin φ)`, `r ≠ 0`, and `F(r, φ) = f(r cos φ, r sin φ)`:
`f_xx + f_yy = F_rr + F_r / r + F_φφ / r²`. -/
@[dlmf 1.5.E13]
theorem laplacian_polar {f : ℝ × ℝ → ℝ} {r φ : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f (r * Real.cos φ, r * Real.sin φ)) :
    let F : ℝ × ℝ → ℝ := fun q => f (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    deriv (fun t => deriv (fun s => f (s, r * Real.sin φ)) t) (r * Real.cos φ) +
        deriv (fun t => deriv (fun s => f (r * Real.cos φ, s)) t) (r * Real.sin φ) =
      deriv (fun t => deriv (fun s => F (s, φ)) t) r +
        deriv (fun t => F (t, φ)) r / r +
        deriv (fun t => deriv (fun s => F (r, s)) t) φ / r ^ 2 := by
  have hf' : ContDiffAt ℝ 2 f
      (r • (Real.cos φ • ((1, 0) : ℝ × ℝ) + Real.sin φ • ((0, 1) : ℝ × ℝ))) := by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] using hf
  have hp := hf'.secondFDeriv_polar (v := ((1, 0) : ℝ × ℝ))
    (w := ((0, 1) : ℝ × ℝ)) hr
  simpa only [hf.deriv_deriv_section_fst, hf.deriv_deriv_section_snd,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    using hp

/-- Updating one coordinate of a vector in `ℝ³`, written as a vector literal. -/
private theorem update_fin_three_zero (v : Fin 3 → ℝ) (t : ℝ) :
    Function.update v 0 t = ![t, v 1, v 2] := by
  funext i
  fin_cases i <;> simp

/-- Updating one coordinate of a vector in `ℝ³`, written as a vector literal. -/
private theorem update_fin_three_one (v : Fin 3 → ℝ) (t : ℝ) :
    Function.update v 1 t = ![v 0, t, v 2] := by
  funext i
  fin_cases i <;> simp

/-- Updating one coordinate of a vector in `ℝ³`, written as a vector literal. -/
private theorem update_fin_three_two (v : Fin 3 → ℝ) (t : ℝ) :
    Function.update v 2 t = ![v 0, v 1, t] := by
  funext i
  fin_cases i <;> simp

/-- DLMF 1.5.15: the Laplacian in cylindrical coordinates (1.5.14). For `f` of class `C²` at
`x = (r cos φ, r sin φ, z)` with `r ≠ 0` and `F = f ∘ cylindricalCoord`:
`∇²f = F_rr + F_r / r + F_φφ / r² + F_zz`. -/
@[dlmf 1.5.E15]
theorem laplacian_cylindrical {f : (Fin 3 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hr : q 0 ≠ 0)
    (hf : ContDiffAt ℝ 2 f (cylindricalCoord q)) :
    laplacian f (cylindricalCoord q) =
      partialDeriv 0 (fun y => partialDeriv 0 (f ∘ cylindricalCoord) y) q +
        partialDeriv 0 (f ∘ cylindricalCoord) q / q 0 +
        partialDeriv 1 (fun y => partialDeriv 1 (f ∘ cylindricalCoord) y) q / q 0 ^ 2 +
        partialDeriv 2 (fun y => partialDeriv 2 (f ∘ cylindricalCoord) y) q := by
  let g : ℝ × ℝ → ℝ := fun p => f ![p.1, p.2, q 2]
  have hg : ContDiffAt ℝ 2 g (q 0 * Real.cos (q 1), q 0 * Real.sin (q 1)) := by
    exact hf.comp (x := (q 0 * Real.cos (q 1), q 0 * Real.sin (q 1))) (by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> dsimp <;> fun_prop)
  have hp := laplacian_polar (f := g) hr hg
  have heq := congrArg (fun y : ℝ => y +
    partialDeriv 2 (fun z => partialDeriv 2 f z) (cylindricalCoord q)) hp
  simpa [g, laplacian, partialDeriv, cylindricalCoord, Function.comp_def,
    Fin.sum_univ_three, update_fin_three_zero, update_fin_three_one,
    update_fin_three_two] using heq

/-- A curve in `ℝ³` given by three differentiable coordinates has the vector of their
derivatives as derivative. -/
private theorem hasDerivAt_vecCons_three {g₀ g₁ g₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt g₀ d₀ t) (h₁ : HasDerivAt g₁ d₁ t) (h₂ : HasDerivAt g₂ d₂ t) :
    HasDerivAt (fun t => ![g₀ t, g₁ t, g₂ t]) ![d₀, d₁, d₂] t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The algebraic core of the spherical Laplacian: for a linear form `L` and a bilinear form
`S` on `ℝ³`, the trace `∑ S eᵢ eᵢ` equals the combination of first and second derivatives
of `L`, `S` along the radial, polar and azimuthal coordinate curves of `sphericalCoord q`
that appears in DLMF 1.5.17. -/
private theorem laplacian_spherical_combination {q : Fin 3 → ℝ} (hρ : q 0 ≠ 0)
    (hθ : Real.sin (q 1) ≠ 0) (L : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (S : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) :
    S (Pi.single 0 1) (Pi.single 0 1) + S (Pi.single 1 1) (Pi.single 1 1) +
        S (Pi.single 2 1) (Pi.single 2 1) =
      (2 * q 0 * L ![Real.sin (q 1) * Real.cos (q 2), Real.sin (q 1) * Real.sin (q 2),
            Real.cos (q 1)] +
          q 0 ^ 2 * S ![Real.sin (q 1) * Real.cos (q 2), Real.sin (q 1) * Real.sin (q 2),
              Real.cos (q 1)]
            ![Real.sin (q 1) * Real.cos (q 2), Real.sin (q 1) * Real.sin (q 2),
              Real.cos (q 1)]) / q 0 ^ 2 +
        (S ![-q 0 * Real.sin (q 1) * Real.sin (q 2), q 0 * Real.sin (q 1) * Real.cos (q 2), 0]
            ![-q 0 * Real.sin (q 1) * Real.sin (q 2),
              q 0 * Real.sin (q 1) * Real.cos (q 2), 0] +
          L ![-q 0 * Real.sin (q 1) * Real.cos (q 2),
            -q 0 * Real.sin (q 1) * Real.sin (q 2), 0]) / (q 0 ^ 2 * Real.sin (q 1) ^ 2) +
        (Real.cos (q 1) * L ![q 0 * Real.cos (q 1) * Real.cos (q 2),
            q 0 * Real.cos (q 1) * Real.sin (q 2), -q 0 * Real.sin (q 1)] +
          Real.sin (q 1) * (S ![q 0 * Real.cos (q 1) * Real.cos (q 2),
                q 0 * Real.cos (q 1) * Real.sin (q 2), -q 0 * Real.sin (q 1)]
              ![q 0 * Real.cos (q 1) * Real.cos (q 2),
                q 0 * Real.cos (q 1) * Real.sin (q 2), -q 0 * Real.sin (q 1)] +
            L ![-q 0 * Real.sin (q 1) * Real.cos (q 2),
              -q 0 * Real.sin (q 1) * Real.sin (q 2), -q 0 * Real.cos (q 1)])) /
          (q 0 ^ 2 * Real.sin (q 1)) := by
  have hv (v : Fin 3 → ℝ) : v =
      v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [hv ![Real.sin (q 1) * Real.cos (q 2),
        Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)],
    hv ![q 0 * Real.cos (q 1) * Real.cos (q 2),
        q 0 * Real.cos (q 1) * Real.sin (q 2), -q 0 * Real.sin (q 1)],
    hv ![-q 0 * Real.sin (q 1) * Real.cos (q 2),
        -q 0 * Real.sin (q 1) * Real.sin (q 2), -q 0 * Real.cos (q 1)],
    hv ![-q 0 * Real.sin (q 1) * Real.sin (q 2),
        q 0 * Real.sin (q 1) * Real.cos (q 2), 0],
    hv ![-q 0 * Real.sin (q 1) * Real.cos (q 2),
        -q 0 * Real.sin (q 1) * Real.sin (q 2), 0]]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcs := Real.cos_sq_add_sin_sq (q 1)
  have hab := Real.cos_sq_add_sin_sq (q 2)
  field_simp [hρ, hθ]
  linear_combination
    (-q 0 * Real.sin (q 1) *
      (L (Pi.single 0 1) * Real.cos (q 2) +
        L (Pi.single 1 1) * Real.sin (q 2) + q 0 * Real.sin (q 1) *
          (Real.cos (q 2) ^ 2 * S (Pi.single 0 1) (Pi.single 0 1) +
            Real.cos (q 2) * Real.sin (q 2) * S (Pi.single 0 1) (Pi.single 1 1) +
            Real.cos (q 2) * Real.sin (q 2) * S (Pi.single 1 1) (Pi.single 0 1) +
            Real.sin (q 2) ^ 2 * S (Pi.single 1 1) (Pi.single 1 1) +
            S (Pi.single 2 1) (Pi.single 2 1)))) * hcs +
      (-q 0 ^ 2 * Real.sin (q 1) ^ 2 *
        (S (Pi.single 0 1) (Pi.single 0 1) + S (Pi.single 1 1) (Pi.single 1 1))) * hab


/-- DLMF 1.5.17: the Laplacian in spherical coordinates (1.5.16). For `f` of class `C²` at
`x = sphericalCoord (ρ, θ, φ)` with `ρ ≠ 0`, `sin θ ≠ 0` and `F = f ∘ sphericalCoord`:
`∇²f = ρ⁻² ∂_ρ(ρ² F_ρ) + (ρ² sin² θ)⁻¹ F_φφ + (ρ² sin θ)⁻¹ ∂_θ(sin θ F_θ)`. -/
@[dlmf 1.5.E17]
theorem laplacian_spherical {f : (Fin 3 → ℝ) → ℝ} {q : Fin 3 → ℝ} (hρ : q 0 ≠ 0)
    (hθ : Real.sin (q 1) ≠ 0) (hf : ContDiffAt ℝ 2 f (sphericalCoord q)) :
    laplacian f (sphericalCoord q) =
      partialDeriv 0 (fun y => y 0 ^ 2 * partialDeriv 0 (f ∘ sphericalCoord) y) q / q 0 ^ 2 +
        partialDeriv 2 (fun y => partialDeriv 2 (f ∘ sphericalCoord) y) q /
          (q 0 ^ 2 * Real.sin (q 1) ^ 2) +
        partialDeriv 1 (fun y => Real.sin (y 1) * partialDeriv 1 (f ∘ sphericalCoord) y) q /
          (q 0 ^ 2 * Real.sin (q 1)) := by
  let R : ℝ → Fin 3 → ℝ := fun t =>
    ![t * Real.sin (q 1) * Real.cos (q 2),
      t * Real.sin (q 1) * Real.sin (q 2), t * Real.cos (q 1)]
  let A : ℝ → Fin 3 → ℝ := fun t =>
    ![q 0 * Real.sin t * Real.cos (q 2),
      q 0 * Real.sin t * Real.sin (q 2), q 0 * Real.cos t]
  let B : ℝ → Fin 3 → ℝ := fun t =>
    ![q 0 * Real.sin (q 1) * Real.cos t,
      q 0 * Real.sin (q 1) * Real.sin t, q 0 * Real.cos (q 1)]
  have hR (t : ℝ) : HasDerivAt R
      ![Real.sin (q 1) * Real.cos (q 2),
        Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)] t := by
    simpa only [R, id_eq, one_mul] using hasDerivAt_vecCons_three
      (((hasDerivAt_id t).mul_const (Real.sin (q 1))).mul_const (Real.cos (q 2)))
      (((hasDerivAt_id t).mul_const (Real.sin (q 1))).mul_const (Real.sin (q 2)))
      ((hasDerivAt_id t).mul_const (Real.cos (q 1)))
  have hRR := hf.deriv_comp_curve (c := R)
    (c' := fun _ => ![Real.sin (q 1) * Real.cos (q 2),
      Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)])
    (c'' := (0 : Fin 3 → ℝ)) (Eventually.of_forall hR) (hasDerivAt_const _ _)
  have hA (t : ℝ) : HasDerivAt A
      ![q 0 * Real.cos t * Real.cos (q 2),
        q 0 * Real.cos t * Real.sin (q 2), -q 0 * Real.sin t] t := by
    simpa only [A, mul_neg, neg_mul] using hasDerivAt_vecCons_three
      (((Real.hasDerivAt_sin t).const_mul (q 0)).mul_const (Real.cos (q 2)))
      (((Real.hasDerivAt_sin t).const_mul (q 0)).mul_const (Real.sin (q 2)))
      ((Real.hasDerivAt_cos t).const_mul (q 0))
  have hAA' : HasDerivAt (fun t : ℝ =>
      ![q 0 * Real.cos t * Real.cos (q 2),
        q 0 * Real.cos t * Real.sin (q 2), -q 0 * Real.sin t])
      ![-q 0 * Real.sin (q 1) * Real.cos (q 2),
        -q 0 * Real.sin (q 1) * Real.sin (q 2), -q 0 * Real.cos (q 1)] (q 1) := by
    simpa only [mul_neg, neg_mul] using hasDerivAt_vecCons_three
      (((Real.hasDerivAt_cos (q 1)).const_mul (q 0)).mul_const (Real.cos (q 2)))
      (((Real.hasDerivAt_cos (q 1)).const_mul (q 0)).mul_const (Real.sin (q 2)))
      ((Real.hasDerivAt_sin (q 1)).const_mul (-q 0))
  have hAA := hf.deriv_comp_curve (c := A) (Eventually.of_forall hA) hAA'
  have hB (t : ℝ) : HasDerivAt B
      ![-q 0 * Real.sin (q 1) * Real.sin t,
        q 0 * Real.sin (q 1) * Real.cos t, 0] t := by
    simpa only [B, mul_neg, neg_mul] using hasDerivAt_vecCons_three
      ((Real.hasDerivAt_cos t).const_mul (q 0 * Real.sin (q 1)))
      ((Real.hasDerivAt_sin t).const_mul (q 0 * Real.sin (q 1)))
      (hasDerivAt_const t (q 0 * Real.cos (q 1)))
  have hBB' : HasDerivAt (fun t : ℝ =>
      ![-q 0 * Real.sin (q 1) * Real.sin t,
        q 0 * Real.sin (q 1) * Real.cos t, 0])
      ![-q 0 * Real.sin (q 1) * Real.cos (q 2),
        -q 0 * Real.sin (q 1) * Real.sin (q 2), 0] (q 2) := by
    simpa only [mul_neg, neg_mul] using hasDerivAt_vecCons_three
      ((Real.hasDerivAt_sin (q 2)).const_mul (-q 0 * Real.sin (q 1)))
      ((Real.hasDerivAt_cos (q 2)).const_mul (q 0 * Real.sin (q 1)))
      (hasDerivAt_const (q 2) (0 : ℝ))
  have hBB := hf.deriv_comp_curve (c := B) (Eventually.of_forall hB) hBB'
  have hFR : ContDiffAt ℝ 2 (fun t => f (R t)) (q 0) := by
    apply (show ContDiffAt ℝ 2 f (R (q 0)) from hf).comp (x := q 0)
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [R] <;> fun_prop
  have hFA : ContDiffAt ℝ 2 (fun t => f (A t)) (q 1) := by
    apply (show ContDiffAt ℝ 2 f (A (q 1)) from hf).comp (x := q 1)
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [A] <;> fun_prop
  have hdR := ((hFR.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hdA := ((hFA.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hW0 : partialDeriv 0 (fun y => y 0 ^ 2 *
      partialDeriv 0 (f ∘ sphericalCoord) y) q =
      2 * q 0 * deriv (fun t => f (R t)) (q 0) +
        q 0 ^ 2 * deriv (deriv fun t => f (R t)) (q 0) := by
    simpa [partialDeriv, update_fin_three_zero, sphericalCoord, R, id_eq] using
      (((hasDerivAt_id (q 0)).fun_pow 2).fun_mul hdR).deriv
  have hW1 : partialDeriv 1 (fun y => Real.sin (y 1) *
      partialDeriv 1 (f ∘ sphericalCoord) y) q =
      Real.cos (q 1) * deriv (fun t => f (A t)) (q 1) +
        Real.sin (q 1) * deriv (deriv fun t => f (A t)) (q 1) := by
    simpa [partialDeriv, update_fin_three_one, sphericalCoord, A] using
      ((Real.hasDerivAt_sin (q 1)).fun_mul hdA).deriv
  have hW2 : partialDeriv 2 (fun y => partialDeriv 2 (f ∘ sphericalCoord) y) q =
      deriv (deriv fun t => f (B t)) (q 2) := by
    simp [partialDeriv, update_fin_three_two, sphericalCoord, B]
  rw [hW0, hW1, hW2, hRR.1, hRR.2, hAA.1, hAA.2, hBB.2]
  simp only [map_zero, add_zero]
  simp only [laplacian, Fin.sum_univ_three, partialDeriv_partialDeriv _ _ hf]
  exact laplacian_spherical_combination hρ hθ _ _

end DLMF.AlgebraicAnalytic
