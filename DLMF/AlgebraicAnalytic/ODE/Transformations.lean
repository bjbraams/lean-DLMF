/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Changes of variables and products of solutions (DLMF §§1.13(iv)–1.13(v))

Transformations of `w'' + f(z) w' + g(z) w = 0` on an open set `D ⊆ ℂ`
(`IsLinearODE2SolutionOn f g 0 w D`), the Schwarzian derivative and products of solutions.

## Main results

* `isLinearODE2SolutionOn_inv`: the inversion `ξ = 1/z` (DLMF 1.13.11–1.13.12).
* `isLinearODE2SolutionOn_elim_first`: elimination of the first derivative by a change of the
  dependent variable (DLMF 1.13.13–1.13.15).
* `hasDerivAt_deriv_comp_eta`, `isLinearODE2SolutionOn_comp_eta_iff`: change of the independent
  variable (DLMF 1.13.16–1.13.17).
* `liouville_transformation`: the Liouville transformation (DLMF 1.13.18–1.13.19).
* `schwarzian_eq_sqrt`, `schwarzian_comp`, `schwarzian_inverse`: the square-root form of the
  Schwarzian derivative, Cayley's identity and the inversion formula (DLMF 1.13.20–1.13.22).
* `product_solution_ode3`, `product_solution_IJ`: the third-order equation for products of
  solutions and the mixed-potential identity (DLMF 1.13.23–1.13.25).

## Implementation notes

The integrals `∫ f dz` of DLMF are primitives `F` of `f` on `D` (hypotheses
`HasDerivAt F (f z) z`), so the statements are branch-free. The Liouville transformation is
stated in the variable `z` with a chosen square root `σ` of `ζ'`.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DLMF.AlgebraicAnalytic

variable {f g : ℂ → ℂ} {D : Set ℂ}

/-! ## The point at infinity (1.13.11–1.13.12) -/

/-- DLMF 1.13.11–1.13.12: if `w` solves 1.13.1 on the open set `D` with `0 ∉ D`, then
`W(ξ) = w(1/ξ)` solves `W'' + F(ξ) W' + G(ξ) W = 0` with `F(ξ) = 2/ξ - ξ⁻² f(1/ξ)`,
`G(ξ) = ξ⁻⁴ g(1/ξ)`, on `{ξ : 1/ξ ∈ D}`. -/
@[dlmf 1.13.E11, dlmf 1.13.E12]
theorem isLinearODE2SolutionOn_inv (hD : IsOpen D) (h0 : (0 : ℂ) ∉ D) {w : ℂ → ℂ}
    (hw : IsLinearODE2SolutionOn f g 0 w D) :
    IsLinearODE2SolutionOn (fun ξ => 2 / ξ - f ξ⁻¹ / ξ ^ 2) (fun ξ => g ξ⁻¹ / ξ ^ 4) 0
      (fun ξ => w ξ⁻¹) ((fun ξ => ξ⁻¹) ⁻¹' D) := by
  have hne : ∀ ξ ∈ (fun ξ : ℂ => ξ⁻¹) ⁻¹' D, ξ ≠ 0 := by
    rintro ξ hξ rfl
    exact h0 (by simpa using hξ)
  have hW : ∀ ξ ∈ (fun ξ : ℂ => ξ⁻¹) ⁻¹' D,
      HasDerivAt (fun ξ => w ξ⁻¹) (deriv w ξ⁻¹ * -(ξ ^ 2)⁻¹) ξ := fun ξ hξ =>
    (hw _ hξ).1.hasDerivAt.comp ξ (hasDerivAt_inv (hne ξ hξ))
  intro ξ hξ
  have hξ0 := hne ξ hξ
  have hnhds : (fun ξ : ℂ => ξ⁻¹) ⁻¹' D ∈ 𝓝 ξ :=
    (continuousAt_inv₀ hξ0).preimage_mem_nhds (hD.mem_nhds hξ)
  have hev : deriv (fun ξ => w ξ⁻¹) =ᶠ[𝓝 ξ] fun η => deriv w η⁻¹ * -(η ^ 2)⁻¹ := by
    filter_upwards [hnhds] with η hη
    exact (hW η hη).deriv
  have hd2 : HasDerivAt (fun η => -(η ^ 2)⁻¹) (-(-(↑2 * ξ ^ (2 - 1) * 1) / (ξ ^ 2) ^ 2)) ξ :=
    (((hasDerivAt_id ξ).pow 2).inv (pow_ne_zero 2 hξ0)).neg
  refine ⟨(hW ξ hξ).differentiableAt, ?_⟩
  refine ((((hw _ hξ).2.comp ξ (hasDerivAt_inv hξ0)).mul hd2).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [(hW ξ hξ).deriv]
  simp only [Pi.zero_apply, Function.comp_apply]
  field_simp
  ring

/-! ## Elimination of the first derivative (1.13.13–1.13.17) -/

/-- Elimination of the first derivative from a complex second-order equation.
Stronger than DLMF, which assumes regularity of `f`: on the open domain a holomorphic
primitive `F` with derivative `f` already implies that `f` is holomorphic. -/
@[dlmf 1.13.E13 "stronger than DLMF: derivative regularity follows from the primitive",
  dlmf 1.13.E14 "stronger than DLMF: derivative regularity follows from the primitive",
  dlmf 1.13.E15 "stronger than DLMF: derivative regularity follows from the primitive"]
theorem isLinearODE2SolutionOn_elim_first' (hD : IsOpen D) {F : ℂ → ℂ}
    (hF : ∀ z ∈ D, HasDerivAt F (f z) z) {w : ℂ → ℂ}
    (hw : IsLinearODE2SolutionOn f g 0 w D) :
    IsLinearODE2SolutionOn 0 (fun z => -(f z ^ 2 / 4 + deriv f z / 2 - g z)) 0
      (fun z => w z * Complex.exp (F z / 2)) D := by
  have hFdiff : DifferentiableOn ℂ F D :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hf : DifferentiableOn ℂ f D :=
    (differentiableOn_congr (fun z hz => (hF z hz).deriv)).mp (hFdiff.deriv hD)
  have he : ∀ z ∈ D, HasDerivAt (fun y => Complex.exp (F y / 2))
      (Complex.exp (F z / 2) * (f z / 2)) z := fun z hz => ((hF z hz).div_const 2).cexp
  have hW : ∀ z ∈ D, HasDerivAt (fun y => w y * Complex.exp (F y / 2))
      (deriv w z * Complex.exp (F z / 2) + w z * (Complex.exp (F z / 2) * (f z / 2))) z :=
    fun z hz => (hw z hz).1.hasDerivAt.mul (he z hz)
  intro z hz
  have hev : deriv (fun y => w y * Complex.exp (F y / 2)) =ᶠ[𝓝 z]
      fun y => deriv w y * Complex.exp (F y / 2) + w y * (Complex.exp (F y / 2) * (f y / 2)) := by
    filter_upwards [hD.mem_nhds hz] with y hy
    exact (hW y hy).deriv
  have hfd : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  refine ⟨(hW z hz).differentiableAt, ?_⟩
  refine ((((hw z hz).2.mul (he z hz)).add ((hw z hz).1.hasDerivAt.mul
    ((he z hz).mul (hfd.div_const 2)))).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.zero_apply, Pi.mul_apply]
  ring


set_option linter.unusedVariables false in
/-- DLMF 1.13.13–1.13.15: if `w` solves 1.13.1 on the open set `D` and `F` is a primitive of `f`
on `D` (`∫ f dz`), then `W = w e^{F/2}` (so `w = W exp(-½∫ f dz)`) solves `W'' - H W = 0` with
`H = ¼ f² + ½ f' - g`. -/
@[dlmf 1.13.E13, dlmf 1.13.E14, dlmf 1.13.E15]
theorem isLinearODE2SolutionOn_elim_first (hD : IsOpen D) {F : ℂ → ℂ}
    (hF : ∀ z ∈ D, HasDerivAt F (f z) z) (hf : DifferentiableOn ℂ f D) {w : ℂ → ℂ}
    (hw : IsLinearODE2SolutionOn f g 0 w D) :
    IsLinearODE2SolutionOn 0 (fun z => -(f z ^ 2 / 4 + deriv f z / 2 - g z)) 0
      (fun z => w z * Complex.exp (F z / 2)) D := by
  exact isLinearODE2SolutionOn_elim_first' hD hF hw

/-- The first derivative of `v ∘ η` with `η' = e^{-F}`. -/
private lemma hasDerivAt_comp_of_hasDerivAt_exp_neg {F η v : ℂ → ℂ} {z : ℂ}
    (hη : HasDerivAt η (Complex.exp (-F z)) z) (hv : DifferentiableAt ℂ v (η z)) :
    HasDerivAt (v ∘ η) (deriv v (η z) * Complex.exp (-F z)) z :=
  hv.hasDerivAt.comp z hη

/-- DLMF 1.13.16–1.13.17: if `F` is a primitive of `f` on the open set `D` and
`η' = exp(-F)` (1.13.16), then for `w = v ∘ η`
`w'' + f w' + g w = e^{-2F} (d²v/dη² + g e^{2F} v)`. -/
@[dlmf 1.13.E16, dlmf 1.13.E17]
theorem hasDerivAt_deriv_comp_eta (hD : IsOpen D) {F η v : ℂ → ℂ}
    (hF : ∀ z ∈ D, HasDerivAt F (f z) z) (hη : ∀ z ∈ D, HasDerivAt η (Complex.exp (-F z)) z)
    (hv : ∀ z ∈ D, DifferentiableAt ℂ v (η z) ∧ DifferentiableAt ℂ (deriv v) (η z)) {z : ℂ}
    (hz : z ∈ D) :
    DifferentiableAt ℂ (v ∘ η) z ∧
      HasDerivAt (deriv (v ∘ η)) (-f z * deriv (v ∘ η) z - g z * (v ∘ η) z +
        Complex.exp (-2 * F z) * (deriv (deriv v) (η z) + g z * Complex.exp (2 * F z) *
          v (η z))) z := by
  have h1 := hasDerivAt_comp_of_hasDerivAt_exp_neg (hη z hz) (hv z hz).1
  have hev : deriv (v ∘ η) =ᶠ[𝓝 z] fun y => deriv v (η y) * Complex.exp (-F y) := by
    filter_upwards [hD.mem_nhds hz] with y hy
    exact (hasDerivAt_comp_of_hasDerivAt_exp_neg (hη y hy) (hv y hy).1).deriv
  refine ⟨h1.differentiableAt, ?_⟩
  refine ((((hv z hz).2.hasDerivAt.comp z (hη z hz)).mul (hF z hz).neg.cexp).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [h1.deriv]
  have e1 : Complex.exp (-2 * F z) * Complex.exp (2 * F z) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have e2 : Complex.exp (-2 * F z) = Complex.exp (-F z) * Complex.exp (-F z) := by
    rw [← Complex.exp_add]; ring_nf
  simp only [Function.comp_apply]
  linear_combination (-(g z * v (η z))) * e1 -
    deriv (deriv v) (η z) * e2

/-- DLMF 1.13.17: with `η` as in 1.13.16, `w = v ∘ η` solves 1.13.1 on `D` iff
`d²v/dη² + g e^{2∫f} v = 0` at `η(z)` for every `z ∈ D`. -/
@[dlmf 1.13.E17]
theorem isLinearODE2SolutionOn_comp_eta_iff (hD : IsOpen D) {F η v : ℂ → ℂ}
    (hF : ∀ z ∈ D, HasDerivAt F (f z) z) (hη : ∀ z ∈ D, HasDerivAt η (Complex.exp (-F z)) z)
    (hv : ∀ z ∈ D, DifferentiableAt ℂ v (η z) ∧ DifferentiableAt ℂ (deriv v) (η z)) :
    IsLinearODE2SolutionOn f g 0 (v ∘ η) D ↔
      ∀ z ∈ D, deriv (deriv v) (η z) + g z * Complex.exp (2 * F z) * v (η z) = 0 := by
  constructor
  · intro hw z hz
    have h := (hasDerivAt_deriv_comp_eta (g := g) hD hF hη hv hz).2
    have h' := (hw z hz).2
    have := h.unique h'
    simp only [Pi.zero_apply] at this
    have hx : Complex.exp (-2 * F z) * (deriv (deriv v) (η z) +
        g z * Complex.exp (2 * F z) * v (η z)) = 0 := by linear_combination this
    exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)
  · intro h z hz
    obtain ⟨hd, h2⟩ := hasDerivAt_deriv_comp_eta (g := g) hD hF hη hv hz
    refine ⟨hd, h2.congr_deriv ?_⟩
    rw [h z hz, Pi.zero_apply]
    ring

/-! ## Liouville transformation and Schwarzian derivatives (1.13.18–1.13.22) -/

/-- DLMF 1.13.18–1.13.19 (Liouville transformation), stated in the variable `z`: let `W` solve
`W'' = H W` (1.13.14) on the open set `D`, let `ζ` be three times differentiable with `ζ' ≠ 0`,
and let `σ` be a differentiable square root of `ζ'` (`σ² = ζ'`, the branch of `(ζ')^{1/2}`).
Then `U = σ W` satisfies `d²U/dζ² = (ż² H - ½{z, ζ}) U`, where `d/dζ = (1/ζ') d/dz`,
`ż = 1/ζ'` and, by 1.13.22, `-½{z, ζ} = {ζ, z}/(2ζ'²)`. -/
@[dlmf 1.13.E18, dlmf 1.13.E19]
theorem liouville_transformation (hD : IsOpen D) {H W ζ σ : ℂ → ℂ}
    (hW : IsLinearODE2SolutionOn 0 (fun z => -H z) 0 W D) (hζ : ContDiffOn ℂ 3 ζ D)
    (hζ' : ∀ z ∈ D, deriv ζ z ≠ 0) (hσ : ∀ z ∈ D, DifferentiableAt ℂ σ z)
    (hσ2 : ∀ z ∈ D, σ z ^ 2 = deriv ζ z) (z : ℂ) (hz : z ∈ D) :
    deriv (fun y => deriv (fun x => σ x * W x) y / deriv ζ y) z / deriv ζ z =
      (H z / deriv ζ z ^ 2 + schwarzian ζ z / (2 * deriv ζ z ^ 2)) * (σ z * W z) := by
  have hσa : AnalyticOnNhd ℂ σ D :=
    (show DifferentiableOn ℂ σ D from fun y hy => (hσ y hy).differentiableWithinAt).analyticOnNhd hD
  have hσc : ContDiffAt ℂ 2 σ z := (hσa z hz).contDiffAt
  have hζc : ContDiffAt ℂ 3 ζ z := hζ.contDiffAt (hD.mem_nhds hz)
  have hσd := (hσ z hz).hasDerivAt
  have hσ1d := ((hσc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hζ1d := ((hζc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hσ0 : σ z ≠ 0 := by
    intro h
    have he := hσ2 z hz
    simp [h] at he
    exact hζ' z hz he.symm
  have he1 : deriv (deriv ζ) =ᶠ[𝓝 z] fun y => 2 * σ y * deriv σ y := by
    filter_upwards [hD.mem_nhds hz] with y hy
    have he : (σ ^ 2) =ᶠ[𝓝 y] deriv ζ := by
      filter_upwards [hD.mem_nhds hy] with w hw using hσ2 w hw
    rw [← he.deriv_eq, ((hσ y hy).hasDerivAt.pow 2).deriv]
    simp
  have he2 : deriv (deriv (deriv ζ)) z =
      2 * deriv σ z ^ 2 + 2 * σ z * deriv (deriv σ) z := by
    have hd := (hσd.const_mul 2).mul hσ1d
    rw [he1.deriv_eq]
    change deriv ((fun y => 2 * σ y) * deriv σ) z = _
    rw [hd.deriv]
    ring
  have hW1 := (hW z hz).1.hasDerivAt
  have hW2 := (hW z hz).2
  have hprod : deriv (fun x => σ x * W x) =ᶠ[𝓝 z]
      fun y => deriv σ y * W y + σ y * deriv W y := by
    filter_upwards [hD.mem_nhds hz] with y hy
    exact ((hσ y hy).hasDerivAt.mul (hW y hy).1.hasDerivAt).deriv
  have hprod2 := (hσ1d.mul hW1).add (hσd.mul hW2)
  have hprod2' : HasDerivAt (deriv (fun x => σ x * W x))
      (deriv (deriv σ) z * W z + deriv σ z * deriv W z +
        (deriv σ z * deriv W z + σ z * (0 - 0 * deriv W z - -H z * W z))) z := by
    exact hprod2.congr_of_eventuallyEq hprod
  change deriv ((deriv (fun x => σ x * W x)) / deriv ζ) z / deriv ζ z = _
  rw [(hprod2'.div hζ1d (hζ' z hz)).deriv, hprod.eq_of_nhds, he1.eq_of_nhds]
  unfold schwarzian
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [he2, he1.eq_of_nhds, ← hσ2 z hz]
  field_simp
  ring

/-- Differentiate the first-order chain rule under twice continuous differentiability. -/
private lemma hasDerivAt_deriv_comp_of_contDiffAt {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 2 f (g x)) (hg : ContDiffAt ℂ 2 g x) :
    HasDerivAt (deriv (f ∘ g))
      (deriv (deriv f) (g x) * deriv g x ^ 2 + deriv f (g x) * deriv (deriv g) x) x := by
  have hge : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y := by
    filter_upwards [(hg.of_le (m := 1) (by norm_num)).eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hfe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f (g y) := by
    have he := (hf.of_le (m := 1) (by norm_num)).eventually (by simp)
    filter_upwards [hg.continuousAt.tendsto.eventually he] with y hy
    exact hy.differentiableAt (by norm_num)
  have heq : deriv (f ∘ g) =ᶠ[𝓝 x] fun y => deriv f (g y) * deriv g y := by
    filter_upwards [hge, hfe] with y hgy hfy using deriv_comp y hfy hgy
  have hfd := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hgd := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd := (hfd.comp x (hg.differentiableAt (by norm_num)).hasDerivAt).mul hgd
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- The third-order chain rule separates the cubic, mixed and linear terms. -/
private lemma iteratedDeriv_three_comp {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 3 f (g x)) (hg : ContDiffAt ℂ 3 g x) :
    iteratedDeriv 3 (f ∘ g) x =
      iteratedDeriv 3 f (g x) * deriv g x ^ 3 +
      3 * iteratedDeriv 2 f (g x) * deriv g x * iteratedDeriv 2 g x +
      deriv f (g x) * iteratedDeriv 3 g x := by
  have hge := (hg.of_le (m := 2) (by norm_num)).eventually (by simp)
  have hfe := (hf.of_le (m := 2) (by norm_num)).eventually (by simp)
  have heq : deriv (deriv (f ∘ g)) =ᶠ[𝓝 x] fun y =>
      deriv (deriv f) (g y) * deriv g y ^ 2 + deriv f (g y) * deriv (deriv g) y := by
    filter_upwards [hge, hg.continuousAt.tendsto.eventually hfe] with y hgy hfy
    exact (hasDerivAt_deriv_comp_of_contDiffAt hfy hgy).deriv
  have hfd := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hgd := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hf1 : ContDiffAt ℂ 2 (deriv f) (g x) := hf.derivWithin (by norm_num)
  have hg1 : ContDiffAt ℂ 2 (deriv g) x := hg.derivWithin (by norm_num)
  have hf2 := ((hf1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hg2 := ((hg1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hcomp1 := (hf1.differentiableAt (by norm_num)).hasDerivAt.comp x hgd
  have hd := (((hf2.comp x hgd).mul ((hg1.differentiableAt (by norm_num)).hasDerivAt.pow 2)).add
    (hcomp1.mul hg2)).congr_of_eventuallyEq heq
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at ⊢
  rw [hd.deriv]
  simp only [Function.comp_apply, Pi.pow_apply]
  ring
/-- The differentiated square-root constraint implies the rational Schwarzian identity. -/
private lemma schwarzian_sqrt_algebra {A B C P Q R : ℂ} (hA : A ≠ 0) (hP : P ≠ 0)
    (h1 : 2 * A * B * P + A ^ 2 * Q = 0)
    (h2 : (2 * B * B + 2 * A * C) * P + 4 * A * B * Q + A ^ 2 * R = 0) :
    R / P - 3 / 2 * (Q / P) ^ 2 = -2 * A⁻¹ * C := by
  have h1' : 2 * B * P + A * Q = 0 := by
    apply (mul_eq_zero.mp (show A * (2 * B * P + A * Q) = 0 by
      linear_combination h1)).resolve_left hA
  have hpoly : 2 * A * P * R - 3 * A * Q ^ 2 + 4 * C * P ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show A * (2 * A * P * R - 3 * A * Q ^ 2 + 4 * C * P ^ 2) = 0 by
      linear_combination 2 * P * h2 - (2 * B * P + 3 * A * Q) * h1')).resolve_left hA
  field_simp
  linear_combination hpoly


/-- DLMF 1.13.20, first form: `{z, ζ} = -2 ż^{1/2} d²(ż^{-1/2})/dζ²`, with `τ` a branch of
`ż^{-1/2}` near `ζ₀` (`τ² ż = 1`), so that `ż^{1/2} = 1/τ`. -/
@[dlmf 1.13.E20]
theorem schwarzian_eq_sqrt {z τ : ℂ → ℂ} {ζ₀ : ℂ} (hz : ContDiffAt ℂ 3 z ζ₀)
    (hτ : ContDiffAt ℂ 2 τ ζ₀) (hτz : ∀ᶠ ζ in 𝓝 ζ₀, τ ζ ^ 2 * deriv z ζ = 1) :
    schwarzian z ζ₀ = -2 * (τ ζ₀)⁻¹ * iteratedDeriv 2 τ ζ₀ := by
  have hz1 : ContDiffAt ℂ 2 (deriv z) ζ₀ := hz.derivWithin (by norm_num)
  have hz2 : ContDiffAt ℂ 1 (deriv (deriv z)) ζ₀ := hz1.derivWithin (by norm_num)
  have hτ1 : ContDiffAt ℂ 1 (deriv τ) ζ₀ := hτ.derivWithin (by norm_num)
  have hτd := (hτ.differentiableAt (by norm_num)).hasDerivAt
  have hz1d := (hz1.differentiableAt (by norm_num)).hasDerivAt
  have hz2d := (hz2.differentiableAt (by norm_num)).hasDerivAt
  have hτ1d := (hτ1.differentiableAt (by norm_num)).hasDerivAt
  have he0 : (fun y => τ y ^ 2 * deriv z y) =ᶠ[𝓝 ζ₀] fun _ => (1 : ℂ) := hτz
  have h0 := he0.eq_of_nhds
  have hτ0 : τ ζ₀ ≠ 0 := by intro h; simp [h] at h0
  have hz0 : deriv z ζ₀ ≠ 0 := by intro h; simp [h] at h0
  have heq : (fun y => deriv (fun w => τ w ^ 2 * deriv z w) y) =ᶠ[𝓝 ζ₀]
      fun y => 2 * τ y * deriv τ y * deriv z y + τ y ^ 2 * deriv (deriv z) y := by
    have hτe := (hτ.of_le (m := 1) (by norm_num)).eventually (by simp)
    have hze := (hz1.of_le (m := 1) (by norm_num)).eventually (by simp)
    filter_upwards [hτe, hze] with y hty hzy
    have hd := ((hty.differentiableAt (by norm_num)).hasDerivAt.pow 2).mul
      (hzy.differentiableAt (by norm_num)).hasDerivAt
    convert hd.deriv using 1
    simp
  have h1 : 2 * τ ζ₀ * deriv τ ζ₀ * deriv z ζ₀ + τ ζ₀ ^ 2 * deriv (deriv z) ζ₀ = 0 := by
    rw [← heq.eq_of_nhds, he0.deriv_eq, deriv_const]
  have hd := (((hτd.const_mul 2).mul hτ1d).mul hz1d).add ((hτd.pow 2).mul hz2d)
  have h2 : (2 * deriv τ ζ₀ * deriv τ ζ₀ + 2 * τ ζ₀ * deriv (deriv τ) ζ₀) * deriv z ζ₀ +
      4 * τ ζ₀ * deriv τ ζ₀ * deriv (deriv z) ζ₀ + τ ζ₀ ^ 2 * deriv (deriv (deriv z)) ζ₀ = 0 := by
    have he' : deriv (fun y => 2 * τ y * deriv τ y * deriv z y +
        τ y ^ 2 * deriv (deriv z) y) ζ₀ = 0 := by
      rw [← heq.deriv_eq, he0.deriv.deriv_eq]
      simp
    change deriv ((fun y => 2 * τ y) * deriv τ * deriv z + τ ^ 2 * deriv (deriv z)) ζ₀ = 0 at he'
    rw [hd.deriv] at he'
    simp only [Pi.pow_apply] at he'
    norm_num at he'
    linear_combination he'
  unfold schwarzian
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact schwarzian_sqrt_algebra hτ0 hz0 h1 h2

/-- DLMF 1.13.21 (Cayley's identity): for `z = Z(ξ(ζ))`,
`{z, ζ} = (dξ/dζ)² {z, ξ} + {ξ, ζ}`, when `ξ` and `Z` are three times differentiable with
nonvanishing first derivatives. -/
@[dlmf 1.13.E21]
theorem schwarzian_comp {Z ξ : ℂ → ℂ} {ζ : ℂ} (hξ : ContDiffAt ℂ 3 ξ ζ)
    (hZ : ContDiffAt ℂ 3 Z (ξ ζ)) (hξ' : deriv ξ ζ ≠ 0) (hZ' : deriv Z (ξ ζ) ≠ 0) :
    schwarzian (Z ∘ ξ) ζ = deriv ξ ζ ^ 2 * schwarzian Z (ξ ζ) + schwarzian ξ ζ := by
  have h1 := deriv_comp ζ (hZ.differentiableAt (by norm_num)) (hξ.differentiableAt (by norm_num))
  have h2 := (hasDerivAt_deriv_comp_of_contDiffAt
    (hZ.of_le (by norm_num)) (hξ.of_le (by norm_num))).deriv
  have h3 := iteratedDeriv_three_comp hZ hξ
  unfold schwarzian
  rw [h3]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h2, h1]
  field_simp
  ring

/-- The Schwarzian derivative of a function equal to the identity near `ζ₀` vanishes. -/
private lemma schwarzian_of_eventuallyEq_id {u : ℂ → ℂ} {ζ₀ : ℂ} (hu : u =ᶠ[𝓝 ζ₀] id) :
    schwarzian u ζ₀ = 0 := by
  have h3 := hu.iteratedDeriv_eq 3
  have h2 := hu.iteratedDeriv_eq 2
  have h1 := hu.deriv_eq
  simp only [schwarzian, h3, h2, h1, iteratedDeriv_succ, iteratedDeriv_zero, deriv_id',
    deriv_const']
  norm_num

/-- DLMF 1.13.22: if `ζ(z)` is the inverse of `z(ζ)` near `ζ₀` (both three times
differentiable), then `{z, ζ} = -(dz/dζ)² {ζ, z}`. -/
@[dlmf 1.13.E22]
theorem schwarzian_inverse {z ζf : ℂ → ℂ} {ζ₀ : ℂ} (hz : ContDiffAt ℂ 3 z ζ₀)
    (hζf : ContDiffAt ℂ 3 ζf (z ζ₀)) (hinv : ζf ∘ z =ᶠ[𝓝 ζ₀] id) (hz' : deriv z ζ₀ ≠ 0) :
    schwarzian z ζ₀ = -(deriv z ζ₀ ^ 2 * schwarzian ζf (z ζ₀)) := by
  have hd : deriv ζf (z ζ₀) * deriv z ζ₀ = 1 := by
    rw [← deriv_comp ζ₀ (hζf.differentiableAt (by norm_num)) (hz.differentiableAt
      (by norm_num)), hinv.deriv_eq, deriv_id]
  have hζf' : deriv ζf (z ζ₀) ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have := schwarzian_comp hz hζf hz' hζf'
  rw [schwarzian_of_eventuallyEq_id hinv] at this
  linear_combination -this

/-! ## Products of solutions (§1.13(v)) -/

/-- DLMF 1.13.23: the product `w = w₁ w₂` of two solutions of 1.13.1 on the open set `D`
(with `f`, `g` analytic in `D`) satisfies
`w''' + 3f w'' + (2f² + f' + 4g) w' + (4fg + 2g') w = 0`. -/
@[dlmf 1.13.E23]
theorem product_solution_ode3 (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hg : DifferentiableOn ℂ g D) {w₁ w₂ : ℂ → ℂ} (h₁ : IsLinearODE2SolutionOn f g 0 w₁ D)
    (h₂ : IsLinearODE2SolutionOn f g 0 w₂ D) {z : ℂ} (hz : z ∈ D) :
    iteratedDeriv 3 (fun y => w₁ y * w₂ y) z + 3 * f z * iteratedDeriv 2 (fun y => w₁ y * w₂ y) z +
        (2 * f z ^ 2 + deriv f z + 4 * g z) * deriv (fun y => w₁ y * w₂ y) z +
        (4 * f z * g z + 2 * deriv g z) * (w₁ z * w₂ z) = 0 := by
  set E1 : ℂ → ℂ := fun y => deriv w₁ y * w₂ y + w₁ y * deriv w₂ y
  set E2 : ℂ → ℂ := fun y => (-f y * deriv w₁ y - g y * w₁ y) * w₂ y +
    2 * (deriv w₁ y * deriv w₂ y) + w₁ y * (-f y * deriv w₂ y - g y * w₂ y)
  have hP1 : ∀ y ∈ D, HasDerivAt (fun y => w₁ y * w₂ y) (E1 y) y := fun y hy =>
    (h₁ y hy).1.hasDerivAt.mul (h₂ y hy).1.hasDerivAt
  have hP2 : ∀ y ∈ D, HasDerivAt E1 (E2 y) y := by
    intro y hy
    refine (((h₁ y hy).2.mul (h₂ y hy).1.hasDerivAt).add
      ((h₁ y hy).1.hasDerivAt.mul (h₂ y hy).2)).congr_deriv ?_
    simp only [E2, Pi.zero_apply]
    ring
  have hfd : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have hgd : HasDerivAt g (deriv g z) z := (hg.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have a1 := (h₁ z hz).1.hasDerivAt
  have a2 := (h₂ z hz).1.hasDerivAt
  have b1 := (h₁ z hz).2
  have b2 := (h₂ z hz).2
  have hP3 : HasDerivAt E2 _ z :=
    ((((hfd.neg.mul b1).sub (hgd.mul a1)).mul a2).add ((b1.mul b2).const_mul 2)).add
      (a1.mul ((hfd.neg.mul b2).sub (hgd.mul a2)))
  have hev1 : deriv (fun y => w₁ y * w₂ y) =ᶠ[𝓝 z] E1 := by
    filter_upwards [hD.mem_nhds hz] with y hy
    exact (hP1 y hy).deriv
  have hev2 : deriv (deriv (fun y => w₁ y * w₂ y)) =ᶠ[𝓝 z] E2 := by
    filter_upwards [hD.mem_nhds hz] with y hy
    have hev1y : deriv (fun y => w₁ y * w₂ y) =ᶠ[𝓝 y] E1 := by
      filter_upwards [hD.mem_nhds hy] with x hx
      exact (hP1 x hx).deriv
    rw [hev1y.deriv_eq, (hP2 y hy).deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hev2.deriv_eq, hev2.eq_of_nhds, hev1.eq_of_nhds, hP3.deriv]
  simp only [E1, E2, Pi.zero_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
  ring

/-- Differentiating a reduced second-order equation gives the third derivative of its solution. -/
private lemma iteratedDeriv_three_solution {p u : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hp : DifferentiableOn ℂ p D) (hu : IsLinearODE2SolutionOn 0 p 0 u D)
    {z : ℂ} (hz : z ∈ D) :
    iteratedDeriv 3 u z = -deriv p z * u z - p z * deriv u z := by
  have he : deriv (deriv u) =ᶠ[𝓝 z] fun y => -p y * u y := by
    filter_upwards [hD.mem_nhds hz] with y hy
    simpa using (hu y hy).2.deriv
  have hd := ((hp.differentiableAt (hD.mem_nhds hz)).hasDerivAt.neg.mul (hu z hz).1.hasDerivAt)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [he.deriv_eq]
  change deriv (-p * u) z = _
  rw [hd.deriv]
  simp only [Pi.neg_apply]
  ring

/-- The numerator in the product equation factors as the potential difference times a Wronskian. -/
private lemma product_ode_numerator {D : Set ℂ} (hD : IsOpen D) {I J U V : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I D) (hJ : DifferentiableOn ℂ J D)
    (hU : IsLinearODE2SolutionOn 0 I 0 U D) (hV : IsLinearODE2SolutionOn 0 J 0 V D)
        {z : ℂ} (hz : z ∈ D) :
    iteratedDeriv 3 (fun x => U x * V x) z +
      2 * (I z + J z) * deriv (fun x => U x * V x) z +
      (deriv I z + deriv J z) * (U z * V z) =
      (I z - J z) * (deriv U z * V z - U z * deriv V z) := by
  have hUd : DifferentiableOn ℂ U D := fun y hy => (hU y hy).1.differentiableWithinAt
  have hVd : DifferentiableOn ℂ V D := fun y hy => (hV y hy).1.differentiableWithinAt
  have hUc : ContDiffAt ℂ 3 U z := (hUd.analyticOnNhd hD z hz).contDiffAt
  have hVc : ContDiffAt ℂ 3 V z := (hVd.analyticOnNhd hD z hz).contDiffAt
  have he := iteratedDeriv_fun_mul hUc hVc
  simp only [Finset.sum_range_succ] at he
  norm_num only [Nat.choose, Nat.choose_zero_right, Nat.choose_self, Nat.cast_ofNat,
    Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_zero, iteratedDeriv_zero,
    zero_add, one_mul] at he
  rw [he, iteratedDeriv_three_solution hD hI hU hz,
    iteratedDeriv_three_solution hD hJ hV hz,
    show deriv (fun x => U x * V x) z = deriv U z * V z + U z * deriv V z from
      (hU z hz).1.hasDerivAt.mul (hV z hz).1.hasDerivAt |>.deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [(hU z hz).2.deriv, (hV z hz).2.deriv]
  simp only [Pi.zero_apply, zero_mul, zero_sub]
  ring


/-- DLMF 1.13.24–1.13.25: if `U'' + I U = 0` and `V'' + J V = 0` on the open set `D` (with `I`,
`J` analytic in `D` and `I ≠ J` there), then `W = U V` satisfies
`d/dz ((W''' + 2(I + J) W' + (I' + J') W)/(I - J)) = -(I - J) W`. -/
@[dlmf 1.13.E24, dlmf 1.13.E25]
theorem product_solution_IJ (hD : IsOpen D) {I J U V : ℂ → ℂ} (hI : DifferentiableOn ℂ I D)
    (hJ : DifferentiableOn ℂ J D) (hIJ : ∀ z ∈ D, I z ≠ J z) (hU : IsLinearODE2SolutionOn 0 I 0 U D)
    (hV : IsLinearODE2SolutionOn 0 J 0 V D) {z : ℂ} (hz : z ∈ D) :
    deriv (fun y => (iteratedDeriv 3 (fun x => U x * V x) y +
        2 * (I y + J y) * deriv (fun x => U x * V x) y +
        (deriv I y + deriv J y) * (U y * V y)) / (I y - J y)) z =
      -(I z - J z) * (U z * V z) := by
  have he : (fun y => (iteratedDeriv 3 (fun x => U x * V x) y +
      2 * (I y + J y) * deriv (fun x => U x * V x) y +
      (deriv I y + deriv J y) * (U y * V y)) / (I y - J y)) =ᶠ[𝓝 z]
      fun y => deriv U y * V y - U y * deriv V y := by
    filter_upwards [hD.mem_nhds hz] with y hy
    rw [product_ode_numerator hD hI hJ hU hV hy,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hIJ y hy))]
  have hd := ((hU z hz).2.mul (hV z hz).1.hasDerivAt).sub
    ((hU z hz).1.hasDerivAt.mul (hV z hz).2)
  rw [he.deriv_eq]
  change deriv (deriv U * V - U * deriv V) z = _
  rw [hd.deriv]
  simp only [Pi.zero_apply, zero_mul, zero_sub]
  ring

end DLMF.AlgebraicAnalytic
