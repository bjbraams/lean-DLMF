/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polar coordinates and orthogonal covariance of the Laplacian

Andrews, Askey and Roy, *Special Functions*, §§9.4–9.5, pp. 451–454.
The angular Laplacian at a unit vector is the
ordinary ambient Laplacian of the radially constant extension. This avoids
introducing a competing sphere differential-operator definition.
-/

public noncomputable section

open Laplacian Filter
open scoped Topology

namespace InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Second-order chain rule along a curve: the second derivative of `f ∘ c` is
`D²f(c)(c', c') + Df(c)(c'')`. -/
theorem deriv_deriv_comp_of_hasDerivAt {f : E → F} {c c' : ℝ → E} {c'' : E} {t₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f (c t₀)) (hc : ∀ᶠ t in 𝓝 t₀, HasDerivAt c (c' t) t)
    (hc' : HasDerivAt c' c'' t₀) :
    deriv (deriv (f ∘ c)) t₀ =
      iteratedFDeriv ℝ 2 f (c t₀) ![c' t₀, c' t₀] + fderiv ℝ f (c t₀) c'' := by
  have hcont : Tendsto c (𝓝 t₀) (𝓝 (c t₀)) := hc.self_of_nhds.continuousAt.tendsto
  have hfd : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ f (c t) :=
    hcont.eventually ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
  have heq : deriv (f ∘ c) =ᶠ[𝓝 t₀] fun t => fderiv ℝ f (c t) (c' t) := by
    filter_upwards [hc, hfd] with t h1 h2
    exact (h2.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (c t₀)) (c t₀) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h := (hD.comp_hasDerivAt t₀ hc.self_of_nhds).clm_apply hc'
  rw [heq.deriv_eq, show (fun t => fderiv ℝ f (c t) (c' t)) =
    fun y => ((fderiv ℝ f ∘ c) y) (c' y) from rfl, h.deriv, iteratedFDeriv_two_apply]
  simp

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a `C²` function in a direction `v` is the second derivative along
the line through the point in that direction. -/
theorem iteratedFDeriv_two_eq_deriv_deriv_line {g : E → F} {y : E} (v : E)
    (hg : ContDiffAt ℝ 2 g y) :
    iteratedFDeriv ℝ 2 g y ![v, v] = deriv (deriv (fun t : ℝ => g (y + t • v))) 0 := by
  have h := deriv_deriv_comp_of_hasDerivAt (c := fun t : ℝ => y + t • v) (c' := fun _ => v)
    (c'' := 0) (t₀ := 0) (by simpa using hg)
    (Eventually.of_forall fun t => by
      have := ((hasDerivAt_id t).smul_const v).const_add y
      rwa [one_smul] at this)
    (hasDerivAt_const _ _)
  simp only [zero_smul, add_zero, map_zero] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- The composite of a `C²` function with the radial projection onto the sphere of radius `ρ`
is `C²` at a unit vector. -/
theorem contDiffAt_comp_radialProjection {f : E → F} {ρ : ℝ} {e : E} (he : ‖e‖ = 1)
    (hf : ContDiffAt ℝ 2 f (ρ • e)) :
    ContDiffAt ℝ 2 (fun y : E => f (ρ • (‖y‖⁻¹ • y))) e := by
  have hne : e ≠ 0 := by rintro rfl; simp at he
  have hψ : ContDiffAt ℝ 2 (fun y : E => ρ • (‖y‖⁻¹ • y)) e :=
    contDiffAt_const.smul (((contDiffAt_norm ℝ hne).inv (by simp [he])).smul contDiffAt_id)
  have h1 : ρ • (‖e‖⁻¹ • e) = ρ • e := by simp [he]
  exact (h1 ▸ hf).comp e hψ

omit [FiniteDimensional ℝ E] in
/-- The norm of `e + t w` for orthogonal unit vectors. -/
theorem norm_add_smul_of_orthogonal {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (hew : inner ℝ e w = 0) (t : ℝ) : ‖e + t • w‖ = Real.sqrt (1 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_right, hew, norm_smul,
    he, hw]
  simp

omit [FiniteDimensional ℝ E] in
/-- The radial projection is constant along the ray: its second derivative in the radial
direction vanishes. -/
theorem iteratedFDeriv_two_comp_radialProjection_self {f : E → F} {ρ : ℝ} {e : E}
    (he : ‖e‖ = 1) (hf : ContDiffAt ℝ 2 f (ρ • e)) :
    iteratedFDeriv ℝ 2 (fun y : E => f (ρ • (‖y‖⁻¹ • y))) e ![e, e] = 0 := by
  rw [iteratedFDeriv_two_eq_deriv_deriv_line e (contDiffAt_comp_radialProjection he hf)]
  have hconst : (fun t : ℝ => f (ρ • (‖e + t • e‖⁻¹ • (e + t • e)))) =ᶠ[𝓝 0]
      fun _ => f (ρ • e) := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have h1 : e + t • e = (1 + t) • e := by rw [add_smul, one_smul]
    have h2 : (0 : ℝ) < 1 + t := by linarith
    rw [h1, norm_smul, he, Real.norm_eq_abs, abs_of_pos h2, mul_one, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ h2.ne', mul_one]
  rw [hconst.deriv.deriv_eq]
  simp

omit [FiniteDimensional ℝ E] in
/-- Second derivative of the radial projection composite in a tangential unit direction. -/
theorem iteratedFDeriv_two_comp_radialProjection_orthogonal {f : E → F} {ρ : ℝ} {e w : E}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : inner ℝ e w = 0) (hf : ContDiffAt ℝ 2 f (ρ • e)) :
    iteratedFDeriv ℝ 2 (fun y : E => f (ρ • (‖y‖⁻¹ • y))) e ![w, w] =
      ρ ^ 2 • iteratedFDeriv ℝ 2 f (ρ • e) ![w, w] - ρ • fderiv ℝ f (ρ • e) e := by
  rw [iteratedFDeriv_two_eq_deriv_deriv_line w (contDiffAt_comp_radialProjection he hf)]
  set a : ℝ → ℝ := fun t => ρ * (Real.sqrt (1 + t ^ 2))⁻¹
  set a' : ℝ → ℝ := fun t => -(ρ * t / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)))
  have hq : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have ha : ∀ t, HasDerivAt a (a' t) t := fun t => by
    have hs := Real.sqrt_pos.2 (hq t)
    have h1 := ((((hasDerivAt_pow 2 t).const_add 1).sqrt (hq t).ne').inv hs.ne').const_mul ρ
    convert h1 using 1
    have h2 := Real.sq_sqrt (hq t).le
    simp only [a']
    field_simp
    rw [h2]
    ring
  have ha' : HasDerivAt a' (-ρ) 0 := by
    have hD : HasDerivAt (fun t : ℝ => (1 + t ^ 2) * Real.sqrt (1 + t ^ 2))
        ((2 * 0 ^ 1 * 1) * Real.sqrt (1 + 0 ^ 2) + (1 + 0 ^ 2) * ((2 * 0 ^ 1 * 1) /
          (2 * Real.sqrt (1 + 0 ^ 2)))) 0 := by
      have h0 := ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
      convert h0.mul (h0.sqrt (hq 0).ne') using 1
      simp
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul ρ).div hD (by simp)).neg
    convert h1 using 1
    · funext t; simp [a']
    · simp
  have ha0 : a 0 = ρ := by simp [a]
  have ha'0 : a' 0 = 0 := by simp [a']
  have hcomp : (fun t : ℝ => f (ρ • (‖e + t • w‖⁻¹ • (e + t • w)))) =
      f ∘ fun t => a t • (e + t • w) := by
    funext t
    simp only [Function.comp_apply, norm_add_smul_of_orthogonal he hw hew, smul_smul, a]
  have hℓ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => e + t • w) w t := fun t => by
    have := ((hasDerivAt_id t).smul_const w).const_add e
    rwa [one_smul] at this
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => a t • (e + t • w))
      ((fun t => a t • w + a' t • (e + t • w)) t) t :=
    Eventually.of_forall fun t => (ha t).smul (hℓ t)
  have hc' : HasDerivAt (fun t => a t • w + a' t • (e + t • w)) ((-ρ) • e) 0 := by
    convert ((ha 0).smul_const w).add (ha'.smul (hℓ 0)) using 1
    simp [ha'0]
  have hc0 : a 0 • (e + (0 : ℝ) • w) = ρ • e := by simp [ha0]
  have h := deriv_deriv_comp_of_hasDerivAt (by rwa [hc0]) hc hc'
  rw [hcomp, h, hc0]
  have hsmul : ![a 0 • w + a' 0 • (e + (0 : ℝ) • w), a 0 • w + a' 0 • (e + (0 : ℝ) • w)] =
      fun j => ρ • ![w, w] j := by
    ext j; fin_cases j <;> simp [ha0, ha'0]
  rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
  simp [sub_eq_add_neg]

/-- Polar decomposition of the Laplacian at a nonzero point for arbitrary vector-valued
`C²` functions. Andrews–Askey–Roy, *Special Functions*, §9.5, pp. 453–454.
The last term is the sphere Laplacian of the angular
function with radius fixed at `‖x‖`. -/
theorem laplacian_eq_polar {f : E → F} {x : E} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) :
    (Δ f) x =
      iteratedDeriv 2 (fun r : ℝ => f (r • (‖x‖⁻¹ • x))) ‖x‖ +
        (((Module.finrank ℝ E : ℝ) - 1) / ‖x‖) •
          deriv (fun r : ℝ => f (r • (‖x‖⁻¹ • x))) ‖x‖ +
        (‖x‖ ^ 2)⁻¹ •
          (Δ (fun y : E => f (‖x‖ • (‖y‖⁻¹ • y)))) (‖x‖⁻¹ • x) := by
  classical
  set ρ := ‖x‖
  have hρ : 0 < ρ := norm_pos_iff.2 hx
  set e := ρ⁻¹ • x with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
  have hxe : ρ • e = x := by rw [hedef, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hf' : ContDiffAt ℝ 2 f (ρ • e) := by rwa [hxe]
  have hr : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r • e) e r := fun r => by
    have := (hasDerivAt_id r).smul_const e
    rwa [one_smul] at this
  have hrad1 : deriv (fun r : ℝ => f (r • e)) ρ = fderiv ℝ f (ρ • e) e :=
    ((hf'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt ρ (hr ρ)).deriv
  have hrad2 : iteratedDeriv 2 (fun r : ℝ => f (r • e)) ρ =
      iteratedFDeriv ℝ 2 f (ρ • e) ![e, e] := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h := deriv_deriv_comp_of_hasDerivAt (c := fun r : ℝ => r • e) (c' := fun _ => e)
      (c'' := 0) hf' (Eventually.of_forall hr) (hasDerivAt_const _ _)
    rw [map_zero, add_zero] at h
    exact h
  have hon : Orthonormal ℝ ((↑) : ({e} : Set E) → E) := by
    rw [orthonormal_subtype_iff_ite]
    intro v hv w hw
    rw [Set.mem_singleton_iff] at hv hw
    subst hv hw
    simp [he]
  obtain ⟨u, b, hsub, hb⟩ := hon.exists_orthonormalBasis_extension
  have heu : e ∈ u := hsub (Set.mem_singleton e)
  have hortho : ∀ w ∈ u.erase e, inner ℝ e w = 0 ∧ ‖w‖ = 1 := by
    intro w hw
    obtain ⟨hne, hwu⟩ := Finset.mem_erase.1 hw
    have hbo := b.orthonormal
    rw [hb] at hbo
    refine ⟨hbo.2 (i := ⟨e, heu⟩) (j := ⟨w, hwu⟩) ?_, hbo.1 ⟨w, hwu⟩⟩
    intro h
    exact hne (congrArg Subtype.val h).symm
  have hcard : Module.finrank ℝ E = u.card := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_coe]
  have hsum : ∀ (g : E → F) (y : E),
      (Δ g) y = iteratedFDeriv ℝ 2 g y ![e, e] +
        ∑ w ∈ u.erase e, iteratedFDeriv ℝ 2 g y ![w, w] := by
    intro g y
    rw [Finset.add_sum_erase u (fun w => iteratedFDeriv ℝ 2 g y ![w, w]) heu,
      laplacian_eq_iteratedFDeriv_orthonormalBasis g b, hb]
    exact Finset.sum_coe_sort u (fun w => iteratedFDeriv ℝ 2 g y ![w, w])
  rw [hsum f x, hsum _ e, iteratedFDeriv_two_comp_radialProjection_self he hf', zero_add,
    Finset.sum_congr rfl fun w hw => iteratedFDeriv_two_comp_radialProjection_orthogonal he
      (hortho w hw).2 (hortho w hw).1 hf',
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_erase_of_mem heu,
    hrad1, hrad2, hxe, ← hcard]
  have hn : 1 ≤ Module.finrank ℝ E := by
    rw [hcard]; exact Finset.one_le_card.2 ⟨e, heu⟩
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, Nat.cast_sub hn, Nat.cast_one]
  have : (ρ ^ 2)⁻¹ * ((Module.finrank ℝ E : ℝ) - 1) * ρ =
      ((Module.finrank ℝ E : ℝ) - 1) / ρ := by
    field_simp
  rw [this]
  abel

/-- Orthogonal changes of coordinates commute with the Laplacian.
Andrews–Askey–Roy, *Special Functions*, §9.4, pp. 451–453.
The codomain may be any real normed space. -/
theorem laplacian_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E)
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f (U x)) :
    (Δ (fun y => f (U y))) x = (Δ f) (U x) :=
  congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right U f) x

end InnerProductSpace
