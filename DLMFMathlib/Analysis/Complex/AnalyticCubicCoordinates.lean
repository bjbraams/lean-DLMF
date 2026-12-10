/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import DLMFMathlib.Analysis.Analytic.PartialDerivatives
import DLMFMathlib.Analysis.Complex.ClosedDiskAlgebra
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Algebra
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LocalNormalForm
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Analytic coordinates for a coalescing saddle pair

Olver, *Asymptotics and Special Functions*, Chapter 9, §11, pp. 351–352. A cubic critical
point `p 0` at `0` (vanishing first and second derivatives, nonzero third derivative) is
reduced analytically with its parameter `a` to `w^3/3 - ζ(a) w + c(a)`; the theorem is local
and asserts no global contour deformation.

The forward cubic reduction follows TauCeti's Chester–Friedman–Ursell theorem.
The paired implicit function then gives the inverse coordinate and its derivative.

## Main results

* `Complex.exists_analytic_cubic_saddle_coordinates`: the parameter-dependent cubic normal
  form.
* `Complex.cubic_saddle_values`: the mean and difference of the two saddle values.
* `Complex.analyticAt_cubic_transformed_amplitude`: a transformed amplitude is analytic.
-/

public noncomputable section

open Set Filter Metric Topology

namespace Complex

open TauCeti

/-! ### Disc-algebra inverse function construction -/

section ClosedDiskOperator

/-- Linearization `(δu, (δζ, δη)) ↦ z ^ 2 * δu - δζ * z + δη` of the cubic normal-form operator at
`(ClosedDiskAlgebra.coordinate 0 R, (0, 0))`. -/
private noncomputable def cubicLinearization (R : ℝ) :
    (closedDiskAlgebra 0 R × (ℂ × ℂ)) →L[ℂ] closedDiskAlgebra 0 R :=
  (ContinuousLinearMap.mul ℂ (closedDiskAlgebra 0 R)
    (ClosedDiskAlgebra.coordinate 0 R ^ 2)).comp (.fst ℂ _ _) -
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (ClosedDiskAlgebra.coordinate 0 R)).comp
      (.snd ℂ _ _) +
    (algebraMapCLM ℂ (closedDiskAlgebra 0 R)).comp
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ _ _))

private theorem cubicLinearization_apply (R : ℝ) (x : closedDiskAlgebra 0 R × (ℂ × ℂ))
    (z : closedBall (0 : ℂ) R) :
    (cubicLinearization R x : C(closedBall (0 : ℂ) R, ℂ)) z =
      z.val ^ 2 * (x.1 : C(closedBall (0 : ℂ) R, ℂ)) z - x.2.1 * z.val + x.2.2 := by
  simp [cubicLinearization]

private theorem cubicLinearization_eq (R : ℝ) (δu : closedDiskAlgebra 0 R) (δζ δη : ℂ) :
    cubicLinearization R (δu, δζ, δη) =
      (ClosedDiskAlgebra.coordinate 0 R - algebraMap ℂ (closedDiskAlgebra 0 R) 0) *
        ((ClosedDiskAlgebra.coordinate 0 R - algebraMap ℂ (closedDiskAlgebra 0 R) 0) * δu +
          algebraMap ℂ (closedDiskAlgebra 0 R) (-δζ)) +
        algebraMap ℂ (closedDiskAlgebra 0 R) δη := by
  simp [cubicLinearization, Algebra.smul_def]
  ring

private theorem ker_cubicLinearization {R : ℝ} (hR : 0 < R) :
    LinearMap.ker (cubicLinearization R :
      (closedDiskAlgebra 0 R × (ℂ × ℂ)) →ₗ[ℂ] closedDiskAlgebra 0 R) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  rintro ⟨δu, δζ, δη⟩ hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have h_eq1 : (ClosedDiskAlgebra.coordinate 0 R - algebraMap ℂ (closedDiskAlgebra 0 R) 0) *
      ((ClosedDiskAlgebra.coordinate 0 R - algebraMap ℂ (closedDiskAlgebra 0 R) 0) * δu +
        algebraMap ℂ (closedDiskAlgebra 0 R) (-δζ)) +
      algebraMap ℂ (closedDiskAlgebra 0 R) δη = 0 := by
    rw [← cubicLinearization_eq, ← hx]
    rfl
  obtain ⟨hq₁, hη⟩ := (ClosedDiskAlgebra.coordinate_sub_algebraMap_mul_add_eq_iff h0).1 h_eq1
  simp only [map_zero, ClosedDiskAlgebra.extend_zero, Pi.zero_apply] at hq₁ hη
  obtain ⟨hδu, hζ⟩ := (ClosedDiskAlgebra.coordinate_sub_algebraMap_mul_add_eq_iff h0).1 hq₁
  simp only [map_zero, ClosedDiskAlgebra.extend_zero, Pi.zero_apply, neg_eq_zero] at hδu hζ
  simp [hδu, hζ, hη]

private noncomputable def cubicLinearizationEquiv {R : ℝ} (hR : 0 < R) :
    (closedDiskAlgebra 0 R × (ℂ × ℂ)) ≃L[ℂ] closedDiskAlgebra 0 R :=
  ContinuousLinearEquiv.ofBijective (cubicLinearization R) (ker_cubicLinearization hR) <| by
    rw [LinearMap.range_eq_top]
    intro u
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    let u₁ : closedDiskAlgebra 0 R := ClosedDiskAlgebra.dslope h0 u
    let u₂ : closedDiskAlgebra 0 R := ClosedDiskAlgebra.dslope h0 u₁
    refine ⟨(u₂, (-ClosedDiskAlgebra.extend u₁ 0, ClosedDiskAlgebra.extend u 0)), ?_⟩
    rw [ContinuousLinearMap.coe_coe, cubicLinearization_eq, neg_neg,
      ClosedDiskAlgebra.coordinate_sub_algebraMap_mul_dslope_add h0 u₁,
      ClosedDiskAlgebra.coordinate_sub_algebraMap_mul_dslope_add h0 u]

/-- The nonlinear cubic normal-form operator `(u, (ζ, η)) ↦ u ^ 3 / 3 - ζ u + η` on
`closedDiskAlgebra 0 R`. -/
private noncomputable def cubicNormalFormMap (R : ℝ) (x : closedDiskAlgebra 0 R × (ℂ × ℂ)) :
    closedDiskAlgebra 0 R :=
  (3⁻¹ : ℂ) • x.1 ^ 3 - x.2.1 • x.1 + algebraMapCLM ℂ (closedDiskAlgebra 0 R) x.2.2

private theorem cubicNormalFormMap_apply_coe (R : ℝ) (x : closedDiskAlgebra 0 R × (ℂ × ℂ))
    (z : closedBall (0 : ℂ) R) :
    (cubicNormalFormMap R x : C(closedBall (0 : ℂ) R, ℂ)) z =
      ((x.1 : C(closedBall (0 : ℂ) R, ℂ)) z) ^ 3 / 3 -
        x.2.1 * (x.1 : C(closedBall (0 : ℂ) R, ℂ)) z + x.2.2 := by
  simp [cubicNormalFormMap, div_eq_inv_mul]

private theorem analyticAt_cubicNormalFormMap (R : ℝ) (x : closedDiskAlgebra 0 R × (ℂ × ℂ)) :
    AnalyticAt ℂ (cubicNormalFormMap R) x := by
  have hu : AnalyticAt ℂ (fun y : closedDiskAlgebra 0 R × (ℂ × ℂ) => y.1) x :=
    (ContinuousLinearMap.fst ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)).analyticAt x
  have hζ : AnalyticAt ℂ (fun y : closedDiskAlgebra 0 R × (ℂ × ℂ) => y.2.1) x :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ))).analyticAt x
  have hη : AnalyticAt ℂ (fun y : closedDiskAlgebra 0 R × (ℂ × ℂ) =>
      algebraMapCLM ℂ (closedDiskAlgebra 0 R) y.2.2) x :=
    ((algebraMapCLM ℂ (closedDiskAlgebra 0 R)).comp
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)))).analyticAt x
  exact (((hu.pow 3).const_smul (c := (3⁻¹ : ℂ))).sub (hζ.smul hu)).add hη

private theorem hasFDerivAt_cubicNormalFormMap (R : ℝ) :
    HasFDerivAt (cubicNormalFormMap R) (cubicLinearization R)
      (ClosedDiskAlgebra.coordinate 0 R, (0, 0)) := by
  set x₀ : closedDiskAlgebra 0 R × (ℂ × ℂ) := (ClosedDiskAlgebra.coordinate 0 R, (0, 0))
  have hu : HasFDerivAt (fun x : closedDiskAlgebra 0 R × (ℂ × ℂ) => x.1)
      (.fst ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)) x₀ :=
    (ContinuousLinearMap.fst ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)).hasFDerivAt
  have hu3 := (hu.pow 3).const_smul (3⁻¹ : ℂ)
  have hζ : HasFDerivAt (fun x : closedDiskAlgebra 0 R × (ℂ × ℂ) => x.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ))) x₀ :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ))).hasFDerivAt
  have hη : HasFDerivAt (fun x : closedDiskAlgebra 0 R × (ℂ × ℂ) =>
      algebraMapCLM ℂ (closedDiskAlgebra 0 R) x.2.2)
      ((algebraMapCLM ℂ (closedDiskAlgebra 0 R)).comp
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)))) x₀ :=
    ((algebraMapCLM ℂ (closedDiskAlgebra 0 R)).comp
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)))).hasFDerivAt
  refine ((hu3.sub (hζ.smul hu)).add hη).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δu, δζ, δη⟩
  apply Subtype.ext
  ext z
  simp [cubicLinearization_apply, x₀, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Choose radii `δ, R > 0` so that `F` is jointly analytic on `ball 0 δ ×ˢ closedBall 0 R` and
`F(0, s) = s ^ 3 / 3` on `closedBall 0 R`. -/
private theorem exists_analyticAt_ball_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : E × ℂ → ℂ} (hF : AnalyticAt ℂ F (0, 0))
    (hF0 : ∀ᶠ s in 𝓝 (0 : ℂ), F (0, s) = s ^ 3 / 3) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      (∀ β ∈ ball (0 : E) δ, ∀ s ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ F (β, s)) ∧
      ∀ s ∈ closedBall (0 : ℂ) R, F (0, s) = s ^ 3 / 3 := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 ((isOpen_analyticAt ℂ F).mem_nhds hF)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hF0
  set R : ℝ := min r₁ r₂ / 2
  have hR : 0 < R := half_pos (lt_min hr₁ hr₂)
  have hR_lt_r₁ : R < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hR_lt_r₂ : R < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  refine ⟨R, R, hR, hR, fun β hβ s hs => hball₁ ?_, fun s hs => hball₂ ?_⟩
  · rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.1 hβ).trans hR_lt_r₁) ((mem_closedBall.1 hs).trans_lt hR_lt_r₁)
  · exact mem_ball.2 ((mem_closedBall.1 hs).trans_lt hR_lt_r₂)

/-- The local right inverse of `cubicNormalFormMap R` sends `β` near `0` to
`(W(β, ·), (ζ₀(β), η₀(β)))`
solving `cubicNormalFormMap R (Φ β) = F(β, ·)` on `closedBall 0 R`. -/
private theorem exists_analyticAt_cubicNormalFormMap_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R)
    (hFδ : ∀ β ∈ ball (0 : E) δ, ∀ s ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ F (β, s))
    (hF0_cb : ∀ s ∈ closedBall (0 : ℂ) R, F (0, s) = s ^ 3 / 3) :
    ∃ Φ : E → closedDiskAlgebra 0 R × (ℂ × ℂ),
      AnalyticAt ℂ Φ 0 ∧ Φ 0 = (ClosedDiskAlgebra.coordinate 0 R, (0, 0)) ∧
      ∀ᶠ β in 𝓝 (0 : E), ∀ s : closedBall (0 : ℂ) R,
        (cubicNormalFormMap R (Φ β) : C(closedBall (0 : ℂ) R, ℂ)) s = F (β, s.val) := by
  set x₀ : closedDiskAlgebra 0 R × (ℂ × ℂ) := (ClosedDiskAlgebra.coordinate 0 R, (0, 0))
  have hfderiv : fderiv ℂ (cubicNormalFormMap R) x₀ = ↑(cubicLinearizationEquiv hR) := by
    rw [(hasFDerivAt_cubicNormalFormMap R).fderiv, cubicLinearizationEquiv,
      ContinuousLinearEquiv.coe_ofBijective]
  obtain ⟨Θ, hΘ, hx₀_src, -, -, hΘsymm⟩ :=
    (analyticAt_cubicNormalFormMap R x₀).exists_openPartialHomeomorph hfderiv univ_mem
  let slice : E → closedDiskAlgebra 0 R := fun β =>
    ClosedDiskAlgebra.ofFunctionOrDefault 0 R (fun s => F (β, s)) 0
  have hslice_apply {β : E} (hβ : β ∈ ball (0 : E) δ) (s : closedBall (0 : ℂ) R) :
      (slice β : C(closedBall (0 : ℂ) R, ℂ)) s = F (β, s.val) :=
    ClosedDiskAlgebra.ofFunctionOrDefault_apply_of_analyticOnNhd
      (fun z hz => (hFδ β hβ z hz).curry_right) s
  have hslice_eq : slice 0 = cubicNormalFormMap R x₀ := by
    apply Subtype.ext; ext s
    rw [hslice_apply (mem_ball_self hδ)]
    simpa [cubicNormalFormMap_apply_coe, x₀] using hF0_cb s.val s.property
  have hslice_an : AnalyticAt ℂ slice 0 :=
    ClosedDiskAlgebra.analyticAt_ofFunctionOrDefault_of_analyticAt (hFδ 0 (mem_ball_self hδ))
  have hmem_tgt : slice 0 ∈ Θ.target := by rw [hslice_eq, ← hΘ]; exact Θ.map_source hx₀_src
  set Φ : E → closedDiskAlgebra 0 R × (ℂ × ℂ) := Θ.symm ∘ slice
  refine ⟨Φ, (hΘsymm _ hmem_tgt).comp hslice_an, ?_, ?_⟩
  · simpa only [Φ, Function.comp_apply, hslice_eq, ← hΘ] using Θ.left_inv hx₀_src
  · have hev_tgt : ∀ᶠ β in 𝓝 (0 : E), slice β ∈ Θ.target :=
      hslice_an.continuousAt.eventually (Θ.open_target.mem_nhds hmem_tgt)
    filter_upwards [hev_tgt, ball_mem_nhds 0 hδ] with β hβ_tgt hβ_δ s
    have hright : cubicNormalFormMap R (Φ β) = slice β := by simpa [Φ, hΘ] using Θ.right_inv hβ_tgt
    rw [hright, hslice_apply hβ_δ s]

/-- Normalized cubic normal-form existence when `F(0, s) = s ^ 3 / 3` near `s = 0`. -/
private theorem exists_cubic_normal_form_of_normalized {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} (hF : AnalyticAt ℂ F (0, 0))
    (hF0 : ∀ᶠ s in 𝓝 (0 : ℂ), F (0, s) = s ^ 3 / 3) :
    ∃ ζ₀ η₀ : E → ℂ, ∃ W : E × ℂ → ℂ,
      AnalyticAt ℂ ζ₀ 0 ∧ AnalyticAt ℂ η₀ 0 ∧ AnalyticAt ℂ W (0, 0) ∧
      ζ₀ 0 = 0 ∧ η₀ 0 = 0 ∧ W (0, 0) = 0 ∧ deriv (fun s => W (0, s)) 0 = 1 ∧
      ∀ᶠ q in 𝓝 ((0 : E), (0 : ℂ)), F q = W q ^ 3 / 3 - ζ₀ q.1 * W q + η₀ q.1 := by
  -- 1. Invert the disc-algebra operator on a small polydisc `ball 0 δ ×ˢ closedBall 0 R`.
  obtain ⟨δ, R, hδ, hR, hFδ, hF0_cb⟩ := exists_analyticAt_ball_closedBall hF hF0
  obtain ⟨Φ, hΦ_an, hΦ0, hΦ_eq⟩ := exists_analyticAt_cubicNormalFormMap_eq hδ hR hFδ hF0_cb
  -- 2. Extract the coordinate change `W` and verify its normalization at `β = 0`.
  set W : E × ℂ → ℂ := fun q => ClosedDiskAlgebra.extend (Φ q.1).1 q.2
  have hW_an : AnalyticAt ℂ W (0, 0) :=
    ClosedDiskAlgebra.analyticAt_extend_of_analyticAt (mem_ball_self hR)
      (((ContinuousLinearMap.fst ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ)).analyticAt _).comp hΦ_an)
  have hW0_slice : ∀ s ∈ closedBall (0 : ℂ) R, W (0, s) = s := fun s hs => by
    simp [W, hΦ0, hs]
  have hW_deriv : deriv (fun s => W (0, s)) 0 = 1 := by
    have heq : (fun s => W (0, s)) =ᶠ[𝓝 0] id := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hR] with s hs using hW0_slice s hs
    rw [heq.deriv_eq, deriv_id]
  -- Evaluate the cubic equation for `Φ β` at each point of the disk.
  refine ⟨fun β => (Φ β).2.1, fun β => (Φ β).2.2, W,
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ))).analyticAt _).comp hΦ_an,
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (.snd ℂ (closedDiskAlgebra 0 R) (ℂ × ℂ))).analyticAt _).comp hΦ_an,
    hW_an, by simp [hΦ0], by simp [hΦ0], hW0_slice 0 (mem_closedBall_self hR.le), hW_deriv, ?_⟩
  filter_upwards [prod_mem_nhds hΦ_eq (ball_mem_nhds 0 hR)] with ⟨β, s⟩ ⟨hβ, hs_R⟩
  have hval := hβ ⟨s, ball_subset_closedBall hs_R⟩
  rw [cubicNormalFormMap_apply_coe] at hval
  simpa [W, ClosedDiskAlgebra.extend_apply _ ⟨s, ball_subset_closedBall hs_R⟩] using hval.symm

end ClosedDiskOperator

/-! ### The holomorphic cubic normal form -/

/-- Local coordinate `e` in `t` at `t₀` normalizing the slice `p(α₀, t) - p(α₀, t₀)` to
`s ^ 3 / 3`. -/
private theorem exists_cubic_coordinate_on_parameter_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E × ℂ → ℂ} {α₀ : E} {t₀ : ℂ} (hp : AnalyticAt ℂ p (α₀, t₀))
    (h₁ : deriv (fun t => p (α₀, t)) t₀ = 0)
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, t₀ ∈ e.source ∧ e t₀ = 0 ∧
      AnalyticAt ℂ e t₀ ∧ AnalyticAt ℂ e.symm 0 ∧ deriv e t₀ ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), p (α₀, e.symm s) - p (α₀, t₀) = s ^ 3 / 3 := by
  have hp₀ : AnalyticAt ℂ (fun t => p (α₀, t)) t₀ := hp.curry_right
  have hp₀_sub : AnalyticAt ℂ (fun t => p (α₀, t) - p (α₀, t₀)) t₀ :=
    hp₀.sub analyticAt_const
  have ho₀ : analyticOrderAt (fun t => p (α₀, t) - p (α₀, t₀)) t₀ = 3 := by
    have hiter : ∀ k, 0 < k →
        iteratedDeriv k (fun t => p (α₀, t) - p (α₀, t₀)) t₀ =
          iteratedDeriv k (fun t => p (α₀, t)) t₀ :=
      fun k hk => by
        simpa only [sub_eq_add_neg, add_comm] using
          iteratedDeriv_const_add hk (-p (α₀, t₀)) (f := fun t => p (α₀, t))
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hp₀_sub).2 ⟨?_, ?_⟩
    · intro k hk
      interval_cases k
      · simp
      · rw [hiter 1 (by decide), iteratedDeriv_one]
        exact h₁
      · rw [hiter 2 (by decide), iteratedDeriv_succ', iteratedDeriv_one]
        exact h₂
    · rw [hiter 3 (by decide), iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
      exact h₃
  have hord : analyticOrderAt (fun z => (3 * (p (α₀, z) - p (α₀, t₀))) -
      (3 * (p (α₀, t₀) - p (α₀, t₀)))) t₀ = 3 := by
    classical
    simpa [ho₀] using analyticOrderAt_fun_const_mul hp₀_sub (3 : ℂ)
  obtain ⟨e, ht₀_src, he_t₀, -, he_an, he_symm_an, he_pow⟩ :=
    ((analyticAt_const (v := (3 : ℂ))).mul
      (hp₀.sub analyticAt_const)).exists_openPartialHomeomorph_sub_eq_pow
      (by norm_num : 0 < 3) hord univ_mem
  have h0_tgt : (0 : ℂ) ∈ e.target := he_t₀ ▸ e.map_source ht₀_src
  have he_deriv_ne : deriv e t₀ ≠ 0 := by
    have hinv := e.isInvertible_fderiv ht₀_src (he_an t₀ ht₀_src).differentiableAt
      (he_t₀ ▸ (he_symm_an 0 h0_tgt).differentiableAt)
    intro hz
    rw [← toSpanSingleton_deriv, hz] at hinv
    have hinj := (ContinuousLinearMap.isInvertible_iff_bijective.mp hinv).1
    exact one_ne_zero (hinj (a₁ := (1 : ℂ)) (a₂ := 0) (by simp))
  refine ⟨e, ht₀_src, he_t₀, he_an t₀ ht₀_src, he_symm_an 0 h0_tgt, he_deriv_ne, ?_⟩
  filter_upwards [e.open_target.mem_nhds h0_tgt] with s hs
  have h := he_pow (e.symm s) (e.map_target hs)
  rw [e.right_inv hs] at h
  simp only [Pi.mul_apply, Pi.sub_apply] at h
  linear_combination (3⁻¹ : ℂ) * h

/-- **The analytic Chester-Friedman-Ursell cubic normal form.** If `p : E × ℂ → ℂ` (with `E` a
finite-dimensional complex normed space) is analytic at `(α₀, t₀)` with `∂p/∂t (α₀, t₀) = 0`,
`∂²p/∂t² (α₀, t₀) = 0`, and `∂³p/∂t³ (α₀, t₀) ≠ 0`, then there exist functions `ζ` and `η`
analytic at `α₀` and `w` analytic at `(α₀, t₀)` with `ζ(α₀) = 0`, `η(α₀) = p(α₀, t₀)`,
`w(α₀, t₀) = 0`, `∂w/∂t (α₀, t₀) ≠ 0`, and `p(α, t) = w(α, t) ^ 3 / 3 - ζ(α) * w(α, t) + η(α)`
near `(α₀, t₀)`. -/
private theorem exists_analytic_cubic_normal_form_forward {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {p : E × ℂ → ℂ} {α₀ : E} {t₀ : ℂ} (hp : AnalyticAt ℂ p (α₀, t₀))
    (h₁ : deriv (fun t => p (α₀, t)) t₀ = 0)
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0) :
    ∃ ζ η : E → ℂ, ∃ w : E × ℂ → ℂ,
      AnalyticAt ℂ ζ α₀ ∧ AnalyticAt ℂ η α₀ ∧ AnalyticAt ℂ w (α₀, t₀) ∧
      ζ α₀ = 0 ∧ η α₀ = p (α₀, t₀) ∧ w (α₀, t₀) = 0 ∧
      deriv (fun t => w (α₀, t)) t₀ ≠ 0 ∧
      ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1 := by
  obtain ⟨e, ht₀_src, he_t₀, he_an, he_symm_an, he_deriv_ne, he_pow⟩ :=
    exists_cubic_coordinate_on_parameter_slice hp h₁ h₂ h₃
  have he_symm0 : e.symm 0 = t₀ := he_t₀ ▸ e.left_inv ht₀_src
  set F : E × ℂ → ℂ := fun q => p (α₀ + q.1, e.symm q.2) - p (α₀, t₀)
  have hF : AnalyticAt ℂ F (0, 0) :=
    (hp.comp_of_eq (((analyticAt_const (v := α₀)).add analyticAt_fst).prod
      (he_symm_an.comp_of_eq analyticAt_snd rfl)) (by simp [he_symm0])).sub analyticAt_const
  have hF0 : ∀ᶠ s in 𝓝 (0 : ℂ), F (0, s) = s ^ 3 / 3 := by simpa [F] using he_pow
  obtain ⟨ζ₀, η₀, W, hζ₀, hη₀, hW, hζ₀0, hη₀0, hW0, hW_deriv, hFeq⟩ :=
    exists_cubic_normal_form_of_normalized hF hF0
  set w : E × ℂ → ℂ := fun q => W (q.1 - α₀, e q.2)
  have hw_an : AnalyticAt ℂ w (α₀, t₀) :=
    hW.comp_of_eq ((analyticAt_fst.sub analyticAt_const).prod
      (he_an.comp_of_eq analyticAt_snd rfl)) (by simp [he_t₀])
  have hw_deriv : deriv (fun t => w (α₀, t)) t₀ ≠ 0 := by
    set gW : ℂ → ℂ := fun s => W (0, s)
    have hgW : DifferentiableAt ℂ gW (e t₀) :=
      he_t₀ ▸ hW.curry_right.differentiableAt
    have hd := (hgW.hasDerivAt.comp t₀ he_an.differentiableAt.hasDerivAt).deriv
    simp only [Function.comp_def, gW] at hd
    have heq : (fun t => w (α₀, t)) = fun t => W (0, e t) := by ext t; simp [w]
    rw [heq, hd, he_t₀, hW_deriv, one_mul]
    exact he_deriv_ne
  refine ⟨fun α => ζ₀ (α - α₀), fun α => η₀ (α - α₀) + p (α₀, t₀), w,
    hζ₀.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self α₀),
    (hη₀.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self α₀)).add analyticAt_const,
    hw_an, by simp [hζ₀0], by simp [hη₀0], by simp [w, he_t₀, hW0], hw_deriv, ?_⟩
  have hmap : ContinuousAt (fun q : E × ℂ => (q.1 - α₀, e q.2)) (α₀, t₀) :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      (he_an.continuousAt.comp continuousAt_snd)
  have hnhds : ∀ᶠ q in 𝓝 (α₀, t₀),
      (q.1 - α₀, e q.2) ∈ {r | F r = W r ^ 3 / 3 - ζ₀ r.1 * W r + η₀ r.1} := by
    refine hmap.eventually ?_
    simpa [he_t₀] using hFeq
  filter_upwards [hnhds, prod_mem_nhds univ_mem (e.open_source.mem_nhds ht₀_src)]
    with ⟨α, t⟩ hq ⟨_, ht_src⟩
  dsimp [F] at hq
  rw [add_sub_cancel, e.left_inv ht_src] at hq
  dsimp [w]
  linear_combination hq

/-- Differentiating `g(s) = u(s) ^ 3 / 3 - ζ * u(s) + c` at `t` gives
`HasDerivAt g ((u(t) ^ 2 - ζ) * u') t` whenever `HasDerivAt u u' t`, over any nontrivially normed
field of characteristic `≠ 3`. -/
private theorem hasDerivAt_sq_sub_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)]
    {g u : 𝕜 → 𝕜} {t u' ζ c : 𝕜} (hu : HasDerivAt u u' t)
    (hgu : ∀ᶠ s in 𝓝 t, g s = u s ^ 3 / 3 - ζ * u s + c) :
    HasDerivAt g ((u t ^ 2 - ζ) * u') t := by
  have hd : HasDerivAt (fun s => u s ^ 3 / 3 - ζ * u s + c)
      (((3 : ℕ) * u t ^ (3 - 1) * u') / 3 - ζ * u') t :=
    (((hu.pow 3).div_const 3).sub (hu.const_mul ζ)).add_const c
  have hval : ((3 : ℕ) * u t ^ (3 - 1) * u') / 3 - ζ * u' = (u t ^ 2 - ζ) * u' := by
    push_cast; field_simp
  exact (hval ▸ hd).congr_of_eventuallyEq hgu

/-- Differentiating `g(s) = u(s) ^ 3 / 3 - ζ * u(s) + c` at `t` factors `g'(t)` as
`(u(t) ^ 2 - ζ) * u'(t)`, over any nontrivially normed field of characteristic `≠ 3`. -/
private theorem deriv_eq_sq_sub_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)]
    {g u : 𝕜 → 𝕜} {t ζ c : 𝕜} (hu : DifferentiableAt 𝕜 u t)
    (hgu : ∀ᶠ s in 𝓝 t, g s = u s ^ 3 / 3 - ζ * u s + c) :
    deriv g t = (u t ^ 2 - ζ) * deriv u t :=
  (hasDerivAt_sq_sub_mul hu.hasDerivAt hgu).deriv

/-- For a one-variable germ `g(t) = u(t) ^ 3 / 3 + c` with `u` twice continuously differentiable at
`t₀` and `u(t₀) = 0`, `deriv (deriv g)` has derivative `2 * u'(t₀) ^ 3` at `t₀`, over any
nontrivially normed field of characteristic `≠ 3`. -/
private theorem hasDerivAt_deriv_deriv_two_mul_deriv_pow_three {𝕜 : Type*}
    [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] {g u : 𝕜 → 𝕜} {t₀ c : 𝕜}
    (hu0 : u t₀ = 0) (hu : ContDiffAt 𝕜 2 u t₀)
    (hgu : ∀ᶠ t in 𝓝 t₀, g t = u t ^ 3 / 3 + c) :
    HasDerivAt (deriv (deriv g)) (2 * deriv u t₀ ^ 3) t₀ := by
  have hu1 : ContDiffAt 𝕜 1 (deriv u) t₀ := hu.derivWithin (by norm_num)
  have hu2 : ContDiffAt 𝕜 0 (deriv (deriv u)) t₀ := hu1.derivWithin (by norm_num)
  have hu_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt 𝕜 2 u t := hu.eventually (by simp)
  have hd₁ : deriv g =ᶠ[𝓝 t₀] fun t => u t ^ 2 * deriv u t := by
    filter_upwards [hgu.eventually_nhds, hu_ev] with t ht hut
    simpa using deriv_eq_sq_sub_mul_deriv (ζ := 0) (hut.differentiableAt (by norm_num))
      (by simpa using ht)
  have hd₂ : deriv (deriv g) =ᶠ[𝓝 t₀]
      fun t => 2 * u t * deriv u t ^ 2 + u t ^ 2 * deriv (deriv u) t := by
    filter_upwards [hd₁.eventually_nhds, hu_ev] with t ht hut
    rw [Filter.EventuallyEq.deriv_eq ht]
    have hu't : DifferentiableAt 𝕜 (deriv u) t :=
      (hut.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun s => u s ^ 2) ((2 : ℕ) * u t ^ (2 - 1) * deriv u t) t :=
      (hut.differentiableAt (by norm_num)).hasDerivAt.pow 2
    rw [(h1.fun_mul hu't.hasDerivAt).deriv]
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  have h_left : HasDerivAt (fun t => 2 * u t * deriv u t ^ 2) (2 * deriv u t₀ ^ 3) t₀ := by
    have hu0_d : HasDerivAt u (deriv u t₀) t₀ := (hu.differentiableAt (by norm_num)).hasDerivAt
    have hu1_d : HasDerivAt (deriv u) (deriv (deriv u) t₀) t₀ :=
      (hu1.differentiableAt (by norm_num)).hasDerivAt
    have h := (hu0_d.const_mul 2).fun_mul (hu1_d.fun_pow 2)
    have hval : 2 * deriv u t₀ * deriv u t₀ ^ 2 +
        2 * u t₀ * ((2 : ℕ) * deriv u t₀ ^ (2 - 1) * deriv (deriv u) t₀) =
        2 * deriv u t₀ ^ 3 := by
      rw [hu0]; ring
    rwa [hval] at h
  -- Only `C²` regularity of `u` is assumed, so we avoid differentiating `deriv (deriv u)` at `t₀`.
  have h_right : HasDerivAt (fun t => u t ^ 2 * deriv (deriv u) t) 0 t₀ := by
    have h := ((hu.differentiableAt (by norm_num)).hasDerivAt.pow 2).smul_of_eq_zero
      hu2.continuousAt (by simp [hu0])
    simpa [hu0] using h
  simpa [add_zero] using (h_left.fun_add h_right).congr_of_eventuallyEq hd₂

/-- For a one-variable germ `g(t) = u(t) ^ 3 / 3 + c` with `u` twice continuously differentiable at
`t₀` and `u(t₀) = 0`, the third derivative of `g` at `t₀` is `2 * u'(t₀) ^ 3`, over any nontrivially
normed field of characteristic `≠ 3`. -/
private theorem deriv_deriv_deriv_eq_two_mul_deriv_pow_three {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] {g u : 𝕜 → 𝕜} {t₀ c : 𝕜}
    (hu0 : u t₀ = 0) (hu : ContDiffAt 𝕜 2 u t₀)
    (hgu : ∀ᶠ t in 𝓝 t₀, g t = u t ^ 3 / 3 + c) :
    deriv (deriv (deriv g)) t₀ = 2 * deriv u t₀ ^ 3 :=
  (hasDerivAt_deriv_deriv_two_mul_deriv_pow_three hu0 hu hgu).deriv

/-- The partial derivative `∂_w T(a, w)` of a jointly analytic function is jointly analytic. -/
theorem analyticAt_deriv_partial {T : ℂ → ℂ → ℂ} {a w : ℂ}
    (hT : AnalyticAt ℂ (fun v : ℂ × ℂ => T v.1 v.2) (a, w)) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (T v.1) v.2) (a, w) :=
  hT.deriv_second

/-- A cubic root with positive real part agrees with the nonnegative real root of the same
real cube. -/
theorem eq_of_cube_eq_ofReal_and_re_pos {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ^ 3 = (r : ℂ) ^ 3) (hre : 0 < z.re) : z = (r : ℂ) := by
  rw [← sub_eq_zero] at hz
  have he : (z - (r : ℂ)) * (z ^ 2 + (r : ℂ) * z + (r : ℂ) ^ 2) = 0 := by
    linear_combination hz
  rcases mul_eq_zero.mp he with hn | hq
  · exact sub_eq_zero.mp hn
  · have him := congrArg Complex.im hq
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, mul_zero, add_zero, Complex.zero_im] at him
    have hmi : (2 * z.re + r) * z.im = 0 := by linear_combination him
    have hzi := (mul_eq_zero.mp hmi).resolve_left (by positivity : 2 * z.re + r ≠ 0)
    have he := congrArg Complex.re hq
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      hzi, mul_zero, sub_zero, Complex.zero_re] at he
    nlinarith [mul_nonneg hr hre.le, sq_nonneg r]

/-- A square or cubic root of a real power agrees with the real root when their real parts
have the same sign. -/
theorem eq_of_pow_eq_ofReal_of_sign {x : ℂ} {m : ℕ} (hm : m = 2 ∨ m = 3) {y : ℝ}
    (he : x ^ m = (y : ℂ) ^ m) (hs : SignType.sign x.re = SignType.sign y) : x = (y : ℂ) := by
  by_cases hy : y = 0
  · subst y
    have hm' : m ≠ 0 := by rcases hm with rfl | rfl <;> decide
    simp only [Complex.ofReal_zero, zero_pow hm', pow_eq_zero_iff hm'] at he ⊢
    exact he
  · have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    let z := x / (y : ℂ)
    have hz : z ^ m = 1 := by dsimp only [z]; rw [div_pow, he, div_self (pow_ne_zero _ hyc)]
    have hprod : 0 < x.re * y := by
      rcases lt_or_gt_of_ne hy with h | h
      · have hx : x.re < 0 := sign_eq_neg_one_iff.mp (hs.trans (sign_neg h))
        exact mul_pos_of_neg_of_neg hx h
      · have hx : 0 < x.re := sign_eq_one_iff.mp (hs.trans (sign_pos h))
        exact mul_pos hx h
    have hzre : 0 < z.re := by
      dsimp only [z]
      rw [Complex.div_re]
      simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_div, add_zero]
      exact div_pos hprod (Complex.normSq_pos.mpr hyc)
    have hz₁ : z = 1 := by
      rcases hm with rfl | rfl
      · have h := sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans (one_pow _).symm)
        refine h.resolve_right fun he => ?_
        rw [he, Complex.neg_re, Complex.one_re] at hzre
        linarith
      · exact eq_of_cube_eq_ofReal_and_re_pos zero_le_one (by simpa using hz) hzre
    exact (div_eq_iff hyc).mp hz₁ |>.trans (one_mul _)

private theorem inverse_cubic_coordinate {p : ℂ → ℂ → ℂ}
    {w : ℂ × ℂ → ℂ} {ζ c : ℂ → ℂ}
    (hζ : AnalyticAt ℂ ζ 0) (hc : AnalyticAt ℂ c 0) (hw : AnalyticAt ℂ w (0, 0))
    (hζ0 : ζ 0 = 0) (hc0 : c 0 = p 0 0) (hw0 : w (0, 0) = 0)
    (hwd : deriv (fun z => w (0, z)) 0 ≠ 0)
    (hthird : iteratedDeriv 3 (p 0) 0 = 2 * deriv (fun z => w (0, z)) 0 ^ 3)
    (hforward : ∀ᶠ v in 𝓝 ((0, 0) : ℂ × ℂ),
      p v.1 v.2 = w v ^ 3 / 3 - ζ v.1 * w v + c v.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℂ → ℂ → ℂ, ∃ ζ c : ℂ → ℂ,
      AnalyticOnNhd ℂ (fun v : ℂ × ℂ => T v.1 v.2)
        (Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ∧
      AnalyticOnNhd ℂ ζ (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ c (Metric.ball 0 ε) ∧
      T 0 0 = 0 ∧ ζ 0 = 0 ∧ c 0 = p 0 0 ∧
      iteratedDeriv 3 (p 0) 0 * deriv (T 0) 0 ^ 3 = 2 ∧
      (∀ a ∈ Metric.ball 0 ε, ∀ w ∈ Metric.ball 0 ε, deriv (T a) w ≠ 0 ∧
        p a (T a w) = w ^ 3 / 3 - ζ a * w + c a) := by
  let H := hw.hasStrictFDerivAt
  have hi := hw.isInvertible_fderiv_inr_of_deriv_ne_zero hwd
  let v := H.jointImplicitFunctionOfProdDomain hi
  have hva : AnalyticAt ℂ v (0, 0) := by
    simpa [hw0, v] using H.analyticAt_jointImplicitFunctionOfProdDomain hi hw
  have hv0 : v (0, 0) = 0 := by
    simpa [hw0, v] using H.jointImplicitFunctionOfProdDomain_apply_self hi
  have hinv : ∀ᶠ q in 𝓝 ((0, 0) : ℂ × ℂ), w (q.1, v q) = q.2 := by
    simpa [hw0, v] using H.eventually_apply_jointImplicitFunctionOfProdDomain hi
  have hmap : Tendsto (fun q : ℂ × ℂ => (q.1, v q)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [hv0] using (continuousAt_fst.prodMk hva.continuousAt).tendsto
  have heq : ∀ᶠ q in 𝓝 ((0, 0) : ℂ × ℂ), p q.1 (v q) = q.2 ^ 3 / 3 - ζ q.1 * q.2 + c q.1 := by
    filter_upwards [hmap.eventually hforward, hinv] with q hq hqinv
    simpa only [Function.comp_apply, hqinv] using hq
  have hslice : Tendsto (fun z : ℂ => ((0, z) : ℂ × ℂ)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hs : (fun z => w (0, v (0, z))) =ᶠ[𝓝 0] id := hslice.eventually hinv
  have han (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f (0, 0)) :
      AnalyticAt ℂ (fun z => f (0, z)) 0 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hmul : deriv (fun z => w (0, z)) 0 * deriv (fun z => v (0, z)) 0 = 1 := by
    have h1 := (han w hw).differentiableAt.hasDerivAt
    have h2 := (han v hva).differentiableAt.hasDerivAt
    have h1' : HasDerivAt (fun z : ℂ => w (0, z)) (deriv (fun z => w (0, z)) 0)
        (v (0, 0)) := by rwa [hv0]
    have hcomp := h1'.comp 0 (h := fun z : ℂ => v (0, z)) h2
    exact ((hcomp.congr_of_eventuallyEq hs.symm).unique (hasDerivAt_id _))
  have hvd0 : deriv (fun z => v (0, z)) 0 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact zero_ne_one hmul
  have hscale : iteratedDeriv 3 (p 0) 0 * deriv (fun z => v (0, z)) 0 ^ 3 = 2 := by
    rw [hthird, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]
  let T := fun a z => v (a, z)
  have hvd : ∀ᶠ q in 𝓝 ((0, 0) : ℂ × ℂ), deriv (T q.1) q.2 ≠ 0 :=
    (Complex.analyticAt_deriv_partial (T := T) hva).continuousAt.eventually_ne hvd0
  have hζa : ∀ᶠ q in 𝓝 ((0, 0) : ℂ × ℂ), AnalyticAt ℂ ζ q.1 :=
    (continuousAt_fst : ContinuousAt (fun q : ℂ × ℂ => q.1) (0, 0)).eventually
      hζ.eventually_analyticAt
  have hca : ∀ᶠ q in 𝓝 ((0, 0) : ℂ × ℂ), AnalyticAt ℂ c q.1 :=
    (continuousAt_fst : ContinuousAt (fun q : ℂ × ℂ => q.1) (0, 0)).eventually
      hc.eventually_analyticAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hva.eventually_analyticAt.and (hζa.and (hca.and (hvd.and heq))))
  have hpair {a u : ℂ} (ha : a ∈ Metric.ball 0 ε) (hu : u ∈ Metric.ball 0 ε) :
      dist (a, u) ((0, 0) : ℂ × ℂ) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp ha, Metric.mem_ball.mp hu⟩
  have hzero : (0 : ℂ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  refine ⟨ε, hε, T, ζ, c, fun q hq => (hball (hpair hq.1 hq.2)).1,
    fun a ha => (hball (hpair ha hzero)).2.1, fun a ha => (hball (hpair ha hzero)).2.2.1,
    hv0, hζ0, hc0, hscale, fun a ha u hu => (hball (hpair ha hu)).2.2.2⟩

/-- The parameter-dependent cubic normal form at an order-three critical point: near
`(0, 0)` there are analytic `T`, `ζ`, `c` with `T 0 0 = 0`, `ζ 0 = 0`, `c 0 = p 0 0`,
`p'''(0) · (∂_w T(0, 0))^3 = 2`, `∂_w T ≠ 0` and `p a (T a w) = w^3/3 - ζ(a) w + c(a)`.
Olver, Chapter 9, §11, pp. 351–352. -/
theorem exists_analytic_cubic_saddle_coordinates {p : ℂ → ℂ → ℂ}
    (hp : AnalyticAt ℂ (fun v : ℂ × ℂ => p v.1 v.2) (0, 0))
    (hfirst : deriv (p 0) 0 = 0) (hsecond : iteratedDeriv 2 (p 0) 0 = 0)
    (hthird : iteratedDeriv 3 (p 0) 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℂ → ℂ → ℂ, ∃ ζ c : ℂ → ℂ,
      AnalyticOnNhd ℂ (fun v : ℂ × ℂ => T v.1 v.2)
        (Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ∧
      AnalyticOnNhd ℂ ζ (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ c (Metric.ball 0 ε) ∧
      T 0 0 = 0 ∧ ζ 0 = 0 ∧ c 0 = p 0 0 ∧
      iteratedDeriv 3 (p 0) 0 * deriv (T 0) 0 ^ 3 = 2 ∧
      (∀ a ∈ Metric.ball 0 ε, ∀ w ∈ Metric.ball 0 ε, deriv (T a) w ≠ 0 ∧
        p a (T a w) = w ^ 3 / 3 - ζ a * w + c a) := by
  have h2 : (iteratedDeriv 2 (p 0)) = deriv (deriv (p 0)) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  have h3 : (iteratedDeriv 3 (p 0)) = deriv (deriv (deriv (p 0))) := by
    rw [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ, h2]
  rw [h2] at hsecond
  rw [h3] at hthird
  obtain ⟨ζ, c, w, hζ, hc, hw, hζ0, hc0, hw0, hw', hforward⟩ :=
    exists_analytic_cubic_normal_form_forward hp hfirst hsecond hthird
  have hslice : Tendsto (fun z : ℂ => ((0, z) : ℂ × ℂ)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ), p 0 z = w (0, z) ^ 3 / 3 + c 0 :=
    (hslice.eventually hforward).mono (by
      intro z hz
      simpa only [hζ0, zero_mul, sub_zero] using hz)
  have han : AnalyticAt ℂ (fun z => w (0, z)) 0 :=
    hw.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hphase : iteratedDeriv 3 (p 0) 0 = 2 * deriv (fun z => w (0, z)) 0 ^ 3 := by
    rw [h3]
    exact deriv_deriv_deriv_eq_two_mul_deriv_pow_three hw0 han.contDiffAt heq
  exact inverse_cubic_coordinate hζ hc hw hζ0 hc0 hw0 hw' hphase hforward

/-- If `q` is jointly analytic at `(a, T a w)` and `T` is jointly analytic at `(a, w)`, then
the transformed amplitude `q(a, T(a, w)) ∂_w T(a, w)` is jointly analytic at `(a, w)`.
This is a composition fact; it is applied with the cubic coordinate `T` of
`exists_analytic_cubic_saddle_coordinates`. Olver, Chapter 9, §11, p. 352. -/
theorem analyticAt_cubic_transformed_amplitude {q T : ℂ → ℂ → ℂ} {a w : ℂ}
    (hq : AnalyticAt ℂ (fun v : ℂ × ℂ => q v.1 v.2) (a, T a w))
    (hT : AnalyticAt ℂ (fun v : ℂ × ℂ => T v.1 v.2) (a, w)) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => q v.1 (T v.1 v.2) * deriv (T v.1) v.2) (a, w) := by
  have hpair : AnalyticAt ℂ (fun v : ℂ × ℂ => ((v.1, T v.1 v.2) : ℂ × ℂ)) (a, w) :=
    analyticAt_fst.prod hT
  exact (hq.comp_of_eq hpair rfl).mul (analyticAt_deriv_partial hT)


end Complex
