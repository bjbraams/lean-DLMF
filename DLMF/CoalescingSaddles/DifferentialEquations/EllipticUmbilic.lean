/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.CoalescingSaddles.DifferentialEquations.HyperbolicUmbilic
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
public import DLMF.CoalescingSaddles.DifferentialEquations.UmbilicWeightedIntegrals

/-!
# Differential equations for the umbilic integrals

This file proves the partial differential equations of DLMF §36.10 for the elliptic and
hyperbolic umbilic canonical integrals (36.10.11–36.10.18). The elliptic umbilic equations are
proved on the 2-cycle of `ellipticUmbilicIntegral` in the coordinates `a = s + it`,
`b = s - it`, with weighted moments `ellipticUmbilicWeightedIntegral` and integration by parts
along each ray (the boundary terms cancel over the cycle). The hyperbolic umbilic equations use
the moments of `DLMF.CoalescingSaddles.DifferentialEquations.HyperbolicUmbilic`.

## Main definitions

* `ellipticUmbilicPotentialDerivA`, `ellipticUmbilicPotentialDerivB`: the partial derivatives
  of the elliptic umbilic potential in `a` and `b`.

## Main results

* `ellipticUmbilicIntegral_pde_xy`, `ellipticUmbilicIntegral_pde_xx_yy`: the elliptic umbilic
  equations (DLMF 36.10.13, 36.10.14, with 36.10.11–36.10.12).
* `hyperbolicUmbilicIntegral_pde_x`, `hyperbolicUmbilicIntegral_pde_y`: the hyperbolic umbilic
  equations (DLMF 36.10.15, 36.10.16, with 36.10.11–36.10.12).
* `ellipticUmbilicIntegral_pde_z`: `i ∂Ψ^{(E)}/∂z = ∂²Ψ^{(E)}/∂x² + ∂²Ψ^{(E)}/∂y²`
  (DLMF 36.10.17).
* `hyperbolicUmbilicIntegral_pde_z`: `i ∂Ψ^{(H)}/∂z = ∂²Ψ^{(H)}/∂x∂y` (DLMF 36.10.18).
-/

public noncomputable section

open Complex MeasureTheory Set Filter Function

open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-- The linear form `ellipticUmbilicPotentialSlope dx dy dz` is polynomially bounded. -/
private lemma hasPolynomialGrowth_ellipticUmbilicPotentialSlope (dx dy dz : ℝ) : HasPolynomialGrowth
    (ellipticUmbilicPotentialSlope dx dy dz) := by
  unfold ellipticUmbilicPotentialSlope
  refine hasPolynomialGrowth_add (hasPolynomialGrowth_add ?_ ?_) ?_
  · exact hasPolynomialGrowth_mul
      (hasPolynomialGrowth_mul (hasPolynomialGrowth_const _) hasPolynomialGrowth_fst)
      hasPolynomialGrowth_snd
  · exact hasPolynomialGrowth_mul (hasPolynomialGrowth_const _) hasPolynomialGrowth_fst
  · exact hasPolynomialGrowth_mul (hasPolynomialGrowth_const _) hasPolynomialGrowth_snd

/-- `Φ^{(E)}` is affine along the line `(x₀, y₀, z₀) + w (dx, dy, dz)` with slope
`ellipticUmbilicPotentialSlope dx dy dz`.
-/
private lemma ellipticUmbilicPotentialAB_add_mul (a b : ℂ) (x₀ y₀ z₀ dx dy dz w : ℝ) :
    ellipticUmbilicPotentialAB a b (x₀ + w * dx) (y₀ + w * dy) (z₀ + w * dz) =
      ellipticUmbilicPotentialAB a b x₀ y₀ z₀ + (w : ℂ) *
          ellipticUmbilicPotentialSlope dx dy dz a b := by
  rw [ellipticUmbilicPotentialAB_eq, ellipticUmbilicPotentialAB_eq, ellipticUmbilicPotentialSlope];
      push_cast; ring

/-- Differentiation under the integral sign along an affine path in the parameters. -/
private lemma hasDerivAt_ellipticUmbilicWeightedQuadrant_line {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x₀ y₀ z₀ dx dy dz w₀ : ℝ)
    (j k : Fin 3) :
    HasDerivAt (fun w : ℝ =>
        ellipticUmbilicWeightedQuadrant W (x₀ + w * dx) (y₀ + w * dy) (z₀ + w * dz) j k)
      (ellipticUmbilicWeightedQuadrant
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope dx dy dz a b))
        (x₀ + w₀ * dx) (y₀ + w₀ * dy) (z₀ + w₀ * dz) j k) w₀ := by
  have hW' : HasPolynomialGrowth
      fun a b => W a b * (I * ellipticUmbilicPotentialSlope dx dy dz a b) :=
    hasPolynomialGrowth_mul hW
        (hasPolynomialGrowth_mul (hasPolynomialGrowth_const I)
        (hasPolynomialGrowth_ellipticUmbilicPotentialSlope dx dy dz))
  set C := |x₀| + |y₀| + |z₀| + (|w₀| + 1) * (|dx| + |dy| + |dz|) with hCdef
  have hC : 0 ≤ C := by positivity
  obtain ⟨A, hA⟩ := norm_ellipticUmbilicWeightedIntegrand_le hW' hC
  have hball : ∀ w ∈ Metric.ball w₀ 1,
      |x₀ + w * dx| + |y₀ + w * dy| + |z₀ + w * dz| ≤ C := by
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw' : |w| ≤ |w₀| + 1 := by
      have := abs_sub_abs_le_abs_sub w w₀; linarith
    have e1 : |x₀ + w * dx| ≤ |x₀| + |w| * |dx| := (abs_add_le _ _).trans (by rw [abs_mul])
    have e2 : |y₀ + w * dy| ≤ |y₀| + |w| * |dy| := (abs_add_le _ _).trans (by rw [abs_mul])
    have e3 : |z₀ + w * dz| ≤ |z₀| + |w| * |dz| := (abs_add_le _ _).trans (by rw [abs_mul])
    have : |w| * (|dx| + |dy| + |dz|) ≤ (|w₀| + 1) * (|dx| + |dy| + |dz|) :=
      mul_le_mul_of_nonneg_right hw' (by positivity)
    rw [hCdef]; nlinarith
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ one_pos)
    (F := fun w p => ellipticUmbilicWeightedIntegrand W (x₀ + w * dx) (y₀ + w * dy)
        (z₀ + w * dz) j k p)
    (F' := fun w p => ellipticUmbilicWeightedIntegrand
        (fun a b => W a b * (I * ellipticUmbilicPotentialSlope dx dy dz a b))
      (x₀ + w * dx) (y₀ + w * dy) (z₀ + w * dz) j k p)
    (bound := fun p => A * Real.exp (-p.1) * Real.exp (-p.2))
    (Eventually.of_forall fun w =>
      (continuous_ellipticUmbilicWeightedIntegrand hW _ _ _ j k).aestronglyMeasurable)
    (integrableOn_ellipticUmbilicWeightedIntegrand hW _ _ _ j k)
    (continuous_ellipticUmbilicWeightedIntegrand hW' _ _ _ j k).aestronglyMeasurable
    (ae_restrict_of_forall_mem hmeas fun p hp w hw =>
      hA _ _ _ (hball w hw) j k p (le_of_lt hp.1) (le_of_lt hp.2))
    (integrableOn_mul_exp_neg_mul_exp_neg_quadrant A) (ae_of_all _ fun p w _ => ?_)).2
  -- pointwise derivative
  set a : ℂ := (p.1 : ℂ) * ellipticUmbilicRayDir j
  set b : ℂ := (p.2 : ℂ) * ellipticUmbilicRayDir k
  set c : ℂ := ellipticUmbilicRayDir j * ellipticUmbilicRayDir k * W a b
  set P₀ := ellipticUmbilicPotentialAB a b x₀ y₀ z₀
  set L := ellipticUmbilicPotentialSlope dx dy dz a b
  have hfun : (fun w : ℝ =>
      ellipticUmbilicWeightedIntegrand W (x₀ + w * dx) (y₀ + w * dy) (z₀ + w * dz) j k p) =
      fun w : ℝ => c * exp (I * (P₀ + (w : ℂ) * L)) := by
    funext w; simp only [ellipticUmbilicWeightedIntegrand, ellipticUmbilicPotentialAB_add_mul]; rfl
  have hval : ellipticUmbilicWeightedIntegrand
      (fun a b => W a b * (I * ellipticUmbilicPotentialSlope dx dy dz a b))
      (x₀ + w * dx) (y₀ + w * dy) (z₀ + w * dz) j k p =
      c * (exp (I * (P₀ + id (w : ℂ) * L)) * (I * (1 * L))) := by
    simp only [ellipticUmbilicWeightedIntegrand, ellipticUmbilicPotentialAB_add_mul]
    simp only [c, P₀, L, a, b, id]; ring
  rw [hfun, hval]
  exact ((((hasDerivAt_id (w : ℂ)).mul_const L).const_add P₀).const_mul I).cexp.const_mul c
    |>.comp_ofReal

/-- Differentiation of the weighted elliptic umbilic integral along an affine path. -/
private lemma hasDerivAt_ellipticUmbilicWeightedIntegral_line {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x₀ y₀ z₀ dx dy dz w₀ : ℝ) :
    HasDerivAt (fun w : ℝ =>
        ellipticUmbilicWeightedIntegral W (x₀ + w * dx) (y₀ + w * dy) (z₀ + w * dz))
      (ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope dx dy dz a b))
        (x₀ + w₀ * dx) (y₀ + w₀ * dy) (z₀ + w₀ * dz)) w₀ := by
  unfold ellipticUmbilicWeightedIntegral
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_)
  exact (hasDerivAt_ellipticUmbilicWeightedQuadrant_line hW x₀ y₀ z₀ dx dy dz w₀ j k).const_mul _

/-- Differentiation under the integral sign in `x` for the weighted elliptic umbilic integral. -/
private lemma hasDerivAt_ellipticUmbilicWeightedIntegral_x {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) :
    HasDerivAt (fun s : ℝ => ellipticUmbilicWeightedIntegral W s y z)
      (ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope 1 0 0 a b)) x y z) x := by
  have h := hasDerivAt_ellipticUmbilicWeightedIntegral_line hW 0 y z 1 0 0 x
  simp only [zero_add, mul_one, mul_zero, add_zero] at h
  exact h

/-- Differentiation under the integral sign in `y` for the weighted elliptic umbilic integral. -/
private lemma hasDerivAt_ellipticUmbilicWeightedIntegral_y {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => ellipticUmbilicWeightedIntegral W x t z)
      (ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope 0 1 0 a b)) x y z) y := by
  have h := hasDerivAt_ellipticUmbilicWeightedIntegral_line hW x 0 z 0 1 0 y
  simp only [zero_add, mul_one, mul_zero, add_zero] at h
  exact h

/-- Differentiation under the integral sign in `z` for the weighted elliptic umbilic integral. -/
private lemma hasDerivAt_ellipticUmbilicWeightedIntegral_z {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) :
    HasDerivAt (fun w : ℝ => ellipticUmbilicWeightedIntegral W x y w)
      (ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope 0 0 1 a b)) x y z) z := by
  have h := hasDerivAt_ellipticUmbilicWeightedIntegral_line hW x y 0 0 0 1 z
  simp only [zero_add, mul_one, mul_zero, add_zero] at h
  exact h

/-- Multiplying a polynomially bounded weight by `i ellipticUmbilicPotentialSlope dx dy dz` keeps it
polynomially bounded.
-/
private lemma hasPolynomialGrowth_mul_I_mul_slope {W : ℂ → ℂ → ℂ} (hW : HasPolynomialGrowth W)
    (dx dy dz : ℝ) :
    HasPolynomialGrowth fun a b => W a b * (I * ellipticUmbilicPotentialSlope dx dy dz a b) :=
  hasPolynomialGrowth_mul hW
      (hasPolynomialGrowth_mul (hasPolynomialGrowth_const I)
      (hasPolynomialGrowth_ellipticUmbilicPotentialSlope dx dy dz))

/-- Integration by parts along a ray `r ↦ r e`, `r > 0`, for `exp(iP)` decaying at infinity. -/
private lemma integral_Ioi_ray_deriv_mul_exp {P P' : ℂ → ℂ}
    (hP : ∀ u, HasDerivAt P (P' u) u) (e : ℂ)
    (hint : IntegrableOn (fun r : ℝ => e * P' ((r : ℂ) * e) * exp (I * P ((r : ℂ) * e))) (Ioi 0))
    (htend : Tendsto (fun r : ℝ => exp (I * P ((r : ℂ) * e))) atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), e * P' ((r : ℂ) * e) * exp (I * P ((r : ℂ) * e)) = I * exp (I * P 0) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -I * exp (I * P ((r : ℂ) * e)))
      (e * P' ((r : ℂ) * e) * exp (I * P ((r : ℂ) * e))) r := by
    intro r
    have h1 : HasDerivAt (fun u : ℂ => -I * exp (I * P (u * e)))
        (-I * (exp (I * P ((r : ℂ) * e)) * (I * (P' ((r : ℂ) * e) * (1 * e))))) (r : ℂ) :=
      ((((hP _).comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const e)).const_mul I).cexp).const_mul
        (-I)
    have h2 := h1.comp_ofReal
    convert h2 using 1
    linear_combination (e * P' ((r : ℂ) * e) * exp (I * P ((r : ℂ) * e))) * I_sq
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (hd 0).continuousAt.continuousWithinAt (fun r _ => hd r) hint
    (by simpa using htend.const_mul (-I))
  rw [h]; simp

/-- Slices of the weighted integrand are integrable. -/
private lemma integrableOn_ellipticUmbilicWeightedIntegrand_fst {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) (j k : Fin 3)
    {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun r : ℝ => ellipticUmbilicWeightedIntegrand W x y z j k (r, q)) (Ioi 0) := by
  obtain ⟨A, hA⟩ := norm_ellipticUmbilicWeightedIntegrand_le hW (C := |x| + |y| + |z|)
      (by positivity)
  have h1 : IntegrableOn (fun r : ℝ => A * Real.exp (-q) * Real.exp (-r)) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 (b := 1) one_pos).const_mul (A * Real.exp (-q))
    simp only [neg_mul, one_mul] at this; exact this
  refine h1.mono' ((continuous_ellipticUmbilicWeightedIntegrand hW x y z j k).comp
    (by fun_prop : Continuous fun r : ℝ => (r, q))).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
  have := hA x y z le_rfl j k (r, q) (le_of_lt hr) hq
  simp only at this; linarith

/-- For fixed `r ≥ 0` the weighted integrand is integrable in the second ray variable. -/
private lemma integrableOn_ellipticUmbilicWeightedIntegrand_snd {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) (j k : Fin 3)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun q : ℝ => ellipticUmbilicWeightedIntegrand W x y z j k (r, q)) (Ioi 0) := by
  obtain ⟨A, hA⟩ := norm_ellipticUmbilicWeightedIntegrand_le hW (C := |x| + |y| + |z|)
      (by positivity)
  have h1 : IntegrableOn (fun q : ℝ => A * Real.exp (-r) * Real.exp (-q)) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 (b := 1) one_pos).const_mul (A * Real.exp (-r))
    simp only [neg_mul, one_mul] at this; exact this
  refine h1.mono' ((continuous_ellipticUmbilicWeightedIntegrand hW x y z j k).comp
    (by fun_prop : Continuous fun q : ℝ => (r, q))).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun q hq => ?_
  exact hA x y z le_rfl j k (r, q) hr (le_of_lt hq)

/-- `exp(iΦ^{(E)})` decays along each ray. -/
private lemma norm_exp_I_mul_ellipticUmbilicPotentialAB_rays_le (x y z : ℝ) (j k : Fin 3) :
    ∃ A : ℝ, ∀ r q : ℝ, 0 ≤ r → 0 ≤ q →
      ‖exp (I * ellipticUmbilicPotentialAB ((r : ℂ) * ellipticUmbilicRayDir j)
        ((q : ℂ) * ellipticUmbilicRayDir k) x y z)‖ ≤ A * Real.exp (-r) * Real.exp (-q) := by
  obtain ⟨A, hA⟩ := norm_ellipticUmbilicWeightedIntegrand_le (hasPolynomialGrowth_const 1)
      (C := |x| + |y| + |z|)
    (by positivity)
  refine ⟨A, fun r q hr hq => ?_⟩
  have := hA x y z le_rfl j k (r, q) hr hq
  simpa [ellipticUmbilicWeightedIntegrand, norm_mul, norm_ellipticUmbilicRayDir] using this

/-- For fixed `q ≥ 0` the phase factor `exp(iΦ^{(E)})` tends to `0` along the first ray. -/
private lemma tendsto_exp_I_mul_ellipticUmbilicPotentialAB_fst (x y z : ℝ) (j k : Fin 3)
    {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun r : ℝ => exp (I * ellipticUmbilicPotentialAB ((r : ℂ) * ellipticUmbilicRayDir j)
      ((q : ℂ) * ellipticUmbilicRayDir k) x y z)) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := norm_exp_I_mul_ellipticUmbilicPotentialAB_rays_le x y z j k
  have h0 : Tendsto (fun r : ℝ => A * Real.exp (-q) * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (A * Real.exp (-q))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 0] with r hr
  have := hA r q hr hq; linarith

/-- For fixed `r ≥ 0` the phase factor `exp(iΦ^{(E)})` tends to `0` along the second ray. -/
private lemma tendsto_exp_I_mul_ellipticUmbilicPotentialAB_snd (x y z : ℝ) (j k : Fin 3)
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun q : ℝ => exp (I * ellipticUmbilicPotentialAB ((r : ℂ) * ellipticUmbilicRayDir j)
      ((q : ℂ) * ellipticUmbilicRayDir k) x y z)) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := norm_exp_I_mul_ellipticUmbilicPotentialAB_rays_le x y z j k
  have h0 : Tendsto (fun q : ℝ => A * Real.exp (-r) * Real.exp (-q)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (A * Real.exp (-r))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact hA r q hr hq

/-- Polynomial boundedness transfers along pointwise equality of weights. -/
private lemma hasPolynomialGrowth_congr {W W' : ℂ → ℂ → ℂ} (h : HasPolynomialGrowth W)
    (e : ∀ a b, W a b = W' a b) :
    HasPolynomialGrowth W' := by
  have : W = W' := funext fun a => funext fun b => e a b
  exact this ▸ h

/-- `∂Φ^{(E)}/∂a = 3a²/2 + zb + (x - iy)/2`. -/
@[expose]
def ellipticUmbilicPotentialDerivA (x y z : ℝ) (a b : ℂ) : ℂ := 3 * a ^ 2 / 2 + z * b +
    (x - I * y) / 2

/-- Defining equation of `ellipticUmbilicPotentialDerivA`. -/
theorem ellipticUmbilicPotentialDerivA_def (x y z : ℝ) (a b : ℂ) :
    ellipticUmbilicPotentialDerivA x y z a b =
      3 * a ^ 2 / 2 + z * b +
        (x - I * y) / 2 :=
  rfl

/-- `∂Φ^{(E)}/∂b = 3b²/2 + za + (x + iy)/2`. -/
@[expose]
def ellipticUmbilicPotentialDerivB (x y z : ℝ) (a b : ℂ) : ℂ := 3 * b ^ 2 / 2 + z * a +
    (x + I * y) / 2

/-- Defining equation of `ellipticUmbilicPotentialDerivB`. -/
theorem ellipticUmbilicPotentialDerivB_def (x y z : ℝ) (a b : ℂ) :
    ellipticUmbilicPotentialDerivB x y z a b =
      3 * b ^ 2 / 2 + z * a +
        (x + I * y) / 2 :=
  rfl

/-- The weight `∂Φ^{(E)}/∂a` is polynomially bounded. -/
private lemma hasPolynomialGrowth_ellipticUmbilicPotentialDerivA (x y z : ℝ) : HasPolynomialGrowth
    (ellipticUmbilicPotentialDerivA x y z) := by
  have hsq := hasPolynomialGrowth_mul hasPolynomialGrowth_fst hasPolynomialGrowth_fst
  refine hasPolynomialGrowth_congr (hasPolynomialGrowth_add (hasPolynomialGrowth_add
    (hasPolynomialGrowth_mul (hasPolynomialGrowth_const (3 / 2)) hsq)
    (hasPolynomialGrowth_mul (hasPolynomialGrowth_const (z : ℂ)) hasPolynomialGrowth_snd))
    (hasPolynomialGrowth_const (((x : ℂ) - I * y) / 2))) fun a b => ?_
  simp only [ellipticUmbilicPotentialDerivA]; ring

/-- The weight `∂Φ^{(E)}/∂b` is polynomially bounded. -/
private lemma hasPolynomialGrowth_ellipticUmbilicPotentialDerivB (x y z : ℝ) : HasPolynomialGrowth
    (ellipticUmbilicPotentialDerivB x y z) := by
  have hsq := hasPolynomialGrowth_mul hasPolynomialGrowth_snd hasPolynomialGrowth_snd
  refine hasPolynomialGrowth_congr (hasPolynomialGrowth_add (hasPolynomialGrowth_add
    (hasPolynomialGrowth_mul (hasPolynomialGrowth_const (3 / 2)) hsq)
    (hasPolynomialGrowth_mul (hasPolynomialGrowth_const (z : ℂ)) hasPolynomialGrowth_fst))
    (hasPolynomialGrowth_const (((x : ℂ) + I * y) / 2))) fun a b => ?_
  simp only [ellipticUmbilicPotentialDerivB]; ring

/-- The `a`-derivative of `Φ^{(E)}` is `ellipticUmbilicPotentialDerivA`. -/
private lemma hasDerivAt_ellipticUmbilicPotentialAB_fst (x y z : ℝ) (b u : ℂ) :
    HasDerivAt (fun u => ellipticUmbilicPotentialAB u b x y z)
        (ellipticUmbilicPotentialDerivA x y z u b) u := by
  simp only [ellipticUmbilicPotentialAB_eq, ellipticUmbilicPotentialDerivA]
  have h := ((((hasDerivAt_pow 3 u).add_const (b ^ 3)).div_const 2).add
    (((hasDerivAt_id u).const_mul ((z : ℂ))).mul_const b)).add
    (((hasDerivAt_id u).const_mul (((x : ℂ) - I * y) / 2)).add_const (((x : ℂ) + I * y) / 2 * b))
  convert h using 1
  · funext v; simp only [Pi.add_apply, id]; ring
  · push_cast; ring

/-- The `b`-derivative of `Φ^{(E)}` is `ellipticUmbilicPotentialDerivB`. -/
private lemma hasDerivAt_ellipticUmbilicPotentialAB_snd (x y z : ℝ) (a u : ℂ) :
    HasDerivAt (fun u => ellipticUmbilicPotentialAB a u x y z)
        (ellipticUmbilicPotentialDerivB x y z a u) u := by
  simp only [ellipticUmbilicPotentialAB_eq, ellipticUmbilicPotentialDerivB]
  have h := ((((hasDerivAt_pow 3 u).const_add (a ^ 3)).div_const 2).add
    (((hasDerivAt_id u).const_mul ((z : ℂ) * a)))).add
    (((hasDerivAt_id u).const_mul (((x : ℂ) + I * y) / 2)).const_add (((x : ℂ) - I * y) / 2 * a))
  convert h using 1
  · funext v; simp only [Pi.add_apply, id]; ring
  · push_cast; ring

/-- The weighted integrand is integrable for the product of the restricted measures. -/
private lemma integrable_ellipticUmbilicWeightedIntegrand_prod {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) (j k : Fin 3) :
    Integrable (ellipticUmbilicWeightedIntegrand W x y z j k)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h := integrableOn_ellipticUmbilicWeightedIntegrand hW x y z j k
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h

/-- Integration by parts in `a`: the quadrant integral of `∂Φ/∂a` is independent of `j`. -/
private lemma ellipticUmbilicWeightedQuadrant_derivA (x y z : ℝ) (j k : Fin 3) :
    ellipticUmbilicWeightedQuadrant (ellipticUmbilicPotentialDerivA x y z) x y z j k =
        ∫ q in Ioi (0 : ℝ),
      ellipticUmbilicRayDir k * (I * exp (I * ellipticUmbilicPotentialAB 0
        ((q : ℂ) * ellipticUmbilicRayDir k) x y z)) := by
  unfold ellipticUmbilicWeightedQuadrant
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _
        (integrable_ellipticUmbilicWeightedIntegrand_prod
        (hasPolynomialGrowth_ellipticUmbilicPotentialDerivA x y z) x y z j k)]
  refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  set ej := ellipticUmbilicRayDir j
  set ek := ellipticUmbilicRayDir k
  set P : ℂ → ℂ := fun u => ellipticUmbilicPotentialAB u ((q : ℂ) * ek) x y z
  set P' : ℂ → ℂ := fun u => ellipticUmbilicPotentialDerivA x y z u ((q : ℂ) * ek)
  have hfun : (fun r : ℝ =>
      ellipticUmbilicWeightedIntegrand (ellipticUmbilicPotentialDerivA x y z) x y z j k (r, q)) =
      fun r : ℝ => ek * (ej * P' ((r : ℂ) * ej) * exp (I * P ((r : ℂ) * ej))) := by
    funext r; simp only [ellipticUmbilicWeightedIntegrand, P, P', ej, ek]; ring
  rw [hfun, integral_const_mul]
  have hint : IntegrableOn (fun r : ℝ => ej * P' ((r : ℂ) * ej) * exp (I * P ((r : ℂ) * ej)))
      (Ioi 0) := by
    have h := (integrableOn_ellipticUmbilicWeightedIntegrand_fst
        (hasPolynomialGrowth_ellipticUmbilicPotentialDerivA x y z) x y z j k
      (le_of_lt (mem_Ioi.mp hq))).const_mul ek⁻¹
    refine IntegrableOn.congr_fun h (fun r _ => ?_) measurableSet_Ioi
    have hek : ek ≠ 0 := ellipticUmbilicRayDir_ne_zero k
    simp only [ellipticUmbilicWeightedIntegrand, P, P', ej, ek] at hek ⊢
    field_simp
  rw [integral_Ioi_ray_deriv_mul_exp
      (fun u => hasDerivAt_ellipticUmbilicPotentialAB_fst x y z _ u) ej hint
    (tendsto_exp_I_mul_ellipticUmbilicPotentialAB_fst x y z j k (le_of_lt (mem_Ioi.mp hq)))]

/-- Integration by parts in `b`: the quadrant integral of `∂Φ/∂b` is independent of `k`. -/
private lemma ellipticUmbilicWeightedQuadrant_derivB (x y z : ℝ) (j k : Fin 3) :
    ellipticUmbilicWeightedQuadrant (ellipticUmbilicPotentialDerivB x y z) x y z j k =
        ∫ r in Ioi (0 : ℝ),
      ellipticUmbilicRayDir j * (I * exp (I * ellipticUmbilicPotentialAB
        ((r : ℂ) * ellipticUmbilicRayDir j) 0 x y z)) := by
  unfold ellipticUmbilicWeightedQuadrant
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod _ (integrable_ellipticUmbilicWeightedIntegrand_prod
        (hasPolynomialGrowth_ellipticUmbilicPotentialDerivB x y z) x y z j k)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  set ej := ellipticUmbilicRayDir j
  set ek := ellipticUmbilicRayDir k
  set P : ℂ → ℂ := fun u => ellipticUmbilicPotentialAB ((r : ℂ) * ej) u x y z
  set P' : ℂ → ℂ := fun u => ellipticUmbilicPotentialDerivB x y z ((r : ℂ) * ej) u
  have hfun : (fun q : ℝ =>
      ellipticUmbilicWeightedIntegrand (ellipticUmbilicPotentialDerivB x y z) x y z j k (r, q)) =
      fun q : ℝ => ej * (ek * P' ((q : ℂ) * ek) * exp (I * P ((q : ℂ) * ek))) := by
    funext q; simp only [ellipticUmbilicWeightedIntegrand, P, P', ej, ek]; ring
  rw [hfun, integral_const_mul]
  have hint : IntegrableOn (fun q : ℝ => ek * P' ((q : ℂ) * ek) * exp (I * P ((q : ℂ) * ek)))
      (Ioi 0) := by
    have h := (integrableOn_ellipticUmbilicWeightedIntegrand_snd
        (hasPolynomialGrowth_ellipticUmbilicPotentialDerivB x y z) x y z j k
      (le_of_lt (mem_Ioi.mp hr))).const_mul ej⁻¹
    refine IntegrableOn.congr_fun h (fun q _ => ?_) measurableSet_Ioi
    have hej : ej ≠ 0 := ellipticUmbilicRayDir_ne_zero j
    simp only [ellipticUmbilicWeightedIntegrand, P, P', ej, ek] at hej ⊢
    field_simp
  rw [integral_Ioi_ray_deriv_mul_exp
      (fun u => hasDerivAt_ellipticUmbilicPotentialAB_snd x y z _ u) ek hint
    (tendsto_exp_I_mul_ellipticUmbilicPotentialAB_snd x y z j k (le_of_lt (mem_Ioi.mp hr)))]

/-- `∫_{cycle} (∂Φ^{(E)}/∂a) exp(iΦ^{(E)}) = 0`: the boundary terms cancel since the columns of
`ε` sum to zero. -/
private lemma ellipticUmbilicWeightedIntegral_derivA (x y z : ℝ) : ellipticUmbilicWeightedIntegral
    (ellipticUmbilicPotentialDerivA x y z) x y z = 0 := by
  simp only [ellipticUmbilicWeightedIntegral, ellipticUmbilicWeightedQuadrant_derivA,
      Fin.sum_univ_three]
  simp [ellipticUmbilicCycle]
  ring

/-- `∫_{cycle} (∂Φ^{(E)}/∂b) exp(iΦ^{(E)}) = 0` (the rows of `ε` sum to zero). -/
private lemma ellipticUmbilicWeightedIntegral_derivB (x y z : ℝ) : ellipticUmbilicWeightedIntegral
    (ellipticUmbilicPotentialDerivB x y z) x y z = 0 := by
  simp only [ellipticUmbilicWeightedIntegral, ellipticUmbilicWeightedQuadrant_derivB,
      Fin.sum_univ_three]
  simp [ellipticUmbilicCycle]

/-- The `x`-derivative of the weighted elliptic umbilic integral multiplies the weight by
`i ellipticUmbilicPotentialSlope 1 0 0`. -/
private lemma deriv_ellipticUmbilicWeightedIntegral_x {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (y z : ℝ) :
    deriv (fun s : ℝ => ellipticUmbilicWeightedIntegral W s y z) =
      fun x => ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope 1 0 0 a b)) x y z :=
  funext fun x => (hasDerivAt_ellipticUmbilicWeightedIntegral_x hW x y z).deriv

/-- The `y`-derivative of the weighted elliptic umbilic integral multiplies the weight by
`i ellipticUmbilicPotentialSlope 0 1 0`. -/
private lemma deriv_ellipticUmbilicWeightedIntegral_y {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x z : ℝ) :
    deriv (fun t : ℝ => ellipticUmbilicWeightedIntegral W x t z) =
      fun y => ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope 0 1 0 a b)) x y z :=
  funext fun y => (hasDerivAt_ellipticUmbilicWeightedIntegral_y hW x y z).deriv

/-- The `z`-derivative of the weighted elliptic umbilic integral multiplies the weight by
`i ellipticUmbilicPotentialSlope 0 0 1`. -/
private lemma deriv_ellipticUmbilicWeightedIntegral_z {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y : ℝ) :
    deriv (fun w : ℝ => ellipticUmbilicWeightedIntegral W x y w) =
      fun z => ellipticUmbilicWeightedIntegral
          (fun a b => W a b * (I * ellipticUmbilicPotentialSlope 0 0 1 a b)) x y z :=
  funext fun z => (hasDerivAt_ellipticUmbilicWeightedIntegral_z hW x y z).deriv

/-- The weighted elliptic umbilic integral depends only on the weight's values. -/
private lemma ellipticUmbilicWeightedIntegral_congr {W W' : ℂ → ℂ → ℂ}
    (e : ∀ a b, W a b = W' a b) (x y z : ℝ) :
    ellipticUmbilicWeightedIntegral W x y z = ellipticUmbilicWeightedIntegral W' x y z := by
  have : W = W' := funext fun a => funext fun b => e a b
  rw [this]

/-- Scalar multiples of polynomially bounded weights are polynomially bounded. -/
private lemma hasPolynomialGrowth_const_mul {W : ℂ → ℂ → ℂ} (hW : HasPolynomialGrowth W) (c : ℂ) :
    HasPolynomialGrowth fun a b => c * W a b :=
  hasPolynomialGrowth_mul (hasPolynomialGrowth_const c) hW

/-- The combination `i(∂Φ/∂a - ∂Φ/∂b) = ∂Φ/∂t` integrates to zero. -/
private lemma ellipticUmbilicWeightedIntegral_derivT (x y z : ℝ) :
    ellipticUmbilicWeightedIntegral
        (fun a b => I * ellipticUmbilicPotentialDerivA x y z a b + (-I) *
        ellipticUmbilicPotentialDerivB x y z a b) x y z = 0 := by
  rw [ellipticUmbilicWeightedIntegral_add
      (hasPolynomialGrowth_const_mul (hasPolynomialGrowth_ellipticUmbilicPotentialDerivA x y z) _)
    (hasPolynomialGrowth_const_mul (hasPolynomialGrowth_ellipticUmbilicPotentialDerivB x y z) _),
        ellipticUmbilicWeightedIntegral_const_mul, ellipticUmbilicWeightedIntegral_const_mul,
    ellipticUmbilicWeightedIntegral_derivA, ellipticUmbilicWeightedIntegral_derivB]
  ring

/-- The combination `∂Φ/∂a + ∂Φ/∂b = ∂Φ/∂s` integrates to zero. -/
private lemma ellipticUmbilicWeightedIntegral_derivS (x y z : ℝ) :
    ellipticUmbilicWeightedIntegral
        (fun a b => ellipticUmbilicPotentialDerivA x y z a b +
        ellipticUmbilicPotentialDerivB x y z a b) x y z = 0 := by
  rw [ellipticUmbilicWeightedIntegral_add
      (hasPolynomialGrowth_ellipticUmbilicPotentialDerivA x y z)
      (hasPolynomialGrowth_ellipticUmbilicPotentialDerivB x y z),
    ellipticUmbilicWeightedIntegral_derivA, ellipticUmbilicWeightedIntegral_derivB]
  ring

/-! ### §36.10(iii)–(iv): umbilics

The operator equations 36.10.11, `Φ_s^{(U)}(-i∂/∂x, -i∂/∂y; x)Ψ^{(U)} = 0` and
`Φ_t^{(U)}(-i∂/∂x, -i∂/∂y; x)Ψ^{(U)} = 0` with `Φ_s = ∂Φ/∂s`, `Φ_t = ∂Φ/∂t` (36.10.12), are, written
out, 36.10.13–36.10.14 for `U = E` (`Φ_t^{(E)} = -6st + 2zt + y`, `Φ_s^{(E)} = 3s² - 3t² + 2zs + x`)
and 36.10.15–36.10.16 for `U = H` (`Φ_s^{(H)} = 3s² + zt + x`, `Φ_t^{(H)} = 3t² + zs + y`); the
substitution `s ↦ -i∂/∂x`, `t ↦ -i∂/∂y` and multiplication by `-1` give the printed forms. They are
tagged on those four statements. -/

/-- The elliptic umbilic equation from `Φ_t^{(E)}` (DLMF 36.10.13, and 36.10.11–36.10.12):
`6 ∂²Ψ^{(E)}/∂x∂y - 2iz ∂Ψ^{(E)}/∂y + yΨ^{(E)} = 0`. -/
@[dlmf 36.10.E13, dlmf 36.10.E11, dlmf 36.10.E12]
theorem ellipticUmbilicIntegral_pde_xy (x y z : ℝ) :
    6 * deriv (fun s => deriv (fun t => ellipticUmbilicIntegral s t z) y) x -
      2 * I * z * deriv (fun t => ellipticUmbilicIntegral x t z) y +
      y * ellipticUmbilicIntegral x y z = 0 := by
  have h1 := hasPolynomialGrowth_const (1 : ℂ)
  have hy := hasPolynomialGrowth_mul_I_mul_slope h1 0 1 0
  have hyx := hasPolynomialGrowth_mul_I_mul_slope hy 1 0 0
  simp only [← ellipticUmbilicWeightedIntegral_one, deriv_ellipticUmbilicWeightedIntegral_y h1,
      deriv_ellipticUmbilicWeightedIntegral_x hy]
  have e := ellipticUmbilicWeightedIntegral_add (hasPolynomialGrowth_const_mul hyx 6)
    (hasPolynomialGrowth_add (hasPolynomialGrowth_const_mul hy (-(2 * I * z)))
        (hasPolynomialGrowth_const_mul h1 y)) x y z
  rw [ellipticUmbilicWeightedIntegral_const_mul 6
      (fun a b => 1 * (I * ellipticUmbilicPotentialSlope 0 1 0 a b) *
      (I * ellipticUmbilicPotentialSlope 1 0 0 a b)),
    ellipticUmbilicWeightedIntegral_add (hasPolynomialGrowth_const_mul hy _)
        (hasPolynomialGrowth_const_mul h1 _),
    ellipticUmbilicWeightedIntegral_const_mul (-(2 * I * z))
        (fun a b => 1 * (I * ellipticUmbilicPotentialSlope 0 1 0 a b)),
    ellipticUmbilicWeightedIntegral_const_mul (y : ℂ) (fun _ _ => 1)] at e
  rw [ellipticUmbilicWeightedIntegral_congr
      (W' := fun a b => I * ellipticUmbilicPotentialDerivA x y z a b + (-I) *
      ellipticUmbilicPotentialDerivB x y z a b)
    (fun a b => ?_), ellipticUmbilicWeightedIntegral_derivT] at e
  · linear_combination -e
  · simp only [ellipticUmbilicPotentialSlope, ellipticUmbilicPotentialDerivA,
        ellipticUmbilicPotentialDerivB]; push_cast
    linear_combination (-(3 / 2) * (a ^ 2 - b ^ 2) * I + z * (a - b) * I + y) * I_sq

/-- The elliptic umbilic equation from `Φ_s^{(E)}` (DLMF 36.10.14, and 36.10.11–36.10.12):
`3(∂²Ψ^{(E)}/∂x² - ∂²Ψ^{(E)}/∂y²) + 2iz ∂Ψ^{(E)}/∂x - xΨ^{(E)} = 0`, as corrected in DLMF
version 1.0.1 (the term `2iz ∂Ψ^{(E)}/∂x` originally appeared with `Ψ^{(H)}`). -/
@[dlmf 36.10.E14, dlmf 36.10.E11, dlmf 36.10.E12]
theorem ellipticUmbilicIntegral_pde_xx_yy (x y z : ℝ) :
    3 * (iteratedDeriv 2 (fun s => ellipticUmbilicIntegral s y z) x -
        iteratedDeriv 2 (fun t => ellipticUmbilicIntegral x t z) y) +
      2 * I * z * deriv (fun s => ellipticUmbilicIntegral s y z) x -
      x * ellipticUmbilicIntegral x y z = 0 := by
  have h1 := hasPolynomialGrowth_const (1 : ℂ)
  have hx := hasPolynomialGrowth_mul_I_mul_slope h1 1 0 0
  have hy := hasPolynomialGrowth_mul_I_mul_slope h1 0 1 0
  have hxx := hasPolynomialGrowth_mul_I_mul_slope hx 1 0 0
  have hyy := hasPolynomialGrowth_mul_I_mul_slope hy 0 1 0
  simp only [← ellipticUmbilicWeightedIntegral_one, iteratedDeriv_succ, iteratedDeriv_zero,
      deriv_ellipticUmbilicWeightedIntegral_x h1,
    deriv_ellipticUmbilicWeightedIntegral_y h1, deriv_ellipticUmbilicWeightedIntegral_x hx,
        deriv_ellipticUmbilicWeightedIntegral_y hy]
  have e := ellipticUmbilicWeightedIntegral_add (hasPolynomialGrowth_const_mul hxx 3)
    (hasPolynomialGrowth_add (hasPolynomialGrowth_const_mul hyy (-3))
      (hasPolynomialGrowth_add (hasPolynomialGrowth_const_mul hx (2 * I * z))
          (hasPolynomialGrowth_const_mul h1 (-x)))) x y z
  rw [ellipticUmbilicWeightedIntegral_const_mul 3
      (fun a b => 1 * (I * ellipticUmbilicPotentialSlope 1 0 0 a b) *
      (I * ellipticUmbilicPotentialSlope 1 0 0 a b)),
    ellipticUmbilicWeightedIntegral_add (hasPolynomialGrowth_const_mul hyy _)
      (hasPolynomialGrowth_add (hasPolynomialGrowth_const_mul hx _)
        (hasPolynomialGrowth_const_mul h1 _)),
    ellipticUmbilicWeightedIntegral_const_mul (-3)
        (fun a b => 1 * (I * ellipticUmbilicPotentialSlope 0 1 0 a b) *
        (I * ellipticUmbilicPotentialSlope 0 1 0 a b)),
    ellipticUmbilicWeightedIntegral_add (hasPolynomialGrowth_const_mul hx _)
        (hasPolynomialGrowth_const_mul h1 _),
    ellipticUmbilicWeightedIntegral_const_mul (2 * I * z)
        (fun a b => 1 * (I * ellipticUmbilicPotentialSlope 1 0 0 a b)),
    ellipticUmbilicWeightedIntegral_const_mul (-(x : ℂ)) (fun _ _ => 1)] at e
  rw [ellipticUmbilicWeightedIntegral_congr
      (W' := fun a b => (-1) *
      (ellipticUmbilicPotentialDerivA x y z a b + ellipticUmbilicPotentialDerivB x y z a b))
    (fun a b => ?_), ellipticUmbilicWeightedIntegral_const_mul (-1)
        (fun a b => ellipticUmbilicPotentialDerivA x y z a b +
        ellipticUmbilicPotentialDerivB x y z a b),
    ellipticUmbilicWeightedIntegral_derivS] at e
  · linear_combination -e
  · simp only [ellipticUmbilicPotentialSlope, ellipticUmbilicPotentialDerivA,
        ellipticUmbilicPotentialDerivB]; push_cast
    linear_combination (-(3 / 4) * (a - b) ^ 2 * I ^ 2 + 3 * (a ^ 2 + b ^ 2) / 2 + z * (a + b)) *
      I_sq

/-- The hyperbolic umbilic equation from `Φ_s^{(H)}` (DLMF 36.10.15, and 36.10.11–36.10.12):
`3 ∂²Ψ^{(H)}/∂x² + iz ∂Ψ^{(H)}/∂y - xΨ^{(H)} = 0`. -/
@[dlmf 36.10.E15, dlmf 36.10.E11, dlmf 36.10.E12]
theorem hyperbolicUmbilicIntegral_pde_x (x y z : ℝ) :
    3 * iteratedDeriv 2 (fun s => hyperbolicUmbilicIntegral s y z) x +
      I * z * deriv (fun t => hyperbolicUmbilicIntegral x t z) y -
      x * hyperbolicUmbilicIntegral x y z = 0 := by
  simp only [hyperbolicUmbilicIntegral_eq_moment, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_hyperbolicUmbilicMoment_x, deriv_hyperbolicUmbilicMoment_y]
  rw [(((hasDerivAt_hyperbolicUmbilicMoment_x x y z 1 0).const_mul I)).deriv]
  simp only [Nat.reduceAdd, zero_add]
  linear_combination (-1 : ℂ) * hyperbolicUmbilicMoment_relation_s x y z +
    (3 * hyperbolicUmbilicMoment x y z 2 0 + (z : ℂ) * hyperbolicUmbilicMoment x y z 0 1) * I_sq

/-- The hyperbolic umbilic equation from `Φ_t^{(H)}` (DLMF 36.10.16, and 36.10.11–36.10.12):
`3 ∂²Ψ^{(H)}/∂y² + iz ∂Ψ^{(H)}/∂x - yΨ^{(H)} = 0`. -/
@[dlmf 36.10.E16, dlmf 36.10.E11, dlmf 36.10.E12]
theorem hyperbolicUmbilicIntegral_pde_y (x y z : ℝ) :
    3 * iteratedDeriv 2 (fun t => hyperbolicUmbilicIntegral x t z) y +
      I * z * deriv (fun s => hyperbolicUmbilicIntegral s y z) x -
      y * hyperbolicUmbilicIntegral x y z = 0 := by
  simp only [hyperbolicUmbilicIntegral_eq_moment, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_hyperbolicUmbilicMoment_x, deriv_hyperbolicUmbilicMoment_y]
  rw [(((hasDerivAt_hyperbolicUmbilicMoment_y x y z 0 1).const_mul I)).deriv]
  simp only [Nat.reduceAdd, zero_add]
  linear_combination (-1 : ℂ) * hyperbolicUmbilicMoment_relation_t x y z +
    (3 * hyperbolicUmbilicMoment x y z 0 2 + (z : ℂ) * hyperbolicUmbilicMoment x y z 1 0) * I_sq

/-- The `z`-derivative of the elliptic umbilic integral (DLMF 36.10.17):
`i ∂Ψ^{(E)}/∂z = ∂²Ψ^{(E)}/∂x² + ∂²Ψ^{(E)}/∂y²`. -/
@[dlmf 36.10.E17]
theorem ellipticUmbilicIntegral_pde_z (x y z : ℝ) :
    I * deriv (fun w => ellipticUmbilicIntegral x y w) z =
      iteratedDeriv 2 (fun s => ellipticUmbilicIntegral s y z) x +
        iteratedDeriv 2 (fun t => ellipticUmbilicIntegral x t z) y := by
  have h1 := hasPolynomialGrowth_const (1 : ℂ)
  simp only [← ellipticUmbilicWeightedIntegral_one, iteratedDeriv_succ, iteratedDeriv_zero,
      deriv_ellipticUmbilicWeightedIntegral_x h1,
    deriv_ellipticUmbilicWeightedIntegral_y h1, deriv_ellipticUmbilicWeightedIntegral_z h1,
        deriv_ellipticUmbilicWeightedIntegral_x (hasPolynomialGrowth_mul_I_mul_slope h1 1 0 0),
    deriv_ellipticUmbilicWeightedIntegral_y (hasPolynomialGrowth_mul_I_mul_slope h1 0 1 0)]
  rw [← ellipticUmbilicWeightedIntegral_const_mul,
      ← ellipticUmbilicWeightedIntegral_add
      (hasPolynomialGrowth_mul_I_mul_slope (hasPolynomialGrowth_mul_I_mul_slope h1 1 0 0) 1 0 0)
    (hasPolynomialGrowth_mul_I_mul_slope (hasPolynomialGrowth_mul_I_mul_slope h1 0 1 0) 0 1 0)]
  refine ellipticUmbilicWeightedIntegral_congr (fun a b => ?_) x y z
  simp only [ellipticUmbilicPotentialSlope]; push_cast
  linear_combination (-I ^ 2 * (a - b) ^ 2 / 4) * I_sq

/-- The `z`-derivative of the hyperbolic umbilic integral (DLMF 36.10.18):
`i ∂Ψ^{(H)}/∂z = ∂²Ψ^{(H)}/∂x∂y`. -/
@[dlmf 36.10.E18]
theorem hyperbolicUmbilicIntegral_pde_z (x y z : ℝ) :
    I * deriv (fun w => hyperbolicUmbilicIntegral x y w) z =
      deriv (fun s => deriv (fun t => hyperbolicUmbilicIntegral s t z) y) x := by
  simp only [hyperbolicUmbilicIntegral_eq_moment]
  have hy : ∀ s, deriv (fun t => hyperbolicUmbilicMoment s t z 0 0) y =
      I * hyperbolicUmbilicMoment s y z 0 1 := fun s =>
    (hasDerivAt_hyperbolicUmbilicMoment_y s y z 0 0).deriv
  simp only [hy]
  rw [((hasDerivAt_hyperbolicUmbilicMoment_x x y z 0 1).const_mul I).deriv,
    (hasDerivAt_hyperbolicUmbilicMoment_z x y z 0 0).deriv]

end DLMF.CoalescingSaddles

end
