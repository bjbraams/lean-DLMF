/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Ratio and coordinate maps at a real simple turning point

The real Liouville maps at a simple zero `x₀` of `f(x) = (x - x₀) F(x)` with `F > 0`, used by
`DLMFMathlib.Analysis.ODE.TurningPointCoordinates`. The simple-zero coordinate is an actual
weighted integral of the positive factor `F`, including its removable ratio at the turning point.
The real normalization uses the exact square-root moment, and the positive weighted primitive and
its Euler identity give real regularity through the turning point. Source: Olver, *Asymptotics
and Special Functions*, Chapter 11, Lemma 3.1, p. 399.

## Main definitions

* `ODE.RealTurningPoint.ratio`: the removable ratio `zeta(x)/(x-x0)`, with the positive real
  branch when `F > 0`.
* `ODE.RealTurningPoint.coordinate`: the increasing real turning-point coordinate.
* `ODE.RealTurningPoint.scale`: the positive scale `h = f/zeta`, extended through the turning
  point.
* `ODE.RealTurningPoint.amplitude`: the Liouville amplitude `h^(-1/4)` with positive real branch.
* `ODE.RealTurningPoint.perturbation`: the transformed perturbation at `zeta(x)`, by the
  nonsingular amplitude formula.

## Main results

* `ODE.RealTurningPoint.values_at_turningPoint`: the coordinate normalization at the turning
  point.
* `ODE.RealTurningPoint.regularity`: the ratio, scale and amplitude are `C²` through the turning
  point, and the coordinate has positive derivative `sqrt(h)`.
* `ODE.RealTurningPoint.coordinate_integrals`: both signed integral definitions agree with the
  removable coordinate.
* `ODE.RealTurningPoint.inverse_properties`: the coordinate has a differentiable inverse on its
  open image.
* `ODE.RealTurningPoint.continuousOn_perturbation`: the transformed perturbation is continuous,
  including at the turning point.

-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Real Topology Interval

namespace ODE.RealTurningPoint

open MeasureTheory

/-- The removable ratio `zeta(x)/(x-x0)` for `f(x)=(x-x0)*F(x)`, with the
positive real branch when `F>0`. Olver, Chapter 11, Lemma 3.1, p. 399. -/
def ratio (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * ∫ t : ℝ in 0..1,
    Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))) ^ (2 / 3 : ℝ)

/-- The defining weighted integral of the removable ratio. -/
theorem ratio_def (F : ℝ → ℝ) (x₀ x : ℝ) : ratio F x₀ x =
    ((3 / 2 : ℝ) * ∫ t : ℝ in 0..1,
      Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))) ^ (2 / 3 : ℝ) := rfl

/-- The increasing real turning-point coordinate. Olver, Chapter 11,
Lemma 3.1, p. 399. -/
def coordinate (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ := (x - x₀) * ratio F x₀ x

/-- The coordinate is the linear factor times its removable positive ratio. -/
theorem coordinate_def (F : ℝ → ℝ) (x₀ x : ℝ) :
    coordinate F x₀ x = (x - x₀) * ratio F x₀ x := rfl

/-- The turning point maps to zero. -/
@[simp] theorem coordinate_self (F : ℝ → ℝ) (x₀ : ℝ) : coordinate F x₀ x₀ = 0 := by
  simp [coordinate]

/-- The positive scale `h=f/zeta`, extended through the turning point.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
def scale (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ := F x / ratio F x₀ x

/-- The defining removable scale. -/
theorem scale_def (F : ℝ → ℝ) (x₀ x : ℝ) : scale F x₀ x = F x / ratio F x₀ x := rfl

/-- The Liouville amplitude `h^(-1/4)` with positive real branch.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
def amplitude (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ := scale F x₀ x ^ (-1 / 4 : ℝ)

/-- The defining positive-branch amplitude. -/
theorem amplitude_def (F : ℝ → ℝ) (x₀ x : ℝ) :
    amplitude F x₀ x = scale F x₀ x ^ (-1 / 4 : ℝ) := rfl

/-- The transformed perturbation evaluated at `zeta(x)`, using the nonsingular
amplitude formula rather than cancellation of apparent poles.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
def perturbation (F : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) : ℂ :=
  (g x - (deriv (deriv (amplitude F x₀)) x / amplitude F x₀ x : ℝ)) / scale F x₀ x

/-- The defining nonsingular transformed perturbation. -/
theorem perturbation_def (F : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) :
    perturbation F g x₀ x =
      (g x - (deriv (deriv (amplitude F x₀)) x / amplitude F x₀ x : ℝ)) / scale F x₀ x := rfl

/-- The exact coordinate normalization at the turning point.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem values_at_turningPoint {F : ℝ → ℝ} {x₀ : ℝ} (hF : 0 < F x₀) :
    ratio F x₀ x₀ = F x₀ ^ (1 / 3 : ℝ) ∧
    scale F x₀ x₀ = F x₀ ^ (2 / 3 : ℝ) ∧
    amplitude F x₀ x₀ = F x₀ ^ (-1 / 6 : ℝ) := by
  have hI : (∫ t : ℝ in 0..1, Real.sqrt t) = 2 / 3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hr : ratio F x₀ x₀ = F x₀ ^ (1 / 3 : ℝ) := by
    simp only [ratio, sub_self, mul_zero, add_zero, intervalIntegral.integral_mul_const, hI]
    have hc : (3 / 2 : ℝ) * (2 / 3 * Real.sqrt (F x₀)) = Real.sqrt (F x₀) := by ring
    rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_mul hF.le]
    norm_num
  have hs : scale F x₀ x₀ = F x₀ ^ (2 / 3 : ℝ) := by
    rw [scale, hr]
    calc
      F x₀ / F x₀ ^ (1 / 3 : ℝ) = F x₀ ^ (1 : ℝ) / F x₀ ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_one]
      _ = F x₀ ^ (2 / 3 : ℝ) := by rw [← Real.rpow_sub hF]; norm_num
  refine ⟨hr, hs, ?_⟩
  rw [amplitude, hs, ← Real.rpow_mul hF.le]
  norm_num

/-- The positive turning-point factor gives a strictly positive square-root moment. -/
theorem integral_sqrt_mul_sqrt_pos {D : Set ℝ} (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContinuousOn F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {x : ℝ} (hx : x ∈ D) :
    0 < ∫ t : ℝ in 0..1, Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀))) := by
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x₀ + t * (x - x₀) ∈ D := by
    have hm := hconvex hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hm using 1; simp only [smul_eq_mul]; ring
  have hc : ContinuousOn (fun t : ℝ => Real.sqrt t *
      Real.sqrt (F (x₀ + t * (x - x₀)))) (Icc 0 1) :=
    Real.continuous_sqrt.continuousOn.mul
      ((hF.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        hmem).sqrt)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc (by norm_num)) _ (by norm_num)
  intro t ht
  exact mul_pos (Real.sqrt_pos.mpr ht.1) (Real.sqrt_pos.mpr
    (hpositive _ (hmem t ⟨ht.1.le, ht.2.le⟩)))

/-- The removable turning-point ratio is positive on a convex interval of positive data. -/
theorem ratio_pos {D : Set ℝ} (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContinuousOn F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {x : ℝ} (hx : x ∈ D) :
    0 < ratio F x₀ x := by
  apply Real.rpow_pos_of_pos
  exact mul_pos (by norm_num) (integral_sqrt_mul_sqrt_pos hconvex hx₀ hF hpositive hx)

/-- The square-root moment retains every real differentiability order of its positive data. -/
theorem contDiffOn_integral_sqrt_mul_sqrt {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) {n : ℕ∞} (hF : ContDiffOn ℝ n F D)
    (hpositive : ∀ x ∈ D, 0 < F x) : ContDiffOn ℝ n
      (fun x => ∫ t : ℝ in 0..1,
        Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))) D := by
  let S := (fun y : ℝ => x₀ + y) ⁻¹' D
  have hS : IsOpen S := hD.preimage (continuous_const.add continuous_id)
  have hstar : StarConvex ℝ 0 S := by
    have ht : StarConvex ℝ (x₀ + 0) D := by
      simpa only [add_zero] using hconvex.starConvex hx₀
    exact ht.preimage_add_right
  let h : ℝ → ℝ := fun y => Real.sqrt (F (x₀ + y))
  have hC : ContDiffOn ℝ n h S :=
    (hF.sqrt (fun x hx => (hpositive x hx).ne')).comp
      (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx)
  have hi := contDiffOn_weightedRayPrimitive (by norm_num : -1 < (1 / 2 : ℝ)) hS hstar hC
  have hc : ContDiffOn ℝ n (fun x => weightedRayPrimitive (1 / 2 : ℝ) h (x - x₀)) D :=
    hi.comp (contDiff_id.sub contDiff_const).contDiffOn (fun x hx => by
      have he : x₀ + (x - x₀) = x := by ring
      simpa only [S, mem_preimage, he] using hx)
  have hJ : (fun x => weightedRayPrimitive (1 / 2 : ℝ) h (x - x₀)) =
      fun x => ∫ t : ℝ in 0..1,
        Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀))) := by
    funext x
    simp only [weightedRayPrimitive, h, Real.sqrt_eq_rpow, smul_eq_mul]
  rw [hJ] at hc
  exact hc

/-- The removable ratio has every real differentiability order of its positive data. -/
theorem contDiffOn_ratio {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) {n : ℕ∞} (hF : ContDiffOn ℝ n F D)
    (hpositive : ∀ x ∈ D, 0 < F x) : ContDiffOn ℝ n (ratio F x₀) D := by
  have hj := contDiffOn_const.mul (contDiffOn_integral_sqrt_mul_sqrt hD hconvex hx₀ hF hpositive)
    (f := fun _ => (3 / 2 : ℝ))
  exact hj.rpow_const_of_ne (fun x hx =>
    (mul_pos (by norm_num : (0 : ℝ) < 3 / 2)
      (integral_sqrt_mul_sqrt_pos hconvex hx₀ hF.continuousOn hpositive hx)).ne')

/-- The real turning-point coordinate has the positive Liouville derivative. -/
theorem hasDerivAt_coordinate {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 1 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {x : ℝ} (hx : x ∈ D) :
    HasDerivAt (coordinate F x₀) (Real.sqrt (scale F x₀ x)) x := by
  let J : ℝ → ℝ := fun x => (3 / 2 : ℝ) * ∫ t : ℝ in 0..1,
    Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))
  have hJ : ContDiffOn ℝ 1 J D :=
    contDiffOn_const.mul (contDiffOn_integral_sqrt_mul_sqrt hD hconvex hx₀ hF hpositive)
  have hJpos : 0 < J x :=
    mul_pos (by norm_num) (integral_sqrt_mul_sqrt_pos hconvex hx₀ hF.continuousOn hpositive hx)
  let S := (fun y : ℝ => x₀ + y) ⁻¹' D
  let h : ℝ → ℝ := fun y => Real.sqrt (F (x₀ + y))
  have hS : IsOpen S := hD.preimage (continuous_const.add continuous_id)
  have hstar : StarConvex ℝ 0 S := by
    have ht : StarConvex ℝ (x₀ + 0) D := by
      simpa only [add_zero] using hconvex.starConvex hx₀
    exact ht.preimage_add_right
  have hC1 : ContDiffOn ℝ 1 h S :=
    (hF.sqrt (fun y hy => (hpositive y hy).ne')).comp
      (contDiff_const.add contDiff_id).contDiffOn (fun _ hy => hy)
  have hC : ContinuousOn h S := hC1.continuousOn
  have hJeq : J = fun x => (3 / 2 : ℝ) *
      weightedRayPrimitive (1 / 2 : ℝ) h (x - x₀) := by
    funext y
    simp only [J, h, weightedRayPrimitive, Real.sqrt_eq_rpow, smul_eq_mul]
  have hshift : x₀ + (x - x₀) = x := by ring
  have hxS : x - x₀ ∈ S := by simpa only [S, mem_preimage, hshift] using hx
  have hEuler : (x - x₀) * deriv J x + (3 / 2 : ℝ) * J x =
      (3 / 2 : ℝ) * Real.sqrt (F x) := by
    by_cases hxx₀ : x = x₀
    · subst x
      rw [hJeq]
      simp only [sub_self, zero_mul, zero_add, weightedRayPrimitive_zero (by norm_num :
        -1 < (1 / 2 : ℝ)), h, add_zero, smul_eq_mul]
      norm_num
      ring
    · have hx0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
      have hi := ((contDiffOn_weightedRayPrimitive
        (by norm_num : -1 < (1 / 2 : ℝ)) hS hstar hC1) _ hxS).contDiffAt (hS.mem_nhds hxS)
      have hd := (hi.differentiableAt one_ne_zero |>.hasDerivAt |>.comp x
        ((hasDerivAt_id x).sub_const x₀)).const_mul (3 / 2 : ℝ)
      have hdJ : deriv J x = (3 / 2 : ℝ) *
          deriv (weightedRayPrimitive (1 / 2 : ℝ) h) (x - x₀) := by
        rw [hJeq]
        simpa only [id_eq, mul_one, Function.comp_def] using hd.deriv
      have he := weightedRayPrimitive_differential_equation
        (by norm_num : -1 < (1 / 2 : ℝ)) hS hstar hC hxS hx0
      simp only [smul_eq_mul, h, hshift] at he
      rw [hdJ, hJeq]
      norm_num at he ⊢
      nlinarith [he]
  have hdJ := ((hJ x hx).contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero
  have hd := ((hasDerivAt_id x).sub_const x₀).mul
    (hdJ.hasDerivAt.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hJpos.ne'))
  have hp : J x ^ (2 / 3 : ℝ) = J x ^ (-1 / 3 : ℝ) * J x := by
    rw [← Real.rpow_add_one hJpos.ne']
    norm_num
  have hv : 1 * J x ^ (2 / 3 : ℝ) + (x - x₀) *
      (deriv J x * (2 / 3 : ℝ) * J x ^ ((2 / 3 : ℝ) - 1)) =
      Real.sqrt (scale F x₀ x) := by
    rw [hp]
    have hpow : (2 / 3 : ℝ) - 1 = -1 / 3 := by norm_num
    rw [hpow]
    calc
      _ = (2 / 3 : ℝ) * J x ^ (-1 / 3 : ℝ) *
          ((x - x₀) * deriv J x + (3 / 2 : ℝ) * J x) := by ring
      _ = J x ^ (-1 / 3 : ℝ) * Real.sqrt (F x) := by rw [hEuler]; ring
      _ = Real.sqrt (scale F x₀ x) := by
        have hr : ratio F x₀ x = J x ^ (2 / 3 : ℝ) := rfl
        have hsqrt : Real.sqrt (J x ^ (2 / 3 : ℝ)) = J x ^ (1 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hJpos.le]
          norm_num
        rw [scale, hr, Real.sqrt_div (hpositive x hx).le, hsqrt]
        rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hJpos.le]
        exact (div_eq_inv_mul _ _).symm
  simp only [id_eq] at hd
  rw [hv] at hd
  exact hd

/-- The ratio, scale and amplitude have two continuous derivatives through the
turning point, and the coordinate has positive derivative `sqrt(h)`.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem regularity {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) :
    ContDiffOn ℝ 2 (ratio F x₀) D ∧ ContDiffOn ℝ 2 (scale F x₀) D ∧
    ContDiffOn ℝ 2 (amplitude F x₀) D ∧ ContDiffOn ℝ 3 (coordinate F x₀) D ∧
    ∀ x ∈ D, 0 < ratio F x₀ x ∧ 0 < scale F x₀ x ∧ 0 < amplitude F x₀ x ∧
      deriv (coordinate F x₀) x = Real.sqrt (scale F x₀ x) ∧
      coordinate F x₀ x * scale F x₀ x = (x - x₀) * F x := by
  have hrpos (x : ℝ) (hx : x ∈ D) :=
    ratio_pos hconvex hx₀ hF.continuousOn hpositive hx
  have hspos (x : ℝ) (hx : x ∈ D) : 0 < scale F x₀ x := div_pos (hpositive x hx) (hrpos x hx)
  have hr : ContDiffOn ℝ 2 (ratio F x₀) D := contDiffOn_ratio hD hconvex hx₀ hF hpositive
  have hs : ContDiffOn ℝ 2 (scale F x₀) D := hF.div hr (fun x hx => (hrpos x hx).ne')
  have ha : ContDiffOn ℝ 2 (amplitude F x₀) D :=
    hs.rpow_const_of_ne (fun x hx => (hspos x hx).ne')
  have hd (x : ℝ) (hx : x ∈ D) :=
    hasDerivAt_coordinate hD hconvex hx₀ (hF.of_le (by norm_num)) hpositive hx
  have hc : ContDiffOn ℝ 3 (coordinate F x₀) D := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hD (n := 2)).mpr ⟨?_, by simp, ?_⟩
    · intro x hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · exact (hs.sqrt (fun x hx => (hspos x hx).ne')).congr (fun x hx => (hd x hx).deriv)
  refine ⟨hr, hs, ha, hc, fun x hx => ⟨hrpos x hx, hspos x hx,
    Real.rpow_pos_of_pos (hspos x hx) _, (hd x hx).deriv, ?_⟩⟩
  dsimp only [coordinate, scale]
  field_simp [(hrpos x hx).ne']

/-- Both signed integral definitions agree with the single removable coordinate.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem coordinate_integrals {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {x : ℝ} (hx : x ∈ D) :
    (x₀ ≤ x → (2 / 3 : ℝ) * coordinate F x₀ x ^ (3 / 2 : ℝ) =
      ∫ t in x₀..x, Real.sqrt ((t - x₀) * F t)) ∧
    (x ≤ x₀ → (2 / 3 : ℝ) * (-coordinate F x₀ x) ^ (3 / 2 : ℝ) =
      ∫ t in x..x₀, Real.sqrt (-(t - x₀) * F t)) := by
  let I : ℝ := ∫ t : ℝ in 0..1,
    Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))
  let J : ℝ := (3 / 2 : ℝ) * I
  have hr := (regularity hD hconvex hx₀ hF hpositive).2.2.2.2 x hx |>.1
  have hJpos : 0 < J :=
    mul_pos (by norm_num) (integral_sqrt_mul_sqrt_pos hconvex hx₀ hF.continuousOn hpositive hx)
  have hpow (y : ℝ) (hy : 0 ≤ y) : (2 / 3 : ℝ) * (y * ratio F x₀ x) ^ (3 / 2 : ℝ) =
      y * Real.sqrt y * I := by
    rw [Real.mul_rpow hy hr.le]
    have hratio : ratio F x₀ x = J ^ (2 / 3 : ℝ) := rfl
    rw [hratio, ← Real.rpow_mul hJpos.le]
    have hmul : (2 / 3 : ℝ) * (3 / 2) = 1 := by norm_num
    rw [hmul, Real.rpow_one]
    have hypow : y ^ (3 / 2 : ℝ) = Real.sqrt y * y := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hy (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0)]
      norm_num
    rw [hypow]
    dsimp only [J]
    ring
  constructor
  · intro hle
    rw [coordinate, hpow _ (sub_nonneg.mpr hle)]
    have hs := intervalIntegral.smul_integral_comp_mul_add
      (fun t : ℝ => Real.sqrt ((t - x₀) * F t)) (x - x₀) x₀ (a := 0) (b := 1)
    have hb : (x - x₀) * 1 + x₀ = x := by ring
    simp only [mul_zero, zero_add, hb, smul_eq_mul] at hs
    rw [← hs]
    have he : (∫ t : ℝ in 0..1,
        Real.sqrt (((x - x₀) * t + x₀ - x₀) * F ((x - x₀) * t + x₀))) =
        Real.sqrt (x - x₀) * I := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := (by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht : t ∈ Icc 0 1).1
      have harg : (x - x₀) * t + x₀ = x₀ + t * (x - x₀) := by ring
      have hfactor : (x - x₀) * t + x₀ - x₀ = (x - x₀) * t := by ring
      dsimp only
      rw [hfactor, Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hle) ht0),
        Real.sqrt_mul (sub_nonneg.mpr hle), harg]
      ring
    rw [he]
    ring
  · intro hle
    have hz : -coordinate F x₀ x = (x₀ - x) * ratio F x₀ x := by rw [coordinate]; ring
    rw [hz, hpow _ (sub_nonneg.mpr hle)]
    have hs := intervalIntegral.smul_integral_comp_mul_add
      (fun t : ℝ => Real.sqrt (-(t - x₀) * F t)) (x - x₀) x₀ (a := 0) (b := 1)
    have hb : (x - x₀) * 1 + x₀ = x := by ring
    simp only [mul_zero, zero_add, hb, smul_eq_mul] at hs
    rw [intervalIntegral.integral_symm, ← hs]
    have he : (∫ t : ℝ in 0..1,
        Real.sqrt (-((x - x₀) * t + x₀ - x₀) * F ((x - x₀) * t + x₀))) =
        Real.sqrt (x₀ - x) * I := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := (by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht : t ∈ Icc 0 1).1
      have harg : (x - x₀) * t + x₀ = x₀ + t * (x - x₀) := by ring
      have hfactor : -((x - x₀) * t + x₀ - x₀) = (x₀ - x) * t := by ring
      dsimp only
      rw [hfactor, Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hle) ht0),
        Real.sqrt_mul (sub_nonneg.mpr hle), harg]
      ring
    rw [he]
    ring

/-- The coordinate has a differentiable inverse on its open image, with positive
inverse derivative. Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem inverse_properties {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) :
    let zeta := coordinate F x₀
    let X := Function.invFunOn zeta D
    StrictMonoOn zeta D ∧ (∀ x ∈ D, X (zeta x) = x) ∧
      (∀ y ∈ zeta '' D, X y ∈ D ∧ zeta (X y) = y) ∧ ContDiffOn ℝ 2 X (zeta '' D) ∧
      ∀ y ∈ zeta '' D, deriv X y = (Real.sqrt (scale F x₀ (X y)))⁻¹ := by
  let zeta := coordinate F x₀
  let X := Function.invFunOn zeta D
  have hreg := regularity hD hconvex hx₀ hF hpositive
  have hmono : StrictMonoOn zeta D := strictMonoOn_of_deriv_pos hconvex
    hreg.2.2.2.1.continuousOn (fun x hx => by
      have hh := hreg.2.2.2.2 x (interior_subset hx)
      rw [hh.2.2.2.1]
      exact Real.sqrt_pos.mpr hh.2.1)
  have hleft : ∀ x ∈ D, X (zeta x) = x := hmono.injOn.leftInvOn_invFunOn
  have hright : ∀ y ∈ zeta '' D, X y ∈ D ∧ zeta (X y) = y := by
    intro y hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hlocal (x : ℝ) (hx : x ∈ D) : ContDiffAt ℝ 2 X (zeta x) ∧
      HasDerivAt X (Real.sqrt (scale F x₀ x))⁻¹ (zeta x) := by
    have hp := hreg.2.2.2.2 x hx
    have hd := hasDerivAt_coordinate hD hconvex hx₀ (hF.of_le (by norm_num)) hpositive hx
    have hne : Real.sqrt (scale F x₀ x) ≠ 0 := (Real.sqrt_pos.mpr hp.2.1).ne'
    have hc : ContDiffAt ℝ 2 zeta x :=
      ((hreg.2.2.2.1.of_le (by norm_num)) x hx).contDiffAt (hD.mem_nhds hx)
    have hs := hc.hasStrictDerivAt hd (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have hf := hs.hasStrictFDerivAt_equiv hne
    let p := hf.toOpenPartialHomeomorph zeta
    let r : ℝ → ℝ := p.symm
    have hbase : r (zeta x) = x := hf.localInverse_apply_image
    have hrcont : ContinuousAt r (zeta x) := hf.localInverse_continuousAt
    have hpbase : p.symm (zeta x) = x := hbase
    have hpcoe : (p : ℝ → ℝ) = zeta := rfl
    have hReq : X =ᶠ[𝓝 (zeta x)] r := by
      have hrD : ∀ᶠ y in 𝓝 (zeta x), r y ∈ D :=
        hrcont.eventually (by
          rw [hbase]
          exact eventually_mem_set.mpr (hD.mem_nhds hx))
      filter_upwards [hf.eventually_right_inverse, hrD] with y hy hyD
      have hex : ∃ a ∈ D, zeta a = y := ⟨r y, hyD, hy⟩
      exact hmono.injOn (Function.invFunOn_mem hex) hyD
        ((Function.invFunOn_eq hex).trans hy.symm)
    have hrC : ContDiffAt ℝ 2 r (zeta x) := p.contDiffAt_symm_deriv hne
      hf.image_mem_toOpenPartialHomeomorph_target (by simpa only [hpbase, hpcoe] using hd)
      (by simpa only [hpbase, hpcoe] using hc)
    have hrder : HasDerivAt r (Real.sqrt (scale F x₀ x))⁻¹ (zeta x) :=
      hs.to_localInverse hne |>.hasDerivAt
    exact ⟨hrC.congr_of_eventuallyEq hReq, hrder.congr_of_eventuallyEq hReq⟩
  refine ⟨hmono, hleft, hright, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact (hlocal x hx).1.contDiffWithinAt
  · rintro y ⟨x, hx, rfl⟩
    have hid : Function.invFunOn (coordinate F x₀) D (coordinate F x₀ x) = x := hleft x hx
    rw [hid]
    exact (hlocal x hx).2.deriv

/-- The transformed perturbation is continuous both in the original variable and
in the turning-point variable, including zero. Olver, Chapter 11,
Lemma 3.1, p. 399. -/
theorem continuousOn_perturbation {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {g : ℝ → ℂ} (hg : ContinuousOn g D) :
    ContinuousOn (perturbation F g x₀) D ∧
      ContinuousOn (fun y => perturbation F g x₀ (Function.invFunOn (coordinate F x₀) D y))
        (coordinate F x₀ '' D) := by
  have hreg := regularity hD hconvex hx₀ hF hpositive
  have hA1 : ContDiffOn ℝ 1 (deriv (amplitude F x₀)) D :=
    hreg.2.2.1.deriv_of_isOpen hD (by norm_num)
  have hA2 : ContinuousOn (deriv (deriv (amplitude F x₀))) D :=
    hA1.continuousOn_deriv_of_isOpen hD (by norm_num)
  have hquot := hA2.div hreg.2.2.1.continuousOn
    (fun x hx => (hreg.2.2.2.2 x hx).2.2.1.ne')
  have hc : ContinuousOn (perturbation F g x₀) D :=
    (hg.sub (Complex.continuous_ofReal.comp_continuousOn hquot)).div
      (Complex.continuous_ofReal.comp_continuousOn hreg.2.1.continuousOn)
      (fun x hx => Complex.ofReal_ne_zero.mpr (hreg.2.2.2.2 x hx).2.1.ne')
  have hinv := inverse_properties hD hconvex hx₀ hF hpositive
  exact ⟨hc, hc.comp hinv.2.2.2.1.continuousOn
    (fun y hy => (hinv.2.2.1 y hy).1)⟩

/-- Away from the turning point the nonsingular perturbation is the displayed
formula with its apparent double poles. Olver, Chapter 11,
Lemma 3.1, p. 399. -/
theorem perturbation_eq_away {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) (g : ℝ → ℂ) {x : ℝ} (hx : x ∈ D) (hxx₀ : x ≠ x₀) :
    let f := fun t => (t - x₀) * F t
    let zeta := coordinate F x₀ x
    perturbation F g x₀ x = (zeta / f x : ℝ) * g x +
      (5 / (16 * zeta ^ 2) + zeta *
        (4 * f x * deriv (deriv f) x - 5 * deriv f x ^ 2) / (16 * f x ^ 3) : ℝ) := by
  let f : ℝ → ℝ := fun t => (t - x₀) * F t
  let S := scale F x₀
  let A := amplitude F x₀
  let zeta := coordinate F x₀
  have hr := regularity hD hconvex hx₀ hF hpositive
  have hS : ContDiffAt ℝ 2 S x := (hr.2.1 x hx).contDiffAt (hD.mem_nhds hx)
  have hz : ContDiffAt ℝ 2 zeta x :=
    ((hr.2.2.2.1.of_le (by norm_num)) x hx).contDiffAt (hD.mem_nhds hx)
  have hp := hr.2.2.2.2 x hx
  have hSpos : 0 < S x := hp.2.1
  have hApos : 0 < A x := hp.2.2.1
  have hz0 : zeta x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxx₀) hp.1.ne'
  have hzd : deriv zeta x = Real.sqrt (S x) := hp.2.2.2.1
  have hSdiff := hS.differentiableAt (by norm_num)
  have hzeq : deriv zeta =ᶠ[𝓝 x] (fun t => Real.sqrt (S t)) :=
    Filter.eventually_of_mem (hD.mem_nhds hx) fun t ht => (hr.2.2.2.2 t ht).2.2.2.1
  have hzd2 : deriv (deriv zeta) x = deriv S x / (2 * Real.sqrt (S x)) := by
    rw [hzeq.deriv_eq]
    exact (hSdiff.hasDerivAt.sqrt hSpos.ne').deriv
  have hAsecond : deriv (deriv A) x =
      (5 * deriv S x ^ 2 / (16 * S x ^ 2) - deriv (deriv S) x / (4 * S x)) * A x := by
    calc
      _ = (((-1 / 4 : ℝ) * ((-1 / 4 : ℝ) - 1) * deriv S x ^ 2 / S x ^ 2 +
          (-1 / 4 : ℝ) * deriv (deriv S) x / S x) * S x ^ (-1 / 4 : ℝ)) :=
        Real.deriv_deriv_rpow_const_comp hS hSpos.ne'
      _ = _ := by dsimp only [A, amplitude, S]; ring
  have hfeq : f =ᶠ[𝓝 x] (fun t => zeta t * S t) :=
    Filter.eventually_of_mem (hD.mem_nhds hx) fun t ht => (hr.2.2.2.2 t ht).2.2.2.2.symm
  have hfnorm : f x = zeta x * S x := hp.2.2.2.2.symm
  have hfd : deriv f x = deriv zeta x * S x + zeta x * deriv S x := by
    rw [hfeq.deriv_eq]
    simpa only [Pi.mul_def] using
      ((hz.differentiableAt (by norm_num)).hasDerivAt.mul hSdiff.hasDerivAt).deriv
  have hprod := deriv_deriv_smul_scomp hz contDiffAt_id hS
  have hfd2 : deriv (deriv f) x = zeta x * deriv (deriv S) x +
      2 * deriv zeta x * deriv S x + deriv (deriv zeta) x * S x := by
    rw [hfeq.deriv.deriv_eq]
    simpa only [deriv_id', deriv_const', id_eq, smul_eq_mul, one_pow, mul_one, mul_zero,
      add_zero] using hprod
  have hcorrection : -(deriv (deriv A) x / A x) / S x =
      5 / (16 * zeta x ^ 2) + zeta x *
        (4 * f x * deriv (deriv f) x - 5 * deriv f x ^ 2) / (16 * f x ^ 3) := by
    simp only [hAsecond, hfd, hfd2, hzd2, hzd, hfnorm]
    have hs := Real.sq_sqrt hSpos.le
    have hs0 := (Real.sqrt_pos.mpr hSpos).ne'
    generalize Real.sqrt (S x) = s at *
    simp only [← hs]
    field_simp
    ring
  have hratio : zeta x / f x = 1 / S x := by rw [hfnorm]; field_simp
  dsimp only [A, S, zeta, f] at hcorrection hratio
  dsimp only
  rw [← hcorrection, hratio]
  have hAc : (amplitude F x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hApos.ne'
  have hSc : (scale F x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSpos.ne'
  simp only [perturbation, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
  field_simp
  ring

end ODE.RealTurningPoint

end
