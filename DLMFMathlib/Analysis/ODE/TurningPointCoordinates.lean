/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Set.Function
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Liouville coordinates at simple zeros and poles

The real simple-zero coordinate is an actual weighted integral of the positive
factor `F=f/(x-x0)`, including its removable ratio at the turning point. Analytic
local coordinates also retain the simple-pole normalization and transformed
double-pole coefficient. Source: Olver, *Asymptotics and Special Functions*,
Chapter 10, §1, pp. 362–363; Chapter 11, Lemma 3.1, p. 399;
Chapter 12, §2, pp. 438–440.
The real normalization uses the exact square-root moment. The positive weighted
primitive and its Euler identity give real regularity through the turning point.
A normalized complex power
near one constructs the local amplitude with the specified square-root branch.
Mathlib's inverse-function theorem identifies a supplied local right inverse with the
local inverse. Analytic divided slopes then remove the simple-pole perturbation's
apparent singularity without imposing any value on the totalized quotients there.
The analytic weighted Euler primitive constructs the simple-zero and simple-pole
coordinates, with every normalized complex power taken near one.
For real analytic simple-pole data, TauCeti's `AnalyticAt.intervalIntegral_comp`
gives the square-ray moment and `TauCeti.sqrtNearOne` fixes the normalized real root.
Mathlib's differentiation under the integral and fundamental theorem of calculus
give its Euler identity, including the reference point.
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

/-- The exact Liouville transformation through the real turning point.
It retains the continuous perturbation at zero without cancelling singular
fractions there. Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem transformed_equation {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) (g : ℝ → ℂ) (u : ℂ) {x : ℝ} (hx : x ∈ D)
    {W : ℝ → ℂ} (hW : ContDiffAt ℝ 2 W (coordinate F x₀ x)) :
    let w := fun t => (amplitude F x₀ t : ℂ) * W (coordinate F x₀ t)
    deriv (deriv w) x - (u ^ 2 * ((x - x₀) * F x : ℝ) + g x) * w x =
      (amplitude F x₀ x * scale F x₀ x : ℝ) *
        (deriv (deriv W) (coordinate F x₀ x) -
          (u ^ 2 * coordinate F x₀ x + perturbation F g x₀ x) * W (coordinate F x₀ x)) := by
  let S := scale F x₀
  let A := amplitude F x₀
  let zeta := coordinate F x₀
  have hr := regularity hD hconvex hx₀ hF hpositive
  have hS : ContDiffAt ℝ 2 S x := (hr.2.1 x hx).contDiffAt (hD.mem_nhds hx)
  have hA : ContDiffAt ℝ 2 A x := (hr.2.2.1 x hx).contDiffAt (hD.mem_nhds hx)
  have hz : ContDiffAt ℝ 2 zeta x :=
    ((hr.2.2.2.1.of_le (by norm_num)) x hx).contDiffAt (hD.mem_nhds hx)
  have hp := hr.2.2.2.2 x hx
  have hSpos : 0 < S x := hp.2.1
  have hApos : 0 < A x := hp.2.2.1
  have hzd : deriv zeta x = Real.sqrt (S x) := hp.2.2.2.1
  have hSdiff := hS.differentiableAt (by norm_num)
  have hApr := hSdiff.hasDerivAt.rpow_const (p := (-1 / 4 : ℝ)) (Or.inl hSpos.ne')
  have hpow : S x ^ ((-1 / 4 : ℝ) - 1) = S x ^ (-1 / 4 : ℝ) / S x := by
    rw [Real.rpow_sub hSpos, Real.rpow_one]
  have hAd : deriv A x = -(deriv S x) / (4 * S x) * A x := by
    have hAeq : A = fun t => S t ^ (-1 / 4 : ℝ) := rfl
    rw [hAeq, hApr.deriv, hpow]
    dsimp only [A, amplitude, S]
    ring
  have hzeq : deriv zeta =ᶠ[𝓝 x] (fun t => Real.sqrt (S t)) :=
    Filter.eventually_of_mem (hD.mem_nhds hx) fun t ht => (hr.2.2.2.2 t ht).2.2.2.1
  have hzd2 : deriv (deriv zeta) x = deriv S x / (2 * Real.sqrt (S x)) := by
    rw [hzeq.deriv_eq]
    exact (hSdiff.hasDerivAt.sqrt hSpos.ne').deriv
  have hcross : 2 * deriv A x * deriv zeta x + A x * deriv (deriv zeta) x = 0 := by
    rw [hAd, hzd, hzd2]
    have hs := Real.sq_sqrt hSpos.le
    have hs0 := (Real.sqrt_pos.mpr hSpos).ne'
    generalize Real.sqrt (S x) = s at *
    rw [← hs]
    field_simp
    ring
  have hww := deriv_deriv_smul_scomp hA hz hW
  rw [hcross, hzd, Real.sq_sqrt hSpos.le, zero_smul, add_zero] at hww
  have hwfn : (fun t => (amplitude F x₀ t : ℂ) * W (coordinate F x₀ t)) =
      fun t => A t • W (zeta t) := by
    funext t
    exact Complex.real_smul.symm
  dsimp only
  rw [hwfn, hww]
  have hnorm : (coordinate F x₀ x : ℂ) * (scale F x₀ x : ℂ) =
      ((x - x₀ : ℝ) : ℂ) * (F x : ℂ) := by
    exact_mod_cast hp.2.2.2.2
  have hAc : (amplitude F x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hApos.ne'
  have hSc : (scale F x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSpos.ne'
  dsimp only [A, S, zeta]
  simp only [Complex.real_smul, perturbation, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub]
  simp only [Complex.ofReal_sub] at hnorm
  rw [← hnorm]
  field_simp
  ring

end ODE.RealTurningPoint

namespace Complex

/-- A continuous local right inverse of a function with a nonzero strict derivative
is also a local left inverse, provided its base-point value is the inverse base point. -/
theorem _root_.HasStrictDerivAt.eventually_left_inverse_of_eventually_right_inverse
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f g : 𝕜 → 𝕜} {a : 𝕜} {f' : 𝕜} (hf : HasStrictDerivAt f f' a) (hne : f' ≠ 0)
    (hg : ContinuousAt g (f a)) (hga : g (f a) = a)
    (he : (fun y => f (g y)) =ᶠ[𝓝 (f a)] id) :
    (fun z => g (f z)) =ᶠ[𝓝 a] id := by
  let r := hf.localInverse f f' a hne
  have hr : (fun z => r (f z)) =ᶠ[𝓝 a] id := hf.eventually_left_inverse hne
  have hgr : g =ᶠ[𝓝 (f a)] r := by
    have ht : Tendsto g (𝓝 (f a)) (𝓝 a) := by simpa only [hga] using hg.tendsto
    filter_upwards [he, ht.eventually hr] with y hey hry
    rw [hey] at hry
    exact hry.symm
  filter_upwards [hf.hasDerivAt.continuousAt.tendsto.eventually hgr, hr] with z hzr hrz
  exact hzr.trans hrz

open MeasureTheory

/-- A nonvanishing analytic germ has a normalized analytic square root and a
normalized Euler primitive for every integrable real weight exponent. -/
theorem exists_analytic_normalized_euler_primitive {F : ℂ → ℂ} {z₀ : ℂ} {α : ℝ}
    (hF : AnalyticAt ℂ F z₀) (hF0 : F z₀ ≠ 0) (hα : -1 < α) :
    ∃ g J : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ AnalyticAt ℂ J z₀ ∧
      g z₀ = 1 ∧ J z₀ = 1 ∧
      (fun z => g z ^ 2) =ᶠ[𝓝 z₀] (fun z => F z / F z₀) ∧
      (fun z => (z - z₀) * deriv J z + ((α + 1 : ℝ) : ℂ) * J z)
        =ᶠ[𝓝 z₀] (fun z => ((α + 1 : ℝ) : ℂ) * g z) := by
  let g := fun z => (F z / F z₀) ^ (1 / 2 : ℂ)
  have hg : AnalyticAt ℂ g z₀ := (hF.div_const).cpow analyticAt_const
    (by simp [div_self hF0])
  have hg0 : g z₀ = 1 := by simp [g, div_self hF0]
  let h := fun w => g (z₀ + w)
  have hh0 : AnalyticAt ℂ h 0 := by
    have ha : AnalyticAt ℂ (fun w : ℂ => z₀ + w) 0 := analyticAt_const.add analyticAt_id
    exact hg.comp_of_eq ha (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh0.eventually_analyticAt
  have hh : AnalyticOnNhd ℂ h (Metric.ball 0 r) := fun w hw => hball hw
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 r) :=
    (convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr)
  let I := weightedRayPrimitive α h
  have hI : AnalyticOnNhd ℂ I (Metric.ball 0 r) :=
    analyticOnNhd_weightedRayPrimitive hα Metric.isOpen_ball hstar hh
  let C : ℂ := ((α + 1 : ℝ) : ℂ)
  let K := fun w => C * I w
  have hK : AnalyticOnNhd ℂ K (Metric.ball 0 r) := fun w hw => analyticAt_const.mul (hI w hw)
  have hC : C ≠ 0 := by
    dsimp only [C]
    exact_mod_cast (ne_of_gt (by linarith : 0 < α + 1))
  have hK0 : K 0 = 1 := by
    dsimp only [K, I]
    rw [weightedRayPrimitive_zero hα]
    simp only [h, add_zero, hg0, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, mul_one, C]
    exact mul_inv_cancel₀ hC
  let J := fun z => K (z - z₀)
  have hJ : AnalyticAt ℂ J z₀ :=
    (hK 0 (Metric.mem_ball_self hr)).comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self z₀)
  refine ⟨g, J, hg, hJ, hg0, ?_, ?_, ?_⟩
  · simpa only [J, sub_self] using hK0
  · filter_upwards [] with z
    dsimp only [g]
    rw [← cpow_mul_nat]
    have hc : (1 / 2 : ℂ) * (2 : ℕ) = 1 := by norm_num
    rw [hc, cpow_one]
  · have ht : Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ => z - z₀) z₀ := continuousAt_id.sub_const z₀
      simpa only [sub_self] using hcont.tendsto
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hr)] with z hz
    have hKd : deriv K (z - z₀) = C * deriv I (z - z₀) :=
      ((hI _ hz).differentiableAt.hasDerivAt.const_mul C).deriv
    have hJd : deriv J z = deriv K (z - z₀) := by
      have hd := ((hK _ hz).differentiableAt.hasDerivAt).comp z
        ((hasDerivAt_id z).sub_const z₀)
      simpa only [Function.comp_def, id_eq, J, mul_one] using hd.deriv
    rw [hJd, hKd]
    have he := weightedRayPrimitive_complex_differential_equation hα Metric.isOpen_ball hstar hh hz
    dsimp only [J, K, h, I, C] at *
    have hadd : z₀ + (z - z₀) = z := by ring
    rw [hadd] at he
    linear_combination ((α + 1 : ℝ) : ℂ) * he

/-- A simple analytic zero admits an analytic Liouville coordinate with any
chosen cube root of the derivative, and an analytic local inverse.
Olver, Chapter 10, §1, pp. 362–363. -/
theorem exists_analytic_simpleZero_liouville_coordinate {f : ℂ → ℂ} {z₀ d : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hzero : f z₀ = 0) (hne : deriv f z₀ ≠ 0)
    (hd : d ^ 3 = deriv f z₀) :
    ∃ zeta X : ℂ → ℂ, AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = d ∧ X 0 = z₀ ∧
      (fun z => zeta z * deriv zeta z ^ 2) =ᶠ[𝓝 z₀] f ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  let R := dslope f z₀
  have hR : AnalyticAt ℂ R z₀ := hf.dslope z₀
  have hR0 : R z₀ = deriv f z₀ := dslope_same f z₀
  have hRne : R z₀ ≠ 0 := hR0 ▸ hne
  have hfactor (z : ℂ) : (z - z₀) * R z = f z := by
    simpa only [hzero, sub_zero, smul_eq_mul] using sub_smul_dslope f z₀ z
  have hd' : d ^ 3 = R z₀ := hd.trans hR0.symm
  have hdne : d ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 3 ≠ 0)] at hd'
    exact hRne hd'.symm
  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ :=
    exists_analytic_normalized_euler_primitive hR hRne (by norm_num : -1 < (1 / 2 : ℝ))
  let V := fun z => J z ^ (2 / 3 : ℂ)
  have hV : AnalyticAt ℂ V z₀ := hJ.cpow analyticAt_const (by rw [hJ0]; simp)
  have hV0 : V z₀ = 1 := by simp [V, hJ0]
  have hV3 : (fun z => V z ^ 3) =ᶠ[𝓝 z₀] (fun z => J z ^ 2) := by
    filter_upwards [] with z
    dsimp only [V]
    rw [← cpow_mul_nat]
    have hc : (2 / 3 : ℂ) * (3 : ℕ) = 2 := by norm_num
    rw [hc, cpow_two]
  have hV3d : (fun z => 3 * V z ^ 2 * deriv V z) =ᶠ[𝓝 z₀]
      (fun z => 2 * J z * deriv J z) := by
    filter_upwards [hV3.deriv, hV.eventually_analyticAt, hJ.eventually_analyticAt]
      with z he hVz hJz
    have hdV : deriv (fun w => V w ^ 3) z = 3 * V z ^ 2 * deriv V z := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub] using
        (hVz.differentiableAt.hasDerivAt.pow 3).deriv
    have hdJ : deriv (fun w => J w ^ 2) z = 2 * J z * deriv J z := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (hJz.differentiableAt.hasDerivAt.pow 2).deriv
    rw [hdV, hdJ] at he
    exact he
  let zeta := fun z => d * (z - z₀) * V z
  have hzeta : AnalyticAt ℂ zeta z₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul hV
  have hzeta0 : zeta z₀ = 0 := by simp [zeta]
  have hderiv (z : ℂ) (hVz : AnalyticAt ℂ V z) :
      deriv zeta z = d * (V z + (z - z₀) * deriv V z) := by
    have h := (((hasDerivAt_id z).sub_const z₀).mul
      hVz.differentiableAt.hasDerivAt).const_mul d
    simpa only [zeta, Pi.mul_apply, id_eq, one_mul, mul_assoc] using h.deriv
  have hd0 : deriv zeta z₀ = d := by
    rw [hderiv z₀ hV]
    simp only [hV0, sub_self, zero_mul, add_zero, mul_one]
  have hzetane : deriv zeta z₀ ≠ 0 := by rw [hd0]; exact hdne
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta z₀) z₀ hzetane
  have hX : AnalyticAt ℂ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hzetane
  have hX0 : X 0 = z₀ := by
    have ht := (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hzetane).localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, hzeta, hX, hzeta0, hd0, hX0, ?_, ?_, ?_⟩
  · have hVne : ∀ᶠ z in 𝓝 z₀, V z ≠ 0 := hV.continuousAt.eventually_ne (by rw [hV0]; norm_num)
    have hJne : ∀ᶠ z in 𝓝 z₀, J z ≠ 0 := hJ.continuousAt.eventually_ne (by rw [hJ0]; norm_num)
    filter_upwards [hV3, hV3d, hEuler, hgsq, hV.eventually_analyticAt, hVne, hJne]
      with z hv3 hv3d he hg2 hVz hvne hjne
    have he' : 2 * (z - z₀) * deriv J z + 3 * J z = 3 * g z := by
      norm_num at he
      linear_combination 2 * he
    have hpol : 3 * J z * deriv V z = 2 * V z * deriv J z := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hvne)
      calc
        V z ^ 2 * (3 * J z * deriv V z) = J z * (3 * V z ^ 2 * deriv V z) := by ring
        _ = J z * (2 * J z * deriv J z) := by rw [hv3d]
        _ = 2 * (J z ^ 2) * deriv J z := by ring
        _ = 2 * (V z ^ 3) * deriv J z := by rw [← hv3]
        _ = V z ^ 2 * (2 * V z * deriv J z) := by ring
    have hlin : J z * (V z + (z - z₀) * deriv V z) = V z * g z := by
      apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
      calc
        3 * (J z * (V z + (z - z₀) * deriv V z)) =
            3 * J z * V z + (z - z₀) * (3 * J z * deriv V z) := by ring
        _ = 3 * J z * V z + (z - z₀) * (2 * V z * deriv J z) := by rw [hpol]
        _ = V z * (2 * (z - z₀) * deriv J z + 3 * J z) := by ring
        _ = 3 * (V z * g z) := by rw [he']; ring
    have hnorm : V z * (V z + (z - z₀) * deriv V z) ^ 2 = g z ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hjne)
      calc
        J z ^ 2 * (V z * (V z + (z - z₀) * deriv V z) ^ 2) =
            V z * (J z * (V z + (z - z₀) * deriv V z)) ^ 2 := by ring
        _ = V z * (V z * g z) ^ 2 := by rw [hlin]
        _ = V z ^ 3 * g z ^ 2 := by ring
        _ = J z ^ 2 * g z ^ 2 := by rw [hv3]
    rw [hderiv z hVz]
    dsimp only [zeta]
    calc
      d * (z - z₀) * V z * (d * (V z + (z - z₀) * deriv V z)) ^ 2 =
          d ^ 3 * (z - z₀) * (V z * (V z + (z - z₀) * deriv V z) ^ 2) := by ring
      _ = (z - z₀) * R z := by rw [hnorm, hg2, hd']; field_simp [hRne]
      _ = f z := hfactor z
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hzetane
    rw [hzeta0] at hr
    filter_upwards [hr] with y hy
    exact hy
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hzetane

/-- A simple analytic pole admits the analytic CaseIII coordinate and inverse.
Taking `c=1` gives `2sqrt(zeta)=integral sqrt(f)`; taking `c=4` gives the
Chapter12 normalization `sqrt(zeta)=integral sqrt(f)`.
Olver, Chapter 10, §1, pp. 362–363; Chapter 12, §2, pp. 438–440. -/
theorem exists_analytic_simplePole_liouville_coordinate {F : ℂ → ℂ} {z₀ c : ℂ}
    (hF : AnalyticAt ℂ F z₀) (hFzero : F z₀ ≠ 0) (hc : c ≠ 0) :
    ∃ zeta X : ℂ → ℂ, AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = c * F z₀ ∧ X 0 = z₀ ∧
      (fun z => (z - z₀) * deriv zeta z ^ 2) =ᶠ[𝓝 z₀] (fun z => c * F z * zeta z) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ :=
    exists_analytic_normalized_euler_primitive hF hFzero (by norm_num : -1 < (-1 / 2 : ℝ))
  let zeta := fun z => c * F z₀ * (z - z₀) * J z ^ 2
  have hzeta : AnalyticAt ℂ zeta z₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hJ.pow 2)
  have hzeta0 : zeta z₀ = 0 := by simp [zeta]
  have hderiv (z : ℂ) (hJz : AnalyticAt ℂ J z) :
      deriv zeta z = c * F z₀ * (J z ^ 2 + (z - z₀) * (2 * J z * deriv J z)) := by
    have hd := (((hasDerivAt_id z).sub_const z₀).mul
      (hJz.differentiableAt.hasDerivAt.pow 2)).const_mul (c * F z₀)
    simpa only [zeta, Pi.mul_apply, Pi.pow_apply, id_eq, one_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_assoc] using hd.deriv
  have hd0 : deriv zeta z₀ = c * F z₀ := by
    rw [hderiv z₀ hJ]
    simp only [hJ0, one_pow, sub_self, zero_mul, add_zero, mul_one]
  have hdne : deriv zeta z₀ ≠ 0 := by rw [hd0]; exact mul_ne_zero hc hFzero
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta z₀) z₀ hdne
  have hX : AnalyticAt ℂ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hdne
  have hX0 : X 0 = z₀ := by
    have ht := (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hdne).localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, hzeta, hX, hzeta0, hd0, hX0, ?_, ?_, ?_⟩
  · filter_upwards [hJ.eventually_analyticAt, hEuler, hgsq] with z hJz he hg2
    have he' : J z + 2 * (z - z₀) * deriv J z = g z := by
      norm_num at he
      linear_combination 2 * he
    have hzprime : deriv zeta z = c * F z₀ * J z * g z := by
      rw [hderiv z hJz, ← he']
      ring
    rw [hzprime]
    dsimp only [zeta]
    rw [mul_pow, mul_pow, mul_pow, hg2]
    field_simp [hFzero]
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hdne
    rw [hzeta0] at hr
    filter_upwards [hr] with y hy
    exact hy
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hdne

/-- The nonzero coordinate derivative has an analytic inverse-square-root
amplitude with its branch fixed at the reference point. Olver,
Chapter 10, §1, pp. 362–363. -/
theorem exists_analytic_liouville_coordinate_amplitude {zeta : ℂ → ℂ} {z₀ a₀ : ℂ}
    (hzeta : AnalyticAt ℂ zeta z₀) (hne : deriv zeta z₀ ≠ 0)
    (ha₀ : a₀ ^ 2 * deriv zeta z₀ = 1) :
    ∃ amplitude : ℂ → ℂ, AnalyticAt ℂ amplitude z₀ ∧ amplitude z₀ = a₀ ∧
      (fun z => amplitude z ^ 2 * deriv zeta z) =ᶠ[𝓝 z₀] 1 := by
  let R : ℂ → ℂ := fun z => deriv zeta z / deriv zeta z₀
  have hR : AnalyticAt ℂ R z₀ := hzeta.deriv.div_const
  have hR₀ : R z₀ = 1 := div_self hne
  refine ⟨fun z => a₀ * R z ^ (-1 / 2 : ℂ), ?_, ?_, ?_⟩
  · exact analyticAt_const.mul (hR.cpow analyticAt_const (by rw [hR₀]; simp))
  · simp [hR₀]
  · filter_upwards [hR.continuousAt.eventually_ne (by rw [hR₀]; norm_num : R z₀ ≠ 0)] with z hz
    simp only [Pi.one_apply, mul_pow, ← cpow_mul_nat, show (-1 / 2 : ℂ) * (2 : ℕ) = -1 by norm_num,
      cpow_neg_one, R]
    field_simp [hne, div_ne_zero_iff.mp hz |>.1]
    exact ha₀

/-- The transformed simple-pole equation retains the double-pole coefficient
`G(z0)` and has an analytic remaining numerator `Psi`. Thus the canonical
potential is `u^2/(c*zeta)+G(z0)/zeta^2+Psi(zeta)/zeta`; taking
`G(z0)=(nu^2-1)/4,c=4` is the Chapter12 normalization.
Olver, Chapter 12, §2, pp. 438–440. -/
theorem exists_analytic_simplePole_liouville_perturbation
    {G zeta X amplitude : ℂ → ℂ} {z₀ : ℂ}
    (hG : AnalyticAt ℂ G z₀) (hzeta : AnalyticAt ℂ zeta z₀)
    (hX : AnalyticAt ℂ X 0) (hzero : zeta z₀ = 0) (hne : deriv zeta z₀ ≠ 0)
    (hinverse : (fun y => zeta (X y)) =ᶠ[𝓝 0] id) (hXzero : X 0 = z₀)
    (hamp : AnalyticAt ℂ amplitude z₀)
    (hroot : (fun z => amplitude z ^ 2 * deriv zeta z) =ᶠ[𝓝 z₀] 1) :
    ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧
      (fun z => zeta z * ((G z / (z - z₀) ^ 2 -
        deriv (deriv amplitude) z / amplitude z) / deriv zeta z ^ 2 - G z₀ / zeta z ^ 2))
        =ᶠ[𝓝[≠] z₀] fun z => Ψ (zeta z) := by
  let R := dslope zeta z₀
  have hR : AnalyticAt ℂ R z₀ := hzeta.dslope z₀
  have hR0 : R z₀ = deriv zeta z₀ := dslope_same zeta z₀
  have hzetaR (z : ℂ) : zeta z = (z - z₀) * R z := by
    have h := sub_smul_dslope zeta z₀ z
    simpa only [hzero, sub_zero, smul_eq_mul] using h.symm
  have ha0 : amplitude z₀ ≠ 0 := by
    have h := hroot.eq_of_nhds
    simp only [Pi.one_apply] at h
    intro ha
    rw [ha, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    exact zero_ne_one h
  let H := fun z => R z * G z / deriv zeta z ^ 2 - G z₀ / R z
  have hH : AnalyticAt ℂ H z₀ :=
    ((hR.mul hG).div (hzeta.deriv.pow 2) (pow_ne_zero 2 hne)).sub
      (analyticAt_const.div hR (hR0 ▸ hne))
  have hH0 : H z₀ = 0 := by
    dsimp only [H]
    rw [hR0]
    field_simp [hne]
    ring
  let P := fun z => dslope H z₀ z -
    zeta z * deriv (deriv amplitude) z / (amplitude z * deriv zeta z ^ 2)
  have hP : AnalyticAt ℂ P z₀ :=
    (hH.dslope z₀).sub ((hzeta.mul hamp.deriv.deriv).div
      (hamp.mul (hzeta.deriv.pow 2)) (mul_ne_zero ha0 (pow_ne_zero 2 hne)))
  have hleft : (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
    apply HasStrictDerivAt.eventually_left_inverse_of_eventually_right_inverse
      hzeta.hasStrictDerivAt hne
    · simpa only [hzero] using hX.continuousAt
    · simpa only [hzero] using hXzero
    · simpa only [hzero] using hinverse
  have hP' : AnalyticAt ℂ P (X 0) := by simpa only [hXzero] using hP
  refine ⟨P ∘ X, hP'.comp hX, ?_⟩
  have hRne : ∀ᶠ z in 𝓝 z₀, R z ≠ 0 := hR.continuousAt.eventually_ne (hR0 ▸ hne)
  have hdne : ∀ᶠ z in 𝓝 z₀, deriv zeta z ≠ 0 :=
    hzeta.deriv.continuousAt.eventually_ne hne
  have hane : ∀ᶠ z in 𝓝 z₀, amplitude z ≠ 0 := hamp.continuousAt.eventually_ne ha0
  filter_upwards [self_mem_nhdsWithin, hleft.filter_mono nhdsWithin_le_nhds,
    hRne.filter_mono nhdsWithin_le_nhds, hdne.filter_mono nhdsWithin_le_nhds,
    hane.filter_mono nhdsWithin_le_nhds] with z hz hXz hRz hdz haz
  dsimp only [Function.comp_apply]
  rw [hXz]
  simp only [id_eq]
  dsimp only [P]
  rw [dslope_of_ne _ hz, slope_def_field, hH0, sub_zero]
  dsimp only [H]
  rw [hzetaR z]
  have hzzero : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hzzero, hRz, hdz, haz]
  ring

end Complex

namespace Real

open MeasureTheory

/-- Real analytic simple-pole data admit the increasing real coordinate and a
real analytic inverse. The normalized derivative is `c*F(x0)>0`.
Olver, Chapter 12, §2, pp. 438–440; `c=4` is its Bessel normalization. -/
theorem exists_analytic_simplePole_liouville_coordinate {F : ℝ → ℝ} {x₀ c : ℝ}
    (hF : AnalyticAt ℝ F x₀) (hFpositive : 0 < F x₀) (hc : 0 < c) :
    ∃ zeta X : ℝ → ℝ, AnalyticAt ℝ zeta x₀ ∧ AnalyticAt ℝ X 0 ∧
      zeta x₀ = 0 ∧ deriv zeta x₀ = c * F x₀ ∧ X 0 = x₀ ∧
      (fun x => (x - x₀) * deriv zeta x ^ 2) =ᶠ[𝓝 x₀] (fun x => c * F x * zeta x) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun x => X (zeta x)) =ᶠ[𝓝 x₀] id ∧
      ∀ᶠ x in 𝓝 x₀, 0 < deriv zeta x := by
  have hmoment {g : ℝ → ℝ} {x₀ r x : ℝ} (hr : 0 < r)
      (hg : AnalyticOnNhd ℝ g (Metric.ball x₀ r)) (hx : x ∈ Metric.ball x₀ r) :
      let J := fun u => ∫ t : ℝ in 0..1, g (x₀ + t ^ 2 * (u - x₀))
      J x + 2 * (x - x₀) * deriv J x = g x := by
    let D := Metric.ball x₀ r
    let φ := fun p : ℝ × ℝ => x₀ + p.2 ^ 2 * (p.1 - x₀)
    let J := fun u => ∫ t : ℝ in 0..1, g (φ (u, t))
    have hmap {u t : ℝ} (hu : u ∈ D) (ht : t ∈ Icc (0 : ℝ) 1) : φ (u, t) ∈ D := by
      have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
      have hs := (convex_ball x₀ r).starConvex (Metric.mem_ball_self hr)
        hu (sub_nonneg.mpr ht2) (sq_nonneg t) (sub_add_cancel 1 (t ^ 2))
      convert hs using 1; dsimp only [φ, smul_eq_mul]; ring
    have hgc : ContDiffOn ℝ 1 g D := fun u hu => (hg u hu).contDiffAt.contDiffWithinAt
    have hφ : ContDiff ℝ 1 φ := by fun_prop
    have hjoint : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g (φ p)) (D ×ˢ Icc (0 : ℝ) 1) :=
      hgc.comp hφ.contDiffOn (fun p hp => hmap hp.1 hp.2)
    have hfd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
      (f := fun u t : ℝ => g (φ (u, t)))
      (s := Ioc (0 : ℝ) 1) (Metric.isOpen_ball.mem_nhds hx) isCompact_Icc
      (by simp) Ioc_subset_Icc_self hjoint
    have hpart (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        deriv (fun u => g (φ (u, t))) x = t ^ 2 * deriv g (φ (x, t)) := by
      have hd := (hg _ (hmap hx ht)).differentiableAt.hasDerivAt.comp x
        (((hasDerivAt_id x).sub_const x₀).const_mul (t ^ 2) |>.const_add x₀)
      simpa only [φ, Function.comp_def, id_eq, mul_one, mul_comm] using hd.deriv
    have hcomm := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).symm
      (fun t : ℝ => fderiv ℝ (fun u => g (φ (u, t))) x)
    have hcomm' : (∫ t : ℝ in Ioc (0 : ℝ) 1,
        fderiv ℝ (fun u => g (φ (u, t))) x) 1 =
        ∫ t : ℝ in Ioc (0 : ℝ) 1, t ^ 2 * deriv g (φ (x, t)) := by
      have he := hcomm.symm
      simp only [ContinuousLinearMap.toSpanSingletonCLE_symm_apply,
        fderiv_apply_one_eq_deriv] at he
      rw [he]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [hpart t ⟨ht.1.le, ht.2⟩]
    have hdJ : deriv J x = ∫ t : ℝ in 0..1, t ^ 2 * deriv g (φ (x, t)) := by
      have hd := hfd.hasDerivAt
      rw [hcomm'] at hd
      simpa only [J, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.deriv
    have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ => t * g (φ (x, t)))
          (g (φ (x, t)) + 2 * (x - x₀) * (t ^ 2 * deriv g (φ (x, t)))) t := by
      have hp : HasDerivAt (fun t : ℝ => φ (x, t)) (2 * t * (x - x₀)) t := by
        convert (((hasDerivAt_id t).pow 2).mul_const (x - x₀)).const_add x₀ using 1 <;>
          dsimp [φ]; ring
      apply ((hasDerivAt_id t).mul
        ((hg _ (hmap hx ht)).differentiableAt.hasDerivAt.comp t hp)).congr_deriv
      dsimp only [Function.comp_apply, id_eq]
      ring
    have hc : ContinuousOn (fun t : ℝ => g (φ (x, t))) (Icc 0 1) :=
      hgc.continuousOn.comp (by fun_prop) (fun t ht => hmap hx ht)
    have hcd : ContinuousOn (fun t : ℝ => t ^ 2 * deriv g (φ (x, t))) (Icc 0 1) := by
      refine (by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (Icc 0 1)).mul ?_
      have hdg : ContinuousOn (deriv g) D := fun u hu =>
        (hg u hu).deriv.continuousAt.continuousWithinAt
      exact hdg.comp (by fun_prop) (fun t ht => hmap hx ht)
    have hci : ContinuousOn (fun t : ℝ => g (φ (x, t))) (uIcc 0 1) := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc
    have hcdi : ContinuousOn (fun t : ℝ => t ^ 2 * deriv g (φ (x, t))) (uIcc 0 1) := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcd
    have hi : IntervalIntegrable
        (fun t : ℝ => g (φ (x, t)) + 2 * (x - x₀) * (t ^ 2 * deriv g (φ (x, t))))
        volume 0 1 := by
      exact (hci.add (hcdi.const_mul (2 * (x - x₀)))).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) ((continuous_id.continuousOn).mul hc)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩) hi
    rw [intervalIntegral.integral_add hci.intervalIntegrable
      (hcdi.const_mul (2 * (x - x₀))).intervalIntegrable,
      intervalIntegral.integral_const_mul, ← hdJ] at hFTC
    simpa [φ, J] using hFTC

  have hprimitive : ∃ g J : ℝ → ℝ, AnalyticAt ℝ g x₀ ∧ AnalyticAt ℝ J x₀ ∧
        g x₀ = 1 ∧ J x₀ = 1 ∧
        (fun x => g x ^ 2) =ᶠ[𝓝 x₀] (fun x => F x / F x₀) ∧
        (fun x => J x + 2 * (x - x₀) * deriv J x) =ᶠ[𝓝 x₀] g := by
      let R := fun x => F x / F x₀
      have hR : AnalyticAt ℝ R x₀ := hF.div_const
      have hR0 : R x₀ = 1 := div_self hFpositive.ne'
      -- TauCeti supplies the analytic square root normalized to one.
      let g := fun x => TauCeti.sqrtNearOne ℝ (R x)
      have hg : AnalyticAt ℝ g x₀ :=
        TauCeti.analyticAt_sqrtNearOne.comp_of_eq hR hR0
      have hg0 : g x₀ = 1 := by simp only [g, hR0, TauCeti.sqrtNearOne_one]
      have hgsq : (fun x => g x ^ 2) =ᶠ[𝓝 x₀] (fun x => F x / F x₀) := by
        filter_upwards [hR.continuousAt.tendsto.eventually
          (hR0 ▸ TauCeti.eventually_mul_self_sqrtNearOne (A := ℝ))] with x hx
        exact (pow_two (g x)).trans hx
      let L : ℝ → ℝ →L[ℝ] ℝ := fun t => t ^ 2 • ContinuousLinearMap.id ℝ ℝ
      have hL : AEStronglyMeasurable L (volume.restrict (Ι (0 : ℝ) 1)) := by
        exact (by fun_prop : Continuous L).aestronglyMeasurable
      have hL1 : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
        filter_upwards [] with t ht
        have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
        simp only [L, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
          abs_pow, abs_of_nonneg ht'.1.le]
        exact pow_le_one₀ ht'.1.le ht'.2
      let J := fun x => ∫ t : ℝ in 0..1, g (x₀ + t ^ 2 * (x - x₀))
      have hJ : AnalyticAt ℝ J x₀ := by
        -- TauCeti integrates the analytic germ over the contracting square rays.
        simpa only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
          using hg.intervalIntegral_comp hL hL1
      have hJ0 : J x₀ = 1 := by simp [J, hg0]
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
      have hEuler : (fun x => J x + 2 * (x - x₀) * deriv J x) =ᶠ[𝓝 x₀] g := by
        filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
        exact hmoment hr (fun w hw => hball hw) hx
      exact ⟨g, J, hg, hJ, hg0, hJ0, hgsq, hEuler⟩

  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ := hprimitive
  let zeta := fun x => c * F x₀ * (x - x₀) * J x ^ 2
  have hzeta : AnalyticAt ℝ zeta x₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hJ.pow 2)
  have hzeta0 : zeta x₀ = 0 := by simp [zeta]
  have hderiv (x : ℝ) (hJx : AnalyticAt ℝ J x) :
      deriv zeta x = c * F x₀ * (J x ^ 2 + (x - x₀) * (2 * J x * deriv J x)) := by
    have hd := (((hasDerivAt_id x).sub_const x₀).mul
      (hJx.differentiableAt.hasDerivAt.pow 2)).const_mul (c * F x₀)
    simpa only [zeta, Pi.mul_apply, Pi.pow_apply, id_eq, one_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_assoc] using hd.deriv
  have hd0 : deriv zeta x₀ = c * F x₀ := by
    rw [hderiv x₀ hJ]
    simp only [hJ0, one_pow, sub_self, zero_mul, add_zero, mul_one]
  have hdpositive : 0 < deriv zeta x₀ := by rw [hd0]; exact mul_pos hc hFpositive
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta x₀) x₀ hdpositive.ne'
  have hX : AnalyticAt ℝ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hdpositive.ne'
  have hX0 : X 0 = x₀ := by
    have ht :=
      (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hdpositive.ne').localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, hzeta, hX, hzeta0, hd0, hX0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hJ.eventually_analyticAt, hEuler, hgsq] with x hJx he hg2
    have hzprime : deriv zeta x = c * F x₀ * J x * g x := by
      rw [hderiv x hJx, ← he]
      ring
    rw [hzprime]
    dsimp only [zeta]
    rw [mul_pow, mul_pow, mul_pow, hg2]
    field_simp [hFpositive.ne']
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hdpositive.ne'
    rw [hzeta0] at hr
    filter_upwards [hr] with y hy
    exact hy
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hdpositive.ne'
  · exact hzeta.deriv.continuousAt.eventually (lt_mem_nhds hdpositive)

/-- The real simple-pole coordinate retains the exponent coefficient and an
analytic complex-valued perturbation through zero. Taking `c=4` and
`G(x0)=(nu^2-1)/4` gives the canonical simple-pole Bessel equation.
Olver, Chapter 12, §2, pp. 438–440. -/
theorem exists_analytic_simplePole_liouville_data {F : ℝ → ℝ} {G : ℝ → ℂ} {x₀ c : ℝ}
    (hF : AnalyticAt ℝ F x₀) (hFpositive : 0 < F x₀) (hG : AnalyticAt ℝ G x₀)
    (hc : 0 < c) :
    ∃ zeta X : ℝ → ℝ, ∃ Ψ : ℝ → ℂ,
      AnalyticAt ℝ zeta x₀ ∧ AnalyticAt ℝ X 0 ∧ AnalyticAt ℝ Ψ 0 ∧
      zeta x₀ = 0 ∧ deriv zeta x₀ = c * F x₀ ∧ X 0 = x₀ ∧
      (fun x => (x - x₀) * deriv zeta x ^ 2) =ᶠ[𝓝 x₀] (fun x => c * F x * zeta x) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun x => X (zeta x)) =ᶠ[𝓝 x₀] id ∧
      let amplitude := fun x => deriv zeta x ^ (-1 / 2 : ℝ)
      (fun x => (zeta x : ℂ) * ((G x / (x - x₀ : ℝ) ^ 2 -
        (deriv (deriv amplitude) x / amplitude x : ℝ)) / (deriv zeta x : ℝ) ^ 2 -
          G x₀ / (zeta x : ℝ) ^ 2)) =ᶠ[𝓝[≠] x₀] fun x => Ψ (zeta x) := by
  obtain ⟨zeta, X, hzeta, hX, hzero, hd0, hXzero, heq, hright, hleft, hpositive⟩ :=
    exists_analytic_simplePole_liouville_coordinate hF hFpositive hc
  have hpos : 0 < deriv zeta x₀ := by rw [hd0]; exact mul_pos hc hFpositive
  let amplitude := fun x => deriv zeta x ^ (-1 / 2 : ℝ)
  have hamp : AnalyticAt ℝ amplitude x₀ := by
    have he : AnalyticAt ℝ (fun x => Real.exp (Real.log (deriv zeta x) * (-1 / 2 : ℝ))) x₀ := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
        ((hzeta.deriv.log hpos).mul analyticAt_const)
    apply he.congr
    filter_upwards [hpositive] with x hx
    exact (Real.rpow_def_of_pos hx _).symm
  have ha0 : amplitude x₀ ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  let R := dslope zeta x₀
  have hR : AnalyticAt ℝ R x₀ := hzeta.dslope x₀
  have hR0 : R x₀ = deriv zeta x₀ := dslope_same zeta x₀
  have hzetaR (x : ℝ) : zeta x = (x - x₀) * R x := by
    have h := sub_smul_dslope zeta x₀ x
    simpa only [hzero, sub_zero, smul_eq_mul] using h.symm
  have hRc : AnalyticAt ℝ (fun x => (R x : ℂ)) x₀ :=
    (Complex.ofRealCLM.analyticAt _).comp hR
  have hdc : AnalyticAt ℝ (fun x => ((deriv zeta x : ℝ) : ℂ)) x₀ :=
    (Complex.ofRealCLM.analyticAt _).comp hzeta.deriv
  let H := fun x =>
    (R x : ℂ) * G x / ((deriv zeta x : ℝ) : ℂ) ^ 2 - G x₀ / (R x : ℂ)
  have hH : AnalyticAt ℝ H x₀ :=
    ((hRc.mul hG).div (hdc.pow 2)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne'))).sub
      (analyticAt_const.div hRc (Complex.ofReal_ne_zero.mpr (hR0 ▸ hpos.ne')))
  have hH0 : H x₀ = 0 := by
    dsimp only [H]
    rw [hR0]
    field_simp
    ring
  let P := fun x => dslope H x₀ x - (zeta x : ℂ) * ((deriv (deriv amplitude) x : ℝ) : ℂ) /
    ((amplitude x : ℂ) * ((deriv zeta x : ℝ) : ℂ) ^ 2)
  have hP : AnalyticAt ℝ P x₀ :=
    (hH.dslope x₀).sub ((((Complex.ofRealCLM.analyticAt _).comp hzeta).mul
      ((Complex.ofRealCLM.analyticAt _).comp hamp.deriv.deriv)).div
        (((Complex.ofRealCLM.analyticAt _).comp hamp).mul (hdc.pow 2))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha0)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne'))))
  have hPX : AnalyticAt ℝ P (X 0) := by simpa only [hXzero] using hP
  refine ⟨zeta, X, P ∘ X, hzeta, hX, hPX.comp hX, hzero, hd0, hXzero, heq,
    hright, hleft, ?_⟩
  have hRne : ∀ᶠ x in 𝓝 x₀, R x ≠ 0 := hR.continuousAt.eventually_ne (hR0 ▸ hpos.ne')
  have hdne : ∀ᶠ x in 𝓝 x₀, deriv zeta x ≠ 0 := hzeta.deriv.continuousAt.eventually_ne hpos.ne'
  have hane : ∀ᶠ x in 𝓝 x₀, amplitude x ≠ 0 := hamp.continuousAt.eventually_ne ha0
  filter_upwards [self_mem_nhdsWithin, hleft.filter_mono nhdsWithin_le_nhds,
    hRne.filter_mono nhdsWithin_le_nhds, hdne.filter_mono nhdsWithin_le_nhds,
    hane.filter_mono nhdsWithin_le_nhds] with x hx hXx hRx hdx hax
  dsimp only [Function.comp_apply]
  rw [hXx]
  simp only [id_eq]
  dsimp only [P]
  rw [dslope_of_ne _ hx, slope_def_module, hH0, sub_zero, Complex.real_smul,
    Complex.ofReal_inv]
  dsimp only [H]
  rw [hzetaR x]
  push_cast
  have hxxzero : (x - x₀ : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx)
  have hRcne : (R x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRx
  have hdcne : ((deriv zeta x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  have hacne : (amplitude x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hax
  dsimp only [amplitude] at hacne ⊢
  field_simp [hxxzero, hRcne, hdcne, hacne]
  ring

end Real
