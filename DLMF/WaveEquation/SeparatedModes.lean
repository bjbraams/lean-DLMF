/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Functions
public import DLMFMathlib.Analysis.Calculus.OrthogonalCoordinates
import DLMF.Legendre.Basic.Properties
import DLMF.Legendre.Continuation.BoundaryValues
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Product modes in cylindrical and spheroidal coordinates

Temme, *Special Functions* (1996), §§10.2.1–10.2.5, pp. 259–268. A product of one-variable
factors solves the Helmholtz equation `Δu + k²u = 0` in an orthogonal coordinate system when
the factors solve the separated ordinary differential equations, with explicit separation
constants. The Laplacian is `orthogonalLaplacian` with the scale factors of the coordinate
system (`DLMFMathlib.Analysis.Calculus.OrthogonalCoordinates`), which the chart theorems of
`DLMFMathlib.Analysis.Calculus.SeparationCoordinates` link to the Cartesian Laplacian.

## Main results

* `helmholtz_cylindrical_product`: cylindrical coordinates, Bessel radial factor (§10.2.1).
* `helmholtz_spherical_product`: spherical coordinates, associated Legendre angular factor
  (§10.2.2).
* `helmholtz_elliptic_product`: elliptic-cylinder coordinates, Mathieu and modified Mathieu
  factors (§10.2.3).
* `helmholtz_parabolic_product`: parabolic-cylinder coordinates, Weber factors (§10.2.4).
* `helmholtz_oblate_product`: oblate spheroidal coordinates, spheroidal factors (§10.2.5).

-/

public noncomputable section
open Complex EuclideanSpace Filter Set
open scoped Topology
namespace DLMF.WaveEquation

/-- Smoothness of Euclidean coordinate evaluation. -/
private theorem contDiff_coordinate {n : WithTop ℕ∞} (j : Fin 3) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 3) => p j) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) j).contDiff

/-- The second iterated derivative is the derivative of the derivative. -/
private theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℂ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]

/-- Product formula for the Laplacian in three orthogonal coordinates. -/
private theorem orthogonalLaplacian_three_product
    (X Y Z : ℝ → ℂ) (h : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (hh : ∀ j, DifferentiableAt ℝ (h j) q)
    (hne : ∀ j, h j q ≠ 0)
    (hX : ContDiffAt ℝ 2 X (q 0)) (hY : ContDiffAt ℝ 2 Y (q 1))
    (hZ : ContDiffAt ℝ 2 Z (q 2)) :
    let w := fun j t => ((∏ k, h k (coordinateLine q j t)) / h j (coordinateLine q j t) ^ 2 : ℝ)
    orthogonalLaplacian h (fun p => X (p 0) * Y (p 1) * Z (p 2)) q =
      (((∏ j, h j q) : ℝ) : ℂ)⁻¹ *
        ((Y (q 1) * Z (q 2)) * deriv (fun t => (w 0 t : ℂ) * deriv X t) (q 0) +
         (X (q 0) * Z (q 2)) * deriv (fun t => (w 1 t : ℂ) * deriv Y t) (q 1) +
         (X (q 0) * Y (q 1)) * deriv (fun t => (w 2 t : ℂ) * deriv Z t) (q 2)) := by
  let U := fun p : EuclideanSpace ℝ (Fin 3) => X (p 0) * Y (p 1) * Z (p 2)
  have hU : ContDiffAt ℝ 2 U q :=
    ((hX.comp q (contDiff_coordinate 0).contDiffAt).mul
      (hY.comp q (contDiff_coordinate 1).contDiffAt)).mul
      (hZ.comp q (contDiff_coordinate 2).contDiffAt)
  have hU₀ : U ∘ coordinateLine q 0 = fun t : ℝ => (Y (q 1) * Z (q 2)) * X t := by
    funext t
    simp [U, mul_assoc, mul_comm]
  have hU₁ : U ∘ coordinateLine q 1 = fun t : ℝ => (X (q 0) * Z (q 2)) * Y t := by
    funext t
    simp [U, mul_assoc, mul_comm, mul_left_comm]
  have hU₂ : U ∘ coordinateLine q 2 = fun t : ℝ => (X (q 0) * Y (q 1)) * Z t := by
    funext t
    simp [U]
  have hmul (c : ℂ) (w : ℝ → ℝ) (f : ℝ → ℂ) :
      (fun t => (w t : ℂ) * (c * f t)) = fun t => c * ((w t : ℂ) * f t) :=
    funext fun _ => mul_left_comm _ _ _
  dsimp only
  rw [orthogonalLaplacian_eq_sum_deriv_coordinateLine h U q hh hne hU,
    Fin.sum_univ_three, hU₀, hU₁, hU₂]
  simp only [Complex.real_smul, ofReal_inv, deriv_const_mul_field', hmul]

/-- The azimuthal exponential has derivative equal to itself times the imaginary frequency. -/
private theorem hasDerivAt_azimuthalExp (m : ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (I * m * t)) (I * m * exp (I * m * t)) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul (I * (m : ℂ))).cexp).comp_ofReal
  exact h.congr_deriv (by rw [mul_one, mul_comm, id_eq])

/-- The second azimuthal derivative multiplies the mode by minus the squared frequency. -/
private theorem iteratedDeriv_two_azimuthalExp (m : ℤ) (t : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => exp (I * m * t)) t =
      -((m : ℂ) ^ 2) * exp (I * m * t) := by
  rw [iteratedDeriv_two_eq_deriv_deriv, deriv_eq (hasDerivAt_azimuthalExp m),
    ((hasDerivAt_azimuthalExp m t).const_mul (I * (m : ℂ))).deriv]
  linear_combination (m : ℂ) ^ 2 * exp (I * m * t) * I_sq

/-- The azimuthal exponential is smooth. -/
private theorem contDiff_azimuthalExp {n : WithTop ℕ∞} (m : ℤ) :
    ContDiff ℝ n (fun t : ℝ => exp (I * m * t)) := by
  have hc : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

/-- Cylindrical product separation with an arbitrary integral azimuthal mode,
Temme §10.2.1. -/
theorem helmholtz_cylindrical_product (R Z : ℝ → ℂ) (m : ℤ) (k kz : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (hr : 0 < q 0)
    (hR : ContDiffAt ℝ 2 R (q 0)) (hZ : ContDiffAt ℝ 2 Z (q 2))
    (hrode : iteratedDeriv 2 R (q 0) + deriv R (q 0) / q 0 +
      (k ^ 2 - kz ^ 2 - (m : ℝ) ^ 2 / (q 0) ^ 2 : ℝ) * R (q 0) = 0)
    (hzode : iteratedDeriv 2 Z (q 2) + kz ^ 2 * Z (q 2) = 0) :
    let U := fun p : EuclideanSpace ℝ (Fin 3) => R (p 0) * exp (I * m * p 1) * Z (p 2)
    orthogonalLaplacian (fun j p => if j = 1 then p 0 else 1) U q + k ^ 2 * U q = 0 := by
  let h := fun j : Fin 3 => fun p : EuclideanSpace ℝ (Fin 3) => if j = 1 then p 0 else 1
  let Y := fun t : ℝ => exp (I * m * t)
  have hh (j : Fin 3) : DifferentiableAt ℝ (h j) q := by
    by_cases hj : j = 1
    · simpa only [h, hj, ite_true] using
        ((contDiff_coordinate (n := 2) 0).differentiable (by decide)).differentiableAt (x := q)
    · simp [h, hj]
  have hne (j : Fin 3) : h j q ≠ 0 := by
    by_cases hj : j = 1 <;> simp [h, hj, hr.ne']
  have hprod (p : EuclideanSpace ℝ (Fin 3)) : (∏ j, h j p) = p 0 := by
    simp [h]
  have hw₀ (t : ℝ) : (∏ j, h j (coordinateLine q 0 t)) / h 0 (coordinateLine q 0 t) ^ 2 = t := by
    simp [h]
  have hw₁ (t : ℝ) : (∏ j, h j (coordinateLine q 1 t)) / h 1 (coordinateLine q 1 t) ^ 2 =
      (q 0)⁻¹ := by
    simp only [hprod, h, ite_true, coordinateLine_apply, Fin.zero_ne_one, ite_false, pow_two]
    field_simp [hr.ne']
  have hw₂ (t : ℝ) : (∏ j, h j (coordinateLine q 2 t)) / h 2 (coordinateLine q 2 t) ^ 2 =
      q 0 := by
    simp [hprod, h]
  have hY : ContDiffAt ℝ 2 Y (q 1) := (contDiff_azimuthalExp m).contDiffAt
  have hr' : DifferentiableAt ℝ (deriv R) (q 0) :=
    (hR.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hd : deriv (fun t : ℝ => (t : ℂ) * deriv R t) (q 0) =
      deriv R (q 0) + (q 0 : ℂ) * iteratedDeriv 2 R (q 0) := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (q 0) := (hasDerivAt_id (q 0)).ofReal_comp
    rw [deriv_fun_mul hid.differentiableAt hr', hid.deriv, one_mul]
  dsimp only
  rw [orthogonalLaplacian_three_product R Y Z h q hh hne hR hY hZ, hprod]
  simp only [hw₀, hw₁, hw₂, hd, deriv_const_mul_field, ofReal_inv,
    ← iteratedDeriv_two_eq_deriv_deriv, Y, iteratedDeriv_two_azimuthalExp,
    eq_neg_of_add_eq_zero_left hzode]
  have hz : (q 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  push_cast at hrode
  generalize exp (I * m * q 1) = y
  field_simp [hz] at hrode ⊢
  linear_combination y * Z (q 2) * hrode

/-- Expansion of the derivative of a quadratic times a first derivative. -/
private theorem deriv_quadratic_mul_deriv
    (f : ℝ → ℂ) (t c a b : ℝ) (hf : ContDiffAt ℝ 2 f t) :
    deriv (fun u : ℝ => ((c * (a + b * u ^ 2) : ℝ) : ℂ) * deriv f u) t =
      c * (((a + b * t ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 f t +
        ((2 * b * t : ℝ) : ℂ) * deriv f t) := by
  have hd : DifferentiableAt ℝ (deriv f) t :=
    (hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hg := ((((hasDerivAt_id' t).pow 2).const_mul b).const_add a).const_mul c
  have hg' : HasDerivAt (fun u : ℝ => ((c * (a + b * u ^ 2) : ℝ) : ℂ))
      ((c * (b * (2 * t)) : ℝ) : ℂ) t := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hg.ofReal_comp
  rw [deriv_fun_mul hg'.differentiableAt hd, hg'.deriv, iteratedDeriv_two_eq_deriv_deriv]
  push_cast
  ring

/-- Spherical product separation with a general associated Legendre angular mode,
Temme §10.2.2. -/
theorem helmholtz_spherical_product (R : ℝ → ℂ) (l : ℕ) (m : ℤ)
    (k : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (hr : 0 < q 0) (hθ : q 1 ∈ Ioo (0 : ℝ) Real.pi)
    (hR : ContDiffAt ℝ 2 R (q 0))
    (hrode : (q 0 : ℂ) ^ 2 * iteratedDeriv 2 R (q 0) +
      2 * q 0 * deriv R (q 0) + ((k * q 0) ^ 2 - l * (l + 1) : ℝ) * R (q 0) = 0) :
    let U := fun p : EuclideanSpace ℝ (Fin 3) =>
      R (p 0) * DLMF.Legendre.ferrersP l m (Real.cos (p 1)) * exp (I * m * p 2)
    orthogonalLaplacian
      (fun j p => if j = 0 then 1 else if j = 1 then p 0 else p 0 * Real.sin (p 1)) U q +
        k ^ 2 * U q = 0 := by
  -- Temme indexes the angular modes by admissible degree and order.
  let h := fun j : Fin 3 => fun p : EuclideanSpace ℝ (Fin 3) =>
    if j = 0 then 1 else if j = 1 then p 0 else p 0 * Real.sin (p 1)
  let P := DLMF.Legendre.ferrersP l m
  let Y := fun t : ℝ => P (Real.cos t)
  let E := fun t : ℝ => exp (I * m * t)
  have hc (j : Fin 3) : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 3) => p j) :=
    (contDiff_coordinate (n := 2) j).differentiable (by decide)
  have hsin : 0 < Real.sin (q 1) := Real.sin_pos_of_mem_Ioo hθ
  have hh (j : Fin 3) : DifferentiableAt ℝ (h j) q := by
    fin_cases j
    · simp [h]
    · simpa [h] using (hc 0).differentiableAt (x := q)
    · simpa [h, Function.comp_def] using (hc 0).differentiableAt.fun_mul
        ((Real.differentiable_sin.differentiableAt).comp q (hc 1).differentiableAt)
  have hne (j : Fin 3) : h j q ≠ 0 := by
    fin_cases j <;> simp [h, hr.ne', hsin.ne']
  have hprod (p : EuclideanSpace ℝ (Fin 3)) : ∏ j, h j p = (p 0) ^ 2 * Real.sin (p 1) := by
    simp [Fin.prod_univ_three, h, pow_two, mul_assoc]
  have hw₀ (t : ℝ) : (∏ j, h j (coordinateLine q 0 t)) / h 0 (coordinateLine q 0 t) ^ 2 =
      Real.sin (q 1) * (0 + 1 * t ^ 2) := by
    rw [hprod]
    simp [h, mul_comm]
  have hw₁ (t : ℝ) : (∏ j, h j (coordinateLine q 1 t)) / h 1 (coordinateLine q 1 t) ^ 2 =
      Real.sin t := by
    rw [hprod]
    simp only [h, coordinateLine_apply, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_false,
      ite_true]
    field_simp [hr.ne']
  have hw₂ (t : ℝ) : (∏ j, h j (coordinateLine q 2 t)) / h 2 (coordinateLine q 2 t) ^ 2 =
      (Real.sin (q 1))⁻¹ := by
    simp [hprod, h, mul_pow]
    field_simp [hr.ne', hsin.ne']
  have hcos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Real.pi) : Real.cos t ∈ Ioo (-1 : ℝ) 1 := by
    apply abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp ?_)
    nlinarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos (Real.sin_pos_of_mem_Ioo ht)]
  have hP (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : ContDiffAt ℝ 2 P x := by
    let Q := DLMF.Legendre.ferrersPCont (l : ℂ) (m : ℂ)
    have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        using abs_lt.mpr hx
    have hQa : AnalyticAt ℂ Q x := DLMF.Legendre.ferrersPCont_analytic l m _ hball
    have hQc : ContDiffAt ℝ 2 Q x := hQa.contDiffAt.restrict_scalars ℝ
    have h := hQc.comp x Complex.ofRealCLM.contDiff.contDiffAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (DLMF.Legendre.ferrersPCont_ofReal l m hy).symm
  have hcos0 := hcos (q 1) hθ
  have hY : ContDiffAt ℝ 2 Y (q 1) :=
    (hP (Real.cos (q 1)) hcos0).comp _ Real.contDiff_cos.contDiffAt
  have hE : ContDiffAt ℝ 2 E (q 2) := (contDiff_azimuthalExp m).contDiffAt
  have hY' : (fun t => (Real.sin t : ℂ) * deriv Y t) =ᶠ[𝓝 (q 1)]
      fun t => -((Real.sin t : ℂ) ^ 2) * deriv P (Real.cos t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    have hd := ((hP (Real.cos t) (hcos t ht)).differentiableAt (by decide)).hasDerivAt
    have hy := (hd.scomp t (Real.hasDerivAt_cos t)).deriv
    -- Unfold the scalar action of the chain rule for `Y = P ∘ cos`.
    change deriv Y t = (-Real.sin t) • deriv P (Real.cos t) at hy
    rw [hy, Complex.real_smul, ofReal_neg]
    ring
  have hP' : HasDerivAt (deriv P) (iteratedDeriv 2 P (Real.cos (q 1))) (Real.cos (q 1)) := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact (((hP _ hcos0).derivWithin (m := 1) (by decide)).differentiableAt
      (by decide)).hasDerivAt
  have hY₂ : deriv (fun t => (Real.sin t : ℂ) * deriv Y t) (q 1) =
      (Real.sin (q 1) : ℂ) * ((Real.sin (q 1) : ℂ) ^ 2 * iteratedDeriv 2 P (Real.cos (q 1)) -
        2 * Real.cos (q 1) * deriv P (Real.cos (q 1))) := by
    rw [hY'.deriv_eq]
    have hs := ((Real.hasDerivAt_sin (q 1)).ofReal_comp.pow 2).neg
    have hcomp := hP'.scomp (q 1) (Real.hasDerivAt_cos (q 1))
    have h := (hs.fun_mul hcomp).deriv
    simp only [Pi.neg_apply, Pi.pow_apply, Function.comp_apply, Complex.real_smul, ofReal_neg,
      Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    refine h.trans ?_
    ring
  have hR₂ : deriv (fun t : ℝ => ((Real.sin (q 1) * (0 + 1 * t ^ 2) : ℝ) : ℂ) *
      deriv R t) (q 0) = (Real.sin (q 1) : ℂ) * ((q 0 : ℂ) ^ 2 *
        iteratedDeriv 2 R (q 0) + 2 * q 0 * deriv R (q 0)) := by
    simpa only [one_mul, zero_add, ofReal_pow, ofReal_mul, ofReal_ofNat, ofReal_one, mul_one] using
      deriv_quadratic_mul_deriv R (q 0) (Real.sin (q 1)) 0 1 hR
  have hsinSq : 1 - (Real.cos (q 1) : ℂ) ^ 2 = (Real.sin (q 1) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sin_sq (q 1)).symm
  have hP_ode := DLMF.Legendre.ferrersP_ode (l : ℂ) (m : ℂ) hcos0
  rw [hsinSq] at hP_ode
  have hY₃ : (Real.sin (q 1) : ℂ) ^ 2 * iteratedDeriv 2 P (Real.cos (q 1)) -
      2 * Real.cos (q 1) * deriv P (Real.cos (q 1)) =
      -(((l : ℂ) * (l + 1) - (m : ℂ) ^ 2 / (Real.sin (q 1) : ℂ) ^ 2) * Y (q 1)) :=
    eq_neg_of_add_eq_zero_left hP_ode
  dsimp only
  rw [orthogonalLaplacian_three_product R Y E h q hh hne hR hY hE, hprod]
  simp only [hw₀, hw₁, hw₂, hR₂, hY₂, hY₃, deriv_const_mul_field,
    ← iteratedDeriv_two_eq_deriv_deriv, E, iteratedDeriv_two_azimuthalExp]
  have hR₃ := eq_neg_of_add_eq_zero_left hrode
  rw [hR₃]
  have hrC : (q 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hsC : (Real.sin (q 1) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin.ne'
  push_cast at hsC ⊢
  generalize sin (q 1 : ℂ) = u at hsC ⊢
  generalize exp (I * m * q 2) = w
  field_simp [hrC, hsC]
  ring

/-- Cylindrical separated Laplacian for equal transverse scale factors. -/
private theorem orthogonalLaplacian_cylinder_equal_scales
    (X Y Z : ℝ → ℂ) (H : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (hH : DifferentiableAt ℝ H q) (hH₀ : H q ≠ 0)
    (hH₂ : ∀ t : ℝ, H (coordinateLine q 2 t) = H q)
    (hX : ContDiffAt ℝ 2 X (q 0)) (hY : ContDiffAt ℝ 2 Y (q 1))
    (hZ : ContDiffAt ℝ 2 Z (q 2)) :
    orthogonalLaplacian (fun j p => if j = 2 then 1 else H p)
        (fun p => X (p 0) * Y (p 1) * Z (p 2)) q =
      ((H q : ℂ) ^ 2)⁻¹ *
        (iteratedDeriv 2 X (q 0) * Y (q 1) * Z (q 2) +
         X (q 0) * iteratedDeriv 2 Y (q 1) * Z (q 2)) +
      X (q 0) * Y (q 1) * iteratedDeriv 2 Z (q 2) := by
  let U := fun p : EuclideanSpace ℝ (Fin 3) => X (p 0) * Y (p 1) * Z (p 2)
  let h := fun j : Fin 3 => fun p : EuclideanSpace ℝ (Fin 3) => if j = 2 then 1 else H p
  have hh (j : Fin 3) : DifferentiableAt ℝ (h j) q := by
    by_cases hj : j = 2
    · simp [h, hj]
    · simpa only [h, hj, ite_false] using hH
  have hne (j : Fin 3) : h j q ≠ 0 := by
    by_cases hj : j = 2 <;> simp [h, hj, hH₀]
  have hprod (p : EuclideanSpace ℝ (Fin 3)) : (∏ j, h j p) = H p ^ 2 := by
    simp [Fin.prod_univ_three, h, pow_two]
  have hU : ContDiffAt ℝ 2 U q :=
    ((hX.comp q (contDiff_coordinate 0).contDiffAt).mul
      (hY.comp q (contDiff_coordinate 1).contDiffAt)).mul
      (hZ.comp q (contDiff_coordinate 2).contDiffAt)
  have hU₀ : U ∘ coordinateLine q 0 = fun t : ℝ => (Y (q 1) * Z (q 2)) * X t := by
    funext t
    simp [U, mul_assoc, mul_comm]
  have hU₁ : U ∘ coordinateLine q 1 = fun t : ℝ => (X (q 0) * Z (q 2)) * Y t := by
    funext t
    simp [U, mul_assoc, mul_comm, mul_left_comm]
  have hU₂ : U ∘ coordinateLine q 2 = fun t : ℝ => (X (q 0) * Y (q 1)) * Z t := by
    funext t
    simp [U]
  have hline (j : Fin 3) : ContinuousAt (fun t => H (coordinateLine q j t)) (q j) := by
    exact hH.continuousAt.comp_of_eq (continuous_coordinateLine q j).continuousAt
      (coordinateLine_self q j)
  have hw (j : Fin 3) (hj : j ≠ 2) :
      (fun t => (∏ k, h k (coordinateLine q j t)) / h j (coordinateLine q j t) ^ 2) =ᶠ[𝓝 (q j)]
        (fun _ => 1) := by
    have hpos : ∀ᶠ t in 𝓝 (q j), H (coordinateLine q j t) ≠ 0 :=
      (hline j).eventually_ne (by simpa using hH₀)
    filter_upwards [hpos] with t ht
    simp only [hprod, h, hj, ite_false, div_self (pow_ne_zero _ ht)]
  have he (j : Fin 3) (hj : j ≠ 2) :
      deriv (fun t => ((∏ k, h k (coordinateLine q j t)) / h j (coordinateLine q j t) ^ 2) •
          deriv (U ∘ coordinateLine q j) t) (q j) =
        deriv (deriv (U ∘ coordinateLine q j)) (q j) := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hw j hj] with t ht
    rw [ht, one_smul]
  have he₂ :
      (fun t => ((∏ k, h k (coordinateLine q 2 t)) / h 2 (coordinateLine q 2 t) ^ 2) •
          deriv (U ∘ coordinateLine q 2) t) =
        fun t => ((H q : ℂ) ^ 2) * deriv (U ∘ coordinateLine q 2) t := by
    funext t
    simp [hprod, h, hH₂, Complex.real_smul]
  rw [orthogonalLaplacian_eq_sum_deriv_coordinateLine h U q hh hne hU, hprod,
    Fin.sum_univ_three, he 0 (by decide), he 1 (by decide), he₂, hU₀, hU₁, hU₂]
  have hd (f : ℝ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [hd, deriv_const_mul_field', Complex.real_smul, ofReal_inv, ofReal_pow]
  field_simp [ofReal_ne_zero.mpr hH₀]

/-- Elliptic-cylinder separation into the angular and modified Mathieu equations,
Temme §10.2.3. -/
theorem helmholtz_elliptic_product (X Θ Z : ℝ → ℂ) (a k kz c : ℝ)
    (hc : 0 < c) (q : EuclideanSpace ℝ (Fin 3))
    (hq : 0 < Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2)
    (hX : ContDiffAt ℝ 2 X (q 0)) (hΘ : ContDiffAt ℝ 2 Θ (q 1))
    (hZ : ContDiffAt ℝ 2 Z (q 2))
    (hXode : iteratedDeriv 2 X (q 0) -
      (a - c ^ 2 * (k ^ 2 - kz ^ 2) / 2 * Real.cosh (2 * q 0) : ℝ) * X (q 0) = 0)
    (hΘode : iteratedDeriv 2 Θ (q 1) +
      (a - c ^ 2 * (k ^ 2 - kz ^ 2) / 2 * Real.cos (2 * q 1) : ℝ) * Θ (q 1) = 0)
    (hZode : iteratedDeriv 2 Z (q 2) + kz ^ 2 * Z (q 2) = 0) :
    let U := fun p : EuclideanSpace ℝ (Fin 3) => X (p 0) * Θ (p 1) * Z (p 2)
    orthogonalLaplacian (fun j p => if j = 2 then 1 else
      c * Real.sqrt (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2)) U q + k ^ 2 * U q = 0 := by
  let H := fun p : EuclideanSpace ℝ (Fin 3) =>
    c * Real.sqrt (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2)
  have hH₀ : 0 < H q := mul_pos hc (Real.sqrt_pos.mpr hq)
  have hH : DifferentiableAt ℝ H q := by
    have hg : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
        Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2) q :=
      (((Real.hasDerivAt_sinh _).differentiableAt.comp q
          ((contDiff_coordinate (n := 2) 0).differentiable (by decide)).differentiableAt).pow 2).add
        (((Real.hasDerivAt_sin _).differentiableAt.comp q
          ((contDiff_coordinate (n := 2) 1).differentiable (by decide)).differentiableAt).pow 2)
    exact ((Real.hasDerivAt_sqrt hq.ne').differentiableAt.comp q hg).const_mul c
  have hH₂ (t : ℝ) : H (coordinateLine q 2 t) = H q := by simp [H]
  have hsq : H q ^ 2 =
      c ^ 2 * (Real.cosh (2 * q 0) - Real.cos (2 * q 1)) / 2 := by
    unfold H
    rw [mul_pow, Real.sq_sqrt hq.le, Real.cosh_two_mul, Real.cos_two_mul', Real.cosh_sq,
      Real.cos_sq']
    ring
  dsimp only
  rw [orthogonalLaplacian_cylinder_equal_scales X Θ Z H q hH hH₀.ne' hH₂ hX hΘ hZ]
  have h₀ := sub_eq_zero.mp hXode
  have h₁ := eq_neg_of_add_eq_zero_left hΘode
  have h₂ := eq_neg_of_add_eq_zero_left hZode
  rw [h₀, h₁, h₂]
  field_simp [ofReal_ne_zero.mpr hH₀.ne']
  have hs := congrArg (fun x : ℝ => (x : ℂ)) hsq
  push_cast at hs ⊢
  linear_combination ((k : ℂ) ^ 2 - (kz : ℂ) ^ 2) * X (q 0) * Θ (q 1) * Z (q 2) * hs

/-- Parabolic-cylinder separation into Weber equations,
Temme §10.2.4. -/
theorem helmholtz_parabolic_product (U V Z : ℝ → ℂ) (a k kz : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (hq : 0 < (q 0) ^ 2 + (q 1) ^ 2)
    (hU : ContDiffAt ℝ 2 U (q 0)) (hV : ContDiffAt ℝ 2 V (q 1))
    (hZ : ContDiffAt ℝ 2 Z (q 2))
    (hUode : iteratedDeriv 2 U (q 0) +
      ((k ^ 2 - kz ^ 2) * (q 0) ^ 2 - a : ℝ) * U (q 0) = 0)
    (hVode : iteratedDeriv 2 V (q 1) +
      ((k ^ 2 - kz ^ 2) * (q 1) ^ 2 + a : ℝ) * V (q 1) = 0)
    (hZode : iteratedDeriv 2 Z (q 2) + kz ^ 2 * Z (q 2) = 0) :
    let F := fun p : EuclideanSpace ℝ (Fin 3) => U (p 0) * V (p 1) * Z (p 2)
    orthogonalLaplacian (fun j p => if j = 2 then 1 else
      Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) F q + k ^ 2 * F q = 0 := by
  let H := fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)
  have hH₀ : 0 < H q := Real.sqrt_pos.mpr hq
  have hH : DifferentiableAt ℝ H q := by
    have hg : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
        (p 0) ^ 2 + (p 1) ^ 2) q :=
      (((contDiff_coordinate (n := 2) 0).differentiable (by decide)).differentiableAt.pow 2).add
        (((contDiff_coordinate (n := 2) 1).differentiable (by decide)).differentiableAt.pow 2)
    exact (Real.hasDerivAt_sqrt hq.ne').differentiableAt.comp q hg
  have hH₂ (t : ℝ) : H (coordinateLine q 2 t) = H q := by simp [H]
  have hsq : H q ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt hq.le
  dsimp only
  rw [orthogonalLaplacian_cylinder_equal_scales U V Z H q hH hH₀.ne' hH₂ hU hV hZ,
    eq_neg_of_add_eq_zero_left hUode, eq_neg_of_add_eq_zero_left hVode,
    eq_neg_of_add_eq_zero_left hZode]
  field_simp [ofReal_ne_zero.mpr hH₀.ne']
  have hs := congrArg (fun x : ℝ => (x : ℂ)) hsq
  push_cast at hs ⊢
  linear_combination ((k : ℂ) ^ 2 - (kz : ℂ) ^ 2) * U (q 0) * V (q 1) * Z (q 2) * hs

/-- The radial factor `A = ξ² + σ` of spheroidal coordinates. -/
private def spheroidalA (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (p 0) ^ 2 + σ

/-- The angular factor `B = 1 - η²` of spheroidal coordinates. -/
private def spheroidalB (p : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - (p 1) ^ 2

/-- The factor `D = ξ² + σ η²` of spheroidal coordinates. -/
private def spheroidalD (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (p 0) ^ 2 + σ * (p 1) ^ 2

/-- The spheroidal scale factors `h_ξ = c √(D/A)`, `h_η = c √(D/B)` and `h_φ = c √(AB)`. -/
private def spheroidalScale (σ c : ℝ) (j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if j = 0 then c * Real.sqrt (spheroidalD σ p / spheroidalA σ p)
  else if j = 1 then c * Real.sqrt (spheroidalD σ p / spheroidalB p)
  else c * Real.sqrt (spheroidalA σ p * spheroidalB p)

/-- The factors `A`, `B` and `D` of spheroidal coordinates are smooth. -/
private theorem contDiff_spheroidalFactors (σ : ℝ) :
    ContDiff ℝ 2 (spheroidalA σ) ∧ ContDiff ℝ 2 spheroidalB ∧ ContDiff ℝ 2 (spheroidalD σ) := by
  have hcoord (j : Fin 3) : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) => p j) :=
    contDiff_coordinate j
  refine ⟨?_, ?_, ?_⟩
  · unfold spheroidalA; fun_prop
  · unfold spheroidalB; fun_prop
  · unfold spheroidalD; fun_prop

/-- Where `A`, `B` and `D` are positive, the spheroidal scale factors are differentiable. -/
private theorem differentiableAt_spheroidalScale {σ c : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (ha : 0 < spheroidalA σ q) (hb : 0 < spheroidalB q) (hd : 0 < spheroidalD σ q)
    (j : Fin 3) : DifferentiableAt ℝ (spheroidalScale σ c j) q := by
  obtain ⟨hAc, hBc, hDc⟩ := contDiff_spheroidalFactors σ
  have hAd := (hAc.differentiable (by decide)).differentiableAt (x := q)
  have hBd := (hBc.differentiable (by decide)).differentiableAt (x := q)
  have hDd := (hDc.differentiable (by decide)).differentiableAt (x := q)
  have hfracA : DifferentiableAt ℝ (fun p => spheroidalD σ p / spheroidalA σ p) q := by
    simpa only [div_eq_mul_inv] using hDd.fun_mul (hAd.fun_inv ha.ne')
  have hfracB : DifferentiableAt ℝ (fun p => spheroidalD σ p / spheroidalB p) q := by
    simpa only [div_eq_mul_inv] using hDd.fun_mul (hBd.fun_inv hb.ne')
  unfold spheroidalScale
  fin_cases j
  · norm_num
    exact ((Real.hasDerivAt_sqrt (div_pos hd ha).ne').differentiableAt.comp q hfracA).const_mul c
  · norm_num
    exact ((Real.hasDerivAt_sqrt (div_pos hd hb).ne').differentiableAt.comp q hfracB).const_mul c
  · norm_num
    exact ((Real.hasDerivAt_sqrt (mul_pos ha hb).ne').differentiableAt.comp q
      (hAd.mul hBd)).const_mul c

/-- Where `A`, `B` and `D` are positive and `c > 0`, the spheroidal scale factors are
nonzero. -/
private theorem spheroidalScale_ne_zero {σ c : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (ha : 0 < spheroidalA σ q) (hb : 0 < spheroidalB q) (hd : 0 < spheroidalD σ q)
    (j : Fin 3) : spheroidalScale σ c j q ≠ 0 := by
  fin_cases j
  · simpa [spheroidalScale] using (mul_pos hc (Real.sqrt_pos.mpr (div_pos hd ha))).ne'
  · simpa [spheroidalScale] using (mul_pos hc (Real.sqrt_pos.mpr (div_pos hd hb))).ne'
  · simpa [spheroidalScale] using (mul_pos hc (Real.sqrt_pos.mpr (mul_pos ha hb))).ne'

/-- The product of the spheroidal scale factors is `h_ξ h_η h_φ = c³ D`. -/
private theorem prod_spheroidalScale {σ c : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hpA : 0 < spheroidalA σ p) (hpB : 0 < spheroidalB p) (hpD : 0 < spheroidalD σ p) :
    ∏ j, spheroidalScale σ c j p = c ^ 3 * spheroidalD σ p := by
  have hrad : spheroidalD σ p / spheroidalA σ p * (spheroidalD σ p / spheroidalB p) *
      (spheroidalA σ p * spheroidalB p) = (spheroidalD σ p) ^ 2 := by
    field_simp [hpA.ne', hpB.ne']
  have hroot : Real.sqrt (spheroidalD σ p / spheroidalA σ p) *
      Real.sqrt (spheroidalD σ p / spheroidalB p) *
      Real.sqrt (spheroidalA σ p * spheroidalB p) = spheroidalD σ p := by
    rw [← Real.sqrt_mul (div_nonneg hpD.le hpA.le),
      ← Real.sqrt_mul (mul_nonneg (div_nonneg hpD.le hpA.le) (div_nonneg hpD.le hpB.le)),
      hrad, Real.sqrt_sq hpD.le]
  norm_num [spheroidalScale, Fin.prod_univ_three]
  linear_combination c ^ 3 * hroot

/-- The radial metric weight `h_ξ h_η h_φ / h_ξ² = c A`. -/
private theorem spheroidalWeight_zero {σ c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hpA : 0 < spheroidalA σ p) (hpB : 0 < spheroidalB p) (hpD : 0 < spheroidalD σ p) :
    (∏ j, spheroidalScale σ c j p) / (spheroidalScale σ c 0 p) ^ 2 = c * spheroidalA σ p := by
  rw [prod_spheroidalScale hpA hpB hpD]
  simp only [spheroidalScale, ite_true, mul_pow,
    Real.sq_sqrt (div_pos hpD hpA).le]
  field_simp [hc.ne', hpA.ne', hpD.ne']

/-- The angular metric weight `h_ξ h_η h_φ / h_η² = c B`. -/
private theorem spheroidalWeight_one {σ c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hpA : 0 < spheroidalA σ p) (hpB : 0 < spheroidalB p) (hpD : 0 < spheroidalD σ p) :
    (∏ j, spheroidalScale σ c j p) / (spheroidalScale σ c 1 p) ^ 2 = c * spheroidalB p := by
  rw [prod_spheroidalScale hpA hpB hpD]
  norm_num [spheroidalScale, mul_pow, Real.sq_sqrt (div_pos hpD hpB).le]
  field_simp [hc.ne', hpB.ne', hpD.ne']

/-- The azimuthal metric weight `h_ξ h_η h_φ / h_φ² = c D / (A B)`. -/
private theorem spheroidalWeight_two {σ c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hpA : 0 < spheroidalA σ p) (hpB : 0 < spheroidalB p) (hpD : 0 < spheroidalD σ p) :
    (∏ j, spheroidalScale σ c j p) / (spheroidalScale σ c 2 p) ^ 2 =
      c * spheroidalD σ p / (spheroidalA σ p * spheroidalB p) := by
  rw [prod_spheroidalScale hpA hpB hpD]
  norm_num [spheroidalScale, mul_pow, Real.sq_sqrt (mul_pos hpA hpB).le]
  field_simp [hc.ne', hpA.ne', hpB.ne']

/-- A continuous function positive at `q` stays positive near `q j` along the `j`th coordinate
line. -/
private theorem eventually_pos_comp_coordinateLine {q : EuclideanSpace ℝ (Fin 3)} (j : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) (hpos : 0 < f q) :
    ∀ᶠ t : ℝ in 𝓝 (q j), 0 < f (coordinateLine q j t) := by
  have hg := (hf.comp (continuous_coordinateLine q j)).continuousAt (x := q j)
  exact ContinuousAt.eventually_lt continuousAt_const hg (by simpa using hpos)

/-- Near the base point, the three spheroidal factors stay positive along a coordinate line. -/
private theorem eventually_spheroidalFactors_pos {σ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (ha : 0 < spheroidalA σ q) (hb : 0 < spheroidalB q) (hd : 0 < spheroidalD σ q)
    (j : Fin 3) : ∀ᶠ t : ℝ in 𝓝 (q j), 0 < spheroidalA σ (coordinateLine q j t) ∧
      0 < spheroidalB (coordinateLine q j t) ∧ 0 < spheroidalD σ (coordinateLine q j t) := by
  obtain ⟨hAc, hBc, hDc⟩ := contDiff_spheroidalFactors σ
  filter_upwards [eventually_pos_comp_coordinateLine j hAc.continuous ha,
    eventually_pos_comp_coordinateLine j hBc.continuous hb,
    eventually_pos_comp_coordinateLine j hDc.continuous hd] with t htA htB htD
  exact ⟨htA, htB, htD⟩

/-- The radial flux term `∂_ξ (c A ∂_ξ R) = c (A R'' + 2ξ R')` of the spheroidal Laplacian. -/
private theorem deriv_spheroidalWeight_zero_mul_deriv {σ c : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {R : ℝ → ℂ} (hc : 0 < c) (ha : 0 < spheroidalA σ q) (hb : 0 < spheroidalB q)
    (hd : 0 < spheroidalD σ q) (hR : ContDiffAt ℝ 2 R (q 0)) :
    deriv (fun t => ((((∏ j, spheroidalScale σ c j (coordinateLine q 0 t)) /
        spheroidalScale σ c 0 (coordinateLine q 0 t) ^ 2 : ℝ)) : ℂ) * deriv R t) (q 0) =
      (c : ℂ) * (((spheroidalA σ q : ℝ) : ℂ) * iteratedDeriv 2 R (q 0) +
        (2 * q 0 : ℝ) * deriv R (q 0)) := by
  have hev : (fun t => ((((∏ j, spheroidalScale σ c j (coordinateLine q 0 t)) /
      spheroidalScale σ c 0 (coordinateLine q 0 t) ^ 2 : ℝ)) : ℂ) * deriv R t) =ᶠ[𝓝 (q 0)]
      fun t => ((c * (σ + 1 * t ^ 2) : ℝ) : ℂ) * deriv R t := by
    filter_upwards [eventually_spheroidalFactors_pos ha hb hd 0] with t ⟨htA, htB, htD⟩
    simp [spheroidalWeight_zero hc htA htB htD, spheroidalA, add_comm]
  rw [hev.deriv_eq]
  simpa [spheroidalA, add_comm] using deriv_quadratic_mul_deriv R (q 0) c σ 1 hR

/-- The angular flux term `∂_η (c B ∂_η S) = c (B S'' - 2η S')` of the spheroidal Laplacian. -/
private theorem deriv_spheroidalWeight_one_mul_deriv {σ c : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {S : ℝ → ℂ} (hc : 0 < c) (ha : 0 < spheroidalA σ q) (hb : 0 < spheroidalB q)
    (hd : 0 < spheroidalD σ q) (hS : ContDiffAt ℝ 2 S (q 1)) :
    deriv (fun t => ((((∏ j, spheroidalScale σ c j (coordinateLine q 1 t)) /
        spheroidalScale σ c 1 (coordinateLine q 1 t) ^ 2 : ℝ)) : ℂ) * deriv S t) (q 1) =
      (c : ℂ) * (((spheroidalB q : ℝ) : ℂ) * iteratedDeriv 2 S (q 1) -
        (2 * q 1 : ℝ) * deriv S (q 1)) := by
  have hev : (fun t => ((((∏ j, spheroidalScale σ c j (coordinateLine q 1 t)) /
      spheroidalScale σ c 1 (coordinateLine q 1 t) ^ 2 : ℝ)) : ℂ) * deriv S t) =ᶠ[𝓝 (q 1)]
      fun t => ((c * (1 + (-1) * t ^ 2) : ℝ) : ℂ) * deriv S t := by
    filter_upwards [eventually_spheroidalFactors_pos ha hb hd 1] with t ⟨htA, htB, htD⟩
    simp [spheroidalWeight_one hc htA htB htD, spheroidalB, sub_eq_add_neg]
  rw [hev.deriv_eq]
  simpa [spheroidalB, sub_eq_add_neg, neg_mul] using
    deriv_quadratic_mul_deriv S (q 1) c 1 (-1) hS

/-- Along the azimuthal coordinate line the metric weight is constant, `c D / (A B)`. -/
private theorem spheroidalWeight_two_coordinateLine {σ c : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (ha : 0 < spheroidalA σ q) (hb : 0 < spheroidalB q)
    (hd : 0 < spheroidalD σ q) (t : ℝ) :
    (∏ j, spheroidalScale σ c j (coordinateLine q 2 t)) /
      spheroidalScale σ c 2 (coordinateLine q 2 t) ^ 2 =
        c * spheroidalD σ q / (spheroidalA σ q * spheroidalB q) := by
  have hA₂ : spheroidalA σ (coordinateLine q 2 t) = spheroidalA σ q := by simp [spheroidalA]
  have hB₂ : spheroidalB (coordinateLine q 2 t) = spheroidalB q := by simp [spheroidalB]
  have hD₂ : spheroidalD σ (coordinateLine q 2 t) = spheroidalD σ q := by simp [spheroidalD]
  rw [spheroidalWeight_two hc (hA₂.symm ▸ ha) (hB₂.symm ▸ hb) (hD₂.symm ▸ hd), hA₂, hB₂, hD₂]

/-- Spheroidal separation with a signed shift of the squared radial coordinate.
The choices `σ = 1` and `σ = -1` give the oblate and prolate equations, respectively. -/
theorem helmholtz_spheroidal_product (R S : ℝ → ℂ) (m : ℤ)
    (σ Λ k c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (hc : 0 < c)
    (ha : 0 < (q 0) ^ 2 + σ) (hb : 0 < 1 - (q 1) ^ 2)
    (hd : 0 < (q 0) ^ 2 + σ * (q 1) ^ 2)
    (hR : ContDiffAt ℝ 2 R (q 0)) (hS : ContDiffAt ℝ 2 S (q 1))
    (hRode : ((q 0) ^ 2 + σ : ℝ) * iteratedDeriv 2 R (q 0) +
      (2 * q 0 : ℝ) * deriv R (q 0) +
      (c ^ 2 * k ^ 2 * (q 0) ^ 2 - Λ + σ * (m : ℝ) ^ 2 / ((q 0) ^ 2 + σ) : ℝ) *
        R (q 0) = 0)
    (hSode : (1 - (q 1) ^ 2 : ℝ) * iteratedDeriv 2 S (q 1) -
      (2 * q 1 : ℝ) * deriv S (q 1) +
      (Λ + σ * c ^ 2 * k ^ 2 * (q 1) ^ 2 - (m : ℝ) ^ 2 / (1 - (q 1) ^ 2) : ℝ) *
        S (q 1) = 0) :
    let A := fun p : EuclideanSpace ℝ (Fin 3) => (p 0) ^ 2 + σ
    let B := fun p : EuclideanSpace ℝ (Fin 3) => 1 - (p 1) ^ 2
    let D := fun p : EuclideanSpace ℝ (Fin 3) => (p 0) ^ 2 + σ * (p 1) ^ 2
    let U := fun p : EuclideanSpace ℝ (Fin 3) => R (p 0) * S (p 1) * exp (I * m * p 2)
    orthogonalLaplacian (fun j p => if j = 0 then c * Real.sqrt (D p / A p)
      else if j = 1 then c * Real.sqrt (D p / B p) else c * Real.sqrt (A p * B p)) U q +
      k ^ 2 * U q = 0 := by
  let E := fun t : ℝ => exp (I * m * t)
  have hE : ContDiffAt ℝ 2 E (q 2) := (contDiff_azimuthalExp m).contDiffAt
  dsimp only
  -- Name the scale factors and the azimuthal factor so that the product formula applies.
  change orthogonalLaplacian (spheroidalScale σ c) (fun p => R (p 0) * S (p 1) * E (p 2)) q +
      k ^ 2 * (R (q 0) * S (q 1) * E (q 2)) = 0
  rw [orthogonalLaplacian_three_product R S E (spheroidalScale σ c) q
      (differentiableAt_spheroidalScale ha hb hd) (spheroidalScale_ne_zero hc ha hb hd) hR hS hE,
    prod_spheroidalScale ha hb hd]
  simp only [deriv_spheroidalWeight_zero_mul_deriv hc ha hb hd hR,
    deriv_spheroidalWeight_one_mul_deriv hc ha hb hd hS,
    spheroidalWeight_two_coordinateLine hc ha hb hd, deriv_const_mul_field,
    ← iteratedDeriv_two_eq_deriv_deriv, E, iteratedDeriv_two_azimuthalExp]
  have hR' : (spheroidalA σ q : ℂ) * iteratedDeriv 2 R (q 0) + (2 * q 0 : ℝ) * deriv R (q 0) =
      -((c ^ 2 * k ^ 2 * (q 0) ^ 2 - Λ + σ * (m : ℝ) ^ 2 / spheroidalA σ q : ℝ) * R (q 0)) :=
    eq_neg_of_add_eq_zero_left hRode
  have hS' : (spheroidalB q : ℂ) * iteratedDeriv 2 S (q 1) - (2 * q 1 : ℝ) * deriv S (q 1) =
      -((Λ + σ * c ^ 2 * k ^ 2 * (q 1) ^ 2 - (m : ℝ) ^ 2 / spheroidalB q : ℝ) * S (q 1)) :=
    eq_neg_of_add_eq_zero_left hSode
  rw [hR', hS']
  have hAc' : (spheroidalA σ q : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hBc' : (spheroidalB q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hDc' : (spheroidalD σ q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  push_cast
  field_simp [hAc', hBc', hDc', hc']
  unfold spheroidalA spheroidalB spheroidalD
  push_cast
  ring

/-- Oblate separation with the radial and angular spheroidal equations,
Temme §10.2.5. -/
theorem helmholtz_oblate_product (R S : ℝ → ℂ) (m : ℤ) (separationConstant k c : ℝ)
    (hc : 0 < c) (q : EuclideanSpace ℝ (Fin 3))
    (hξ : 0 < q 0) (hη : q 1 ∈ Ioo (-1 : ℝ) 1)
    (hR : ContDiffAt ℝ 2 R (q 0)) (hS : ContDiffAt ℝ 2 S (q 1))
    (hRode : (1 + (q 0) ^ 2 : ℝ) * iteratedDeriv 2 R (q 0) +
      (2 * q 0 : ℝ) * deriv R (q 0) +
      (c ^ 2 * k ^ 2 * (q 0) ^ 2 - separationConstant +
        (m : ℝ) ^ 2 / (1 + (q 0) ^ 2) : ℝ) * R (q 0) = 0)
    (hSode : (1 - (q 1) ^ 2 : ℝ) * iteratedDeriv 2 S (q 1) -
      (2 * q 1 : ℝ) * deriv S (q 1) +
      (separationConstant + c ^ 2 * k ^ 2 * (q 1) ^ 2 -
        (m : ℝ) ^ 2 / (1 - (q 1) ^ 2) : ℝ) * S (q 1) = 0) :
    let U := fun p : EuclideanSpace ℝ (Fin 3) => R (p 0) * S (p 1) * exp (I * m * p 2)
    orthogonalLaplacian (fun j p => if j = 0 then
      c * Real.sqrt (((p 0) ^ 2 + (p 1) ^ 2) / (1 + (p 0) ^ 2)) else if j = 1 then
      c * Real.sqrt (((p 0) ^ 2 + (p 1) ^ 2) / (1 - (p 1) ^ 2)) else
      c * Real.sqrt ((1 + (p 0) ^ 2) * (1 - (p 1) ^ 2))) U q + k ^ 2 * U q = 0 := by
  have ha : 0 < (q 0) ^ 2 + (1 : ℝ) := by positivity
  have hb : 0 < 1 - (q 1) ^ 2 := sub_pos.mpr
    ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr hη))
  have hd : 0 < (q 0) ^ 2 + (1 : ℝ) * (q 1) ^ 2 := by positivity
  simpa only [one_mul, add_comm] using
    (helmholtz_spheroidal_product R S m 1 separationConstant k c q hc ha hb hd hR hS
      (by simpa only [one_mul, add_comm ((q 0) ^ 2) 1] using hRode)
      (by simpa only [one_mul] using hSode))

end DLMF.WaveEquation
