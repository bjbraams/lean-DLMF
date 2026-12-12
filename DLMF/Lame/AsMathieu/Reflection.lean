module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.EllipticData
import DLMF.Lame.Existence
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reflection and rescaling of the separated boundary problem

The affine map `x ↦ K - c x` reverses the endpoints of the Lamé interval, where `c` is the
elliptic scale. We transport solutions in both directions and show that the eigenvalue
transformation `h ↦ c² h - 2θ` preserves strict order.
-/

noncomputable section

open Set Filter DLMF.Elliptic
open scoped Real Topology

namespace DLMF.Lame

/-- An affine coordinate change multiplies the solution derivative by its slope. -/
private theorem hasDerivAt_sturm_comp_affine {V w : ℝ → ℝ} {h : ℝ}
    (hw : ODE.IsSturmLiouvilleSolution V h w) (A B u : ℝ) :
    HasDerivAt (fun x => w (A + B * x)) (B * deriv w (A + B * u)) u := by
  have h := (hw.hasDerivAt (A + B * u)).comp u
    (((hasDerivAt_id u).const_mul B).const_add A)
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using h

/-- Affine reparametrization scales the Sturm–Liouville equation by the squared slope. -/
private theorem isSturmLiouvilleSolution_comp_affine {V w : ℝ → ℝ} {h : ℝ}
    (hw : ODE.IsSturmLiouvilleSolution V h w) (A B C : ℝ) :
    ODE.IsSturmLiouvilleSolution (fun u => B ^ 2 * V (A + B * u) - C)
      (B ^ 2 * h - C) (fun u => w (A + B * u)) := by
  refine ⟨fun u => (hasDerivAt_sturm_comp_affine hw A B u).differentiableAt, fun u => ?_⟩
  have he : deriv (fun u => w (A + B * u)) = fun u => B * deriv w (A + B * u) :=
    funext fun u => (hasDerivAt_sturm_comp_affine hw A B u).deriv
  rw [he]
  have H := (((hw.2 (A + B * u)).comp u
    (((hasDerivAt_id u).const_mul B).const_add A)).const_mul B)
  refine H.congr_deriv ?_
  simp only [mul_one]
  ring

/-- The reflected elliptic coordinate `K - c x` with scale `c`. -/
private def limitCoordinate (k x : ℝ) : ℝ := limitEllipticK k - limitEllipticScale k * x

/-- The inverse reflected coordinate `(K - x)/c`. -/
private def limitInverseCoordinate (k x : ℝ) : ℝ :=
  (limitEllipticK k - x) / limitEllipticScale k

/-- Reflection takes the origin to the elliptic quarter period. -/
private theorem limitCoordinate_zero (k : ℝ) : limitCoordinate k 0 = limitEllipticK k := by
  simp [limitCoordinate]

/-- Reflection takes `π/2` to the origin. -/
private theorem limitCoordinate_half_pi (k : ℝ) : limitCoordinate k (π / 2) = 0 := by
  rw [limitCoordinate, limitEllipticScale_mul_half_pi, sub_self]

/-- The inverse coordinate takes the origin to `π/2`. -/
private theorem limitInverseCoordinate_zero (k : ℝ) : limitInverseCoordinate k 0 = π / 2 := by
  rw [limitInverseCoordinate, sub_zero, ← limitEllipticScale_mul_half_pi k, mul_div_cancel_left₀ _
    (limitEllipticScale_pos k).ne']

/-- The inverse coordinate takes the elliptic quarter period to zero. -/
private theorem limitInverseCoordinate_K (k : ℝ) :
    limitInverseCoordinate k (limitEllipticK k) = 0 := by simp [limitInverseCoordinate]

/-- Applying the coordinate after its inverse recovers the original point. -/
private theorem limitCoordinate_inverse (k x : ℝ) :
    limitCoordinate k (limitInverseCoordinate k x) = x := by
  rw [limitCoordinate, limitInverseCoordinate, mul_div_cancel₀ _ (limitEllipticScale_pos k).ne']
  ring

/-- Applying the inverse after the reflected coordinate recovers the original point. -/
private theorem limitInverseCoordinate_inverse (k u : ℝ) :
    limitInverseCoordinate k (limitCoordinate k u) = u := by
  rw [limitInverseCoordinate, limitCoordinate, sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (limitEllipticScale_pos k).ne'

/-- The inverse coordinate varies continuously with modulus and position. -/
private theorem continuous_uncurry_limitInverseCoordinate :
    Continuous (fun p : ℝ × ℝ => limitInverseCoordinate p.1 p.2) :=
  ((continuous_limitEllipticK.comp continuous_fst).sub continuous_snd).div
    (continuous_limitEllipticScale.comp continuous_fst)
      (fun p => (limitEllipticScale_pos p.1).ne')

/-- The reflected derivative carries the negative elliptic scale. -/
private theorem hasDerivAt_sturm_comp_limitCoordinate {V w : ℝ → ℝ} {h : ℝ}
    (hw : ODE.IsSturmLiouvilleSolution V h w) (k u : ℝ) :
    HasDerivAt (fun x => w (limitCoordinate k x))
      (-limitEllipticScale k * deriv w (limitCoordinate k u)) u := by
  simpa only [limitCoordinate, neg_mul, sub_eq_add_neg] using
    hasDerivAt_sturm_comp_affine hw (limitEllipticK k) (-limitEllipticScale k) u

/-- The inverse reflection multiplies the derivative by the negative reciprocal scale. -/
private theorem hasDerivAt_sturm_comp_limitInverseCoordinate {V w : ℝ → ℝ} {h : ℝ}
    (hw : ODE.IsSturmLiouvilleSolution V h w) (k u : ℝ) :
    HasDerivAt (fun x => w (limitInverseCoordinate k x))
      (-(limitEllipticScale k)⁻¹ * deriv w (limitInverseCoordinate k u)) u := by
  have he (x : ℝ) : limitInverseCoordinate k x =
      limitEllipticK k / limitEllipticScale k + -(limitEllipticScale k)⁻¹ * x := by
    rw [limitInverseCoordinate, sub_div, div_eq_mul_inv x]
    ring
  simpa only [← he] using hasDerivAt_sturm_comp_affine hw
    (limitEllipticK k / limitEllipticScale k) (-(limitEllipticScale k)⁻¹) u

/-- The transformed eigenvalue `c²h - 2θ` for elliptic scale `c`. -/
private def limitEigenvalueTransform (θ k h : ℝ) : ℝ :=
  limitEllipticScale k ^ 2 * h - 2 * θ

/-- The eigenvalue transformation preserves strict order. -/
private theorem limitEigenvalueTransform_strictMono (θ k : ℝ) :
    StrictMono (limitEigenvalueTransform θ k) :=
  fun _ _ hab => sub_lt_sub_right (mul_lt_mul_of_pos_left hab (sq_pos_of_pos
    (limitEllipticScale_pos k))) _

/-- Reflection carries a Lamé solution to the rescaled boundary equation. -/
private theorem reflected_lameSolution {θ ν k h : ℝ} {w : ℝ → ℝ}
    (hk : k ^ 2 ≤ 1 / 2) (hνk : k ^ 2 * (ν * (ν + 1)) = 4 * θ)
    (hw : ODE.IsSturmLiouvilleSolution (lamePotential ν k) h w) :
    ODE.IsSturmLiouvilleSolution (lameMathieuPotential θ k)
      (limitEigenvalueTransform θ k h) (fun u => w (limitCoordinate k u)) := by
  have hv (u : ℝ) : lamePotential ν k (limitCoordinate k u) =
      4 * θ * Real.jacobiSnOfParameter (limitCoordinate k u) (limitEllipticParameter k) ^ 2 := by
    rw [lamePotential_def, limitEllipticParameter_eq hk, mul_comm (ν * (ν + 1)), hνk]
  have hc (u : ℝ) : limitEllipticK k + (-limitEllipticScale k) * u = limitCoordinate k u := by
    rw [limitCoordinate, neg_mul, sub_eq_add_neg]
  have hV : (fun u => (-limitEllipticScale k) ^ 2 *
      lamePotential ν k (limitEllipticK k + (-limitEllipticScale k) * u) - 2 * θ) =
      lameMathieuPotential θ k := by
    funext u
    rw [hc, neg_sq, hv, lameMathieuPotential, limitCoordinate]
  have H := isSturmLiouvilleSolution_comp_affine hw (limitEllipticK k)
    (-limitEllipticScale k) (2 * θ)
  rw [hV] at H
  simpa only [hc, neg_sq, limitEigenvalueTransform] using H

/-- Inverse reflection carries a solution of the rescaled equation back to Lamé’s equation. -/
private theorem unreflected_lameSolution {θ ν k a : ℝ} {y : ℝ → ℝ}
    (hk : k ^ 2 ≤ 1 / 2) (hνk : k ^ 2 * (ν * (ν + 1)) = 4 * θ)
    (hy : ODE.IsSturmLiouvilleSolution (lameMathieuPotential θ k) a y) :
    ODE.IsSturmLiouvilleSolution (lamePotential ν k) ((a + 2 * θ) / (limitEllipticScale k ^ 2))
      (fun x => y (limitInverseCoordinate k x)) := by
  let s := limitEllipticScale k
  let K := limitEllipticK k
  have hs : s ≠ 0 := (limitEllipticScale_pos k).ne'
  have he (x : ℝ) : K / s + -s⁻¹ * x = limitInverseCoordinate k x := by
    rw [limitInverseCoordinate, sub_div]
    dsimp only [s, K]
    rw [div_eq_mul_inv x]
    ring
  have hv (x : ℝ) : s ^ 2 * lamePotential ν k x - 2 * θ =
      lameMathieuPotential θ k (limitInverseCoordinate k x) := by
    have H := limitCoordinate_inverse k x
    change limitEllipticK k - limitEllipticScale k * limitInverseCoordinate k x = x at H
    rw [lameMathieuPotential, H, limitEllipticParameter_eq hk, lamePotential_def,
      mul_comm (ν * (ν + 1)), hνk]
  have H := isSturmLiouvilleSolution_comp_affine hy (K / s) (-s⁻¹) (-(2 * θ) / s ^ 2)
  have hV : (fun x => (-s⁻¹) ^ 2 * lameMathieuPotential θ k (K / s + -s⁻¹ * x) -
      (-(2 * θ) / s ^ 2)) = lamePotential ν k := by
    funext x
    rw [he, ← hv]
    field_simp [hs]
    ring
  rw [hV] at H
  have ha : (-s⁻¹) ^ 2 * a - (-(2 * θ) / s ^ 2) = (a + 2 * θ) / s ^ 2 := by
    field_simp [hs]
    ring
  simpa only [ha, he, s] using H

end DLMF.Lame
