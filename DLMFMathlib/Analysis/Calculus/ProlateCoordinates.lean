/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Prolate spheroidal coordinates

The focal-length normalization is `z=c*xi*eta`, with `xi>1` and `|eta|<1`.
The metric and Laplacian retain the regular-chart hypotheses. Source:
Kristensson, *Second Order Differential Equations*, Chapter 8, §8.6,
pp. 159–161, with `xi=cosh(u)` and `eta=cos(w)`.
-/

public noncomputable section

open Set TauCeti Laplacian
open scoped Real

namespace EuclideanSpace

/-- Prolate spheroidal coordinates with focal half-distance `c`.
On the regular real chart `xi>1`, `|eta|<1`, both square roots are positive.
Kristensson, Chapter 8, §8.6, p. 160. -/
@[expose] def prolateSpheroidalCoordinates (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c * Real.sqrt (((q 0) ^ 2 - 1) * (1 - (q 1) ^ 2)) * Real.cos (q 2),
    c * Real.sqrt (((q 0) ^ 2 - 1) * (1 - (q 1) ^ 2)) * Real.sin (q 2), c * q 0 * q 1]

/-- The defining Cartesian coordinates of the prolate chart. -/
theorem prolateSpheroidalCoordinates_def (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    prolateSpheroidalCoordinates c q =
      WithLp.toLp 2 ![c * Real.sqrt (((q 0) ^ 2 - 1) * (1 - (q 1) ^ 2)) * Real.cos (q 2),
        c * Real.sqrt (((q 0) ^ 2 - 1) * (1 - (q 1) ^ 2)) * Real.sin (q 2), c * q 0 * q 1] := rfl

/-- The `xi=cosh(u)`, `eta=cos(w)` form is the hyperbolic/trigonometric
normalization used in the book. Kristensson, Chapter 8, §8.6, p. 160. -/
theorem prolateSpheroidalCoordinates_cosh_cos (c u w phi : ℝ)
    (hu : 0 < u) (hw : w ∈ Ioo (0 : ℝ) Real.pi) :
    prolateSpheroidalCoordinates c (WithLp.toLp 2 ![Real.cosh u, Real.cos w, phi]) =
      WithLp.toLp 2 ![c * Real.sinh u * Real.sin w * Real.cos phi,
        c * Real.sinh u * Real.sin w * Real.sin phi, c * Real.cosh u * Real.cos w] := by
  have hsh : 0 ≤ Real.sinh u := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.2 (show -u < u by linarith)]
  have hs : 0 ≤ Real.sinh u * Real.sin w :=
    mul_nonneg hsh (Real.sin_nonneg_of_nonneg_of_le_pi hw.1.le hw.2.le)
  have hsq : (Real.cosh u ^ 2 - 1) * (1 - Real.cos w ^ 2) = (Real.sinh u * Real.sin w) ^ 2 := by
    rw [Real.cosh_sq, ← Real.sin_sq]; ring
  rw [prolateSpheroidalCoordinates_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hsq, Real.sqrt_sq hs]
  congr 1
  ext i; fin_cases i <;> simp [mul_assoc]

/-- The prolate metric is diagonal, with the three squared scale factors.
Kristensson, Chapter 8, §8.6, pp. 159–161. -/
theorem inner_fderiv_prolateSpheroidalCoordinates {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin 3)) (hxi : 1 < q 0) (heta : q 1 ∈ Ioo (-1 : ℝ) 1)
    (i j : Fin 3) :
    inner ℝ (fderiv ℝ (prolateSpheroidalCoordinates c) q (EuclideanSpace.single i 1))
      (fderiv ℝ (prolateSpheroidalCoordinates c) q (EuclideanSpace.single j 1)) =
        if i = j then if i = 0 then c ^ 2 * ((q 0) ^ 2 - (q 1) ^ 2) / ((q 0) ^ 2 - 1)
          else if i = 1 then c ^ 2 * ((q 0) ^ 2 - (q 1) ^ 2) / (1 - (q 1) ^ 2)
          else c ^ 2 * ((q 0) ^ 2 - 1) * (1 - (q 1) ^ 2)
        else 0 := by
  have hP : ∀ (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (𝕜 := ℝ) (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k) x := fun k x => PiLp.hasFDerivAt_apply 2 x k
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ((x 0) ^ 2 - 1) * (1 - (x 1) ^ 2)
  have hu0 : 0 < u q := mul_pos (by nlinarith) (by nlinarith [heta.1, heta.2])
  have hu := (((hP 0 q).pow 2).sub_const 1).mul ((hasFDerivAt_const (1 : ℝ) q).sub
    ((hP 1 q).pow 2))
  have hS := hu.sqrt hu0.ne'
  have h0 : HasFDerivAt (fun x => c * Real.sqrt (u x) * Real.cos (x 2)) _ q :=
    ((hS.const_mul c).mul (hP 2 q).cos)
  have h1 : HasFDerivAt (fun x => c * Real.sqrt (u x) * Real.sin (x 2)) _ q :=
    ((hS.const_mul c).mul (hP 2 q).sin)
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => c * x 0 * x 1) _ q :=
    ((hP 0 q).const_mul c).mul (hP 1 q)
  have e0 : (fun x => prolateSpheroidalCoordinates c x 0) =
      fun x => c * Real.sqrt (u x) * Real.cos (x 2) := by
    funext x; simp [prolateSpheroidalCoordinates_def, u]
  have e1 : (fun x => prolateSpheroidalCoordinates c x 1) =
      fun x => c * Real.sqrt (u x) * Real.sin (x 2) := by
    funext x; simp [prolateSpheroidalCoordinates_def, u]
  have e2 : (fun x => prolateSpheroidalCoordinates c x 2) = fun x => c * x 0 * x 1 := by
    funext x; simp [prolateSpheroidalCoordinates_def]
  have hφ : DifferentiableAt ℝ (prolateSpheroidalCoordinates c) q := by
    rw [differentiableAt_piLp]
    intro k
    fin_cases k
    · exact e0 ▸ h0.differentiableAt
    · exact e1 ▸ h1.differentiableAt
    · exact e2 ▸ h2.differentiableAt
  have hcomp : ∀ k : Fin 3, ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (prolateSpheroidalCoordinates c) q v k =
        fderiv ℝ (fun x => prolateSpheroidalCoordinates c x k) q v := by
    intro k v
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp q hφ.hasFDerivAt
    rw [show (fun x => prolateSpheroidalCoordinates c x k) =
        ⇑(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k) ∘ prolateSpheroidalCoordinates c from rfl,
      h.fderiv]
    rfl
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hcomp, e0, e1, e2, h0.fderiv, h1.fderiv,
    h2.fderiv]
  simp only [add_apply, smul_apply,
    sub_apply, zero_apply,
    PiLp.proj_apply, PiLp.single_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  have hS2 : Real.sqrt ((q 0 ^ 2 - 1) * (1 - q 1 ^ 2)) ^ 2 = (q 0 ^ 2 - 1) * (1 - q 1 ^ 2) :=
    Real.sq_sqrt hu0.le
  have hSp : 0 < Real.sqrt ((q 0 ^ 2 - 1) * (1 - q 1 ^ 2)) := Real.sqrt_pos.2 hu0
  have h1x : q 0 ^ 2 - 1 ≠ 0 := by nlinarith
  have h1y : 1 - q 1 ^ 2 ≠ 0 := by nlinarith [heta.1, heta.2]
  generalize Real.sqrt ((q 0 ^ 2 - 1) * (1 - q 1 ^ 2)) = S at hS2 hSp ⊢
  have hsc := Real.sin_sq_add_cos_sq (q 2)
  generalize q 0 = x at hS2 h1x ⊢
  generalize q 1 = y at hS2 h1y ⊢
  generalize q 2 = t at hsc ⊢
  fin_cases i <;> fin_cases j <;>
    simp only [add_zero, Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk, Fin.zero_eta,
      mul_inv_rev, mul_neg, mul_one, mul_zero, Nat.add_one_sub_one, Nat.cast_ofNat, neg_mul,
      neg_neg, one_div, one_ne_zero, pow_one, ↓reduceIte, sub_self, zero_add, zero_mul,
      zero_ne_one, zero_sub] <;>
    field_simp
  all_goals
    try simp only [hS2, show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by linarith]
    ring

/-- The Cartesian Laplacian pulled back to the regular prolate chart.
Kristensson, Chapter 8, §8.6, pp. 159–161. -/
theorem laplacian_prolateSpheroidalCoordinates {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (hxi : 1 < q 0) (heta : q 1 ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u (prolateSpheroidalCoordinates c q)) :
    let U := u ∘ prolateSpheroidalCoordinates c
    laplacian u (prolateSpheroidalCoordinates c q) =
      (((q 0) ^ 2 - 1 : ℝ) * coordinateDeriv [0, 0] U q +
        (2 * q 0 : ℝ) * coordinateDeriv [0] U q +
        (1 - (q 1) ^ 2 : ℝ) * coordinateDeriv [1, 1] U q -
        (2 * q 1 : ℝ) * coordinateDeriv [1] U q +
        (((q 0) ^ 2 - (q 1) ^ 2) / (((q 0) ^ 2 - 1) * (1 - (q 1) ^ 2)) : ℝ) *
          coordinateDeriv [2, 2] U q) / (c ^ 2 * ((q 0) ^ 2 - (q 1) ^ 2) : ℝ) := by
  sorry

end EuclideanSpace
