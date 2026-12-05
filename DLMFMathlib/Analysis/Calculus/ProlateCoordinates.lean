/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import DLMFMathlib.Analysis.Calculus.SeparationCoordinates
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

open Set TauCeti Laplacian Filter
open scoped Real Topology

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
  intro U
  have hξ2 : 0 < -1 + 1 * q 0 ^ 2 := by nlinarith
  have hη2 : 0 < 1 + -1 * q 1 ^ 2 := by nlinarith [heta.1, heta.2]
  set P := Real.sqrt (-1 + 1 * q 0 ^ 2) with hP
  set R := Real.sqrt (1 + -1 * q 1 ^ 2) with hR
  have hP0 : 0 < P := Real.sqrt_pos.2 hξ2
  have hR0 : 0 < R := Real.sqrt_pos.2 hη2
  have hP2 : P ^ 2 = -1 + 1 * q 0 ^ 2 := Real.sq_sqrt hξ2.le
  have hR2 : R ^ 2 = 1 + -1 * q 1 ^ 2 := Real.sq_sqrt hη2.le
  have hW0 : ∀ x : ℝ, Real.sqrt ((x ^ 2 - 1) * (1 - q 1 ^ 2)) =
      Real.sqrt (-1 + 1 * x ^ 2) * R := fun x => by
    rw [hR, ← Real.sqrt_mul' _ hη2.le]; ring_nf
  have hW1 : ∀ y : ℝ, Real.sqrt ((q 0 ^ 2 - 1) * (1 - y ^ 2)) =
      P * Real.sqrt (1 + -1 * y ^ 2) := fun y => by
    rw [hP, ← Real.sqrt_mul hξ2.le]; ring_nf
  have hφ : ContDiffAt ℝ 2 (prolateSpheroidalCoordinates c) q := by
    have hc0 := contDiff_apply_coord (n := 3) 0 (m := 2)
    have hc1 := contDiff_apply_coord (n := 3) 1 (m := 2)
    have hc2 := contDiff_apply_coord (n := 3) 2 (m := 2)
    have hS : ContDiffAt ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt ((p 0 ^ 2 - 1) * (1 - p 1 ^ 2))) q :=
      (((hc0.pow 2).sub contDiff_const).mul (contDiff_const.sub (hc1.pow 2))).contDiffAt.sqrt
        (mul_pos (by nlinarith) (by nlinarith [heta.1, heta.2])).ne'
    unfold prolateSpheroidalCoordinates
    exact contDiffAt_toLp_three ((contDiffAt_const.mul hS).mul hc2.cos.contDiffAt)
      ((contDiffAt_const.mul hS).mul hc2.sin.contDiffAt)
      ((contDiffAt_const.mul hc0.contDiffAt).mul hc1.contDiffAt)
  obtain ⟨ha0, hb0⟩ := coordinateDeriv_of_hasDerivAt_line 0 hφ
    (γ' := fun t => WithLp.toLp 2 ![c * (1 * t / Real.sqrt (-1 + 1 * t ^ 2) * R) * Real.cos (q 2),
      c * (1 * t / Real.sqrt (-1 + 1 * t ^ 2) * R) * Real.sin (q 2), c * 1 * q 1])
    (v := WithLp.toLp 2 ![c * (-1 * 1 / ((-1 + 1 * q 0 ^ 2) * P) * R) * Real.cos (q 2),
      c * (-1 * 1 / ((-1 + 1 * q 0 ^ 2) * P) * R) * Real.sin (q 2), 0])
    (by
      have hopen : IsOpen {t : ℝ | 0 < -1 + 1 * t ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hξ2] with t ht
      have : prolateSpheroidalCoordinates c ∘ sepCoordinateLine q 0 = fun s => WithLp.toLp 2
          ![c * (Real.sqrt (-1 + 1 * s ^ 2) * R) * Real.cos (q 2),
            c * (Real.sqrt (-1 + 1 * s ^ 2) * R) * Real.sin (q 2), c * s * q 1] := by
        funext s; simp [prolateSpheroidalCoordinates_def, sepCoordinateLine_apply, hW0]
      rw [this]
      exact hasDerivAt_toLp_three
        (((hasDerivAt_sqrt_quadratic (-1) 1 t ht).mul_const R).const_mul c |>.mul_const _)
        (((hasDerivAt_sqrt_quadratic (-1) 1 t ht).mul_const R).const_mul c |>.mul_const _)
        (((hasDerivAt_id t).const_mul c).mul_const _))
    (hasDerivAt_toLp_three
      (((hasDerivAt_mul_div_sqrt_quadratic (-1) 1 _ hξ2).mul_const R).const_mul c |>.mul_const _)
      (((hasDerivAt_mul_div_sqrt_quadratic (-1) 1 _ hξ2).mul_const R).const_mul c |>.mul_const _)
      (hasDerivAt_const _ _))
  obtain ⟨ha1, hb1⟩ := coordinateDeriv_of_hasDerivAt_line 1 hφ
    (γ' := fun t => WithLp.toLp 2
      ![c * (P * (-1 * t / Real.sqrt (1 + -1 * t ^ 2))) * Real.cos (q 2),
        c * (P * (-1 * t / Real.sqrt (1 + -1 * t ^ 2))) * Real.sin (q 2), c * q 0 * 1])
    (v := WithLp.toLp 2 ![c * (P * (1 * -1 / ((1 + -1 * q 1 ^ 2) * R))) * Real.cos (q 2),
      c * (P * (1 * -1 / ((1 + -1 * q 1 ^ 2) * R))) * Real.sin (q 2), 0])
    (by
      have hopen : IsOpen {t : ℝ | 0 < 1 + -1 * t ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hη2] with t ht
      have : prolateSpheroidalCoordinates c ∘ sepCoordinateLine q 1 = fun s => WithLp.toLp 2
          ![c * (P * Real.sqrt (1 + -1 * s ^ 2)) * Real.cos (q 2),
            c * (P * Real.sqrt (1 + -1 * s ^ 2)) * Real.sin (q 2), c * q 0 * s] := by
        funext s; simp [prolateSpheroidalCoordinates_def, sepCoordinateLine_apply, hW1]
      rw [this]
      exact hasDerivAt_toLp_three
        (((hasDerivAt_sqrt_quadratic 1 (-1) t ht).const_mul P).const_mul c |>.mul_const _)
        (((hasDerivAt_sqrt_quadratic 1 (-1) t ht).const_mul P).const_mul c |>.mul_const _)
        ((hasDerivAt_id t).const_mul _))
    (hasDerivAt_toLp_three
      (((hasDerivAt_mul_div_sqrt_quadratic 1 (-1) _ hη2).const_mul P).const_mul c |>.mul_const _)
      (((hasDerivAt_mul_div_sqrt_quadratic 1 (-1) _ hη2).const_mul P).const_mul c |>.mul_const _)
      (hasDerivAt_const _ _))
  obtain ⟨ha2, hb2⟩ := coordinateDeriv_of_hasDerivAt_line 2 hφ
    (γ' := fun t => WithLp.toLp 2 ![c * (P * R) * -Real.sin t, c * (P * R) * Real.cos t, 0])
    (v := WithLp.toLp 2 ![c * (P * R) * -Real.cos (q 2), c * (P * R) * -Real.sin (q 2), 0])
    (Eventually.of_forall fun t => by
      have : prolateSpheroidalCoordinates c ∘ sepCoordinateLine q 2 = fun s => WithLp.toLp 2
          ![c * (P * R) * Real.cos s, c * (P * R) * Real.sin s, c * q 0 * q 1] := by
        funext s; simp [prolateSpheroidalCoordinates_def, sepCoordinateLine_apply, hW1, hR]
      rw [this]
      exact hasDerivAt_toLp_three ((Real.hasDerivAt_cos t).const_mul _)
        ((Real.hasDerivAt_sin t).const_mul _) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three ((Real.hasDerivAt_sin _).neg.const_mul _)
      ((Real.hasDerivAt_cos _).const_mul _) (hasDerivAt_const _ _))
  beta_reduce at ha0 ha1
  rw [← hP] at ha0
  rw [← hR] at ha1
  have hc0 := hc.ne'
  have hq2 : 0 < q 0 ^ 2 - q 1 ^ 2 := by nlinarith [heta.1, heta.2]
  have hq2' := hq2.ne'
  have hη2'' : 1 - q 1 ^ 2 ≠ 0 := by linarith
  have hξ2'' : -1 + q 0 ^ 2 ≠ 0 := by linarith
  have hP0' := hP0.ne'
  have hR0' := hR0.ne'
  have key := laplacian_eq_sum_of_orthogonal_chart hu hφ
    ![c ^ 2 * (q 0 ^ 2 - q 1 ^ 2) / (-1 + 1 * q 0 ^ 2),
      c ^ 2 * (q 0 ^ 2 - q 1 ^ 2) / (1 + -1 * q 1 ^ 2),
      c ^ 2 * ((-1 + 1 * q 0 ^ 2) * (1 + -1 * q 1 ^ 2))]
    (fun i => by
      fin_cases i
      · exact div_pos (mul_pos (pow_pos hc 2) hq2) hξ2
      · exact div_pos (mul_pos (pow_pos hc 2) hq2) hη2
      · exact mul_pos (pow_pos hc 2) (mul_pos hξ2 hη2))
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [ha0, ha1, ha2, inner_toLp_three] <;> norm_num <;> field_simp <;>
        ring_nf <;> simp only [hP2, hR2, Real.cos_sq'] <;> field_simp <;> ring_nf)
    ![![-(q 0 * (1 + -1 * q 1 ^ 2)) / ((-1 + 1 * q 0 ^ 2) * (q 0 ^ 2 - q 1 ^ 2)),
        q 1 * (1 + -1 * q 1 ^ 2) / ((-1 + 1 * q 0 ^ 2) * (q 0 ^ 2 - q 1 ^ 2)), 0],
      ![-(q 0 * (-1 + 1 * q 0 ^ 2)) / ((1 + -1 * q 1 ^ 2) * (q 0 ^ 2 - q 1 ^ 2)),
        q 1 * (-1 + 1 * q 0 ^ 2) / ((1 + -1 * q 1 ^ 2) * (q 0 ^ 2 - q 1 ^ 2)), 0],
      ![-(q 0 * (1 + -1 * q 1 ^ 2) * (-1 + 1 * q 0 ^ 2)) / (q 0 ^ 2 - q 1 ^ 2),
        q 1 * (-1 + 1 * q 0 ^ 2) * (1 + -1 * q 1 ^ 2) / (q 0 ^ 2 - q 1 ^ 2), 0]]
    (fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [ha0, ha1, ha2, hb0, hb1, hb2, Fin.sum_univ_three] <;> field_simp <;>
        ring_nf <;> simp only [hP2, hR2] <;> ring_nf)
  rw [key]
  simp [Fin.sum_univ_three, Complex.real_smul]
  have h1 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have h2 : (q 0 : ℂ) ^ 2 - (q 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hq2'
  have h3 : (q 0 : ℂ) ^ 2 - 1 ≠ 0 := by
    exact_mod_cast (show q 0 ^ 2 - 1 ≠ 0 by linarith)
  have h3' : -1 + (q 0 : ℂ) ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  have h4 : 1 - (q 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hη2''
  have h5 : 1 + -(q 1 : ℂ) ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
  field_simp
  ring

end EuclideanSpace
