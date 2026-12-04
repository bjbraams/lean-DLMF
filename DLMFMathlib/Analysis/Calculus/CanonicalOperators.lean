/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.VectorField

/-!
# Canonical position, momentum and orbital commutators

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), §2.3,
(2.75)–(2.95), and §5.1, (5.1)–(5.25), synopses RL-2.06 and RL-5.01.
Compositions act on a common smooth domain, rather than asserting algebraic
laws for totalized derivatives of arbitrary functions.
-/

public noncomputable section
open Complex Finset
open scoped ContDiff
namespace Complex.CanonicalOperators

/-- Multiplication by the `j`th real coordinate, Rao–Lakshminarayanan (2.75)–(2.95). -/
@[expose] def position {n : ℕ} (j : Fin n) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  (x j : ℂ) * f x

/-- The momentum `-i∂_j`, Rao–Lakshminarayanan (2.75)–(2.95), on its smooth domain. -/
@[expose] def momentum {n : ℕ} (j : Fin n) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  -I * fderiv ℝ f x (Pi.single j 1)

/-- The defining position operator, Rao–Lakshminarayanan (2.75)–(2.95). -/
theorem position_def {n : ℕ} (j : Fin n) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    position j f x = (x j : ℂ) * f x := rfl

/-- The defining momentum operator, Rao–Lakshminarayanan (2.75)–(2.95). -/
theorem momentum_def {n : ℕ} (j : Fin n) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    momentum j f x = -I * fderiv ℝ f x (Pi.single j 1) := rfl

/-- The orientation tensor in three coordinates, Rao–Lakshminarayanan §5.1. -/
@[expose] def orientation (i j k : Fin 3) : ℝ :=
  if (i, j, k) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))
  then 1 else
    if (i, j, k) ∈ ({(0, 2, 1), (2, 1, 0), (1, 0, 2)} : Finset (Fin 3 × Fin 3 × Fin 3))
    then -1 else 0

/-- The defining orientation tensor, Rao–Lakshminarayanan §5.1. -/
theorem orientation_def (i j k : Fin 3) : orientation i j k =
    if (i, j, k) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))
    then 1 else
      if (i, j, k) ∈ ({(0, 2, 1), (2, 1, 0), (1, 0, 2)} : Finset (Fin 3 × Fin 3 × Fin 3))
      then -1 else 0 := rfl

/-- Orbital angular momentum `L_j=Σ ε_jkl X_k p_l`, Rao–Lakshminarayanan
(2.75)–(2.95), (5.1)–(5.25), RL-2.06/5.01. -/
@[expose] def angularMomentum (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ k : Fin 3, ∑ l : Fin 3, (orientation j k l : ℂ) * position k (momentum l f) x

/-- The orbital Casimir, Rao–Lakshminarayanan (5.1)–(5.25). -/
@[expose] def casimir (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ j : Fin 3, angularMomentum j (angularMomentum j f) x

/-- The defining orbital angular momentum, Rao–Lakshminarayanan §5.1. -/
theorem angularMomentum_def (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    angularMomentum j f x =
      ∑ k : Fin 3, ∑ l : Fin 3, (orientation j k l : ℂ) * position k (momentum l f) x := rfl

/-- The defining sum of squares of orbital angular momenta, Rao–Lakshminarayanan §5.1. -/
theorem casimir_def (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    casimir f x = ∑ j : Fin 3, angularMomentum j (angularMomentum j f) x := rfl

/-- Differentiating a smooth function along a smooth field preserves smoothness. -/
private theorem contDiff_directional {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    {V : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (V x)) :=
  (hf.fderiv_right (by simp)).clm_apply hV

/-- Evaluate the derivative of a complex scalar multiple in a real direction. -/
private theorem fderiv_const_mul_apply {n : ℕ} (a : ℂ) {f : (Fin n → ℝ) → ℂ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (v : Fin n → ℝ) :
    fderiv ℝ (fun y => a * f y) x v = a * fderiv ℝ f x v := by
  rw [fderiv_const_mul hf]
  rfl

/-- The canonical position–momentum commutator on smooth functions,
Rao–Lakshminarayanan (2.75)–(2.95). -/
theorem position_momentum_sub_momentum_position {n : ℕ}
    (f : (Fin n → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (j k : Fin n) (x : Fin n → ℝ) :
    position j (momentum k f) x - momentum k (position j f) x =
      if j = k then I * f x else 0 := by
  let c : (Fin n → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  change c x * (-I * fderiv ℝ f x (Pi.single k 1)) -
    (-I * fderiv ℝ ((⇑c) * f) x (Pi.single k 1)) = _
  rw [fderiv_mul c.differentiableAt (hf.differentiable (by simp) x), c.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have he : c (Pi.single k 1) = if j = k then 1 else 0 := by
    change ((Pi.single (M := fun _ : Fin n => ℝ) k 1 j : ℝ) : ℂ) = _
    by_cases h : j = k
    · subst k; simp
    · simp [h]
  rw [he]
  split_ifs <;> ring

/-- Coordinate multiplications commute, Rao–Lakshminarayanan §2.3, RL-2.06. -/
theorem position_position_comm {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (j k : Fin n) (x : Fin n → ℝ) :
    position j (position k f) x = position k (position j f) x := by
  simp only [position]
  ring

/-- Smooth momentum derivatives commute, Rao–Lakshminarayanan §2.3, RL-2.06. -/
theorem momentum_momentum_comm {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (j k : Fin n) (x : Fin n → ℝ) :
    momentum j (momentum k f) x = momentum k (momentum j f) x := by
  let v : Fin n → ℝ := Pi.single j 1
  let w : Fin n → ℝ := Pi.single k 1
  have d (u : Fin n → ℝ) : DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x :=
    (contDiff_directional hf (V := fun _ => u) contDiff_const).differentiable (by simp) x
  have hc := VectorField.fderiv_apply_lieBracket (x := x) (V := fun _ => v) (W := fun _ => w)
    hf.contDiffAt (by simp) (differentiableAt_const v) (differentiableAt_const w)
  have he : fderiv ℝ (fun y => fderiv ℝ f y w) x v =
      fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
    apply sub_eq_zero.mp
    simpa [VectorField.lieBracket] using hc.symm
  change -I * fderiv ℝ (fun y => -I * fderiv ℝ f y w) x v =
    -I * fderiv ℝ (fun y => -I * fderiv ℝ f y v) x w
  rw [fderiv_const_mul_apply _ (d w), fderiv_const_mul_apply _ (d v), he]

/-- The linear vector field `x ↦ e_j × x` generating rotations about coordinate `j`. -/
@[expose]
def rotationField (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun l => ∑ k : Fin 3, orientation j k l • ContinuousLinearMap.proj k

/-- Coordinate formula for the vector field generating the `j`th rotation. -/
theorem rotationField_apply (j : Fin 3) (x : Fin 3 → ℝ) (l : Fin 3) :
    rotationField j x l = ∑ k : Fin 3, orientation j k l * x k := by
  simp [rotationField, smul_eq_mul]

/-- Angular momentum differentiates along the rotation field and multiplies by `-i`. -/
theorem angularMomentum_eq_fderiv (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    angularMomentum j f x = -I * fderiv ℝ f x (rotationField j x) := by
  unfold angularMomentum position momentum
  conv_rhs => rw [pi_eq_sum_univ' (rotationField j x), map_sum]
  simp only [map_smul, rotationField_apply]
  have hsmul (r : ℝ) (z : ℂ) : r • z = (r : ℂ) * z := rfl
  simp only [hsmul, ofReal_sum, ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Angular momentum preserves the smooth domain. -/
private theorem contDiff_angularMomentum (j : Fin 3) {f : (Fin 3 → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (angularMomentum j f) := by
  rw [show angularMomentum j f = _ from funext (angularMomentum_eq_fderiv j f)]
  exact contDiff_const.mul (contDiff_directional hf (rotationField j).contDiff)

/-- The rotation fields have the opposite Lie bracket to their generating matrices. -/
private theorem lieBracket_rotationField (i j : Fin 3) (x : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ (rotationField i) (rotationField j) x =
      -∑ l : Fin 3, orientation i j l • rotationField l x := by
  simp only [VectorField.lieBracket, ContinuousLinearMap.fderiv]
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [rotationField_apply, orientation, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Finset.sum_apply, Fin.sum_univ_three]

/-- The orbital angular-momentum Lie commutator,
Rao–Lakshminarayanan (2.75)–(2.95), (5.1)–(5.25), RL-2.06/5.01. -/
theorem angularMomentum_commutator (f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (j k : Fin 3) (x : Fin 3 → ℝ) :
    angularMomentum j (angularMomentum k f) x - angularMomentum k (angularMomentum j f) x =
      I * ∑ l : Fin 3, (orientation j k l : ℂ) * angularMomentum l f x := by
  have hd (i : Fin 3) :=
    (contDiff_directional hf (rotationField i).contDiff).differentiable (by simp) x
  have h := VectorField.fderiv_apply_lieBracket (x := x) (V := rotationField j)
    (W := rotationField k) hf.contDiffAt (by simp) (rotationField j).differentiableAt
    (rotationField k).differentiableAt
  rw [lieBracket_rotationField, map_neg, map_sum] at h
  simp only [map_smul] at h
  have hsmul (r : ℝ) (z : ℂ) : r • z = (r : ℂ) * z := rfl
  simp only [hsmul] at h
  simp_rw [angularMomentum_eq_fderiv]
  rw [show angularMomentum k f = _ from funext (angularMomentum_eq_fderiv k f),
    show angularMomentum j f = _ from funext (angularMomentum_eq_fderiv j f),
    fderiv_const_mul_apply _ (hd k), fderiv_const_mul_apply _ (hd j)]
  have hI (a : ℂ) : -I * (-I * a) = -a := by rw [← mul_assoc, neg_mul_neg, I_mul_I, neg_one_mul]
  have hI' (a b : ℂ) : I * (a * (-I * b)) = a * b := by
    rw [mul_left_comm I a, ← mul_assoc I, mul_neg, I_mul_I, neg_neg, one_mul]
  simp only [hI, Finset.mul_sum, hI']
  linear_combination h

/-- Angular momentum distributes over a finite linear combination of
differentiable functions. -/
private theorem angularMomentum_linear (j : Fin 3) (c : ℂ) (a : Fin 3 → ℂ)
    (g : Fin 3 → (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    angularMomentum j (fun y => c * ∑ i, a i * g i y) x =
      c * ∑ i, a i * angularMomentum j (g i) x := by
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y => a i * g i y) x := (hg i).const_mul _
  simp only [angularMomentum_eq_fderiv]
  rw [fderiv_const_mul_apply _ (DifferentiableAt.fun_sum fun i _ => hd i),
    fderiv_fun_sum (fun i _ => hd i), sum_apply]
  simp_rw [fderiv_const_mul_apply _ (hg _)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Angular momentum distributes over subtraction on the differentiable domain. -/
private theorem angularMomentum_sub (j : Fin 3) {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    angularMomentum j (fun y => f y - g y) x = angularMomentum j f x - angularMomentum j g x := by
  simp only [angularMomentum_eq_fderiv, fderiv_fun_sub hf hg, sub_apply, mul_sub]

/-- Swapping the first and last indices reverses the orientation tensor. -/
private theorem orientation_swap_outer (i j k : Fin 3) :
    orientation k j i = -orientation i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [orientation]

/-- The orbital Casimir commutes with every component,
Rao–Lakshminarayanan (2.75)–(2.95), (5.1)–(5.25), RL-2.06/5.01. -/
theorem casimir_angularMomentum_comm (f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    casimir (angularMomentum j f) x = angularMomentum j (casimir f) x := by
  let L := angularMomentum
  have hC (i : Fin 3) : ContDiff ℝ ∞ (L i f) := contDiff_angularMomentum i hf
  have hD (i k : Fin 3) : DifferentiableAt ℝ (L i (L k f)) x :=
    (contDiff_angularMomentum i (hC k)).differentiable (by simp) x
  have hs := angularMomentum_linear j 1 (fun _ => 1) (fun i => L i (L i f)) x
    (fun i => hD i i)
  simp only [one_mul] at hs
  change L j (fun y => ∑ i, L i (L i f) y) x = ∑ i, L j (L i (L i f)) x at hs
  change (∑ i, L i (L i (L j f)) x) = L j (fun y => ∑ i, L i (L i f) y) x
  rw [hs, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hpair (i : Fin 3) :
      L i (L i (L j f)) x - L j (L i (L i f)) x =
         I * ∑ k, (orientation i j k : ℂ) * (L i (L k f) x + L k (L i f) x) := by
    have hc : (fun y => L i (L j f) y - L j (L i f) y) =
        fun y => I * ∑ k, (orientation i j k : ℂ) * L k f y :=
      funext (angularMomentum_commutator f hf i j)
    have hl := angularMomentum_sub i (hD i j) (hD j i)
    rw [hc, angularMomentum_linear _ _ _ _ _ (fun k => (hC k).differentiable (by simp) x)] at hl
    have hr := angularMomentum_commutator (L i f) (hC i) i j x
    simp only [mul_add, Finset.sum_add_distrib] at ⊢
    change L i (L j (L i f)) x - L j (L i (L i f)) x =
      I * ∑ k, (orientation i j k : ℂ) * L k (L i f) x at hr
    linear_combination -hl + hr
  simp_rw [hpair, ← Finset.mul_sum]
  have hflip : (∑ i : Fin 3, ∑ k : Fin 3, (orientation i j k : ℂ) * L k (L i f) x) =
      -∑ i : Fin 3, ∑ k : Fin 3, (orientation i j k : ℂ) * L i (L k f) x := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [orientation_swap_outer i j k, ofReal_neg, neg_mul]
  rw [show (∑ i : Fin 3, ∑ k : Fin 3,
    (orientation i j k : ℂ) * (L i (L k f) x + L k (L i f) x)) = 0 by
      simp only [mul_add, Finset.sum_add_distrib, hflip, add_neg_cancel], mul_zero]

end Complex.CanonicalOperators
