/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.CanonicalOperators
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.OrthogonalPolynomials.LegendreAddition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Orbital angular-momentum eigenfunctions in Cartesian coordinates

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
(5.26)–(5.35), p. 5-7. The normalization is the raw derivative
of the Legendre polynomial, without the Condon–Shortley sign or unit L² factor.
The Cartesian formula removes the artificial cut in the azimuthal angle.

## Main definitions

* `radius`: the Euclidean radius used by the Cartesian angular modes.
* `value`: the raw-derivative angular mode.

## Main results

* `value_spherical`: the Cartesian formula agrees with the raw spherical derivative convention,
  Rao–Lakshminarayanan (5.26)–(5.35).
* `angularMomentum_two_value`: the z-angular momentum has eigenvalue `m`, Rao–Lakshminarayanan
  (5.26)–(5.35).
* `casimir_value`: the orbital Casimir has eigenvalue `l(l+1)`, Rao–Lakshminarayanan (5.26)–(5.35).
* `laplacian_solid_value`: multiplication by `r^l` gives a solid harmonic away from the origin,
  Rao–Lakshminarayanan (5.26)–(5.35).
-/

public noncomputable section
open Complex Laplacian
namespace DLMF.WignerSymbols.OrbitalModes

open Complex.CanonicalOperators
open DLMF.OrthogonalPolynomials.LegendreAddition
open scoped Topology

/-- The Euclidean radius used by the Cartesian angular modes. -/
@[expose]
def radius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i : Fin 3, (x i) ^ 2)

/-- The raw-derivative angular mode. For negative order the transverse factor is
conjugated, giving `exp(i m φ)` in either sign convention. Rao–Lakshminarayanan
(5.26)–(5.35). Its intended domain excludes the origin. -/
@[expose]
def value (l : ℕ) (m : ℤ) (x : Fin 3 → ℝ) : ℂ :=
  ((if m < 0 then (x 0 : ℂ) - I * x 1 else (x 0 : ℂ) + I * x 1) / radius x) ^ m.natAbs *
    iteratedDeriv m.natAbs (DLMF.OrthogonalPolynomials.legendrePolynomialP l) (x 2 / radius x)

/-- The defining radius formula. -/
theorem radius_def (x : Fin 3 → ℝ) : radius x = Real.sqrt (∑ i : Fin 3, (x i) ^ 2) := rfl

/-- The Cartesian angular-mode formula. -/
theorem value_def (l : ℕ) (m : ℤ) (x : Fin 3 → ℝ) :
    value l m x =
      ((if m < 0 then (x 0 : ℂ) - I * x 1 else (x 0 : ℂ) + I * x 1) / radius x) ^
        m.natAbs *
      iteratedDeriv m.natAbs (DLMF.OrthogonalPolynomials.legendrePolynomialP l)
        (x 2 / radius x) := rfl

-- The trigonometric identity also holds outside the open polar-angle interval.
set_option linter.unusedVariables false in
/-- The Cartesian formula agrees with the raw spherical derivative convention,
Rao–Lakshminarayanan (5.26)–(5.35). -/
theorem value_spherical (l : ℕ) (m : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    value l m ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] =
      (Real.sin θ : ℂ) ^ m.natAbs *
        iteratedDeriv m.natAbs (DLMF.OrthogonalPolynomials.legendrePolynomialP l) (Real.cos θ) *
          exp (I * m * φ) := by
  let x : Fin 3 → ℝ := ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]
  have hR : radius x = r := by
    rw [radius_def, Fin.sum_univ_three]
    change √((r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
      (r * Real.cos θ) ^ 2) = r
    rw [show (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
        (r * Real.cos θ) ^ 2 = r ^ 2 by
      linear_combination (r * Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ +
        r ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  change value l m x = _
  rw [value_def, hR]
  have ha : (x 2 : ℂ) / r = Real.cos θ := by
    change ((r * Real.cos θ : ℝ) : ℂ) / r = Real.cos θ
    rw [ofReal_mul, mul_div_cancel_left₀ _ hr']
  rw [ha]
  by_cases hm : m < 0
  · rw [ite_eq_left hm]
    have he : ((x 0 : ℂ) - I * x 1) / r = (Real.sin θ : ℂ) * exp (Complex.ofReal (-φ) * I) := by
      rw [exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      change (((r * Real.sin θ * Real.cos φ : ℝ) : ℂ) -
        I * ((r * Real.sin θ * Real.sin φ : ℝ) : ℂ)) / r = _
      push_cast
      field_simp
      ring
    have hcast : (m : ℂ) = -(m.natAbs : ℂ) := by
      exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hm.le)
    rw [he, mul_pow, ← exp_nat_mul, show ((m.natAbs : ℕ) : ℂ) * (Complex.ofReal (-φ) * I) =
      I * m * φ by rw [hcast]; push_cast; ring]
    ring
  · rw [ite_eq_right hm]
    have he : ((x 0 : ℂ) + I * x 1) / r = (Real.sin θ : ℂ) * exp ((φ : ℂ) * I) := by
      rw [exp_ofReal_mul_I]
      change (((r * Real.sin θ * Real.cos φ : ℝ) : ℂ) +
        I * ((r * Real.sin θ * Real.sin φ : ℝ) : ℂ)) / r = _
      push_cast
      field_simp
    have hcast : (m : ℂ) = (m.natAbs : ℂ) := by
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℂ))
        (Int.natAbs_of_nonneg (le_of_not_gt hm)).symm
    rw [he, mul_pow, ← exp_nat_mul, show ((m.natAbs : ℕ) : ℂ) * ((φ : ℂ) * I) =
      I * m * φ by rw [hcast]; ring]
    ring

local notation "E" => Fin 3 → ℝ

/-- The radius is positive off the origin. -/
private theorem radius_pos {x : E} (hx : x ≠ 0) : 0 < radius x := by
  rw [radius_def, Real.sqrt_pos]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) ?_
  intro h
  apply hx
  ext i
  have hi := Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [← h] at hi
  have : x i = 0 := by nlinarith
  exact this

/-- The derivative of the positive Euclidean radius. -/
private def radiusGradient (x : E) : E →L[ℝ] ℝ :=
  (radius x)⁻¹ • ∑ i : Fin 3, x i • ContinuousLinearMap.proj i

/-- Fréchet derivative of the radius away from zero. -/
private theorem hasFDerivAt_radius {x : E} (hx : x ≠ 0) :
    HasFDerivAt radius (radiusGradient x) x := by
  have hd : HasFDerivAt (fun y : E => ∑ i : Fin 3, (y i) ^ 2)
      (∑ i : Fin 3, (2 * x i) • (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul,
      ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj i : E →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have hpos : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
    have := radius_pos hx
    rwa [radius_def, Real.sqrt_pos] at this
  change HasFDerivAt (fun y : E => √(∑ i : Fin 3, (y i) ^ 2)) _ x
  convert hd.sqrt hpos.ne' using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [radiusGradient, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  change (radius x)⁻¹ * _ = (1 / (2 * radius x)) * _
  field_simp [(radius_pos hx).ne']

/-- Derivative of the complex-valued reciprocal radius. -/
private theorem hasFDerivAt_invRadius {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ofReal (radius y)⁻¹)
      (ofRealCLM.comp ((-((radius x) ^ 2)⁻¹) • radiusGradient x)) x :=
  ofRealCLM.hasFDerivAt.comp x
    ((hasDerivAt_inv (radius_pos hx).ne').comp_hasFDerivAt x (hasFDerivAt_radius hx))

/-- A linear coordinate divided by the Euclidean radius. -/
private def normalizedLinear (L : E →L[ℝ] ℂ) (x : E) : ℂ :=
  ofReal (radius x)⁻¹ * L x

/-- A normalized linear functional is differentiable off the origin. -/
private theorem differentiableAt_normalizedLinear (L : E →L[ℝ] ℂ) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (normalizedLinear L) x :=
  (hasFDerivAt_invRadius hx).differentiableAt.mul L.differentiableAt

/-- Differentiation along a coordinate rotation field. -/
private def rotationDeriv (i : Fin 3) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x (rotationField i x)

/-- Infinitesimal rotations are tangent to spheres. -/
private theorem dot_rotationField (i : Fin 3) (x : E) :
    ∑ k : Fin 3, x k * rotationField i x k = 0 := by
  fin_cases i <;> norm_num [rotationField_apply, orientation, Fin.sum_univ_three] <;> ring

/-- The rotation derivative of a normalized linear functional acts on its numerator. -/
private theorem rotationDeriv_normalizedLinear (i : Fin 3) (L : E →L[ℝ] ℂ) {x : E}
    (hx : x ≠ 0) :
    rotationDeriv i (normalizedLinear L) x = normalizedLinear (L.comp (rotationField i)) x := by
  have h := (hasFDerivAt_invRadius hx).mul L.hasFDerivAt
  change HasFDerivAt (normalizedLinear L) _ x at h
  rw [rotationDeriv, h.fderiv]
  have hz : radiusGradient x (rotationField i x) = 0 := by
    simp only [radiusGradient, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [dot_rotationField, mul_zero]
  simp [hz, normalizedLinear, mul_comm]

/-- Product rule for rotation derivatives. -/
private theorem rotationDeriv_mul (i : Fin 3) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rotationDeriv i (fun y => f y * g y) x =
      rotationDeriv i f x * g x + f x * rotationDeriv i g x := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun y => f y * g y) _ x at h
  rw [rotationDeriv, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, rotationDeriv]
  ring

/-- Power rule for rotation derivatives. -/
private theorem rotationDeriv_pow (i : Fin 3) (k : ℕ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    rotationDeriv i (fun y => (f y) ^ k) x =
      (k : ℂ) * f x ^ (k - 1) * rotationDeriv i f x := by
  have h := hf.hasFDerivAt.pow k
  rw [rotationDeriv, h.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, rotationDeriv]

/-- Differentiability of a Legendre polynomial derivative composed with a differentiable function.
-/
private theorem differentiableAt_jet_comp (l k : ℕ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => jet l k (f y)) x :=
  (((hderiv_jet l k (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt).differentiableAt

/-- Chain rule for the rotation derivative of a Legendre jet. -/
private theorem rotationDeriv_jet (i : Fin 3) (l k : ℕ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    rotationDeriv i (fun y => jet l k (f y)) x = jet l (k + 1) (f x) * rotationDeriv i f x := by
  have h := ((hderiv_jet l k (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  change HasFDerivAt (fun y => jet l k (f y)) _ x at h
  rw [rotationDeriv, h.fderiv]
  change fderiv ℝ f x (rotationField i x) * jet l (k + 1) (f x) = _
  unfold rotationDeriv
  ring

/-- The complex transverse coordinate with a signed imaginary part. -/
private def transverse (ε : ℝ) : E →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    (I * (ε : ℂ)) • ofRealCLM.comp (ContinuousLinearMap.proj 1)

/-- The third Cartesian coordinate as a complex linear form over ℝ. -/
private def axial : E →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.proj 2)

/-- Coordinate expression for the complex transverse functional. -/
private theorem transverse_apply (ε : ℝ) (x : E) :
    transverse ε x = (x 0 : ℂ) + I * (ε : ℂ) * x 1 := rfl

/-- Coordinate expression for the axial functional. -/
private theorem axial_apply (x : E) : axial x = (x 2 : ℂ) := rfl

/-- The sign of the azimuthal order, with value one at zero. -/
private def orderSign (m : ℤ) : ℝ := if m < 0 then -1 else 1

/-- The sign used for the azimuthal order squares to one. -/
private theorem orderSign_sq (m : ℤ) : orderSign m ^ 2 = 1 := by
  unfold orderSign
  split_ifs <;> norm_num

/-- The order sign times the natural absolute value recovers the signed order. -/
private theorem orderSign_mul_natAbs (m : ℤ) : (orderSign m : ℂ) * (m.natAbs : ℂ) = m := by
  by_cases hm : m < 0
  · have hc : (m : ℂ) = -(m.natAbs : ℂ) := by
      exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hm.le)
    simp [orderSign, hm, hc]
  · have hc : (m : ℂ) = (m.natAbs : ℂ) := by
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℂ))
        (Int.natAbs_of_nonneg (le_of_not_gt hm)).symm
    simp [orderSign, hm, hc]

/-- Orbital mode expressed in terms of normalized linear functionals. -/
private theorem value_eq_normalized (l : ℕ) (m : ℤ) : value l m = fun x =>
    normalizedLinear (transverse (orderSign m)) x ^ m.natAbs *
      jet l m.natAbs (normalizedLinear axial x) := by
  funext x
  by_cases hm : m < 0 <;>
    simp only [value_def, normalizedLinear, transverse_apply, axial_apply, orderSign, hm,
      ite_true, ite_false, ofReal_neg, ofReal_one, jet, ofReal_inv, div_eq_mul_inv] <;>
    ring_nf

/-- Rotation field about the third axis in Cartesian coordinates. -/
private theorem rotationField_two (x : E) : rotationField 2 x = ![-x 1, x 0, 0] := by
  ext i
  fin_cases i <;> norm_num [rotationField_apply, orientation, Fin.sum_univ_three]

/-- The z-angular momentum has eigenvalue `m`, Rao–Lakshminarayanan
(5.26)–(5.35). -/
theorem angularMomentum_two_value (l : ℕ) (m : ℤ) {x : Fin 3 → ℝ}
    (hx : x ≠ 0) :
    Complex.CanonicalOperators.angularMomentum 2 (value l m) x = m * value l m x := by
  rw [angularMomentum_eq_fderiv, value_eq_normalized]
  let ε := orderSign m
  let w := normalizedLinear (transverse ε)
  let a := normalizedLinear axial
  let k := m.natAbs
  have hε : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast (orderSign_sq m)
  have hw : DifferentiableAt ℝ w x := differentiableAt_normalizedLinear _ hx
  have ha : DifferentiableAt ℝ a x := differentiableAt_normalizedLinear _ hx
  have dw : rotationDeriv 2 w x = (ε : ℂ) * I * w x := by
    change rotationDeriv 2 (normalizedLinear (transverse ε)) x =
      (ε : ℂ) * I * normalizedLinear (transverse ε) x
    rw [rotationDeriv_normalizedLinear _ _ hx]
    simp only [normalizedLinear, ContinuousLinearMap.comp_apply, transverse_apply,
      rotationField_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_neg]
    linear_combination -(ofReal (radius x)⁻¹ * (x 1 : ℂ)) * ((ε : ℂ) ^ 2 * I_mul_I - hε)
  have da : rotationDeriv 2 a x = 0 := by
    change rotationDeriv 2 (normalizedLinear axial) x = 0
    rw [rotationDeriv_normalizedLinear _ _ hx]
    simp [normalizedLinear, axial_apply, rotationField_two]
  change -I * rotationDeriv 2 (fun y => w y ^ k * jet l k (a y)) x =
    (m : ℂ) * (w x ^ k * jet l k (a x))
  have hwk : DifferentiableAt ℝ (fun y => w y ^ k) x := hw.pow k
  rw [rotationDeriv_mul _ hwk (differentiableAt_jet_comp _ _ ha), rotationDeriv_pow _ _ hw,
    rotationDeriv_jet _ _ _ ha, dw, da]
  simp only [mul_zero, add_zero]
  have hpow (d : ℕ) : (d : ℂ) * w x ^ (d - 1) * ((ε : ℂ) * I * w x) =
      (ε : ℂ) * (d : ℂ) * I * w x ^ d := by
    cases d with
    | zero => simp
    | succ d => simp [pow_succ]; ring
  have hm : (ε : ℂ) * (k : ℂ) = m := orderSign_mul_natAbs m
  rw [hpow, hm]
  linear_combination -(m : ℂ) * w x ^ k * jet l k (a x) * I_mul_I

/-- Rotation derivatives distribute over sums. -/
private theorem rotationDeriv_add (i : Fin 3) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rotationDeriv i (fun y => f y + g y) x = rotationDeriv i f x + rotationDeriv i g x := by
  simp only [rotationDeriv, fderiv_fun_add hf hg, add_apply]

/-- Constant complex factors commute with rotation derivatives. -/
private theorem rotationDeriv_const_mul (i : Fin 3) (c : ℂ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    rotationDeriv i (fun y => c * f y) x = c * rotationDeriv i f x := by
  rw [rotationDeriv, fderiv_const_mul hf]
  rfl

/-- A power of a normalized linear coordinate times a Legendre jet. -/
private def normalizedJet (l k d : ℕ) (W A : E →L[ℝ] ℂ) (x : E) : ℂ :=
  normalizedLinear W x ^ d * jet l k (normalizedLinear A x)

/-- Differentiability of the normalized jet off the origin. -/
private theorem differentiableAt_normalizedJet (l k d : ℕ) (W A : E →L[ℝ] ℂ) {x : E}
    (hx : x ≠ 0) : DifferentiableAt ℝ (normalizedJet l k d W A) x :=
  ((differentiableAt_normalizedLinear W hx).pow d).mul
    (differentiableAt_jet_comp _ _ (differentiableAt_normalizedLinear A hx))

/-- First rotation derivative of the normalized jet. -/
private theorem rotationDeriv_normalizedJet (i : Fin 3) (l k d : ℕ) (W A : E →L[ℝ] ℂ)
    {x : E} (hx : x ≠ 0) :
    rotationDeriv i (normalizedJet l k d W A) x =
      (d : ℂ) * (normalizedJet l k (d - 1) W A x *
        normalizedLinear (W.comp (rotationField i)) x) +
      normalizedJet l (k + 1) d W A x * normalizedLinear (A.comp (rotationField i)) x := by
  have hw := differentiableAt_normalizedLinear W hx
  have ha := differentiableAt_normalizedLinear A hx
  have hwd : DifferentiableAt ℝ (fun y => normalizedLinear W y ^ d) x := hw.pow d
  unfold normalizedJet
  rw [rotationDeriv_mul _ hwd (differentiableAt_jet_comp _ _ ha), rotationDeriv_pow _ _ hw,
    rotationDeriv_jet _ _ _ ha, rotationDeriv_normalizedLinear _ _ hx,
    rotationDeriv_normalizedLinear _ _ hx]
  ring

/-- Second rotation derivative of the normalized jet. -/
private theorem rotationDeriv_twice_normalizedJet (i : Fin 3) (l k d : ℕ)
    (W A : E →L[ℝ] ℂ) {x : E} (hx : x ≠ 0) :
    let Wi := W.comp (rotationField i)
    let Ai := A.comp (rotationField i)
    let w := normalizedLinear W x
    let a := normalizedLinear A x
    let wi := normalizedLinear Wi x
    let ai := normalizedLinear Ai x
    rotationDeriv i (rotationDeriv i (normalizedJet l k d W A)) x =
      ((d : ℂ) * ((d - 1 : ℕ) : ℂ) * w ^ (d - 2) * jet l k a) * wi ^ 2 +
      ((d : ℂ) * w ^ (d - 1) * jet l k a) * normalizedLinear (Wi.comp (rotationField i)) x +
      (2 * (d : ℂ) * w ^ (d - 1) * jet l (k + 1) a) * (wi * ai) +
      (w ^ d * jet l (k + 2) a) * ai ^ 2 +
      (w ^ d * jet l (k + 1) a) * normalizedLinear (Ai.comp (rotationField i)) x := by
  dsimp only
  let wi := normalizedLinear (W.comp (rotationField i))
  let ai := normalizedLinear (A.comp (rotationField i))
  let B := normalizedJet l k (d - 1) W A
  let C := normalizedJet l (k + 1) d W A
  have he : rotationDeriv i (normalizedJet l k d W A) =ᶠ[𝓝 x]
      fun y => (d : ℂ) * (B y * wi y) + C y * ai y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)] with y hy
    exact rotationDeriv_normalizedJet i l k d W A hy
  change fderiv ℝ (rotationDeriv i (normalizedJet l k d W A)) x (rotationField i x) = _
  rw [he.fderiv_eq]
  change rotationDeriv i (fun y => (d : ℂ) * (B y * wi y) + C y * ai y) x = _
  have hB := differentiableAt_normalizedJet l k (d - 1) W A hx
  have hC := differentiableAt_normalizedJet l (k + 1) d W A hx
  have hwi := differentiableAt_normalizedLinear (W.comp (rotationField i)) hx
  have hai := differentiableAt_normalizedLinear (A.comp (rotationField i)) hx
  have hL : DifferentiableAt ℝ (fun y => (d : ℂ) * (B y * wi y)) x :=
    (hB.mul hwi).const_mul _
  have hR : DifferentiableAt ℝ (fun y => C y * ai y) x := hC.mul hai
  rw [rotationDeriv_add i hL hR]
  have hBW : DifferentiableAt ℝ (fun y => B y * wi y) x := hB.mul hwi
  rw [rotationDeriv_const_mul i _ hBW]
  have hB' : DifferentiableAt ℝ B x := hB
  have hC' : DifferentiableAt ℝ C x := hC
  have hwi' : DifferentiableAt ℝ wi x := hwi
  have hai' : DifferentiableAt ℝ ai x := hai
  rw [rotationDeriv_mul _ hB' hwi', rotationDeriv_mul _ hC' hai']
  dsimp only [B, C, wi, ai]
  rw [rotationDeriv_normalizedJet _ _ _ _ _ _ hx, rotationDeriv_normalizedLinear _ _ hx,
    rotationDeriv_normalizedJet _ _ _ _ _ _ hx, rotationDeriv_normalizedLinear _ _ hx]
  simp only [normalizedJet, show d - 1 - 1 = d - 2 by omega]
  ring

/-- Rotation field about the first axis in Cartesian coordinates. -/
private theorem rotationField_zero (x : E) : rotationField 0 x = ![0, -x 2, x 1] := by
  ext i
  fin_cases i <;> norm_num [rotationField_apply, orientation, Fin.sum_univ_three]

/-- Rotation field about the second axis in Cartesian coordinates. -/
private theorem rotationField_one (x : E) : rotationField 1 x = ![x 2, 0, -x 0] := by
  ext i
  fin_cases i <;> norm_num [rotationField_apply, orientation, Fin.sum_univ_three]

/-- The sum of the squares of the three coordinate rotation generators. -/
private theorem rotationField_sq_sum (x : E) :
    ∑ i : Fin 3, rotationField i (rotationField i x) = (-2 : ℝ) • x := by
  ext k
  fin_cases k <;>
    norm_num [Fin.sum_univ_three, rotationField_zero, rotationField_one, rotationField_two,
      Pi.smul_apply, smul_eq_mul] <;> ring

/-- Summing the squared rotation generators on a linear functional gives minus twice that
functional after normalization. -/
private theorem normalizedLinear_rotationField_sq_sum (L : E →L[ℝ] ℂ) (x : E) :
    ∑ i : Fin 3, normalizedLinear ((L.comp (rotationField i)).comp (rotationField i)) x =
      -2 * normalizedLinear L x := by
  simp only [normalizedLinear, ContinuousLinearMap.comp_apply, ← Finset.mul_sum, ← map_sum,
    rotationField_sq_sum, map_smul]
  have h (z : ℂ) : (-2 : ℝ) • z = (-2 : ℂ) * z := by
    change ((-2 : ℝ) : ℂ) * z = _
    norm_num
  rw [h]
  ring

/-- Quadratic identity for the normalized coordinates. -/
private theorem sq_normalized_coords {x : E} (hx : x ≠ 0) :
    ofReal (radius x)⁻¹ ^ 2 * ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2) = 1 := by
  have h : (radius x) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [radius_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)), Fin.sum_univ_three]
  have hc : ((radius x : ℂ) ^ 2) = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 := by
    exact_mod_cast h
  rw [← hc, ofReal_inv, inv_pow, inv_mul_cancel₀]
  exact pow_ne_zero _ (ofReal_ne_zero.mpr (radius_pos hx).ne')

/-- Quadratic contractions of the normalized transverse and axial rotation derivatives. -/
private theorem rotation_contractions (ε : ℝ) (hε : (ε : ℂ) ^ 2 = 1) {x : E} (hx : x ≠ 0) :
    let Wi (i : Fin 3) := normalizedLinear ((transverse ε).comp (rotationField i)) x
    let Ai (i : Fin 3) := normalizedLinear (axial.comp (rotationField i)) x
    let w := normalizedLinear (transverse ε) x
    let a := normalizedLinear axial x
    (∑ i, Wi i ^ 2) = -w ^ 2 ∧
      (∑ i, Wi i * Ai i) = -w * a ∧
      (∑ i, Ai i ^ 2) = 1 - a ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_three, normalizedLinear, ContinuousLinearMap.comp_apply,
      rotationField_zero, rotationField_one, rotationField_two, transverse_apply, axial_apply]
  · linear_combination ((radius x : ℂ)⁻¹) ^ 2 *
      ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2) * ((ε : ℂ) ^ 2 * I_mul_I - hε)
  · ring
  · have hr := sq_normalized_coords hx
    rw [ofReal_inv] at hr
    linear_combination hr

/-- Restoring one power after formal differentiation including exponent zero. -/
private theorem pow_lower_mul (w : ℂ) (n : ℕ) :
    (n : ℂ) * w ^ (n - 1) * w = (n : ℂ) * w ^ n := by
  cases n <;> simp [pow_succ]
  ring

/-- Restoring two powers after formal differentiation including exponents zero and one. -/
private theorem pow_lower_two_mul (w : ℂ) (n : ℕ) :
    (n : ℂ) * ((n - 1 : ℕ) : ℂ) * w ^ (n - 2) * w ^ 2 =
      (n : ℂ) * ((n : ℂ) - 1) * w ^ n := by
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · simp [pow_succ]
    ring

/-- Second angular momentum action on a normalized jet. -/
private theorem angularMomentum_twice_normalizedJet (i : Fin 3) (l k d : ℕ)
    (W A : E →L[ℝ] ℂ) {x : E} (hx : x ≠ 0) :
    angularMomentum i (angularMomentum i (normalizedJet l k d W A)) x =
      -rotationDeriv i (rotationDeriv i (normalizedJet l k d W A)) x := by
  let f := normalizedJet l k d W A
  let g := rotationDeriv i f
  have hg : DifferentiableAt ℝ g x := by
    let wi := normalizedLinear (W.comp (rotationField i))
    let ai := normalizedLinear (A.comp (rotationField i))
    let B := normalizedJet l k (d - 1) W A
    let C := normalizedJet l (k + 1) d W A
    have hb := differentiableAt_normalizedJet l k (d - 1) W A hx
    have hc := differentiableAt_normalizedJet l (k + 1) d W A hx
    have hwi := differentiableAt_normalizedLinear (W.comp (rotationField i)) hx
    have hai := differentiableAt_normalizedLinear (A.comp (rotationField i)) hx
    have hd : DifferentiableAt ℝ (fun y => (d : ℂ) * (B y * wi y) + C y * ai y) x :=
      ((hb.mul hwi).const_mul _).add (hc.mul hai)
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)] with y hy
    exact rotationDeriv_normalizedJet i l k d W A hy
  have he : angularMomentum i f = fun y => -I * g y := by
    funext y
    exact angularMomentum_eq_fderiv i f y
  change angularMomentum i (angularMomentum i f) x = -rotationDeriv i g x
  rw [he, angularMomentum_eq_fderiv]
  change -I * rotationDeriv i (fun y => -I * g y) x = _
  rw [rotationDeriv_const_mul _ _ hg, ← mul_assoc, neg_mul_neg, I_mul_I, neg_one_mul]

-- The differentiated Legendre equation holds at every derivative order.
set_option linter.unusedVariables false in
/-- The orbital Casimir has eigenvalue `l(l+1)`, Rao–Lakshminarayanan
(5.26)–(5.35). -/
theorem casimir_value (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) {x : Fin 3 → ℝ}
    (hx : x ≠ 0) :
    Complex.CanonicalOperators.casimir (value l m) x = l * (l + 1) * value l m x := by
  let ε := orderSign m
  let W := transverse ε
  let A := axial
  let w := normalizedLinear W x
  let a := normalizedLinear A x
  let k := m.natAbs
  have hε : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast (orderSign_sq m)
  obtain ⟨hWW, hWA, hAA⟩ := rotation_contractions ε hε hx
  change (∑ i : Fin 3, (normalizedLinear (W.comp (rotationField i)) x) ^ 2) = -w ^ 2 at hWW
  change (∑ i : Fin 3, normalizedLinear (W.comp (rotationField i)) x *
    normalizedLinear (A.comp (rotationField i)) x) = -w * a at hWA
  change (∑ i : Fin 3, (normalizedLinear (A.comp (rotationField i)) x) ^ 2) = 1 - a ^ 2 at hAA
  rw [value_eq_normalized]
  change casimir (normalizedJet l k k W A) x = (l : ℂ) * (l + 1) * (w ^ k * jet l k a)
  unfold casimir
  simp_rw [angularMomentum_twice_normalizedJet _ _ _ _ _ _ hx, Finset.sum_neg_distrib]
  simp_rw [rotationDeriv_twice_normalizedJet _ _ _ _ _ _ hx]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hWW, hWA, hAA,
    normalizedLinear_rotationField_sq_sum]
  change -(((k : ℂ) * ((k - 1 : ℕ) : ℂ) * w ^ (k - 2) * jet l k a) * (-w ^ 2) +
      ((k : ℂ) * w ^ (k - 1) * jet l k a) * (-2 * w) +
      (2 * (k : ℂ) * w ^ (k - 1) * jet l (k + 1) a) * (-w * a) +
      (w ^ k * jet l (k + 2) a) * (1 - a ^ 2) +
      (w ^ k * jet l (k + 1) a) * (-2 * a)) = (l : ℂ) * (l + 1) * (w ^ k * jet l k a)
  linear_combination -w ^ k * jet_ode l k a + jet l k a * pow_lower_two_mul w k +
    2 * (jet l k a + a * jet l (k + 1) a) * pow_lower_mul w k

/-- The Cartesian unit vector for the given coordinate. -/
private def coordinateVector (i : Fin 3) : E := Pi.single i 1

/-- The sum of a bilinear form over the rotation directions equals its weighted
Cartesian trace minus its radial evaluation. -/
private theorem sum_rotation_hessian (H : E →L[ℝ] E →L[ℝ] ℂ) (x : E) :
    ∑ i : Fin 3, H (rotationField i x) (rotationField i x) =
      (∑ j : Fin 3, ((x j : ℝ) : ℂ) ^ 2) *
        (∑ k : Fin 3, H (coordinateVector k) (coordinateVector k)) - H x x := by
  have h0 : rotationField 0 x = (-x 2) • coordinateVector 1 + x 1 • coordinateVector 2 := by
    rw [rotationField_zero]
    ext k
    fin_cases k <;> norm_num [coordinateVector, Pi.smul_apply, Pi.add_apply, Pi.single_apply]
  have h1 : rotationField 1 x = x 2 • coordinateVector 0 + (-x 0) • coordinateVector 2 := by
    rw [rotationField_one]
    ext k
    fin_cases k <;> norm_num [coordinateVector, Pi.smul_apply, Pi.add_apply, Pi.single_apply]
  have h2 : rotationField 2 x = (-x 1) • coordinateVector 0 + x 0 • coordinateVector 1 := by
    rw [rotationField_two]
    ext k
    fin_cases k <;> norm_num [coordinateVector, Pi.smul_apply, Pi.add_apply, Pi.single_apply]
  have hx : x = x 0 • coordinateVector 0 + x 1 • coordinateVector 1 + x 2 • coordinateVector 2 := by
    ext k
    fin_cases k <;> norm_num [coordinateVector, Pi.smul_apply, Pi.add_apply, Pi.single_apply]
  have hxx := congrArg₂ (fun u v => H u v) hx hx
  simp only [Fin.sum_univ_three, h0, h1, h2]
  rw [hxx]
  have hs (r : ℝ) (z : ℂ) : r • z = (r : ℂ) * z := rfl
  simp only [map_add, map_smul, add_apply, smul_apply, hs, ofReal_neg]
  ring

/-- The Fréchet derivative of a twice continuously differentiable function is differentiable. -/
private theorem differentiableAt_fderiv_of_contDiffAt {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

/-- Differentiability of an angular momentum component acting on a twice differentiable function.
-/
private theorem differentiableAt_angularMomentum (i : Fin 3) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (angularMomentum i f) x := by
  rw [show angularMomentum i f = _ from funext (angularMomentum_eq_fderiv i f)]
  have hd := (differentiableAt_fderiv_of_contDiffAt hf).clm_apply (rotationField i).differentiableAt
  exact hd.const_mul _

/-- The orbital Casimir expressed through the Cartesian Hessian trace and radial
derivatives. -/
private theorem casimir_eq_hessian_trace {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    let H := fderiv ℝ (fderiv ℝ f) x
    casimir f x = H x x + 2 * fderiv ℝ f x x -
      (∑ j : Fin 3, (x j : ℂ) ^ 2) * ∑ k : Fin 3, H (coordinateVector k) (coordinateVector k) := by
  dsimp only
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hL (i : Fin 3) : angularMomentum i (angularMomentum i f) x =
      -(fderiv ℝ (fderiv ℝ f) x (rotationField i x) (rotationField i x) +
        fderiv ℝ f x (rotationField i (rotationField i x))) := by
    have he : angularMomentum i f = fun y => -I * rotationDeriv i f y :=
      funext (angularMomentum_eq_fderiv i f)
    rw [he, angularMomentum_eq_fderiv]
    change -I * rotationDeriv i (fun y => -I * rotationDeriv i f y) x = _
    have hg : DifferentiableAt ℝ (rotationDeriv i f) x :=
      hd.clm_apply (rotationField i).differentiableAt
    rw [rotationDeriv_const_mul _ _ hg,
      ← mul_assoc, neg_mul_neg, I_mul_I, neg_one_mul]
    unfold rotationDeriv
    rw [fderiv_clm_apply hd (rotationField i).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  have hdSum : ∑ i : Fin 3, fderiv ℝ f x (rotationField i (rotationField i x)) =
      -2 * fderiv ℝ f x x := by
    rw [← map_sum, rotationField_sq_sum, map_smul]
    change ((-2 : ℝ) : ℂ) * fderiv ℝ f x x = _
    norm_num
  rw [casimir_def]
  simp_rw [hL, Finset.sum_neg_distrib, Finset.sum_add_distrib, hdSum, sum_rotation_hessian]
  ring

/-- A rotationally invariant scalar factor commutes with the orbital Casimir. -/
private theorem casimir_mul_of_rotationDeriv_eq_zero {a f : E → ℂ} {x : E} (hx : x ≠ 0)
    (ha : ∀ y ≠ 0, DifferentiableAt ℝ a y) (hf : ∀ y ≠ 0, ContDiffAt ℝ 2 f y)
    (hda : ∀ (i : Fin 3) (y : E), y ≠ 0 → rotationDeriv i a y = 0) :
    casimir (fun y => a y * f y) x = a x * casimir f x := by
  have hL (i : Fin 3) (y : E) (hy : y ≠ 0) :
      angularMomentum i (fun z => a z * f z) y = a y * angularMomentum i f y := by
    simp only [angularMomentum_eq_fderiv]
    change -I * rotationDeriv i (fun z => a z * f z) y = a y * (-I * rotationDeriv i f y)
    rw [rotationDeriv_mul _ (ha y hy) ((hf y hy).differentiableAt (by decide)), hda i y hy]
    ring
  simp only [casimir_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : angularMomentum i (fun z => a z * f z) =ᶠ[𝓝 x]
      fun y => a y * angularMomentum i f y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)] with y hy
    exact hL i y hy
  rw [angularMomentum_eq_fderiv, he.fderiv_eq, angularMomentum_eq_fderiv]
  change -I * rotationDeriv i (fun y => a y * angularMomentum i f y) x =
    a x * (-I * rotationDeriv i (angularMomentum i f) x)
  rw [rotationDeriv_mul _ (ha x hx) (differentiableAt_angularMomentum i (hf x hx)), hda i x hx]
  ring

/-- The radius is twice continuously differentiable off the origin. -/
private theorem contDiffAt_radius {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 2 radius x := by
  have h (i : Fin 3) : ContDiffAt ℝ 2 (fun y : E => (y i) ^ 2) x :=
    (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt.pow 2
  have hd : ContDiffAt ℝ 2 (fun y : E => ∑ i : Fin 3, (y i) ^ 2) x :=
    by
      simp only [Fin.sum_univ_three]
      exact ((h 0).add (h 1)).add (h 2)
  have hsum : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
    have := radius_pos hx
    rwa [radius_def, Real.sqrt_pos] at this
  exact hd.sqrt hsum.ne'

/-- Orbital modes are twice continuously differentiable off the origin. -/
private theorem contDiffAt_value (l : ℕ) (m : ℤ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (value l m) x := by
  have hi := (contDiffAt_radius hx).inv (radius_pos hx).ne'
  have hi' : ContDiffAt ℝ 2 (fun y : E => ofReal (radius y)⁻¹) x :=
    ofRealCLM.contDiff.contDiffAt.comp x hi
  have hN (L : E →L[ℝ] ℂ) : ContDiffAt ℝ 2 (normalizedLinear L) x :=
    hi'.mul L.contDiff.contDiffAt
  rw [value_eq_normalized]
  have hJ : ContDiffAt ℂ 2 (jet l m.natAbs) (normalizedLinear axial x) :=
    ((analytic_jet l m.natAbs) _ (Set.mem_univ _)).contDiffAt
  exact ((hN _).pow _).mul ((hJ.restrict_scalars ℝ).comp x (hN axial))

/-- The radius is homogeneous of degree one under positive scaling. -/
private theorem radius_smul_of_pos (t : ℝ) (ht : 0 < t) (x : E) :
    radius (t • x) = t * radius x := by
  simp only [radius_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_pos ht]

/-- Normalized linear functionals are invariant under positive scaling. -/
private theorem normalizedLinear_smul_of_pos (L : E →L[ℝ] ℂ) (t : ℝ) (ht : 0 < t) (x : E) :
    normalizedLinear L (t • x) = normalizedLinear L x := by
  have hs : t • L x = (t : ℂ) * L x := rfl
  simp only [normalizedLinear, radius_smul_of_pos t ht, map_smul, ofReal_inv, ofReal_mul,
    mul_inv_rev, hs]
  calc
    ((radius x : ℂ)⁻¹ * (t : ℂ)⁻¹) * ((t : ℂ) * L x) =
        ((t : ℂ)⁻¹ * t) * ((radius x : ℂ)⁻¹ * L x) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (ofReal_ne_zero.mpr ht.ne'), one_mul]

/-- Orbital modes are invariant under positive scaling. -/
private theorem value_smul_of_pos (l : ℕ) (m : ℤ) (t : ℝ) (ht : 0 < t) (x : E) :
    value l m (t • x) = value l m x := by
  simp only [value_eq_normalized, normalizedLinear_smul_of_pos _ t ht x]

/-- Rotation derivatives annihilate powers of the radius. -/
private theorem rotationDeriv_radius_pow (i : Fin 3) (l : ℕ) {x : E} (hx : x ≠ 0) :
    rotationDeriv i (fun y => (radius y : ℂ) ^ l) x = 0 := by
  have h := ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_radius hx)
  have h' : HasFDerivAt (fun y : E => (radius y : ℂ)) _ x := h
  rw [rotationDeriv_pow _ _ h'.differentiableAt]
  have he : rotationDeriv i (fun y => (radius y : ℂ)) x = 0 := by
    rw [rotationDeriv, h'.fderiv]
    have hz : radiusGradient x (rotationField i x) = 0 := by
      simp only [radiusGradient, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [dot_rotationField, mul_zero]
    rw [ContinuousLinearMap.comp_apply, hz, map_zero]
  rw [he, mul_zero]

/-- The first and second radial derivatives of a positively homogeneous function
follow by differentiating its restriction to a ray. -/
private theorem radial_derivatives_of_homogeneous {f : E → ℂ} (l : ℕ)
    (hf : ∀ y ≠ 0, ContDiffAt ℝ 2 f y)
    (hscale : ∀ (t : ℝ) (_ : 0 < t) (y : E), f (t • y) = (t : ℂ) ^ l * f y)
    {x : E} (hx : x ≠ 0) :
    fderiv ℝ f x x = (l : ℂ) * f x ∧
      fderiv ℝ (fderiv ℝ f) x x x = (l : ℂ) * ((l : ℂ) - 1) * f x := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have hreal (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    change HasDerivAt ofRealCLM (ofRealCLM 1) t
    exact ofRealCLM.hasFDerivAt.hasDerivAt
  have hpow (d : ℕ) (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) ^ d)
      ((d : ℂ) * (t : ℂ) ^ (d - 1)) t := by
    simpa only [Pi.pow_def, mul_one] using (hreal t).pow d
  have hfirst (t : ℝ) (ht : 0 < t) :
      fderiv ℝ f (t • x) x = (l : ℂ) * (t : ℂ) ^ (l - 1) * f x := by
    have he : (fun s : ℝ => f (s • x)) =ᶠ[𝓝 t] fun s => (s : ℂ) ^ l * f x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hscale s hs x
    have hd := (hf (t • x) (smul_ne_zero ht.ne' hx)).differentiableAt (by decide)
    have h := hd.hasFDerivAt.comp_hasDerivAt t (hline t)
    exact h.deriv.symm.trans (he.deriv_eq.trans ((hpow l t).mul_const (f x)).deriv)
  refine ⟨by simpa only [one_smul, ofReal_one, one_pow, mul_one] using hfirst 1 one_pos, ?_⟩
  have hd := differentiableAt_fderiv_of_contDiffAt (hf x hx)
  have hder := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 (hline 1) (by simp)
  have hev := ((ContinuousLinearMap.apply ℝ ℂ x).hasFDerivAt).comp_hasDerivAt 1 hder
  have hf' : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • x) x) (fderiv ℝ (fderiv ℝ f) x x x) 1 :=
    hev
  have he : (fun t : ℝ => fderiv ℝ f (t • x) x) =ᶠ[𝓝 1]
      fun t => (l : ℂ) * (t : ℂ) ^ (l - 1) * f x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht using hfirst t ht
  have h' := (((hpow (l - 1) 1).const_mul (l : ℂ)).mul_const (f x)).congr_of_eventuallyEq he
  have hcoef : (l : ℂ) * ((l - 1 : ℕ) : ℂ) = (l : ℂ) * ((l : ℂ) - 1) := by
    cases l with
    | zero => norm_num
    | succ l => simp only [Nat.succ_sub_one, Nat.cast_succ]; ring
  simpa only [ofReal_one, one_pow, mul_one, hcoef] using hf'.deriv.symm.trans h'.deriv

/-- The Euclidean Laplacian is the trace in the Cartesian unit vectors. -/
private theorem laplacian_eq_coordinate_trace (f : E → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    laplacian (f ∘ e) x =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) (e x) (coordinateVector i) (coordinateVector i) := by
  dsimp only
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have he := e.iteratedFDerivWithin_comp_right (s := Set.univ) f uniqueDiffOn_univ
    (Set.mem_univ (e x)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at he
  change (∑ i : Fin 3, iteratedFDeriv ℝ 2 (f ∘ e) x
    ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]) = _
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply]
  have h : e (EuclideanSpace.single i (1 : ℝ)) = coordinateVector i := PiLp.ofLp_single 2 i 1
  change fderiv ℝ (fderiv ℝ f) (e x) (e (EuclideanSpace.single i 1))
    (e (EuclideanSpace.single i 1)) = _
  rw [h]

/-- Multiplication by `r^l` gives a solid harmonic away from the origin,
Rao–Lakshminarayanan (5.26)–(5.35). -/
theorem laplacian_solid_value (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    laplacian (fun y : EuclideanSpace ℝ (Fin 3) =>
      (radius (fun i => y i) : ℂ) ^ l * value l m (fun i => y i)) x = 0 := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let y := e x
  let a : E → ℂ := fun z => (radius z : ℂ) ^ l
  let g : E → ℂ := fun z => a z * value l m z
  have hy : y ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
  have ha (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 2 a z :=
    (ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_radius hz)).pow l
  have hg (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 2 g z := (ha z hz).mul (contDiffAt_value l m hz)
  have hs (t : ℝ) (ht : 0 < t) (z : E) : g (t • z) = (t : ℂ) ^ l * g z := by
    simp only [g, a, radius_smul_of_pos t ht, value_smul_of_pos l m t ht, ofReal_mul,
      mul_pow, mul_assoc]
  obtain ⟨hgrad, hhess⟩ := radial_derivatives_of_homogeneous l hg hs hy
  have hc : casimir g y = (l : ℂ) * (l + 1) * g y := by
    change casimir (fun z => a z * value l m z) y = _
    rw [casimir_mul_of_rotationDeriv_eq_zero hy (fun z hz => (ha z hz).differentiableAt (by decide))
      (fun z hz => contDiffAt_value l m hz) (fun i z hz => rotationDeriv_radius_pow i l hz),
      casimir_value l m hm hy]
    dsimp only [g]
    ring
  have he := casimir_eq_hessian_trace (hg y hy)
  dsimp only at he
  rw [hc, hgrad, hhess] at he
  have hzero : (∑ j : Fin 3, (y j : ℂ) ^ 2) *
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ g) y (coordinateVector i) (coordinateVector i) = 0 := by
    linear_combination he
  have hpos : 0 < ∑ j : Fin 3, (y j) ^ 2 := by
    have h := radius_pos hy
    rwa [radius_def, Real.sqrt_pos] at h
  have hn : (∑ j : Fin 3, (y j : ℂ) ^ 2) ≠ 0 := by
    simp only [← ofReal_pow, ← ofReal_sum]
    exact ofReal_ne_zero.mpr hpos.ne'
  change laplacian (g ∘ e) x = 0
  rw [laplacian_eq_coordinate_trace]
  exact (mul_eq_zero.mp hzero).resolve_left hn

end DLMF.WignerSymbols.OrbitalModes
