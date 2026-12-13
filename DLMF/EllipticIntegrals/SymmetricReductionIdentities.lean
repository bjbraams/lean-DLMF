/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Carlson.Elliptic.QuarticIntegral
import DLMF.EllipticIntegrals.Symmetric
public import DLMF.EllipticIntegrals.Reduction
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.EllipticIntegrals.SymmetricSpecialCasesRD

/-!
# Algebraic identities for the reduction of elliptic integrals (DLMF §19.29)

The notation of §19.29(i), the algebraic identities 19.29.5 and 19.29.9 and the reduction
theorems 19.29.4–19.29.10.

## Main definitions

* `linearRoot`, `factorDet`, `quarticProduct`, `pairU`, `pairUAtTop`, `pairUAtBot`: the notation
  of DLMF 19.29.1–19.29.3, 19.29.5, 19.29.6.
* `pairUFiveSq`, `pairSFive`, `pairQFiveSq`: the quantities of DLMF 19.29.9.
* `IsReductionIndexPermutation`: permutations of the four factors of §19.29(i).

## Main results

* `pairU_symm`, `pairU_sq_sub_sq`, `pairUFiveSq_eq`, `pairSFive_sq_sub_pairQFiveSq`: the algebraic
  identities of DLMF 19.29.5 and 19.29.9, for arbitrary complex coefficients.
* `SymmetricReduction.integral_inv_s_Ioi`,
  `SymmetricReduction.integral_inv_s_Iio`, `SymmetricReduction.integral_inv_s_of_pos`:
  `∫ dt/s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)` (DLMF 19.29.4, 19.29.6).
* `SymmetricReduction.integral_ratio_s`, `SymmetricReduction.integral_ratio5_s`: DLMF 19.29.7,
  19.29.8.
* `SymmetricReduction.integral_sqrt_div_cube_eq_symmetricEllipticRD`: the example DLMF 19.29.10.
* `SymmetricReduction.TwoQuadratics.integral_eq_integral_endpointCubic`,
  `SymmetricReduction.TwoQuadratics.symmetricEllipticRF_eq_integral_cubic`: the substitution
  `v = U` and the real-integral form of `R_F` behind DLMF 19.29.24 (proved in
  `DLMF.EllipticIntegrals.SymmetricReduction`).

## Implementation notes

The reduction theorems (19.29.4) and (19.29.6)–(19.29.8) use principal roots of positive real
factors. The finite first-kind identity comes from Carlson's (9.8-12) in `lean-codes`
(`Carlson.integral_quartic_eq_carlsonRF`). The half-line formulas follow by continuity of `R_F`
at the positive limiting arguments and the convergence of the integrals over expanding intervals.

## References

* NIST DLMF §19.29.
* B. C. Carlson, *Toward symbolic integration of elliptic integrals*, J. Symbolic Comput. 28
  (1999).
* B. C. Carlson, *Special Functions of Applied Mathematics*, 1977, §9.8 (formalized in
  `lean-codes`, reused here).

The notation of §19.29 and the reduction helpers live in the namespace
`DLMF.EllipticIntegrals.SymmetricReduction`, which this file opens.

-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

namespace SymmetricReduction
end SymmetricReduction

open SymmetricReduction

/-! ### §19.29(i) Notation -/

/-- DLMF 19.29.1: `X_α = √(a_α + b_α x)` (and `Y_α = √(a_α + b_α y)` is `linearRoot a b y α`),
principal square root. -/
@[expose,
  dlmf 19.29.E1]
def SymmetricReduction.linearRoot {ι : Type*} (a b : ι → ℂ) (x : ℝ) (α : ι) : ℂ :=
    (a α + b α * x) ^ (1 / 2 : ℂ)

/-- DLMF 19.29.2: `d_{αβ} = a_α b_β - a_β b_α`. -/
@[expose,
  dlmf 19.29.E2]
def SymmetricReduction.factorDet {ι : Type*} (a b : ι → ℂ) (α β : ι) : ℂ := a α * b β - a β * b α

/-- DLMF 19.29.3: `s(t) = ∏_{α=1}^{4} √(a_α + b_α t)` (Lean indices `0, …, 3`). Cubic cases are
obtained by setting one factor equal to `1` (`a = 1`, `b = 0`). -/
@[expose,
  dlmf 19.29.E3]
def SymmetricReduction.quarticProduct (a b : Fin 5 → ℂ) (t : ℝ) : ℂ :=
  linearRoot a b t 0 * linearRoot a b t 1 * linearRoot a b t 2 * linearRoot a b t 3

/-- DLMF 19.29.5: `U_{αβ} = (X_α X_β Y_γ Y_δ + Y_α Y_β X_γ X_δ)/(x - y)`, for a permutation
`α, β, γ, δ` of the four factors (the complementary pair `γ, δ` is given explicitly). -/
@[expose,
  dlmf 19.29.E5]
def SymmetricReduction.pairU (a b : Fin 5 → ℂ) (x y : ℝ) (α β γ δ : Fin 5) : ℂ :=
  (linearRoot a b x α * linearRoot a b x β * linearRoot a b y γ * linearRoot a b y δ +
      linearRoot a b y α * linearRoot a b y β * linearRoot a b x γ * linearRoot a b x δ) /
    ((x : ℂ) - y)

/-- DLMF 19.29.6, case `x = ∞`:
`U_{αβ} = √b_α √b_β Y_γ Y_δ + Y_α Y_β √b_γ √b_δ`. -/
@[expose,
  dlmf 19.29.E6]
def SymmetricReduction.pairUAtTop (a b : Fin 5 → ℂ) (y : ℝ) (α β γ δ : Fin 5) : ℂ :=
  b α ^ (1 / 2 : ℂ) * b β ^ (1 / 2 : ℂ) * linearRoot a b y γ * linearRoot a b y δ +
    linearRoot a b y α * linearRoot a b y β * b γ ^ (1 / 2 : ℂ) * b δ ^ (1 / 2 : ℂ)

/-- DLMF 19.29.6, case `y = -∞`:
`U_{αβ} = X_α X_β √(-b_γ) √(-b_δ) + √(-b_α) √(-b_β) X_γ X_δ`. -/
@[expose,
  dlmf 19.29.E6]
def SymmetricReduction.pairUAtBot (a b : Fin 5 → ℂ) (x : ℝ) (α β γ δ : Fin 5) : ℂ :=
  linearRoot a b x α * linearRoot a b x β * (-b γ) ^ (1 / 2 : ℂ) * (-b δ) ^ (1 / 2 : ℂ) +
    (-b α) ^ (1 / 2 : ℂ) * (-b β) ^ (1 / 2 : ℂ) * linearRoot a b x γ * linearRoot a b x δ

/-- DLMF 19.29.9: `U_{α5}² = U_{αβ}² - d_{αγ} d_{αδ} d_{β5} / d_{α5}` (Lean index `4` for DLMF's
`5`). Only the square `U_{α5}²` enters (19.29.8). -/
@[expose,
  dlmf 19.29.E9]
def SymmetricReduction.pairUFiveSq (a b : Fin 5 → ℂ) (x y : ℝ) (α β γ δ : Fin 5) : ℂ :=
  pairU a b x y α β γ δ ^ 2 -
    factorDet a b α γ * factorDet a b α δ * factorDet a b β 4 / factorDet a b α 4

/-- DLMF 19.29.9: `S_{α5} = (X_β X_γ X_δ Y_5² / X_α + Y_β Y_γ Y_δ X_5² / Y_α)/(x - y)`. -/
@[expose,
  dlmf 19.29.E9]
def SymmetricReduction.pairSFive (a b : Fin 5 → ℂ) (x y : ℝ) (α β γ δ : Fin 5) : ℂ :=
  (linearRoot a b x β * linearRoot a b x γ * linearRoot a b x δ / linearRoot a b x α *
        linearRoot a b y 4 ^ 2 +
      linearRoot a b y β * linearRoot a b y γ * linearRoot a b y δ / linearRoot a b y α *
        linearRoot a b x 4 ^ 2) / ((x : ℂ) - y)

/-- DLMF 19.29.9: `Q_{α5}² = (X_5 Y_5 / (X_α Y_α))² U_{α5}²` (DLMF defines
`Q_{α5} = X_5 Y_5 U_{α5} / (X_α Y_α)`; only its square enters (19.29.8)). -/
@[expose,
  dlmf 19.29.E9]
def SymmetricReduction.pairQFiveSq (a b : Fin 5 → ℂ) (x y : ℝ) (α β γ δ : Fin 5) : ℂ :=
  (linearRoot a b x 4 * linearRoot a b y 4 / (linearRoot a b x α * linearRoot a b y α)) ^ 2 *
    pairUFiveSq a b x y α β γ δ

/-- `α, β, γ, δ` is a permutation of DLMF's `1, 2, 3, 4` (Lean `0, 1, 2, 3`). -/
@[expose]
def IsReductionIndexPermutation (α β γ δ : Fin 5) : Prop :=
  ({α, β, γ, δ} : Finset (Fin 5)) = {0, 1, 2, 3}

/-! ### Algebraic identities (19.29.5), (19.29.9) -/

/-- The square of the linear root `(aα + bα x)^{1/2}` is `aα + bα x`. -/
lemma SymmetricReduction.linearRoot_sq {ι : Type*} (a b : ι → ℂ) (x : ℝ) (α : ι) :
    linearRoot a b x α ^ 2 = a α + b α * x := by
  rw [sq, linearRoot, cpow_half_mul_cpow_half]

/-- DLMF 19.29.5: `U_{αβ} = U_{βα} = U_{γδ} = U_{δγ}` (also independent of the order of the
complementary pair). -/
@[dlmf 19.29.E5]
theorem SymmetricReduction.pairU_symm (a b : Fin 5 → ℂ) (x y : ℝ) (α β γ δ : Fin 5) :
    pairU a b x y β α γ δ = pairU a b x y α β γ δ ∧
      pairU a b x y α β δ γ = pairU a b x y α β γ δ ∧
      pairU a b x y γ δ α β = pairU a b x y α β γ δ ∧
      pairU a b x y δ γ α β = pairU a b x y α β γ δ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pairU] <;> ring

/-- DLMF 19.29.5: `U_{αβ}² - U_{αγ}² = d_{αδ} d_{βγ}`, for all complex coefficients and `x ≠ y`
(stronger than DLMF: no condition on the segments or on the `d`'s). -/
@[dlmf 19.29.E5]
theorem SymmetricReduction.pairU_sq_sub_sq (a b : Fin 5 → ℂ) {x y : ℝ} (hxy : x ≠ y)
    (α β γ δ : Fin 5) :
    pairU a b x y α β γ δ ^ 2 - pairU a b x y α γ β δ ^ 2 =
      factorDet a b α δ * factorDet a b β γ := by
  have hd : (x : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
  have hXa := linearRoot_sq a b x α
  have hXb := linearRoot_sq a b x β
  have hXc := linearRoot_sq a b x γ
  have hXd := linearRoot_sq a b x δ
  have hYa := linearRoot_sq a b y α
  have hYb := linearRoot_sq a b y β
  have hYc := linearRoot_sq a b y γ
  have hYd := linearRoot_sq a b y δ
  simp only [pairU, factorDet, div_pow]
  rw [← sub_div, div_eq_iff (pow_ne_zero 2 hd)]
  set Xa := linearRoot a b x α; set Xb := linearRoot a b x β
  set Xc := linearRoot a b x γ; set Xd := linearRoot a b x δ
  set Ya := linearRoot a b y α; set Yb := linearRoot a b y β
  set Yc := linearRoot a b y γ; set Yd := linearRoot a b y δ
  linear_combination (Yd ^ 2 * (Xb * Yc - Xc * Yb) * (Xb * Yc + Xc * Yb)) * hXa +
    (Yc ^ 2 * (-Xd ^ 2 * Ya ^ 2 + Yd ^ 2 * a α + Yd ^ 2 * b α * x)) * hXb +
    (-Yb ^ 2 * (-Xd ^ 2 * Ya ^ 2 + Yd ^ 2 * a α + Yd ^ 2 * b α * x)) * hXc +
    (Ya ^ 2 * (Yb ^ 2 * a γ + Yb ^ 2 * b γ * x - Yc ^ 2 * a β - Yc ^ 2 * b β * x)) * hXd +
    ((a δ + b δ * x) * (Yb ^ 2 * a γ + Yb ^ 2 * b γ * x - Yc ^ 2 * a β - Yc ^ 2 * b β * x)) * hYa +
    ((a γ + b γ * x) * (-Yd ^ 2 * a α - Yd ^ 2 * b α * x + a α * a δ + a α * b δ * x +
      a δ * b α * y + b α * b δ * x * y)) * hYb +
    (-(a β + b β * x) * (-Yd ^ 2 * a α - Yd ^ 2 * b α * x + a α * a δ + a α * b δ * x +
      a δ * b α * y + b α * b δ * x * y)) * hYc +
    (-(a α + b α * x) * (x - y) * (a β * b γ - a γ * b β)) * hYd

/-- DLMF 19.29.9: the two expressions for `U_{α5}²` agree,
`U_{αβ}² - d_{αγ} d_{αδ} d_{β5}/d_{α5} = U_{βγ}² - d_{αβ} d_{αγ} d_{δ5}/d_{α5}`
(`U_{βγ} = U_{αδ}`), for `x ≠ y` and `d_{α5} ≠ 0`. -/
@[dlmf 19.29.E9]
theorem SymmetricReduction.pairUFiveSq_eq (a b : Fin 5 → ℂ) {x y : ℝ} (hxy : x ≠ y)
    (α β γ δ : Fin 5)
    (h5 : factorDet a b α 4 ≠ 0) :
    pairUFiveSq a b x y α β γ δ =
      pairU a b x y β γ α δ ^ 2 -
        factorDet a b α β * factorDet a b α γ * factorDet a b δ 4 / factorDet a b α 4 := by
  have h1 := pairU_sq_sub_sq a b hxy α β δ γ
  have h2 : pairU a b x y β γ α δ = pairU a b x y α δ β γ := by
    simp only [pairU]; ring
  rw [pairUFiveSq, h2]
  have h3 : pairU a b x y α β δ γ = pairU a b x y α β γ δ := (pairU_symm a b x y α β γ δ).2.1
  rw [h3] at h1
  have key : factorDet a b α β * factorDet a b α γ * factorDet a b δ 4 / factorDet a b α 4 -
      factorDet a b α γ * factorDet a b α δ * factorDet a b β 4 / factorDet a b α 4 =
      -(factorDet a b α γ * factorDet a b β δ) := by
    rw [div_sub_div_same, div_eq_iff h5]; simp only [factorDet]; ring
  linear_combination h1 + key

/-- Polynomial identity behind (19.29.9) (coefficients found by Gröbner reduction). -/
private lemma SymmetricReduction.five_factor_identity
    (Xa Xb Xc Xd X5 Ya Yb Yc Yd Y5 aa ab ac ad a5 ba bb bc bd b5 x y : ℂ)
    (hxy : x - y ≠ 0) (hXa0 : Xa ≠ 0) (hYa0 : Ya ≠ 0) (h5 : aa * b5 - a5 * ba ≠ 0)
    (hXa : Xa ^ 2 = aa + ba * x) (hYa : Ya ^ 2 = aa + ba * y) (hXb : Xb ^ 2 = ab + bb * x)
        (hYb : Yb ^ 2 = ab + bb * y) (hXc : Xc ^ 2 = ac + bc * x) (hYc : Yc ^ 2 = ac + bc * y)
        (hXd : Xd ^ 2 = ad + bd * x) (hYd : Yd ^ 2 = ad + bd * y) (hX5 : X5 ^ 2 = a5 + b5 * x)
        (hY5 : Y5 ^ 2 = a5 + b5 * y) :
    ((Xb * Xc * Xd / Xa * Y5 ^ 2 + Yb * Yc * Yd / Ya * X5 ^ 2) / (x - y)) ^ 2 -
      (X5 * Y5 / (Xa * Ya)) ^ 2 * (((Xa * Xb * Yc * Yd + Ya * Yb * Xc * Xd) / (x - y)) ^ 2 -
        (aa * bc - ac * ba) * (aa * bd - ad * ba) * (ab * b5 - a5 * bb) / (aa * b5 - a5 * ba)) =
      (ab * b5 - a5 * bb) * (ac * b5 - a5 * bc) * (ad * b5 - a5 * bd) / (aa * b5 - a5 * ba) := by
  have hN : (aa * b5 - a5 * ba) * ((Xb * Xc * Xd * Y5 ^ 2 * Ya + Yb * Yc * Yd * X5 ^ 2 * Xa) ^ 2 -
      X5 ^ 2 * Y5 ^ 2 * (Xa * Xb * Yc * Yd + Ya * Yb * Xc * Xd) ^ 2) +
      X5 ^ 2 * Y5 ^ 2 * (x - y) ^ 2 *
          ((aa * bc - ac * ba) * (aa * bd - ad * ba) * (ab * b5 - a5 * bb)) -
      Xa ^ 2 * Ya ^ 2 * (x - y) ^ 2 *
          ((ab * b5 - a5 * bb) * (ac * b5 - a5 * bc) * (ad * b5 - a5 * bd)) = 0 := by
    linear_combination (-X5^4*Yb^2*Yc^2*Yd^2*a5*ba + X5^4*Yb^2*Yc^2*Yd^2*aa*b5 +
        X5^2*Xb^2*Y5^2*Yc^2*Yd^2*a5*ba - X5^2*Xb^2*Y5^2*Yc^2*Yd^2*aa*b5 + Ya^2*a5^3*bb*bc*bd*x^2 -
        2*Ya^2*a5^3*bb*bc*bd*x*y + Ya^2*a5^3*bb*bc*bd*y^2 - Ya^2*a5^2*ab*b5*bc*bd*x^2 +
        2*Ya^2*a5^2*ab*b5*bc*bd*x*y - Ya^2*a5^2*ab*b5*bc*bd*y^2 - Ya^2*a5^2*ac*b5*bb*bd*x^2 +
        2*Ya^2*a5^2*ac*b5*bb*bd*x*y - Ya^2*a5^2*ac*b5*bb*bd*y^2 - Ya^2*a5^2*ad*b5*bb*bc*x^2 +
        2*Ya^2*a5^2*ad*b5*bb*bc*x*y - Ya^2*a5^2*ad*b5*bb*bc*y^2 + Ya^2*a5*ab*ac*b5^2*bd*x^2 -
        2*Ya^2*a5*ab*ac*b5^2*bd*x*y + Ya^2*a5*ab*ac*b5^2*bd*y^2 + Ya^2*a5*ab*ad*b5^2*bc*x^2 -
        2*Ya^2*a5*ab*ad*b5^2*bc*x*y + Ya^2*a5*ab*ad*b5^2*bc*y^2 + Ya^2*a5*ac*ad*b5^2*bb*x^2 -
        2*Ya^2*a5*ac*ad*b5^2*bb*x*y + Ya^2*a5*ac*ad*b5^2*bb*y^2 - Ya^2*ab*ac*ad*b5^3*x^2 +
        2*Ya^2*ab*ac*ad*b5^3*x*y - Ya^2*ab*ac*ad*b5^3*y^2) * hXa +
        (X5^2*Xc^2*Xd^2*Y5^2*Yb^2*a5*ba - X5^2*Xc^2*Xd^2*Y5^2*Yb^2*aa*b5 -
        Xb^2*Xc^2*Xd^2*Y5^4*a5*ba + Xb^2*Xc^2*Xd^2*Y5^4*aa*b5 + a5^3*aa*bb*bc*bd*x^2 -
        2*a5^3*aa*bb*bc*bd*x*y + a5^3*aa*bb*bc*bd*y^2 + a5^3*ba*bb*bc*bd*x^3 -
        2*a5^3*ba*bb*bc*bd*x^2*y + a5^3*ba*bb*bc*bd*x*y^2 - a5^2*aa*ab*b5*bc*bd*x^2 +
        2*a5^2*aa*ab*b5*bc*bd*x*y - a5^2*aa*ab*b5*bc*bd*y^2 - a5^2*aa*ac*b5*bb*bd*x^2 +
        2*a5^2*aa*ac*b5*bb*bd*x*y - a5^2*aa*ac*b5*bb*bd*y^2 - a5^2*aa*ad*b5*bb*bc*x^2 +
        2*a5^2*aa*ad*b5*bb*bc*x*y - a5^2*aa*ad*b5*bb*bc*y^2 - a5^2*ab*b5*ba*bc*bd*x^3 +
        2*a5^2*ab*b5*ba*bc*bd*x^2*y - a5^2*ab*b5*ba*bc*bd*x*y^2 - a5^2*ac*b5*ba*bb*bd*x^3 +
        2*a5^2*ac*b5*ba*bb*bd*x^2*y - a5^2*ac*b5*ba*bb*bd*x*y^2 - a5^2*ad*b5*ba*bb*bc*x^3 +
        2*a5^2*ad*b5*ba*bb*bc*x^2*y - a5^2*ad*b5*ba*bb*bc*x*y^2 + a5*aa*ab*ac*b5^2*bd*x^2 -
        2*a5*aa*ab*ac*b5^2*bd*x*y + a5*aa*ab*ac*b5^2*bd*y^2 + a5*aa*ab*ad*b5^2*bc*x^2 -
        2*a5*aa*ab*ad*b5^2*bc*x*y + a5*aa*ab*ad*b5^2*bc*y^2 + a5*aa*ac*ad*b5^2*bb*x^2 -
        2*a5*aa*ac*ad*b5^2*bb*x*y + a5*aa*ac*ad*b5^2*bb*y^2 + a5*ab*ac*b5^2*ba*bd*x^3 -
        2*a5*ab*ac*b5^2*ba*bd*x^2*y + a5*ab*ac*b5^2*ba*bd*x*y^2 + a5*ab*ad*b5^2*ba*bc*x^3 -
        2*a5*ab*ad*b5^2*ba*bc*x^2*y + a5*ab*ad*b5^2*ba*bc*x*y^2 + a5*ac*ad*b5^2*ba*bb*x^3 -
        2*a5*ac*ad*b5^2*ba*bb*x^2*y + a5*ac*ad*b5^2*ba*bb*x*y^2 - aa*ab*ac*ad*b5^3*x^2 +
        2*aa*ab*ac*ad*b5^3*x*y - aa*ab*ac*ad*b5^3*y^2 - ab*ac*ad*b5^3*ba*x^3 +
        2*ab*ac*ad*b5^3*ba*x^2*y - ab*ac*ad*b5^3*ba*x*y^2) * hYa +
        (Y5^2*(a5*ba - aa*b5)*(X5^2*Yc^2*Yd^2*aa + X5^2*Yc^2*Yd^2*ba*x - Xc^2*Xd^2*Y5^2*aa -
        Xc^2*Xd^2*Y5^2*ba*y)) * hXb +
        (-X5^2*(a5*ba - aa*b5)*(X5^2*Yc^2*Yd^2*aa + X5^2*Yc^2*Yd^2*ba*x - Xc^2*Xd^2*Y5^2*aa -
        Xc^2*Xd^2*Y5^2*ba*y)) * hYb +
        (-Xd^2*Y5^2*(aa + ba*y)*(a5*ba - aa*b5)*(-X5^2*ab - X5^2*bb*y + Y5^2*ab + Y5^2*bb*x)) *
        hXc + (X5^2*Yd^2*(aa + ba*x)*(a5*ba - aa*b5)*(-X5^2*ab - X5^2*bb*y + Y5^2*ab + Y5^2*bb*x)) *
        hYc + (-Y5^2*(aa + ba*y)*(ac + bc*x)*(a5*ba - aa*b5)*(-X5^2*ab - X5^2*bb*y + Y5^2*ab +
        Y5^2*bb*x)) * hXd + (X5^2*(aa + ba*x)*(ac + bc*y)*(a5*ba - aa*b5)*(-X5^2*ab - X5^2*bb*y +
        Y5^2*ab + Y5^2*bb*x)) * hYd +
        (-X5^2*a5*aa*ab*ac*ad*ba - X5^2*a5*aa*ab*ac*ba*bd*y - X5^2*a5*aa*ab*ad*ba*bc*y -
        X5^2*a5*aa*ab*ba*bc*bd*y^2 - X5^2*a5*aa*ac*ad*ba*bb*y - X5^2*a5*aa*ac*ba*bb*bd*y^2 -
        X5^2*a5*aa*ad*ba*bb*bc*y^2 - X5^2*a5*aa*ba*bb*bc*bd*y^3 - X5^2*a5*ab*ac*ad*ba^2*x -
        X5^2*a5*ab*ac*ba^2*bd*x*y - X5^2*a5*ab*ad*ba^2*bc*x*y - X5^2*a5*ab*ba^2*bc*bd*x*y^2 -
        X5^2*a5*ac*ad*ba^2*bb*x*y - X5^2*a5*ac*ba^2*bb*bd*x*y^2 - X5^2*a5*ad*ba^2*bb*bc*x*y^2 -
        X5^2*a5*ba^2*bb*bc*bd*x*y^3 + X5^2*aa^2*ab*ac*ad*b5 + X5^2*aa^2*ab*ac*b5*bd*y +
        X5^2*aa^2*ab*ad*b5*bc*y + X5^2*aa^2*ab*b5*bc*bd*y^2 + X5^2*aa^2*ac*ad*b5*bb*y +
        X5^2*aa^2*ac*b5*bb*bd*y^2 + X5^2*aa^2*ad*b5*bb*bc*y^2 + X5^2*aa^2*b5*bb*bc*bd*y^3 +
        X5^2*aa*ab*ac*ad*b5*ba*x + X5^2*aa*ab*ac*b5*ba*bd*x*y + X5^2*aa*ab*ad*b5*ba*bc*x*y +
        X5^2*aa*ab*b5*ba*bc*bd*x*y^2 + X5^2*aa*ac*ad*b5*ba*bb*x*y + X5^2*aa*ac*b5*ba*bb*bd*x*y^2 +
        X5^2*aa*ad*b5*ba*bb*bc*x*y^2 + X5^2*aa*b5*ba*bb*bc*bd*x*y^3 - Y5^2*a5*aa^2*bb*bc*bd*x^2 +
        2*Y5^2*a5*aa^2*bb*bc*bd*x*y - Y5^2*a5*aa^2*bb*bc*bd*y^2 + 2*Y5^2*a5*aa*ab*ac*ad*ba +
        Y5^2*a5*aa*ab*ac*ba*bd*x + Y5^2*a5*aa*ab*ac*ba*bd*y + Y5^2*a5*aa*ab*ad*ba*bc*x +
        Y5^2*a5*aa*ab*ad*ba*bc*y + Y5^2*a5*aa*ab*ba*bc*bd*x^2 + Y5^2*a5*aa*ab*ba*bc*bd*y^2 +
        Y5^2*a5*aa*ac*ad*ba*bb*x + Y5^2*a5*aa*ac*ad*ba*bb*y + Y5^2*a5*aa*ac*ba*bb*bd*x^2 +
        Y5^2*a5*aa*ac*ba*bb*bd*y^2 + Y5^2*a5*aa*ad*ba*bb*bc*x^2 + Y5^2*a5*aa*ad*ba*bb*bc*y^2 +
        Y5^2*a5*aa*ba*bb*bc*bd*x^2*y + Y5^2*a5*aa*ba*bb*bc*bd*x*y^2 + Y5^2*a5*ab*ac*ad*ba^2*x +
        Y5^2*a5*ab*ac*ad*ba^2*y + 2*Y5^2*a5*ab*ac*ba^2*bd*x*y + 2*Y5^2*a5*ab*ad*ba^2*bc*x*y +
        Y5^2*a5*ab*ba^2*bc*bd*x^2*y + Y5^2*a5*ab*ba^2*bc*bd*x*y^2 + 2*Y5^2*a5*ac*ad*ba^2*bb*x*y +
        Y5^2*a5*ac*ba^2*bb*bd*x^2*y + Y5^2*a5*ac*ba^2*bb*bd*x*y^2 + Y5^2*a5*ad*ba^2*bb*bc*x^2*y +
        Y5^2*a5*ad*ba^2*bb*bc*x*y^2 + 2*Y5^2*a5*ba^2*bb*bc*bd*x^2*y^2 - 2*Y5^2*aa^2*ab*ac*ad*b5 -
        Y5^2*aa^2*ab*ac*b5*bd*x - Y5^2*aa^2*ab*ac*b5*bd*y - Y5^2*aa^2*ab*ad*b5*bc*x -
        Y5^2*aa^2*ab*ad*b5*bc*y - 2*Y5^2*aa^2*ab*b5*bc*bd*x*y - Y5^2*aa^2*ac*ad*b5*bb*x -
        Y5^2*aa^2*ac*ad*b5*bb*y - 2*Y5^2*aa^2*ac*b5*bb*bd*x*y - 2*Y5^2*aa^2*ad*b5*bb*bc*x*y -
        Y5^2*aa^2*b5*bb*bc*bd*x^2*y - Y5^2*aa^2*b5*bb*bc*bd*x*y^2 - Y5^2*aa*ab*ac*ad*b5*ba*x -
        Y5^2*aa*ab*ac*ad*b5*ba*y - Y5^2*aa*ab*ac*b5*ba*bd*x^2 - Y5^2*aa*ab*ac*b5*ba*bd*y^2 -
        Y5^2*aa*ab*ad*b5*ba*bc*x^2 - Y5^2*aa*ab*ad*b5*ba*bc*y^2 - Y5^2*aa*ab*b5*ba*bc*bd*x^2*y -
        Y5^2*aa*ab*b5*ba*bc*bd*x*y^2 - Y5^2*aa*ac*ad*b5*ba*bb*x^2 - Y5^2*aa*ac*ad*b5*ba*bb*y^2 -
        Y5^2*aa*ac*b5*ba*bb*bd*x^2*y - Y5^2*aa*ac*b5*ba*bb*bd*x*y^2 - Y5^2*aa*ad*b5*ba*bb*bc*x^2*y -
        Y5^2*aa*ad*b5*ba*bb*bc*x*y^2 - 2*Y5^2*aa*b5*ba*bb*bc*bd*x^2*y^2 +
        Y5^2*ab*ac*ad*b5*ba^2*x^2 - 2*Y5^2*ab*ac*ad*b5*ba^2*x*y + Y5^2*ab*ac*ad*b5*ba^2*y^2 -
        a5^2*aa*ab*ac*ad*ba - a5^2*aa*ab*ac*ba*bd*y - a5^2*aa*ab*ad*ba*bc*y -
        a5^2*aa*ab*ba*bc*bd*y^2 - a5^2*aa*ac*ad*ba*bb*y - a5^2*aa*ac*ba*bb*bd*y^2 -
        a5^2*aa*ad*ba*bb*bc*y^2 - a5^2*aa*ba*bb*bc*bd*y^3 - a5^2*ab*ac*ad*ba^2*x -
        a5^2*ab*ac*ba^2*bd*x*y - a5^2*ab*ad*ba^2*bc*x*y - a5^2*ab*ba^2*bc*bd*x*y^2 -
        a5^2*ac*ad*ba^2*bb*x*y - a5^2*ac*ba^2*bb*bd*x*y^2 - a5^2*ad*ba^2*bb*bc*x*y^2 -
        a5^2*ba^2*bb*bc*bd*x*y^3 + a5*aa^2*ab*ac*ad*b5 + a5*aa^2*ab*ac*b5*bd*y +
        a5*aa^2*ab*ad*b5*bc*y + a5*aa^2*ab*b5*bc*bd*y^2 + a5*aa^2*ac*ad*b5*bb*y +
        a5*aa^2*ac*b5*bb*bd*y^2 + a5*aa^2*ad*b5*bb*bc*y^2 + a5*aa^2*b5*bb*bc*bd*y^3 -
        a5*ab*ac*ad*b5*ba^2*x^2 - a5*ab*ac*b5*ba^2*bd*x^2*y - a5*ab*ad*b5*ba^2*bc*x^2*y -
        a5*ab*b5*ba^2*bc*bd*x^2*y^2 - a5*ac*ad*b5*ba^2*bb*x^2*y - a5*ac*b5*ba^2*bb*bd*x^2*y^2 -
        a5*ad*b5*ba^2*bb*bc*x^2*y^2 - a5*b5*ba^2*bb*bc*bd*x^2*y^3 + aa^2*ab*ac*ad*b5^2*x +
        aa^2*ab*ac*b5^2*bd*x*y + aa^2*ab*ad*b5^2*bc*x*y + aa^2*ab*b5^2*bc*bd*x*y^2 +
        aa^2*ac*ad*b5^2*bb*x*y + aa^2*ac*b5^2*bb*bd*x*y^2 + aa^2*ad*b5^2*bb*bc*x*y^2 +
        aa^2*b5^2*bb*bc*bd*x*y^3 + aa*ab*ac*ad*b5^2*ba*x^2 + aa*ab*ac*b5^2*ba*bd*x^2*y +
        aa*ab*ad*b5^2*ba*bc*x^2*y + aa*ab*b5^2*ba*bc*bd*x^2*y^2 + aa*ac*ad*b5^2*ba*bb*x^2*y +
        aa*ac*b5^2*ba*bb*bd*x^2*y^2 + aa*ad*b5^2*ba*bb*bc*x^2*y^2 + aa*b5^2*ba*bb*bc*bd*x^2*y^3) *
        hX5 + (-Y5^2*a5*aa*ab*ac*ad*ba - Y5^2*a5*aa*ab*ac*ba*bd*x - Y5^2*a5*aa*ab*ad*ba*bc*x -
        Y5^2*a5*aa*ab*ba*bc*bd*x^2 - Y5^2*a5*aa*ac*ad*ba*bb*x - Y5^2*a5*aa*ac*ba*bb*bd*x^2 -
        Y5^2*a5*aa*ad*ba*bb*bc*x^2 - Y5^2*a5*aa*ba*bb*bc*bd*x^3 - Y5^2*a5*ab*ac*ad*ba^2*y -
        Y5^2*a5*ab*ac*ba^2*bd*x*y - Y5^2*a5*ab*ad*ba^2*bc*x*y - Y5^2*a5*ab*ba^2*bc*bd*x^2*y -
        Y5^2*a5*ac*ad*ba^2*bb*x*y - Y5^2*a5*ac*ba^2*bb*bd*x^2*y - Y5^2*a5*ad*ba^2*bb*bc*x^2*y -
        Y5^2*a5*ba^2*bb*bc*bd*x^3*y + Y5^2*aa^2*ab*ac*ad*b5 + Y5^2*aa^2*ab*ac*b5*bd*x +
        Y5^2*aa^2*ab*ad*b5*bc*x + Y5^2*aa^2*ab*b5*bc*bd*x^2 + Y5^2*aa^2*ac*ad*b5*bb*x +
        Y5^2*aa^2*ac*b5*bb*bd*x^2 + Y5^2*aa^2*ad*b5*bb*bc*x^2 + Y5^2*aa^2*b5*bb*bc*bd*x^3 +
        Y5^2*aa*ab*ac*ad*b5*ba*y + Y5^2*aa*ab*ac*b5*ba*bd*x*y + Y5^2*aa*ab*ad*b5*ba*bc*x*y +
        Y5^2*aa*ab*b5*ba*bc*bd*x^2*y + Y5^2*aa*ac*ad*b5*ba*bb*x*y + Y5^2*aa*ac*b5*ba*bb*bd*x^2*y +
        Y5^2*aa*ad*b5*ba*bb*bc*x^2*y + Y5^2*aa*b5*ba*bb*bc*bd*x^3*y - a5^2*aa^2*bb*bc*bd*x^2 +
        2*a5^2*aa^2*bb*bc*bd*x*y - a5^2*aa^2*bb*bc*bd*y^2 + a5^2*aa*ab*ac*ad*ba +
        a5^2*aa*ab*ac*ba*bd*y + a5^2*aa*ab*ad*ba*bc*y + a5^2*aa*ab*ba*bc*bd*y^2 +
        a5^2*aa*ac*ad*ba*bb*y + a5^2*aa*ac*ba*bb*bd*y^2 + a5^2*aa*ad*ba*bb*bc*y^2 -
        a5^2*aa*ba*bb*bc*bd*x^3 + a5^2*aa*ba*bb*bc*bd*x^2*y + a5^2*aa*ba*bb*bc*bd*x*y^2 +
        a5^2*ab*ac*ad*ba^2*x + a5^2*ab*ac*ba^2*bd*x*y + a5^2*ab*ad*ba^2*bc*x*y +
        a5^2*ab*ba^2*bc*bd*x*y^2 + a5^2*ac*ad*ba^2*bb*x*y + a5^2*ac*ba^2*bb*bd*x*y^2 +
        a5^2*ad*ba^2*bb*bc*x*y^2 - a5^2*ba^2*bb*bc*bd*x^3*y + 2*a5^2*ba^2*bb*bc*bd*x^2*y^2 -
        a5*aa^2*ab*ac*ad*b5 - a5*aa^2*ab*ac*b5*bd*y - a5*aa^2*ab*ad*b5*bc*y +
        a5*aa^2*ab*b5*bc*bd*x^2 - 2*a5*aa^2*ab*b5*bc*bd*x*y - a5*aa^2*ac*ad*b5*bb*y +
        a5*aa^2*ac*b5*bb*bd*x^2 - 2*a5*aa^2*ac*b5*bb*bd*x*y + a5*aa^2*ad*b5*bb*bc*x^2 -
        2*a5*aa^2*ad*b5*bb*bc*x*y + a5*aa^2*b5*bb*bc*bd*x^2*y - 2*a5*aa^2*b5*bb*bc*bd*x*y^2 +
        a5*aa*ab*ac*ad*b5*ba*x - a5*aa*ab*ac*ad*b5*ba*y + a5*aa*ab*ac*b5*ba*bd*x*y -
        a5*aa*ab*ac*b5*ba*bd*y^2 + a5*aa*ab*ad*b5*ba*bc*x*y - a5*aa*ab*ad*b5*ba*bc*y^2 +
        a5*aa*ab*b5*ba*bc*bd*x^3 - a5*aa*ab*b5*ba*bc*bd*x^2*y + a5*aa*ac*ad*b5*ba*bb*x*y -
        a5*aa*ac*ad*b5*ba*bb*y^2 + a5*aa*ac*b5*ba*bb*bd*x^3 - a5*aa*ac*b5*ba*bb*bd*x^2*y +
        a5*aa*ad*b5*ba*bb*bc*x^3 - a5*aa*ad*b5*ba*bb*bc*x^2*y + a5*aa*b5*ba*bb*bc*bd*x^3*y -
        a5*aa*b5*ba*bb*bc*bd*x^2*y^2 + 2*a5*ab*ac*ad*b5*ba^2*x^2 - a5*ab*ac*ad*b5*ba^2*x*y +
        2*a5*ab*ac*b5*ba^2*bd*x^2*y - a5*ab*ac*b5*ba^2*bd*x*y^2 + 2*a5*ab*ad*b5*ba^2*bc*x^2*y -
        a5*ab*ad*b5*ba^2*bc*x*y^2 + a5*ab*b5*ba^2*bc*bd*x^3*y + 2*a5*ac*ad*b5*ba^2*bb*x^2*y -
        a5*ac*ad*b5*ba^2*bb*x*y^2 + a5*ac*b5*ba^2*bb*bd*x^3*y + a5*ad*b5*ba^2*bb*bc*x^3*y +
        a5*b5*ba^2*bb*bc*bd*x^3*y^2 - 2*aa^2*ab*ac*ad*b5^2*x + aa^2*ab*ac*ad*b5^2*y -
        aa^2*ab*ac*b5^2*bd*x^2 - aa^2*ab*ad*b5^2*bc*x^2 - aa^2*ab*b5^2*bc*bd*x^2*y -
        aa^2*ac*ad*b5^2*bb*x^2 - aa^2*ac*b5^2*bb*bd*x^2*y - aa^2*ad*b5^2*bb*bc*x^2*y -
        aa^2*b5^2*bb*bc*bd*x^2*y^2 - aa*ab*ac*ad*b5^2*ba*x^2 - aa*ab*ac*ad*b5^2*ba*x*y +
        aa*ab*ac*ad*b5^2*ba*y^2 - aa*ab*ac*b5^2*ba*bd*x^3 - aa*ab*ad*b5^2*ba*bc*x^3 -
        aa*ab*b5^2*ba*bc*bd*x^3*y - aa*ac*ad*b5^2*ba*bb*x^3 - aa*ac*b5^2*ba*bb*bd*x^3*y -
        aa*ad*b5^2*ba*bb*bc*x^3*y - aa*b5^2*ba*bb*bc*bd*x^3*y^2 + ab*ac*ad*b5^2*ba^2*x^3 -
        2*ab*ac*ad*b5^2*ba^2*x^2*y + ab*ac*ad*b5^2*ba^2*x*y^2) * hY5
  have hM : Xa ^ 2 * Ya ^ 2 * (x - y) ^ 2 * (aa * b5 - a5 * ba) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hXa0) (pow_ne_zero 2 hYa0))
        (pow_ne_zero 2 hxy)) h5
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_right hM
  have h5' : aa * b5 - ba * a5 ≠ 0 := by rwa [mul_comm ba a5]
  rw [← hN]
  field_simp
  ring

/-- DLMF 19.29.9: `S_{α5}² - Q_{α5}² = d_{β5} d_{γ5} d_{δ5} / d_{α5}`, for `x ≠ y`,
`X_α, Y_α ≠ 0` and `d_{α5} ≠ 0`. -/
@[dlmf 19.29.E9]
theorem SymmetricReduction.pairSFive_sq_sub_pairQFiveSq (a b : Fin 5 → ℂ) {x y : ℝ} (hxy : x ≠ y)
    (α β γ δ : Fin 5)
    (hX : linearRoot a b x α ≠ 0) (hY : linearRoot a b y α ≠ 0)
    (h5 : factorDet a b α 4 ≠ 0) :
    pairSFive a b x y α β γ δ ^ 2 - pairQFiveSq a b x y α β γ δ =
      factorDet a b β 4 * factorDet a b γ 4 * factorDet a b δ 4 / factorDet a b α 4 := by
  have hd : (x : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
  have H := SymmetricReduction.five_factor_identity (linearRoot a b x α) (linearRoot a b x β)
      (linearRoot a b x γ)
    (linearRoot a b x δ) (linearRoot a b x 4) (linearRoot a b y α) (linearRoot a b y β)
    (linearRoot a b y γ) (linearRoot a b y δ) (linearRoot a b y 4) (a α) (a β) (a γ) (a δ) (a 4)
    (b α) (b β) (b γ) (b δ) (b 4) x y hd hX hY h5
    (linearRoot_sq a b x α) (linearRoot_sq a b y α) (linearRoot_sq a b x β)
    (linearRoot_sq a b y β) (linearRoot_sq a b x γ) (linearRoot_sq a b y γ)
    (linearRoot_sq a b x δ) (linearRoot_sq a b y δ) (linearRoot_sq a b x 4)
    (linearRoot_sq a b y 4)
  simp only [pairSFive, pairQFiveSq, pairUFiveSq, pairU, factorDet]
  exact H

/-- DLMF 19.29.4 for **real** coefficients with the four linear factors positive on `[y, x]`:
`∫_y^x dt / s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)`. This is Carlson's (9.8-12),
`Carlson.integral_quartic_eq_carlsonRF` of `lean-codes`, transported to DLMF's notation. The usual
cubic specialization sets one of the four factors to one. -/
@[dlmf 19.29.E4 "restricted to positive real factors on the integration interval"]
theorem SymmetricReduction.integral_inv_s_of_pos {a b : Fin 5 → ℝ} {x y : ℝ} (hxy : y < x)
    (hpos : ∀ α : Fin 5, α ≠ 4 → ∀ t ∈ Icc y x, 0 < a α + b α * t) :
    ∫ t in Ioo y x, (quarticProduct (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) t)⁻¹ =
      2 * symmetricEllipticRF (pairU (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) x y 0 1 2 3 ^ 2)
        (pairU (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) x y 0 2 1 3 ^ 2)
        (pairU (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) x y 1 2 0 3 ^ 2) := by
  have hp : ∀ i : Fin 5, i ≠ 4 → ∀ t ∈ Icc y x, 0 < a i + b i * t := hpos
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have H := Carlson.integral_quartic_eq_carlsonRF (a := a 0) (α := b 0) (b := a 1) (β := b 1)
    (c := a 2) (γ := b 2) (d := a 3) (δ := b 3) hxy
    (fun t ht => ⟨h0 t ht, h1 t ht, h2 t ht, h3 t ht⟩)
  have hroot : ∀ (i : Fin 5) (t : ℝ), 0 ≤ a i + b i * t →
      linearRoot (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) t i = ((√(a i + b i * t) : ℝ) : ℂ) := by
    intro i t ht
    simp only [linearRoot]
    rw [show (a i : ℂ) + (b i : ℂ) * (t : ℂ) = ((a i + b i * t : ℝ) : ℂ) by push_cast; ring]
    exact Carlson.ofReal_cpow_half ht
  have hx : x ∈ Icc y x := ⟨hxy.le, le_rfl⟩
  have hy : y ∈ Icc y x := ⟨le_rfl, hxy.le⟩
  -- the integrand
  have hint : ∀ t ∈ Ioo y x, (quarticProduct (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) t)⁻¹ =
      ((((a 0 + b 0 * t) * (a 1 + b 1 * t) * (a 2 + b 2 * t) * (a 3 + b 3 * t)) ^
        (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    intro t ht
    have ht' : t ∈ Icc y x := Ioo_subset_Icc_self ht
    have q0 := h0 t ht'; have q1 := h1 t ht'; have q2 := h2 t ht'; have q3 := h3 t ht'
    simp only [quarticProduct]
    rw [hroot 0 t q0.le, hroot 1 t q1.le, hroot 2 t q2.le, hroot 3 t q3.le,
      show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul q0.le]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hint, integral_complex_ofReal, H]
  -- the arguments of `R_F`
  have hU : ∀ (i j k l : Fin 5), 0 < a i + b i * x → 0 < a j + b j * x → 0 < a k + b k * y →
      0 < a l + b l * y → 0 < a i + b i * y → 0 < a j + b j * y → 0 < a k + b k * x →
      0 < a l + b l * x →
      pairU (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) x y i j k l =
        (((√((a i + b i * x) * (a j + b j * x) * (a k + b k * y) * (a l + b l * y)) +
          √((a i + b i * y) * (a j + b j * y) * (a k + b k * x) * (a l + b l * x))) / (x - y) :
            ℝ) : ℂ) := by
    intro i j k l p1 p2 p3 p4 q1 q2 q3 q4
    simp only [pairU]
    rw [hroot i x p1.le, hroot j x p2.le, hroot k y p3.le, hroot l y p4.le, hroot i y q1.le,
      hroot j y q2.le, hroot k x q3.le, hroot l x q4.le,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul p1.le,
      Real.sqrt_mul (by positivity) (a l + b l * x), Real.sqrt_mul (by positivity),
      Real.sqrt_mul q1.le]
    push_cast; ring
  have hpos' : ∀ (i j k l : Fin 5), 0 < a i + b i * x → 0 < a j + b j * x →
      0 < a k + b k * y → 0 < a l + b l * y →
      0 < ((√((a i + b i * x) * (a j + b j * x) * (a k + b k * y) * (a l + b l * y)) +
          √((a i + b i * y) * (a j + b j * y) * (a k + b k * x) * (a l + b l * x))) / (x - y)) := by
    intro i j k l p1 p2 p3 p4
    have : 0 < x - y := sub_pos.mpr hxy
    have : 0 < √((a i + b i * x) * (a j + b j * x) * (a k + b k * y) * (a l + b l * y)) :=
      Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [hU 0 1 2 3 (h0 x hx) (h1 x hx) (h2 y hy) (h3 y hy) (h0 y hy) (h1 y hy) (h2 x hx) (h3 x hx),
    hU 0 2 1 3 (h0 x hx) (h2 x hx) (h1 y hy) (h3 y hy) (h0 y hy) (h2 y hy) (h1 x hx) (h3 x hx),
    hU 1 2 0 3 (h1 x hx) (h2 x hx) (h0 y hy) (h3 y hy) (h1 y hy) (h2 y hy) (h0 x hx) (h3 x hx)]
  have e1 := hpos' 0 1 2 3 (h0 x hx) (h1 x hx) (h2 y hy) (h3 y hy)
  have e2 := hpos' 0 2 1 3 (h0 x hx) (h2 x hx) (h1 y hy) (h3 y hy)
  have e3 := hpos' 1 2 0 3 (h1 x hx) (h2 x hx) (h0 y hy) (h3 y hy)
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_pow,
    symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr (by positivity))
      (ofReal_mem_slitPlane.mpr (by positivity)) (ofReal_mem_slitPlane.mpr (by positivity))]
  congr 3 <;> ring_nf

/-! ### Reduction theorems (19.29.4), (19.29.6)–(19.29.8) -/

/-- If `a + bt > 0` for all `t ≥ y`, then `b ≥ 0`. -/
private lemma nonneg_of_forall_pos_add_mul {a b y : ℝ} (hpos : ∀ t ∈ Ici y, 0 < a + b * t) :
    0 ≤ b := by
  by_contra! h
  let t := max y (-a / b)
  have ht := hpos t (le_max_left _ _)
  have hle := mul_le_mul_of_nonpos_left (le_max_right y (-a / b)) h.le
  have heq : b * (-a / b) = -a := by field_simp [h.ne]
  linarith

/-- On the ray `[y, ∞)` where `a_i + b_i t > 0`, the complex square root `linearRoot` is the
real square root. -/
private lemma linearRoot_ofReal_eq {a b : Fin 5 → ℝ} {y : ℝ}
    (hpos : ∀ j : Fin 5, j ≠ 4 → ∀ t ∈ Ici y, 0 < a j + b j * t) {i : Fin 5} (hi : i ≠ 4)
    {t : ℝ} (ht : y ≤ t) :
    linearRoot (fun j => (a j : ℂ)) (fun j => (b j : ℂ)) t i = (√(a i + b i * t) : ℂ) := by
  simpa only [linearRoot, ofReal_add, ofReal_mul] using
    Carlson.ofReal_cpow_half (hpos i hi t ht).le

/-- The limit values `√b_i √b_j √(a_k + b_k y) √(a_l + b_l y) +
√(a_i + b_i y) √(a_j + b_j y) √b_k √b_l` of the quartic reduction are positive when the
`d_{αβ}` are nonzero and `{i, j}` is disjoint from `{k, l}`. -/
private lemma pairBound_pos {a b : Fin 5 → ℝ} {y : ℝ}
    (hd : ∀ i j : Fin 5, i ≠ j → i ≠ 4 → j ≠ 4 → a i * b j - a j * b i ≠ 0)
    (hpos : ∀ j : Fin 5, j ≠ 4 → ∀ t ∈ Ici y, 0 < a j + b j * t) {i j k l : Fin 5}
    (hi : i ≠ 4) (hj : j ≠ 4) (hk : k ≠ 4) (hl : l ≠ 4)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    0 < √(b i) * √(b j) * √(a k + b k * y) * √(a l + b l * y) +
      √(a i + b i * y) * √(a j + b j * y) * √(b k) * √(b l) := by
  have hb (j : Fin 5) (hj : j ≠ 4) : 0 ≤ b j := nonneg_of_forall_pos_add_mul (hpos j hj)
  set lower : Fin 5 → ℝ := fun i => √(a i + b i * y)
  have hi' : 0 < lower i := Real.sqrt_pos.2 (hpos i hi y le_rfl)
  have hj' : 0 < lower j := Real.sqrt_pos.2 (hpos j hj y le_rfl)
  have hk' : 0 < lower k := Real.sqrt_pos.2 (hpos k hk y le_rfl)
  have hl' : 0 < lower l := Real.sqrt_pos.2 (hpos l hl y le_rfl)
  by_contra! h
  have hleft : √(b i) * √(b j) * lower k * lower l ≤ 0 :=
    le_of_add_le_of_nonneg_left h (by positivity)
  have hright : lower i * lower j * √(b k) * √(b l) ≤ 0 :=
    le_of_add_le_of_nonneg_right h (by positivity)
  have hleft' : √(b i) * √(b j) * lower k * lower l = 0 :=
    le_antisymm hleft (by positivity)
  have hright' : lower i * lower j * √(b k) * √(b l) = 0 :=
    le_antisymm hright (by positivity)
  simp only [mul_eq_zero, hk'.ne', hl'.ne', or_false, Real.sqrt_eq_zero (hb i hi),
    Real.sqrt_eq_zero (hb j hj)] at hleft'
  simp only [mul_eq_zero, hi'.ne', hj'.ne', false_or, Real.sqrt_eq_zero (hb k hk),
    Real.sqrt_eq_zero (hb l hl)] at hright'
  rcases hleft' with he | he <;> rcases hright' with hf | hf
  · exact hd i k hik hi hk (by rw [he, hf]; ring)
  · exact hd i l hil hi hl (by rw [he, hf]; ring)
  · exact hd j k hjk hj hk (by rw [he, hf]; ring)
  · exact hd j l hjl hj hl (by rw [he, hf]; ring)

/-- `√((a + bx)/(x - y)) → √b` as `x → ∞`. -/
private lemma tendsto_sqrt_add_mul_div_sub (a b y : ℝ) :
    Tendsto (fun x : ℝ => √((a + b * x) / (x - y))) atTop (𝓝 (√b)) := by
  have htop : Tendsto (fun x : ℝ => x - y) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-y) tendsto_id
  have h := (tendsto_const_nhds (x := b)).add ((tendsto_inv_atTop_zero.comp htop).const_mul
    (a + b * y))
  simp only [mul_zero, add_zero] at h
  refine (Real.continuous_sqrt.tendsto _).comp (h.congr' ?_)
  filter_upwards [eventually_gt_atTop y] with x hx
  dsimp only [Function.comp_apply]
  field_simp [sub_ne_zero.2 hx.ne']; ring

/-- On a ray where all four linear factors are positive, `1/s(t)` is integrable on every
`(y, x]`. -/
private lemma integrableOn_inv_quarticProduct_Ioc {a b : Fin 5 → ℝ} {y : ℝ}
    (hpos : ∀ j : Fin 5, j ≠ 4 → ∀ t ∈ Ici y, 0 < a j + b j * t) (x : ℝ) :
    IntegrableOn (fun t => (quarticProduct (fun j => a j) (fun j => b j) t)⁻¹) (Ioc y x) := by
  have h0 : (0 : Fin 5) ≠ 4 := by decide
  have h1 : (1 : Fin 5) ≠ 4 := by decide
  have h2 : (2 : Fin 5) ≠ 4 := by decide
  have h3 : (3 : Fin 5) ≠ 4 := by decide
  let f (t : ℝ) := (quarticProduct (fun j => a j) (fun j => b j) t)⁻¹
  let root (i : Fin 5) (t : ℝ) := √(a i + b i * t)
  have hroot (i : Fin 5) (hi : i ≠ 4) {t : ℝ} (ht : y ≤ t) :
      linearRoot (fun j => (a j : ℂ)) (fun j => (b j : ℂ)) t i = (root i t : ℂ) :=
    linearRoot_ofReal_eq hpos hi ht
  by_cases hx : y ≤ x
  · have hs (i : Fin 5) (hi : i ≠ 4) :
        ContinuousOn (fun t : ℝ => linearRoot (fun j => a j) (fun j => b j) t i) (Icc y x) :=
      ((continuous_ofReal.comp (by fun_prop : Continuous (root i))).continuousOn
        (s := Icc y x)).congr (fun t ht => hroot i hi ht.1)
    have hnz (i : Fin 5) (hi : i ≠ 4) {t : ℝ} (ht : t ∈ Icc y x) :
        linearRoot (fun j => a j) (fun j => b j) t i ≠ 0 := by
      rw [hroot i hi ht.1, ofReal_ne_zero]
      exact (Real.sqrt_pos.2 (hpos i hi t ht.1)).ne'
    refine ((?_ : ContinuousOn f (Icc y x)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
    dsimp only [f, quarticProduct]
    refine ((((hs 0 h0).mul (hs 1 h1)).mul (hs 2 h2)).mul (hs 3 h3)).inv₀ fun t ht => ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hnz 0 h0 ht) (hnz 1 h1 ht)) (hnz 2 h2 ht))
      (hnz 3 h3 ht)
  · rw [Ioc_eq_empty (fun h => hx h.le)]
    exact integrableOn_empty

/-- The finite positive-real quartic reduction converges to its half-line form, with
the two square roots at the moving endpoint of each summand divided by `√(x-y)`. -/
private lemma integral_inv_s_Ioi_of_pos {a b : Fin 5 → ℝ} {y : ℝ}
    (hd : ∀ i j : Fin 5, i ≠ j → i ≠ 4 → j ≠ 4 → a i * b j - a j * b i ≠ 0)
    (hpos : ∀ j : Fin 5, j ≠ 4 → ∀ t ∈ Ici y, 0 < a j + b j * t) :
    ∫ t in Ioi y, (quarticProduct (fun j => a j) (fun j => b j) t)⁻¹ =
      2 * symmetricEllipticRF (pairUAtTop (fun j => a j) (fun j => b j) y 0 1 2 3 ^ 2)
        (pairUAtTop (fun j => a j) (fun j => b j) y 0 2 1 3 ^ 2)
        (pairUAtTop (fun j => a j) (fun j => b j) y 1 2 0 3 ^ 2) := by
  let root (i : Fin 5) (t : ℝ) := √(a i + b i * t)
  let lower (i : Fin 5) := root i y
  let pair (x : ℝ) (i j k l : Fin 5) :=
    (root i x * root j x * lower k * lower l + lower i * lower j * root k x * root l x) / (x - y)
  let bound (i j k l : Fin 5) :=
    √(b i) * √(b j) * lower k * lower l + lower i * lower j * √(b k) * √(b l)
  have hb (j : Fin 5) (hj : j ≠ 4) : 0 ≤ b j := nonneg_of_forall_pos_add_mul (hpos j hj)
  have hroot (i : Fin 5) (hi : i ≠ 4) {t : ℝ} (ht : y ≤ t) :
      linearRoot (fun j => (a j : ℂ)) (fun j => (b j : ℂ)) t i = (root i t : ℂ) :=
    linearRoot_ofReal_eq hpos hi ht
  have hpair (i j k l : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hk : k ≠ 4) (hl : l ≠ 4)
      {x : ℝ} (hx : y ≤ x) :
      pairU (fun j => a j) (fun j => b j) x y i j k l = (pair x i j k l : ℂ) := by
    simp only [pairU, pair, lower, hroot i hi hx, hroot j hj hx, hroot k hk hx, hroot l hl hx,
      hroot i hi le_rfl, hroot j hj le_rfl, hroot k hk le_rfl, hroot l hl le_rfl,
      ofReal_div, ofReal_add, ofReal_mul, ofReal_sub]
  have hbound (i j k l : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hk : k ≠ 4) (hl : l ≠ 4) :
      pairUAtTop (fun j => a j) (fun j => b j) y i j k l = (bound i j k l : ℂ) := by
    simp only [pairUAtTop, bound, lower, hroot i hi le_rfl, hroot j hj le_rfl,
      hroot k hk le_rfl, hroot l hl le_rfl,
      Carlson.ofReal_cpow_half (hb i hi), Carlson.ofReal_cpow_half (hb j hj),
      Carlson.ofReal_cpow_half (hb k hk), Carlson.ofReal_cpow_half (hb l hl),
      ofReal_add, ofReal_mul]
  have hpairPos (i j k l : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hk : k ≠ 4) (hl : l ≠ 4)
      {x : ℝ} (hx : y < x) : 0 < pair x i j k l := by
    dsimp only [pair, lower, root]
    have := Real.sqrt_pos.2 (hpos i hi x hx.le)
    have := Real.sqrt_pos.2 (hpos j hj x hx.le)
    have := Real.sqrt_pos.2 (hpos k hk y le_rfl)
    have := Real.sqrt_pos.2 (hpos l hl y le_rfl)
    have := sub_pos.2 hx
    positivity
  have hnormalized (i : Fin 5) := tendsto_sqrt_add_mul_div_sub (a i) (b i) y
  have hpairLimit (i j k l : Fin 5) :
      Tendsto (fun x : ℝ => pair x i j k l) atTop (𝓝 (bound i j k l)) := by
    have h1 := (((hnormalized i).mul (hnormalized j)).mul_const (lower k)).mul_const (lower l)
    have h2 := (((tendsto_const_nhds (x := lower i * lower j)).mul
      (hnormalized k)).mul (hnormalized l))
    refine (h1.add h2).congr' ?_
    filter_upwards [eventually_gt_atTop y] with x hx
    have hxy := sub_pos.2 hx
    dsimp only [pair, root]
    simp only [Real.sqrt_div' _ hxy.le]
    conv_rhs => rw [div_eq_mul_inv, ← Real.sq_sqrt hxy.le, ← inv_pow]
    simp only [div_eq_mul_inv]
    ring
  have h0 : (0 : Fin 5) ≠ 4 := by decide
  have h1 : (1 : Fin 5) ≠ 4 := by decide
  have h2 : (2 : Fin 5) ≠ 4 := by decide
  have h3 : (3 : Fin 5) ≠ 4 := by decide
  have hlimit := (tendsto_symmetricEllipticRF_ofReal_of_pos
    ((hpairLimit 0 1 2 3).pow 2) ((hpairLimit 0 2 1 3).pow 2) ((hpairLimit 1 2 0 3).pow 2)
    (by
      filter_upwards [eventually_gt_atTop y] with x hx
      exact ⟨pow_pos (hpairPos 0 1 2 3 h0 h1 h2 h3 hx) _,
        pow_pos (hpairPos 0 2 1 3 h0 h2 h1 h3 hx) _, pow_pos (hpairPos 1 2 0 3 h1 h2 h0 h3 hx) _⟩)
    (sq_nonneg _) (pow_pos (pairBound_pos hd hpos h0 h2 h1 h3 (by decide) (by decide) (by decide)
      (by decide)) _)
    (pow_pos (pairBound_pos hd hpos h1 h2 h0 h3 (by decide) (by decide) (by decide)
      (by decide)) _)
    ).const_mul 2
  let f (t : ℝ) := (quarticProduct (fun j => a j) (fun j => b j) t)⁻¹
  have hf (x : ℝ) : IntegrableOn f (Ioc y x) := integrableOn_inv_quarticProduct_Ioc hpos x
  have hF : Tendsto (fun x : ℝ => ∫ t in y..x, f t) atTop
      (𝓝 (2 * symmetricEllipticRF (pairUAtTop (fun j => a j) (fun j => b j) y 0 1 2 3 ^ 2)
        (pairUAtTop (fun j => a j) (fun j => b j) y 0 2 1 3 ^ 2)
        (pairUAtTop (fun j => a j) (fun j => b j) y 1 2 0 3 ^ 2))) := by
    rw [hbound 0 1 2 3 h0 h1 h2 h3, hbound 0 2 1 3 h0 h2 h1 h3, hbound 1 2 0 3 h1 h2 h0 h3,
      ← ofReal_pow, ← ofReal_pow, ← ofReal_pow]
    refine hlimit.congr' ?_
    filter_upwards [eventually_gt_atTop y] with x hx
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
    simp only [f]
    rw [SymmetricReduction.integral_inv_s_of_pos hx (fun j hj t ht => hpos j hj t ht.1),
      hpair 0 1 2 3 h0 h1 h2 h3 hx.le, hpair 0 2 1 3 h0 h2 h1 h3 hx.le,
      hpair 1 2 0 3 h1 h2 h0 h3 hx.le, ← ofReal_pow, ← ofReal_pow, ← ofReal_pow]
  have hn := (continuous_re.tendsto _).comp hF
  have hinc : IntegrableOn f (Ioi y) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ y hf tendsto_id
    refine hn.congr' ?_
    filter_upwards [eventually_gt_atTop y] with x hx
    simp only [Function.comp_apply, intervalIntegral.integral_of_le hx.le]
    have hre : (∫ t in Ioc y x, f t).re = ∫ t in Ioc y x, (f t).re :=
      (integral_re (hf x)).symm
    rw [hre]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [f, quarticProduct, hroot 0 h0 ht.1.le, hroot 1 h1 ht.1.le, hroot 2 h2 ht.1.le,
      hroot 3 h3 ht.1.le, ← ofReal_mul, ← ofReal_inv, ofReal_re]
    rw [Complex.norm_of_nonneg]
    dsimp only [root]
    positivity
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi y hinc tendsto_id) hF

/-- DLMF 19.29.6 with (19.29.4), case `x = ∞`:
`∫_y^∞ dt / s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)` with `U_{αβ}` from (19.29.6)
(`pairUAtTop`); the `d_{αβ}` are nonzero and each ray `a_α + b_α [y, ∞)` lies on
the positive real axis. -/
@[dlmf 19.29.E6 "restricted to positive real factors on the integration ray"]
theorem SymmetricReduction.integral_inv_s_Ioi {a b : Fin 5 → ℂ} {y : ℝ}
    (hd : ∀ α β : Fin 5, α ≠ β → α ≠ 4 → β ≠ 4 → factorDet a b α β ≠ 0)
    (hpos : ∀ α : Fin 5, α ≠ 4 → ∀ t ∈ Ici y,
      0 < (a α + b α * t).re ∧ (a α + b α * t).im = 0) :
    ∫ t in Ioi y, (quarticProduct a b t)⁻¹ =
      2 * symmetricEllipticRF (pairUAtTop a b y 0 1 2 3 ^ 2) (pairUAtTop a b y 0 2 1 3 ^ 2)
        (pairUAtTop a b y 1 2 0 3 ^ 2) := by
  have him (j : Fin 5) (hj : j ≠ 4) : (a j).im = 0 ∧ (b j).im = 0 := by
    have hzero := (hpos j hj y le_rfl).2
    have hone := (hpos j hj (y + 1) (le_add_of_nonneg_right zero_le_one)).2
    simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at hzero hone
    have hbi : (b j).im = 0 := by linarith
    exact ⟨by simpa only [hbi, zero_mul, add_zero] using hzero, hbi⟩
  have ha (j : Fin 5) (hj : j ≠ 4) : ((a j).re : ℂ) = a j := by
    simpa only [(him j hj).1, ofReal_zero, zero_mul, add_zero] using re_add_im (a j)
  have hb (j : Fin 5) (hj : j ≠ 4) : ((b j).re : ℂ) = b j := by
    simpa only [(him j hj).2, ofReal_zero, zero_mul, add_zero] using re_add_im (b j)
  have hdet (i j : Fin 5) (hij : i ≠ j) (hi : i ≠ 4) (hj : j ≠ 4) :
      (a i).re * (b j).re - (a j).re * (b i).re ≠ 0 := by
    intro h
    apply hd i j hij hi hj
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    simpa only [factorDet, ofReal_sub, ofReal_mul, ofReal_zero, ha i hi, ha j hj, hb i hi, hb j hj]
      using h'
  have hreal (j : Fin 5) (hj : j ≠ 4) (t : ℝ) (ht : t ∈ Ici y) :
      0 < (a j).re + (b j).re * t := by
    simpa only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using (hpos j hj t ht).1
  have h0 : (0 : Fin 5) ≠ 4 := by decide
  have h1 : (1 : Fin 5) ≠ 4 := by decide
  have h2 : (2 : Fin 5) ≠ 4 := by decide
  have h3 : (3 : Fin 5) ≠ 4 := by decide
  simpa only [quarticProduct, linearRoot, pairUAtTop,
    ha 0 h0, ha 1 h1, ha 2 h2, ha 3 h3, hb 0 h0, hb 1 h1, hb 2 h2, hb 3 h3] using
      integral_inv_s_Ioi_of_pos hdet hreal

/-- DLMF 19.29.6 with (19.29.4), case `y = -∞`:
`∫_{-∞}^x dt / s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)` with `U_{αβ}` from (19.29.6)
(`pairUAtBot`); the `d_{αβ}` are nonzero and each ray `a_α + b_α (-∞, x]` lies on
the positive real axis. -/
@[dlmf 19.29.E6 "restricted to positive real factors on the integration ray"]
theorem SymmetricReduction.integral_inv_s_Iio {a b : Fin 5 → ℂ} {x : ℝ}
    (hd : ∀ α β : Fin 5, α ≠ β → α ≠ 4 → β ≠ 4 → factorDet a b α β ≠ 0)
    (hpos : ∀ α : Fin 5, α ≠ 4 → ∀ t ∈ Iic x,
      0 < (a α + b α * t).re ∧ (a α + b α * t).im = 0) :
    ∫ t in Iio x, (quarticProduct a b t)⁻¹ =
      2 * symmetricEllipticRF (pairUAtBot a b x 0 1 2 3 ^ 2) (pairUAtBot a b x 0 2 1 3 ^ 2)
        (pairUAtBot a b x 1 2 0 3 ^ 2) := by
  let b' (j : Fin 5) := -b j
  have hdet (i j : Fin 5) (hij : i ≠ j) (hi : i ≠ 4) (hj : j ≠ 4) :
      factorDet a b' i j ≠ 0 := by
    have he : factorDet a b' i j = -factorDet a b i j := by
      simp only [factorDet, b']
      ring
    rw [he, neg_ne_zero]
    exact hd i j hij hi hj
  have hf (t : ℝ) (i : Fin 5) : a i + b' i * (t : ℂ) = a i + b i * ((-t : ℝ) : ℂ) := by
    simp only [b', ofReal_neg, mul_neg, neg_mul]
  have hpos' (i : Fin 5) (hi : i ≠ 4) (t : ℝ) (ht : t ∈ Ici (-x)) :
      0 < (a i + b' i * (t : ℂ)).re ∧ (a i + b' i * (t : ℂ)).im = 0 := by
    rw [hf]
    exact hpos i hi (-t) (neg_le.mp ht)
  have hroot (t : ℝ) (i : Fin 5) : linearRoot a b' t i = linearRoot a b (-t) i := by
    rw [linearRoot, linearRoot, hf]
  have hpair (i j k l : Fin 5) : pairUAtTop a b' (-x) i j k l = pairUAtBot a b x i j k l := by
    simp only [pairUAtTop, pairUAtBot, hroot, neg_neg, b']
    exact add_comm _ _
  have h := SymmetricReduction.integral_inv_s_Ioi hdet hpos'
  have hsub := integral_comp_neg_Ioi (-x) (fun t => (quarticProduct a b t)⁻¹)
  rw [neg_neg, integral_Iic_eq_integral_Iio] at hsub
  simp only [quarticProduct] at hsub
  simp only [hpair, quarticProduct, hroot] at h
  rwa [hsub] at h

/-- DLMF 19.29.7: for a permutation `α, β, γ, δ` of the four distinct factors
with positive real values on the integration interval,
`∫_y^x (a_α + b_α t)/(a_δ + b_δ t) dt / s(t) =
(2/3) d_{αβ} d_{αγ} R_D(U_{αβ}², U_{αγ}², U_{αδ}²) + 2 X_α Y_α / (X_δ Y_δ U_{αδ})`. -/
@[dlmf 19.29.E7 "restricted to positive real factors"]
theorem SymmetricReduction.integral_ratio_s {a b : Fin 5 → ℂ} {x y : ℝ}
    (hxy : y < x)
    (hd : ∀ α β : Fin 5, α ≠ β → α ≠ 4 → β ≠ 4 → factorDet a b α β ≠ 0)
    (hpos : ∀ j : Fin 5, j ≠ 4 → ∀ t ∈ Icc y x,
      0 < (a j + b j * t).re ∧ (a j + b j * t).im = 0)
    {α β γ δ : Fin 5} (hp : IsReductionIndexPermutation α β γ δ) :
    ∫ t in Ioo y x, (a α + b α * t) / (a δ + b δ * t) * (quarticProduct a b t)⁻¹ =
      2 / 3 * factorDet a b α β * factorDet a b α γ *
          symmetricEllipticRD (pairU a b x y α β γ δ ^ 2) (pairU a b x y α γ β δ ^ 2)
            (pairU a b x y α δ β γ ^ 2) +
        2 * linearRoot a b x α * linearRoot a b y α /
          (linearRoot a b x δ * linearRoot a b y δ * pairU a b x y α δ β γ) := by
  sorry

/-- DLMF 19.29.8: for a permutation `α, β, γ, δ` of the four factors, a fifth factor
`a_5 + b_5 t` (Lean index `4`) with `d_{α5} ≠ 0` and positive real `U_{α5}²` and `S_{α5}`,
`∫_y^x (a_α + b_α t)/(a_5 + b_5 t) dt / s(t) = (2/3) (d_{αβ} d_{αγ} d_{αδ}/d_{α5})
R_J(U_{12}², U_{13}², U_{23}², U_{α5}²) + 2 R_C(S_{α5}², Q_{α5}²)`.
All five factors are positive and real on `[y, x]`. The argument `Q_{α5}²` is positive because it
is a positive multiple of `U_{α5}²`, so the formula uses ordinary integrals. -/
@[dlmf 19.29.E8 "restricted to five positive real factors"]
theorem SymmetricReduction.integral_ratio5_s {a b : Fin 5 → ℂ} {x y : ℝ}
    (hxy : y < x)
    (hd : ∀ α β : Fin 5, α ≠ β → α ≠ 4 → β ≠ 4 → factorDet a b α β ≠ 0)
    (hpos : ∀ j : Fin 5, ∀ t ∈ Icc y x,
      0 < (a j + b j * t).re ∧ (a j + b j * t).im = 0)
    {α β γ δ : Fin 5} (hp : IsReductionIndexPermutation α β γ δ)
    (hd5 : ∀ ε : Fin 5, ε ≠ 4 → factorDet a b ε 4 ≠ 0)
    (hU5 : 0 < (pairUFiveSq a b x y α β γ δ).re)
    (hS5 : 0 < (pairSFive a b x y α β γ δ).re) :
    ∫ t in Ioo y x, (a α + b α * t) / (a 4 + b 4 * t) * (quarticProduct a b t)⁻¹ =
      2 / 3 * (factorDet a b α β * factorDet a b α γ * factorDet a b α δ / factorDet a b α 4) *
          symmetricEllipticRJ (pairU a b x y 0 1 2 3 ^ 2) (pairU a b x y 0 2 1 3 ^ 2)
            (pairU a b x y 1 2 0 3 ^ 2) (pairUFiveSq a b x y α β γ δ) +
        2 * symmetricEllipticRC (pairSFive a b x y α β γ δ ^ 2) (pairQFiveSq a b x y α β γ δ) := by
  sorry

namespace SymmetricReduction.GradshteynRyzhik

/-- The substitution `t = b - (b - c) sin²θ` used for (19.29.10). -/
def node (b c θ : ℝ) : ℝ := b - (b - c) * Real.sin θ ^ 2

/-- `node b c` is strictly decreasing on `[0, π/2]` when `c < b`. -/
lemma strictAntiOn_node {b c : ℝ} (hcb : c < b) : StrictAntiOn (node b c) (Icc 0 (π / 2)) := by
  intro s hs t ht hst
  have hs' : s ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have ht' : t ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h1 := Real.strictMonoOn_sin hs' ht' hst
  have h0 : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hsq : Real.sin s ^ 2 < Real.sin t ^ 2 := by gcongr
  unfold node
  nlinarith

/-- `node b c` maps `(0, φ)` onto `(u, b)` when `node b c φ = u`, `0 < φ ≤ π/2`. -/
lemma image_node {b c u φ : ℝ} (hcb : c < b) (hφ0 : 0 < φ) (hφ1 : φ ≤ π / 2)
    (hφu : node b c φ = u) : node b c '' Ioo 0 φ = Ioo u b := by
  have h0 : node b c 0 = b := by simp [node]
  have hanti := (strictAntiOn_node hcb).mono (Icc_subset_Icc_right hφ1)
  apply Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hφu.symm.trans_lt (hanti (Ioo_subset_Icc_self hθ) ⟨hφ0.le, le_rfl⟩ hθ.2),
      (hanti ⟨le_rfl, hφ0.le⟩ (Ioo_subset_Icc_self hθ) hθ.1).trans_eq h0⟩
  · have hc : Continuous (node b c) := by unfold node; fun_prop
    have := intermediate_value_Ioo' hφ0.le hc.continuousOn
    rwa [h0, hφu] at this

/-- The substitution `t = b - (b - c) sin²θ` in the integral of (19.29.10). -/
lemma integral_eq_integral_node {a b c u φ : ℝ} (hab : b < a) (hcb : c < b) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) (hφu : node b c φ = u) :
    ∫ t in Ioo u b, √((a - t) / ((b - t) * (t - c) ^ 3)) =
      ∫ θ in Ioo 0 φ, 2 * √((a - b) + (b - c) * Real.sin θ ^ 2) /
        ((b - c) * Real.cos θ ^ 2) := by
  have hder : ∀ θ ∈ Ioo 0 φ, HasDerivWithinAt (node b c)
      (-((b - c) * (2 * Real.sin θ * Real.cos θ))) (Ioo 0 φ) θ := fun θ _ => by
    have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul (b - c)).const_sub b
    convert h.hasDerivWithinAt using 1
    · funext t; simp [node]
    · simp
  rw [← image_node hcb hφ0 hφ1.le hφu, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hder ((strictAntiOn_node hcb).injOn.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right hφ1.le)))]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hA : 0 < a - b + (b - c) * Real.sin θ ^ 2 := by nlinarith
  have hcs := Real.sin_sq_add_cos_sq θ
  have e : (a - node b c θ) / ((b - node b c θ) * (node b c θ - c) ^ 3) =
      (√(a - b + (b - c) * Real.sin θ ^ 2) / ((b - c) ^ 2 * Real.sin θ * Real.cos θ ^ 3)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hA.le, show node b c θ - c = (b - c) * Real.cos θ ^ 2 by
      unfold node; linear_combination -(b - c) * hcs]
    unfold node
    field_simp
    ring
  rw [smul_eq_mul, e, Real.sqrt_sq (by positivity), abs_neg, abs_of_pos (by positivity)]
  field_simp

/-- Integration by parts for (19.29.10): with `H(θ) = tan θ √(A + B sin²θ)`,
`∫₀^φ 2√(A + B sin²θ)/(B cos²θ) dθ = (2/B) H(φ) - 2 ∫₀^φ sin²θ/√(A + B sin²θ) dθ`. -/
lemma integral_sqrt_div_cos_sq {A B φ : ℝ} (hA : 0 < A) (hB : 0 < B) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) :
    ∫ θ in Ioo 0 φ, 2 * √(A + B * Real.sin θ ^ 2) / (B * Real.cos θ ^ 2) =
      2 / B * (Real.sin φ / Real.cos φ * √(A + B * Real.sin φ ^ 2)) -
        2 * ∫ θ in Ioo 0 φ, Real.sin θ ^ 2 / √(A + B * Real.sin θ ^ 2) := by
  have hpos : ∀ θ, 0 < A + B * Real.sin θ ^ 2 := fun θ => by positivity
  have hcos : ∀ θ ∈ Icc 0 φ, Real.cos θ ≠ 0 := fun θ hθ =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hsq : Continuous fun θ => √(A + B * Real.sin θ ^ 2) := by fun_prop
  have hsq0 : ∀ θ, √(A + B * Real.sin θ ^ 2) ≠ 0 := fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne'
  have hc1 : ContinuousOn (fun θ => √(A + B * Real.sin θ ^ 2) / Real.cos θ ^ 2) (Icc 0 φ) :=
    hsq.continuousOn.div (by fun_prop) fun θ hθ => pow_ne_zero 2 (hcos θ hθ)
  have hc2 : Continuous fun θ => Real.sin θ ^ 2 / √(A + B * Real.sin θ ^ 2) :=
    (by fun_prop : Continuous fun θ => Real.sin θ ^ 2).div hsq hsq0
  have hderiv : ∀ θ ∈ Icc 0 φ, HasDerivAt (fun θ => Real.sin θ / Real.cos θ *
      √(A + B * Real.sin θ ^ 2))
      (√(A + B * Real.sin θ ^ 2) / Real.cos θ ^ 2 +
        B * (Real.sin θ ^ 2 / √(A + B * Real.sin θ ^ 2))) θ := by
    intro θ hθ
    have h1 := ((Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cos θ) (hcos θ hθ)).mul
      (((((Real.hasDerivAt_sin θ).pow 2).const_mul B).const_add A).sqrt (hpos θ).ne')
    convert h1 using 1
    have hc := hcos θ hθ
    have := hsq0 θ
    have hcs := Real.sin_sq_add_cos_sq θ
    simp only [Pi.div_apply, Pi.pow_apply]
    field_simp
    rw [Real.sq_sqrt (hpos θ).le]
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    linear_combination -2 * (A + B * Real.sin θ ^ 2) * hcs
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφ0.le
    (HasDerivAt.continuousOn fun θ hθ => hderiv θ hθ)
    (fun θ hθ => hderiv θ (Ioo_subset_Icc_self hθ))
    ((hc1.add (hc2.continuousOn.const_smul B)).intervalIntegrable_of_Icc hφ0.le)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hφ0.le)
    ((hc2.const_mul B).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hF
  simp only [Real.sin_zero, zero_div, zero_mul, sub_zero] at hF
  rw [intervalIntegral.integral_of_le hφ0.le, intervalIntegral.integral_of_le hφ0.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hF
  have e : ∀ θ, 2 * √(A + B * Real.sin θ ^ 2) / (B * Real.cos θ ^ 2) =
      2 / B * (√(A + B * Real.sin θ ^ 2) / Real.cos θ ^ 2) := fun θ => by
    field_simp
  simp only [e]
  rw [integral_const_mul, ← hF]
  field_simp
  ring

/-- The `R_D` of (19.29.10) as a Legendre integral (DLMF 19.25.13 with an imaginary modulus
and homogeneity): with `sin²φ = (b - u)/(b - c)` and `m = (b - c)/(a - b)`,
`R_D((a - b)(u - c), (b - c)(a - u), (a - b)(b - c)) =
((a - b)(b - u))^{-3/2} · 3 ∫₀^φ sin²θ/√(1 + m sin²θ) dθ`. -/
lemma symmetricEllipticRD_eq_integral {a b u c φ : ℝ} (hab : b < a) (hbu : u < b) (huc : c < u)
    (hφ0 : 0 < φ) (hφ1 : φ < π / 2) (hsφ : Real.sin φ ^ 2 = (b - u) / (b - c)) :
    symmetricEllipticRD ((a - b) * (u - c) : ℝ) ((b - c) * (a - u) : ℝ) ((a - b) * (b - c) : ℝ) =
      ((((a - b) * (b - u)) ^ (-3 / 2 : ℝ) * (3 * ∫ θ in (0 : ℝ)..φ,
        Real.sin θ ^ 2 / √(1 + (b - c) / (a - b) * Real.sin θ ^ 2)) : ℝ) : ℂ) := by
  set m := (b - c) / (a - b) with hm
  set μ := (a - b) * (b - u) with hμ
  have hm0 : 0 < m := div_pos (by linarith) (by linarith)
  have hμ0 : 0 < μ := mul_pos (by linarith) (by linarith)
  have hs0 : 0 < Real.sin φ ^ 2 := by rw [hsφ]; exact div_pos (by linarith) (by linarith)
  have hs1 : Real.sin φ ^ 2 < 1 := by
    rw [hsφ, div_lt_one (by linarith)]; linarith
  set k : ℂ := I * (√m : ℂ) with hk
  have hk2 : k ^ 2 = -(m : ℂ) := by
    rw [hk, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hm0.le]; ring
  have L := symmetricEllipticRD_csc_sq_eq_integral hφ0 hφ1.le k
  have hc1 : (0 : ℝ) < 1 / Real.sin φ ^ 2 - 1 := by
    rw [sub_pos, lt_div_iff₀ hs0]; linarith
  have e1 : (((1 / Real.sin φ ^ 2 : ℝ) : ℂ) - 1) = ((1 / Real.sin φ ^ 2 - 1 : ℝ) : ℂ) := by
    push_cast; ring
  have e2 : (((1 / Real.sin φ ^ 2 : ℝ) : ℂ) - k ^ 2) = ((1 / Real.sin φ ^ 2 + m : ℝ) : ℂ) := by
    rw [hk2]; push_cast; ring
  rw [e1, e2] at L
  have hsm := symmetricEllipticRD_smul hμ0 (ofReal_mem_slitPlane.mpr hc1)
    (ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < 1 / Real.sin φ ^ 2 + m))
    (ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < 1 / Real.sin φ ^ 2))
  rw [L] at hsm
  have hb1 : (b - c) ≠ 0 := by linarith
  have hb2 : (b - u) ≠ 0 := by linarith
  have ha1 : (a - b) ≠ 0 := by linarith
  have hcsc : 1 / Real.sin φ ^ 2 = (b - c) / (b - u) := by rw [hsφ]; field_simp
  have f1 : ((a - b) * (u - c) : ℝ) = μ * (1 / Real.sin φ ^ 2 - 1) := by
    rw [hcsc, hμ]; field_simp; ring
  have f2 : ((b - c) * (a - u) : ℝ) = μ * (1 / Real.sin φ ^ 2 + m) := by
    rw [hcsc, hμ, hm]; field_simp; ring
  have f3 : ((a - b) * (b - c) : ℝ) = μ * (1 / Real.sin φ ^ 2) := by
    rw [hcsc, hμ]; field_simp
  rw [f1, f2, f3, ofReal_mul μ, ofReal_mul μ, ofReal_mul μ, hsm]
  have hint : ∀ θ : ℝ, (Real.sin θ : ℂ) ^ 2 * (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((Real.sin θ ^ 2 / √(1 + m * Real.sin θ ^ 2) : ℝ) : ℂ) := fun θ => by
    have hp : 0 < 1 + m * Real.sin θ ^ 2 := by positivity
    rw [hk2, show (1 : ℂ) - -(m : ℂ) * (Real.sin θ : ℂ) ^ 2 =
      ((1 + m * Real.sin θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hp.le,
      Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    push_cast; ring
  simp only [hint]
  rw [intervalIntegral.integral_ofReal, show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hμ0.le]
  push_cast
  ring

end SymmetricReduction.GradshteynRyzhik

/-- DLMF 19.29.10 (Gradshteyn–Ryzhik 3.142(2) as a cubic case of (19.29.7)): for real
`a > b > u > c`,
`∫_u^b √((a - t)/((b - t)(t - c)³)) dt = -(2/3)(a - b)(b - u)^{3/2}
R_D((a - b)(u - c), (b - c)(a - u), (a - b)(b - c)) + (2/(b - c)) √((a - u)(b - u)/(u - c))`. -/
@[dlmf 19.29.E10]
theorem SymmetricReduction.integral_sqrt_div_cube_eq_symmetricEllipticRD {a b u c : ℝ} (hab : b < a)
    (hbu : u < b)
    (huc : c < u) :
    ((∫ t in Ioo u b, √((a - t) / ((b - t) * (t - c) ^ 3)) : ℝ) : ℂ) =
      -(2 / 3) * (a - b) * ((b - u : ℝ) : ℂ) ^ (3 / 2 : ℂ) *
          symmetricEllipticRD ((a - b) * (u - c) : ℝ) ((b - c) * (a - u) : ℝ)
              ((a - b) * (b - c) : ℝ) +
        ((2 / (b - c) * √((a - u) * (b - u) / (u - c)) : ℝ) : ℂ) := by
  set q := (b - u) / (b - c) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; linarith
  set φ := Real.arcsin √q with hφ
  have hsin : Real.sin φ = √q :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg q]) (Real.sqrt_le_one.mpr hq1.le)
  have hsφ : Real.sin φ ^ 2 = q := by rw [hsin, Real.sq_sqrt hq0.le]
  have hcos : Real.cos φ = √(1 - q) := by rw [hφ, Real.cos_arcsin, Real.sq_sqrt hq0.le]
  have hφ0 : 0 < φ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hq0)
  have hφ1 : φ < π / 2 := Real.arcsin_lt_pi_div_two.mpr
    ((Real.sqrt_lt_sqrt hq0.le hq1).trans_eq Real.sqrt_one)
  have hbc0 : b - c ≠ 0 := by linarith
  have huc0 : u - c ≠ 0 := by linarith
  have hnode : GradshteynRyzhik.node b c φ = u := by
    unfold GradshteynRyzhik.node; rw [hsφ, hq]; field_simp; ring
  have hA : 0 < a - b := by linarith
  have hB : 0 < b - c := by linarith
  rw [GradshteynRyzhik.integral_eq_integral_node hab (by linarith) hφ0 hφ1 hnode,
    GradshteynRyzhik.integral_sqrt_div_cos_sq hA hB hφ0 hφ1,
    GradshteynRyzhik.symmetricEllipticRD_eq_integral hab hbu huc hφ0 hφ1 hsφ]
  set m := (b - c) / (a - b) with hm
  have hJ : ∫ θ in Ioo 0 φ, Real.sin θ ^ 2 / √(a - b + (b - c) * Real.sin θ ^ 2) =
      (√(a - b))⁻¹ * ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ 2 / √(1 + m * Real.sin θ ^ 2) := by
    rw [intervalIntegral.integral_of_le hφ0.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [show a - b + (b - c) * Real.sin θ ^ 2 = (a - b) * (1 + m * Real.sin θ ^ 2) by
      rw [hm]; field_simp, Real.sqrt_mul hA.le]
    field_simp
  rw [hJ, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by linarith : (0 : ℝ) ≤ b - u)]
  have hT : Real.sin φ / Real.cos φ * √(a - b + (b - c) * Real.sin φ ^ 2) =
      √((a - u) * (b - u) / (u - c)) := by
    rw [hsφ, hsin, hcos, ← Real.sqrt_div' _ (by linarith : 0 ≤ 1 - q),
      ← Real.sqrt_mul (div_nonneg hq0.le (by linarith))]
    congr 1
    rw [hq, eq_div_iff huc0, show 1 - (b - u) / (b - c) = (u - c) / (b - c) by
      field_simp; ring]
    field_simp
    ring
  have hP : (a - b) * (b - u) ^ (3 / 2 : ℝ) * ((a - b) * (b - u)) ^ (-3 / 2 : ℝ) =
      (√(a - b))⁻¹ := by
    have hbu' : 0 < b - u := by linarith
    rw [Real.mul_rpow hA.le hbu'.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hA.le]
    calc (a - b) * (b - u) ^ (3 / 2 : ℝ) * ((a - b) ^ (-3 / 2 : ℝ) * (b - u) ^ (-3 / 2 : ℝ))
        = (a - b) ^ ((1 : ℝ) + -3 / 2) * (b - u) ^ ((3 / 2 : ℝ) + -3 / 2) := by
          rw [Real.rpow_add hA, Real.rpow_add hbu', Real.rpow_one]; ring
      _ = (a - b) ^ (-(1 / 2) : ℝ) := by norm_num
  set J := ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ 2 / √(1 + m * Real.sin θ ^ 2)
  have hP' := congrArg (fun r : ℝ => (r : ℂ)) hP
  rw [hT]
  push_cast at hP' ⊢
  linear_combination (2 * (J : ℂ)) * hP'

/-! ### Two quadratics (DLMF 19.29.24): the substitution `v = U` -/

namespace SymmetricReduction.TwoQuadratics

open scoped ComplexConjugate

/-- `S` of DLMF 19.29.25, `(√Q(x) + √Q(y))² - h (x - y)²` for `Q(t) = f + g t + h t²`
(the same expression as `quadraticS` of `DLMF.EllipticIntegrals.SymmetricReduction`). -/
@[expose]
def endpointS (f g h x y : ℝ) : ℝ :=
  (√(f + g * x + h * x ^ 2) + √(f + g * y + h * y ^ 2)) ^ 2 - h * (x - y) ^ 2

/-- `D_{jl} = 2 f_j h_l + 2 h_j f_l - g_j g_l` of DLMF 19.29.25 (the same expression as
`quadraticD`). -/
@[expose]
def endpointD (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ) : ℝ := 2 * f₁ * h₂ + 2 * h₁ * f₂ - g₁ * g₂

/-- The algebraic identity behind the substitution `v = U`: with `P_j² = Q_j(t)`,
`p_j² = Q_j(a)` and `S_j = (P_j + p_j)² - h_j (t - a)²`,
`S₁² S₂² + 2 D₁₂ S₁ S₂ (t - a)² + D₁₁ D₂₂ (t - a)⁴ = 4 (P₁ p₂ + P₂ p₁)² S₁ S₂`. -/
lemma key_identity {f₁ g₁ h₁ f₂ g₂ h₂ a t P₁ p₁ P₂ p₂ : ℝ} (hta : t - a ≠ 0)
    (e₁ : P₁ ^ 2 = f₁ + g₁ * t + h₁ * t ^ 2) (e₂ : p₁ ^ 2 = f₁ + g₁ * a + h₁ * a ^ 2)
    (e₃ : P₂ ^ 2 = f₂ + g₂ * t + h₂ * t ^ 2) (e₄ : p₂ ^ 2 = f₂ + g₂ * a + h₂ * a ^ 2) :
    ((P₁ + p₁) ^ 2 - h₁ * (t - a) ^ 2) ^ 2 * ((P₂ + p₂) ^ 2 - h₂ * (t - a) ^ 2) ^ 2 +
      2 * endpointD f₁ g₁ h₁ f₂ g₂ h₂ * ((P₁ + p₁) ^ 2 - h₁ * (t - a) ^ 2) *
        ((P₂ + p₂) ^ 2 - h₂ * (t - a) ^ 2) * (t - a) ^ 2 +
      endpointD f₁ g₁ h₁ f₁ g₁ h₁ * endpointD f₂ g₂ h₂ f₂ g₂ h₂ * (t - a) ^ 4 =
    4 * (P₁ * p₂ + P₂ * p₁) ^ 2 * ((P₁ + p₁) ^ 2 - h₁ * (t - a) ^ 2) *
      ((P₂ + p₂) ^ 2 - h₂ * (t - a) ^ 2) := by
  have hg : ∀ {f g h P p : ℝ}, P ^ 2 = f + g * t + h * t ^ 2 → p ^ 2 = f + g * a + h * a ^ 2 →
      g = (P ^ 2 - p ^ 2) / (t - a) - h * (t + a) := fun eP ep => by
    rw [eq_sub_iff_add_eq, eq_div_iff hta]; linear_combination -eP + ep
  have hf : ∀ {f g h P : ℝ}, P ^ 2 = f + g * t + h * t ^ 2 → f = P ^ 2 - g * t - h * t ^ 2 :=
    fun eP => by linear_combination -eP
  unfold endpointD
  rw [hf e₁, hf e₃, hg e₁ e₂, hg e₃ e₄]
  field_simp
  ring

/-- `S` of (19.29.25), with base point `a`, as a function of the upper end `t`, has derivative
`(P - p) S / (P (t - a))` where `P = √Q(t) > 0`, `p = √Q(a)`. -/
lemma hasDerivAt_endpointS {f g h a t : ℝ} (hta : a < t) (hQ : 0 < f + g * t + h * t ^ 2)
    (hQa : 0 ≤ f + g * a + h * a ^ 2) :
    HasDerivAt (fun s => endpointS f g h s a)
      ((√(f + g * t + h * t ^ 2) - √(f + g * a + h * a ^ 2)) * endpointS f g h t a /
        (√(f + g * t + h * t ^ 2) * (t - a))) t := by
  have hP0 : 0 < √(f + g * t + h * t ^ 2) := Real.sqrt_pos.mpr hQ
  have hd : t - a ≠ 0 := sub_ne_zero.mpr hta.ne'
  have hq : HasDerivAt (fun s => f + g * s + h * s ^ 2) (g + 2 * h * t) t := by
    convert (((hasDerivAt_id t).const_mul g).const_add f).add
      ((hasDerivAt_pow 2 t).const_mul h) using 1
    · funext s; simp only [Pi.add_apply, id]
    · simp; ring
  have hS := (((hq.sqrt hQ.ne').add_const (√(f + g * a + h * a ^ 2))).pow 2).sub
    (((hasDerivAt_id t).sub_const a).pow 2 |>.const_mul h)
  unfold endpointS
  convert hS using 1
  · funext s; simp only [Pi.sub_apply, Pi.pow_apply, id]
  have eP : √(f + g * t + h * t ^ 2) ^ 2 = f + g * t + h * t ^ 2 := Real.sq_sqrt hQ.le
  have ep : √(f + g * a + h * a ^ 2) ^ 2 = f + g * a + h * a ^ 2 := Real.sq_sqrt hQa
  simp only [id]
  generalize √(f + g * t + h * t ^ 2) = P at *
  generalize √(f + g * a + h * a ^ 2) = p at *
  field_simp
  linear_combination (2 * (P + p)) * eP - (2 * (P + p)) * ep

/-- `S S̃ = (t - a)² (g² - 4 f h)` with `S̃ = (P - p)² - h (t - a)²`. -/
lemma endpointS_mul_conj {f g h a t P p : ℝ} (hta : t - a ≠ 0)
    (eP : P ^ 2 = f + g * t + h * t ^ 2) (ep : p ^ 2 = f + g * a + h * a ^ 2) :
    ((P + p) ^ 2 - h * (t - a) ^ 2) * ((P - p) ^ 2 - h * (t - a) ^ 2) =
      (t - a) ^ 2 * (g ^ 2 - 4 * f * h) := by
  have hg : g = (P ^ 2 - p ^ 2) / (t - a) - h * (t + a) := by
    rw [eq_sub_iff_add_eq, eq_div_iff hta]; linear_combination -eP + ep
  rw [show f = P ^ 2 - g * t - h * t ^ 2 by linear_combination -eP, hg]
  field_simp
  ring

/-- `S` of (19.29.25) with base point `a` does not vanish at `t > a` if `Q > 0` on `[a, t]`. -/
lemma endpointS_ne_zero {f g h a t : ℝ} (hat : a < t)
    (hQ : ∀ s ∈ Icc a t, 0 < f + g * s + h * s ^ 2) : endpointS f g h t a ≠ 0 := by
  intro hS
  have hQt := hQ t ⟨hat.le, le_rfl⟩
  have hQa := hQ a ⟨le_rfl, hat.le⟩
  have hd : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
  have eP := Real.sq_sqrt hQt.le
  have ep := Real.sq_sqrt hQa.le
  have hD := endpointS_mul_conj hd eP ep
  unfold endpointS at hS
  rw [hS, zero_mul, eq_comm, mul_eq_zero, or_iff_right (pow_ne_zero 2 hd), sub_eq_zero] at hD
  rcases eq_or_ne h 0 with rfl | hh
  · have hg : g = 0 := by nlinarith
    subst hg
    simp only [zero_mul, add_zero, sub_zero] at hS hQa
    nlinarith [Real.sqrt_pos.mpr hQa]
  set m := -g / (2 * h) with hm
  have hQm : ∀ s, f + g * s + h * s ^ 2 = h * (s - m) ^ 2 := fun s => by
    rw [show f = g ^ 2 / (4 * h) by field_simp; linarith, hm]; field_simp; ring
  have hh0 : 0 < h := by
    have := hQa; rw [hQm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hsq : ∀ s, √(f + g * s + h * s ^ 2) = √h * |s - m| := fun s => by
    rw [hQm, Real.sqrt_mul hh0.le, Real.sqrt_sq_eq_abs]
  rw [hsq, hsq] at hS
  have hsh : √h ^ 2 = h := Real.sq_sqrt hh0.le
  have hsh0 : 0 < √h := Real.sqrt_pos.mpr hh0
  have habs : |t - m| + |a - m| = t - a := by
    have e : (√h * (|t - m| + |a - m|)) ^ 2 = (√h * (t - a)) ^ 2 := by
      rw [mul_pow, mul_pow, hsh]
      linear_combination hS - (|t - m| + |a - m|) ^ 2 * hsh
    have := (pow_left_inj₀ (by positivity) (by nlinarith) two_ne_zero).mp e
    exact mul_left_cancel₀ hsh0.ne' this
  have h1 := le_abs_self (t - m); have h2 := neg_abs_le (t - m)
  have h3 := le_abs_self (a - m); have h4 := neg_abs_le (a - m)
  have hmQ := hQ m ⟨by linarith, by linarith⟩
  rw [hQm, sub_self] at hmQ
  simp at hmQ

/-- `t ↦ S(t)` (base point `a`) is continuous. -/
lemma continuous_endpointS (f g h a : ℝ) : Continuous fun t => endpointS f g h t a := by
  unfold endpointS; fun_prop

/-- `S` of (19.29.25) with base point `a` is positive at `t > a` if `Q > 0` on `[a, t]`. -/
lemma endpointS_pos {f g h a t : ℝ} (hat : a < t)
    (hQ : ∀ s ∈ Icc a t, 0 < f + g * s + h * s ^ 2) : 0 < endpointS f g h t a := by
  refine lt_of_not_ge fun hle => ?_
  have hSa : endpointS f g h a a = 4 * (f + g * a + h * a ^ 2) := by
    unfold endpointS
    rw [sub_self, sq (0 : ℝ), mul_zero, mul_zero, sub_zero, ← two_mul, mul_pow,
      Real.sq_sqrt (hQ a ⟨le_rfl, hat.le⟩).le]
    norm_num
  have hpos : 0 < endpointS f g h a a := by rw [hSa]; linarith [hQ a ⟨le_rfl, hat.le⟩]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hat.le
    (continuous_endpointS f g h a).continuousOn ⟨hle, hpos.le⟩
  have hsa : a < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  exact endpointS_ne_zero hsa (fun r hr => hQ r ⟨hr.1, hr.2.trans hs.2⟩) hs0

/-- The quantity `U` of (19.29.24), `(t - a)² U = S₁ S₂`, as a function of the upper end `t`
for the base point `a`. -/
@[expose]
def endpointU (f₁ g₁ h₁ f₂ g₂ h₂ a t : ℝ) : ℝ :=
  endpointS f₁ g₁ h₁ t a * endpointS f₂ g₂ h₂ t a / (t - a) ^ 2

/-- The derivative of `U` in its upper end,
`U' = -(P₁ p₂ + P₂ p₁) S₁ S₂ / (P₁ P₂ (t - a)³)` with `P_j = √Q_j(t)`, `p_j = √Q_j(a)`. -/
@[expose]
def endpointUDeriv (f₁ g₁ h₁ f₂ g₂ h₂ a t : ℝ) : ℝ :=
  -(√(f₁ + g₁ * t + h₁ * t ^ 2) * √(f₂ + g₂ * a + h₂ * a ^ 2) +
      √(f₂ + g₂ * t + h₂ * t ^ 2) * √(f₁ + g₁ * a + h₁ * a ^ 2)) *
    endpointS f₁ g₁ h₁ t a * endpointS f₂ g₂ h₂ t a /
    (√(f₁ + g₁ * t + h₁ * t ^ 2) * √(f₂ + g₂ * t + h₂ * t ^ 2) * (t - a) ^ 3)

/-- The derivative of `U` in its upper end:
`U' = -(P₁ p₂ + P₂ p₁) S₁ S₂ / (P₁ P₂ (t - a)³)`. -/
lemma hasDerivAt_endpointU {f₁ g₁ h₁ f₂ g₂ h₂ a t : ℝ} (hat : a < t)
    (hQ₁ : 0 < f₁ + g₁ * t + h₁ * t ^ 2) (hQ₂ : 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hQa₁ : 0 ≤ f₁ + g₁ * a + h₁ * a ^ 2) (hQa₂ : 0 ≤ f₂ + g₂ * a + h₂ * a ^ 2) :
    HasDerivAt (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a)
      (endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t) t := by
  unfold endpointUDeriv
  have hd : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
  have H := ((hasDerivAt_endpointS hat hQ₁ hQa₁).mul (hasDerivAt_endpointS hat hQ₂ hQa₂)).div
    (((hasDerivAt_id t).sub_const a).pow 2) (pow_ne_zero 2 hd)
  convert H using 1
  · funext s; simp only [endpointU, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id]
  have h1 := (Real.sqrt_pos.mpr hQ₁).ne'
  have h2 := (Real.sqrt_pos.mpr hQ₂).ne'
  simp only [Pi.pow_apply, Pi.mul_apply, id, Nat.cast_ofNat]
  generalize √(f₁ + g₁ * t + h₁ * t ^ 2) = P₁ at *
  generalize √(f₂ + g₂ * t + h₂ * t ^ 2) = P₂ at *
  field_simp
  ring

/-- The cubic `c(v) = v (v² + 2 D₁₂ v + D₁₁ D₂₂)`, so that
`(t + U)(t + U + D₁₂ + V)(t + U + D₁₂ - V) = c(t + U)` in (19.29.24). -/
@[expose]
def endpointCubic (f₁ g₁ h₁ f₂ g₂ h₂ v : ℝ) : ℝ :=
  v * (v ^ 2 + 2 * endpointD f₁ g₁ h₁ f₂ g₂ h₂ * v +
    endpointD f₁ g₁ h₁ f₁ g₁ h₁ * endpointD f₂ g₂ h₂ f₂ g₂ h₂)

/-- `c(U(t)) = (2 U'(t) P₁ P₂)²`: the substitution `v = U(t)` turns `dt / (P₁ P₂)` into
`2 dv / √c(v)`. -/
lemma endpointCubic_endpointU {f₁ g₁ h₁ f₂ g₂ h₂ a t : ℝ} (hat : a < t)
    (hQ₁ : 0 < f₁ + g₁ * t + h₁ * t ^ 2) (hQ₂ : 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hQa₁ : 0 ≤ f₁ + g₁ * a + h₁ * a ^ 2) (hQa₂ : 0 ≤ f₂ + g₂ * a + h₂ * a ^ 2) :
    endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a t) =
      (2 * endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t *
        √(f₁ + g₁ * t + h₁ * t ^ 2) * √(f₂ + g₂ * t + h₂ * t ^ 2)) ^ 2 := by
  unfold endpointUDeriv
  have hd : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
  have K := key_identity (f₁ := f₁) (g₁ := g₁) (h₁ := h₁) (f₂ := f₂) (g₂ := g₂) (h₂ := h₂) hd
    (Real.sq_sqrt hQ₁.le) (Real.sq_sqrt hQa₁) (Real.sq_sqrt hQ₂.le) (Real.sq_sqrt hQa₂)
  have h1 := (Real.sqrt_pos.mpr hQ₁).ne'
  have h2 := (Real.sqrt_pos.mpr hQ₂).ne'
  unfold endpointCubic endpointU endpointS
  generalize √(f₁ + g₁ * t + h₁ * t ^ 2) = P₁ at *
  generalize √(f₂ + g₂ * t + h₂ * t ^ 2) = P₂ at *
  generalize √(f₁ + g₁ * a + h₁ * a ^ 2) = p₁ at *
  generalize √(f₂ + g₂ * a + h₂ * a ^ 2) = p₂ at *
  generalize endpointD f₁ g₁ h₁ f₂ g₂ h₂ = D₁₂ at *
  generalize endpointD f₁ g₁ h₁ f₁ g₁ h₁ = D₁₁ at *
  generalize endpointD f₂ g₂ h₂ f₂ g₂ h₂ = D₂₂ at *
  generalize (P₁ + p₁) ^ 2 - h₁ * (t - a) ^ 2 = S₁ at *
  generalize (P₂ + p₂) ^ 2 - h₂ * (t - a) ^ 2 = S₂ at *
  generalize t - a = d at *
  have e : S₁ * S₂ / d ^ 2 * ((S₁ * S₂ / d ^ 2) ^ 2 + 2 * D₁₂ * (S₁ * S₂ / d ^ 2) + D₁₁ * D₂₂) =
      S₁ * S₂ * (S₁ ^ 2 * S₂ ^ 2 + 2 * D₁₂ * S₁ * S₂ * d ^ 2 + D₁₁ * D₂₂ * d ^ 4) / d ^ 6 := by
    field_simp
  rw [e, K]
  field_simp
  ring

/-- `U' < 0` on `(a, x)` when both quadratics are positive on `[a, x)`. -/
lemma endpointUDeriv_neg {f₁ g₁ h₁ f₂ g₂ h₂ a x t : ℝ} (ht : t ∈ Ioo a x)
    (hQ : ∀ s ∈ Ico a x, 0 < f₁ + g₁ * s + h₁ * s ^ 2 ∧ 0 < f₂ + g₂ * s + h₂ * s ^ 2) :
    endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t < 0 := by
  have hsub : ∀ s ∈ Icc a t, s ∈ Ico a x := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hS₁ := endpointS_pos ht.1 fun s hs => (hQ s (hsub s hs)).1
  have hS₂ := endpointS_pos ht.1 fun s hs => (hQ s (hsub s hs)).2
  obtain ⟨ht₁, ht₂⟩ := hQ t (hsub t ⟨ht.1.le, le_rfl⟩)
  obtain ⟨ha₁, ha₂⟩ := hQ a (hsub a ⟨le_rfl, ht.1.le⟩)
  have := Real.sqrt_pos.mpr ht₁; have := Real.sqrt_pos.mpr ht₂
  have := Real.sqrt_pos.mpr ha₁; have := Real.sqrt_pos.mpr ha₂
  have hd : 0 < t - a := sub_pos.mpr ht.1
  unfold endpointUDeriv
  rw [neg_mul, neg_mul]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- `U` is continuous on `(a, ∞)`. -/
lemma continuousOn_endpointU (f₁ g₁ h₁ f₂ g₂ h₂ a : ℝ) :
    ContinuousOn (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a) (Ioi a) := by
  unfold endpointU
  exact ((continuous_endpointS f₁ g₁ h₁ a).mul (continuous_endpointS f₂ g₂ h₂ a)).continuousOn.div
    (by fun_prop) fun t ht => pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt ht))

/-- `U(t) → ∞` as `t → a⁺` when both quadratics are positive at `a`. -/
lemma tendsto_endpointU {f₁ g₁ h₁ f₂ g₂ h₂ a : ℝ} (ha₁ : 0 < f₁ + g₁ * a + h₁ * a ^ 2)
    (ha₂ : 0 < f₂ + g₂ * a + h₂ * a ^ 2) :
    Tendsto (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a) (𝓝[>] a) atTop := by
  have hS : ∀ {f g h : ℝ}, 0 < f + g * a + h * a ^ 2 → 0 < endpointS f g h a a := by
    intro f g h hq
    unfold endpointS
    rw [sub_self, sq (0 : ℝ), mul_zero, mul_zero, sub_zero, ← two_mul, mul_pow,
      Real.sq_sqrt hq.le]
    positivity
  have hN : Tendsto (fun t => endpointS f₁ g₁ h₁ t a * endpointS f₂ g₂ h₂ t a) (𝓝[>] a)
      (𝓝 (endpointS f₁ g₁ h₁ a a * endpointS f₂ g₂ h₂ a a)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_endpointS f₁ g₁ h₁ a).mul (continuous_endpointS f₂ g₂ h₂ a)).tendsto a
  have hD : Tendsto (fun t : ℝ => (t - a) ^ 2) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => (t - a) ^ 2) (𝓝 a) (𝓝 ((a - a) ^ 2)) :=
        ((continuous_id.sub continuous_const).pow 2).tendsto a
      rw [sub_self, sq, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (sub_pos.mpr (show a < t from ht)) 2
  have := Tendsto.pos_mul_atTop (mul_pos (hS ha₁) (hS ha₂)) hN hD.inv_tendsto_nhdsGT_zero
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [endpointU, div_eq_mul_inv, Pi.inv_apply]

/-- The image of `(a, x)` under `t ↦ U(t)` is `(U(x), ∞)`. -/
lemma image_endpointU {f₁ g₁ h₁ f₂ g₂ h₂ a x : ℝ} (hax : a < x)
    (hQ : ∀ s ∈ Ico a x, 0 < f₁ + g₁ * s + h₁ * s ^ 2 ∧ 0 < f₂ + g₂ * s + h₂ * s ^ 2)
    (hanti : StrictAntiOn (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a) (Ioc a x)) :
    endpointU f₁ g₁ h₁ f₂ g₂ h₂ a '' Ioo a x = Ioi (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x) := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hanti (Ioo_subset_Ioc_self ht) (right_mem_Ioc.mpr hax) ht.2
  · intro hv
    have hT := (tendsto_endpointU (hQ a ⟨le_rfl, hax⟩).1 (hQ a ⟨le_rfl, hax⟩).2).eventually
      (eventually_gt_atTop v)
    obtain ⟨t₀, ht₀v, ht₀⟩ := (hT.and (Ioo_mem_nhdsGT hax)).exists
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' ht₀.2.le
      ((continuousOn_endpointU f₁ g₁ h₁ f₂ g₂ h₂ a).mono fun s hs => ht₀.1.trans_le hs.1)
      ⟨le_of_lt hv, ht₀v.le⟩
    refine ⟨t, ⟨ht₀.1.trans_le ht.1, lt_of_le_of_ne ht.2 ?_⟩, htv⟩
    rintro rfl
    exact (ne_of_gt hv) htv.symm

/-- The substitution `v = U(t)` (base point `a`, both quadratics positive on `[a, x)`):
`c > 0` on `(U(x), ∞)`, and `∫_a^x dt / √(Q₁ Q₂) = ∫_{U(x)}^∞ 2 dv / √c(v)`, integrability of
either side being equivalent to that of the other. -/
lemma integral_eq_integral_endpointCubic {f₁ g₁ h₁ f₂ g₂ h₂ a x : ℝ} (hax : a < x)
    (hQ : ∀ s ∈ Ico a x, 0 < f₁ + g₁ * s + h₁ * s ^ 2 ∧ 0 < f₂ + g₂ * s + h₂ * s ^ 2) :
    (∀ v ∈ Ioi (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x), 0 < endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v) ∧
    (IntegrableOn (fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2)))
        (Ioo a x) ↔
      IntegrableOn (fun v => 2 / √(endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v))
        (Ioi (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x))) ∧
    ∫ t in Ioo a x, 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2)) =
      ∫ v in Ioi (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x), 2 / √(endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v) := by
  have hQt : ∀ t ∈ Ioo a x, 0 < f₁ + g₁ * t + h₁ * t ^ 2 ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2 :=
    fun t ht => hQ t ⟨ht.1.le, ht.2⟩
  have hQa := hQ a ⟨le_rfl, hax⟩
  have hderiv : ∀ t ∈ Ioo a x, HasDerivAt (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a)
      (endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t) t := fun t ht =>
    hasDerivAt_endpointU ht.1 (hQt t ht).1 (hQt t ht).2 hQa.1.le hQa.2.le
  have hneg : ∀ t ∈ Ioo a x, endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t < 0 :=
    fun t ht => endpointUDeriv_neg ht hQ
  have hanti : StrictAntiOn (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a) (Ioc a x) :=
    strictAntiOn_of_deriv_neg (convex_Ioc a x)
      ((continuousOn_endpointU f₁ g₁ h₁ f₂ g₂ h₂ a).mono Ioc_subset_Ioi_self) fun t ht => by
        rw [interior_Ioc] at ht
        rw [(hderiv t ht).deriv]
        exact hneg t ht
  have himage := image_endpointU hax hQ hanti
  have hinj : InjOn (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a) (Ioo a x) :=
    hanti.injOn.mono Ioo_subset_Ioc_self
  have hc : ∀ t ∈ Ioo a x, endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a t) =
      (2 * endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t *
        √(f₁ + g₁ * t + h₁ * t ^ 2) * √(f₂ + g₂ * t + h₂ * t ^ 2)) ^ 2 := fun t ht =>
    endpointCubic_endpointU ht.1 (hQt t ht).1 (hQt t ht).2 hQa.1.le hQa.2.le
  have hpt : EqOn (fun t => |endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t| •
      (2 / √(endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a t))))
      (fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo a x) := by
    intro t ht
    have h1 := Real.sqrt_pos.mpr (hQt t ht).1
    have h2 := Real.sqrt_pos.mpr (hQt t ht).2
    have h3 := hneg t ht
    simp only [smul_eq_mul]
    rw [hc t ht, Real.sqrt_sq_eq_abs]
    simp only [abs_mul, abs_two]
    rw [abs_of_pos h1, abs_of_pos h2, Real.sqrt_mul (hQt t ht).1.le, abs_of_neg h3]
    generalize √(f₁ + g₁ * t + h₁ * t ^ 2) = P₁ at *
    generalize √(f₂ + g₂ * t + h₂ * t ^ 2) = P₂ at *
    generalize endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t = u at *
    have := h3.ne
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← himage]
    rintro v ⟨t, ht, rfl⟩
    rw [hc t ht]
    have h1 := Real.sqrt_pos.mpr (hQt t ht).1
    have h2 := Real.sqrt_pos.mpr (hQt t ht).2
    have : 2 * endpointUDeriv f₁ g₁ h₁ f₂ g₂ h₂ a t * √(f₁ + g₁ * t + h₁ * t ^ 2) *
        √(f₂ + g₂ * t + h₂ * t ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hneg t ht]) h1) h2
    nlinarith
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hinj]
    exact (integrableOn_congr_fun hpt measurableSet_Ioo).symm
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hinj]
    exact (setIntegral_congr_fun measurableSet_Ioo hpt).symm

/-- `r^{1/2} = √r` for real `r ≥ 0`. -/
lemma ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ^ (1 / 2 : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hr]; push_cast; ring_nf

/-- `r^{1/2} = i √(-r)` for real `r < 0` (principal branch). -/
lemma ofReal_cpow_half_of_neg {r : ℝ} (hr : r < 0) :
    (r : ℂ) ^ (1 / 2 : ℂ) = ((√(-r) : ℝ) : ℂ) * I := by
  rw [ofReal_cpow_of_nonpos hr.le, ← ofReal_neg, ofReal_cpow_half (by linarith)]
  congr 1
  rw [show (π : ℂ) * I * (1 / 2) = (π / 2 : ℂ) * I by ring, exp_mul_I, ← ofReal_ofNat,
    ← ofReal_div, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- For `w > 0` with `q(w) = w² + 2 D₁₂ w + D₁₁ D₂₂ > 0` on `[w, ∞)` (no root of `q` there),
`(w + D₁₂ + V)^{1/2} (w + D₁₂ - V)^{1/2} = √q(w)` with `V = (D₁₂² - D₁₁ D₂₂)^{1/2}`. -/
lemma cpow_half_mul_cpow_half {w D₁₁ D₁₂ D₂₂ : ℝ}
    (hq : ∀ v, w ≤ v → 0 < v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂) :
    (((w + D₁₂ : ℝ) : ℂ) + ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
      (((w + D₁₂ : ℝ) : ℂ) - ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      ((√(w ^ 2 + 2 * D₁₂ * w + D₁₁ * D₂₂) : ℝ) : ℂ) := by
  rcases le_or_gt 0 (D₁₂ ^ 2 - D₁₁ * D₂₂) with hr | hr
  · rw [ofReal_cpow_half hr]
    set s := √(D₁₂ ^ 2 - D₁₁ * D₂₂)
    have hs2 : s ^ 2 = D₁₂ ^ 2 - D₁₁ * D₂₂ := Real.sq_sqrt hr
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hB : 0 < w + D₁₂ - s := by
      by_contra hle
      have := hq (s - D₁₂) (by linarith)
      nlinarith
    rw [← ofReal_add, ← ofReal_sub, ofReal_cpow_half (by linarith), ofReal_cpow_half hB.le,
      ← ofReal_mul, ← Real.sqrt_mul (by linarith)]
    congr 2
    linear_combination -hs2
  · rw [ofReal_cpow_half_of_neg hr]
    set z : ℂ := ((w + D₁₂ : ℝ) : ℂ) + ((√(-(D₁₂ ^ 2 - D₁₁ * D₂₂)) : ℝ) : ℂ) * I with hz
    have hzc : ((w + D₁₂ : ℝ) : ℂ) - ((√(-(D₁₂ ^ 2 - D₁₁ * D₂₂)) : ℝ) : ℂ) * I = conj z := by
      simp [hz, map_add, map_mul, conj_ofReal, conj_I]; ring
    have harg : z.arg ≠ π := by
      intro h
      have := (arg_eq_pi_iff.mp h).2
      simp [hz] at this
      rw [Real.sqrt_eq_zero'] at this
      linarith
    rw [hzc, ← conj_conj (conj z ^ (1 / 2 : ℂ)), ← cpow_conj _ _ harg]
    rw [show conj (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat], mul_conj,
      normSq_eq_norm_sq,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    rw [norm_def, normSq_apply]
    simp only [hz, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_im, mul_im, zero_add]
    congr 1
    linear_combination Real.mul_self_sqrt (show 0 ≤ -(D₁₂ ^ 2 - D₁₁ * D₂₂) by linarith)

/-- `R_F` with the arguments of (19.29.24) as a real integral: if
`c(v) = v (v² + 2 D₁₂ v + D₁₁ D₂₂) > 0` for `v > U`, then
`4 R_F(U, U + D₁₂ + V, U + D₁₂ - V) = ∫_U^∞ 2 dv / √c(v)`, `V = (D₁₂² - D₁₁ D₂₂)^{1/2}`. -/
lemma symmetricEllipticRF_eq_integral_cubic {U D₁₁ D₁₂ D₂₂ : ℝ}
    (hc : ∀ v ∈ Ioi U, 0 < v * (v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂)) :
    4 * symmetricEllipticRF (U : ℂ)
        (((U + D₁₂ : ℝ) : ℂ) + ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ))
        (((U + D₁₂ : ℝ) : ℂ) - ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((∫ v in Ioi U, 2 / √(v * (v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂)) : ℝ) : ℂ) := by
  have hU : 0 ≤ U := by
    by_contra h
    have := hc 0 (not_le.mp h)
    simp at this
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (carlsonRootProduct (U : ℂ)
      (((U + D₁₂ : ℝ) : ℂ) + ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (((U + D₁₂ : ℝ) : ℂ) - ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) t)⁻¹ =
        (((1 / √((t + U) * ((t + U) ^ 2 + 2 * D₁₂ * (t + U) + D₁₁ * D₂₂)) : ℝ) : ℂ)) := by
    intro t ht
    have hw : 0 < t + U := by have : (0 : ℝ) < t := ht; linarith
    have hq : ∀ v, t + U ≤ v → 0 < v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂ := fun v hv =>
      pos_of_mul_pos_right (hc v (by have : (0 : ℝ) < t := ht; show U < v; linarith))
        (by linarith)
    have H := cpow_half_mul_cpow_half hq
    unfold carlsonRootProduct
    rw [show ∀ V : ℂ, (t : ℂ) + (((U + D₁₂ : ℝ) : ℂ) + V) = ((t + U + D₁₂ : ℝ) : ℂ) + V
        from fun V => by push_cast; ring,
      show ∀ V : ℂ, (t : ℂ) + (((U + D₁₂ : ℝ) : ℂ) - V) = ((t + U + D₁₂ : ℝ) : ℂ) - V
        from fun V => by push_cast; ring,
      show (t : ℂ) + U = ((t + U : ℝ) : ℂ) by push_cast; ring, mul_assoc, H,
      ofReal_cpow_half hw.le, ← ofReal_mul, ← Real.sqrt_mul hw.le, one_div, ofReal_inv]
  rw [symmetricEllipticRF_def, setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal]
  have hshift := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun t => t + U) (f' := fun _ => 1) measurableSet_Ioi
    (fun t _ => ((hasDerivAt_id t).add_const U).hasDerivWithinAt)
    (add_left_injective U).injOn (fun v => 1 / √(v * (v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂)))
  rw [image_add_const_Ioi, zero_add] at hshift
  simp only [abs_one, one_smul] at hshift
  rw [← hshift, show (fun v => 2 / √(v * (v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂))) =
    fun v => 2 * (1 / √(v * (v ^ 2 + 2 * D₁₂ * v + D₁₁ * D₂₂))) by funext v; ring,
    integral_const_mul]
  push_cast
  ring

end SymmetricReduction.TwoQuadratics

end DLMF.EllipticIntegrals
