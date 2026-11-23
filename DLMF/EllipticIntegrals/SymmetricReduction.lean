/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Carlson.Elliptic.QuarticIntegral
public import DLMF.EllipticIntegrals.Symmetric
public import DLMF.EllipticIntegrals.Reduction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Reduction of general elliptic integrals (DLMF §19.29)

DLMF §19.29 reduces integrals over a real interval `(y, x)` whose integrands contain the square
root of a quartic or cubic polynomial, written as a product of linear factors
`a_α + b_α t`, to the symmetric integrals `R_F`, `R_D`, `R_J`, `R_C` of
`DLMF.EllipticIntegrals.Symmetric`.

## Main definitions

* `linearRoot`, `factorDet`, `quarticProduct`, `pairU`, `pairUAtTop`, `pairUAtBot`: the notation
  of DLMF 19.29.1–19.29.3, 19.29.5, 19.29.6.
* `pairUFiveSq`, `pairSFive`, `pairQFiveSq`: the quantities of DLMF 19.29.9.
* `SymmetricReductionConditions`, `IsReductionIndexPermutation`: the standing hypotheses of
  §19.29(i) and permutations of the four factors.
* `reductionIntegral`, `unitVector`, `basicIndices`, `cubicProduct`: the integrals `I(𝐦)`, unit
  vectors, basic integrals and the cubic `s(t)` of §19.29(ii) (DLMF 19.29.11–19.29.14, 19.29.17).
* `quadraticS`, `quadraticD`, `quadraticRF`, `biquadraticU`: the notation of
  DLMF 19.29.24, 19.29.25 and 19.29.31.

## Main results

* `pairU_symm`, `pairU_sq_sub_sq`, `pairUFiveSq_eq`, `pairSFive_sq_sub_pairQFiveSq`: the algebraic
  identities of DLMF 19.29.5 and 19.29.9, for arbitrary complex coefficients.
* `SymmetricReduction.integral_inv_s`, `SymmetricReduction.integral_inv_s_Ioi`,
  `SymmetricReduction.integral_inv_s_Iio`, `SymmetricReduction.integral_inv_s_of_pos`:
  `∫ dt/s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)` (DLMF 19.29.4, 19.29.6).
* `SymmetricReduction.integral_ratio_s`, `SymmetricReduction.integral_ratio5_s`: DLMF 19.29.7,
  19.29.8.
* `SymmetricReduction.gradshteynRyzhik_3_142`: the example DLMF 19.29.10.
* `reductionIntegral_reduction`, `reductionIntegral_partial_fraction`,
  `reductionIntegral_cubic_recurrence`, `reductionIntegral_recurrence`: the reduction of `I(𝐦)` to
  basic integrals (DLMF 19.29.ii.p3, 19.29.15, 19.29.16, 19.29.18).
* `SymmetricReduction.quadratic_first`, `SymmetricReduction.quadratic_first_of_pos`,
  `SymmetricReduction.quadratic_second`, `SymmetricReduction.quadratic_third`,
  `SymmetricReduction.quadratic_degenerate`, `SymmetricReduction.quadratic_infinite`: DLMF
  19.29.19–19.29.23.
* `SymmetricReduction.two_quadratics`, `quadraticS_linear_mul`,
  `SymmetricReduction.linear_linear_quadratic`, `SymmetricReduction.linear_quadratic`: DLMF
  19.29.24–19.29.27.
* `SymmetricReduction.cube_difference`, `SymmetricReduction.biquadratic`,
  `SymmetricReduction.quartic_plus`: DLMF 19.29.28–19.29.33.

## Implementation notes

* The reduction theorems (19.29.4) and (19.29.6)–(19.29.8) use principal roots of positive
  real factors. The finite first-kind identity comes from Carlson's (9.8-12) in
  `lean-codes` (`Carlson.integral_quartic_eq_carlsonRF`). The half-line formulas follow
  by continuity of `R_F` at the positive limiting arguments and the convergence of the
  integrals over expanding intervals. The case `0 < y` of (19.29.19)
  comes from Carlson's Exercise 9.8-3
  (`Carlson.integral_quadratic_mul_quadratic`). The relations (19.29.15) and (19.29.18) carry
  explicit integrability hypotheses that DLMF leaves implicit.
* **Convergence.** In §19.29(iii) DLMF assumes only that the quadratics are positive on the
  open interval; an integrand can then still be non-integrable (a double zero at an endpoint,
  e.g. `Q₁ = Q₂ = 1 - t²` on `(0, 1)`, or `t⁴` at `y = 0`). The theorems (19.29.19)–(19.29.21),
  (19.29.24), (19.29.26), (19.29.27), (19.29.30) therefore carry an explicit integrability
  hypothesis (`IntegrableOn … (Ioo y x)`), which is DLMF's implicit convergence assumption.
* The coefficients `a_α`, `b_α` are complex, indexed by `Fin 5` (DLMF's `α = 1, …, 5` is
  Lean's `0, …, 4`; the fifth factor occurs only in (19.29.8), (19.29.9)). Square roots are
  principal. All integrals over `(y, x)` with `y < x` are Lebesgue integrals over `Ioo y x`;
  for a non-integrable integrand the Lean value is `0`, so integrability is either implied by
  the hypotheses or assumed explicitly. DLMF's condition that the segment with endpoints
  `a_α + b_α y`, `a_α + b_α x` lie in `ℂ \ (-∞, 0)` is
  `∀ t ∈ [y, x], IsCarlsonArgument (a_α + b_α t)`.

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

/-- The standing hypotheses of DLMF §19.29(i) for the four factors of `s(t)`: `y < x`,
`d_{αβ} ≠ 0` for distinct `α, β ≤ 4` (19.29.2), and each segment `a_α + b_α [y, x]` in
`ℂ \ (-∞, 0)`. -/
@[expose]
def SymmetricReductionConditions (a b : Fin 5 → ℂ) (x y : ℝ) : Prop :=
  y < x ∧ (∀ α β : Fin 5, α ≠ β → α ≠ 4 → β ≠ 4 → factorDet a b α β ≠ 0) ∧
    ∀ α : Fin 5, α ≠ 4 → ∀ t ∈ Icc y x, IsCarlsonArgument (a α + b α * t)

/-- `α, β, γ, δ` is a permutation of DLMF's `1, 2, 3, 4` (Lean `0, 1, 2, 3`). -/
@[expose]
def IsReductionIndexPermutation (α β γ δ : Fin 5) : Prop :=
  ({α, β, γ, δ} : Finset (Fin 5)) = {0, 1, 2, 3}

/-! ### Algebraic identities (19.29.5), (19.29.9) -/

/-- Identity under the stated parameter and domain assumptions: `linearRoot a b x α ^ 2 = a α + b
α * x`. -/
private lemma SymmetricReduction.linearRoot_sq {ι : Type*} (a b : ι → ℂ) (x : ℝ) (α : ι) :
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

/-- DLMF 19.29.4 for **real** coefficients with the four linear factors positive on `[y, x]`
(proved): `∫_y^x dt / s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)`. This is Carlson's (9.8-12),
`Carlson.integral_quartic_eq_carlsonRF` of `lean-codes`, transported to DLMF's notation. -/
@[dlmf 19.29.E4]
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

/-- DLMF 19.29.4: `∫_y^x dt / s(t) = 2 R_F(U_{12}², U_{13}², U_{23}²)`, under the hypotheses
of §19.29(i), restricted to real coefficients with positive factors on the interval.
The usual cubic specialization sets one of the four factors to one. -/
@[dlmf 19.29.E4 "restricted to positive real factors on the integration interval"]
theorem SymmetricReduction.integral_inv_s {a b : Fin 5 → ℝ} {x y : ℝ} (hxy : y < x)
    (hpos : ∀ j : Fin 5, j ≠ 4 → ∀ t ∈ Icc y x, 0 < a j + b j * t) :
    ∫ t in Ioo y x, (quarticProduct (fun j => a j) (fun j => b j) t)⁻¹ =
      2 * symmetricEllipticRF (pairU (fun j => a j) (fun j => b j) x y 0 1 2 3 ^ 2)
        (pairU (fun j => a j) (fun j => b j) x y 0 2 1 3 ^ 2)
        (pairU (fun j => a j) (fun j => b j) x y 1 2 0 3 ^ 2) :=
  SymmetricReduction.integral_inv_s_of_pos hxy hpos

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
  have hb (j : Fin 5) (hj : j ≠ 4) : 0 ≤ b j := by
    by_contra! h
    let t := max y (-a j / b j)
    have ht := hpos j hj t (le_max_left _ _)
    have hle := mul_le_mul_of_nonpos_left (le_max_right y (-a j / b j)) h.le
    have heq : b j * (-a j / b j) = -a j := by field_simp [h.ne]
    linarith
  have hroot (i : Fin 5) (hi : i ≠ 4) {t : ℝ} (ht : y ≤ t) :
      linearRoot (fun j => (a j : ℂ)) (fun j => (b j : ℂ)) t i = (root i t : ℂ) := by
    simpa only [linearRoot, root, ofReal_add, ofReal_mul] using
      Carlson.ofReal_cpow_half (hpos i hi t ht).le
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
  have hboundPos (i j k l : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hk : k ≠ 4) (hl : l ≠ 4)
      (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) : 0 < bound i j k l := by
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
  have hnormalized (i : Fin 5) : Tendsto (fun x : ℝ => √((a i + b i * x) / (x - y)))
      atTop (𝓝 (√(b i))) := by
    have htop : Tendsto (fun x : ℝ => x - y) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-y) tendsto_id
    have h := (tendsto_const_nhds (x := b i)).add ((tendsto_inv_atTop_zero.comp htop).const_mul
      (a i + b i * y))
    simp only [mul_zero, add_zero] at h
    refine (Real.continuous_sqrt.tendsto _).comp (h.congr' ?_)
    filter_upwards [eventually_gt_atTop y] with x hx
    dsimp only [Function.comp_apply]
    field_simp [sub_ne_zero.2 hx.ne']; ring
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
    (sq_nonneg _) (pow_pos (hboundPos 0 2 1 3 h0 h2 h1 h3 (by decide) (by decide) (by decide)
      (by decide)) _)
    (pow_pos (hboundPos 1 2 0 3 h1 h2 h0 h3 (by decide) (by decide) (by decide) (by decide)) _)
    ).const_mul 2
  let f (t : ℝ) := (quarticProduct (fun j => a j) (fun j => b j) t)⁻¹
  have hf (x : ℝ) : IntegrableOn f (Ioc y x) := by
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
    rw [SymmetricReduction.integral_inv_s hx (fun j hj t ht => hpos j hj t ht.1),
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

/-- DLMF 19.29.10 (Gradshteyn–Ryzhik 3.142(2) as a cubic case of (19.29.7)): for real
`a > b > u > c`,
`∫_u^b √((a - t)/((b - t)(t - c)³)) dt = -(2/3)(a - b)(b - u)^{3/2}
R_D((a - b)(u - c), (b - c)(a - u), (a - b)(b - c)) + (2/(b - c)) √((a - u)(b - u)/(u - c))`. -/
@[dlmf 19.29.E10]
theorem SymmetricReduction.gradshteynRyzhik_3_142 {a b u c : ℝ} (hab : b < a) (hbu : u < b)
    (huc : c < u) :
    ((∫ t in Ioo u b, √((a - t) / ((b - t) * (t - c) ^ 3)) : ℝ) : ℂ) =
      -(2 / 3) * (a - b) * ((b - u : ℝ) : ℂ) ^ (3 / 2 : ℂ) *
          symmetricEllipticRD ((a - b) * (u - c) : ℝ) ((b - c) * (a - u) : ℝ)
              ((a - b) * (b - c) : ℝ) +
        ((2 / (b - c) * √((a - u) * (b - u) / (u - c)) : ℝ) : ℂ) := by
  sorry


/-! ### §19.29(ii) Reduction to basic integrals -/

/-- The integrand of (19.29.11):
`∏_{α=1}^{h} (a_α + b_α t)^{-1/2} ∏_{j=1}^{n} (a_j + b_j t)^{m_j}` (the first `h` of the `n`
linear factors carry the square roots; Lean indices `0, …, n-1`). -/
@[expose]
def SymmetricReduction.reductionIntegrand (h : ℕ) {n : ℕ} (a b : Fin n → ℂ)
    (m : Fin n → ℤ) (t : ℝ) : ℂ :=
  (∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h), (a α + b α * t) ^ (-1 / 2 : ℂ)) *
    ∏ j, (a j + b j * t) ^ (m j)

/-- DLMF 19.29.11: `I(𝐦) = ∫_y^x ∏_{α=1}^{h} (a_α + b_α t)^{-1/2} ∏_{j=1}^{n} (a_j + b_j t)^{m_j}
dt`, `x > y`, `h = 3` or `4`, `n ≥ h`, integer `m_j` (DLMF's rewriting of (19.2.3)). -/
@[expose,
  dlmf 19.29.E11]
def SymmetricReduction.reductionIntegral (h : ℕ) {n : ℕ} (a b : Fin n → ℂ) (x y : ℝ)
    (m : Fin n → ℤ) : ℂ :=
  ∫ t in Ioo y x, reductionIntegrand h a b m t

/-- DLMF 19.29.12: the unit vector `𝐞_j` (`1` in the `j`th position, `0` elsewhere). -/
@[expose,
  dlmf 19.29.E12]
def SymmetricReduction.unitVector {n : ℕ} (j : Fin n) : Fin n → ℤ := Pi.single j 1

/-- DLMF 19.29.12: `𝐦 = (m_1, …, m_n) = ∑_j m_j 𝐞_j`. -/
@[dlmf 19.29.E12]
theorem SymmetricReduction.eq_sum_smul_unitVector {n : ℕ} (m : Fin n → ℤ) : m = ∑ j, m j •
    unitVector j := by
  funext k
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

/-- DLMF 19.29.13, 19.29.14: the index vectors of the basic integrals: `I(𝟎)`, `I(-𝐞_j)`
(`1 ≤ j ≤ n`) and, in the quartic case `h = 4`, also `I(𝐞_α)` (`1 ≤ α ≤ 4`). The integrals of
(19.29.4), (19.29.7), (19.29.8) are `I(𝟎)`, `I(𝐞_α - 𝐞_δ)`, `I(𝐞_α - 𝐞_5)` (19.29.ii.p1). -/
@[expose,
  dlmf 19.29.E13, dlmf 19.29.E14]
def SymmetricReduction.basicIndices (h n : ℕ) : Set (Fin n → ℤ) :=
  {0} ∪ Set.range (fun j : Fin n => -unitVector j) ∪
    (if h = 4 then {m | ∃ α : Fin n, (α : ℕ) < 4 ∧ m = unitVector α} else ∅)

/-- DLMF 19.29.ii.p3: `I(𝐦)` is a linear combination of basic integrals (19.29.13), (19.29.14)
and algebraic functions; the algebraic part is `[A(t)]_y^x` with `A(t) = s_h(t) P(t)/Q(t)`,
`s_h(t) = ∏_{α ≤ h} √(a_α + b_α t)` and polynomials `P`, `Q`, `Q` nonvanishing on `[y, x]`.
Stated with all `d_{jl} ≠ 0` (19.29.2), the radicands in `ℂ \ (-∞, 0]` and all factors nonzero
on `[y, x]` (so that every `I(𝐦)` is a proper integral). -/
@[dlmf 19.29.ii]
theorem SymmetricReduction.reductionIntegral_reduction {h n : ℕ} (hh : h = 3 ∨ h = 4) (hn : h ≤ n)
    {a b : Fin n → ℂ}
    {x y : ℝ} (hxy : y < x) (hd : ∀ j l : Fin n, j ≠ l → factorDet a b j l ≠ 0)
    (hslit : ∀ α : Fin n, (α : ℕ) < h → ∀ t ∈ Icc y x, a α + b α * t ∈ slitPlane)
    (hnz : ∀ j : Fin n, ∀ t ∈ Icc y x, a j + b j * t ≠ 0) (m : Fin n → ℤ) :
    ∃ (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (P Q : Polynomial ℂ),
      (↑S ⊆ basicIndices h n) ∧ (∀ t ∈ Icc y x, Q.eval (t : ℂ) ≠ 0) ∧
      reductionIntegral h a b x y m = ∑ k ∈ S, c k * reductionIntegral h a b x y k +
        ((∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h),
            (a α + b α * x) ^ (1 / 2 : ℂ)) * P.eval (x : ℂ) / Q.eval (x : ℂ) -
          (∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h),
            (a α + b α * y) ^ (1 / 2 : ℂ)) * P.eval (y : ℂ) / Q.eval (y : ℂ)) := by
  sorry

/-- Identity under the stated parameter and domain assumptions: `∏ k, f k ^ ((Pi.single j q : Fin
n → ℤ) k) = f j ^ q`. -/
private lemma prod_pow_single {n : ℕ} (f : Fin n → ℂ) (j : Fin n) (q : ℤ) :
    ∏ k, f k ^ ((Pi.single j q : Fin n → ℤ) k) = f j ^ q := by
  rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- Identity under the stated parameter and domain assumptions:
`∏ k, f k ^ ((unitVector l - unitVector j) k) = f l * (f j)⁻¹`. -/
private lemma prod_pow_unitVector_sub {n : ℕ} (f : Fin n → ℂ) {l j : Fin n} (hlj : l ≠ j) :
    ∏ k, f k ^ ((unitVector l - unitVector j) k) = f l * (f j)⁻¹ := by
  rw [← Finset.prod_subset (Finset.subset_univ {l, j}) (fun k _ hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [unitVector, hk.1, hk.2]), Finset.prod_pair hlj]
  simp [unitVector, hlj, hlj.symm]

/-- DLMF 19.29.15 (Carlson 1999, (2.19)): `b_j I(𝐞_l - 𝐞_j) = d_{lj} I(-𝐞_j) + b_l I(𝟎)`
(proved). DLMF leaves convergence implicit; here `I(-𝐞_j)` and `I(𝟎)` are assumed integrable
and `a_j + b_j t ≠ 0` on `(y, x)` (no other hypothesis, so also for `h` and `n` arbitrary). -/
@[dlmf 19.29.E15]
theorem SymmetricReduction.reductionIntegral_partial_fraction {h n : ℕ} (a b : Fin n → ℂ)
    {x y : ℝ} (j l : Fin n)
    (hj : ∀ t ∈ Ioo y x, a j + b j * t ≠ 0)
    (hi1 : IntegrableOn (reductionIntegrand h a b (-unitVector j)) (Ioo y x))
    (hi0 : IntegrableOn (reductionIntegrand h a b 0) (Ioo y x)) :
    b j * reductionIntegral h a b x y (unitVector l - unitVector j) =
      factorDet a b l j * reductionIntegral h a b x y (-unitVector j) + b l *
          reductionIntegral h a b x y 0 := by
  simp only [reductionIntegral]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul _) (hi0.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hf := hj t ht
  simp only [reductionIntegrand]
  have h0 : ∏ k, (a k + b k * t) ^ ((0 : Fin n → ℤ) k) = 1 := by simp
  have h1 : ∏ k, (a k + b k * t) ^ ((-unitVector j) k) = (a j + b j * t)⁻¹ := by
    rw [show (-unitVector j : Fin n → ℤ) = Pi.single j (-1) by
      funext k; simp [unitVector, Pi.single_apply]; split_ifs <;> simp]
    rw [prod_pow_single (fun k => a k + b k * t), zpow_neg_one]
  rw [h0, h1]
  by_cases hlj : l = j
  · subst hlj
    simp [factorDet]
  · rw [prod_pow_unitVector_sub (fun k => a k + b k * t) hlj]
    set P := ∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h), (a α + b α * t) ^ (-1 / 2 : ℂ)
    have key : b j * (a l + b l * t) = factorDet a b l j + b l * (a j + b j * t) := by
      simp only [factorDet]; ring
    have hinv : (a j + b j * t) * (a j + b j * t)⁻¹ = 1 := mul_inv_cancel₀ hf
    linear_combination (P * (a j + b j * t)⁻¹) * key + (b l * P) * hinv

/-- DLMF 19.29.18 (Carlson 1999, (3.11)):
`b_j^q I(q 𝐞_l) = ∑_{r=0}^{q} \binom{q}{r} b_l^r d_{lj}^{q-r} I(r 𝐞_j)` for `q = 0, 1, 2, …`
(proved), assuming each `I(r 𝐞_j)`, `0 ≤ r ≤ q`, integrable (convergence is implicit in
DLMF); no other hypothesis. -/
@[dlmf 19.29.E18]
theorem SymmetricReduction.reductionIntegral_recurrence {h n : ℕ} (a b : Fin n → ℂ) {x y : ℝ}
    (j l : Fin n) (q : ℕ)
    (hi : ∀ r ∈ Finset.range (q + 1),
      IntegrableOn (reductionIntegrand h a b ((r : ℤ) • unitVector j)) (Ioo y x)) :
    b j ^ q * reductionIntegral h a b x y ((q : ℤ) • unitVector l) =
      ∑ r ∈ Finset.range (q + 1), (q.choose r : ℂ) * b l ^ r * factorDet a b l j ^ (q - r) *
        reductionIntegral h a b x y ((r : ℤ) • unitVector j) := by
  simp only [reductionIntegral]
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun r hr => (hi r hr).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hsm : ∀ (i : Fin n) (p : ℕ), ((p : ℤ) • unitVector i : Fin n → ℤ) = Pi.single i (p : ℤ) := by
    intro i p; funext k; simp [unitVector, Pi.single_apply]
  simp only [reductionIntegrand, hsm, prod_pow_single (fun k => a k + b k * t), zpow_natCast]
  have key : b j * (a l + b l * t) = b l * (a j + b j * t) + factorDet a b l j := by
    simp only [factorDet]; ring
  rw [← mul_assoc, mul_comm (b j ^ q), mul_assoc, ← mul_pow, key, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_pow]
  ring

/-- DLMF 19.29.17: `s(t) = ∏_{α=1}^{3} √(a_α + b_α t)` (cubic case). -/
@[expose,
  dlmf 19.29.E17]
def SymmetricReduction.cubicProduct {n : ℕ} (a b : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < 3), (a α + b α * t) ^ (1 / 2 : ℂ)

/-- DLMF 19.29.16 (Carlson 1999, (3.5)), cubic case `h = 3`: for a permutation `α, β, γ` of
the three radicand indices,
`b_β b_γ I(𝐞_α) = d_{αβ} d_{αγ} I(-𝐞_α) + 2 b_α (s(x)/(a_α + b_α x) - s(y)/(a_α + b_α y))`,
with the three radicands in `ℂ \ (-∞, 0]` on `[y, x]`. -/
@[dlmf 19.29.E16]
theorem SymmetricReduction.reductionIntegral_cubic_recurrence {n : ℕ} (a b : Fin n → ℂ)
    {x y : ℝ} (hxy : y < x)
    {α β γ : Fin n} (hα : (α : ℕ) < 3) (hβ : (β : ℕ) < 3) (hγ : (γ : ℕ) < 3)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hslit : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x, a ε + b ε * t ∈ slitPlane) :
    b β * b γ * reductionIntegral 3 a b x y (unitVector α) =
      factorDet a b α β * factorDet a b α γ * reductionIntegral 3 a b x y (-unitVector α) +
        2 * b α * (cubicProduct a b x / (a α + b α * x) - cubicProduct a b y /
            (a α + b α * y)) := by
  -- the three radicands and their square roots
  set r : Fin n → ℝ → ℂ := fun ε t => linearRoot a b t ε with hr_def
  have hf : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x, a ε + b ε * t ∈ slitPlane := hslit
  have hne : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x, r ε t ≠ 0 := by
    intro ε hε t ht h
    exact slitPlane_ne_zero (hf ε hε t ht) ((cpow_eq_zero_iff _ _).mp h).1
  have hsq : ∀ ε : Fin n, ∀ t : ℝ, r ε t ^ 2 = a ε + b ε * t := fun ε t => linearRoot_sq a b t ε
  have hderiv : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x,
      HasDerivAt (r ε) (b ε / (2 * r ε t)) t := by
    intro ε hε t ht
    have hlin : HasDerivAt (fun t : ℝ => a ε + b ε * (t : ℂ)) (b ε) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (b ε)).const_add (a ε)
    have h := (Complex.hasStrictDerivAt_cpow_const (c := 1 / 2) (hf ε hε t ht)).hasDerivAt.comp
      t hlin
    have h0 := hne ε hε t ht
    refine h.congr_deriv ?_
    simp only [hr_def, linearRoot] at h0 ⊢
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg]
    field_simp
  have hcont : ∀ ε : Fin n, (ε : ℕ) < 3 → ContinuousOn (r ε) (Icc y x) :=
    fun ε hε t ht => (hderiv ε hε t ht).continuousAt.continuousWithinAt
  -- the product over the three radicand indices
  have hfilter : Finset.univ.filter (fun ε : Fin n => (ε : ℕ) < 3) = {α, β, γ} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro ε hε
      simp only [Finset.mem_insert, Finset.mem_singleton] at hε
      rcases hε with rfl | rfl | rfl <;> simpa
    · rw [Finset.card_insert_of_notMem (by simp [hαβ, hαγ]), Finset.card_pair hβγ]
      calc (Finset.univ.filter (fun ε : Fin n => (ε : ℕ) < 3)).card
          ≤ (Finset.range 3).card := Finset.card_le_card_of_injOn (fun ε => (ε : ℕ))
            (fun ε hε => by simpa using hε) (fun _ _ _ _ h => Fin.ext h)
        _ = 3 := Finset.card_range 3
  have hprod : ∀ (g : Fin n → ℂ), ∏ ε ∈ Finset.univ.filter (fun ε : Fin n => (ε : ℕ) < 3), g ε =
      g α * g β * g γ := by
    intro g
    rw [hfilter, Finset.prod_insert (by simp [hαβ, hαγ]), Finset.prod_pair hβγ, mul_assoc]
  -- the antiderivative and its derivative
  set G : ℝ → ℂ := fun t => r β t * r γ t / r α t with hG
  set D : ℝ → ℂ := fun t => ((b β / (2 * r β t)) * r γ t + r β t * (b γ / (2 * r γ t))) / r α t -
    r β t * r γ t * (b α / (2 * r α t)) / r α t ^ 2 with hD
  have hGd : ∀ t ∈ Icc y x, HasDerivAt G (D t) t := by
    intro t ht
    have := ((hderiv β hβ t ht).mul (hderiv γ hγ t ht)).div (hderiv α hα t ht) (hne α hα t ht)
    convert this using 1
    simp only [hD, Pi.mul_apply]
    have := hne α hα t ht
    have := hne β hβ t ht
    have := hne γ hγ t ht
    field_simp
  have hDc : ContinuousOn D (Icc y x) := by
    have hα' := hcont α hα; have hβ' := hcont β hβ; have hγ' := hcont γ hγ
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div ?_ hα' fun t ht => hne α hα t ht
      refine ((continuousOn_const.div (continuousOn_const.mul hβ') fun t ht => ?_).mul hγ').add
        (hβ'.mul (continuousOn_const.div (continuousOn_const.mul hγ') fun t ht => ?_))
      · exact mul_ne_zero two_ne_zero (hne β hβ t ht)
      · exact mul_ne_zero two_ne_zero (hne γ hγ t ht)
    · refine ContinuousOn.div ((hβ'.mul hγ').mul (continuousOn_const.div
        (continuousOn_const.mul hα') fun t ht => mul_ne_zero two_ne_zero (hne α hα t ht)))
        (hα'.pow 2) fun t ht => pow_ne_zero 2 (hne α hα t ht)
  have hFTC : ∫ t in Ioo y x, D t = G x - G y := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxy.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hGd t (by rwa [uIcc_of_le hxy.le] at ht))
      ((hDc.mono (by rw [uIcc_of_le hxy.le])).intervalIntegrable)
  -- the two integrands on `(y, x)`
  have hI1 : ∀ t ∈ Ioo y x, reductionIntegrand 3 a b (unitVector α) t =
      r α t ^ 2 * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹) := by
    intro t ht
    simp only [reductionIntegrand, unitVector, prod_pow_single (fun k => a k + b k * t), zpow_one]
    rw [hprod, hsq α t]
    simp only [hr_def, linearRoot, inv_cpow_half_eq_cpow_neg_half]
    ring
  have hI2 : ∀ t ∈ Ioo y x, reductionIntegrand 3 a b (-unitVector α) t =
      (r α t ^ 2)⁻¹ * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹) := by
    intro t ht
    have hneg : (-unitVector α : Fin n → ℤ) = Pi.single α (-1) := by
      funext k; simp [unitVector, Pi.single_apply]; split_ifs <;> simp
    simp only [reductionIntegrand, hneg, prod_pow_single (fun k => a k + b k * t), zpow_neg_one]
    rw [hprod, hsq α t]
    simp only [hr_def, linearRoot, inv_cpow_half_eq_cpow_neg_half]
    ring
  have hinv : ∀ ε : Fin n, (ε : ℕ) < 3 → ContinuousOn (fun t => (r ε t)⁻¹) (Icc y x) :=
    fun ε hε => (hcont ε hε).inv₀ fun t ht => hne ε hε t ht
  have hcI1 : ContinuousOn (fun t => r α t ^ 2 * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹))
      (Icc y x) :=
    ((hcont α hα).pow 2).mul (((hinv α hα).mul (hinv β hβ)).mul (hinv γ hγ))
  have hcI2 : ContinuousOn (fun t => (r α t ^ 2)⁻¹ * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹))
      (Icc y x) :=
    (((hcont α hα).pow 2).inv₀ fun t ht => pow_ne_zero 2 (hne α hα t ht)).mul
      (((hinv α hα).mul (hinv β hβ)).mul (hinv γ hγ))
  have hint1 : IntegrableOn (reductionIntegrand 3 a b (unitVector α)) (Ioo y x) :=
    (hcI1.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => (hI1 t ht).symm) measurableSet_Ioo
  have hint2 : IntegrableOn (reductionIntegrand 3 a b (-unitVector α)) (Ioo y x) :=
    (hcI2.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => (hI2 t ht).symm) measurableSet_Ioo
  -- the pointwise identity
  have hpt : ∀ t ∈ Ioo y x, b β * b γ * reductionIntegrand 3 a b (unitVector α) t -
      factorDet a b α β * factorDet a b α γ * reductionIntegrand 3 a b (-unitVector α) t =
        2 * b α * D t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 := hne α hα t ht'; have h2 := hne β hβ t ht'; have h3 := hne γ hγ t ht'
    rw [hI1 t ht, hI2 t ht]
    simp only [hD, factorDet]
    have sα := hsq α t; have sβ := hsq β t; have sγ := hsq γ t
    field_simp
    linear_combination (a α * b β * b γ + b α * b β * b γ * t - b α * b β * r γ t ^ 2 -
        b α * b γ * r β t ^ 2 + b β * b γ * r α t ^ 2) * sα +
      (-b α * (a α * b γ + b α * b γ * t - b α * r γ t ^ 2)) * sβ +
      (-b α * (a α * b β - a β * b α)) * sγ
  -- assemble
  have hxα : a α + b α * x ≠ 0 := slitPlane_ne_zero (hf α hα x ⟨hxy.le, le_rfl⟩)
  have hyα : a α + b α * y ≠ 0 := slitPlane_ne_zero (hf α hα y ⟨le_rfl, hxy.le⟩)
  have hGs : ∀ t ∈ Icc y x, cubicProduct a b t / (a α + b α * t) = G t := by
    intro t ht
    have h1 := hne α hα t ht
    rw [div_eq_iff (slitPlane_ne_zero (hf α hα t ht))]
    conv_rhs => rw [← hsq α t]
    simp only [cubicProduct, hprod, hG]
    simp only [hr_def, linearRoot] at h1 ⊢
    field_simp
  rw [hGs x ⟨hxy.le, le_rfl⟩, hGs y ⟨le_rfl, hxy.le⟩, ← hFTC, ← integral_const_mul,
    ← sub_eq_iff_eq_add', reductionIntegral, reductionIntegral, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hint1.const_mul _) (hint2.const_mul _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => hpt t ht

/-! ### §19.29(iii) Examples -/

/-- DLMF 19.29.19: with `Q_j(t) = a_j + b_j t²` positive for `0 ≤ y < t < x`, `∫_y^x dt / √(Q₁(t)
Q₂(t)) = R_F(U² + a₁b₂, U² + a₂b₁, U²)` (replaces (19.14.4)–(19.14.10)).
Stronger than DLMF, which additionally assumes `MeasureTheory.IntegrableOn (fun t => 1 / √((a₁
+ b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Set.Ioo y x) MeasureTheory.volume`. -/
@[dlmf 19.29.E19 "stronger than DLMF: redundant hypotheses omitted"]
theorem SymmetricReduction.quadratic_first' {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
     :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) :=
  integral_quadratic_product_eq_symmetricEllipticRF hy hxy hQ

set_option linter.unusedVariables false in
/-- DLMF 19.29.19: with `Q_j(t) = a_j + b_j t²` positive for `0 ≤ y < t < x`,
`∫_y^x dt / √(Q₁(t) Q₂(t)) = R_F(U² + a₁b₂, U² + a₂b₁, U²)` (replaces (19.14.4)–(19.14.10)). -/
@[dlmf 19.29.E19]
theorem SymmetricReduction.quadratic_first {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) := by
  exact SymmetricReduction.quadratic_first' (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (x := x) (y
    := y) (hy := hy) (hxy := hxy) (hQ := hQ)

/-- DLMF 19.29.19 for `0 < y` and both `Q_j` positive on `[y, x]` (proved): Carlson's
Exercise 9.8-3, `Carlson.integral_quadratic_mul_quadratic` of `lean-codes`, in DLMF's notation;
the arguments of `R_F` are positive (`quadraticPairU_args_pos`). -/
@[dlmf 19.29.E19]
theorem SymmetricReduction.quadratic_first_of_pos {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Icc y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) :=
  integral_quadratic_product_eq_symmetricEllipticRF_of_pos hy hxy hQ

/-- DLMF 19.29.20: with the hypotheses of (19.29.19) and `U ≠ 0`,
`∫_y^x t² dt / √(Q₁(t) Q₂(t)) = (1/3) a₁ a₂ R_D(U² + a₁b₂, U² + a₂b₁, U²) + xy/U`. -/
@[dlmf 19.29.E20]
theorem SymmetricReduction.quadratic_second {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x))
    (hU : quadraticPairU a₁ b₁ a₂ b₂ x y ≠ 0) :
    ((∫ t in Ioo y x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      1 / 3 * a₁ * a₂ * symmetricEllipticRD (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
          (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
              (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) +
        ((x * y / quadraticPairU a₁ b₁ a₂ b₂ x y : ℝ) : ℂ) := by
  sorry

/-- DLMF 19.29.21: with the hypotheses of (19.29.19), `U ≠ 0` and `y > 0` (needed for
convergence at `t = 0`),
`∫_y^x dt / (t² √(Q₁(t) Q₂(t))) = (1/3) b₁ b₂ R_D(U² + a₁b₂, U² + a₂b₁, U²) + (xyU)⁻¹`. -/
@[dlmf 19.29.E21]
theorem SymmetricReduction.quadratic_third {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))
      (Ioo y x))
    (hU : quadraticPairU a₁ b₁ a₂ b₂ x y ≠ 0) :
    ((∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) : ℝ) : ℂ) =
      1 / 3 * b₁ * b₂ * symmetricEllipticRD (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
          (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
              (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) +
        (((x * y * quadraticPairU a₁ b₁ a₂ b₂ x y)⁻¹ : ℝ) : ℂ) := by
  sorry

/-- DLMF 19.29.iii.p1: when both square roots in (19.29.22) vanish (`U = 0`), the integrals of
(19.29.20) and (19.29.21) are `R_G(a₁b₂, a₂b₁, 0)` times `-2/(b₁b₂)` and `-2/(a₁a₂)`, by
(19.27.8). Stated with `0 < y` (for the second integral) and `b₁ b₂ ≠ 0`, `a₁ a₂ ≠ 0`. -/
@[dlmf 19.29.iii]
theorem SymmetricReduction.quadratic_degenerate {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hy0 : (a₁ + b₁ * y ^ 2) * (a₂ + b₂ * y ^ 2) = 0)
    (hx0 : (a₁ + b₁ * x ^ 2) * (a₂ + b₂ * x ^ 2) = 0) (hb : b₁ * b₂ ≠ 0) (ha : a₁ * a₂ ≠ 0)
    (hint₁ : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x))
    (hint₂ : IntegrableOn (fun t => 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))
      (Ioo y x)) :
    ((∫ t in Ioo y x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
        -2 / (b₁ * b₂) * symmetricEllipticRG (a₁ * b₂ : ℝ) (a₂ * b₁ : ℝ) 0 ∧
      ((∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) : ℝ) : ℂ) =
        -2 / (a₁ * a₂) * symmetricEllipticRG (a₁ * b₂ : ℝ) (a₂ * b₁ : ℝ) 0 := by
  sorry

/-- DLMF 19.29.23 (the case `x = ∞` of (19.29.19), `U` found by taking the limit): for
`0 ≤ b ≤ y`, `0 < y`,
`∫_y^∞ dt / √((t² + a²)(t² - b²)) = R_F(y² + a², y² - b², y²)`. -/
@[dlmf 19.29.E23]
theorem SymmetricReduction.quadratic_infinite {a b y : ℝ} (hb : 0 ≤ b) (hby : b ≤ y) (hy : 0 < y) :
    ((∫ t in Ioi y, 1 / √((t ^ 2 + a ^ 2) * (t ^ 2 - b ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (y ^ 2 + a ^ 2 : ℝ) (y ^ 2 - b ^ 2 : ℝ) (y ^ 2 : ℝ) := by
  have h := integral_Ioi_quadratic_product_eq_symmetricEllipticRF (a₁ := a ^ 2) (b₁ := 1)
    (a₂ := -b ^ 2) (b₂ := 1) hy.le
    (fun t (ht : y < t) => ⟨by nlinarith [sq_nonneg a], by nlinarith⟩)
    (by norm_num)
  have e : (fun t : ℝ => 1 / √((t ^ 2 + a ^ 2) * (t ^ 2 - b ^ 2))) =
      fun t => 1 / √((a ^ 2 + 1 * t ^ 2) * (-b ^ 2 + 1 * t ^ 2)) := by
    funext t; ring_nf
  rw [e, h]
  congr 2 <;> ring

/-- DLMF 19.29.25: `S_j = (√Q_j(x) + √Q_j(y))² - h_j (x - y)²` for
`Q_j(t) = f_j + g_j t + h_j t²`. -/
@[expose,
  dlmf 19.29.E25]
def SymmetricReduction.quadraticS (f g h x y : ℝ) : ℝ :=
  (√(f + g * x + h * x ^ 2) + √(f + g * y + h * y ^ 2)) ^ 2 - h * (x - y) ^ 2

/-- DLMF 19.29.25: `D_{jl} = 2 f_j h_l + 2 h_j f_l - g_j g_l`. -/
@[expose,
  dlmf 19.29.E25]
def SymmetricReduction.quadraticD (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ) : ℝ := 2 * f₁ * h₂ + 2 * h₁ * f₂ - g₁ * g₂

/-- DLMF 19.29.24 with 19.29.25: the right side `4 R_F(U, U + D₁₂ + V, U + D₁₂ - V)` with
`(x - y)² U = S₁ S₂` and `V = √(D₁₂² - D₁₁ D₂₂)` (principal complex square root: the
variables of `R_F` are real and nonnegative unless both quadratics have real zeros and those of
`Q₁` interlace those of `Q₂`, 19.29.iii.p2). -/
@[expose,
  dlmf 19.29.E24, dlmf 19.29.E25]
def SymmetricReduction.quadraticRF (S₁ S₂ D₁₁ D₁₂ D₂₂ x y : ℝ) : ℂ :=
  4 * symmetricEllipticRF (S₁ * S₂ / (x - y) ^ 2 : ℝ)
    ((S₁ * S₂ / (x - y) ^ 2 + D₁₂ : ℝ) + ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ))
    ((S₁ * S₂ / (x - y) ^ 2 + D₁₂ : ℝ) - ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ))

/-- DLMF 19.29.24: for `Q_j(t) = f_j + g_j t + h_j t²` both positive on `(y, x)`,
`∫_y^x dt / √(Q₁(t) Q₂(t)) = 4 R_F(U, U + D₁₂ + V, U + D₁₂ - V)` with (19.29.25). -/
@[dlmf 19.29.E24]
theorem SymmetricReduction.two_quadratics {f₁ g₁ h₁ f₂ g₂ h₂ x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f₁ + g₁ * t + h₁ * t ^ 2 ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn
      (fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x,
        1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2)) : ℝ) : ℂ) =
      quadraticRF (quadraticS f₁ g₁ h₁ x y) (quadraticS f₂ g₂ h₂ x y)
        (quadraticD f₁ g₁ h₁ f₁ g₁ h₁) (quadraticD f₁ g₁ h₁ f₂ g₂ h₂)
        (quadraticD f₂ g₂ h₂ f₂ g₂ h₂) x y := by
  sorry

/-- Estimate under the stated parameter and domain assumptions: `0 ≤ c + d * x ∧ 0 ≤ c + d * y`. -/
private lemma linear_endpoints_nonneg {c d x y : ℝ} (hxy : y < x)
    (h : ∀ t ∈ Ioo y x, 0 < c + d * t) :
    0 ≤ c + d * x ∧ 0 ≤ c + d * y := by
  have hc : IsClosed {t : ℝ | 0 ≤ c + d * t} :=
    isClosed_le continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hsub : Icc y x ⊆ {t : ℝ | 0 ≤ c + d * t} := by
    rw [← closure_Ioo hxy.ne]
    exact hc.closure_subset_iff.mpr fun t ht => (h t ht).le
  exact ⟨hsub ⟨hxy.le, le_rfl⟩, hsub ⟨le_rfl, hxy.le⟩⟩

/-- DLMF 19.29.26: if `Q₁(t) = (a₁ + b₁ t)(a₂ + b₂ t)` with both linear factors positive on
`(y, x)` (hence on `[y, x]` nonnegative), then `S₁ = (X₁ Y₂ + Y₁ X₂)²`; the algebraic part
(proved): this agrees with `S₁` of (19.29.25) for `Q₁ = a₁a₂ + (a₁b₂ + a₂b₁) t + b₁b₂ t²`. -/
@[dlmf 19.29.E26]
theorem SymmetricReduction.quadraticS_linear_mul {a₁ b₁ a₂ b₂ x y : ℝ} (hx₁ : 0 ≤ a₁ + b₁ * x)
    (hx₂ : 0 ≤ a₂ + b₂ * x) (hy₁ : 0 ≤ a₁ + b₁ * y) (hy₂ : 0 ≤ a₂ + b₂ * y) :
    quadraticS (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) x y =
      (√(a₁ + b₁ * x) * √(a₂ + b₂ * y) + √(a₁ + b₁ * y) * √(a₂ + b₂ * x)) ^ 2 := by
  have e : ∀ t : ℝ, a₁ * a₂ + (a₁ * b₂ + a₂ * b₁) * t + b₁ * b₂ * t ^ 2 =
      (a₁ + b₁ * t) * (a₂ + b₂ * t) := fun t => by ring
  simp only [quadraticS, e, Real.sqrt_mul hx₁, Real.sqrt_mul hy₁]
  have s1 := Real.sq_sqrt hx₁; have s2 := Real.sq_sqrt hx₂
  have s3 := Real.sq_sqrt hy₁; have s4 := Real.sq_sqrt hy₂
  linear_combination (√(a₂ + b₂ * x) - √(a₂ + b₂ * y)) * (√(a₂ + b₂ * x) + √(a₂ + b₂ * y)) * s1 +
    (-√(a₁ + b₁ * y) ^ 2 + a₁ + b₁ * x) * s2 + (√(a₂ + b₂ * y) ^ 2 - a₂ - b₂ * x) * s3 +
    (-b₁ * (x - y)) * s4

/-- DLMF 19.29.26: for `Q₁(t) = (a₁ + b₁ t)(a₂ + b₂ t)`, both factors positive on `(y, x)`, and
`Q₂(t) = f₂ + g₂ t + h₂ t²` positive on `(y, x)`, (19.29.24) holds with
`S₁ = (X₁Y₂ + Y₁X₂)²`, `D₁₂ = 2a₁a₂h₂ + 2b₁b₂f₂ - (a₁b₂ + a₂b₁)g₂`, `D₁₁ = -(a₁b₂ - a₂b₁)²`.
Derived from (19.29.24). -/
@[dlmf 19.29.E26]
theorem SymmetricReduction.linear_linear_quadratic {a₁ b₁ a₂ b₂ f₂ g₂ h₂ x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ∧ 0 < a₂ + b₂ * t ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn
      (fun t => 1 / √((a₁ + b₁ * t) * (a₂ + b₂ * t) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x,
        1 / √((a₁ + b₁ * t) * (a₂ + b₂ * t) * (f₂ + g₂ * t + h₂ * t ^ 2)) : ℝ) : ℂ) =
      quadraticRF ((√(a₁ + b₁ * x) * √(a₂ + b₂ * y) + √(a₁ + b₁ * y) * √(a₂ + b₂ * x)) ^ 2)
        (quadraticS f₂ g₂ h₂ x y) (-(a₁ * b₂ - a₂ * b₁) ^ 2)
        (2 * a₁ * a₂ * h₂ + 2 * b₁ * b₂ * f₂ - (a₁ * b₂ + a₂ * b₁) * g₂)
        (quadraticD f₂ g₂ h₂ f₂ g₂ h₂) x y := by
  have e : ∀ t : ℝ, a₁ * a₂ + (a₁ * b₂ + a₂ * b₁) * t + b₁ * b₂ * t ^ 2 =
      (a₁ + b₁ * t) * (a₂ + b₂ * t) := fun t => by ring
  obtain ⟨hx₁, hy₁⟩ := linear_endpoints_nonneg hxy fun t ht => (hQ t ht).1
  obtain ⟨hx₂, hy₂⟩ := linear_endpoints_nonneg hxy fun t ht => (hQ t ht).2.1
  have H := SymmetricReduction.two_quadratics (f₁ := a₁ * a₂) (g₁ := a₁ * b₂ + a₂ * b₁)
      (h₁ := b₁ * b₂)
    (f₂ := f₂) (g₂ := g₂) (h₂ := h₂) hxy
    (fun t ht => ⟨by rw [e]; exact mul_pos (hQ t ht).1 (hQ t ht).2.1, (hQ t ht).2.2⟩)
    (by simpa only [e] using hint)
  rw [quadraticS_linear_mul hx₁ hx₂ hy₁ hy₂] at H
  have eD11 : quadraticD (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (a₁ * a₂) (a₁ * b₂ + a₂ * b₁)
      (b₁ * b₂) = -(a₁ * b₂ - a₂ * b₁) ^ 2 := by unfold quadraticD; ring
  have eD12 : quadraticD (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) f₂ g₂ h₂ =
      2 * a₁ * a₂ * h₂ + 2 * b₁ * b₂ * f₂ - (a₁ * b₂ + a₂ * b₁) * g₂ := by unfold quadraticD; ring
  rw [eD11, eD12] at H
  rw [← H]
  simp only [e]

/-- DLMF 19.29.27, the cubic case `a₂ = 1`, `b₂ = 0` of (19.29.26): for `a₁ + b₁ t` and
`Q₂(t) = f₂ + g₂ t + h₂ t²` positive on `(y, x)`, (19.29.24) holds with `S₁ = (X₁ + Y₁)²`,
`D₁₂ = 2a₁h₂ - b₁g₂`, `D₁₁ = -b₁²`. -/
@[dlmf 19.29.E27]
theorem SymmetricReduction.linear_quadratic {a₁ b₁ f₂ g₂ h₂ x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn (fun t => 1 / √((a₁ + b₁ * t) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t) * (f₂ + g₂ * t + h₂ * t ^ 2)) : ℝ) : ℂ) =
      quadraticRF ((√(a₁ + b₁ * x) + √(a₁ + b₁ * y)) ^ 2) (quadraticS f₂ g₂ h₂ x y) (-b₁ ^ 2)
        (2 * a₁ * h₂ - b₁ * g₂) (quadraticD f₂ g₂ h₂ f₂ g₂ h₂) x y := by
  have H := SymmetricReduction.linear_linear_quadratic (a₁ := a₁) (b₁ := b₁) (a₂ := 1) (b₂ := 0)
    (f₂ := f₂) (g₂ := g₂) (h₂ := h₂) hxy
    (fun t ht => ⟨(hQ t ht).1, by norm_num, (hQ t ht).2⟩) (by simpa using hint)
  simp only [zero_mul, add_zero, mul_one, Real.sqrt_one, mul_zero, one_mul,
    zero_add] at H
  rw [H]
  congr 1
  ring

/-- DLMF 19.29.28 with 19.29.29: for `0 ≤ a ≤ y < x`,
`∫_y^x dt / √(t³ - a³) = 4 R_F(U, U - 3a + 2√3 a, U - 3a - 2√3 a)`, where
`(x - y)² U = (√(x - a) + √(y - a))² ((ξ + η)² - (x - y)²)`, `ξ = √(x² + ax + a²)`,
`η = √(y² + ay + a²)`. DLMF allows `a = y = 0`, where the integral diverges; `0 < y` is
assumed. -/
@[dlmf 19.29.E28, dlmf 19.29.E29]
theorem SymmetricReduction.cube_difference {a x y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hy : 0 < y)
    (hxy : y < x) :
    ((∫ t in Ioo y x, 1 / √(t ^ 3 - a ^ 3) : ℝ) : ℂ) =
      4 * symmetricEllipticRF ((√(x - a) + √(y - a)) ^ 2 *
            ((√(x ^ 2 + a * x + a ^ 2) + √(y ^ 2 + a * y + a ^ 2)) ^ 2 - (x - y) ^ 2) /
              (x - y) ^ 2 : ℝ)
        ((√(x - a) + √(y - a)) ^ 2 *
            ((√(x ^ 2 + a * x + a ^ 2) + √(y ^ 2 + a * y + a ^ 2)) ^ 2 - (x - y) ^ 2) /
              (x - y) ^ 2 - 3 * a + 2 * √3 * a : ℝ)
        ((√(x - a) + √(y - a)) ^ 2 *
            ((√(x ^ 2 + a * x + a ^ 2) + √(y ^ 2 + a * y + a ^ 2)) ^ 2 - (x - y) ^ 2) /
              (x - y) ^ 2 - 3 * a - 2 * √3 * a : ℝ) := by
  sorry

/-- DLMF 19.29.31: `(x - y)² U = (√Q(x²) + √Q(y²))² - h (x² - y²)²`, `Q(s) = f + g s + h s²`. -/
@[expose,
  dlmf 19.29.E31]
def SymmetricReduction.biquadraticU (f g h x y : ℝ) : ℝ :=
  ((√(f + g * x ^ 2 + h * x ^ 4) + √(f + g * y ^ 2 + h * y ^ 4)) ^ 2 -
    h * (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2

/-- DLMF 19.29.30: if `Q(t²) = f + g t² + h t⁴` is positive and monotonic for `y < t < x`, then
`∫_y^x dt / √Q(t²) = 2 R_F(U, U - g + 2√(fh), U - g - 2√(fh))` with (19.29.31) (`√(fh)` the
principal complex square root). -/
@[dlmf 19.29.E30]
theorem SymmetricReduction.biquadratic {f g h x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f + g * t ^ 2 + h * t ^ 4)
    (hmono : MonotoneOn (fun t => f + g * t ^ 2 + h * t ^ 4) (Ioo y x) ∨
      AntitoneOn (fun t => f + g * t ^ 2 + h * t ^ 4) (Ioo y x))
    (hint : IntegrableOn (fun t => 1 / √(f + g * t ^ 2 + h * t ^ 4)) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (biquadraticU f g h x y : ℝ)
        ((biquadraticU f g h x y - g : ℝ) + 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ))
        ((biquadraticU f g h x y - g : ℝ) - 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
  sorry

/-- DLMF 19.29.32 with 19.29.33: for `0 ≤ y < x` (DLMF: `0 ≤ y ≤ x`; `x = y` is excluded since
`U` is then undefined) and `a ≠ 0` or `y > 0` (convergence),
`∫_y^x dt / √(t⁴ + a⁴) = 2 R_F(U, U + 2a², U - 2a²)`,
`(x - y)² U = (√(x⁴ + a⁴) + √(y⁴ + a⁴))² - (x² - y²)²`. -/
@[dlmf 19.29.E32, dlmf 19.29.E33]
theorem SymmetricReduction.quartic_plus {a x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (ha : a ≠ 0 ∨ 0 < y) :
    ((∫ t in Ioo y x, 1 / √(t ^ 4 + a ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (((√(x ^ 4 + a ^ 4) + √(y ^ 4 + a ^ 4)) ^ 2 - (x ^ 2 - y ^ 2) ^ 2) /
            (x - y) ^ 2 : ℝ)
        (((√(x ^ 4 + a ^ 4) + √(y ^ 4 + a ^ 4)) ^ 2 - (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2 +
          2 * a ^ 2 : ℝ)
        (((√(x ^ 4 + a ^ 4) + √(y ^ 4 + a ^ 4)) ^ 2 - (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2 -
          2 * a ^ 2 : ℝ) := by
  have hpos : ∀ t ∈ Ioo y x, 0 < a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4 := by
    intro t ht
    have : 0 < t := lt_of_le_of_lt hy ht.1
    positivity
  have hmono : MonotoneOn (fun t : ℝ => a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4) (Ioo y x) := by
    intro s hs t _ hst
    have : 0 ≤ s := hy.trans hs.1.le
    simp only [zero_mul, add_zero, one_mul]
    gcongr
  have hcont : ContinuousOn (fun t : ℝ => 1 / √(a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4)) (Icc y x) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
    have : 0 < a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4 := by
      rcases ha with ha | ha
      · have := pow_pos (pow_pos (abs_pos.mpr ha) 2) 2
        rw [← pow_mul, pow_abs] at this
        have := abs_nonneg (a ^ 4)
        have h4 : |a ^ 4| = a ^ 4 := abs_of_nonneg (by positivity)
        have : 0 ≤ t ^ 4 := by have : 0 ≤ t := hy.trans ht.1; positivity
        nlinarith
      · have : 0 < t := ha.trans_le ht.1
        positivity
    exact (Real.sqrt_pos.mpr this).ne'
  have H := SymmetricReduction.biquadratic (f := a ^ 4) (g := 0) (h := 1) hxy hpos (Or.inl hmono)
    ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  have hs : ((a ^ 4 * 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((a ^ 2 : ℝ) : ℂ) := by
    rw [Carlson.ofReal_cpow_half (by positivity), show a ^ 4 * 1 = (a ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg a)]
  have e' : ∀ t : ℝ, a ^ 4 + 0 * t ^ 2 + t ^ 4 = t ^ 4 + a ^ 4 := fun t => by ring
  simp only [biquadraticU, hs, one_mul, sub_zero, e'] at H
  rw [H]
  push_cast
  ring_nf

end DLMF.EllipticIntegrals
