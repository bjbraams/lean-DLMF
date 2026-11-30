/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Selberg integrands, cubes and Aomoto's integrals (AAR §8.1)

## Main definitions

* `selbergIntegrand`, `selbergIntegral`: the Selberg integrand on `[0,1]^n` and the Selberg integral
  as a function of its parameters.
* `unitCube`: the closed unit cube `[0,1]ⁿ`.
* `selbergWeight`, `selbergWeightReal`: the complex weight `x^{a-1}(1-x)^{b-1}` and the real
  product weight `∏ tᵢ^{α-1}(1-tᵢ)^{β-1}`.
* `vandermondeAbsPow`, `vandermondeSq`, `linearFactorAbsPow`: the Vandermonde factor
  `∏_{i<j} |tᵢ - tⱼ|^{2c}`, the squared Vandermonde product and `∏ⱼ |x - yⱼ|^{2c}`.
* `integrationByPartsF`, `integrationByPartsD`, `integrationByPartsBound`: the function, derivative
  and majorant of the one-variable integration by parts.
* `monomialProduct`, `aomotoIntegral`, `aomotoFactor`: the monomials `∏_{i∈S} tᵢ`, Aomoto's
  integrals and the ratio in Aomoto's formula.
* `reflectUnitCube`: the reflection `t ↦ 1 - t` of the unit cube.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.Selberg

/-- The Selberg integrand `Φ(t) = ∏ᵢ tᵢ^{a-1}(1-tᵢ)^{b-1} ∏_{i<j} |tᵢ - tⱼ|^{2c}` on `[0,1]ⁿ`
(AAR §8.1, DLMF 5.14.4), with principal complex powers of the nonnegative reals `tᵢ`, `1 - tᵢ`
and `|tᵢ - tⱼ|`. -/
@[expose]
def selbergIntegrand (n : ℕ) (a b c : ℂ) (t : Fin n → ℝ) : ℂ :=
  (∏ i : Fin n, (t i : ℂ) ^ (a - 1) * (1 - (t i : ℂ)) ^ (b - 1)) *
    ∏ i : Fin n, ∏ j : Fin n,
      if i.val < j.val then ((abs (t i - t j) : ℝ) : ℂ) ^ (2 * c) else 1

/-- The defining formula of `selbergIntegrand`. -/
theorem selbergIntegrand_def (n : ℕ) (a b c : ℂ) (t : Fin n → ℝ) :
    selbergIntegrand n a b c t =
      (∏ i : Fin n, (t i : ℂ) ^ (a - 1) * (1 - (t i : ℂ)) ^ (b - 1)) *
        ∏ i : Fin n, ∏ j : Fin n,
          if i.val < j.val then ((abs (t i - t j) : ℝ) : ℂ) ^ (2 * c) else 1 := rfl

/-- The closed unit cube `[0,1]ⁿ`. -/
abbrev unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

/-- The one-variable Selberg weight `x^{a-1}(1-x)^{b-1}`. -/
@[expose]
def selbergWeight (a b : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1)

/-- The defining formula of `selbergWeight`. -/
theorem selbergWeight_def (a b : ℂ) (x : ℝ) :
    selbergWeight a b x =
      (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1) := rfl

/-- The Vandermonde factor `∏_{i<j} |tᵢ - tⱼ|^{2c}`. -/
@[expose]
def vandermondeAbsPow (n : ℕ) (c : ℂ) (t : Fin n → ℝ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, if i.val < j.val then ((|t i - t j| : ℝ) : ℂ) ^ (2 * c) else 1

/-- The defining formula of `vandermondeAbsPow`. -/
theorem vandermondeAbsPow_def (n : ℕ) (c : ℂ) (t : Fin n → ℝ) :
    vandermondeAbsPow n c t =
      ∏ i : Fin n, ∏ j : Fin n, if i.val < j.val then ((|t i - t j| : ℝ) : ℂ) ^ (2 * c) else 1
    := rfl

/-- The product of linear factors `∏ⱼ |x - yⱼ|^{2c}`. -/
@[expose]
def linearFactorAbsPow {n : ℕ} (y : Fin n → ℝ) (c : ℂ) (x : ℝ) : ℂ :=
  ∏ j : Fin n, ((|x - y j| : ℝ) : ℂ) ^ (2 * c)

/-- The defining formula of `linearFactorAbsPow`. -/
theorem linearFactorAbsPow_def {n : ℕ} (y : Fin n → ℝ) (c : ℂ) (x : ℝ) :
    linearFactorAbsPow y c x =
      ∏ j : Fin n, ((|x - y j| : ℝ) : ℂ) ^ (2 * c) := rfl

/-- The function `x^α (1-x)^β ∏ⱼ |x - yⱼ|^{2c}` differentiated in the one-variable integration by
parts of AAR §8.1. -/
@[expose]
def integrationByPartsF {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ α * (1 - (x : ℂ)) ^ β * linearFactorAbsPow y c x

/-- The defining formula of `integrationByPartsF`. -/
theorem integrationByPartsF_def {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) (x : ℝ) :
    integrationByPartsF y α β c x =
      (x : ℂ) ^ α * (1 - (x : ℂ)) ^ β * linearFactorAbsPow y c x := rfl

/-- The derivative of `integrationByPartsF y α β c` off the points `yⱼ`:
`(α x^{α-1}(1-x)^β - β x^α (1-x)^{β-1}) ∏ⱼ |x - yⱼ|^{2c}
  + x^α (1-x)^β (∑ⱼ 2c/(x - yⱼ)) ∏ⱼ |x - yⱼ|^{2c}`. -/
@[expose]
def integrationByPartsD {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) (x : ℝ) : ℂ :=
  (α * (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ β - β * (x : ℂ) ^ α * (1 - (x : ℂ)) ^ (β - 1)) *
      linearFactorAbsPow y c x +
    (x : ℂ) ^ α * (1 - (x : ℂ)) ^ β *
        ((∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) * linearFactorAbsPow y c x)

/-- The defining formula of `integrationByPartsD`. -/
theorem integrationByPartsD_def {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) (x : ℝ) :
    integrationByPartsD y α β c x =
      (α * (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ β - β * (x : ℂ) ^ α * (1 - (x : ℂ)) ^ (β - 1)) *
          linearFactorAbsPow y c x +
        (x : ℂ) ^ α * (1 - (x : ℂ)) ^ β *
            ((∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) * linearFactorAbsPow y c x) := rfl

/-- The majorant `‖α‖ x^{ℜα-1} + ‖β‖ (1-x)^{ℜβ-1} + 2n‖c‖` (the middle term omitted when
`β = 0`) used to bound `integrationByPartsD` independently of `y`. -/
@[expose]
def integrationByPartsBound (n : ℕ) (α β c : ℂ) (x : ℝ) : ℝ :=
  ‖α‖ * x ^ (α.re - 1) + (if β = 0 then 0 else ‖β‖ * (1 - x) ^ (β.re - 1)) + n * (2 * ‖c‖)

/-- The defining formula of `integrationByPartsBound`. -/
theorem integrationByPartsBound_def (n : ℕ) (α β c : ℂ) (x : ℝ) :
    integrationByPartsBound n α β c x =
      ‖α‖ * x ^ (α.re - 1) + (if β = 0 then 0 else ‖β‖ * (1 - x) ^ (β.re - 1)) + n * (2 * ‖c‖)
    := rfl

/-- The monomial `∏_{i ∈ S} tᵢ`. -/
@[expose]
def monomialProduct {N : ℕ} (S : Finset (Fin N)) (t : Fin N → ℝ) : ℂ := ∏ i ∈ S, (t i : ℂ)

/-- The defining formula of `monomialProduct`. -/
theorem monomialProduct_def {N : ℕ} (S : Finset (Fin N)) (t : Fin N → ℝ) :
    monomialProduct S t =
      ∏ i ∈ S, (t i : ℂ) := rfl

/-- Aomoto's integral `∫_{[0,1]ⁿ} ∏_{i ∈ S} tᵢ Φ(t) dt` (AAR §8.1), with `Φ` the Selberg
integrand. -/
@[expose]
def aomotoIntegral (N : ℕ) (a b c : ℂ) (S : Finset (Fin N)) : ℂ :=
  ∫ t in unitCube N, monomialProduct S t * selbergIntegrand N a b c t

/-- The defining formula of `aomotoIntegral`. -/
theorem aomotoIntegral_def (N : ℕ) (a b c : ℂ) (S : Finset (Fin N)) :
    aomotoIntegral N a b c S =
      ∫ t in unitCube N, monomialProduct S t * selbergIntegrand N a b c t := rfl

/-- The preimage of `S` under `Fin.succ`. -/
@[expose]
def preimageSucc {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.succ ∈ S

/-- The defining formula of `preimageSucc`. -/
theorem preimageSucc_def {n : ℕ} (S : Finset (Fin (n + 1))) :
    preimageSucc S =
      Finset.univ.filter fun j => j.succ ∈ S := rfl

/-- The initial segment `{i | i < m}`. -/
@[expose]
def initialSegment (N m : ℕ) : Finset (Fin N) := Finset.univ.filter fun i => i.val < m

/-- The defining formula of `initialSegment`. -/
theorem initialSegment_def (N m : ℕ) :
    initialSegment N m =
      Finset.univ.filter fun i => i.val < m := rfl

/-- The ratio `(a + (N-1-j)c) / (a + b + (2N-2-j)c)` in Aomoto's formula (AAR Theorem 8.1.1). -/
@[expose]
def aomotoFactor (N : ℕ) (a b c : ℂ) (j : ℕ) : ℂ :=
  (a + ((N - 1 - j : ℕ) : ℂ) * c) / (a + b + ((2 * N - 2 - j : ℕ) : ℂ) * c)

/-- The defining formula of `aomotoFactor`. -/
theorem aomotoFactor_def (N : ℕ) (a b c : ℂ) (j : ℕ) :
    aomotoFactor N a b c j =
      (a + ((N - 1 - j : ℕ) : ℂ) * c) / (a + b + ((2 * N - 2 - j : ℕ) : ℂ) * c) := rfl

/-- The Selberg integral `S_N(a, b, c) = ∫_{[0,1]^N} Φ(t) dt` (AAR §8.1, DLMF 5.14.4), as the
Bochner integral (hence `0` where the integrand is not integrable). -/
@[expose]
def selbergIntegral (N : ℕ) (a b c : ℂ) : ℂ := ∫ t in unitCube N, selbergIntegrand N a b c t

/-- The defining formula of `selbergIntegral`. -/
theorem selbergIntegral_def (N : ℕ) (a b c : ℂ) :
    selbergIntegral N a b c =
      ∫ t in unitCube N, selbergIntegrand N a b c t := rfl

/-- The reflection `t ↦ 1 - t` of the unit cube. -/
@[expose]
def reflectUnitCube {N : ℕ} (t : Fin N → ℝ) : Fin N → ℝ := fun i => 1 - t i

/-- The defining formula of `reflectUnitCube`. -/
theorem reflectUnitCube_def {N : ℕ} (t : Fin N → ℝ) :
    reflectUnitCube t =
      fun i => 1 - t i := rfl

/-- The squared Vandermonde product `∏_{i<j} (tᵢ - tⱼ)²`. -/
@[expose]
def vandermondeSq (N : ℕ) (t : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N, if i.val < j.val then (t i - t j) ^ 2 else 1

/-- The defining formula of `vandermondeSq`. -/
theorem vandermondeSq_def (N : ℕ) (t : Fin N → ℝ) :
    vandermondeSq N t =
      ∏ i : Fin N, ∏ j : Fin N, if i.val < j.val then (t i - t j) ^ 2 else 1 := rfl

/-- The real product weight `∏ tᵢ^{α-1}(1-tᵢ)^{β-1}` (real powers). -/
@[expose]
def selbergWeightReal (N : ℕ) (α β : ℝ) (t : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, t i ^ (α - 1) * (1 - t i) ^ (β - 1)

/-- The defining formula of `selbergWeightReal`. -/
theorem selbergWeightReal_def (N : ℕ) (α β : ℝ) (t : Fin N → ℝ) :
    selbergWeightReal N α β t =
      ∏ i : Fin N, t i ^ (α - 1) * (1 - t i) ^ (β - 1) := rfl

end DLMF.Selberg
