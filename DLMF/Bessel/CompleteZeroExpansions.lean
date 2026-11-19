/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LogarithmicAsymptotics
public import DLMF.Bessel.ZeroAsymptotics
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
public import Mathlib.RingTheory.PowerSeries.Derivative
import DLMFMathlib.Analysis.Asymptotics.McMahonCoefficients

/-!
# Complete McMahon expansions with effective formal coefficients

Olver, *Asymptotics and Special Functions*, Chapter 7, §6.5 and §7,
pp. 247–249, synopsis O-7.11. The formal phase is the zero-constant
primitive of `(P Q'-Q P')/(P²+Q²)`, hence `atan(Q/P)` as a formal germ.
Generic McMahon reversion then determines every zero correction coefficient.
Both enumerations are complete; Y indexing is continued from order one half
on the component `nu>-1/2`, where no positive zero disappears at the origin.
-/

public noncomputable section

open Complex Filter Asymptotics PowerSeries
open scoped Real Topology

namespace DLMF.Bessel

/-- The even formal Hankel amplitude `P`, including its unit constant coefficient.
Olver, Chapter 7, §6.5, synopsis O-7.11. -/
@[expose]
def hankelCosineSeries (ν : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n % 2 = 0 then (-1 : ℂ) ^ (n / 2) * largeArgumentCoefficient ν n
    else 0

/-- The odd formal Hankel amplitude `Q`.
Olver, Chapter 7, §6.5, synopsis O-7.11. -/
@[expose]
def hankelSineSeries (ν : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n % 2 = 1 then
    (-1 : ℂ) ^ ((n - 1) / 2) * largeArgumentCoefficient ν n else 0

/-- The actual zero-constant arctangent phase coefficient algorithm, formed by a
formal derivative and primitive. No analytic sum of this generally divergent series
is used. Olver, Chapter 7, §6.5, synopsis O-7.11. -/
@[expose]
def besselZeroPhaseSeries (ν : ℂ) : ℂ⟦X⟧ :=
  let P := hankelCosineSeries ν
  let Q := hankelSineSeries ν
  PowerSeries.mk fun n => if n = 0 then 0 else
    PowerSeries.coeff (n - 1)
      ((P * PowerSeries.derivative Q - Q * PowerSeries.derivative P) * (P ^ 2 + Q ^ 2)⁻¹) /
      (n : ℂ)

/-- The complete correction series obtained by formal McMahon inversion of the actual
Bessel tangent equation. Olver, Chapter 7, §6.5, synopsis O-7.11. -/
@[expose]
def besselZeroCorrectionSeries (ν : ℂ) : ℂ⟦X⟧ := mcMahonSeries (besselZeroPhaseSeries ν)

/-- The even Hankel coefficient formula. -/
theorem hankelCosineSeries_def (ν : ℂ) : hankelCosineSeries ν =
    PowerSeries.mk (fun n => if n % 2 = 0 then
      (-1 : ℂ) ^ (n / 2) * largeArgumentCoefficient ν n else 0) := rfl

/-- The odd Hankel coefficient formula. -/
theorem hankelSineSeries_def (ν : ℂ) : hankelSineSeries ν =
    PowerSeries.mk (fun n => if n % 2 = 1 then
      (-1 : ℂ) ^ ((n - 1) / 2) * largeArgumentCoefficient ν n else 0) := rfl

/-- The explicit formal phase derivative and primitive. -/
theorem besselZeroPhaseSeries_def (ν : ℂ) : besselZeroPhaseSeries ν =
    let P := hankelCosineSeries ν
    let Q := hankelSineSeries ν
    PowerSeries.mk (fun n => if n = 0 then 0 else
      PowerSeries.coeff (n - 1)
        ((P * PowerSeries.derivative Q - Q * PowerSeries.derivative P) * (P ^ 2 + Q ^ 2)⁻¹) /
        (n : ℂ)) := rfl

/-- The defining complete reversion algorithm. -/
theorem besselZeroCorrectionSeries_def (ν : ℂ) :
    besselZeroCorrectionSeries ν = mcMahonSeries (besselZeroPhaseSeries ν) := rfl

/-- The first four coefficients of the formal Bessel tangent phase, obtained from
`(P Q′ - Q P′)/(P² + Q²)` and its zero-constant primitive. -/
theorem coeff_besselZeroPhaseSeries_le_three (ν : ℂ) :
    ![coeff 0 (besselZeroPhaseSeries ν), coeff 1 (besselZeroPhaseSeries ν),
      coeff 2 (besselZeroPhaseSeries ν), coeff 3 (besselZeroPhaseSeries ν)] =
      ![0, largeArgumentCoefficient ν 1, 0,
        -largeArgumentCoefficient ν 3 + largeArgumentCoefficient ν 1 *
          largeArgumentCoefficient ν 2 - largeArgumentCoefficient ν 1 ^ 3 / 3] := by
  let P := hankelCosineSeries ν
  let Q := hankelSineSeries ν
  let V := (P ^ 2 + Q ^ 2)⁻¹
  have hP0 : coeff 0 P = 1 := by simp [P, hankelCosineSeries]
  have hP1 : coeff 1 P = 0 := by simp [P, hankelCosineSeries]
  have hP2 : coeff 2 P = -largeArgumentCoefficient ν 2 := by simp [P, hankelCosineSeries]
  have hQ0 : coeff 0 Q = 0 := by simp [Q, hankelSineSeries]
  have hQ1 : coeff 1 Q = largeArgumentCoefficient ν 1 := by simp [Q, hankelSineSeries]
  have hQ2 : coeff 2 Q = 0 := by simp [Q, hankelSineSeries]
  have hQ3 : coeff 3 Q = -largeArgumentCoefficient ν 3 := by simp [Q, hankelSineSeries]
  have hU0 : constantCoeff (P ^ 2 + Q ^ 2) ≠ 0 := by
    simp only [map_add, map_pow, ← coeff_zero_eq_constantCoeff_apply, hP0, hQ0]
    norm_num
  have hV0 : coeff 0 V = 1 := by
    dsimp only [V]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, map_add, map_pow, map_pow]
    simp only [← coeff_zero_eq_constantCoeff_apply, hP0, hQ0]
    norm_num
  have hmul : V * (P ^ 2 + Q ^ 2) = 1 := PowerSeries.inv_mul_cancel _ hU0
  have hV1 : coeff 1 V = 0 := by
    have he := congrArg (coeff 1) hmul
    simp [coeff_mul, pow_two, Finset.Nat.antidiagonal_succ, hP0, hP1, hQ0, hQ1, hV0] at he
    exact he
  have hV2 : coeff 2 V = 2 * largeArgumentCoefficient ν 2 -
      largeArgumentCoefficient ν 1 ^ 2 := by
    have he := congrArg (coeff 2) hmul
    simp [coeff_mul, pow_two, Finset.Nat.antidiagonal_succ, hP0, hP1, hP2,
      hQ0, hQ1, hQ2, hV0, hV1] at he
    linear_combination he
  have hphase (n : ℕ) : coeff n (besselZeroPhaseSeries ν) =
      if n = 0 then 0 else coeff (n - 1) ((P * derivative Q - Q * derivative P) * V) /
        (n : ℂ) := by simp only [besselZeroPhaseSeries, coeff_mk, P, Q, V]
  ext i
  fin_cases i <;>
    simp [hphase, coeff_mul, coeff_derivative, Finset.Nat.antidiagonal_succ,
      hP0, hP1, hP2, hQ0, hQ1, hQ2, hQ3, hV0, hV1, hV2]
  ring


/-- The first four correction coefficients recover the printed McMahon terms.
Olver, Chapter 7, §6.5, (6.03), pp. 247–248, synopsis O-7.11. -/
theorem coeff_besselZeroCorrectionSeries_le_three (ν : ℂ) :
    ![PowerSeries.coeff 0 (besselZeroCorrectionSeries ν),
      PowerSeries.coeff 1 (besselZeroCorrectionSeries ν),
      PowerSeries.coeff 2 (besselZeroCorrectionSeries ν),
      PowerSeries.coeff 3 (besselZeroCorrectionSeries ν)] =
      ![0, -(4 * ν ^ 2 - 1) / 8, 0,
        -4 * (4 * ν ^ 2 - 1) * (28 * ν ^ 2 - 31) / (3 * 8 ^ 3)] := by
  have hp := coeff_besselZeroPhaseSeries_le_three ν
  have hp0 : coeff 0 (besselZeroPhaseSeries ν) = 0 := by
    simpa using congrFun hp (0 : Fin 4)
  have hp1 : coeff 1 (besselZeroPhaseSeries ν) = largeArgumentCoefficient ν 1 := by
    simpa using congrFun hp (1 : Fin 4)
  have hp2 : coeff 2 (besselZeroPhaseSeries ν) = 0 := by
    simpa using congrFun hp (2 : Fin 4)
  have hp3 : coeff 3 (besselZeroPhaseSeries ν) = -largeArgumentCoefficient ν 3 +
      largeArgumentCoefficient ν 1 * largeArgumentCoefficient ν 2 -
        largeArgumentCoefficient ν 1 ^ 3 / 3 := by
    simpa using congrFun hp (3 : Fin 4)
  have hs := mcMahonSeries_coeff_le_two (besselZeroPhaseSeries ν)
  have h0 : coeff 0 (besselZeroCorrectionSeries ν) = 0 := by
    simpa only [besselZeroCorrectionSeries, hp0, neg_zero] using hs.1
  have h1 : coeff 1 (besselZeroCorrectionSeries ν) = -largeArgumentCoefficient ν 1 := by
    simpa only [besselZeroCorrectionSeries, hp1] using hs.2.1
  have h2 : coeff 2 (besselZeroCorrectionSeries ν) = 0 := by
    simpa only [besselZeroCorrectionSeries, hp0, hp1, hp2, zero_mul, neg_zero,
      sub_zero, add_zero] using hs.2.2
  have h3 := mcMahonSeries_coeff_three (besselZeroPhaseSeries ν)
  ext i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceFinMk, h0, h1, h2]
  · norm_num [largeArgumentCoefficient_succ, largeArgumentCoefficient_zero]
    ring
  · rw [besselZeroCorrectionSeries, h3, hp0, hp1, hp2, hp3]
    norm_num [largeArgumentCoefficient_succ, largeArgumentCoefficient_zero]
    ring

/-- The full all-orders J-zero expansion for its complete ordered positive enumeration.
Olver, Chapter 7, §6.5, pp. 247–248, synopsis O-7.11. -/
theorem Real.hasAsymptoticPowerSeries_besselJ_positive_zeros {ν : ℝ} (hν : -1 < ν)
    (j : ℕ → ℝ) (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (besselJ ν x = 0 ↔ ∃ n, j n = x))
    (hjlim : Tendsto j atTop atTop) :
    let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
    HasAsymptoticPowerSeries atTop (fun n => (β n : ℂ)⁻¹)
      (besselZeroCorrectionSeries ν) (fun n => ((j n - β n : ℝ) : ℂ)) := by
  sorry

/-- The full all-orders Y-zero expansion with its source-continuous positive indexing.
The range `nu>-1/2` is the complete positive-zero component containing `nu=1/2`.
Olver, Chapter 7, §§6.5–7.3, pp. 247–249, synopsis O-7.11. -/
theorem Real.hasAsymptoticPowerSeries_besselY_positive_zeros {ν : ℝ} (hν : -1 / 2 < ν)
    (y : ℕ → ℝ) (hypos : ∀ n, 0 < y n) (hymono : StrictMono y)
    (hyrange : ∀ x : ℝ, 0 < x → (besselY ν x = 0 ↔ ∃ n, y n = x))
    (hylim : Tendsto y atTop atTop) :
    let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 3 / 4) * Real.pi
    HasAsymptoticPowerSeries atTop (fun n => (β n : ℂ)⁻¹)
      (besselZeroCorrectionSeries ν) (fun n => ((y n - β n : ℝ) : ℂ)) := by
  sorry

end DLMF.Bessel
