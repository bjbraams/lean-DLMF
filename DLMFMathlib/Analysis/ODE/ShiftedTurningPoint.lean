/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.Deriv.Mul
import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive

/-!
# Formal Airy expansions with a displaced argument

The two formal residuals are explicit power series in `h=1/u`, with coefficients
analytic functions of the turning-point variable. Their vanishing is the triangular
coefficient algorithm after using the Airy equation. This formal construction does
not assert a uniform asymptotic remainder theorem.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
§11, (11.01)–(11.08), pp. 426–429.
-/

@[expose] public noncomputable section

open Set
open scoped Topology

namespace ODE

/-- The removable displacement `Phi=(1/2)*integral_0^1 t^(-1/2)*phi(t*z) dt`.
Olver, Chapter 11, (11.03), p. 427. -/
def turningPointDisplacement (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  MeasureTheory.weightedRayPrimitive (-1 / 2) φ z / 2

/-- The defining weighted integral of the displacement. -/
theorem turningPointDisplacement_def (φ : ℂ → ℂ) (z : ℂ) :
    turningPointDisplacement φ z = MeasureTheory.weightedRayPrimitive (-1 / 2) φ z / 2 := rfl

/-- The displacement is analytic, including zero, and solves the exact linear
normalizing equation. Olver, Chapter 11, (11.03), p. 427. -/
theorem analytic_turningPointDisplacement {D : Set ℂ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ D) :
    AnalyticOnNhd ℂ (turningPointDisplacement φ) D ∧
      ∀ z ∈ D, turningPointDisplacement φ z + 2 * z * deriv (turningPointDisplacement φ) z =
        φ z := by
  have hI := MeasureTheory.analyticOnNhd_weightedRayPrimitive
    (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hφ
  have hA : AnalyticOnNhd ℂ (turningPointDisplacement φ) D := fun z hz =>
    (hI z hz).div_const
  refine ⟨hA, fun z hz => ?_⟩
  have he := MeasureTheory.weightedRayPrimitive_complex_differential_equation
    (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hφ hz
  rw [show (((-1 / 2 : ℝ) + 1 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at he
  have hd : deriv (turningPointDisplacement φ) z =
      deriv (MeasureTheory.weightedRayPrimitive (-1 / 2) φ) z / 2 :=
    ((hI z hz).differentiableAt.hasDerivAt.div_const 2).deriv
  rw [hd]
  dsimp only [turningPointDisplacement]
  linear_combination he

/-- Differentiation of each analytic-function coefficient of a formal series.
No differentiation of the formal parameter is involved. -/
def coefficientDerivative (S : PowerSeries (ℂ → ℂ)) : PowerSeries (ℂ → ℂ) :=
  PowerSeries.mk fun n => deriv (PowerSeries.coeff n S)

/-- The defining formula of `coefficientDerivative`. -/
theorem coefficientDerivative_def (S : PowerSeries (ℂ → ℂ)) :
    coefficientDerivative S = PowerSeries.mk fun n => deriv (PowerSeries.coeff n S) := by
  unfold coefficientDerivative; rfl

/-- Coefficient extraction commutes with coefficient differentiation. -/
@[simp] theorem coeff_coefficientDerivative (S : PowerSeries (ℂ → ℂ)) (n : ℕ) :
    PowerSeries.coeff n (coefficientDerivative S) = deriv (PowerSeries.coeff n S) := by
  simp [coefficientDerivative]

/-- The two formal residuals after substituting
`C(u^(2/3)*(z+Phi/u))*A + u^(-4/3)*C'(...)*B` and eliminating `C''`.
The second residual is divided by its harmless factor `u^(8/3)`.
Here `h=1/u`, `S=z+h*Phi`, `T=1+h*Phi'`, and
`Delta=2*Phi*Phi'+z*Phi'^2+h*Phi*Phi'^2-psi`.
Olver, Chapter 11, §11, pp. 427–429. -/
def shiftedTurningPointResiduals (Φ : ℂ → ℂ) (ψ A B : PowerSeries (ℂ → ℂ)) :
    PowerSeries (ℂ → ℂ) × PowerSeries (ℂ → ℂ) :=
  let S := PowerSeries.C id + PowerSeries.X * PowerSeries.C Φ
  let T := 1 + PowerSeries.X * PowerSeries.C (deriv Φ)
  let Δ := PowerSeries.C (fun z => 2 * Φ z * deriv Φ z + z * deriv Φ z ^ 2) +
    PowerSeries.X * PowerSeries.C (fun z => Φ z * deriv Φ z ^ 2) - ψ
  (coefficientDerivative (coefficientDerivative A) + Δ * A +
    (T ^ 2 + PowerSeries.X * S * PowerSeries.C (deriv (deriv Φ))) * B +
    2 * S * T * coefficientDerivative B,
    2 * T * coefficientDerivative A + PowerSeries.X * PowerSeries.C (deriv (deriv Φ)) * A +
      PowerSeries.X ^ 2 * (coefficientDerivative (coefficientDerivative B) + Δ * B))

/-- The formal residuals are the explicitly specified polynomial differential
expressions in the displacement and coefficient series. -/
theorem shiftedTurningPointResiduals_def (Φ : ℂ → ℂ)
    (ψ A B : PowerSeries (ℂ → ℂ)) : shiftedTurningPointResiduals Φ ψ A B =
    let S := PowerSeries.C id + PowerSeries.X * PowerSeries.C Φ
    let T := 1 + PowerSeries.X * PowerSeries.C (deriv Φ)
    let Δ := PowerSeries.C (fun z => 2 * Φ z * deriv Φ z + z * deriv Φ z ^ 2) +
      PowerSeries.X * PowerSeries.C (fun z => Φ z * deriv Φ z ^ 2) - ψ
    (coefficientDerivative (coefficientDerivative A) + Δ * A +
      (T ^ 2 + PowerSeries.X * S * PowerSeries.C (deriv (deriv Φ))) * B +
      2 * S * T * coefficientDerivative B,
      2 * T * coefficientDerivative A + PowerSeries.X * PowerSeries.C (deriv (deriv Φ)) * A +
        PowerSeries.X ^ 2 * (coefficientDerivative (coefficientDerivative B) + Δ * B)) := rfl

/-- Coefficients of a product of function-valued power series, evaluated at a point. -/
theorem coeff_mul_apply_eq_sum (P Q : PowerSeries (ℂ → ℂ)) (n : ℕ) (z : ℂ) :
    PowerSeries.coeff n (P * Q) z =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 P z * PowerSeries.coeff p.2 Q z := by
  rw [PowerSeries.coeff_mul, Finset.sum_apply]
  rfl

/-- Products of function-valued power series with analytic coefficients have analytic
coefficients. -/
theorem analyticOnNhd_coeff_mul {D : Set ℂ} {P Q : PowerSeries (ℂ → ℂ)}
    (hP : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n P) D)
    (hQ : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n Q) D) (n : ℕ) :
    AnalyticOnNhd ℂ (PowerSeries.coeff n (P * Q)) D := fun z hz => by
  rw [PowerSeries.coeff_mul]
  exact Finset.analyticAt_sum _ fun p _ => (hP p.1 z hz).mul (hQ p.2 z hz)

/-- Sums of function-valued power series with analytic coefficients have analytic
coefficients. -/
theorem analyticOnNhd_coeff_add {D : Set ℂ} {P Q : PowerSeries (ℂ → ℂ)}
    (hP : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n P) D)
    (hQ : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n Q) D) (n : ℕ) :
    AnalyticOnNhd ℂ (PowerSeries.coeff n (P + Q)) D := fun z hz => by
  rw [map_add]
  exact (hP n z hz).add (hQ n z hz)

/-- Differences of function-valued power series with analytic coefficients have analytic
coefficients. -/
theorem analyticOnNhd_coeff_sub {D : Set ℂ} {P Q : PowerSeries (ℂ → ℂ)}
    (hP : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n P) D)
    (hQ : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n Q) D) (n : ℕ) :
    AnalyticOnNhd ℂ (PowerSeries.coeff n (P - Q)) D := fun z hz => by
  rw [map_sub]
  exact (hP n z hz).sub (hQ n z hz)

/-- A constant power series with an analytic coefficient has analytic coefficients. -/
theorem analyticOnNhd_coeff_C {D : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (n : ℕ) :
    AnalyticOnNhd ℂ (PowerSeries.coeff n (PowerSeries.C f)) D := fun z hz => by
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hf z hz
  · exact analyticAt_const

/-- The variable has analytic coefficients. -/
theorem analyticOnNhd_coeff_X {D : Set ℂ} (n : ℕ) :
    AnalyticOnNhd ℂ (PowerSeries.coeff n (PowerSeries.X : PowerSeries (ℂ → ℂ))) D :=
  fun _ _ => by
    rw [PowerSeries.coeff_X]
    split_ifs
    · exact analyticAt_const
    · exact analyticAt_const

/-- The unit has analytic coefficients. -/
theorem analyticOnNhd_coeff_one {D : Set ℂ} (n : ℕ) :
    AnalyticOnNhd ℂ (PowerSeries.coeff n (1 : PowerSeries (ℂ → ℂ))) D :=
  fun _ _ => by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact analyticAt_const
    · exact analyticAt_const

/-- Splitting off the first term of an antidiagonal sum. -/
theorem sum_antidiagonal_eq_add_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M)
    (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, f p = f (0, n) + ∑ k ∈ Finset.range n, f (k + 1, n - (k + 1)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', add_comm,
    Nat.sub_zero]

/-- Every prescribed sequence of integration constants is realized by analytic
formal coefficients. At each order the first residual determines `B_s` through
`2*z*B_s'+B_s`, and the second determines `A_(s+1)'`; the removable weighted
primitive fixes the former uniquely. The equations are asserted coefficientwise
on the analytic domain, so the totalization outside it is irrelevant.
Olver, Chapter 11, §11, pp. 427–429. -/
theorem exists_shiftedTurningPoint_formal_coefficients {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    {φ Φ : ℂ → ℂ} {ψ : ℕ → ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ D) (hΦ : AnalyticOnNhd ℂ Φ D)
    (hdisplacement : ∀ z ∈ D, Φ z + 2 * z * deriv Φ z = φ z)
    (hψ : ∀ n, AnalyticOnNhd ℂ (ψ n) D) (c : ℕ → ℂ) (hc : c 0 = 1) :
    ∃ A B : ℕ → ℂ → ℂ,
      (∀ n, AnalyticOnNhd ℂ (A n) D ∧ AnalyticOnNhd ℂ (B n) D) ∧
      (∀ z ∈ D, A 0 z = 1) ∧ (∀ n, A n 0 = c n) ∧
      ∀ n z, z ∈ D →
        PowerSeries.coeff n (shiftedTurningPointResiduals Φ
          (PowerSeries.mk ψ) (PowerSeries.mk A) (PowerSeries.mk B)).1 z = 0 ∧
        PowerSeries.coeff n (shiftedTurningPointResiduals Φ
          (PowerSeries.mk ψ) (PowerSeries.mk A) (PowerSeries.mk B)).2 z = 0 := by
  have key : ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H D → ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b D ∧
      ∀ z ∈ D, 2 * z * deriv b z + b z = H z := by
    intro H hH
    obtain ⟨A, B, hseq, han, -⟩ :=
      exists_turningPointCoefficientSequence_complex_on_simplyConnected hD hsc hzero hH
        fun _ => 0
    refine ⟨B 0, (han 0).2, fun z hz => ?_⟩
    have hA : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventually_of_mem (hD.mem_nhds hz) hseq.2.2.1
    have h := hseq.2.2.2.1 0 z hz
    rw [hA.deriv.deriv_eq, hseq.2.2.1 z hz] at h
    simpa using h
  have hHull := hsc.filledHull_subset hD
  set S : PowerSeries (ℂ → ℂ) := PowerSeries.C id + PowerSeries.X * PowerSeries.C Φ with hS
  set T : PowerSeries (ℂ → ℂ) := 1 + PowerSeries.X * PowerSeries.C (deriv Φ) with hT
  set Δ : PowerSeries (ℂ → ℂ) :=
    PowerSeries.C (fun z => 2 * Φ z * deriv Φ z + z * deriv Φ z ^ 2) +
      PowerSeries.X * PowerSeries.C (fun z => Φ z * deriv Φ z ^ 2) - PowerSeries.mk ψ
  set U : PowerSeries (ℂ → ℂ) := T ^ 2 + PowerSeries.X * S * PowerSeries.C (deriv (deriv Φ))
    with hU
  set V : PowerSeries (ℂ → ℂ) := 2 * S * T with hV
  set W : PowerSeries (ℂ → ℂ) := 2 * T with hW
  set Y : PowerSeries (ℂ → ℂ) := PowerSeries.X * PowerSeries.C (deriv (deriv Φ)) with hY
  have hR (A B : ℕ → ℂ → ℂ) : shiftedTurningPointResiduals Φ (PowerSeries.mk ψ)
      (PowerSeries.mk A) (PowerSeries.mk B) =
      (coefficientDerivative (coefficientDerivative (PowerSeries.mk A)) +
        Δ * PowerSeries.mk A + U * PowerSeries.mk B +
        V * coefficientDerivative (PowerSeries.mk B),
      W * coefficientDerivative (PowerSeries.mk A) + Y * PowerSeries.mk A +
        PowerSeries.X ^ 2 * (coefficientDerivative (coefficientDerivative (PowerSeries.mk B)) +
          Δ * PowerSeries.mk B)) := rfl
  have hXa := analyticOnNhd_coeff_X (D := D)
  have hSa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n S) D :=
    analyticOnNhd_coeff_add (analyticOnNhd_coeff_C analyticOnNhd_id)
      (analyticOnNhd_coeff_mul hXa (analyticOnNhd_coeff_C hΦ))
  have hTa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n T) D :=
    analyticOnNhd_coeff_add analyticOnNhd_coeff_one
      (analyticOnNhd_coeff_mul hXa (analyticOnNhd_coeff_C hΦ.deriv))
  have hΔa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n Δ) D := by
    refine analyticOnNhd_coeff_sub (analyticOnNhd_coeff_add (analyticOnNhd_coeff_C ?_)
      (analyticOnNhd_coeff_mul hXa (analyticOnNhd_coeff_C ?_))) ?_
    · exact fun z hz => (((analyticAt_const.mul (hΦ z hz)).mul (hΦ.deriv z hz)).add
        (analyticAt_id.mul ((hΦ.deriv z hz).pow 2)))
    · exact fun z hz => (hΦ z hz).mul ((hΦ.deriv z hz).pow 2)
    · intro n
      rw [PowerSeries.coeff_mk]
      exact hψ n
  have hUa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n U) D := by
    rw [hU, sq]
    exact analyticOnNhd_coeff_add (analyticOnNhd_coeff_mul hTa hTa)
      (analyticOnNhd_coeff_mul (analyticOnNhd_coeff_mul hXa hSa)
        (analyticOnNhd_coeff_C hΦ.deriv.deriv))
  have hVa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n V) D := by
    rw [hV, two_mul]
    exact analyticOnNhd_coeff_mul (analyticOnNhd_coeff_add hSa hSa) hTa
  have hWa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n W) D := by
    rw [hW, two_mul]
    exact analyticOnNhd_coeff_add hTa hTa
  have hYa : ∀ n, AnalyticOnNhd ℂ (PowerSeries.coeff n Y) D :=
    analyticOnNhd_coeff_mul hXa (analyticOnNhd_coeff_C hΦ.deriv.deriv)
  have hU0 : ∀ z, PowerSeries.coeff 0 U z = 1 := fun z => by
    simp [hU, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hV0 : ∀ z, PowerSeries.coeff 0 V z = 2 * z := fun z => by
    simp [hV, hT, hS, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat]
  have hW0 : ∀ z, PowerSeries.coeff 0 W z = 2 := fun z => by
    simp [hW, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hY0 : ∀ z, PowerSeries.coeff 0 Y z = 0 := fun z => by
    simp [hY, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let low₁ : ℕ → (ℕ → ℂ → ℂ) → (ℕ → ℂ → ℂ) → ℂ → ℂ := fun n a b z =>
    ∑ k ∈ Finset.range n, (PowerSeries.coeff (k + 1) Δ z * a (n - (k + 1)) z +
      PowerSeries.coeff (k + 1) U z * b (n - (k + 1)) z +
      PowerSeries.coeff (k + 1) V z * deriv (b (n - (k + 1))) z)
  let low₂ : ℕ → (ℕ → ℂ → ℂ) → (ℕ → ℂ → ℂ) → ℂ → ℂ := fun n a b z =>
    (∑ k ∈ Finset.range n, (PowerSeries.coeff (k + 1) W z * deriv (a (n - (k + 1))) z +
      PowerSeries.coeff (k + 1) Y z * a (n - (k + 1)) z)) +
    if 2 ≤ n then deriv (deriv (b (n - 2))) z +
      ∑ p ∈ Finset.antidiagonal (n - 2), PowerSeries.coeff p.1 Δ z * b p.2 z else 0
  have hR₁ (A B : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
      PowerSeries.coeff n (shiftedTurningPointResiduals Φ (PowerSeries.mk ψ)
        (PowerSeries.mk A) (PowerSeries.mk B)).1 z =
      deriv (deriv (A n)) z + PowerSeries.coeff 0 Δ z * A n z + B n z +
        2 * z * deriv (B n) z + low₁ n A B z := by
    rw [hR]
    simp only [map_add, Pi.add_apply, coeff_coefficientDerivative, PowerSeries.coeff_mk,
      coeff_mul_apply_eq_sum]
    rw [sum_antidiagonal_eq_add_sum_range, sum_antidiagonal_eq_add_sum_range,
      sum_antidiagonal_eq_add_sum_range]
    simp only [hU0, hV0, low₁, Finset.sum_add_distrib]
    ring
  have hR₂ (A B : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
      PowerSeries.coeff n (shiftedTurningPointResiduals Φ (PowerSeries.mk ψ)
        (PowerSeries.mk A) (PowerSeries.mk B)).2 z = 2 * deriv (A n) z + low₂ n A B z := by
    rw [hR]
    simp only [map_add, Pi.add_apply, coeff_coefficientDerivative, PowerSeries.coeff_mk,
      coeff_mul_apply_eq_sum, PowerSeries.coeff_X_pow_mul']
    rw [sum_antidiagonal_eq_add_sum_range, sum_antidiagonal_eq_add_sum_range]
    simp only [hW0, hY0, low₂, Finset.sum_add_distrib]
    split_ifs
    · simp only [Pi.add_apply, PowerSeries.coeff_mk, coeff_mul_apply_eq_sum]
      ring
    · simp only [Pi.zero_apply]
      ring
  have hlow (n : ℕ) (a b a' b' : ℕ → ℂ → ℂ) (h : ∀ k < n, a k = a' k ∧ b k = b' k) :
      low₁ n a b = low₁ n a' b' ∧ low₂ n a b = low₂ n a' b' := by
    refine ⟨funext fun z => Finset.sum_congr rfl fun k hk => ?_, funext fun z => ?_⟩
    · have hk' := Finset.mem_range.1 hk
      rw [(h (n - (k + 1)) (by omega)).1, (h (n - (k + 1)) (by omega)).2]
    · simp only [low₂]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [(h (n - (k + 1)) (by omega)).1]
      · split_ifs with h2
        · rw [(h (n - 2) (by omega)).2]
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp'' := Finset.mem_antidiagonal.1 hp
          rw [(h p.2 (by omega)).2]
        · rfl
  have hlowa (n : ℕ) (a b : ℕ → ℂ → ℂ)
      (h : ∀ k, AnalyticOnNhd ℂ (a k) D ∧ AnalyticOnNhd ℂ (b k) D) :
      AnalyticOnNhd ℂ (low₁ n a b) D ∧ AnalyticOnNhd ℂ (low₂ n a b) D := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · refine Finset.analyticAt_fun_sum _ fun k _ => ?_
      exact (((hΔa _ z hz).mul ((h _).1 z hz)).add ((hUa _ z hz).mul ((h _).2 z hz))).add
        ((hVa _ z hz).mul ((h _).2.deriv z hz))
    · refine (Finset.analyticAt_fun_sum _ fun k _ => ?_).add ?_
      · exact ((hWa _ z hz).mul ((h _).1.deriv z hz)).add ((hYa _ z hz).mul ((h _).1 z hz))
      · split_ifs
        · exact ((h _).2.deriv.deriv z hz).add (Finset.analyticAt_fun_sum _ fun p _ =>
            (hΔa _ z hz).mul ((h _).2 z hz))
        · exact analyticAt_const
  let St := {p : (ℂ → ℂ) × (ℂ → ℂ) // AnalyticOnNhd ℂ p.1 D ∧ AnalyticOnNhd ℂ p.2 D}
  have hstep : ∀ (n : ℕ) (q : ℕ → St), ∃ r : St, r.1.1 0 = c n ∧
      (∀ z ∈ D, 2 * deriv r.1.1 z +
        low₂ n (fun k => (q k).1.1) (fun k => (q k).1.2) z = 0) ∧
      ∀ z ∈ D, deriv (deriv r.1.1) z + PowerSeries.coeff 0 Δ z * r.1.1 z + r.1.2 z +
        2 * z * deriv r.1.2 z + low₁ n (fun k => (q k).1.1) (fun k => (q k).1.2) z = 0 := by
    intro n q
    obtain ⟨hl₁, hl₂⟩ := hlowa n (fun k => (q k).1.1) (fun k => (q k).1.2) fun k => (q k).2
    have hK : AnalyticOnNhd ℂ
        (fun z => -(1 / 2 : ℂ) * low₂ n (fun k => (q k).1.1) (fun k => (q k).1.2) z) D :=
      fun z hz => analyticAt_const.mul (hl₂ z hz)
    obtain ⟨P, hP0, hP⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
      hK.differentiableOn).with_val_at 0 (c n)
    have hPd : DifferentiableOn ℂ P D := fun z hz =>
      (hP z hz).differentiableAt.differentiableWithinAt
    have hPa : AnalyticOnNhd ℂ P D := hPd.analyticOnNhd hD
    obtain ⟨b, hb, hbeq⟩ := key (fun z => -(deriv (deriv P) z +
        PowerSeries.coeff 0 Δ z * P z + low₁ n (fun k => (q k).1.1) (fun k => (q k).1.2) z))
      fun z hz => (((hPa.deriv.deriv z hz).add ((hΔa 0 z hz).mul (hPa z hz))).add
        (hl₁ z hz)).neg
    refine ⟨⟨(P, b), hPa, hb⟩, hP0, fun z hz => ?_, fun z hz => ?_⟩
    · rw [(hP z hz).deriv]
      ring
    · linear_combination hbeq z hz
  choose Step hStep0 hStep2 hStep1 using hstep
  let dflt : St := ⟨(0, 0), fun _ _ => analyticAt_const, fun _ _ => analyticAt_const⟩
  let Pq : ℕ → ℕ → St := fun n => Nat.rec (fun _ => dflt)
    (fun m q => Function.update q m (Step m q)) n
  have hPsucc (n : ℕ) : Pq (n + 1) = Function.update (Pq n) n (Step n (Pq n)) := rfl
  have hstable : ∀ n k, k < n → Pq n k = Pq (k + 1) k := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · rw [hPsucc, Function.update_of_ne hk.ne, ih k hk]
      · rw [hk]
  set A : ℕ → ℂ → ℂ := fun k => (Pq (k + 1) k).1.1
  set B : ℕ → ℂ → ℂ := fun k => (Pq (k + 1) k).1.2
  have hPA (k : ℕ) : Pq (k + 1) k = Step k (Pq k) := by
    rw [hPsucc, Function.update_self]
  have hagree (n : ℕ) := hlow n (fun k => (Pq n k).1.1) (fun k => (Pq n k).1.2) A B
    fun k hk => by rw [hstable n k hk]; exact ⟨rfl, rfl⟩
  have hAk (k : ℕ) : A k = (Step k (Pq k)).1.1 := congrArg (fun r : St => r.1.1) (hPA k)
  have hBk (k : ℕ) : B k = (Step k (Pq k)).1.2 := congrArg (fun r : St => r.1.2) (hPA k)
  have hA0 : ∀ z ∈ D, A 0 z = 1 := by
    have hconn : IsPreconnected D := hsc.isPathConnected.isConnected.isPreconnected
    have hd : ∀ z ∈ D, deriv (A 0) z = 0 := fun z hz => by
      have h := hStep2 0 (Pq 0) z hz
      have h0 : low₂ 0 (fun k => (Pq 0 k).1.1) (fun k => (Pq 0 k).1.2) z = 0 := by
        simp [low₂]
      rw [hAk]
      linear_combination (h - h0) / 2
    have hAa : AnalyticOnNhd ℂ (A 0) D := (Pq 1 0).2.1
    have heq := hD.eqOn_of_deriv_eq hconn hAa.differentiableOn (differentiableOn_const 1)
      (fun z hz => by rw [hd z hz, deriv_const]) hzero (by rw [hAk, hStep0, hc])
    exact fun z hz => heq hz
  refine ⟨A, B, fun n => (Pq (n + 1) n).2, hA0, fun n => by rw [hAk]; exact hStep0 n _,
    fun n z hz => ⟨?_, ?_⟩⟩
  · rw [hR₁, ← (hagree n).1, hAk, hBk]
    exact hStep1 n (Pq n) z hz
  · rw [hR₂, ← (hagree n).2, hAk]
    exact hStep2 n (Pq n) z hz

end ODE
