/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.SimplyConnected

/-!
# Formal coefficients for power comparison equations

The two recurrences are the exact coefficients of `P*A+P'*B/u^2` when
`P''=((u^2+b)*z^m+c/z^2)*P`. Analyticity at zero is retained as a genuine
constraint, and two explicitly permitted families are acquired with their
removable divisibility. Source: Olver, *Asymptotics and Special Functions*,
Chapter 12, (14.14)–(14.19), pp. 477–478.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace ODE

/-- Analytic formal power-comparison coefficients. The differential identities
are imposed off zero, where the meromorphic comparison potential is defined;
the coefficient functions themselves are analytic at the transition point.
Olver, Chapter 12, §14, p. 477. -/
def IsPowerTransitionCoefficientSequence (φ : ℂ → ℂ) (m : ℤ) (b c : ℂ)
    (A B : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  (∀ s, AnalyticOnNhd ℂ (A s) D ∧ AnalyticOnNhd ℂ (B s) D) ∧
    (∀ z ∈ D, A 0 z = 1) ∧
    (∀ s z, z ∈ D → z ≠ 0 →
      2 * deriv (A (s + 1)) z = φ z * B s z - deriv (deriv (B s)) z) ∧
    ∀ s z, z ∈ D → z ≠ 0 →
      let previous := if s = 0 then (fun _ : ℂ => 0) else B (s - 1)
      2 * z ^ m * deriv (B s) z + (m : ℂ) * z ^ (m - 1) * B s z =
        φ z * A s z - deriv (deriv (A s)) z -
          2 * (b * z ^ m + c / z ^ 2) * deriv previous z -
          (b * m * z ^ (m - 1) - 2 * c / z ^ 3) * previous z

/-- The exact two power-comparison recurrences and analytic coefficients. -/
theorem isPowerTransitionCoefficientSequence_iff (φ : ℂ → ℂ) (m : ℤ) (b c : ℂ)
    (A B : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsPowerTransitionCoefficientSequence φ m b c A B D ↔
      (∀ s, AnalyticOnNhd ℂ (A s) D ∧ AnalyticOnNhd ℂ (B s) D) ∧
        (∀ z ∈ D, A 0 z = 1) ∧
        (∀ s z, z ∈ D → z ≠ 0 →
          2 * deriv (A (s + 1)) z = φ z * B s z - deriv (deriv (B s)) z) ∧
        ∀ s z, z ∈ D → z ≠ 0 →
          let previous := if s = 0 then (fun _ : ℂ => 0) else B (s - 1)
          2 * z ^ m * deriv (B s) z + (m : ℂ) * z ^ (m - 1) * B s z =
            φ z * A s z - deriv (deriv (A s)) z -
              2 * (b * z ^ m + c / z ^ 2) * deriv previous z -
              (b * m * z ^ (m - 1) - 2 * c / z ^ 3) * previous z := Iff.rfl

/-- On an open set star-shaped about the origin, the Euler equation `2 z H' + κ H = G` with
`κ > 0` has an analytic solution for every analytic right side. -/
theorem exists_analyticOnNhd_two_mul_deriv_add_mul_eq {D : Set ℂ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {κ : ℝ} (hκ : 0 < κ) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G D) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H D ∧ ∀ z ∈ D, 2 * z * deriv H z + κ * H z = G z := by
  have hα : -1 < κ / 2 - 1 := by linarith
  refine ⟨fun z => (1 / 2 : ℂ) * weightedRayPrimitive (κ / 2 - 1) G z,
    fun z hz => analyticAt_const.mul (analyticOnNhd_weightedRayPrimitive hα hD hstar hG z hz),
    fun z hz => ?_⟩
  have h := weightedRayPrimitive_complex_differential_equation hα hD hstar hG hz
  have hd : deriv (fun z => (1 / 2 : ℂ) * weightedRayPrimitive (κ / 2 - 1) G z) z =
      (1 / 2 : ℂ) * deriv (weightedRayPrimitive (κ / 2 - 1) G) z :=
    deriv_const_mul _ ((analyticOnNhd_weightedRayPrimitive hα hD hstar hG z hz).differentiableAt)
  rw [hd]
  have hc : (((κ / 2 - 1 + 1 : ℝ)) : ℂ) = κ / 2 := by push_cast; ring
  rw [hc] at h
  linear_combination h

/-- Every analytic lower numerator of the permitted higher-pole order has
analytic formal coefficients; each `B_s` has the stated zero multiplicity.
The integer division is the floor appearing in the source's square brackets.
Olver, Chapter 12, (14.16), p. 477. -/
theorem exists_higherPole_powerTransition_coefficients
    {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) {M : ℕ} (hM : 3 ≤ M) (b c : ℂ)
    (constants : ℕ → ℂ) (hconstants : constants 0 = 1) :
    ∃ (r : ℝ) (A B H : ℕ → ℂ → ℂ), 0 < r ∧
      IsPowerTransitionCoefficientSequence (fun z => ψ z / z ^ ((M + 1) / 2))
        (-(M : ℤ)) b c A B (Metric.ball 0 r) ∧
      (∀ s, A s 0 = constants s ∧ AnalyticOnNhd ℂ (H s) (Metric.ball 0 r)) ∧
      ∀ s z, z ∈ Metric.ball (0 : ℂ) r → B s z = z ^ (M / 2 + 1) * H s z := by
  obtain ⟨R, hR, hψE⟩ := hψ.exists_ball_analyticOnNhd
  set E := Metric.ball (0 : ℂ) R
  have hEo : IsOpen E := Metric.isOpen_ball
  have h0E : (0 : ℂ) ∈ E := Metric.mem_ball_self hR
  have hstar : StarConvex ℝ 0 E := (convex_ball 0 R).starConvex h0E
  have hHull := ((convex_ball 0 R).isSimplyConnected ⟨0, h0E⟩).filledHull_subset hEo
  obtain ⟨e, j, he1, rfl, hN, hk⟩ : ∃ e j : ℕ, e ≤ 1 ∧ M = e + 2 * j + 3 ∧
      M / 2 = e + j + 1 ∧ (M + 1) / 2 = j + 2 :=
    ⟨(M + 1) % 2, (M - 3) / 2, by omega, by omega, by omega, by omega⟩
  rw [hN, hk]
  have hκpos : (0 : ℝ) < (e + 1 : ℕ) := by exact_mod_cast Nat.succ_pos e
  let rhs : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ := fun A Hp z =>
    ψ z * A z - z ^ (j + 2) * deriv (deriv A) z -
      b * ((e + 1 : ℕ) * Hp z + 2 * z * deriv Hp z) -
      2 * c * z ^ (e + 2 * j + 1) * ((e + j + 1 : ℕ) * Hp z + z * deriv Hp z)
  have hrhs : ∀ A Hp, AnalyticOnNhd ℂ A E → AnalyticOnNhd ℂ Hp E →
      AnalyticOnNhd ℂ (rhs A Hp) E := fun A Hp hA hH z hz =>
    ((((hψE z hz).mul (hA z hz)).sub ((analyticAt_id.pow _).mul (hA.deriv.deriv z hz))).sub
      (analyticAt_const.mul ((analyticAt_const.mul (hH z hz)).add
        ((analyticAt_const.mul analyticAt_id).mul (hH.deriv z hz))))).sub
      ((analyticAt_const.mul (analyticAt_id.pow _)).mul ((analyticAt_const.mul (hH z hz)).add
        (analyticAt_id.mul (hH.deriv z hz))))
  let St := {p : (ℂ → ℂ) × (ℂ → ℂ) // AnalyticOnNhd ℂ p.1 E ∧ AnalyticOnNhd ℂ p.2 E}
  have hbase : ∃ q : St, q.1.1 = (fun _ => 1) ∧
      ∀ z ∈ E, 2 * z * deriv q.1.2 z + ((e + 1 : ℕ) : ℝ) * q.1.2 z =
        rhs (fun _ => 1) (fun _ => 0) z := by
    obtain ⟨H, hH, hHeq⟩ := exists_analyticOnNhd_two_mul_deriv_add_mul_eq hEo hstar hκpos
      (hrhs _ _ (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const))
    exact ⟨⟨(fun _ => 1, H), fun _ _ => analyticAt_const, hH⟩, rfl, fun z hz => by
      exact_mod_cast hHeq z hz⟩
  have hstep : ∀ (s : ℕ) (p : St), ∃ q : St, q.1.1 0 = constants (s + 1) ∧
      (∀ z ∈ E, 2 * deriv q.1.1 z = ψ z * z ^ e * p.1.2 z -
        deriv (deriv (fun w => w ^ (e + j + 2) * p.1.2 w)) z) ∧
      ∀ z ∈ E, 2 * z * deriv q.1.2 z + ((e + 1 : ℕ) : ℝ) * q.1.2 z = rhs q.1.1 p.1.2 z := by
    intro s p
    have hpb := p.2.2
    have hBa : AnalyticOnNhd ℂ (fun w => w ^ (e + j + 2) * p.1.2 w) E :=
      fun w hw => (analyticAt_id.pow _).mul (hpb w hw)
    have hK : AnalyticOnNhd ℂ (fun z => (ψ z * z ^ e * p.1.2 z -
        deriv (deriv (fun w => w ^ (e + j + 2) * p.1.2 w)) z) / 2) E := fun z hz =>
      ((((hψE z hz).mul (analyticAt_id.pow _)).mul (hpb z hz)).sub
        (hBa.deriv.deriv z hz)).div analyticAt_const two_ne_zero
    obtain ⟨P, hP0, hP⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hEo hHull
      hK.differentiableOn).with_val_at 0 (constants (s + 1))
    have hPd : DifferentiableOn ℂ P E := fun z hz =>
      (hP z hz).differentiableAt.differentiableWithinAt
    have hPa : AnalyticOnNhd ℂ P E := hPd.analyticOnNhd hEo
    obtain ⟨H, hH, hHeq⟩ := exists_analyticOnNhd_two_mul_deriv_add_mul_eq hEo hstar hκpos
      (hrhs _ _ hPa hpb)
    refine ⟨⟨(P, H), hPa, hH⟩, hP0, fun z hz => ?_, fun z hz => by exact_mod_cast hHeq z hz⟩
    rw [(hP z hz).deriv]
    ring
  choose Step hStep0 hStepA hStepB using hstep
  let pq : ℕ → St := fun n => Nat.rec hbase.choose (fun s p => Step s p) n
  let A : ℕ → ℂ → ℂ := fun s => (pq s).1.1
  let H : ℕ → ℂ → ℂ := fun s => (pq s).1.2
  have hA : ∀ s, AnalyticOnNhd ℂ (A s) E := fun s => (pq s).2.1
  have hH : ∀ s, AnalyticOnNhd ℂ (H s) E := fun s => (pq s).2.2
  have hA0 : A 0 = fun _ => 1 := hbase.choose_spec.1
  have hArel : ∀ s, ∀ z ∈ E, 2 * deriv (A (s + 1)) z = ψ z * z ^ e * H s z -
      deriv (deriv (fun w => w ^ (e + j + 2) * H s w)) z := fun s => hStepA s (pq s)
  have hHrel : ∀ s, ∀ z ∈ E, 2 * z * deriv (H s) z + ((e + 1 : ℕ) : ℝ) * H s z =
      rhs (A s) (if s = 0 then (fun _ => 0) else H (s - 1)) z := by
    intro s z hz
    cases s with
    | zero =>
      simp only [↓reduceIte, hA0]
      exact hbase.choose_spec.2 z hz
    | succ k => exact hStepB k (pq k) z hz
  have hAval : ∀ s, A s 0 = constants s := by
    intro s
    cases s with
    | zero => simp only [hA0, hconstants]
    | succ k => exact hStep0 k (pq k)
  have hBd : ∀ s, ∀ z ∈ E, HasDerivAt (fun w => w ^ (e + j + 2) * H s w)
      ((e + j + 2 : ℕ) * z ^ (e + j + 1) * H s z + z ^ (e + j + 2) * deriv (H s) z) z := by
    intro s z hz
    have h : HasDerivAt (fun w => w ^ (e + j + 2) * H s w)
        ((e + j + 2 : ℕ) * z ^ (e + j + 2 - 1) * H s z + z ^ (e + j + 2) * deriv (H s) z) z :=
      (hasDerivAt_pow (e + j + 2) z).mul (hH s z hz).differentiableAt.hasDerivAt
    rwa [show e + j + 2 - 1 = e + j + 1 by omega] at h
  refine ⟨R, A, fun s z => z ^ (e + j + 2) * H s z, H, hR,
    ⟨fun s => ⟨hA s, fun z hz => (analyticAt_id.pow _).mul (hH s z hz)⟩, fun z _ => ?_,
      fun s z hz hz0 => ?_, fun s z hz hz0 => ?_⟩, fun s => ⟨hAval s, hH s⟩,
    fun s z _ => rfl⟩
  · simp only [hA0]
  · rw [hArel s z hz]
    field_simp
    ring
  · have h := hHrel s z hz
    dsimp only
    rw [(hBd s z hz).deriv, zpow_sub_one₀ hz0, zpow_neg, zpow_natCast]
    cases s with
    | zero =>
      simp only [rhs, ↓reduceIte, deriv_const, mul_zero, sub_zero] at h ⊢
      push_cast at h ⊢
      field_simp
      linear_combination z ^ (e + 2 * j + 4) * h
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h ⊢
      simp only [rhs] at h
      rw [(hBd k z hz).deriv]
      push_cast at h ⊢
      field_simp
      linear_combination z ^ (e + 2 * j + 6) * h

/-- The chain rule for `g (z ^ (m + 2))`. -/
theorem hasDerivAt_comp_pow_add_two {g : ℂ → ℂ} {m : ℕ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (z ^ (m + 2))) :
    HasDerivAt (fun z => g (z ^ (m + 2))) ((m + 2 : ℂ) * z ^ (m + 1) * deriv g (z ^ (m + 2)))
      z := by
  have hp : HasDerivAt (fun z : ℂ => z ^ (m + 2)) ((m + 2 : ℂ) * z ^ (m + 1)) z := by
    convert hasDerivAt_pow (m + 2) z using 1
    push_cast
    ring

  have h : HasDerivAt (fun z => g (z ^ (m + 2)))
      (deriv g (z ^ (m + 2)) * ((m + 2 : ℂ) * z ^ (m + 1))) z :=
    hg.hasDerivAt.comp (h := fun z : ℂ => z ^ (m + 2)) z hp
  convert h using 1
  ring

/-- The second derivative of `g (z ^ (m + 2))`. -/
theorem deriv_deriv_comp_pow_add_two {g : ℂ → ℂ} {E : Set ℂ} (hE : IsOpen E)
    (hg : AnalyticOnNhd ℂ g E) {m : ℕ} {z : ℂ} (hz : z ^ (m + 2) ∈ E) :
    deriv (deriv (fun z => g (z ^ (m + 2)))) z =
      (m + 2 : ℂ) * (m + 1) * z ^ m * deriv g (z ^ (m + 2)) +
        (m + 2 : ℂ) ^ 2 * z ^ (2 * m + 2) * deriv (deriv g) (z ^ (m + 2)) := by
  have hO : ∀ᶠ y in 𝓝 z, y ^ (m + 2) ∈ E :=
    (continuous_pow (m + 2)).continuousAt.preimage_mem_nhds (hE.mem_nhds hz)
  have heq : deriv (fun z => g (z ^ (m + 2))) =ᶠ[𝓝 z]
      fun y => (m + 2 : ℂ) * y ^ (m + 1) * deriv g (y ^ (m + 2)) := by
    filter_upwards [hO] with y hy
    exact (hasDerivAt_comp_pow_add_two (hg _ hy).differentiableAt).deriv
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun y : ℂ => (m + 2 : ℂ) * y ^ (m + 1))
      ((m + 2 : ℂ) * ((m + 1 : ℕ) * z ^ m)) z :=
    (hasDerivAt_pow (m + 1) z).const_mul _
  have h2 := hasDerivAt_comp_pow_add_two (g := deriv g) (m := m) (z := z)
    (hg.deriv _ hz).differentiableAt
  have h3 : HasDerivAt (fun y => (m + 2 : ℂ) * y ^ (m + 1) * deriv g (y ^ (m + 2)))
      ((m + 2 : ℂ) * ((m + 1 : ℕ) * z ^ m) * deriv g (z ^ (m + 2)) +
        (m + 2 : ℂ) * z ^ (m + 1) *
          ((m + 2 : ℂ) * z ^ (m + 1) * deriv (deriv g) (z ^ (m + 2)))) z := h1.mul h2
  rw [h3.deriv]
  push_cast
  ring

/-- The first derivative of `z * g (z ^ (m + 2))`. -/
theorem hasDerivAt_mul_comp_pow_add_two {g : ℂ → ℂ} {m : ℕ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (z ^ (m + 2))) :
    HasDerivAt (fun z => z * g (z ^ (m + 2)))
      (g (z ^ (m + 2)) + (m + 2 : ℂ) * z ^ (m + 2) * deriv g (z ^ (m + 2))) z := by
  have h := (hasDerivAt_id' z).mul (hasDerivAt_comp_pow_add_two hg)
  convert h using 1
  ring

/-- The second derivative of `z * g (z ^ (m + 2))`. -/
theorem deriv_deriv_mul_comp_pow_add_two {g : ℂ → ℂ} {E : Set ℂ} (hE : IsOpen E)
    (hg : AnalyticOnNhd ℂ g E) {m : ℕ} {z : ℂ} (hz : z ^ (m + 2) ∈ E) :
    deriv (deriv (fun z => z * g (z ^ (m + 2)))) z =
      (m + 2 : ℂ) * (m + 3) * z ^ (m + 1) * deriv g (z ^ (m + 2)) +
        (m + 2 : ℂ) ^ 2 * z ^ (2 * m + 3) * deriv (deriv g) (z ^ (m + 2)) := by
  have hO : ∀ᶠ y in 𝓝 z, y ^ (m + 2) ∈ E :=
    (continuous_pow (m + 2)).continuousAt.preimage_mem_nhds (hE.mem_nhds hz)
  have heq : deriv (fun z => z * g (z ^ (m + 2))) =ᶠ[𝓝 z]
      fun y => g (y ^ (m + 2)) + (m + 2 : ℂ) * y ^ (m + 2) * deriv g (y ^ (m + 2)) := by
    filter_upwards [hO] with y hy
    exact (hasDerivAt_mul_comp_pow_add_two (hg _ hy).differentiableAt).deriv
  rw [heq.deriv_eq]
  have h0 := hasDerivAt_comp_pow_add_two (m := m) (hg _ hz).differentiableAt
  have h1 : HasDerivAt (fun y : ℂ => (m + 2 : ℂ) * y ^ (m + 2))
      ((m + 2 : ℂ) * ((m + 2 : ℕ) * z ^ (m + 1))) z :=
    (hasDerivAt_pow (m + 2) z).const_mul _
  have h2 := hasDerivAt_comp_pow_add_two (g := deriv g) (m := m) (z := z)
    (hg.deriv _ hz).differentiableAt
  have h3 : HasDerivAt
      (fun y => g (y ^ (m + 2)) + (m + 2 : ℂ) * y ^ (m + 2) * deriv g (y ^ (m + 2)))
      ((m + 2 : ℂ) * z ^ (m + 1) * deriv g (z ^ (m + 2)) +
        ((m + 2 : ℂ) * ((m + 2 : ℕ) * z ^ (m + 1)) * deriv g (z ^ (m + 2)) +
          (m + 2 : ℂ) * z ^ (m + 2) *
            ((m + 2 : ℂ) * z ^ (m + 1) * deriv (deriv g) (z ^ (m + 2))))) z :=
    h0.add (h1.mul h2)
  rw [h3.deriv]
  push_cast
  ring

/-- The permitted higher-zero family has coefficient forms
`A_s=a_s(z^(m+2)),B_s=z*b_s(z^(m+2))`; all apparent denominators are removable.
Olver, Chapter 12, (14.17), p. 477. -/
theorem exists_higherZero_powerTransition_coefficients
    {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (m : ℕ) (c : ℂ)
    (constants : ℕ → ℂ) (hconstants : constants 0 = 1) :
    ∃ (r : ℝ) (A B a b : ℕ → ℂ → ℂ), 0 < r ∧
      IsPowerTransitionCoefficientSequence (fun z => z ^ m * ψ (z ^ (m + 2)))
        m 0 c A B (Metric.ball 0 r) ∧
      (∀ s, A s 0 = constants s ∧ AnalyticAt ℂ (a s) 0 ∧ AnalyticAt ℂ (b s) 0) ∧
      ∀ s z, z ∈ Metric.ball (0 : ℂ) r →
        A s z = a s (z ^ (m + 2)) ∧ B s z = z * b s (z ^ (m + 2)) := by
  obtain ⟨R, hR, hψE⟩ := hψ.exists_ball_analyticOnNhd
  set E := Metric.ball (0 : ℂ) R
  have hEo : IsOpen E := Metric.isOpen_ball
  have h0E : (0 : ℂ) ∈ E := Metric.mem_ball_self hR
  have hsc : IsSimplyConnected E := (convex_ball 0 R).isSimplyConnected ⟨0, h0E⟩
  have key : ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H E → ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g E ∧
      ∀ w ∈ E, 2 * w * deriv g w + g w = H w := by
    intro H hH
    obtain ⟨g, hg, hgeq⟩ := exists_analyticOnNhd_two_mul_deriv_add_mul_eq hEo
      ((convex_ball 0 R).starConvex h0E) one_pos hH
    exact ⟨g, hg, fun w hw => by simpa using hgeq w hw⟩
  have hHull := hsc.filledHull_subset hEo
  have hm2 : (m + 2 : ℂ) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  let St := {p : (ℂ → ℂ) × (ℂ → ℂ) // AnalyticOnNhd ℂ p.1 E ∧ AnalyticOnNhd ℂ p.2 E}
  have hbase : ∃ q : St, q.1.1 = (fun _ => 1) ∧
      ∀ w ∈ E, 2 * w * deriv q.1.2 w + q.1.2 w = ψ w * 1 / (m + 2) := by
    obtain ⟨g, hg, hgeq⟩ := key (fun w => ψ w * 1 / (m + 2))
      fun w hw => ((hψE w hw).mul analyticAt_const).div analyticAt_const hm2
    exact ⟨⟨(fun _ => 1, g), fun _ _ => analyticAt_const, hg⟩, rfl, hgeq⟩
  have hstep : ∀ (s : ℕ) (p : St), ∃ q : St, q.1.1 0 = constants (s + 1) ∧
      (∀ w ∈ E, 2 * (m + 2) * deriv q.1.1 w = ψ w * p.1.2 w -
        (m + 2) * ((m + 3) * deriv p.1.2 w + (m + 2) * w * deriv (deriv p.1.2) w)) ∧
      ∀ w ∈ E, 2 * w * deriv q.1.2 w + q.1.2 w = ψ w * q.1.1 w / (m + 2) -
        (m + 1) * deriv q.1.1 w - (m + 2) * w * deriv (deriv q.1.1) w -
        2 * c * deriv p.1.2 w := by
    intro s p
    have hpb := p.2.2
    have hK : AnalyticOnNhd ℂ (fun w => (ψ w * p.1.2 w -
        (m + 2) * ((m + 3) * deriv p.1.2 w + (m + 2) * w * deriv (deriv p.1.2) w)) /
          (2 * (m + 2))) E := fun w hw =>
      (((hψE w hw).mul (hpb w hw)).sub (analyticAt_const.mul
        ((analyticAt_const.mul (hpb.deriv w hw)).add
          ((analyticAt_const.mul analyticAt_id).mul (hpb.deriv.deriv w hw))))).div
        analyticAt_const (mul_ne_zero two_ne_zero hm2)
    obtain ⟨P, hP0, hP⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hEo hHull
      hK.differentiableOn).with_val_at 0 (constants (s + 1))
    have hPd : DifferentiableOn ℂ P E := fun z hz =>
      (hP z hz).differentiableAt.differentiableWithinAt
    have hPa : AnalyticOnNhd ℂ P E := hPd.analyticOnNhd hEo
    obtain ⟨g, hg, hgeq⟩ := key (fun w => ψ w * P w / (m + 2) -
        (m + 1) * deriv P w - (m + 2) * w * deriv (deriv P) w - 2 * c * deriv p.1.2 w)
      fun w hw => (((((hψE w hw).mul (hPa w hw)).div analyticAt_const hm2).sub
        (analyticAt_const.mul (hPa.deriv w hw))).sub ((analyticAt_const.mul analyticAt_id).mul
          (hPa.deriv.deriv w hw))).sub (analyticAt_const.mul (hpb.deriv w hw))
    refine ⟨⟨(P, g), hPa, hg⟩, hP0, fun w hw => ?_, hgeq⟩
    rw [(hP w hw).deriv]
    field_simp
  choose Step hStep0 hStepA hStepB using hstep
  let pq : ℕ → St := fun n => Nat.rec hbase.choose (fun s p => Step s p) n
  let a : ℕ → ℂ → ℂ := fun s => (pq s).1.1
  let b : ℕ → ℂ → ℂ := fun s => (pq s).1.2
  have ha : ∀ s, AnalyticOnNhd ℂ (a s) E := fun s => (pq s).2.1
  have hb : ∀ s, AnalyticOnNhd ℂ (b s) E := fun s => (pq s).2.2
  have ha0 : a 0 = fun _ => 1 := hbase.choose_spec.1
  have hArel : ∀ s, ∀ w ∈ E, 2 * (m + 2) * deriv (a (s + 1)) w = ψ w * b s w -
      (m + 2) * ((m + 3) * deriv (b s) w + (m + 2) * w * deriv (deriv (b s)) w) :=
    fun s => hStepA s (pq s)
  have hBrel : ∀ s, ∀ w ∈ E, 2 * w * deriv (b s) w + b s w = ψ w * a s w / (m + 2) -
      (m + 1) * deriv (a s) w - (m + 2) * w * deriv (deriv (a s)) w -
      2 * c * deriv (if s = 0 then (fun _ : ℂ => 0) else b (s - 1)) w := by
    intro s w hw
    cases s with
    | zero =>
      have h := hbase.choose_spec.2 w hw
      simp only [ha0, deriv_const', ite_true, mul_zero, sub_zero, deriv_const]
      exact h
    | succ k => exact hStepB k (pq k) w hw
  have haval : ∀ s, a s 0 = constants s := by
    intro s
    cases s with
    | zero => simp only [ha0, hconstants]
    | succ k => exact hStep0 k (pq k)
  have hr : (0 : ℝ) < min 1 R := lt_min one_pos hR
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) (min 1 R), z ^ (m + 2) ∈ E := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_pow]
    calc ‖z‖ ^ (m + 2) ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg z)
          ((lt_min_iff.1 hz).1.le) (by omega)
      _ < R := (lt_min_iff.1 hz).2
  refine ⟨min 1 R, fun s z => a s (z ^ (m + 2)), fun s z => z * b s (z ^ (m + 2)), a, b, hr,
    ⟨fun s => ⟨fun z hz => ?_, fun z hz => ?_⟩, fun z _ => ?_, fun s z hz _ => ?_,
      fun s z hz hz0 => ?_⟩, fun s => ⟨by simp [haval], ha s 0 h0E, hb s 0 h0E⟩,
    fun s z _ => ⟨rfl, rfl⟩⟩
  · exact (ha s _ (hmem z hz)).comp_of_eq (analyticAt_id.pow _) rfl
  · exact analyticAt_id.mul ((hb s _ (hmem z hz)).comp_of_eq (analyticAt_id.pow _) rfl)
  · simp only [ha0]
  · have hw := hmem z hz
    rw [(hasDerivAt_comp_pow_add_two (ha (s + 1) _ hw).differentiableAt).deriv,
      deriv_deriv_mul_comp_pow_add_two hEo (hb s) hw]
    have h := hArel s _ hw
    linear_combination z ^ (m + 1) * h
  · have hw := hmem z hz
    have h := hBrel s _ hw
    dsimp only
    rw [(hasDerivAt_mul_comp_pow_add_two (hb s _ hw).differentiableAt).deriv,
      deriv_deriv_comp_pow_add_two hEo (ha s) hw, zpow_natCast, zpow_sub_one₀ hz0, zpow_natCast]
    cases s with
    | zero =>
      simp only [ite_true, deriv_const'] at h ⊢
      field_simp
      push_cast
      linear_combination (m + 2) * z ^ (m + 3) * h +
        z ^ (m + 3) * (div_mul_cancel₀ (ψ (z ^ (m + 2)) * a 0 (z ^ (m + 2))) hm2)
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h ⊢
      rw [(hasDerivAt_mul_comp_pow_add_two (hb k _ hw).differentiableAt).deriv]
      field_simp
      push_cast
      linear_combination (m + 2) * z ^ (m + 2) * h +
        z ^ (m + 2) * (div_mul_cancel₀ (ψ (z ^ (m + 2)) * a (k + 1) (z ^ (m + 2))) hm2)

end ODE
