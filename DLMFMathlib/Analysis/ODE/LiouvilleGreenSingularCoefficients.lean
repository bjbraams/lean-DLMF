/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Inv
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMFMathlib.Analysis.Complex.Sqrt
import DLMFMathlib.Analysis.Complex.SlitDisc
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Liouville–Green coefficients at meromorphic singularities

The coefficient recurrence is written in the original variable, using the
chosen branch `h=1/sqrt(f)`. Convergent local Laurent data, rather than only a
pointwise equivalent on one ray, control all derivatives in the recurrence.
Source: Olver, *Asymptotics and Special Functions*, Chapter 10, Theorem 4.1
and Exercise 4.1, p. 369. The oriented inverse square root `-z^2*h(1/z)`
preserves the coefficient recurrence under inversion. This transports the removable
double-pole coefficient construction to the exceptional inverse-square pair at infinity.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped Topology

namespace Complex

/-- The original-variable LG coefficient recurrence, with `h=1/sqrt(f)`.
Olver, Chapter 10, (2.09)–(2.10), pp. 365–366. -/
def IsOriginalVariableLiouvilleGreenCoefficientSequence
    (h g : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ h D ∧ AnalyticOnNhd ℂ g D ∧
    (∀ z ∈ D, h z ≠ 0) ∧ (∀ n, AnalyticOnNhd ℂ (A n) D) ∧
    (∀ z ∈ D, A 0 z = 1) ∧ ∀ n z, z ∈ D →
      2 * deriv (A (n + 1)) z =
        (g z * h z - deriv (deriv h) z / 2 + deriv h z ^ 2 / (4 * h z)) * A n z -
          deriv h z * deriv (A n) z - h z * deriv (deriv (A n)) z

/-- Analyticity, the leading coefficient, and the original-variable recurrence. -/
theorem isOriginalVariableLiouvilleGreenCoefficientSequence_iff
    (h g : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsOriginalVariableLiouvilleGreenCoefficientSequence h g A D ↔
      AnalyticOnNhd ℂ h D ∧ AnalyticOnNhd ℂ g D ∧
        (∀ z ∈ D, h z ≠ 0) ∧ (∀ n, AnalyticOnNhd ℂ (A n) D) ∧
        (∀ z ∈ D, A 0 z = 1) ∧ ∀ n z, z ∈ D →
          2 * deriv (A (n + 1)) z =
            (g z * h z - deriv (deriv h) z / 2 + deriv h z ^ 2 / (4 * h z)) * A n z -
              deriv h z * deriv (A n) z - h z * deriv (deriv (A n)) z := Iff.rfl

/-- Constructor for original-variable LG coefficients. -/
theorem IsOriginalVariableLiouvilleGreenCoefficientSequence.mk
    {h g : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ}
    (hh : AnalyticOnNhd ℂ h D) (hg : AnalyticOnNhd ℂ g D)
    (hne : ∀ z ∈ D, h z ≠ 0) (hA : ∀ n, AnalyticOnNhd ℂ (A n) D)
    (hzero : ∀ z ∈ D, A 0 z = 1)
    (hrec : ∀ n z, z ∈ D → 2 * deriv (A (n + 1)) z =
      (g z * h z - deriv (deriv h) z / 2 + deriv h z ^ 2 / (4 * h z)) * A n z -
        deriv h z * deriv (A n) z - h z * deriv (deriv (A n)) z) :
    IsOriginalVariableLiouvilleGreenCoefficientSequence h g A D :=
  ⟨hh, hg, hne, hA, hzero, hrec⟩

/-- Inversion of the independent variable preserves the original-variable LG recurrence,
with its naturally oriented inverse square root and the fourth-power forcing factor. -/
theorem IsOriginalVariableLiouvilleGreenCoefficientSequence.comp_inv
    {h g : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D E : Set ℂ}
    (hA : IsOriginalVariableLiouvilleGreenCoefficientSequence h g A D)
    (hE : ∀ z ∈ E, z ≠ 0 ∧ z⁻¹ ∈ D) :
    IsOriginalVariableLiouvilleGreenCoefficientSequence
      (fun z => -z ^ 2 * h z⁻¹) (fun z => g z⁻¹ / z ^ 4)
      (fun n z => A n z⁻¹) E := by
  rcases hA with ⟨hh, hg, hne, hAa, hA0, hrec⟩
  let H := fun z : ℂ => -z ^ 2 * h z⁻¹
  let G := fun z : ℂ => g z⁻¹ / z ^ 4
  let B := fun n : ℕ => fun z : ℂ => A n z⁻¹
  have hHd : AnalyticOnNhd ℂ H E := fun z hz =>
    (analyticAt_id.pow 2 |>.neg).mul
      ((hh _ (hE z hz).2).comp (f := fun z : ℂ => z⁻¹) (analyticAt_id.inv (hE z hz).1))
  have hGd : AnalyticOnNhd ℂ G E := fun z hz =>
    ((hg _ (hE z hz).2).comp (f := fun z : ℂ => z⁻¹) (analyticAt_id.inv (hE z hz).1)).div
      (analyticAt_id.pow 4) (pow_ne_zero _ (hE z hz).1)
  have hBd (n : ℕ) : AnalyticOnNhd ℂ (B n) E := fun z hz =>
    (hAa n _ (hE z hz).2).comp (f := fun z : ℂ => z⁻¹) (analyticAt_id.inv (hE z hz).1)
  have hinv₂ {z : ℂ} (hz : z ≠ 0) :
      deriv (deriv (fun w : ℂ => w⁻¹)) z = 2 / z ^ 3 := by
    rw [deriv_inv']
    have hd : HasDerivAt (fun w : ℂ => -(w ^ 2)⁻¹) (2 / z ^ 3) z :=
      ((((hasDerivAt_id z).pow 2).inv (pow_ne_zero _ hz)).neg).congr_deriv
        (by
          simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one]
          field_simp [hz]
          ring)
    exact hd.deriv
  have hcd {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : AnalyticAt ℂ f z⁻¹) :
      deriv (fun w => f w⁻¹) z = -deriv f z⁻¹ / z ^ 2 := by
    have hd := hf.differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz)
    exact hd.deriv.trans (by ring)
  have hcdd {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : AnalyticAt ℂ f z⁻¹) :
      deriv (deriv (fun w => f w⁻¹)) z =
        deriv (deriv f) z⁻¹ / z ^ 4 + 2 * deriv f z⁻¹ / z ^ 3 := by
    have hd := iteratedDeriv_comp_two hf.contDiffAt (analyticAt_id.inv hz).contDiffAt
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at hd
    rw [deriv_inv, hinv₂ hz] at hd
    exact hd.trans (by field_simp [hz])
  have hAd₁ : deriv (fun z : ℂ => -z ^ 2) = fun z => -2 * z := by
    funext z
    simpa only [Pi.pow_def, Pi.neg_def, id_eq, Nat.reduceSub, pow_one, mul_one,
      Nat.cast_ofNat, neg_mul] using
      (((hasDerivAt_id z).pow 2).neg).deriv
  have hAd₂ (z : ℂ) : deriv (deriv (fun z : ℂ => -z ^ 2)) z = -2 := by
    rw [hAd₁]
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (-2 : ℂ)).deriv
  have hH₁ (z : ℂ) (hz : z ∈ E) :
      deriv H z = -2 * z * h z⁻¹ + deriv h z⁻¹ := by
    have hd := (((hasDerivAt_id z).pow 2).neg).mul
      ((hh _ (hE z hz).2).differentiableAt.hasDerivAt.comp z (hasDerivAt_inv (hE z hz).1))
    exact hd.deriv.trans (by
      simp only [Pi.pow_apply, Pi.neg_apply, Function.comp_def, id_eq, Nat.reduceSub,
        pow_one, mul_one]
      field_simp [(hE z hz).1]
      ring)
  have hH₂ (z : ℂ) (hz : z ∈ E) : deriv (deriv H) z =
      -deriv (deriv h) z⁻¹ / z ^ 2 + 2 * deriv h z⁻¹ / z - 2 * h z⁻¹ := by
    have hd := deriv_deriv_smul_scomp
      (A := fun z : ℂ => -z ^ 2) (z := fun z : ℂ => z⁻¹) (W := h)
      (analyticAt_id.pow 2 |>.neg).contDiffAt
      (analyticAt_id.inv (hE z hz).1).contDiffAt (hh _ (hE z hz).2).contDiffAt
    simp only [smul_eq_mul] at hd
    rw [hAd₂, hAd₁, deriv_inv, hinv₂ (hE z hz).1] at hd
    exact hd.trans (by field_simp [(hE z hz).1]; ring)
  refine IsOriginalVariableLiouvilleGreenCoefficientSequence.mk (h := H) (g := G) (A := B)
    hHd hGd (fun z hz => mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hE z hz).1))
      (hne _ (hE z hz).2)) hBd (fun z hz => hA0 _ (hE z hz).2) ?_
  intro n z hz
  have hz0 := (hE z hz).1
  have hm := (hE z hz).2
  have hB₁ (n : ℕ) : deriv (B n) z = -deriv (A n) z⁻¹ / z ^ 2 := hcd hz0 (hAa n _ hm)
  have hB₂ (n : ℕ) : deriv (deriv (B n)) z =
      deriv (deriv (A n)) z⁻¹ / z ^ 4 + 2 * deriv (A n) z⁻¹ / z ^ 3 := hcdd hz0 (hAa n _ hm)
  have hR : G z * H z - deriv (deriv H) z / 2 + deriv H z ^ 2 / (4 * H z) =
      -(g z⁻¹ * h z⁻¹ - deriv (deriv h) z⁻¹ / 2 + deriv h z⁻¹ ^ 2 / (4 * h z⁻¹)) / z ^ 2 := by
    rw [hH₁ z hz, hH₂ z hz]
    dsimp only [G, H]
    field_simp [hz0, hne _ hm]
    ring
  rw [hB₁ (n + 1), hB₁ n, hB₂ n, hR, hH₁ z hz]
  dsimp only [B, H]
  calc
    _ = -(2 * deriv (A (n + 1)) z⁻¹) / z ^ 2 := by ring
    _ = -((g z⁻¹ * h z⁻¹ - deriv (deriv h) z⁻¹ / 2 +
        deriv h z⁻¹ ^ 2 / (4 * h z⁻¹)) * A n z⁻¹ -
          deriv h z⁻¹ * deriv (A n) z⁻¹ - h z⁻¹ * deriv (deriv (A n)) z⁻¹) / z ^ 2 := by
      rw [hrec n _ hm]
    _ = _ := by field_simp [hz0]; ring

/-- The phase-variable coefficient recurrence pulls back to the original
variable. Olver, Chapter 10, (2.08)–(2.10), pp. 365–366. -/
theorem IsComplexLiouvilleGreenCoefficientSequence.comp_phase
    {D E : Set ℂ} (hD : IsOpen D) {h g phase ψ : ℂ → ℂ}
    {A : ℕ → ℂ → ℂ} (hh : AnalyticOnNhd ℂ h D)
    (hg : AnalyticOnNhd ℂ g D) (hphase : AnalyticOnNhd ℂ phase D)
    (hne : ∀ z ∈ D, h z ≠ 0) (him : MapsTo phase D E)
    (hderiv : ∀ z ∈ D, deriv phase z = (h z)⁻¹)
    (hψ : ∀ z ∈ D, ψ (phase z) =
      g z * h z ^ 2 - h z * deriv (deriv h) z / 2 + deriv h z ^ 2 / 4)
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A E) :
    IsOriginalVariableLiouvilleGreenCoefficientSequence h g (fun n => A n ∘ phase) D := by
  refine ⟨hh, hg, hne, ?_, ?_, ?_⟩
  · intro n z hz
    exact (hA.2.1 n _ (him hz)).comp (hphase z hz)
  · intro z hz
    exact hA.2.2.1 _ (him hz)
  · intro n z hz
    have hphasedd : deriv (deriv phase) z = -deriv h z / h z ^ 2 := by
      have he : deriv phase =ᶠ[𝓝 z] fun t => (h t)⁻¹ :=
        eventually_of_mem (hD.mem_nhds hz) hderiv
      rw [he.deriv_eq]
      have hd := (hh z hz).differentiableAt.hasDerivAt.inv (hne z hz)
      exact hd.deriv.trans (by field_simp)
    have hcompd (s : ℕ) : deriv (A s ∘ phase) z = deriv (A s) (phase z) / h z := by
      have hd := (hA.2.1 s _ (him hz)).differentiableAt.hasDerivAt.comp z
        (hphase z hz).differentiableAt.hasDerivAt
      exact hd.deriv.trans (by rw [hderiv z hz]; ring)
    have hcompdd : deriv (deriv (A n ∘ phase)) z =
        deriv (deriv (A n)) (phase z) / h z ^ 2 -
          deriv (A n) (phase z) * deriv h z / h z ^ 2 := by
      have hd := iteratedDeriv_comp_two (hA.2.1 n _ (him hz)).contDiffAt
        (hphase z hz).contDiffAt
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at hd
      dsimp only [Function.comp_def]
      rw [hd, hderiv z hz, hphasedd]
      field_simp
      ring
    rw [hcompd (n + 1), hcompd n, hcompdd]
    simp only [Function.comp_apply]
    have hrec := hA.2.2.2 n (phase z) (him hz)
    have hpsi := hψ z hz
    calc
      2 * (deriv (A (n + 1)) (phase z) / h z) =
          (2 * deriv (A (n + 1)) (phase z)) / h z := by ring
      _ = (ψ (phase z) * A n (phase z) - deriv (deriv (A n)) (phase z)) / h z := by
        rw [hrec]
      _ = _ := by rw [hpsi]; field_simp [hne z hz]; ring

/-- Every coefficient has finite radial variation and a finite limit at a
higher pole. The Laurent numerators are analytic at the pole; `2*p<m+2`
is the strict pole-order condition. Olver, Chapter 10, Theorem 4.1(i), p. 369. -/
theorem boundedVariationOn_liouvilleGreenCoefficient_at_higherPole
    {F G h : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z₀ ρ θ : ℂ} {r : ℝ} {m p : ℕ}
    (hr : 0 < r) (hρ : ρ ≠ 0) (hθ : ‖θ‖ = 1) (hcut : θ / ρ ∈ slitPlane)
    (hm : 2 < m) (hp : 2 * p < m + 2)
    (hF : AnalyticOnNhd ℂ F (Metric.ball z₀ r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball z₀ r))
    (hFne : ∀ z ∈ Metric.ball z₀ r, F z ≠ 0)
    (hroot : ∀ z ∈ Metric.ball z₀ r, (z - z₀) / ρ ∈ slitPlane →
      h z ^ 2 * F z = (z - z₀) ^ m)
    (hA : IsOriginalVariableLiouvilleGreenCoefficientSequence h
      (fun z => G z / (z - z₀) ^ p) A
      {z | z ∈ Metric.ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane}) (n : ℕ) :
    BoundedVariationOn (fun t : ℝ => A n (z₀ + t * θ)) (Ioc 0 (r / 2)) ∧
      ∃ a : ℂ, Tendsto (fun t : ℝ => A n (z₀ + t * θ)) (𝓝[>] 0) (𝓝 a) := by
  sorry

/-- For a double pole with double-pole coefficient `-1/4`, every LG
coefficient extends analytically through the pole. Olver, Chapter 10,
Theorem 4.1(ii), p. 369. -/
theorem exists_analytic_extension_liouvilleGreenCoefficient_at_doublePole
    {F G h : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z₀ ρ : ℂ} {r : ℝ}
    (hr : 0 < r) (hρ : ρ ≠ 0)
    (hF : AnalyticOnNhd ℂ F (Metric.ball z₀ r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball z₀ r))
    (hFne : ∀ z ∈ Metric.ball z₀ r, F z ≠ 0) (hGzero : G z₀ = -1 / 4)
    (hroot : ∀ z ∈ Metric.ball z₀ r, (z - z₀) / ρ ∈ slitPlane →
      h z ^ 2 * F z = (z - z₀) ^ 2)
    (hA : IsOriginalVariableLiouvilleGreenCoefficientSequence h
      (fun z => G z / (z - z₀) ^ 2) A
      {z | z ∈ Metric.ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane}) (n : ℕ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, (z - z₀) / ρ ∈ slitPlane → B z = A n z := by
  let D := {z : ℂ | z ∈ ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane}
  have hDo : IsOpen D := isOpen_ball.inter
    (isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : ℂ => (z - z₀) / ρ)))
  have hDc : IsPreconnected D :=
    (isPathConnected_ball_inter_sub_div_slitPlane hr hρ).isConnected.isPreconnected
  rcases hA with ⟨hh, _, _, hAa, hA0, hrec⟩
  obtain ⟨S, hS, hSsq, hSeq⟩ := exists_analyticOnNhd_factor_of_sq_mul_eq_sub_pow
    hr hρ 1 hF hFne hh.continuousOn
    (by intro z hz hcut; simpa only [Nat.mul_one] using hroot z hz hcut)
  let H := fun z => (z - z₀) * S z
  have hH : AnalyticOnNhd ℂ H (ball z₀ r) := fun z hz =>
    (analyticAt_id.sub analyticAt_const).mul (hS z hz)
  have hhd (z : ℂ) (hz : z ∈ ball z₀ r) :
      deriv H z = S z + (z - z₀) * deriv S z := by
    simpa only [H, Pi.mul_def, id_eq, one_mul] using
      (((hasDerivAt_id z).sub_const z₀).mul (hS z hz).differentiableAt.hasDerivAt).deriv
  have hhdd (z : ℂ) (hz : z ∈ ball z₀ r) :
      deriv (deriv H) z = 2 * deriv S z + (z - z₀) * deriv (deriv S) z := by
    have he : deriv H =ᶠ[𝓝 z] (fun w => S w + (w - z₀) * deriv S w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hhd w hw
    rw [he.deriv_eq]
    have hd := (hS z hz).differentiableAt.hasDerivAt.add
      (((hasDerivAt_id z).sub_const z₀).mul (hS z hz).deriv.differentiableAt.hasDerivAt)
    exact hd.deriv.trans (by simp only [id_eq, one_mul]; ring)
  have heq (z : ℂ) (hz : z ∈ D) : h =ᶠ[𝓝 z] H := by
    filter_upwards [hDo.mem_nhds hz] with w hw
    simpa only [H, pow_one] using hSeq w hw.1 hw.2
  let R := fun z => S z * dslope G z₀ z - deriv S z / 2 +
    (z - z₀) * (deriv S z ^ 2 / (4 * S z) - deriv (deriv S) z / 2)
  have hR : AnalyticOnNhd ℂ R (ball z₀ r) := by
    intro z hz
    exact (((hS z hz).mul (hG.dslope z₀ z hz)).sub (hS.deriv z hz).div_const).add
      ((analyticAt_id.sub analyticAt_const).mul
        (((hS.deriv z hz).pow 2).div (analyticAt_const.mul (hS z hz))
          (mul_ne_zero (by norm_num) (hSsq z hz).1) |>.sub (hS.deriv.deriv z hz).div_const))
  have hRcoeff (z : ℂ) (hz : z ∈ D) :
      G z / (z - z₀) ^ 2 * h z - deriv (deriv h) z / 2 + deriv h z ^ 2 / (4 * h z) =
        R z := by
    have hzsub : z - z₀ ≠ 0 := (div_ne_zero_iff.mp (slitPlane_ne_zero hz.2)).1
    have hz0 : z ≠ z₀ := sub_ne_zero.mp hzsub
    rw [(heq z hz).eq_of_nhds, (heq z hz).deriv_eq, (heq z hz).deriv.deriv_eq,
      hhd z hz.1, hhdd z hz.1]
    dsimp only [H, R]
    rw [dslope_of_ne G hz0, slope_def_field, hGzero]
    field_simp [hzsub, (hSsq z hz.1).1]
    ring
  have hconstruct : ∀ n : ℕ, ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B (ball z₀ r) ∧ EqOn B (A n) D := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 1, fun _ _ => analyticAt_const, fun z hz => (hA0 z hz).symm⟩
    | succ n ih =>
      obtain ⟨B, hB, hBeq⟩ := ih
      let Q := fun z => (R z * B z - deriv H z * deriv B z - H z * deriv (deriv B) z) / 2
      have hQ : AnalyticOnNhd ℂ Q (ball z₀ r) := fun z hz =>
        ((((hR z hz).mul (hB z hz)).sub ((hH.deriv z hz).mul (hB.deriv z hz))).sub
          ((hH z hz).mul (hB.deriv.deriv z hz))).div_const
      obtain ⟨P, hPd⟩ := hQ.differentiableOn.isExactOn_ball
      have hPdiff : DifferentiableOn ℂ P (ball z₀ r) :=
        fun z hz => (hPd z hz).differentiableAt.differentiableWithinAt
      have hP := hPdiff.analyticOnNhd isOpen_ball
      have hDeq (z : ℂ) (hz : z ∈ D) : deriv (A (n + 1)) z = deriv P z := by
        have hBe : B =ᶠ[𝓝 z] A n := by
          filter_upwards [hDo.mem_nhds hz] with w hw
          exact hBeq hw
        have h := hrec n z hz
        rw [hRcoeff z hz, ← hBeq hz, ← hBe.deriv_eq, ← hBe.deriv.deriv_eq,
          (heq z hz).eq_of_nhds, (heq z hz).deriv_eq] at h
        rw [(hPd z hz.1).deriv]
        dsimp only [Q]
        linear_combination h / 2
      obtain ⟨c, hc⟩ := hDo.exists_eq_add_of_deriv_eq hDc
        (hAa (n + 1)).differentiableOn (hP.differentiableOn.mono (fun _ hz => hz.1))
        (fun z hz => hDeq z hz)
      exact ⟨fun z => P z + c, fun z hz => (hP z hz).add analyticAt_const, fun z hz => (hc hz).symm⟩
  obtain ⟨B, hB, hBeq⟩ := hconstruct n
  exact ⟨B, hB, fun z hz hcut => hBeq ⟨hz, hcut⟩⟩

/-- Moving a constant from the double-pole numerator to the squared parameter
sets the remaining pole coefficient to `-1/4`. Olver, Chapter 10, §4.2, p. 369. -/
theorem liouvilleGreen_doublePole_parameter_shift (F G : ℂ → ℂ) (z₀ u z : ℂ)
    (hF : F z₀ ≠ 0) :
    let c := (G z₀ + 1 / 4) / F z₀
    u ^ 2 * F z + G z = (u ^ 2 + c) * F z + (G z - c * F z) ∧
      G z₀ - c * F z₀ = -1 / 4 := by
  dsimp only
  constructor
  · ring
  · field_simp [hF]
    ring

/-- Convergent Laurent expansions at infinity imply finite variation on every
fixed radial tail. The integer exponents may be negative. Olver, Chapter 10,
Exercise 4.1, p. 369, first case. -/
theorem boundedVariationOn_liouvilleGreenCoefficient_at_infinity
    {F G h : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {ρ θ : ℂ} {r : ℝ} {m p : ℤ}
    (hr : 0 < r) (hρ : ρ ≠ 0) (hθ : ‖θ‖ = 1) (hcut : θ / ρ ∈ slitPlane)
    (hm : -2 < m) (hp : 2 * p < m - 2)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 r))
    (hFne : ∀ z ∈ Metric.ball 0 r, F z ≠ 0)
    (hroot : ∀ z : ℂ, 2 / r < ‖z‖ → z / ρ ∈ slitPlane →
      h z ^ 2 * z ^ m * F z⁻¹ = 1)
    (hA : IsOriginalVariableLiouvilleGreenCoefficientSequence h
      (fun z => z ^ p * G z⁻¹) A {z : ℂ | 2 / r < ‖z‖ ∧ z / ρ ∈ slitPlane}) (n : ℕ) :
    BoundedVariationOn (fun t : ℝ => A n (t * θ)) (Ioi (2 / r)) ∧
      ∃ a : ℂ, Tendsto (fun t : ℝ => A n (t * θ)) atTop (𝓝 a) := by
  sorry

/-- The exceptional inverse-square pair has analytic LG coefficients in the
reciprocal variable, and therefore convergent variation at infinity. Olver,
Chapter 10, Exercise 4.1, p. 369, second case. -/
theorem exists_analytic_extension_liouvilleGreenCoefficient_at_infinity
    {F G h : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {ρ : ℂ} {r : ℝ}
    (hr : 0 < r) (hρ : ρ ≠ 0)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 r))
    (hFne : ∀ z ∈ Metric.ball 0 r, F z ≠ 0) (hGzero : G 0 = -1 / 4)
    (hroot : ∀ z : ℂ, 2 / r < ‖z‖ → z / ρ ∈ slitPlane →
      h z ^ 2 * F z⁻¹ = z ^ 2)
    (hA : IsOriginalVariableLiouvilleGreenCoefficientSequence h
      (fun z => G z⁻¹ / z ^ 2) A {z : ℂ | 2 / r < ‖z‖ ∧ z / ρ ∈ slitPlane}) (n : ℕ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B (Metric.ball 0 (r / 2)) ∧
      ∀ z : ℂ, 2 / r < ‖z‖ → z / ρ ∈ slitPlane → B z⁻¹ = A n z := by
  let E := {w : ℂ | w ∈ ball 0 (r / 2) ∧ w / ρ⁻¹ ∈ slitPlane}
  let D := {z : ℂ | 2 / r < ‖z‖ ∧ z / ρ ∈ slitPlane}
  have hE (w : ℂ) (hw : w ∈ E) : w ≠ 0 ∧ w⁻¹ ∈ D := by
    have hw0 : w ≠ 0 := (div_ne_zero_iff.mp (slitPlane_ne_zero hw.2)).1
    refine ⟨hw0, ?_, ?_⟩
    · rw [norm_inv, inv_eq_one_div]
      apply (div_lt_div_iff₀ hr (norm_pos_iff.mpr hw0)).mpr
      have hwNorm : ‖w‖ < r / 2 := by
        simpa only [mem_ball, dist_zero_right] using hw.1
      linarith
    · simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm] using
        inv_mem_slitPlane hw.2
  let H := fun w : ℂ => -w ^ 2 * h w⁻¹
  have hInv : IsOriginalVariableLiouvilleGreenCoefficientSequence H
      (fun w => G w / w ^ 2) (fun n w => A n w⁻¹) E := by
    have hI := hA.comp_inv hE
    convert hI using 1
    funext w
    by_cases hw : w = 0
    · simp [hw]
    · simp only [inv_inv]
      field_simp [hw]
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  have hroot' (w : ℂ) (hw : w ∈ ball (0 : ℂ) (r / 2)) (hcut : w / ρ⁻¹ ∈ slitPlane) :
      H w ^ 2 * F w = w ^ 2 := by
    have hwE : w ∈ E := ⟨hw, hcut⟩
    have hsquare := hroot w⁻¹ (hE w hwE).2.1 (hE w hwE).2.2
    simp only [inv_inv] at hsquare
    calc
      _ = w ^ 4 * (h w⁻¹ ^ 2 * F w) := by dsimp only [H]; ring
      _ = w ^ 4 * (w⁻¹) ^ 2 := by rw [hsquare]
      _ = _ := by field_simp [(hE w hwE).1]
  obtain ⟨B, hB, hBeq⟩ := exists_analytic_extension_liouvilleGreenCoefficient_at_doublePole
    (F := F) (G := G) (h := H)
    (A := fun n w => A n w⁻¹) (z₀ := 0) (r := r / 2) (ρ := ρ⁻¹)
    (by positivity) (inv_ne_zero hρ) (hF.mono hsub) (hG.mono hsub)
    (fun w hw => hFne w (hsub hw)) hGzero (by simpa only [sub_zero] using hroot')
    (by simpa only [sub_zero] using hInv) n
  refine ⟨B, hB, fun z hz hcut => ?_⟩
  have hzpos : 0 < ‖z‖ := (div_pos (by norm_num : (0 : ℝ) < 2) hr).trans hz
  have hzinv : z⁻¹ ∈ ball (0 : ℂ) (r / 2) := by
    rw [mem_ball, dist_zero_right, norm_inv, inv_eq_one_div]
    apply (div_lt_div_iff₀ hzpos (by norm_num : (0 : ℝ) < 2)).mpr
    have hz' := (div_lt_iff₀ hr).mp hz
    nlinarith
  have hzinvcut : z⁻¹ / ρ⁻¹ ∈ slitPlane := by
    simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm] using
      inv_mem_slitPlane hcut
  simpa only [inv_inv] using hBeq z⁻¹ hzinv (by simpa only [sub_zero] using hzinvcut)

end Complex
