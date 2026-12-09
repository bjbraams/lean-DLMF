/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import DLMFMathlib.Analysis.SpecificLimits.RecurrenceContinuants

/-!
# Variable-coefficient second-order recurrence sequences

Product normalizations, power and ratio asymptotics, factorial normalizations and Miller's
algorithm from Kristensson, *Second Order Differential Equations*, Appendix B. The recurrence is
`x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n`. Continuants, fundamental pairs, minimal
solutions and summable defects live in
`DLMFMathlib.Analysis.SpecificLimits.RecurrenceContinuants`.

The fundamental pair uses the recurrence ratio theorem over `ℂ`. The continued-fraction
criterion uses the quotient of the solutions with initial values `(1, 0)` and `(0, 1)`.
Normalization by a factorial power gives Temme’s ratio asymptotics when root moduli differ.
A bounded solution identifies the minimal branch when the dominant root has modulus greater
than one.
Initial values are unrestricted unless a theorem explicitly imposes `x 1 = A 0 * x 0`.
The weighted geometric convolution estimate follows from its exact recurrence,
Mathlib's local complex-power derivative estimate, and a scaled-norm contraction bound.
An exact polynomial remainder proves the quadratic coefficient normalization without
restricting the constant sum of the limiting coefficients.
Summable coefficient defects give convergence with an explicit power-tail error bound.
Mathlib's discrete Grönwall inequality bounds the weighted energy; summable increment
norms give Cauchy convergence, and the integral test bounds the remaining tail.
The continuant determinant proof adapts the last-row and last-column expansions in Mathlib's
`CartanMatrix.extendPath_det` and `CartanMatrix.extendPath_minor`.
-/

public section

open Filter
open scoped Topology BigOperators Real Asymptotics

noncomputable section

namespace Complex.SecondOrderRecurrence

/-- Kristensson, Appendix B, Lemma B.4: multiplication by a finite product changes
the recurrence coefficients by one or two successive factors. No nonvanishing assumption
on the factors is needed for this forward identity. -/
theorem mul_prod_recurrence {A B x f : ℕ → ℂ}
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (n : ℕ) :
    x (n + 2) * (∏ j ∈ Finset.range (n + 2), f (j + 1)) =
      A (n + 1) * f (n + 2) *
        (x (n + 1) * (∏ j ∈ Finset.range (n + 1), f (j + 1))) +
      B (n + 1) * f (n + 2) * f (n + 1) *
        (x n * (∏ j ∈ Finset.range n, f (j + 1))) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, hx]
  ring

/-- Kristensson, Appendix B, Lemma B.4, corrected initialization: the transformed
initial coefficient is `A₀ f₁`. -/
theorem mul_prod_initial {A x f : ℕ → ℂ} (hx : x 1 = A 0 * x 0) :
    x 1 * f 1 = (A 0 * f 1) * x 0 := by rw [hx]; ring

/-- Kristensson, Appendix B, Lemma B.4: the explicit quadratic normalization
cancels the first two terms of the defect in the sum of recurrence coefficients. -/
theorem normalized_coefficient_sum {A B : ℕ → ℂ} {β₀ β₁ β₂ γ₀ γ₁ γ₂ : ℂ}
    (hne : β₀ + 2 * γ₀ ≠ 0)
    (hA : (fun n => A n - (β₀ + β₁ / n + β₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hB : (fun n => B n - (γ₀ + γ₁ / n + γ₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ))) :
    let c₁ := -(β₁ + γ₁) / (β₀ + 2 * γ₀)
    let c₂ := (c₁ * (β₀ - 2 * γ₁ - β₁ + γ₀ - c₁ * γ₀) - γ₂ - β₂) /
      (β₀ + 2 * γ₀)
    let f : ℕ → ℂ := fun n => 1 + c₁ / n + c₂ / (n : ℂ) ^ 2
    (fun n => A n * f (n + 1) + B n * f (n + 1) * f n - (β₀ + γ₀))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) := by
  intro c₁ c₂ f
  have h₁ : (β₀ + 2 * γ₀) * c₁ + β₁ + γ₁ = 0 := by
    dsimp only [c₁]
    field_simp [hne]
    ring
  have h₂ : (β₀ + 2 * γ₀) * c₂ + β₂ + γ₂ +
      c₁ * (β₁ + 2 * γ₁ - β₀ - γ₀) + γ₀ * c₁ ^ 2 = 0 := by
    dsimp only [c₂]
    field_simp [hne]
    ring
  clear_value c₁ c₂
  let F := fun t : ℂ => 1 + c₁ * t + c₂ * t ^ 2
  obtain ⟨H, hH, hident⟩ := Asymptotics.exists_continuous_quadratic_normalization_remainder
    β₀ β₁ β₂ γ₀ γ₁ γ₂ c₁ c₂ h₁ h₂
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)
  have hF : ContinuousAt F 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).continuousAt
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa only [F, f, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      div_eq_mul_inv, inv_pow, Function.comp_def] using hF.tendsto.comp ht
  have hfnext : Tendsto (fun n => f (n + 1)) atTop (𝓝 1) :=
    hf.comp (tendsto_add_atTop_nat 1)
  have hsmall : (fun n : ℕ => (n : ℂ)⁻¹) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) :=
    Asymptotics.isBigO_of_le _ (fun n => by simp)
  have hmain := (hsmall.pow 3).mul ((hH.tendsto.comp ht).isBigO_one ℝ)
  have hquadratic : (fun n : ℕ =>
      (β₀ + β₁ / n + β₂ / (n : ℂ) ^ 2) * f (n + 1) +
        (γ₀ + γ₁ / n + γ₂ / (n : ℂ) ^ 2) * f (n + 1) * f n - (β₀ + γ₀))
          =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) := by
    have hs : (fun n : ℕ => (n : ℝ)⁻¹ ^ 3 * 1) =
        (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) := by
      funext n
      norm_num [Real.rpow_neg, Real.rpow_ofNat, inv_pow]
    rw [hs] at hmain
    apply hmain.congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (1 + (n : ℂ)⁻¹) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + (n : ℝ)⁻¹ := by positivity
      have he : (1 + (n : ℂ)⁻¹) = ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [he]
      exact Complex.ofReal_ne_zero.mpr hp.ne'
    have hshift : (((n + 1 : ℕ) : ℂ))⁻¹ = (n : ℂ)⁻¹ / (1 + (n : ℂ)⁻¹) := by
      have hnplus : (n : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero n)
      push_cast
      field_simp [hn0, hn1, hnplus]
    have hFnow : F ((n : ℂ)⁻¹) = f n := by
      simp only [F, f, div_eq_mul_inv, inv_pow]
    have hFnext : F ((n : ℂ)⁻¹ / (1 + (n : ℂ)⁻¹)) = f (n + 1) := by
      rw [← hshift]
      simp only [F, f, div_eq_mul_inv, inv_pow]
    dsimp only [F] at hFnext hFnow
    have he := (hident (n : ℂ)⁻¹ hn1).symm
    dsimp only at he
    rw [hFnext, hFnow] at he
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow] using he
  have herrorA := hA.mul (hfnext.isBigO_one ℝ)
  have herrorB := (hB.mul (hfnext.isBigO_one ℝ)).mul (hf.isBigO_one ℝ)
  simp only [mul_one] at herrorA herrorB
  have herror := (herrorA.add herrorB).add hquadratic
  exact herror.congr_left (fun n => by ring)

/-- Kristensson, Appendix B, Theorem B.4: a solution that does not tend to zero has
the dominant power asymptotic with a first correction term. The power uses positive
integer bases and the principal complex logarithm. -/
theorem exists_power_asymptotic {A B x : ℕ → ℂ} {α β₁ β₂ γ₁ γ₂ : ℂ}
    (hα : ‖α‖ < 1)
    (hA : (fun n => A n - (1 + α + β₁ / n + β₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hB : (fun n => B n - (-α + γ₁ / n + γ₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (hne : ¬Tendsto x atTop (𝓝 0)) :
    ∃ C c : ℂ, C ≠ 0 ∧
      (fun n => x n / (C * (n : ℂ) ^ ((β₁ + γ₁) / (1 - α))) - 1 - c / n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  sorry

/-- The inverse square written as a real power. -/
theorem natCast_rpow_neg_two_eq (n : ℕ) : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]

/-- Second-order expansion of the successor ratio of powers:
`(1 + 1/n)^σ = 1 + σ/n + O(n⁻²)`. -/
theorem one_add_inv_cpow_sub_isBigO (σ : ℂ) :
    (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ σ - 1 - σ * (n : ℂ)⁻¹) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  simp only [natCast_rpow_neg_two_eq]
  refine Asymptotics.IsBigO.of_bound (4 * ‖σ‖ ^ 2 + ‖σ‖) ?_
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈2 * ‖σ‖⌉₊] with n hn2 hnσ
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnσ' : 2 * ‖σ‖ ≤ n := Nat.ceil_le.1 hnσ
  set z : ℂ := (n : ℂ)⁻¹
  have hz : ‖z‖ = (n : ℝ)⁻¹ := by simp [z]
  have hz2 : ‖z‖ ≤ 1 / 2 := by
    rw [hz]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hlog : ‖log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
    refine (norm_log_one_add_sub_self_le (by linarith)).trans ?_
    have : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [sq_nonneg ‖z‖]
  have hlogz : ‖log (1 + z)‖ ≤ 2 * ‖z‖ := by
    have := norm_sub_norm_le (log (1 + z)) z
    nlinarith [norm_nonneg z]
  set w := log (1 + z) * σ
  have hw : ‖w‖ ≤ 2 * ‖σ‖ * ‖z‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg σ]
  have hw1 : ‖w‖ ≤ 1 := by
    refine hw.trans ?_
    rw [hz, ← div_eq_mul_inv, div_le_one (by linarith)]
    exact hnσ'
  have h1z : (1 + z) ≠ 0 := fun h => by
    have : ‖(1 : ℂ)‖ ≤ ‖1 + z‖ + ‖z‖ := by
      simpa using norm_sub_le (1 + z) z
    rw [h, norm_zero] at this; simp at this; linarith
  have hexp := norm_exp_sub_one_sub_id_le hw1
  have heq : (1 + z) ^ σ - 1 - σ * z = (exp w - 1 - w) + σ * (log (1 + z) - z) := by
    rw [cpow_def_of_ne_zero h1z]; ring
  rw [heq, Real.norm_of_nonneg (by positivity)]
  calc ‖(exp w - 1 - w) + σ * (log (1 + z) - z)‖
      ≤ ‖exp w - 1 - w‖ + ‖σ‖ * ‖log (1 + z) - z‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ (2 * ‖σ‖ * ‖z‖) ^ 2 + ‖σ‖ * ‖z‖ ^ 2 := by
        gcongr
        · exact hexp.trans (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    _ = (4 * ‖σ‖ ^ 2 + ‖σ‖) * ((n : ℝ) ^ 2)⁻¹ := by
        rw [hz]; field_simp; ring

/-- Shifting an `O(n⁻²)` sequence by one keeps it `O(n⁻²)`. -/
theorem isBigO_succ_rpow_neg_two {u : ℕ → ℂ}
    (hu : u =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) :
    (fun n => u (n + 1)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  refine (hu.comp_tendsto (tendsto_add_atTop_nat 1)).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Function.comp_def, natCast_rpow_neg_two_eq, Nat.cast_add, Nat.cast_one,
    Real.norm_eq_abs, one_mul]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  gcongr
  linarith [hn']

/-- The successor difference of `c / n` is `O(n⁻²)`. -/
theorem isBigO_div_succ_sub_div (c : ℂ) :
    (fun n : ℕ => c / ((n + 1 : ℕ) : ℂ) - c / n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ‖c‖ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heq : c / ((n + 1 : ℕ) : ℂ) - c / n = -c * ((((n : ℝ) * (n + 1))⁻¹ : ℝ) : ℂ) := by
    push_cast at hn1 ⊢
    field_simp
    ring
  rw [heq, norm_mul, norm_neg, natCast_rpow_neg_two_eq, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  gcongr
  nlinarith

/-- Kristensson, Appendix B, Corollary B.1: the ratio expansion of a solution
having the dominant power asymptotic. -/
theorem ratio_power_asymptotic {A B x : ℕ → ℂ} {α β₁ β₂ γ₁ γ₂ : ℂ}
    (hα : ‖α‖ < 1)
    (hA : (fun n => A n - (1 + α + β₁ / n + β₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hB : (fun n => B n - (-α + γ₁ / n + γ₂ / (n : ℂ) ^ 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)))
    (hx : ∀ n, x (n + 2) = A (n + 1) * x (n + 1) + B (n + 1) * x n)
    (hne : ¬Tendsto x atTop (𝓝 0)) :
    (fun n => x (n + 1) / x n - 1 - (β₁ + γ₁) / ((1 - α) * n))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨C, c, hC, hu⟩ := exists_power_asymptotic hα hA hB hx hne
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (β₁ + γ₁) / (1 - α) := ⟨_, rfl⟩
  rw [← hσ] at hu
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℂ, ∀ n, D n = x n / (C * (n : ℂ) ^ σ) := ⟨_, fun _ => rfl⟩
  have hα1 : 1 - α ≠ 0 := by
    intro h
    have : α = 1 := by linear_combination -h
    rw [this, norm_one] at hα
    exact lt_irrefl _ hα
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hDlim : Tendsto D atTop (𝓝 1) := by
    have h1 := hu.trans_tendsto hn2
    have h2 : Tendsto (fun n : ℕ => c / (n : ℂ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat c
    have := (h1.add h2).const_add 1
    simp only [add_zero] at this
    exact this.congr fun n => by rw [hD]; ring
  have hDsucc : (fun n => D (n + 1) - D n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    have := ((isBigO_succ_rpow_neg_two hu).sub hu).add (isBigO_div_succ_sub_div c)
    refine this.congr_left fun n => ?_
    simp only [hD]
    push_cast
    ring
  have hDinv : (fun n => (D n)⁻¹) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (hDlim.inv₀ one_ne_zero).isBigO_one ℝ
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hp : (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ σ) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    have := hbase.cpow (tendsto_const_nhds (x := σ)) (by simp : (1 : ℂ) ∈ slitPlane)
    exact this.isBigO_one ℝ
  have h3 := (hp.mul hDsucc).mul hDinv
  simp only [one_mul, mul_one] at h3
  have hmain := (one_add_inv_cpow_sub_isBigO σ).add h3
  refine hmain.congr' ?_ (by rfl)
  filter_upwards [eventually_ge_atTop 1, hDlim.eventually_ne one_ne_zero] with n hn hDn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpn : (n : ℂ) ^ σ ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn0)
  have hpn1 : ((n + 1 : ℕ) : ℂ) ^ σ ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn1)
  have hxn : x n = C * (n : ℂ) ^ σ * D n := by rw [hD]; field_simp
  have hxn1 : x (n + 1) = C * ((n + 1 : ℕ) : ℂ) ^ σ * D (n + 1) := by rw [hD]; field_simp
  have hpow : (1 + (n : ℂ)⁻¹) ^ σ = ((n + 1 : ℕ) : ℂ) ^ σ / (n : ℂ) ^ σ := by
    have h := div_cpow_ofReal_nonneg (a := ((n + 1 : ℕ) : ℝ)) (b := (n : ℝ))
      (Nat.cast_nonneg _) (Nat.cast_nonneg n) σ
    push_cast at h ⊢
    rw [← h]
    congr 1
    field_simp
  rw [hxn, hxn1, hpow, hσ]
  field_simp
  ring

/-- The exact recurrence of the weighted geometric convolution, with positive
integer bases fixing the complex powers. Kristensson, Appendix B, Lemma B.8,
pp. 197–199. The initial step uses `n>=1`. -/
theorem weighted_geometric_convolution_succ (c : ℝ) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n + 1), (c : ℂ) ^ (n + 1 - k) *
      (((n + 1 : ℕ) : ℂ) / k) ^ lam) =
      1 + (c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam *
        (∑ k ∈ Finset.Icc 1 n, (c : ℂ) ^ (n - k) * ((n : ℂ) / k) ^ lam) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.sub_self, pow_zero, div_self hn1, one_cpow, mul_one]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul :
      ((1 + (n : ℂ)⁻¹) * ((n : ℂ) / k)) ^ lam =
        (1 + (n : ℂ)⁻¹) ^ lam * ((n : ℂ) / k) ^ lam := by
    simpa only [ofReal_add, ofReal_one, ofReal_inv, ofReal_div, ofReal_natCast] using
      mul_cpow_ofReal_nonneg (a := 1 + (n : ℝ)⁻¹) (b := (n : ℝ) / k)
        (by positivity) (by positivity) lam
  have hbase : ((n + 1 : ℕ) : ℂ) / k = (1 + (n : ℂ)⁻¹) * ((n : ℂ) / k) := by
    push_cast
    field_simp [hn0, hk0]
  rw [hbase, hmul, (by omega : n + 1 - k = n - k + 1), pow_succ]
  ring

/-- The convolution multiplier is eventually a contraction, with a fixed bound
strictly below one. Kristensson, Appendix B, Lemma B.8, pp. 197–199. -/
theorem eventually_norm_weighted_geometric_multiplier_le {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (lam : ℂ) :
    ∃ r : ℝ, c < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ‖(c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam‖ ≤ r := by
  obtain ⟨r, hcr, hr⟩ := exists_between hc1
  refine ⟨r, hcr, hr, ?_⟩
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hpow : Tendsto (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ lam)
      atTop (𝓝 ((1 : ℂ) ^ lam)) :=
    hbase.cpow tendsto_const_nhds (by simp : (1 : ℂ) ∈ slitPlane)
  have hlim : Tendsto (fun n : ℕ => ‖(c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam‖)
      atTop (𝓝 c) := by
    simpa [abs_of_pos hc] using (hpow.const_mul (c : ℂ)).norm
  exact (hlim.eventually_lt_const hcr).mono (fun _ h => h.le)

/-- Kristensson, Appendix B, Lemma B.8: a weighted geometric convolution converges
to the geometric-series sum, with error of order `1/n`. -/
theorem weighted_geometric_convolution {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (lam : ℂ) :
    (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (c : ℂ) ^ (n - k) * ((n : ℂ) / k) ^ lam) -
        (1 - (c : ℂ))⁻¹) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let S := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
    (c : ℂ) ^ (n - k) * ((n : ℂ) / k) ^ lam
  let a := fun n : ℕ => (c : ℂ) * (1 + (n : ℂ)⁻¹) ^ lam
  let L := (1 - (c : ℂ))⁻¹
  have hL : 1 + (c : ℂ) * L = L := by
    dsimp only [L]
    have hne : 1 - (c : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hc1).ne'
    field_simp
    ring
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hpower : (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ lam - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    have hs := (Complex.hasStrictDerivAt_cpow_const (c := lam)
      (by simp : (1 : ℂ) ∈ slitPlane)).hasDerivAt.isBigO_sub.comp_tendsto hbase
    have hnorm : (fun n : ℕ => (n : ℂ)⁻¹) =O[atTop]
        (fun n : ℕ => (n : ℝ)⁻¹) := Asymptotics.isBigO_of_le _ (fun n => by simp)
    have hp : (fun n : ℕ => (1 + (n : ℂ)⁻¹) ^ lam - 1) =O[atTop]
        (fun n : ℕ => (n : ℂ)⁻¹) := by
      simpa only [Function.comp_def, one_cpow, add_sub_cancel_left] using hs
    exact hp.trans hnorm
  have hforcing : (fun n => (a n - (c : ℂ)) * L) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    convert (hpower.const_mul_left (c : ℂ)).const_mul_left L using 1
    funext n
    dsimp only [a]
    ring
  obtain ⟨K, hK, hbound⟩ := hforcing.exists_pos
  obtain ⟨r, hcr, hr1, hr⟩ := eventually_norm_weighted_geometric_multiplier_le hc hc1 lam
  have hrec : ∀ᶠ n : ℕ in atTop, ‖S (n + 1) - L‖ ≤ r * ‖S n - L‖ + K / n := by
    filter_upwards [hr, hbound.bound, eventually_ge_atTop 1] with n hn hforce hn1
    have he : S (n + 1) - L = a n * (S n - L) + (a n - (c : ℂ)) * L := by
      have hs := weighted_geometric_convolution_succ c lam hn1
      dsimp only [a, S]
      linear_combination hs + hL
    rw [he]
    calc
      _ ≤ ‖a n * (S n - L)‖ + ‖(a n - (c : ℂ)) * L‖ := norm_add_le _ _
      _ ≤ r * ‖S n - L‖ + K / n := by
        rw [norm_mul]
        have hh : ‖(a n - (c : ℂ)) * L‖ ≤ K / n := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
            div_eq_mul_inv] using hforce
        exact add_le_add (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hh
  exact Asymptotics.isBigO_inv_natCast_of_eventually_norm_succ_le
    (hc.le.trans hcr.le) hr1 hK.le hrec

/-- Temme, §13.2, (13.1)–(13.3): the Casoratian of two recurrence solutions
multiplies by `-B (n + 1)` at each step. -/
theorem casoratian_add_one {A B f g : ℕ → ℂ}
    (hf : ∀ n, f (n + 2) = A (n + 1) * f (n + 1) + B (n + 1) * f n)
    (hg : ∀ n, g (n + 2) = A (n + 1) * g (n + 1) + B (n + 1) * g n)
    (n : ℕ) :
    f (n + 1) * g (n + 2) - f (n + 2) * g (n + 1) =
      -B (n + 1) * (f n * g (n + 1) - f (n + 1) * g n) := by
  rw [hf, hg]
  ring

private theorem tendsto_div_zero_of_eventually_bounded_of_ratio {f d : ℕ → ℂ} {w : ℂ}
    (hw : 1 < ‖w‖) (hd : Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 w))
    (hf : ∃ B : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ B) :
    Tendsto (fun n => f n / d n) atTop (𝓝 0) := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hw))
  have hdne : ∀ᶠ n in atTop, d n ≠ 0 := by
    filter_upwards [hd.eventually_ne hw0] with n hn h
    exact hn (by rw [h, div_zero])
  have hi := hd.norm.inv₀ (norm_ne_zero_iff.mpr hw0)
  have ht : Tendsto (fun n : ℕ => ‖‖d (n + 1)‖⁻¹‖ / ‖‖d n‖⁻¹‖) atTop (𝓝 (‖w‖⁻¹)) := by
    simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_div, inv_div,
      inv_div_inv] using hi
  have hS := summable_of_ratio_test_tendsto_lt_one (inv_lt_one_of_one_lt₀ hw)
    (hdne.mono fun n hn => inv_ne_zero (norm_ne_zero_iff.mpr hn)) ht
  obtain ⟨B, hB⟩ := hf
  have hT := hS.tendsto_atTop_zero.const_mul B
  simp only [mul_zero] at hT
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hB] with n hn
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (norm_nonneg _))


/-- For distinct limiting root moduli with the larger modulus greater than one, a bounded
solution is the minimal branch. A solution independent of it has the dominant ratio. -/
theorem tendsto_ratios_of_bounded_solution_of_root_gap {A B p q : ℕ → ℂ}
    {a b d₀ m₀ : ℂ} (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hBne : ∀ n, B (n + 1) ≠ 0) (hsum : d₀ + m₀ = a) (hprod : d₀ * m₀ = -b)
    (hroot : 1 < ‖d₀‖) (hmod : ‖m₀‖ < ‖d₀‖)
    (hp : ∀ n, p (n + 2) = A (n + 1) * p (n + 1) + B (n + 1) * p n)
    (hq : ∀ n, q (n + 2) = A (n + 1) * q (n + 1) + B (n + 1) * q n)
    (hW : p 0 * q 1 - p 1 * q 0 ≠ 0)
    (hBound : ∃ K : ℝ, ∀ᶠ n in atTop, ‖q n‖ ≤ K) :
    Tendsto (fun n => p (n + 1) / p n) atTop (𝓝 d₀) ∧
      Tendsto (fun n => q (n + 1) / q n) atTop (𝓝 m₀) := by
  obtain ⟨m, d, hm, hd, hind, hne, hmR, hdR, hmd⟩ :=
    exists_fundamental_pair hA hB hBne (by rwa [add_comm]) (by rwa [mul_comm]) hmod
  obtain ⟨⟨c, e⟩, hc, -⟩ := existsUnique_linear_combination hm hd hp hind
  obtain ⟨⟨c', e'⟩, hc', -⟩ := existsUnique_linear_combination hm hd hq hind
  have hQ := tendsto_div_zero_of_eventually_bounded_of_ratio hroot hdR hBound
  have hc'0 : c' = 0 := by
    have H := (hmd.const_mul e').const_add c'
    simp only [mul_zero, add_zero] at H
    apply tendsto_nhds_unique _ hQ
    apply H.congr'
    filter_upwards [hne] with n hn
    rw [hc', add_div, mul_div_assoc, mul_div_assoc, div_self hn.2, mul_one]
  have hqEq (n : ℕ) : q n = e' * m n := by
    simpa only [hc'0, zero_mul, zero_add] using hc' n
  have he' : e' ≠ 0 := by
    intro h
    exact hW (by rw [hqEq 0, hqEq 1, h]; ring)
  have hc0 : c ≠ 0 := by
    intro h
    exact hW (by rw [hqEq 0, hqEq 1, hc 0, hc 1, h]; ring)
  refine ⟨(tendsto_ratio_linear_combination (hne.mono fun _ h => h.2) hmd hdR hc0).congr
    (fun n => by rw [hc n, hc (n + 1)]), hmR.congr fun n => ?_⟩
  rw [hqEq n, hqEq (n + 1), mul_div_mul_left _ _ he']

/-- Dividing the successor power by the current power tends to one. -/
private theorem tendsto_succ_natCast_cpow_div_natCast_cpow (s : ℂ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ s / (n : ℂ) ^ s) atTop (𝓝 1) := by
  have ht := (continuousAt_cpow_const (b := s) (show (1 : ℂ) ∈ slitPlane by simp)).tendsto
    |>.comp (tendsto_natCast_div_add_atTop (1 : ℂ))
  have ht' : Tendsto (fun n : ℕ => ((n : ℂ) / (n + 1)) ^ s) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_cpow] using ht
  have hratio : Tendsto (fun n : ℕ => (n : ℂ) ^ s / ((n + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 1) := by
    refine ht'.congr (fun n => ?_)
    simpa only [ofReal_add, ofReal_one, ofReal_natCast, Nat.cast_add, Nat.cast_one] using
      div_cpow_ofReal_nonneg (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (Nat.cast_nonneg n) (by positivity) s
  simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero

/-- A nonzero power-law asymptotic is equivalent to convergence after division by the power. -/
private theorem isEquivalent_const_mul_natCast_cpow_iff {f : ℕ → ℂ} {c s : ℂ} (hc : c ≠ 0) :
    (f ~[atTop] fun n : ℕ => c * (n : ℂ) ^ s) ↔
      Tendsto (fun n : ℕ => f n / (n : ℂ) ^ s) atTop (𝓝 c) := by
  have hp : ∀ᶠ n : ℕ in atTop, (n : ℂ) ^ s ≠ 0 := (eventually_ne_atTop 0).mono
    fun n hn => cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hp.mono fun _ hn => mul_ne_zero hc hn)]
  constructor
  · intro h
    have h' := h.const_mul c
    rw [mul_one] at h'
    refine h'.congr' (hp.mono fun n hn => ?_)
    dsimp only [Pi.div_apply]
    field_simp
  · intro h
    have h' := h.div_const c
    rw [div_self hc] at h'
    exact h'.congr fun n => by rw [Pi.div_apply, div_div, mul_comm ((n : ℂ) ^ s) c]

/-- Normalizing by a factorial power reduces power-law coefficient sequences to
a recurrence with convergent coefficients. -/
private theorem exists_factorial_normalized_fundamental_pair
    {a b : ℕ → ℂ} {a₀ b₀ r₁ r₂ σ : ℂ}
    (ha : Tendsto (fun j : ℕ => a j / ((j + 1 : ℕ) : ℂ) ^ σ) atTop (𝓝 a₀))
    (hb : Tendsto (fun j : ℕ => b j / (((j + 1 : ℕ) : ℂ) ^ σ * (j : ℂ) ^ σ))
      atTop (𝓝 b₀))
    (hb₀ : ∀ᶠ j in atTop, b j ≠ 0)
    (hsum : r₁ + r₂ = -a₀) (hprod : r₁ * r₂ = b₀) (hmod : ‖r₂‖ < ‖r₁‖) :
    ∃ N : ℕ, ∃ d m : ℕ → ℂ,
      (∀ n, N ≤ n → d (n + 2) + a (n + 1) * d (n + 1) +
        b (n + 1) * d n = 0) ∧
      (∀ n, N ≤ n → m (n + 2) + a (n + 1) * m (n + 1) +
        b (n + 1) * m n = 0) ∧
      d N * m (N + 1) - d (N + 1) * m N ≠ 0 ∧
      (∀ᶠ n in atTop, d n ≠ 0 ∧ m n ≠ 0) ∧
      Tendsto (fun n : ℕ => (d (n + 1) / d n) / (n : ℂ) ^ σ) atTop (𝓝 r₁) ∧
      Tendsto (fun n : ℕ => (m (n + 1) / m n) / (n : ℂ) ^ σ) atTop (𝓝 r₂) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb₀
  let S (n : ℕ) : ℂ := ((n.factorial : ℕ) : ℂ) ^ σ
  have hS (n : ℕ) : S n ≠ 0 := cpow_ne_zero_iff.mpr
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  have hS' (n : ℕ) : S (n + 1) = (((n + 1 : ℕ) : ℂ) ^ σ) * S n := by
    simp only [S, Nat.factorial_succ, Nat.cast_mul, natCast_mul_natCast_cpow]
  let A (j : ℕ) := a (j + N) / ((j + N + 1 : ℕ) : ℂ) ^ σ
  let B (j : ℕ) := b (j + N) / (((j + N + 1 : ℕ) : ℂ) ^ σ * ((j + N : ℕ) : ℂ) ^ σ)
  have hA : Tendsto A atTop (𝓝 (-(r₂ + r₁))) := by
    simpa only [A, Function.comp_def, add_comm r₂, hsum, neg_neg] using
      ha.comp (tendsto_add_atTop_nat N)
  have hB : Tendsto B atTop (𝓝 (r₂ * r₁)) := by
    simpa only [B, Function.comp_def, mul_comm r₂, hprod] using
      hb.comp (tendsto_add_atTop_nat N)
  have hBne (p : ℕ) : B (p + 1) ≠ 0 := by
    refine div_ne_zero (hN _ (by omega)) (mul_ne_zero ?_ ?_)
    · exact cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    · exact cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have ha' := hA.comp (tendsto_add_atTop_nat 1)
  have hb' := hB.comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, d, hm, hd, hind, hne, hmrat, hdrat, hmd⟩ :=
    exists_fundamental_pair_of_recurrence hmod ha' hb' hBne
  have hshift : Tendsto (fun n : ℕ => n - N) atTop atTop := tendsto_sub_atTop_nat N
  let F (x : ℕ → ℂ) (n : ℕ) : ℂ := S n * x (n - N)
  have hrec (x : ℕ → ℂ)
      (hx : ∀ p, x (p + 2) + A (p + 1) * x (p + 1) + B (p + 1) * x p = 0)
      (n : ℕ) (hn : N ≤ n) :
      F x (n + 2) + a (n + 1) * F x (n + 1) + b (n + 1) * F x n = 0 := by
    have hn₁ : n + 1 - N = n - N + 1 := by omega
    have hn₂ : n + 2 - N = n - N + 2 := by omega
    have hj : n - N + 1 + N = n + 1 := by omega
    have h₁ : ((n + 1 : ℕ) : ℂ) ^ σ ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    have h₂ : ((n + 2 : ℕ) : ℂ) ^ σ ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    have he := hx (n - N)
    dsimp only [A, B] at he
    rw [hj] at he
    dsimp only [F]
    rw [hn₁, hn₂, hS' (n + 1), hS' n]
    field_simp at he
    linear_combination S n * he
  have hlim (x : ℕ → ℂ) (r : ℂ)
      (h : Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 r)) :
      Tendsto (fun n : ℕ => (F x (n + 1) / F x n) / (n : ℂ) ^ σ) atTop (𝓝 r) := by
    have ht := (tendsto_succ_natCast_cpow_div_natCast_cpow σ).mul (h.comp hshift)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [F, Function.comp_def]
    rw [hS' n, show n + 1 - N = n - N + 1 by omega, mul_assoc,
      mul_div_assoc, mul_div_mul_left _ _ (hS n), div_mul_eq_mul_div]
  refine ⟨N, F d, F m, hrec d hd, hrec m hm, ?_, ?_, hlim d r₁ hdrat, hlim m r₂ hmrat, ?_⟩
  · dsimp only [F]
    rw [Nat.sub_self, Nat.add_sub_cancel_left]
    have he : S N * d 0 * (S (N + 1) * m 1) - S (N + 1) * d 1 * (S N * m 0) =
        -(S N * S (N + 1) * (m 0 * d 1 - m 1 * d 0)) := by ring
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hS _) (hS _)) hind)
  · exact (hshift.eventually hne).mono fun n h =>
      ⟨mul_ne_zero (hS n) h.2, mul_ne_zero (hS n) h.1⟩
  · exact (hmd.comp hshift).congr fun n => by
      simpa only [Function.comp_def, F] using (mul_div_mul_left _ _ (hS n)).symm

/-- Shifting the base of a power normalization by one preserves its limit. -/
private theorem tendsto_div_succ_natCast_cpow_of_tendsto_div_natCast_cpow
    {f : ℕ → ℂ} {s c : ℂ}
    (h : Tendsto (fun n : ℕ => f n / (n : ℂ) ^ s) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => f n / ((n + 1 : ℕ) : ℂ) ^ s) atTop (𝓝 c) := by
  have ht := h.div (tendsto_succ_natCast_cpow_div_natCast_cpow s) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
  exact div_div_div_cancel_right₀
    (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))) _ _

/-- After factorial normalization, the second coefficient differs from its
power-normalized value by the difference of the exponents and a successor factor. -/
private theorem tendsto_div_mul_cpow_of_power_limit {f : ℕ → ℂ} {σ τ c e : ℂ}
    (h : Tendsto (fun n : ℕ => f n / (n : ℂ) ^ τ) atTop (𝓝 c))
    (hp : Tendsto (fun n : ℕ => (n : ℂ) ^ (τ - 2 * σ)) atTop (𝓝 e)) :
    Tendsto (fun n : ℕ => f n / (((n + 1 : ℕ) : ℂ) ^ σ * (n : ℂ) ^ σ))
      atTop (𝓝 (c * e)) := by
  have ht := (h.mul hp).div (tendsto_succ_natCast_cpow_div_natCast_cpow σ) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h₀ : (n : ℂ) ^ σ ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn')
  have h₁ : (n : ℂ) ^ τ ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn')
  have h₂ : ((n + 1 : ℕ) : ℂ) ^ σ ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have he : (n : ℂ) ^ τ = (n : ℂ) ^ (τ - 2 * σ) * ((n : ℂ) ^ σ * (n : ℂ) ^ σ) := by
    rw [← cpow_add _ _ hn', ← cpow_add _ _ hn']
    congr 1
    ring
  dsimp only [Pi.div_apply, Pi.mul_apply]
  field_simp [h₀, h₁, h₂]
  rw [he]
  ring

/-- A function with a nonzero power asymptotic is eventually nonzero. -/
private theorem eventually_ne_zero_of_isEquivalent_const_mul_cpow {f : ℕ → ℂ} {s c : ℂ} (hc : c ≠ 0)
    (h : f ~[atTop] fun n : ℕ => c * (n : ℂ) ^ s) : ∀ᶠ n in atTop, f n ≠ 0 :=
  (((isEquivalent_const_mul_natCast_cpow_iff hc).mp h).eventually_ne hc).mono
    fun n hn he => hn (by simp only [he, zero_div])

/-- Temme, Theorem 13.1, case `α > β/2`: a dominant/minimal pair for power-law
recurrence coefficients. Recurrences and independence are required only on a tail. -/
theorem exists_power_ratio_pair_of_lt {a b : ℕ → ℂ} {a₀ b₀ : ℂ} {α β : ℝ}
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (hα : β / 2 < α)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ (β : ℂ)) :
    ∃ N : ℕ, ∃ d m : ℕ → ℂ,
      (∀ n, N ≤ n → d (n + 2) + a (n + 1) * d (n + 1) +
        b (n + 1) * d n = 0) ∧
      (∀ n, N ≤ n → m (n + 2) + a (n + 1) * m (n + 1) +
        b (n + 1) * m n = 0) ∧
      d N * m (N + 1) - d (N + 1) * m N ≠ 0 ∧
      (fun n => d (n + 1) / d n) ~[atTop]
        (fun n : ℕ => -a₀ * (n : ℂ) ^ (α : ℂ)) ∧
      (fun n => m (n + 1) / m n) ~[atTop]
        (fun n : ℕ => -(b₀ / a₀) * (n : ℂ) ^ ((β - α : ℝ) : ℂ)) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  have ha' := (isEquivalent_const_mul_natCast_cpow_iff ha₀).mp ha
  have hb' := (isEquivalent_const_mul_natCast_cpow_iff hb₀).mp hb
  have hp : Tendsto (fun n : ℕ => (n : ℂ) ^ ((β : ℂ) - 2 * (α : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn : Tendsto (fun x : ℝ => x ^ (-(2 * α - β))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    refine (hn.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [Function.comp_apply, norm_natCast_cpow_of_pos hn']
    congr 1
    norm_num [sub_re, mul_re]
  have hB := tendsto_div_mul_cpow_of_power_limit hb' hp
  rw [mul_zero] at hB
  have hmod : ‖(0 : ℂ)‖ < ‖-a₀‖ := by simpa only [norm_zero, norm_neg] using norm_pos_iff.mpr ha₀
  obtain ⟨N, d, m, hd, hm, hind, hne, hdl, hml, hmd⟩ :=
    exists_factorial_normalized_fundamental_pair
      (tendsto_div_succ_natCast_cpow_of_tendsto_div_natCast_cpow ha') hB
      (eventually_ne_zero_of_isEquivalent_const_mul_cpow hb₀ hb) (add_zero (-a₀))
      (mul_zero (-a₀)) hmod
  refine ⟨N, d, m, hd, hm, hind,
    (isEquivalent_const_mul_natCast_cpow_iff (neg_ne_zero.mpr ha₀)).mpr hdl, ?_, hmd⟩
  have hMa := (hml.add ha').comp (tendsto_add_atTop_nat 1)
  rw [zero_add] at hMa
  have hBb := (hb'.neg).comp (tendsto_add_atTop_nat 1)
  have hlim := (hBb.div hMa ha₀)
  have hshift : Tendsto (fun n : ℕ => (m (n + 1) / m n) / ((n + 1 : ℕ) : ℂ) ^ ((β - α : ℝ) : ℂ))
      atTop (𝓝 (-(b₀ / a₀))) := by
    rw [← neg_div]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N, hne, (tendsto_add_atTop_nat 1).eventually hne,
      hMa.eventually_ne ha₀] with n hn h₀ h₁ ha₁
    let p := ((n + 1 : ℕ) : ℂ)
    have hp₀ : p ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow (s : ℂ) : p ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp₀)
    have hma : m (n + 2) / m (n + 1) / p ^ (α : ℂ) + a (n + 1) / p ^ (α : ℂ) ≠ 0 :=
      ha₁
    have hpw : p ^ (β : ℂ) = p ^ ((β - α : ℝ) : ℂ) * p ^ (α : ℂ) := by
      rw [← cpow_add _ _ hp₀]
      congr 1
      push_cast
      ring
    dsimp only [Function.comp_def, Pi.div_apply, Pi.add_apply, p] at *
    apply (div_eq_iff hma).2
    rw [hpw]
    field_simp [h₀.2, h₁.2, hpow]
    linear_combination -(hm n hn)
  have h := hshift.mul (tendsto_succ_natCast_cpow_div_natCast_cpow (((β - α : ℝ) : ℂ)))
  rw [mul_one] at h
  apply (isEquivalent_const_mul_natCast_cpow_iff (neg_ne_zero.mpr (div_ne_zero hb₀ ha₀))).mpr
  refine h.congr fun n => ?_
  have hpow : (((n + 1 : ℕ) : ℂ) ^ ((β - α : ℝ) : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  rw [← mul_div_assoc, div_mul_cancel₀ _ hpow]

/-- Temme, Theorem 13.1, case `α = β/2` with unequal root moduli: the two ratio
asymptotics and minimality for coefficients of the same characteristic scale. -/
theorem exists_power_ratio_pair_of_root_gap {a b : ℕ → ℂ} {a₀ b₀ r₁ r₂ : ℂ} {α : ℝ}
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ ((2 * α : ℝ) : ℂ))
    (hsum : r₁ + r₂ = -a₀) (hprod : r₁ * r₂ = b₀) (hmod : ‖r₂‖ < ‖r₁‖) :
    ∃ N : ℕ, ∃ d m : ℕ → ℂ,
      (∀ n, N ≤ n → d (n + 2) + a (n + 1) * d (n + 1) +
        b (n + 1) * d n = 0) ∧
      (∀ n, N ≤ n → m (n + 2) + a (n + 1) * m (n + 1) +
        b (n + 1) * m n = 0) ∧
      d N * m (N + 1) - d (N + 1) * m N ≠ 0 ∧
      (fun n => d (n + 1) / d n) ~[atTop]
        (fun n : ℕ => r₁ * (n : ℂ) ^ (α : ℂ)) ∧
      (fun n => m (n + 1) / m n) ~[atTop]
        (fun n : ℕ => r₂ * (n : ℂ) ^ (α : ℂ)) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  have ha' := (isEquivalent_const_mul_natCast_cpow_iff ha₀).mp ha
  have hb' := (isEquivalent_const_mul_natCast_cpow_iff hb₀).mp hb
  have ht := tendsto_div_mul_cpow_of_power_limit hb'
    (show Tendsto (fun n : ℕ => (n : ℂ) ^ (((2 * α : ℝ) : ℂ) - 2 * (α : ℂ))) atTop
      (𝓝 1) by simp)
  rw [mul_one] at ht
  obtain ⟨N, d, m, hd, hm, hind, _, hdl, hml, hmd⟩ :=
    exists_factorial_normalized_fundamental_pair
      (tendsto_div_succ_natCast_cpow_of_tendsto_div_natCast_cpow ha') ht
      (eventually_ne_zero_of_isEquivalent_const_mul_cpow hb₀ hb) hsum hprod hmod
  have hroots : r₁ * r₂ ≠ 0 := hprod ▸ hb₀
  exact ⟨N, d, m, hd, hm, hind,
    (isEquivalent_const_mul_natCast_cpow_iff (left_ne_zero_of_mul hroots)).mpr hdl,
    (isEquivalent_const_mul_natCast_cpow_iff (right_ne_zero_of_mul hroots)).mpr hml, hmd⟩

/-- The equal-modulus growth theorem after division by a factorial power. -/
private theorem limsup_factorial_normalized_of_limit {a b x : ℕ → ℂ}
    {r₁ r₂ : ℂ} {σ : ℝ}
    (ha : Tendsto (fun n : ℕ => a n / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ))
      atTop (𝓝 (-(r₁ + r₂))))
    (hb : Tendsto (fun n : ℕ =>
      b n / (((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) * (n : ℂ) ^ (σ : ℂ)))
      atTop (𝓝 (r₁ * r₂)))
    (hr : ‖r₂‖ = ‖r₁‖) (hr₁ : r₁ ≠ 0)
    (hx : ∀ᶠ n in atTop, x (n + 2) + a (n + 1) * x (n + 1) + b (n + 1) * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    limsup (fun n : ℕ => (‖x n‖ * (n.factorial : ℝ) ^ (-σ)) ^ ((n : ℝ)⁻¹))
      atTop = ‖r₁‖ := by
  let S (n : ℕ) : ℂ := (n.factorial : ℂ) ^ (σ : ℂ)
  let A (n : ℕ) : ℂ := a (n + 1) / ((n + 2 : ℕ) : ℂ) ^ (σ : ℂ)
  let B (n : ℕ) : ℂ := b (n + 1) /
    (((n + 2 : ℕ) : ℂ) ^ (σ : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ))
  let y (n : ℕ) : ℂ := x n / S n
  have hS (n : ℕ) : S n ≠ 0 := cpow_ne_zero_iff.mpr
    (Or.inl (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  have hS' (n : ℕ) : S (n + 1) = ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) * S n := by
    simp only [S, Nat.factorial_succ, Nat.cast_mul, natCast_mul_natCast_cpow]
  have hA : Tendsto A atTop (𝓝 (-(r₁ + r₂))) := ha.comp (tendsto_add_atTop_nat 1)
  have hB : Tendsto B atTop (𝓝 (r₁ * r₂)) := hb.comp (tendsto_add_atTop_nat 1)
  have hrec : ∀ᶠ n in atTop, y (n + 2) + A n * y (n + 1) + B n * y n = 0 := by
    refine hx.mono fun n hn => ?_
    have hpow (j : ℕ) : ((j + 1 : ℕ) : ℂ) ^ (σ : ℂ) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    dsimp only [y, A, B]
    rw [hS' (n + 1), hS' n]
    field_simp [hS n, hpow n, hpow (n + 1)]
    linear_combination ((((n + 1 + 1 : ℕ) : ℂ) ^ (σ : ℂ))⁻¹) * hn
  have hy : ∃ᶠ n in atTop, y n ≠ 0 := hne.mono fun n hn => div_ne_zero hn (hS n)
  convert limsup_norm_rpow_inv_natCast_of_equal_root_moduli hA hB hr hr₁ hrec hy using 2
  funext n
  rw [show ‖y n‖ = ‖x n‖ * (n.factorial : ℝ) ^ (-σ) by
    dsimp only [y, S]
    rw [norm_div, norm_natCast_cpow_of_pos (Nat.factorial_pos n), ofReal_re,
      Real.rpow_neg (by positivity), div_eq_mul_inv]]

/-- Temme, Theorem 13.1: equal-modulus characteristic roots determine the
factorially normalized upper exponential growth rate of every nontrivial tail solution. -/
theorem limsup_factorial_normalized_of_equal_root_moduli
    {a b x : ℕ → ℂ} {a₀ b₀ r₁ r₂ : ℂ} {α : ℝ}
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ ((2 * α : ℝ) : ℂ))
    (hsum : r₁ + r₂ = -a₀) (hprod : r₁ * r₂ = b₀) (hmod : ‖r₁‖ = ‖r₂‖)
    (hx : ∀ᶠ n in atTop, x (n + 2) + a (n + 1) * x (n + 1) +
      b (n + 1) * x n = 0) (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    limsup (fun n : ℕ => (‖x n‖ * (n.factorial : ℝ) ^ (-α)) ^ ((n : ℝ)⁻¹))
      atTop = ‖r₁‖ := by
  have ha' := (isEquivalent_const_mul_natCast_cpow_iff ha₀).mp ha
  have hb' := (isEquivalent_const_mul_natCast_cpow_iff hb₀).mp hb
  have hb'' := tendsto_div_mul_cpow_of_power_limit hb'
    (show Tendsto (fun n : ℕ => (n : ℂ) ^ (((2 * α : ℝ) : ℂ) - 2 * (α : ℂ))) atTop
      (𝓝 1) by simp)
  rw [mul_one] at hb''
  have ha'' := tendsto_div_succ_natCast_cpow_of_tendsto_div_natCast_cpow ha'
  rw [← hprod] at hb''
  have hsum' : -(r₁ + r₂) = a₀ := by rw [hsum, neg_neg]
  rw [← hsum'] at ha''
  exact limsup_factorial_normalized_of_limit ha'' hb'' hmod.symm
    (left_ne_zero_of_mul (hprod ▸ hb₀)) hx hne

/-- Temme, Theorem 13.1, case `α < β/2`: the upper exponential growth rate after
factorial normalization is `√‖b₀‖`. -/
theorem limsup_factorial_normalized_of_lt {a b x : ℕ → ℂ}
    {a₀ b₀ : ℂ} {α β : ℝ} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (hα : α < β / 2)
    (ha : a ~[atTop] fun n : ℕ => a₀ * (n : ℂ) ^ (α : ℂ))
    (hb : b ~[atTop] fun n : ℕ => b₀ * (n : ℂ) ^ (β : ℂ))
    (hx : ∀ᶠ n in atTop, x (n + 2) + a (n + 1) * x (n + 1) +
      b (n + 1) * x n = 0) (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    limsup (fun n : ℕ => (‖x n‖ * (n.factorial : ℝ) ^ (-β / 2)) ^ ((n : ℝ)⁻¹))
      atTop = Real.sqrt ‖b₀‖ := by
  let σ := β / 2
  let r := (-b₀) ^ (1 / 2 : ℂ)
  have hrSq : r ^ 2 = -b₀ := by
    dsimp only [r]
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have hrProd : r * (-r) = b₀ := by
    linear_combination -hrSq
  have hrNorm : ‖r‖ = Real.sqrt ‖b₀‖ := by
    rw [← Real.sqrt_sq (norm_nonneg r)]
    congr 1
    rw [← norm_pow, hrSq, norm_neg]
  have ha' := (isEquivalent_const_mul_natCast_cpow_iff ha₀).mp ha
  have hb' := (isEquivalent_const_mul_natCast_cpow_iff hb₀).mp hb
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ ((α : ℂ) - (σ : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn := tendsto_rpow_neg_atTop (show 0 < σ - α by dsimp [σ]; linarith)
    refine (hn.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [Function.comp_apply, norm_natCast_cpow_of_pos hn']
    congr 1
    simp
  have hA : Tendsto (fun n : ℕ => a n / (n : ℂ) ^ (σ : ℂ)) atTop (𝓝 0) := by
    have H := ha'.mul hpow
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_sub _ _ hn', div_mul_div_cancel₀]
    exact cpow_ne_zero_iff.mpr (Or.inl hn')
  have ha'' := tendsto_div_succ_natCast_cpow_of_tendsto_div_natCast_cpow hA
  have hb'' := tendsto_div_mul_cpow_of_power_limit hb'
    (show Tendsto (fun n : ℕ => (n : ℂ) ^ ((β : ℂ) - 2 * (σ : ℂ))) atTop (𝓝 1) by
      have hσ : (β : ℂ) - 2 * (σ : ℂ) = 0 := by
        dsimp [σ]
        push_cast
        ring
      simp [hσ])
  rw [mul_one, ← hrProd] at hb''
  have h := limsup_factorial_normalized_of_limit
    (show Tendsto _ atTop (𝓝 (-(r + -r))) by simpa using ha'') hb''
    (norm_neg r) (left_ne_zero_of_mul (hrProd ▸ hb₀)) hx hne
  simpa only [σ, neg_div, hrNorm] using h

/-- Temme, §13.4, (13.4)–(13.10): Miller's approximation formed from a
minimal/dominant pair and a weighted normalization. Divisions are totalized. -/
@[expose] def millerApproximation (f g weight : ℕ → ℂ) (s : ℂ) (N n : ℕ) : ℂ :=
  s * (f n - f (N + 1) / g (N + 1) * g n) /
    ∑ j ∈ Finset.range (N + 1), weight j * (f j - f (N + 1) / g (N + 1) * g j)

/-- The defining finite-sum formula for Miller's normalized approximation,
Temme, §13.4, (13.4)–(13.10). -/
theorem millerApproximation_def (f g weight : ℕ → ℂ) (s : ℂ) (N n : ℕ) :
    millerApproximation f g weight s N n =
      s * (f n - f (N + 1) / g (N + 1) * g n) /
        ∑ j ∈ Finset.range (N + 1), weight j *
          (f j - f (N + 1) / g (N + 1) * g j) := rfl

/-- Temme, §13.4, (13.4)–(13.10): convergence of Miller's approximation requires
the weighted dominant contamination to vanish in addition to minimality. -/
theorem tendsto_millerApproximation {f g weight : ℕ → ℂ} {s : ℂ}
    (hs : s ≠ 0) (hf : HasSum (fun n => weight n * f n) s)
    (hminimal : Tendsto (fun n => f n / g n) atTop (𝓝 0))
    (hcontamination : Tendsto (fun N => f (N + 1) / g (N + 1) *
      ∑ j ∈ Finset.range (N + 1), weight j * g j) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun N => millerApproximation f g weight s N n) atTop (𝓝 (f n)) := by
  have hminimalShift := hminimal.comp (tendsto_add_atTop_nat 1)
  have hsum := hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun N => s * (f n - f (N + 1) / g (N + 1) * g n))
      atTop (𝓝 (s * f n)) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (hminimalShift.mul_const (g n)))
  have hden : Tendsto (fun N =>
      (∑ j ∈ Finset.range (N + 1), weight j * f j) -
        f (N + 1) / g (N + 1) *
          ∑ j ∈ Finset.range (N + 1), weight j * g j) atTop (𝓝 s) := by
    simpa using hsum.sub hcontamination
  have hlim := hnum.div hden hs
  simp only [mul_div_cancel_left₀ _ hs] at hlim
  apply hlim.congr'
  filter_upwards [] with N
  simp [Pi.div_apply, millerApproximation, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_left_comm]

/-- Temme, (13.11)–(13.13): the exact relative-error identity in Miller's method,
with the omitted tail supplied by a convergent normalization series. -/
theorem millerApproximation_relative_error {f g weight : ℕ → ℂ} {s : ℂ}
    (hs : s ≠ 0) (N n : ℕ)
    (hfn : f n ≠ 0)
    (hden : 1 - (s - ∑ j ∈ Finset.range (N + 1), weight j * f j) / s -
      (f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j) / s ≠ 0) :
    (millerApproximation f g weight s N n - f n) / f n =
      (((s - ∑ j ∈ Finset.range (N + 1), weight j * f j) / s) +
        (f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j) / s -
        f (N + 1) / g (N + 1) * g n / f n) /
      (1 - (s - ∑ j ∈ Finset.range (N + 1), weight j * f j) / s -
        (f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j) / s) := by
  let t := f (N + 1) / g (N + 1)
  let F := ∑ j ∈ Finset.range (N + 1), weight j * f j
  let G := ∑ j ∈ Finset.range (N + 1), weight j * g j
  have hsum : (∑ j ∈ Finset.range (N + 1), weight j * (f j - t * g j)) =
      F - t * G := by
    simp only [F, G, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hnorm : 1 - (s - F) / s - (t * G) / s = (F - t * G) / s := by
    field_simp [hs]
    ring
  have hD : F - t * G ≠ 0 := by
    intro hz
    apply hden
    rw [hnorm, hz, zero_div]
  have hid : (s * (f n - t * g n) / (F - t * G) - f n) / f n =
      ((s - F) / s + (t * G) / s - t * g n / f n) /
        (1 - (s - F) / s - (t * G) / s) := by
    rw [hnorm]
    field_simp [hs, hfn, hD]
    ring
  dsimp only [millerApproximation]
  rw [hsum]
  exact hid

/-- Temme, (13.13): a certified relative-error bound from normalization-tail and
dominant-contamination bounds. -/
theorem norm_relative_error_le {σ τ ε : ℂ} (h : ‖σ‖ + ‖τ‖ < 1) :
    ‖(σ + τ - ε) / (1 - σ - τ)‖ ≤
      (‖σ‖ + ‖τ‖ + ‖ε‖) / (1 - ‖σ‖ - ‖τ‖) := by
  have hpos : 0 < 1 - ‖σ‖ - ‖τ‖ := by linarith
  have hden : 1 - ‖σ‖ - ‖τ‖ ≤ ‖1 - σ - τ‖ := by
    have h₁ := norm_sub_norm_le (1 : ℂ) σ
    have h₂ := norm_sub_norm_le (1 - σ) τ
    simp only [norm_one] at h₁
    linarith
  rw [norm_div]
  exact div_le_div₀ (by positivity) (by
    calc
      ‖σ + τ - ε‖ ≤ ‖σ + τ‖ + ‖ε‖ := norm_sub_le _ _
      _ ≤ ‖σ‖ + ‖τ‖ + ‖ε‖ := by gcongr; exact norm_add_le _ _)
    hpos hden

end Complex.SecondOrderRecurrence
