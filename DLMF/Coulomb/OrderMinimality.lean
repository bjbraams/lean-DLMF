/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.Functions
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import DLMF.Coulomb.Basic.Properties
import DLMF.Coulomb.RhoEtaLimits

/-!
# Coulomb waves as minimal solutions of the order recurrence

Temme, *Special Functions* (1996), Chapter 13, §13.3, Example 4, pp. 339–340: for fixed `η` and
`ρ > 0`, the ratios of consecutive orders of the regular and irregular Coulomb functions of
DLMF §33.2, as the order `n → ∞`. They show that `F_n` is the minimal solution of the
three-term recurrence in the order, so backward recursion is the stable direction for `F_n`.

## Main results

* `tendsto_order_mul_coulombF_ratio`: `n F_{n+1}/F_n → ρ/2`.
* `tendsto_coulombG_order_ratio_div`: `G_{n+1}/(n G_n) → 2/ρ`.
* `tendsto_coulombF_div_coulombG_order`: `F_n/G_n → 0`.
-/

public noncomputable section
open Filter Asymptotics
open scoped Topology Nat Real
namespace DLMF.Coulomb

open DLMF.Confluent

/-- The ratio of consecutive Coulomb normalizations: `C_{n+1}(η)/C_n(η) ∼ 1/(2n+3)` as
`n → ∞`. -/
theorem coulombC_succ_ratio_isEquivalent (η : ℝ) :
    (fun n : ℕ => coulombC (n + 1) η / coulombC n η) ~[atTop]
      (fun n : ℕ => 1 / (2 * (n : ℝ) + 3)) := by
  have h := (coulombC_isEquivalent_large_ell η).1
  have h1 := h.comp_tendsto (tendsto_add_atTop_nat 1)
  refine (h1.div h).trans (IsEquivalent.refl.congr_left ?_)
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, Pi.div_apply]
  have hd : (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two]
  rw [hd]
  push_cast
  have h0 : ((2 * n + 1)‼ : ℝ) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp

/-- For `ρ > 0`, `F_{n+1}(η, ρ)/F_n(η, ρ) ∼ ρ/(2n+3)` as `n → ∞`. -/
theorem coulombF_succ_ratio_isEquivalent (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun n : ℕ => coulombF (n + 1) η ρ / coulombF n η ρ) ~[atTop]
      (fun n : ℕ => ρ / (2 * (n : ℝ) + 3)) := by
  have h := (coulomb_isEquivalent_large_ell η hρ).1
  refine ((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).trans ?_
  refine ((coulombC_succ_ratio_isEquivalent η).mul (IsEquivalent.refl (u := fun _ : ℕ => ρ))
    ).congr_left ?_ |>.congr_right ?_
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
    have := coulombC_pos n η
    have := coulombC_pos (n + 1) η
    field_simp
    ring
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.mul_apply]
    ring

/-- For `ρ > 0`, `G_{n+1}(η, ρ)/G_n(η, ρ) ∼ (2n+1)/ρ` as `n → ∞`. -/
theorem coulombG_succ_ratio_isEquivalent (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun n : ℕ => coulombG (n + 1) η ρ / coulombG n η ρ) ~[atTop]
      (fun n : ℕ => (2 * (n : ℝ) + 1) / ρ) := by
  have h := (coulomb_isEquivalent_large_ell η hρ).2
  refine ((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).trans ?_
  refine ((coulombC_succ_ratio_isEquivalent η).inv.mul
    (IsEquivalent.refl (u := fun n : ℕ => (2 * (n : ℝ) + 1) / ((2 * n + 3) * ρ)))
    ).congr_left ?_ |>.congr_right ?_
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.inv_apply]
    have := coulombC_pos n η
    have := coulombC_pos (n + 1) η
    push_cast
    field_simp
    ring
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    field_simp

/-- For `ρ > 0`, `n F_{n+1}(η, ρ)/F_n(η, ρ) → ρ/2` as `n → ∞` (Temme §13.3, Example 4,
pp. 339–340). -/
theorem tendsto_order_mul_coulombF_ratio (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => (n : ℝ) * coulombF (n + 1) η ρ / coulombF n η ρ)
      atTop (𝓝 (ρ / 2)) := by
  have h := (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ))).mul
    (coulombF_succ_ratio_isEquivalent η hρ)
  refine (h.symm.tendsto_nhds ?_).congr fun n => ?_
  · have : Tendsto (fun n : ℕ => ρ / (2 + 3 / (n : ℝ))) atTop (𝓝 (ρ / (2 + 0))) :=
      tendsto_const_nhds.div
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_add 2) (by norm_num)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Pi.mul_apply]
    field_simp
  · simp only [Pi.mul_apply]
    ring

/-- For `ρ > 0`, `G_{n+1}(η, ρ)/(n G_n(η, ρ)) → 2/ρ` as `n → ∞` (Temme §13.3, Example 4,
pp. 339–340). -/
theorem tendsto_coulombG_order_ratio_div (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => coulombG (n + 1) η ρ / coulombG n η ρ / n)
      atTop (𝓝 (2 / ρ)) := by
  have h := (coulombG_succ_ratio_isEquivalent η hρ).div
    (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)))
  refine (h.symm.tendsto_nhds ?_).congr fun n => rfl
  have : Tendsto (fun n : ℕ => (2 + 1 / (n : ℝ)) / ρ) atTop (𝓝 ((2 + 0) / ρ)) :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_add 2).div_const ρ
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  field_simp

/-- For `ρ > 0`, `F_n(η, ρ)/G_n(η, ρ) → 0` as `n → ∞`: the regular functions are the minimal
solution of the recurrence in the order (Temme §13.3, Example 4, pp. 339–340). -/
theorem tendsto_coulombF_div_coulombG_order (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => coulombF n η ρ / coulombG n η ρ) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun n => coulombF n η ρ / coulombG n η ρ with ha
  have hF := (coulomb_isEquivalent_large_ell η hρ).1.eventually_pos
    (Eventually.of_forall fun n => mul_pos (coulombC_pos n η) (pow_pos hρ _))
  have hG := (coulomb_isEquivalent_large_ell η hρ).2.eventually_pos
    (Eventually.of_forall fun n => by have := coulombC_pos n η; positivity)
  have hFr : Tendsto (fun n : ℕ => coulombF (n + 1) η ρ / coulombF n η ρ) atTop (𝓝 0) := by
    refine (coulombF_succ_ratio_isEquivalent η hρ).symm.tendsto_nhds ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop' two_pos |>.atTop_add tendsto_const_nhds)
  have hGr : Tendsto (fun n : ℕ => coulombG (n + 1) η ρ / coulombG n η ρ) atTop atTop := by
    refine (coulombG_succ_ratio_isEquivalent η hρ).symm.tendsto_atTop ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop' two_pos |>.atTop_add
      tendsto_const_nhds).atTop_div_const hρ
  have hr : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 0) :=
    (hFr.div_atTop hGr).congr fun n => by simp only [ha]; ring
  have hpos : ∀ᶠ n in atTop, 0 < a n := by
    filter_upwards [hF, hG] with n h1 h2
    exact div_pos h1 h2
  refine Summable.tendsto_atTop_zero (summable_of_ratio_norm_eventually_le (r := 1 / 2)
    (by norm_num) ?_)
  filter_upwards [hpos, (tendsto_add_atTop_nat 1).eventually hpos,
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h0 h1 h2
  rw [Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h0.le]
  rw [div_lt_iff₀ h0] at h2
  exact h2.le

end DLMF.Coulomb
