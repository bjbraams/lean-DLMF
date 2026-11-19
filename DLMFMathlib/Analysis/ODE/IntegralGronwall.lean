/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import DLMFMathlib.Analysis.Integral.CumulativeMoments
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integral Gronwall bounds with integrable coefficients

An almost everywhere nonnegative integrable density gives the usual exponential
Gronwall bound on arbitrary measurable real initial segments. Explicit integrability
of the density times the unknown function and a one-sided bound on that function replace
continuity. The compact-interval corollary includes equal endpoints. The scalar majorants
can have either sign; no target-space completeness hypothesis is needed.

The proof iterates the integral inequality and uses the exact power moments of the
cumulative density from `DLMFMathlib.Analysis.Integral.CumulativeMoments`.

## Main results

* `MeasureTheory.IntegrableOn.le_mul_exp_integral_inter_Iic`: measurable real truncations.
* `intervalIntegral.le_mul_exp_integral_of_integrable`: compact intervals.
-/

public noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace MeasureTheory

/-- Integral Gronwall inequality on measurable real initial segments. The density is
nonnegative almost everywhere and both `h` and `h*φ` are integrable on the final segment.
An upper bound on `φ` suffices; `φ`, the initial majorant `M`, and its upper bound `C`
need not be nonnegative. No continuity assumption is imposed. -/
theorem IntegrableOn.le_mul_exp_integral_inter_Iic
    {h φ : ℝ → ℝ} {S : Set ℝ} {b M C : ℝ}
    (hh : IntegrableOn h (S ∩ Iic b))
    (hφ : IntegrableOn (fun s => h s * φ s) (S ∩ Iic b))
    (hS : MeasurableSet S) (hh0 : 0 ≤ᵐ[volume.restrict (S ∩ Iic b)] h)
    (hbound : ∀ s ∈ S ∩ Iic b, φ s ≤ C)
    (hle : ∀ s ∈ S ∩ Iic b, φ s ≤ M + ∫ r in S ∩ Iic s, h r * φ r)
    {t : ℝ} (ht : t ∈ S ∩ Iic b) :
    φ t ≤ M * Real.exp (∫ s in S ∩ Iic t, h s) := by
  let B := fun x => ∫ s in S ∩ Iic x, h s
  have hsub {x : ℝ} (hx : x ≤ b) : S ∩ Iic x ⊆ S ∩ Iic b :=
    fun s hs => ⟨hs.1, hs.2.trans hx⟩
  have hpow (x : ℝ) (hx : x ≤ b) (n : ℕ) :
      IntegrableOn (fun s => h s * B s ^ n) (S ∩ Iic x) :=
    (hh.mono_set (hsub hx)).mul_pow_integral_inter_Iic hS n
  have hsum (x : ℝ) (hx : x ≤ b) (n : ℕ) :
      IntegrableOn (fun s => h s * ∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ))
        (S ∩ Iic x) := by
    unfold IntegrableOn
    simpa only [Finset.mul_sum, mul_div_assoc] using
      integrable_finsetSum (Finset.range n) (fun k _ => (hpow x hx k).div_const _)
  have hint (x : ℝ) (hx : x ≤ b) (n : ℕ) :
      (∫ s in S ∩ Iic x, h s * ∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range n, B x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    simp only [Finset.mul_sum, ← mul_div_assoc]
    rw [integral_finsetSum (Finset.range n) (fun k _ => (hpow x hx k).div_const _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_div, (hh.mono_set (hsub hx)).integral_mul_pow_integral_inter_Iic hS k]
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hfac, div_mul_eq_div_div]
  have hpoly (x : ℝ) (hx : x ≤ b) (n : ℕ) :
      IntegrableOn (fun s => h s *
        (M * (∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ)) +
          C * B s ^ n / (n.factorial : ℝ))) (S ∩ Iic x) := by
    unfold IntegrableOn
    convert ((hsum x hx n).const_mul M).add
      ((hpow x hx n).const_mul (C / (n.factorial : ℝ))) using 1
    ext s
    dsimp only [Pi.add_apply]
    ring
  have hpolyInt (x : ℝ) (hx : x ≤ b) (n : ℕ) :
      (∫ s in S ∩ Iic x, h s *
        (M * (∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ)) +
          C * B s ^ n / (n.factorial : ℝ))) =
      M * (∑ k ∈ Finset.range n, B x ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        C * B x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have he : (fun s => h s *
        (M * (∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ)) +
          C * B s ^ n / (n.factorial : ℝ))) =
        (fun s => M * (h s * ∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ)) +
          (C / (n.factorial : ℝ)) * (h s * B s ^ n)) := by
      ext s
      ring
    rw [he, integral_add ((hsum x hx n).const_mul M)
      ((hpow x hx n).const_mul (C / (n.factorial : ℝ))), integral_const_mul,
      integral_const_mul, hint x hx n,
      (hh.mono_set (hsub hx)).integral_mul_pow_integral_inter_Iic hS n]
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    rw [hfac, div_mul_eq_div_div]
    dsimp only [B]
    ring
  have hN (n : ℕ) : ∀ x ∈ S ∩ Iic b,
      φ x ≤ M * (∑ k ∈ Finset.range n, B x ^ k / (k.factorial : ℝ)) +
        C * B x ^ n / (n.factorial : ℝ) := by
    induction n with
    | zero => simpa only [Finset.sum_range_zero, mul_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, zero_add] using hbound
    | succ n ih =>
      intro x hx
      calc
        φ x ≤ M + ∫ s in S ∩ Iic x, h s * φ s := hle x hx
        _ ≤ M + ∫ s in S ∩ Iic x, h s *
            (M * (∑ k ∈ Finset.range n, B s ^ k / (k.factorial : ℝ)) +
              C * B s ^ n / (n.factorial : ℝ)) := by
          apply add_le_add le_rfl
          apply integral_mono_ae (hφ.mono_set (hsub hx.2)) (hpoly x hx.2 n)
          filter_upwards [ae_restrict_mem (hS.inter measurableSet_Iic),
            ae_restrict_of_ae_restrict_of_subset (hsub hx.2) hh0] with s hs hpos
          exact mul_le_mul_of_nonneg_left (ih s (hsub hx.2 hs)) hpos
        _ = _ := by
          rw [hpolyInt x hx.2 n, Finset.sum_range_succ']
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
          ring
  have he : HasSum (fun n => B t ^ n / (n.factorial : ℝ)) (Real.exp (B t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hlim : Tendsto (fun n =>
      M * (∑ k ∈ Finset.range n, B t ^ k / (k.factorial : ℝ)) +
        C * B t ^ n / (n.factorial : ℝ)) atTop (𝓝 (M * Real.exp (B t))) := by
    simpa only [mul_zero, add_zero, mul_div_assoc] using
      (he.tendsto_sum_nat.const_mul M).add (he.summable.tendsto_atTop_zero.const_mul C)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (fun n => hN n t ht))
end MeasureTheory

namespace intervalIntegral

/-- Integral Gronwall inequality on a compact interval with merely integrable density.
The interval may be a singleton, and the initial majorant and the upper bound on `φ`
may have either sign. -/
theorem le_mul_exp_integral_of_integrable {h φ : ℝ → ℝ} {a b M C : ℝ}
    (hab : a ≤ b) (hh : IntervalIntegrable h volume a b)
    (hφ : IntervalIntegrable (fun s => h s * φ s) volume a b)
    (hh0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] h)
    (hbound : ∀ s ∈ Icc a b, φ s ≤ C)
    (hle : ∀ s ∈ Icc a b, φ s ≤ M + ∫ r in a..s, h r * φ r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ M * Real.exp (∫ s in a..t, h s) := by
  have hhi : IntegrableOn h (Ici a ∩ Iic b) := by
    rw [Ici_inter_Iic]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hh
  have hφi : IntegrableOn (fun s => h s * φ s) (Ici a ∩ Iic b) := by
    rw [Ici_inter_Iic]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hφ
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ici a ∩ Iic b)] h := by
    rw [Ici_inter_Iic]
    exact ae_restrict_of_ae_eq_of_ae_restrict Ioc_ae_eq_Icc hh0
  have hb' : ∀ s ∈ Ici a ∩ Iic b, φ s ≤ C := by
    simpa only [Ici_inter_Iic] using hbound
  have hineq : ∀ s ∈ Ici a ∩ Iic b,
      φ s ≤ M + ∫ r in Ici a ∩ Iic s, h r * φ r := by
    intro s hs
    rw [Ici_inter_Iic, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]
    exact hle s ⟨hs.1, hs.2⟩
  have h := hhi.le_mul_exp_integral_inter_Iic hφi measurableSet_Ici hnonneg hb'
    hineq (show t ∈ Ici a ∩ Iic b from ht)
  simpa only [Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1] using h

end intervalIntegral
