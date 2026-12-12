/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import DLMF.Heun.Fuchsian.Equilibrium
import DLMF.Heun.Fuchsian.Weight
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Green's identity for Stieltjes polynomials

The product with exponents `γ` vanishes at both ends of each gap, so the weighted
Wronskian has zero boundary contribution. The resulting identity relates the moments
of the product of two Stieltjes polynomials.
-/

public noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped Topology BigOperators

namespace DLMF.Heun

/-- A continuous complex multiplier is integrable against the weight on one gap. -/
theorem integrableOn_stieltjesWeight_factor_mul {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ i, 0 < γ i) (j : Fin N) {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x : ℝ => ((∏ i, |x - a i| ^ (γ i - 1) : ℝ) : ℂ) * f x)
      (Ioo (a j.castSucc) (a j.succ)) := by
  have hw : IntegrableOn (fun x : ℝ => ((∏ i, |x - a i| ^ (γ i - 1) : ℝ) : ℂ))
      (Ioo (a j.castSucc) (a j.succ)) :=
    Complex.ofRealCLM.integrable_comp (integrableOn_stieltjesWeight_factor ha hγ j)
  exact hw.mul_continuousOn_of_subset hf.continuousOn measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self


/-- Boundary weight in the Stieltjes Green identity. -/
private def stieltjesBoundaryWeight {M : ℕ} (a γ : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∏ k, |x - a k| ^ γ k

/-- The boundary weight vanishes at singular endpoints. -/
private theorem stieltjesBoundaryWeight_zero {M : ℕ} {a γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k)
    (j : Fin M) : stieltjesBoundaryWeight a γ (a j) = 0 := by
  unfold stieltjesBoundaryWeight
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [sub_self, abs_zero, Real.zero_rpow (hγ j).ne'])

/-- Continuity of the boundary weight. -/
private theorem continuous_stieltjesBoundaryWeight {M : ℕ} {a γ : Fin M → ℝ}
    (hγ : ∀ k, 0 < γ k) : Continuous (stieltjesBoundaryWeight a γ) :=
  continuous_finsetProd _ fun k _ =>
    (Real.continuous_rpow_const (hγ k).le).comp ((continuous_id.sub continuous_const).abs)

/-- Derivative of the boundary weight off the singular points. -/
private theorem hasDerivAt_stieltjesBoundaryWeight {M : ℕ} {a γ : Fin M → ℝ} {x : ℝ}
    (hx : ∀ k, x ≠ a k) : HasDerivAt (stieltjesBoundaryWeight a γ)
      (stieltjesBoundaryWeight a γ x * ∑ k, γ k / (x - a k)) x := by
  let L (t : ℝ) := ∑ k, γ k * Real.log (t - a k)
  have he (t : ℝ) (ht : ∀ k, t ≠ a k) : Real.exp (L t) = stieltjesBoundaryWeight a γ t := by
    dsimp only [L]
    rw [Real.exp_sum, stieltjesBoundaryWeight]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr (ht k))), Real.log_abs, mul_comm]
  have hL : HasDerivAt L (∑ k, γ k / (x - a k)) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    simpa only [one_mul, mul_one, div_eq_mul_inv, Function.comp_apply, id_eq] using
      ((Real.hasDerivAt_log (sub_ne_zero.mpr (hx k))).comp x
        ((hasDerivAt_id x).sub_const (a k))).const_mul (γ k)
  have huv : ∀ᶠ t : ℝ in 𝓝 x, ∀ k, t ≠ a k := by
    rw [Filter.eventually_all]
    exact fun k => isOpen_ne.mem_nhds (hx k)
  refine (hL.exp.congr_of_eventuallyEq (huv.mono fun t ht => (he t ht).symm)).congr_deriv ?_
  rw [he x hx]

/-- Green's identity on one gap for two polynomial solutions with different Van Vleck terms. -/
theorem integral_stieltjes_vanVleck_sub {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) {V₁ V₂ S₁ S₂ : ℂ[X]}
    (h₁ : IsStieltjesEquation (fun k => (a k : ℂ)) (fun k => (γ k : ℂ)) V₁ S₁)
    (h₂ : IsStieltjesEquation (fun k => (a k : ℂ)) (fun k => (γ k : ℂ)) V₂ S₂)
    (j : Fin N) :
    (∫ x in Ioo (a j.castSucc) (a j.succ),
      ((∏ k, |x - a k| ^ (γ k - 1) : ℝ) : ℂ) * ((V₁ - V₂).eval (x : ℂ) *
        (S₁.eval (x : ℂ) * S₂.eval (x : ℂ)))) = 0 := by
  let l := a j.castSucc
  let r := a j.succ
  have hlr : l < r := ha Fin.castSucc_lt_succ
  let B := stieltjesBoundaryWeight a γ
  let w (x : ℝ) := ∏ k, |x - a k| ^ (γ k - 1)
  let W (x : ℝ) := S₁.eval (x : ℂ) * S₂.derivative.eval (x : ℂ) -
    S₁.derivative.eval (x : ℂ) * S₂.eval (x : ℂ)
  let U (x : ℝ) := (V₁ - V₂).eval (x : ℂ) * (S₁.eval (x : ℂ) * S₂.eval (x : ℂ))
  let p := fuchsianPi (fun k => (a k : ℂ))
  let g := fuchsianGammaPoly (fun k => (a k : ℂ)) (fun k => (γ k : ℂ))
  let σ (k : Fin (N + 1)) : ℝ := if k ≤ j.castSucc then 1 else -1
  let c : ℝ := ∏ k, σ k
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => by by_cases hk : k ≤ j.castSucc <;>
    simp [σ, hk])
  have hd (x : ℝ) (hx : x ∈ Ioo l r) :
      HasDerivAt (fun t => (B t : ℂ) * W t) ((c : ℂ) * ((w x : ℂ) * U x)) x := by
    have hxa (k : Fin (N + 1)) := stieltjes_mem_Ioo_ne ha (j := j) hx k
    have hcast (k : Fin (N + 1)) : (x : ℂ) - (a k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hxa k (Complex.ofReal_injective h))
    have hG : g.eval (x : ℂ) = p.eval (x : ℂ) *
        ∑ k, (γ k : ℂ) / ((x : ℂ) - (a k : ℂ)) := by
      simp only [p, g, fuchsianPi, fuchsianGammaPoly, eval_finsetSum, eval_mul, eval_C,
        eval_prod, eval_sub, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      field_simp [hcast k]
    have habs (k : Fin (N + 1)) : |x - a k| = σ k * (x - a k) := by
      by_cases hk : k ≤ j.castSucc
      · simp [σ, hk, abs_of_pos (sub_pos.mpr ((ha.monotone hk).trans_lt hx.1))]
      · have hk' : j.succ ≤ k :=
          Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge hk)))
        simp [σ, hk, abs_of_neg (sub_neg.mpr (hx.2.trans_le (ha.monotone hk')))]
    have hb' : (B x : ℂ) = (c : ℂ) * (w x : ℂ) * p.eval (x : ℂ) := by
      have hb₀ : B x = (w x) * ∏ k, |x - a k| := by
        dsimp only [B, w, stieltjesBoundaryWeight]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Real.rpow_add_one (abs_ne_zero.mpr (sub_ne_zero.mpr (hxa k))), sub_add_cancel]
      have hcp : (∏ k, |x - a k|) = c * ∏ k, (x - a k) := by
        simp_rw [habs, Finset.prod_mul_distrib, c]
      rw [hb₀, hcp]
      simp only [p, fuchsianPi, eval_prod, eval_sub, eval_X, eval_C, ofReal_mul, ofReal_prod,
        ofReal_sub]
      ring
    let D := S₁.eval (x : ℂ) * S₂.derivative.derivative.eval (x : ℂ) -
      S₁.derivative.derivative.eval (x : ℂ) * S₂.eval (x : ℂ)
    have hW : HasDerivAt W D x := by
      have h (S : ℂ[X]) := (S.hasDerivAt (x : ℂ)).comp_ofReal
      refine (((h S₁).mul (h S₂.derivative)).sub
        ((h S₁.derivative).mul (h S₂))).congr_deriv ?_
      simp only [D]
      ring
    have hE₁ := congrArg (Polynomial.eval (x : ℂ)) h₁
    have hE₂ := congrArg (Polynomial.eval (x : ℂ)) h₂
    simp only [eval_add, eval_mul, eval_zero] at hE₁ hE₂
    have hE : p.eval (x : ℂ) * D + g.eval (x : ℂ) * W x = U x := by
      simp only [D, W, U, eval_sub, p, g]
      linear_combination S₁.eval (x : ℂ) * hE₂ - S₂.eval (x : ℂ) * hE₁
    have hB := ((hasDerivAt_stieltjesBoundaryWeight (γ := γ) hxa).ofReal_comp).mul hW
    refine hB.congr_deriv ?_
    push_cast
    rw [hb', ← hE, hG]
    ring
  have hB := continuous_stieltjesBoundaryWeight (a := a) hγ
  have hW : Continuous W := by
    simp only [W]
    refine ((S₁.continuous.comp continuous_ofReal).mul
      (S₂.derivative.continuous.comp continuous_ofReal)).sub ?_
    exact (S₁.derivative.continuous.comp continuous_ofReal).mul
      (S₂.continuous.comp continuous_ofReal)
  have hC : Continuous (fun t => (B t : ℂ) * W t) := (continuous_ofReal.comp hB).mul hW
  have hU : Continuous U := by
    unfold U
    exact ((V₁ - V₂).continuous.comp continuous_ofReal).mul
      ((S₁.continuous.comp continuous_ofReal).mul (S₂.continuous.comp continuous_ofReal))
  have hi : IntervalIntegrable (fun x : ℝ => (w x : ℂ) * U x) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).mpr
      (integrableOn_stieltjesWeight_factor_mul ha hγ j hU)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le hC.continuousOn hd
    (hi.const_mul (c : ℂ))
  have hBl : B l = 0 := stieltjesBoundaryWeight_zero hγ j.castSucc
  have hBr : B r = 0 := stieltjesBoundaryWeight_zero hγ j.succ
  rw [hBl, hBr, ofReal_zero, zero_mul, zero_mul, sub_self, intervalIntegral.integral_const_mul] at h
  have hz : (∫ x : ℝ in l..r, (w x : ℂ) * U x) = 0 :=
    (mul_eq_zero.mp h).resolve_left (ofReal_ne_zero.mpr hc)
  rw [intervalIntegral.integral_of_le hlr.le] at hz
  exact (setIntegral_congr_set Ioo_ae_eq_Ioc).trans hz

end DLMF.Heun
