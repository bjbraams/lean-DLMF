/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Definitions
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.CanonicalProduct.Convergence
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-!
# Local uniform convergence of gamma products

Andrews, Askey and Roy, *Special Functions*, Definition 1.1.1 and Theorem 1.1.2.
These strengthen the existing pointwise Euler and Weierstrass product limits with
the locally uniform convergence asserted by the book. TauCeti’s genus-one
canonical-product convergence theorem
controls the elementary factors uniformly on compact sets. The finite-product identity
and the harmonic-number limit then give Euler’s approximation away from the poles.
The reciprocal-Gamma product retains convergence at every nonpositive integer.
-/

public noncomputable section

open Complex Filter Set Finset
open scoped Topology

namespace DLMF.Gamma

/-- The unnormalized Weierstrass factors converge locally uniformly, including at their zeros. -/
private theorem tendstoLocallyUniformly_weierstrassGammaTerm_prod :
    TendstoLocallyUniformly (fun N : ℕ => fun z : ℂ =>
      ∏ n ∈ range N, weierstrassGammaTerm z n)
      (fun z : ℂ => ∏' n : ℕ, weierstrassGammaTerm z n) atTop := by
  let a : ℕ → ℂ := fun n => -(((n + 1 : ℕ) : ℂ)⁻¹)
  have hbase : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have ha : Summable fun n => ‖a n‖ ^ 2 := by
    simpa only [a, norm_neg, norm_inv, Complex.norm_natCast, inv_pow, one_div] using!
      (summable_nat_add_iff (G := ℝ) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hbase
  have he (n : ℕ) (z : ℂ) : weierstrassFactor 1 (a n * z) = weierstrassGammaTerm z n := by
    rw [weierstrassFactor_one_left, weierstrassGammaTerm]
    dsimp only [a]
    push_cast
    congr 1 <;> ring_nf
  -- TauCeti supplies the compact convergence theorem for square-summable slopes.
  have h := (hasProdLocallyUniformlyOn_weierstrassFactor_one a ha)
    |>.tendstoLocallyUniformlyOn_finsetRange
  rw [tendstoLocallyUniformlyOn_univ] at h
  simp_rw [he] at h
  exact h

/-- The reciprocal gamma Weierstrass products converge locally uniformly on the whole
complex plane, including the simple zeros. Andrews–Askey–Roy, *Special Functions*,
Theorem 1.1.2, p. 3 (synopsis AAR-1.1.1–1.1.5). -/
theorem tendstoLocallyUniformly_weierstrassGamma_prod :
    TendstoLocallyUniformly
      (fun n z => z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) *
        ∏ k ∈ Finset.range n, weierstrassGammaTerm z k)
      (fun z => (Complex.Gamma z)⁻¹) atTop := by
  have hP := tendstoLocallyUniformly_weierstrassGammaTerm_prod
  have hc : Continuous (fun z : ℂ => ∏' n : ℕ, weierstrassGammaTerm z n) :=
    hP.continuous (Eventually.of_forall fun N => by
      unfold weierstrassGammaTerm
      fun_prop).frequently
  have hC : TendstoLocallyUniformly (fun _ : ℕ => fun z : ℂ =>
      z * exp ((Real.eulerMascheroniConstant : ℂ) * z))
      (fun z : ℂ => z * exp ((Real.eulerMascheroniConstant : ℂ) * z)) atTop := by
    intro u hu x
    exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  have h := hC.mul₀ hP (by fun_prop) hc
  convert h using 1
  ext z
  exact one_div_Gamma_eq_tprod z


/-- Euler's finite gamma quotients converge locally uniformly away from the poles.
Andrews–Askey–Roy, *Special Functions*, Definition 1.1.1, pp. 1–2
(synopsis AAR-1.1.1–1.1.5). -/
theorem tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n z => Complex.GammaSeq z n) Complex.Gamma atTop
      {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  let δ : ℕ → ℂ := fun n => (Real.eulerMascheroniConstant : ℂ) -
    ((harmonic n : ℝ) - Real.log n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.eulerMascheroniConstant -
        ((harmonic n : ℝ) - Real.log n)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        Real.tendsto_harmonic_sub_log.const_sub Real.eulerMascheroniConstant
    have h := (continuous_ofReal.tendsto 0).comp h0
    simpa only [δ, Function.comp_def, ofReal_sub, ofReal_zero] using! h
  have hExp : TendstoLocallyUniformly (fun (n : ℕ) (z : ℂ) => exp (z * δ n))
      (fun _ : ℂ => (1 : ℂ)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
      (continuous_id.continuousOn : ContinuousOn (fun z : ℂ => z) K)
    have hLin : TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => z * δ n) (fun _ => 0) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hN : Tendsto (fun n => (|R| + 1) * ‖δ n‖) atTop (𝓝 0) := by
        simpa only [norm_zero, mul_zero] using hδ.norm.const_mul (|R| + 1)
      filter_upwards [hN.eventually (gt_mem_nhds hε)] with n hn z hz
      rw [dist_zero_left, norm_mul]
      have hR' : ‖z‖ ≤ |R| + 1 := (hR z hz).trans (by linarith [le_abs_self R])
      exact (mul_le_mul_of_nonneg_right hR' (norm_nonneg _)).trans_lt (by simpa using hn)
    simpa only [Function.comp_def, exp_zero] using!
      hLin.comp_cexp (by
        refine ⟨0, ?_⟩
        rintro y ⟨x, _, rfl⟩
        exact le_rfl : BddAbove ((fun _ : ℂ => (0 : ℂ).re) '' K))
  have hP := tendstoLocallyUniformly_weierstrassGamma_prod.tendstoLocallyUniformlyOn
    (s := {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)})
  have hc : ContinuousOn (fun z : ℂ => (Gamma z)⁻¹)
      {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
    intro z hz
    exact ((continuousAt_Gamma z hz).inv₀ (Gamma_ne_zero hz)).continuousWithinAt
  have hPi : TendstoLocallyUniformlyOn
      (fun n z => (z * exp ((Real.eulerMascheroniConstant : ℂ) * z) *
        ∏ k ∈ range n, weierstrassGammaTerm z k)⁻¹)
      Gamma atTop {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
    simpa only [Pi.inv_def, inv_inv] using!
      hP.inv₀ hc (fun z hz => inv_ne_zero (Gamma_ne_zero hz))
  have h := hExp.tendstoLocallyUniformlyOn.mul₀ hPi continuousOn_const
    (fun z hz => (continuousAt_Gamma z hz).continuousWithinAt)
  have hfin : TendstoLocallyUniformlyOn
      (fun n z => exp (z * δ n) * (z * exp ((Real.eulerMascheroniConstant : ℂ) * z) *
        ∏ k ∈ range n, weierstrassGammaTerm z k)⁻¹)
      Gamma atTop {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
    simpa only [Pi.mul_def, one_mul] using! h
  apply hfin.congr_inseparable
  filter_upwards [eventually_ne_atTop 0] with n hn z _
  apply Inseparable.of_eq
  rw [weierstrassGamma_partial_eq z hn, mul_inv, inv_inv]
  dsimp only [δ]
  rw [← mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), one_mul]


end DLMF.Gamma
