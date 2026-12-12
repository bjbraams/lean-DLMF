/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.Contiguous
import DLMF.Hypergeometric.Basic.CutPlane

/-!
# Parameter continuity of the principal Gauss function

The regularized Gauss function on its principal cut plane is continuous in the second upper
parameter, including exceptional parameters. In a strict Euler region, Mathlib's continuity
theorem for parameter integrals applies to the continuously extended Euler kernel on `[0, 1]`.
The two contiguous shifts then descend to arbitrary parameters.

## Main results

* `continuousAt_regularizedGaussHypergeometricIntegral_upper_parameter`: continuity of Euler's
  integral when both endpoint exponents have positive real part.
* `continuousAt_regularizedGaussHypergeometric_upper_parameter`: continuity of the principal
  function at every second upper parameter, for arguments in the cut plane.
-/

public noncomputable section

open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace DLMF.Hypergeometric

/-- The regularized Euler integral is continuous in its second upper parameter when
`Re b > 1` and `Re (c - b) > 1`, for every argument in the principal cut plane. -/
theorem continuousAt_regularizedGaussHypergeometricIntegral_upper_parameter (a : ℂ) {b c z : ℂ}
    (hb : 1 < b.re) (hcb : 1 < (c - b).re) (hz : z ∈ cutPlane) :
    ContinuousAt (fun v => regularizedGaussHypergeometricIntegral a v c z) b := by
  let U : Set ℂ := {v | 1 < v.re ∧ 1 < (c - v).re}
  have hUo : IsOpen U := by
    have h1 : IsOpen {v : ℂ | 1 < v.re} := isOpen_lt continuous_const continuous_re
    have h2 : IsOpen {v : ℂ | 1 < (c - v).re} :=
      isOpen_lt continuous_const (continuous_re.comp (continuous_const.sub continuous_id))
    exact h1.inter h2
  have hbU : b ∈ U := ⟨hb, hcb⟩
  let φ : ℝ → ℂ := fun t => ((projIcc 0 1 zero_le_one t : ℝ) : ℂ)
  have hφ : Continuous φ := continuous_ofReal.comp
    (continuous_subtype_val.comp continuous_projIcc)
  have hφmem (t : ℝ) : (projIcc 0 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    (projIcc 0 1 zero_le_one t).property
  let F : U → ℝ → ℂ := fun v t =>
    φ t ^ (v.val - 1) * (1 - φ t) ^ (c - v.val - 1) * (1 - z * φ t) ^ (-a)
  have hF : Continuous F.uncurry := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hbase₁ : 0 ≤ (φ p.2).re := by simpa only [φ, ofReal_re] using (hφmem p.2).1
    have hbase₂ : 0 ≤ (1 - φ p.2).re := by
      simp only [sub_re, one_re, φ, ofReal_re]
      linarith [(hφmem p.2).2]
    have hexp₁ : 0 < (p.1.val - 1).re := by
      simp only [sub_re, one_re]
      linarith [p.1.property.1]
    have hexp₂ : 0 < (c - p.1.val - 1).re := by
      simp only [sub_re, one_re]
      have h := p.1.property.2
      simp only [sub_re] at h
      linarith
    have hpow₁ : ContinuousAt (fun q : U × ℝ => φ q.2 ^ (q.1.val - 1)) p :=
      (continuousAt_cpow_of_re_pos (p := (φ p.2, p.1.val - 1))
        (Or.inl hbase₁) hexp₁).comp₂
          (hφ.comp continuous_snd).continuousAt
          ((continuous_subtype_val.comp continuous_fst).continuousAt.sub_const 1)
    have hpow₂ : ContinuousAt (fun q : U × ℝ => (1 - φ q.2) ^ (c - q.1.val - 1)) p :=
      (continuousAt_cpow_of_re_pos (p := (1 - φ p.2, c - p.1.val - 1))
        (Or.inl hbase₂) hexp₂).comp₂
          (continuousAt_const.sub (hφ.comp continuous_snd).continuousAt)
          ((continuousAt_const.sub
            (continuous_subtype_val.comp continuous_fst).continuousAt).sub_const 1)
    have hpow₃ : ContinuousAt (fun q : U × ℝ => (1 - z * φ q.2) ^ (-a)) p := by
      apply ContinuousAt.cpow (by fun_prop) continuousAt_const
      exact one_sub_mul_mem_slitPlane hz (hφmem p.2)
    exact (hpow₁.mul hpow₂).mul hpow₃
  have hI : Continuous (fun v : U => ∫ t in (0 : ℝ)..1, F v t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hΓ : Continuous (fun v : ℂ => (Gamma v)⁻¹) := by
    simpa only [one_div] using differentiable_one_div_Gamma.continuous
  have hP : Continuous (fun v : U => (Gamma v.val * Gamma (c - v.val))⁻¹) := by
    simpa only [mul_inv] using!
      (hΓ.comp continuous_subtype_val).mul (hΓ.comp (continuous_const.sub continuous_subtype_val))
  have heq (v : U) : regularizedGaussHypergeometricIntegral a v.val c z =
      (Gamma v.val * Gamma (c - v.val))⁻¹ * ∫ t in (0 : ℝ)..1, F v t := by
    unfold regularizedGaussHypergeometricIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    simp only [F, φ, projIcc_of_mem zero_le_one ht', eulerKernel]
  have hOn : ContinuousOn (fun v => regularizedGaussHypergeometricIntegral a v c z) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hP.mul hI).congr (fun v => (heq v).symm)
  exact hOn.continuousAt (hUo.mem_nhds hbU)

/-- The principal regularized Gauss function is continuous in its second upper parameter
on the whole parameter plane, for every argument in the principal cut plane. -/
theorem continuousAt_regularizedGaussHypergeometric_upper_parameter (a b c : ℂ) {z : ℂ}
    (hz : z ∈ cutPlane) :
    ContinuousAt (fun v => regularizedGaussHypergeometric a v c z) b := by
  have hbase (a b c : ℂ) (hB : shiftB b = 0) (hC : shiftC b c = 0) :
      ContinuousAt (fun v => regularizedGaussHypergeometric a (v + 1) (c + 2) z) b := by
    obtain ⟨hb, hcb⟩ := euler_region_of_shift_eq_zero hB hC
    have hb' : 1 < (b + 1).re := by simp only [add_re, one_re]; linarith
    have hre₂ : (2 : ℂ).re = 2 := rfl
    have hcb' : 1 < (c + 2 - (b + 1)).re := by
      simp only [add_re, sub_re, one_re, hre₂] at *
      linarith
    have hI : ContinuousAt
        (fun v => regularizedGaussHypergeometricIntegral a (v + 1) (c + 2) z) b :=
      (continuousAt_regularizedGaussHypergeometricIntegral_upper_parameter a hb' hcb' hz).comp
        (f := fun v : ℂ => v + 1) (continuousAt_id.add_const 1)
    apply hI.congr_of_eventuallyEq
    have h₁ : ∀ᶠ v : ℂ in 𝓝 b, 0 < (v + 1).re :=
      (isOpen_lt continuous_const (continuous_re.comp (continuous_id.add_const 1))).mem_nhds
        (lt_trans zero_lt_one hb' : 0 < (b + 1).re)
    have h₂ : ∀ᶠ v : ℂ in 𝓝 b, 0 < (c + 2 - (v + 1)).re :=
      (isOpen_lt continuous_const
        (continuous_re.comp (continuous_const.sub (continuous_id.add_const 1)))).mem_nhds
        (lt_trans zero_lt_one hcb' : 0 < (c + 2 - (b + 1)).re)
    filter_upwards [h₁, h₂] with v hv₁ hv₂
    exact regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral hv₁ hv₂ hz
  have haux (n : ℕ) : ∀ a b c : ℂ, shiftMeasure b c ≤ n →
      ContinuousAt (fun v => regularizedGaussHypergeometric a (v + 1) (c + 2) z) b := by
    induction n with
    | zero =>
      intro a b c hn
      have h0 : shiftB b = 0 ∧ shiftC b c = 0 := by unfold shiftMeasure at hn; omega
      exact hbase a b c h0.1 h0.2
    | succ n ih =>
      intro a b c hn
      by_cases hc : 0 < shiftC b c
      · have hlt := shiftC_add_one_lt hc
        have hn' : shiftMeasure b (c + 1) ≤ n := by unfold shiftMeasure at hn ⊢; omega
        have h₁ := ih a b (c + 1) hn'
        have h₂ := ih (a + 1) b (c + 1) hn'
        have h := (h₁.const_mul (c + 2 - a)).add (h₂.const_mul a)
        have hcEq : c + 1 + 2 = c + 2 + 1 := by ring
        simp only [hcEq] at h
        exact h.congr (Filter.Eventually.of_forall fun v =>
          (regularizedGaussHypergeometric_contiguous_c a (v + 1) (c + 2) hz).symm)
      · by_cases hb : 0 < shiftB b
        · obtain ⟨hm₁, hm₂⟩ := shiftMeasure_add_one_lt_of_shiftB_pos hc hb
          have h₁ : ContinuousAt
              (fun v => regularizedGaussHypergeometric a (v + 1 + 1) (c + 2) z) b :=
            (ih a (b + 1) c (by omega)).comp
              (f := fun v : ℂ => v + 1) (continuousAt_id.add_const 1)
          have h₂ : ContinuousAt
              (fun v => regularizedGaussHypergeometric (a + 1) (v + 1 + 1) (c + 1 + 2) z) b :=
            (ih (a + 1) (b + 1) (c + 1) (by omega)).comp
              (f := fun v : ℂ => v + 1) (continuousAt_id.add_const 1)
          have h := h₁.add (h₂.const_mul (-(a * z)))
          have hcEq : c + 1 + 2 = c + 2 + 1 := by ring
          simp only [hcEq] at h
          apply h.congr
          apply Filter.Eventually.of_forall
          intro v
          have heq := regularizedGaussHypergeometric_contiguous_shift_b a (v + 1) (c + 2) hz
          simp only [Pi.add_apply]
          linear_combination -heq
        · exact hbase a b c (Nat.eq_zero_of_not_pos hb) (Nat.eq_zero_of_not_pos hc)
  have h : ContinuousAt
      (fun v => regularizedGaussHypergeometric a (v - 1 + 1) (c - 2 + 2) z) b :=
    (haux (shiftMeasure (b - 1) (c - 2)) a (b - 1) (c - 2) le_rfl).comp
      (f := fun v : ℂ => v - 1) (continuousAt_id.sub_const 1)
  simpa only [Function.comp_def, sub_add_cancel] using h

end DLMF.Hypergeometric
