/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
import all DLMF.Coulomb.RhoEtaLimits.SmallParameterAndLargeOrder
import DLMF.Coulomb.RhoEtaEquation
import DLMF.Coulomb.Basic.Properties
import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Phase and normalization at large Coulomb parameter

Binet's exponent identifies the continuous phase of `Γ(1 + iη)`. The limits
`phaseShift_coulombC_eta_atTop` and `phaseShift_coulombC_eta_atBot` give the additive phase
error and the asymptotic equivalent of `C₀(η)` for the two signs of `η`
(DLMF 33.10.6 and 33.10.10).
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-! ### The phase shift and `C_0` for large `|η|` (via Binet's formula) -/

section Binet
open DLMF.Gamma

/-- `1 + iη` lies in the slit plane. -/
private lemma one_add_I_mul_mem_slitPlane (η : ℝ) : (1 + I * η : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp))

/-- `η ↦ Im` of Binet's exponent at `1 + iη` is continuous. -/
private lemma continuous_im_binetExponent_one_add_I_mul :
    Continuous (fun η : ℝ => (binetExponent (1 + I * η)).im) := by
  refine continuous_im.comp ?_
  rw [continuous_iff_continuousAt]
  intro η
  have h := (differentiableOn_binetExponent.differentiableAt
    (isOpen_slitPlane.mem_nhds (one_add_I_mul_mem_slitPlane η))).continuousAt
  exact ContinuousAt.comp (g := binetExponent) h
    ((by fun_prop : Continuous fun η : ℝ => (1 + I * η : ℂ)).continuousAt)

/-- Binet's exponent is real at `1`. -/
private lemma im_binetExponent_one : (binetExponent (1 + I * ((0 : ℝ) : ℂ))).im = 0 := by
  have := binetExponent_ofReal (x := 1) one_pos
  simp only [ofReal_zero, mul_zero, add_zero]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, this, ofReal_im]

/-- The continuous-branch phase shift `σ_0(η)` is the imaginary part of Binet's Stirling
exponent at `1 + iη`. -/
private lemma phaseShift_zero_eq_im_binetExponent (η : ℝ) :
    phaseShift 0 η = (binetExponent (1 + I * η)).im := by
  obtain ⟨hspec, h0, hc⟩ := phaseShift_spec 0
  set f : ℝ → ℝ := fun η => phaseShift 0 η - (binetExponent (1 + I * η)).im with hf
  have hmaps : MapsTo f univ (AddSubgroup.zmultiples (2 * π) : Set ℝ) := by
    intro t _
    have hs := hspec t
    simp only [Nat.cast_zero, zero_add] at hs
    rw [Gamma_eq_exp_binetExponent (one_add_I_mul_mem_slitPlane t)] at hs
    set B := binetExponent (1 + I * t)
    have hB : exp B = (Real.exp B.re : ℂ) * exp (I * B.im) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; apply Complex.ext <;> simp
    rw [Complex.norm_exp, hB] at hs
    have hne : (Real.exp B.re : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have he := mul_left_cancel₀ hne hs
    have h1 : exp (I * (phaseShift 0 t : ℂ) - I * B.im) = 1 := by
      rw [Complex.exp_sub, ← he, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp only [hf, zsmul_eq_mul]
    linarith
  have hcont : Continuous f := hc.sub continuous_im_binetExponent_one_add_I_mul
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (2 * π) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * π))))
  have := (isPreconnected_univ (α := ℝ)).constant_of_mapsTo hdisc hcont.continuousOn hmaps
    (mem_univ η) (mem_univ 0)
  have hf0 : f 0 = 0 := by simp only [hf, h0, im_binetExponent_one, sub_zero]
  rw [hf0] at this
  simp only [hf] at this
  linarith

/-- The imaginary part of Binet's exponent at `1 + iη`. -/
private lemma im_binetExponent_one_add_I_mul (η : ℝ) :
    (binetExponent (1 + I * η)).im = arg (1 + I * η) / 2 + η * Real.log ‖1 + I * (η : ℂ)‖ - η +
      (binetMu (1 + I * η)).im := by
  have h2 : (log (2 * π : ℂ)).im = 0 := by
    rw [log_im, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      arg_ofReal_of_nonneg (by positivity)]
  simp only [binetExponent, add_im, sub_im, mul_im, h2, log_re, log_im]
  simp
  ring

/-- `ph(1 + iη) = arctan η`. -/
private lemma arg_one_add_I_mul (η : ℝ) : arg (1 + I * η) = Real.arctan η := by
  have hre : 0 < (1 + I * (η : ℂ)).re := by simp
  have habs := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at habs
  have ht : Real.tan (arg (1 + I * η)) = η := by rw [tan_arg]; simp
  calc arg (1 + I * η) = Real.arctan (Real.tan (arg (1 + I * η))) :=
        (Real.arctan_tan habs.1 habs.2).symm
    _ = Real.arctan η := by rw [ht]

/-- `|1 + iη| = √(1 + η²)`. -/
private lemma norm_one_add_I_mul (η : ℝ) : ‖1 + I * (η : ℂ)‖ = Real.sqrt (1 + η ^ 2) := by
  rw [show (1 + I * η : ℂ) = ((1 : ℝ) : ℂ) + η * I by push_cast; ring, norm_add_mul_I]
  norm_num

/-- Stieltjes' bound at `1 + iη`. -/
private lemma norm_binetMu_one_add_I_mul_le {η : ℝ} (hη : η ≠ 0) : ‖binetMu (1 + I * η)‖ ≤ 1 /
    (6 * |η|) := by
  refine (norm_binetMu_le (one_add_I_mul_mem_slitPlane η)).trans ?_
  have hre : (1 + I * (η : ℂ)).re = 1 := by simp
  have : |η| ≤ ‖1 + I * (η : ℂ)‖ := by
    rw [norm_one_add_I_mul]
    exact Real.abs_le_sqrt (by linarith)
  rw [hre]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

/-- The phase part of DLMF 33.10.6. -/
private lemma tendsto_phaseShift_zero_sub_atTop :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log η - 1) + π / 4)) atTop (𝓝 0) := by
  have hA : Tendsto (fun η : ℝ => Real.arctan η / 2 - π / 4) atTop (𝓝 0) := by
    have := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 2 |>.sub_const
      (π / 4)
    convert this using 2; ring
  have hL : Tendsto (fun η : ℝ => η * (Real.log (Real.sqrt (1 + η ^ 2)) - Real.log η))
      atTop (𝓝 0) := by
    have hup : Tendsto (fun η : ℝ => 1 / η) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with η hη
      apply mul_nonneg hη.le
      rw [sub_nonneg]
      apply Real.log_le_log hη
      exact (le_abs_self η).trans (Real.abs_le_sqrt (by linarith))
    · filter_upwards [eventually_gt_atTop 0] with η hη
      have hs : 0 < Real.sqrt (1 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [← Real.log_div hs.ne' hη.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hs hη)
      have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + η ^ 2)
      have hge : η ≤ Real.sqrt (1 + η ^ 2) :=
        (le_abs_self η).trans (Real.abs_le_sqrt (by linarith))
      calc η * Real.log (Real.sqrt (1 + η ^ 2) / η)
          ≤ η * (Real.sqrt (1 + η ^ 2) / η - 1) := mul_le_mul_of_nonneg_left h1 hη.le
        _ = Real.sqrt (1 + η ^ 2) - η := by field_simp
        _ ≤ 1 / η := by
          rw [le_div_iff₀ hη]
          nlinarith
  have hM : Tendsto (fun η : ℝ => (binetMu (1 + I * η)).im) atTop (𝓝 0) := by
    have hup : Tendsto (fun η : ℝ => 1 / (6 * |η|)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_abs_atTop_atTop.comp tendsto_id).const_mul_atTop (by norm_num))
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun η => abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    exact (abs_im_le_norm _).trans (norm_binetMu_one_add_I_mul_le hη.ne')
  have := (hA.add hL).add hM
  rw [add_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [phaseShift_zero_eq_im_binetExponent, im_binetExponent_one_add_I_mul, arg_one_add_I_mul,
      norm_one_add_I_mul]
  ring

/-- `σ_0` is odd. -/
private lemma phaseShift_zero_neg (η : ℝ) : phaseShift 0 (-η) = -phaseShift 0 η := by
  simp only [phaseShift, Finset.range_zero, Finset.sum_empty, add_zero, neg_div,
    Real.arctan_neg, sub_neg_eq_add]
  rw [show (fun n : ℕ => -(η / (n + 1)) + Real.arctan (η / (n + 1))) =
    fun n : ℕ => -(η / (n + 1) - Real.arctan (η / (n + 1))) by funext n; ring, tsum_neg]
  ring

/-- The phase part of DLMF 33.10.10. -/
private lemma tendsto_phaseShift_zero_sub_atBot :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log (-η) - 1) - π / 4)) atBot (𝓝 0) := by
  have := (tendsto_phaseShift_zero_sub_atTop.comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at this
  refine this.congr fun η => ?_
  simp only [Function.comp_apply, phaseShift_zero_neg]
  ring

/-- `C_0(η)² = 2πη/(e^{2πη} - 1)`, `η ≠ 0`. -/
private lemma coulombC_zero_sq {η : ℝ} (hη : η ≠ 0) :
    coulombC 0 η ^ 2 = 2 * π * η / (Real.exp (π * η) ^ 2 - 1) := by
  rw [coulombC_sq_eq_prod 0 hη, ← Real.exp_nat_mul]
  simp
  ring_nf

/-- The `C_0` part of DLMF 33.10.6. -/
private lemma coulombC_zero_isEquivalent_atTop :
    (fun η => coulombC 0 η) ~[atTop] (fun η => Real.sqrt (2 * π * η) * Real.exp (-π * η)) := by
  refine isEquivalent_of_tendsto_sq_div_sq (Eventually.of_forall fun η => coulombC_pos 0 η) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with η hη
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have he : Tendsto (fun η : ℝ => Real.exp (-π * η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) |>.congr fun η => rfl)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)).inv₀ (by norm_num)
  rw [zero_pow two_ne_zero, sub_zero, inv_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [coulombC_zero_sq hη.ne', mul_pow, Real.sq_sqrt (by positivity)]
  rw [show -π * η = -(π * η) by ring, Real.exp_neg]
  have hE1 : Real.exp (π * η) ^ 2 - 1 ≠ 0 := by
    have : 1 < Real.exp (π * η) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hp : 2 * π * η ≠ 0 := by positivity
  have hE2 : Real.exp (π * η) ≠ 0 := (Real.exp_pos _).ne'
  have hE3 : 1 - (Real.exp (π * η))⁻¹ ^ 2 ≠ 0 := by
    rw [inv_pow, sub_ne_zero, ne_comm, inv_ne_one]
    intro h; apply hE1; rw [h]; ring
  field_simp

/-- The `C_0` part of DLMF 33.10.10. -/
private lemma coulombC_zero_isEquivalent_atBot :
    (fun η => coulombC 0 η) ~[atBot] (fun η => Real.sqrt (-2 * π * η)) := by
  refine isEquivalent_of_tendsto_sq_div_sq (Eventually.of_forall fun η => coulombC_pos 0 η) ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with η hη
    exact Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos])
  have he : Tendsto (fun η : ℝ => Real.exp (π * η)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)).inv₀ (by norm_num)
  rw [zero_pow two_ne_zero, sub_zero, inv_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with η hη
  rw [coulombC_zero_sq hη.ne, Real.sq_sqrt (by nlinarith [Real.pi_pos])]
  have hE1 : Real.exp (π * η) ^ 2 - 1 ≠ 0 := by
    have : Real.exp (π * η) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    nlinarith [Real.exp_pos (π * η)]
  have hE3 : 1 - Real.exp (π * η) ^ 2 ≠ 0 := by
    intro h; apply hE1; linarith
  have hp : η ≠ 0 := hη.ne
  field_simp
  ring

end Binet

/-- **DLMF 33.10.6**: `σ_0(η) = η(ln η - 1) + π/4 + o(1)` and `C_0(η) ∼ (2πη)^{1/2} e^{-πη}`
as `η → ∞` (continuous branch of `σ_0`). -/
@[dlmf 33.10.E6]
theorem phaseShift_coulombC_eta_atTop :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log η - 1) + π / 4)) atTop (𝓝 0) ∧
      (fun η => coulombC 0 η) ~[atTop] (fun η => Real.sqrt (2 * π * η) * Real.exp (-π * η)) :=
  ⟨tendsto_phaseShift_zero_sub_atTop, coulombC_zero_isEquivalent_atTop⟩

/-- **DLMF 33.10.10**: `σ_0(η) = η(ln(-η) - 1) - π/4 + o(1)` and `C_0(η) ∼ (-2πη)^{1/2}` as
`η → -∞` (continuous branch of `σ_0`). -/
@[dlmf 33.10.E10]
theorem phaseShift_coulombC_eta_atBot :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log (-η) - 1) - π / 4)) atBot (𝓝 0) ∧
      (fun η => coulombC 0 η) ~[atBot] (fun η => Real.sqrt (-2 * π * η)) :=
  ⟨tendsto_phaseShift_zero_sub_atBot, coulombC_zero_isEquivalent_atBot⟩

end DLMF.Coulomb
