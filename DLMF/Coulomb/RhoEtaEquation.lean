/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import DLMF.Confluent.Basic.Whittaker
import DLMF.Coulomb.Basic.Properties
import DLMF.Coulomb.Irregular
import DLMF.Confluent.Regularized
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.Integrals.HankelKernels
import DLMF.Gamma.Polygamma
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# The Coulomb wave equation and its solutions (DLMF §33.2)

The Coulomb wave equation and its regular and irregular solutions.

## Main results

* `coulombF_deriv_deriv`: the Coulomb wave equation 33.2.1 for `F_ℓ`.
* `ofReal_coulombF_eq_whittakerM`, `ofReal_coulombF_eq_whittakerM_neg`: 33.2.3.
* `coulombHPlus_eq_whittakerW`, `coulombHMinus_eq_whittakerW`: 33.2.7.

-/

public section

open Complex Filter Set
open scoped Real Topology Nat ComplexConjugate

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-! ### §33.2(i) The Coulomb wave equation -/

/-- **The Coulomb wave equation for `F_ℓ`** (DLMF 33.2.1):
`F_ℓ'' + (1 - 2η/ρ - ℓ(ℓ+1)/ρ²) F_ℓ = 0` for `ρ ≠ 0` (derivatives in `ρ`). -/
@[dlmf 33.2.E1]
theorem coulombF_deriv_deriv (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv (coulombF ℓ η)) ρ +
      (1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2) * coulombF ℓ η ρ = 0 := by
  have hd : deriv (coulombF ℓ η) =
      fun x : ℝ => ((coulombC ℓ η : ℂ) * coulombWaveDeriv ℓ η x).re := by
    funext x
    have h := hasDerivAt_re_comp
      (((hasDerivAt_coulombWave ℓ η (x : ℂ)).comp_ofReal).const_mul (coulombC ℓ η : ℂ))
    exact h.deriv
  have h2 := hasDerivAt_re_comp
    (((hasDerivAt_coulombWaveDeriv ℓ (η : ℂ) (z := (ρ : ℂ)) (by exact_mod_cast hρ)).comp_ofReal
      ).const_mul (coulombC ℓ η : ℂ))
  rw [hd, h2.deriv, coulombF]
  have hc : (2 * (η : ℂ) / ρ + ℓ * (ℓ + 1) / ρ ^ 2 - 1) =
      ((2 * η / ρ + ℓ * (ℓ + 1) / ρ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, show ∀ c : ℂ, ∀ r : ℝ, c * ((r : ℂ) * coulombWave ℓ η ρ) =
    (r : ℂ) * (c * coulombWave ℓ η ρ) from fun c r => by ring, re_ofReal_mul]
  ring

/-! ### §33.2(ii) The regular solution -/

/-- **`F_ℓ` via Whittaker's `M`, upper signs** (DLMF 33.2.3):
`F_ℓ(η,ρ) = C_ℓ(η) 2^{-ℓ-1} (-i)^{ℓ+1} M_{iη,ℓ+1/2}(2iρ)`. -/
@[dlmf 33.2.E3]
theorem ofReal_coulombF_eq_whittakerM (ℓ : ℕ) (η ρ : ℝ) :
    (coulombF ℓ η ρ : ℂ) = coulombC ℓ η * ((2 : ℂ) ^ (ℓ + 1))⁻¹ * (-I) ^ (ℓ + 1) *
      whittakerM (I * η) (ℓ + 1 / 2) (2 * I * ρ) := by
  rw [ofReal_coulombF, coulombWave, whittakerM,
    show (ℓ : ℂ) + 1 / 2 + 1 / 2 = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    show (ℓ : ℂ) + 1 / 2 - I * η + 1 / 2 = ℓ + 1 - I * η by ring,
    show 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 by ring,
    show -(2 * I * (ρ : ℂ)) / 2 = -I * ρ by ring]
  have h2 : (2 : ℂ) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hI : ((2 : ℂ) ^ (ℓ + 1))⁻¹ * (-I) ^ (ℓ + 1) * (2 * I * ρ) ^ (ℓ + 1) = (ρ : ℂ) ^ (ℓ + 1) := by
    rw [mul_pow, mul_pow, show ((2 : ℂ) ^ (ℓ + 1))⁻¹ * (-I) ^ (ℓ + 1) *
        (2 ^ (ℓ + 1) * I ^ (ℓ + 1) * (ρ : ℂ) ^ (ℓ + 1)) =
        (((2 : ℂ) ^ (ℓ + 1))⁻¹ * 2 ^ (ℓ + 1)) * ((-I) ^ (ℓ + 1) * I ^ (ℓ + 1)) *
          (ρ : ℂ) ^ (ℓ + 1) by ring, inv_mul_cancel₀ h2, ← mul_pow, neg_mul, I_mul_I, neg_neg,
      one_pow, one_mul, one_mul]
  linear_combination (coulombC ℓ η * exp (-I * ρ) *
    kummerM (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)) * hI.symm

/-- **`F_ℓ` via Whittaker's `M`, lower signs** (DLMF 33.2.3):
`F_ℓ(η,ρ) = C_ℓ(η) 2^{-ℓ-1} i^{ℓ+1} M_{-iη,ℓ+1/2}(-2iρ)`. -/
@[dlmf 33.2.E3]
theorem ofReal_coulombF_eq_whittakerM_neg (ℓ : ℕ) (η ρ : ℝ) :
    (coulombF ℓ η ρ : ℂ) = coulombC ℓ η * ((2 : ℂ) ^ (ℓ + 1))⁻¹ * I ^ (ℓ + 1) *
      whittakerM (-(I * η)) (ℓ + 1 / 2) (-(2 * I * ρ)) := by
  rw [ofReal_coulombF, coulombWave_eq_conj_form, whittakerM,
    show (ℓ : ℂ) + 1 / 2 + 1 / 2 = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    show (ℓ : ℂ) + 1 / 2 - -(I * η) + 1 / 2 = ℓ + 1 + I * η by ring,
    show 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 by ring,
    show -(-(2 * I * (ρ : ℂ))) / 2 = I * ρ by ring]
  have h2 : (2 : ℂ) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hI : ((2 : ℂ) ^ (ℓ + 1))⁻¹ * I ^ (ℓ + 1) * (-(2 * I * ρ)) ^ (ℓ + 1) =
      (ρ : ℂ) ^ (ℓ + 1) := by
    rw [show -(2 * I * (ρ : ℂ)) = 2 * (-I) * ρ by ring, mul_pow, mul_pow,
      show ((2 : ℂ) ^ (ℓ + 1))⁻¹ * I ^ (ℓ + 1) *
        (2 ^ (ℓ + 1) * (-I) ^ (ℓ + 1) * (ρ : ℂ) ^ (ℓ + 1)) =
        (((2 : ℂ) ^ (ℓ + 1))⁻¹ * 2 ^ (ℓ + 1)) * (I ^ (ℓ + 1) * (-I) ^ (ℓ + 1)) *
          (ρ : ℂ) ^ (ℓ + 1) by ring, inv_mul_cancel₀ h2, ← mul_pow, mul_neg, I_mul_I, neg_neg,
      one_pow, one_mul, one_mul]
  linear_combination (coulombC ℓ η * exp (I * ρ) *
    kummerM (ℓ + 1 + I * η) (2 * ℓ + 2) (-(2 * I * ρ))) * hI.symm

/-- `b = 2ℓ + 2` is not a nonpositive integer. -/
private lemma two_mul_add_two_ne_neg_nat (ℓ : ℕ) : ∀ k : ℕ, (2 * (ℓ : ℂ) + 2) ≠ -(k : ℂ) := by
  intro k hk
  have := congrArg re hk
  simp at this
  linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `ρ ↦ F_ℓ(η, ρ)` is real-analytic on `ℝ`. -/
private lemma analyticAt_coulombF_rho (ℓ : ℕ) (η ρ : ℝ) : AnalyticAt ℝ (coulombF ℓ η) ρ := by
  have hW : AnalyticAt ℂ (coulombWave ℓ (η : ℂ)) (ρ : ℂ) := by
    unfold coulombWave
    have hM := analyticOnNhd_kummerM (a := (ℓ : ℂ) + 1 - I * η) (two_mul_add_two_ne_neg_nat ℓ)
      (2 * I * ρ) (mem_univ _)
    have hM' : AnalyticAt ℂ (fun z : ℂ => kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * z))
        (ρ : ℂ) := hM.comp (by fun_prop)
    exact ((analyticAt_id.pow _).mul (by fun_prop)).mul hM'
  have h1 : AnalyticAt ℝ (fun x : ℝ => coulombWave ℓ (η : ℂ) (x : ℂ)) ρ :=
    hW.restrictScalars.comp (ofRealCLM.analyticAt ρ)
  have h2 := (reCLM.analyticAt _).comp
    ((analyticAt_const (v := ((coulombC ℓ η : ℝ) : ℂ))).mul h1)
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp [coulombF]

/-- `η ↦ |Γ(ℓ+1+iη)|` is real-analytic on `ℝ`. -/
private lemma analyticAt_norm_Gamma (ℓ : ℕ) (η : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => ‖Gamma ((ℓ : ℂ) + 1 + I * x)‖) η := by
  have hre : ∀ x : ℝ, 0 < ((ℓ : ℂ) + 1 + I * x).re := by
    intro x; simp; linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hs : ∀ m : ℕ, (ℓ : ℂ) + 1 + I * η ≠ -(m : ℂ) := by
    intro m hm
    have := hre η
    rw [hm] at this
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set f : ℝ → ℂ := fun x => Gamma ((ℓ : ℂ) + 1 + I * x) with hf_def
  have hf : AnalyticAt ℝ f η :=
    (DLMF.Gamma.analyticAt_Gamma hs).restrictScalars.comp (f := fun x : ℝ => (ℓ : ℂ) + 1 + I * x)
      (analyticAt_const.add (analyticAt_const.mul (ofRealCLM.analyticAt η)))
  have hN : AnalyticAt ℝ (fun x => (f x).re ^ 2 + (f x).im ^ 2) η :=
    (((reCLM.analyticAt _).comp hf).pow 2).add (((imCLM.analyticAt _).comp hf).pow 2)
  have hpos : ∀ x : ℝ, 0 < (f x).re ^ 2 + (f x).im ^ 2 := by
    intro x
    have h0 : f x ≠ 0 := Gamma_ne_zero_of_re_pos (hre x)
    have : 0 < ‖f x‖ ^ 2 := by positivity
    rwa [Complex.sq_norm, normSq_apply, ← sq, ← sq] at this
  have h := analyticAt_rexp.comp ((hN.log (hpos η)).div_const (c := 2))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  have h0 : f x ≠ 0 := Gamma_ne_zero_of_re_pos (hre x)
  rw [show (f x).re ^ 2 + (f x).im ^ 2 = ‖f x‖ ^ 2 by
    rw [Complex.sq_norm, normSq_apply, ← sq, ← sq], Real.log_pow,
    show ((2 : ℕ) : ℝ) * Real.log ‖f x‖ / 2 = Real.log ‖f x‖ by push_cast; ring,
    Real.exp_log (norm_pos_iff.mpr h0)]

/-- `η ↦ F_ℓ(η, ρ)` is real-analytic on `ℝ`. -/
private lemma analyticAt_coulombF_eta (ℓ : ℕ) (η ρ : ℝ) :
    AnalyticAt ℝ (fun x => coulombF ℓ x ρ) η := by
  have hb := two_mul_add_two_ne_neg_nat ℓ
  have hW : AnalyticAt ℂ (fun e : ℂ => coulombWave ℓ e (ρ : ℂ)) (η : ℂ) := by
    have hR := analyticOnNhd_regularizedConfluent_a (2 * (ℓ : ℂ) + 2) (2 * I * ρ)
      ((ℓ : ℂ) + 1 - I * η) (mem_univ _)
    have hR' : AnalyticAt ℂ (fun e : ℂ =>
        regularizedHGFun {(ℓ : ℂ) + 1 - I * e} {2 * (ℓ : ℂ) + 2} (2 * I * ρ)) (η : ℂ) :=
      hR.comp (f := fun e : ℂ => (ℓ : ℂ) + 1 - I * e) (by fun_prop)
    refine ((analyticAt_const (v := (ρ : ℂ) ^ (ℓ + 1) * exp (-I * ρ))).mul
      ((analyticAt_const (v := Gamma (2 * (ℓ : ℂ) + 2))).mul hR')).congr
      (Eventually.of_forall fun e => ?_)
    simp only [coulombWave]
    rw [kummerM_eq_mul_regularizedHGFun hb]
    simp only [Pi.mul_apply]
  have h1 : AnalyticAt ℝ (fun x : ℝ => coulombWave ℓ (x : ℂ) (ρ : ℂ)) η :=
    hW.restrictScalars.comp (ofRealCLM.analyticAt η)
  have hC : AnalyticAt ℝ (fun x => coulombC ℓ x) η := by
    unfold coulombC
    have he : AnalyticAt ℝ (fun x : ℝ => Real.exp (-π * x / 2)) η :=
      analyticAt_rexp.comp (f := fun x : ℝ => -π * x / 2) (by fun_prop)
    exact ((analyticAt_const.mul he).mul (analyticAt_norm_Gamma ℓ η)).div_const
  refine (hC.mul ((reCLM.analyticAt _).comp h1)).congr (Eventually.of_forall fun x => ?_)
  simp [coulombF]

/-- **Analyticity of `F_ℓ`** (DLMF §33.2(ii)): `F_ℓ(η,ρ)` is real (by definition here, see
`ofReal_coulombF`) and analytic in `ρ` on `0 < ρ < ∞` and in `η ∈ ℝ`. -/
@[dlmf 33.2.ii]
theorem analytic_coulombF (ℓ : ℕ) :
    (∀ η : ℝ, AnalyticOnNhd ℝ (coulombF ℓ η) (Ioi 0)) ∧
      ∀ ρ : ℝ, 0 < ρ → AnalyticOnNhd ℝ (fun η => coulombF ℓ η ρ) univ :=
  ⟨fun η ρ _ => analyticAt_coulombF_rho ℓ η ρ, fun ρ _ η _ => analyticAt_coulombF_eta ℓ η ρ⟩

/-! ### §33.2(iii) The irregular solutions -/

/-- **`H^±_ℓ` via Whittaker's `W`, upper sign** (DLMF 33.2.7):
`H^+_ℓ(η,ρ) = (-i)^ℓ e^{πη/2 + iσ_ℓ(η)} W_{-iη,ℓ+1/2}(-2iρ)`, `ρ > 0`. -/
@[dlmf 33.2.E7]
theorem coulombHPlus_eq_whittakerW (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ η ρ = (-I) ^ ℓ * exp (π * η / 2 + I * coulombSigma ℓ η) *
      whittakerW (-(I * η)) (ℓ + 1 / 2) (-2 * I * ρ) := by
  rw [coulombHPlus_eq ℓ η hρ, whittakerW,
    show (1 : ℂ) / 2 + (ℓ + 1 / 2) = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    show ((ℓ + 1 : ℕ) : ℂ) - -(I * η) = ℓ + 1 + I * η by push_cast; ring,
    show 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 by ring,
    show -(-2 * I * (ρ : ℂ)) / 2 = I * ρ by ring, coulombAPlus,
    show I * (coulombSigma ℓ η : ℂ) = coulombSigma ℓ η * I by ring, exp_add, ofReal_exp]
  have hpow : (-I) ^ ℓ * (-2 * I) ^ (ℓ + 1) = (2 : ℂ) ^ (ℓ + 1) * (-1) ^ ℓ * (-I) := by
    have h : (-I) ^ ℓ * (-2 * I) ^ ℓ = (2 : ℂ) ^ ℓ * (-1) ^ ℓ := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      linear_combination 2 * I_sq
    rw [pow_succ, pow_succ]
    linear_combination (-2 * I) * h
  rw [mul_pow (-2 * I)]
  push_cast
  linear_combination (-1 : ℂ) * (exp (coulombSigma ℓ η * I) * exp (π * η / 2) * (ρ : ℂ) ^ (ℓ + 1) *
    exp (I * ρ) * kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ)) * hpow

/-- **`H^±_ℓ` via Whittaker's `W`, lower sign** (DLMF 33.2.7):
`H^-_ℓ(η,ρ) = i^ℓ e^{πη/2 - iσ_ℓ(η)} W_{iη,ℓ+1/2}(2iρ)`, `ρ > 0`. -/
@[dlmf 33.2.E7]
theorem coulombHMinus_eq_whittakerW (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHMinus ℓ η ρ = I ^ ℓ * exp (π * η / 2 - I * coulombSigma ℓ η) *
      whittakerW (I * η) (ℓ + 1 / 2) (2 * I * ρ) := by
  rw [coulombHMinus_eq ℓ η hρ, whittakerW,
    show (1 : ℂ) / 2 + (ℓ + 1 / 2) = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    show ((ℓ + 1 : ℕ) : ℂ) - I * η = ℓ + 1 - I * η by push_cast; ring,
    show 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 by ring,
    show -(2 * I * (ρ : ℂ)) / 2 = -I * ρ by ring, coulombAPlus,
    show (π : ℂ) * η / 2 - I * coulombSigma ℓ η = π * η / 2 + -(coulombSigma ℓ η * I) by ring,
    exp_add]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, conj_I, ← exp_conj, conj_ofReal,
    neg_neg]
  have hpow : I ^ ℓ * (2 * I) ^ (ℓ + 1) = (2 : ℂ) ^ (ℓ + 1) * (-1) ^ ℓ * I := by
    have h : I ^ ℓ * (2 * I) ^ ℓ = (2 : ℂ) ^ ℓ * (-1) ^ ℓ := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      linear_combination 2 * I_sq
    rw [pow_succ, pow_succ]
    linear_combination (2 * I) * h
  rw [mul_pow (2 * I), ofReal_exp, show (coulombSigma ℓ η : ℂ) * -I = -(coulombSigma ℓ η * I) by
    ring]
  push_cast
  linear_combination (-1 : ℂ) * (exp (-(coulombSigma ℓ η * I)) * exp (π * η / 2) *
    (ρ : ℂ) ^ (ℓ + 1) *
    exp (-I * ρ) * kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)) * hpow

/-- `0 ≤ x - arctan x ≤ x³` for `x ≥ 0`. -/
private lemma sub_arctan_le_pow_three_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x -
    Real.arctan x ≤ x ^ 3 := by
  let g : ℝ → ℝ := fun y => y ^ 3 - y + Real.arctan y
  have hd : ∀ y, HasDerivAt g (3 * y ^ 2 - 1 + 1 / (1 + y ^ 2)) y := by
    intro y
    have := (((hasDerivAt_pow 3 y).sub (hasDerivAt_id y)).add (Real.hasDerivAt_arctan y))
    convert this using 1
    funext z; simp [g]
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y _
    rw [(hd y).deriv]
    have h1 : 0 < 1 + y ^ 2 := by positivity
    have : 1 - 1 / (1 + y ^ 2) = y ^ 2 / (1 + y ^ 2) := by field_simp; ring
    have h2 : y ^ 2 / (1 + y ^ 2) ≤ y ^ 2 := div_le_self (sq_nonneg y) (by nlinarith)
    nlinarith [sq_nonneg y]
  have := hmono (Set.self_mem_Ici) hx hx
  simp only [g, Real.arctan_zero] at this
  linarith

/-- `|x - arctan x| ≤ |x|³`. -/
private lemma abs_sub_arctan_le_abs_pow_three (x : ℝ) : |x - Real.arctan x| ≤ |x| ^ 3 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_le_self hx)), abs_of_nonneg hx]
    exact sub_arctan_le_pow_three_of_nonneg hx
  · have h := sub_arctan_le_pow_three_of_nonneg (neg_nonneg.mpr hx)
    rw [Real.arctan_neg] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.self_le_arctan hx)), abs_of_nonpos hx]
    linarith

/-- The summable majorant `M³/(n+1)³`. -/
private lemma summable_pow_three_div_succ_pow_three (M : ℝ) :
    Summable (fun n : ℕ => M ^ 3 / ((n : ℝ) + 1) ^ 3) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
  simpa [div_eq_mul_inv] using h.mul_left (M ^ 3)

/-- `|t - arctan t| ≤ |η|³/(n+1)³` for `t = η/(n+1)`. -/
private lemma norm_div_succ_sub_arctan_le (η : ℝ) (n : ℕ) :
    ‖η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))‖ ≤ |η| ^ 3 / ((n : ℝ) + 1) ^ 3 := by
  rw [Real.norm_eq_abs]
  refine (abs_sub_arctan_le_abs_pow_three _).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), div_pow]

/-- The series in the Weierstrass form of `phaseShift` converges. -/
lemma summable_div_succ_sub_arctan (η : ℝ) :
    Summable (fun n : ℕ => η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) :=
  Summable.of_norm_bounded (summable_pow_three_div_succ_pow_three |η|)
      (norm_div_succ_sub_arctan_le η)

/-- The series in the Weierstrass form of `phaseShift` is continuous in `η`. -/
private lemma continuous_tsum_div_succ_sub_arctan :
    Continuous (fun η : ℝ => ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1)))) := by
  rw [continuous_iff_continuousAt]
  intro x
  set M := |x| + 1
  have hc : ContinuousOn
      (fun η : ℝ => ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))))
      (Icc (-M) M) := by
    refine continuousOn_tsum (fun n => by fun_prop) (summable_pow_three_div_succ_pow_three M) ?_
    intro n η hη
    refine (norm_div_succ_sub_arctan_le η n).trans ?_
    have : |η| ≤ M := abs_le.mpr ⟨hη.1, hη.2⟩
    gcongr
  refine hc.continuousAt (Icc_mem_nhds ?_ ?_)
  · have := neg_abs_le x; simp only [M]; linarith
  · have := le_abs_self x; simp only [M]; linarith

/-- Polar form `c + iη = |c + iη| e^{i arctan(η/c)}` for `c > 0`. -/
private lemma ofReal_add_I_mul_eq_norm_mul_exp_arctan {c : ℝ} (hc : 0 < c) (η : ℝ) :
    (c : ℂ) + I * η = (‖(c : ℂ) + I * η‖ : ℂ) * exp (I * Real.arctan (η / c)) := by
  have hn : ‖(c : ℂ) + I * η‖ = c * Real.sqrt (1 + (η / c) ^ 2) := by
    rw [show (c : ℂ) + I * η = ⟨c, η⟩ by apply Complex.ext <;> simp,
      Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
    congr 1
    field_simp
  have hs : 0 < Real.sqrt (1 + (η / c) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hn, mul_comm I (Real.arctan (η / c) : ℂ), exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext <;> simp <;> field_simp

/-- Polar form of Euler's sequence `GammaSeq (1+iη) n`. -/
private lemma GammaSeq_one_add_I_mul_eq_polar (η : ℝ) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq (1 + I * η) n =
      (((n : ℝ) * n ! / ∏ j ∈ Finset.range (n + 1), ‖(((j : ℝ) + 1 : ℝ) : ℂ) + I * η‖ : ℝ) : ℂ) *
        exp (I * (η * Real.log n -
          ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ)) := by
  rw [GammaSeq]
  have hp : ∏ j ∈ Finset.range (n + 1), (1 + I * η + (j : ℂ)) =
      ∏ j ∈ Finset.range (n + 1), ((‖(((j : ℝ) + 1 : ℝ) : ℂ) + I * η‖ : ℂ) *
        exp (I * Real.arctan (η / ((j : ℝ) + 1)))) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ofReal_add_I_mul_eq_norm_mul_exp_arctan (by positivity : (0 : ℝ) < (j : ℝ) + 1) η]
    push_cast; ring
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hlog : log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg n)]; simp
  rw [hp, Finset.prod_mul_distrib, ← exp_sum, cpow_add _ _ hn0, cpow_one,
    cpow_def_of_ne_zero hn0, hlog]
  have hP : (∏ j ∈ Finset.range (n + 1), (‖(((j : ℝ) + 1 : ℝ) : ℂ) + I * η‖ : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have : (0 : ℝ) < ‖(((j : ℝ) + 1 : ℝ) : ℂ) + I * η‖ := by
      apply norm_pos_iff.mpr
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact_mod_cast this.ne'
  have hsub : exp (I * ((η * Real.log n - ∑ j ∈ Finset.range (n + 1),
      Real.arctan (η / ((j : ℝ) + 1)) : ℝ) : ℂ)) =
      exp (Real.log n * (I * η)) / exp (∑ j ∈ Finset.range (n + 1),
        I * Real.arctan (η / ((j : ℝ) + 1))) := by
    rw [← exp_sub]; congr 1
    simp only [ofReal_sub, ofReal_mul, ofReal_sum]
    rw [mul_sub, Finset.mul_sum]; ring_nf
  rw [hsub]
  push_cast
  field_simp

/-- The phases of `GammaSeq (1+iη) n` converge to `phaseShift 0 η`. -/
private lemma tendsto_GammaSeq_phase_phaseShift_zero (η : ℝ) :
    Tendsto (fun n : ℕ => η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1))) atTop
      (𝓝 (phaseShift 0 η)) := by
  have hH : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  have hS := (summable_div_succ_sub_arctan η).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h := ((hH.add Real.tendsto_log_nat_add_one_sub_log).const_mul (-η)).add hS
  rw [phaseShift]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, add_zero]
  convert h using 1
  · funext n
    simp only [Function.comp_apply, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Finset.sum_sub_distrib]
    have hs : ∑ x ∈ Finset.range (n + 1), η / ((x : ℝ) + 1) =
        η * ∑ x ∈ Finset.range (n + 1), ((x + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; push_cast; simp [div_eq_mul_inv]
    rw [hs]
    ring
  · congr 1; ring

/-- **DLMF 33.2.10 at `ℓ = 0`**: `Γ(1+iη) = |Γ(1+iη)| e^{iσ_0(η)}` with the Weierstrass branch. -/
private lemma Gamma_one_add_I_mul_eq_norm_mul_exp_phaseShift (η : ℝ) :
    Gamma (1 + I * η) = ‖Gamma (1 + I * η)‖ * exp (I * phaseShift 0 η) := by
  have hlim := GammaSeq_tendsto_Gamma (1 + I * η)
  have h2 : Tendsto (fun n : ℕ => (‖GammaSeq (1 + I * η) n‖ : ℂ) *
      exp (I * ((η * Real.log n -
        ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) : ℂ))) atTop
      (𝓝 ((‖Gamma (1 + I * η)‖ : ℂ) * exp (I * phaseShift 0 η))) := by
    refine ((continuous_ofReal.tendsto _).comp hlim.norm).mul ?_
    exact ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).tendsto _).comp
      (tendsto_GammaSeq_phase_phaseShift_zero η)
  refine tendsto_nhds_unique hlim (h2.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hE : ∀ x : ℝ, ‖exp (I * (x : ℂ))‖ = 1 := fun x => by
    rw [mul_comm]; exact norm_exp_ofReal_mul_I x
  rw [GammaSeq_one_add_I_mul_eq_polar η hn, norm_mul, hE, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `σ_{ℓ+1}(η) = σ_ℓ(η) + arctan(η/(ℓ+1))`. -/
private lemma phaseShift_succ (ℓ : ℕ) (η : ℝ) :
    phaseShift (ℓ + 1) η = phaseShift ℓ η + Real.arctan (η / ((ℓ : ℝ) + 1)) := by
  simp only [phaseShift, Finset.sum_range_succ]
  ring

/-- **The phase shift with DLMF's branch** (DLMF 33.2.10): `σ_ℓ(η)` is a phase of
`Γ(ℓ+1+iη)`, i.e. `Γ(ℓ+1+iη) = |Γ(ℓ+1+iη)| e^{iσ_ℓ(η)}`; it vanishes at `η = 0` and is
continuous in `η`. It differs from the principal phase `coulombSigma` by a multiple of `2π`. -/
@[dlmf 33.2.E10]
theorem phaseShift_spec (ℓ : ℕ) :
    (∀ η : ℝ, Gamma ((ℓ : ℂ) + 1 + I * η) =
      ‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ * exp (I * phaseShift ℓ η)) ∧
    phaseShift ℓ 0 = 0 ∧ Continuous (phaseShift ℓ) := by
  refine ⟨fun η => ?_, ?_, ?_⟩
  · induction ℓ with
    | zero => simpa using Gamma_one_add_I_mul_eq_norm_mul_exp_phaseShift η
    | succ n ih =>
      have hne : (n : ℂ) + 1 + I * η ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have ha := ofReal_add_I_mul_eq_norm_mul_exp_arctan (by positivity : (0 : ℝ) < (n : ℝ) + 1) η
      rw [ofReal_add, ofReal_natCast, ofReal_one] at ha
      rw [show ((n + 1 : ℕ) : ℂ) + 1 + I * η = ((n : ℂ) + 1 + I * η) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hne, norm_mul, phaseShift_succ, ofReal_add, mul_add, exp_add]
      generalize Gamma ((n : ℂ) + 1 + I * η) = g at ih ⊢
      conv_lhs => rw [ha, ih]
      push_cast
      ring
  · simp [phaseShift]
  · unfold phaseShift
    exact ((continuous_const.mul continuous_id).add continuous_tsum_div_succ_sub_arctan).add
      (by fun_prop)

/-- `e^{iσ_ℓ}` does not depend on the branch: `e^{i phaseShift} = e^{i coulombSigma}`
(DLMF 33.2.10). -/
theorem exp_I_phaseShift (ℓ : ℕ) (η : ℝ) :
    exp (I * phaseShift ℓ η) = exp (I * coulombSigma ℓ η) := by
  have h := (phaseShift_spec ℓ).1 η
  have hg := Gamma_nat_add_one_add_I_mul_ne_zero ℓ η
  have hn : (‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hg).ne'
  have h2 := norm_mul_exp_arg_mul_I (Gamma ((ℓ : ℂ) + 1 + I * η))
  rw [coulombSigma]
  apply mul_left_cancel₀ hn
  rw [← h, mul_comm I ((arg (Gamma ((ℓ : ℂ) + 1 + I * η)) : ℝ) : ℂ), h2]

/-- **`H^+_ℓ` and `H^-_ℓ` are complex conjugates** (DLMF §33.2(iii)), `ρ > 0`. -/
@[dlmf 33.2.iii]
theorem coulombHMinus_eq_conj_coulombHPlus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHMinus ℓ η ρ = conj (coulombHPlus ℓ η ρ) :=
  coulombHMinus_eq_conj ℓ η hρ

/-- `z ↦ z^a U(a, b, z)` is analytic on the slit plane. -/
private lemma analyticAt_cpow_mul_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (fun w => w ^ a * kummerU a b w) z := by
  refine DifferentiableOn.analyticAt (s := slitPlane) ?_ (isOpen_slitPlane.mem_nhds hz)
  exact (DifferentiableOn.cpow_const differentiableOn_id fun w hw => hw).mul
    (differentiableOn_kummerU a b)

/-- `ρ ↦ e^{iθ_ℓ(η,ρ)}` is real-analytic on `0 < ρ`. -/
private lemma analyticAt_exp_coulombTheta (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ) :
    AnalyticAt ℝ (fun x : ℝ => exp (s * coulombTheta ℓ η x)) ρ := by
  have hθ : AnalyticAt ℝ (fun x : ℝ => coulombTheta ℓ η x) ρ := by
    unfold coulombTheta
    have hl : AnalyticAt ℝ (fun x : ℝ => Real.log (2 * x)) ρ :=
      (_root_.analyticAt_log (by positivity)).comp (f := fun x : ℝ => 2 * x) (by fun_prop)
    exact (((analyticAt_id.sub (analyticAt_const.mul hl)).sub analyticAt_const).add
      analyticAt_const)
  exact analyticAt_cexp.restrictScalars.comp
    (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp hθ))

/-- `x ↦ c x` is real-analytic as a map `ℝ → ℂ`. -/
private lemma analyticAt_const_mul_ofReal (c : ℂ) (ρ : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => c * (x : ℂ)) ρ :=
  analyticAt_const.mul (ofRealCLM.analyticAt ρ)

/-- `ρ ↦ H^+_ℓ(η, ρ)` is real-analytic on `0 < ρ`. -/
private lemma analyticAt_coulombHPlus_rho (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    AnalyticAt ℝ (fun x : ℝ => coulombHPlus ℓ η x) ρ := by
  have hz : -2 * I * (ρ : ℂ) ∈ slitPlane := Or.inr (by simp; exact hρ.ne')
  have h1 := (analyticAt_cpow_mul_kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) hz).restrictScalars.comp
    (f := fun x : ℝ => -2 * I * (x : ℂ)) (analyticAt_const_mul_ofReal (-2 * I) ρ)
  refine ((analyticAt_exp_coulombTheta ℓ η hρ I).mul h1).congr
    (Eventually.of_forall fun x => ?_)
  simp only [coulombHPlus, Function.comp_apply, Pi.mul_apply]
  ring

/-- `ρ ↦ H^-_ℓ(η, ρ)` is real-analytic on `0 < ρ`. -/
private lemma analyticAt_coulombHMinus_rho (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    AnalyticAt ℝ (fun x : ℝ => coulombHMinus ℓ η x) ρ := by
  have hz : 2 * I * (ρ : ℂ) ∈ slitPlane := Or.inr (by simp; exact hρ.ne')
  have h1 := (analyticAt_cpow_mul_kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) hz).restrictScalars.comp
    (f := fun x : ℝ => 2 * I * (x : ℂ)) (analyticAt_const_mul_ofReal (2 * I) ρ)
  refine ((analyticAt_exp_coulombTheta ℓ η hρ (-I)).mul h1).congr
    (Eventually.of_forall fun x => ?_)
  simp only [coulombHMinus, Function.comp_apply, Pi.mul_apply]
  ring

/-- `η ↦ e^{-iσ_ℓ(η)} H^+_ℓ(η, ρ)` is real-analytic. -/
private lemma analyticAt_exp_mul_coulombHPlus_eta (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => exp (-(I * phaseShift ℓ x)) * coulombHPlus ℓ x ρ) η := by
  have hz0 : -2 * I * (ρ : ℂ) ≠ 0 := by simp; exact hρ.ne'
  set g : ℂ → ℂ := fun e => exp (I * (ρ - e * Real.log (2 * ρ) - ℓ * π / 2)) *
    (-2 * I * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1 + I * e) *
      kummerU ((ℓ : ℂ) + 1 + I * e) (2 * ℓ + 2) (-2 * I * ρ) with hg_def
  have hg : Differentiable ℂ g := by
    have h1 : Differentiable ℂ fun e : ℂ => exp (I * (ρ - e * Real.log (2 * ρ) - ℓ * π / 2)) := by
      fun_prop
    have h2 : Differentiable ℂ fun e : ℂ => (-2 * I * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1 + I * e) :=
      (by fun_prop : Differentiable ℂ fun e : ℂ => (ℓ : ℂ) + 1 + I * e).const_cpow (Or.inl hz0)
    have h3 : Differentiable ℂ fun e : ℂ =>
        kummerU ((ℓ : ℂ) + 1 + I * e) (2 * ℓ + 2) (-2 * I * ρ) :=
      (KummerIntegrals.differentiable_kummerU_fst (2 * ℓ + 2) hz0).comp
        (f := fun e : ℂ => (ℓ : ℂ) + 1 + I * e) (by fun_prop)
    exact (h1.mul h2).mul h3
  refine ((hg.analyticAt (η : ℂ)).restrictScalars.comp (ofRealCLM.analyticAt η)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, hg_def, coulombHPlus, coulombTheta,
    exp_neg, exp_I_phaseShift]
  push_cast
  rw [show I * (ρ - x * Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ x) =
    I * (ρ - x * Real.log (2 * ρ) - ℓ * π / 2) + I * coulombSigma ℓ x by ring, exp_add]
  field_simp

/-- `η ↦ e^{iσ_ℓ(η)} H^-_ℓ(η, ρ)` is real-analytic. -/
private lemma analyticAt_exp_mul_coulombHMinus_eta (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => exp (I * phaseShift ℓ x) * coulombHMinus ℓ x ρ) η := by
  have hz0 : 2 * I * (ρ : ℂ) ≠ 0 := by simp; exact hρ.ne'
  set g : ℂ → ℂ := fun e => exp (-I * (ρ - e * Real.log (2 * ρ) - ℓ * π / 2)) *
    (2 * I * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1 - I * e) *
      kummerU ((ℓ : ℂ) + 1 - I * e) (2 * ℓ + 2) (2 * I * ρ) with hg_def
  have hg : Differentiable ℂ g := by
    have h1 : Differentiable ℂ fun e : ℂ =>
        exp (-I * (ρ - e * Real.log (2 * ρ) - ℓ * π / 2)) := by
      fun_prop
    have h2 : Differentiable ℂ fun e : ℂ => (2 * I * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1 - I * e) :=
      (by fun_prop : Differentiable ℂ fun e : ℂ => (ℓ : ℂ) + 1 - I * e).const_cpow (Or.inl hz0)
    have h3 : Differentiable ℂ fun e : ℂ =>
        kummerU ((ℓ : ℂ) + 1 - I * e) (2 * ℓ + 2) (2 * I * ρ) :=
      (KummerIntegrals.differentiable_kummerU_fst (2 * ℓ + 2) hz0).comp
        (f := fun e : ℂ => (ℓ : ℂ) + 1 - I * e) (by fun_prop)
    exact (h1.mul h2).mul h3
  refine ((hg.analyticAt (η : ℂ)).restrictScalars.comp (ofRealCLM.analyticAt η)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, hg_def, coulombHMinus, coulombTheta, exp_I_phaseShift]
  push_cast
  rw [show -I * (ρ - x * Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ x) =
    -I * (ρ - x * Real.log (2 * ρ) - ℓ * π / 2) + -(I * coulombSigma ℓ x) by ring, exp_add,
    exp_neg]
  field_simp

/-- **Analyticity of the irregular solutions** (DLMF §33.2(iii)): `H^±_ℓ` and `G_ℓ` are
analytic in `ρ` on `0 < ρ < ∞`, and `e^{∓iσ_ℓ(η)} H^±_ℓ(η,ρ)` are analytic in `η ∈ ℝ`. -/
@[dlmf 33.2.iii]
theorem analytic_coulombH (ℓ : ℕ) :
    (∀ η : ℝ, AnalyticOnNhd ℝ (fun ρ : ℝ => coulombHPlus ℓ η ρ) (Ioi 0) ∧
      AnalyticOnNhd ℝ (fun ρ : ℝ => coulombHMinus ℓ η ρ) (Ioi 0) ∧
      AnalyticOnNhd ℝ (coulombG ℓ η) (Ioi 0)) ∧
    ∀ ρ : ℝ, 0 < ρ →
      AnalyticOnNhd ℝ (fun η : ℝ => exp (-(I * phaseShift ℓ η)) * coulombHPlus ℓ η ρ) univ ∧
      AnalyticOnNhd ℝ (fun η : ℝ => exp (I * phaseShift ℓ η) * coulombHMinus ℓ η ρ) univ :=
  ⟨fun η => ⟨fun _ hρ => analyticAt_coulombHPlus_rho ℓ η hρ,
      fun _ hρ => analyticAt_coulombHMinus_rho ℓ η hρ,
      fun _ hρ => (reCLM.analyticAt _).comp (analyticAt_coulombHPlus_rho ℓ η hρ)⟩,
    fun _ hρ => ⟨fun η _ => analyticAt_exp_mul_coulombHPlus_eta ℓ hρ η,
      fun η _ => analyticAt_exp_mul_coulombHMinus_eta ℓ hρ η⟩⟩

end DLMF.Coulomb
