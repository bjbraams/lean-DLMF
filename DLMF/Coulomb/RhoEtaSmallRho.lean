/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import DLMF.Bessel.Basic.Definitions
import DLMF.Coulomb.RhoEtaProperties
import DLMF.Bessel.RegularizedSeries
import DLMF.Bessel.Asymptotics
import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Confluent.BasicProperties.IntegerParametersAndLimits
import Mathlib.Analysis.SpecialFunctions.Stirling
import DLMF.Coulomb.Basic.Properties
import DLMF.Confluent.Basic.KummerContiguous
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Limiting forms for small `ρ` and `η = 0` (DLMF §33.5(i)–(ii))

Limiting forms of the Coulomb functions for small `ρ` and at `η = 0`.

## Main results

* `coulombF_isEquivalent_zero`, `coulombG_isEquivalent_zero`: small `ρ` (DLMF 33.5.1–33.5.2).
* `coulombF_zero_eq_sphericalJ`, `coulombG_zero_eq_sphericalY`, `coulombFG_zero_eq_bessel`,
  `coulomb_zero_zero`: the case `η = 0` (DLMF 33.5.3–33.5.5).
* `coulombC_zero`: `C_ℓ(0) = 1/(2ℓ+1)!!` (DLMF 33.5.6).

-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Bessel

/-! ### §33.5(i) Small `ρ` -/

/-- Kummer's `M(a,b,·)` is continuous. -/
private lemma continuous_kummerM {a b : ℂ} (hb : ∀ k : ℕ, b ≠ -k) : Continuous (kummerM a b) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_kummerM_shift (a := a) hb z).continuousAt

/-- `F_ℓ'(η,x) = Re(C_ℓ(η) · coulombWaveDeriv)`. -/
private lemma deriv_coulombF_eq_re (ℓ : ℕ) (η x : ℝ) :
    deriv (coulombF ℓ η) x = ((coulombC ℓ η : ℂ) * coulombWaveDeriv ℓ η x).re :=
  (hasDerivAt_re_comp
    (((hasDerivAt_coulombWave ℓ η (x : ℂ)).comp_ofReal).const_mul (coulombC ℓ η : ℂ))).deriv

/-- **DLMF 33.5.1**: `F_ℓ(η,ρ) ∼ C_ℓ(η) ρ^{ℓ+1}` and `F_ℓ'(η,ρ) ∼ (ℓ+1) C_ℓ(η) ρ^ℓ` as
`ρ → 0+`. -/
@[dlmf 33.5.E1]
theorem coulombF_isEquivalent_zero (ℓ : ℕ) (η : ℝ) :
    coulombF ℓ η ~[𝓝[>] 0] (fun ρ => coulombC ℓ η * ρ ^ (ℓ + 1)) ∧
      deriv (coulombF ℓ η) ~[𝓝[>] 0] (fun ρ => (ℓ + 1) * coulombC ℓ η * ρ ^ ℓ) := by
  set a : ℂ := ℓ + 1 - I * η
  set b : ℂ := 2 * ℓ + 2
  have hb : ∀ k : ℕ, b ≠ -k := two_mul_nat_add_two_ne_neg_nat ℓ
  have hC := coulombC_pos ℓ η
  have hM := continuous_kummerM (a := a) hb
  have hM1 := continuous_kummerM (a := a + 1) (b := b + 1) (by
    intro k hk; apply hb (k + 1); push_cast; linear_combination hk)
  constructor
  · set g : ℝ → ℂ := fun ρ => exp (-I * ρ) * kummerM a b (2 * I * ρ)
    have hg : Continuous g := by fun_prop
    have hg0 : g 0 = 1 := by simp [g]
    have ht : Tendsto (fun ρ => (g ρ).re) (𝓝[>] 0) (𝓝 1) := by
      have := ((Complex.continuous_re.comp hg).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      have hv : (Complex.re ∘ g) 0 = 1 := by rw [Function.comp_apply, hg0, one_re]
      rw [hv] at this
      exact this
    refine isEquivalent_of_tendsto_one (ht.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hu : coulombF ℓ η ρ = coulombC ℓ η * ρ ^ (ℓ + 1) * (g ρ).re := by
      have h := ofReal_coulombF ℓ η ρ
      rw [coulombWave] at h
      have h2 := congrArg Complex.re h
      rw [Complex.ofReal_re] at h2
      rw [h2, show (coulombC ℓ η : ℂ) * ((ρ : ℂ) ^ (ℓ + 1) * exp (-I * ρ) *
          kummerM (↑ℓ + 1 - I * ↑η) (2 * ↑ℓ + 2) (2 * I * ↑ρ)) =
          ((coulombC ℓ η * ρ ^ (ℓ + 1) : ℝ) : ℂ) * g ρ by simp [g, a, b]; ring, re_ofReal_mul]
    rw [Pi.div_apply, hu]
    have : coulombC ℓ η * ρ ^ (ℓ + 1) ≠ 0 := by positivity
    field_simp
  · set h : ℝ → ℂ := fun ρ => exp (-I * ρ) * (((ℓ + 1 : ℕ) : ℂ) * kummerM a b (2 * I * ρ) -
        I * ρ * kummerM a b (2 * I * ρ) + 2 * I * (a / b) * ρ * kummerM (a + 1) (b + 1) (2 * I * ρ))
    have hh : Continuous h := by fun_prop
    have hh0 : h 0 = ((ℓ + 1 : ℕ) : ℂ) := by simp [h]
    have hl : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
    have ht : Tendsto (fun ρ => (h ρ).re / (ℓ + 1)) (𝓝[>] 0) (𝓝 1) := by
      have := (((Complex.continuous_re.comp hh).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).div_const ((ℓ : ℝ) + 1)
      have hv : (Complex.re ∘ h) 0 / ((ℓ : ℝ) + 1) = 1 := by
        rw [Function.comp_apply, hh0, natCast_re]; push_cast; exact div_self hl
      rw [hv] at this
      exact this
    refine isEquivalent_of_tendsto_one (ht.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hu : deriv (coulombF ℓ η) ρ = coulombC ℓ η * ρ ^ ℓ * (h ρ).re := by
      rw [deriv_coulombF_eq_re, show (coulombC ℓ η : ℂ) * coulombWaveDeriv ℓ η ρ =
          ((coulombC ℓ η * ρ ^ ℓ : ℝ) : ℂ) * h ρ by
            simp only [coulombWaveDeriv, h, a, b]; push_cast; ring, re_ofReal_mul]
    rw [Pi.div_apply, hu]
    have : coulombC ℓ η * ρ ^ ℓ ≠ 0 := by positivity
    field_simp

/-- The leading term of `H^+_ℓ` at `ρ → 0+`, from `U(a,b,z) ∼ Γ(b-1)/Γ(a) z^{1-b}`:
it is `e^{iρ} ρ^{-ℓ}/((2ℓ+1) C_ℓ(η))`. -/
private lemma coulombHPlus_leading_term_eq (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombAPlus ℓ η * (ρ : ℂ) ^ (ℓ + 1) * exp (I * ρ) *
      (Gamma ((2 * ℓ + 2 : ℂ) - 1) / Gamma ((ℓ : ℂ) + 1 + I * η) *
        (-2 * I * ρ : ℂ) ^ (1 - (2 * ℓ + 2 : ℂ))) =
      exp (I * ρ) * (((ρ ^ ℓ)⁻¹ / ((2 * ℓ + 1) * coulombC ℓ η) : ℝ) : ℂ) := by
  have hz : (-2 * I * ρ : ℂ) ≠ 0 := by simp [hρ.ne', I_ne_zero]
  have hG := Gamma_nat_add_one_add_I_mul_ne_zero ℓ η
  have hGn : (‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hG).ne'
  have hpolar := norm_mul_exp_arg_mul_I (Gamma ((ℓ : ℂ) + 1 + I * η))
  rw [show (1 - (2 * ℓ + 2 : ℂ)) = -((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg,
    cpow_natCast, show (2 * ℓ + 2 : ℂ) - 1 = ((2 * ℓ : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, ← hpolar, coulombAPlus, coulombC]
  have hp : (-2 * I * (ρ : ℂ)) ^ (2 * ℓ + 1) =
      (-2 * I) * ((-1) ^ ℓ * (2 ^ ℓ * 2 ^ ℓ)) * ((ρ : ℂ) ^ (ℓ + 1) * (ρ : ℂ) ^ ℓ) := by
    rw [mul_pow, show (ρ : ℂ) ^ (ℓ + 1) * (ρ : ℂ) ^ ℓ = (ρ : ℂ) ^ (2 * ℓ + 1) by
      rw [← pow_add]; congr 1; ring, pow_succ, pow_mul, show (-2 * I : ℂ) ^ 2 = -4 by
      ring_nf; rw [I_sq]; ring, show (-4 : ℂ) = -1 * (2 * 2) by norm_num, mul_pow, mul_pow]
    ring
  rw [hp, coulombSigma]
  have hm : ((-1 : ℂ)) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : (Real.exp (π * η / 2) : ℂ) * (Real.exp (-π * η / 2) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, show π * η / 2 + -π * η / 2 = 0 by ring, Real.exp_zero,
      ofReal_one]
  have hf : ((2 * ℓ + 1)! : ℂ) = (2 * ℓ + 1) * (2 * ℓ)! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hE : exp ((arg (Gamma ((ℓ : ℂ) + 1 + I * η)) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hl : (2 * (ℓ : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < 2 * ℓ + 1 := by positivity
    exact_mod_cast this.ne'
  have he' : (Real.exp (-π * η / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  push_cast
  rw [hf]
  field_simp
  have hl2 : (ℓ : ℂ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact hl
  rw [mul_div_cancel_right₀ _ hl2]
  rw [show ∀ A B C D : ℂ, A * B * C * D = (A * D) * (B * C) from fun _ _ _ _ => by ring,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ring

/-- `ρ ↦ -2iρ` maps `0+` into the punctured neighbourhood of `0`. -/
private lemma tendsto_neg_two_I_mul_nhdsGT_zero :
    Tendsto (fun ρ : ℝ => (-2 * I * ρ : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Continuous (fun ρ : ℝ => (-2 * I * ρ : ℂ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have : (0 : ℝ) < ρ := hρ
    simp [this.ne', I_ne_zero]

/-- The remainder `U(a,b,z) - Γ(b-1)/Γ(a) z^{1-b}` at `z = -2iρ`, times the prefactor. -/
private lemma coulombHPlus_remainder_isLittleO (ℓ : ℕ) (η : ℝ) :
    (fun ρ : ℝ => coulombAPlus ℓ η * (ρ : ℂ) ^ (ℓ + 1) * exp (I * ρ) *
      (kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ) -
        Gamma ((2 * ℓ + 2 : ℂ) - 1) / Gamma ((ℓ : ℂ) + 1 + I * η) *
          (-2 * I * ρ : ℂ) ^ (1 - (2 * ℓ + 2 : ℂ))))
      =o[𝓝[>] 0] (fun ρ : ℝ => (ρ ^ ℓ)⁻¹) := by
  have hpre : (fun ρ : ℝ => coulombAPlus ℓ η * (ρ : ℂ) ^ (ℓ + 1) * exp (I * ρ))
      =O[𝓝[>] 0] (fun ρ : ℝ => (ρ : ℂ) ^ (ℓ + 1)) := by
    refine IsBigO.of_bound ‖coulombAPlus ℓ η‖ (Eventually.of_forall fun ρ => ?_)
    rw [norm_mul, norm_mul, mul_comm (I : ℂ), norm_exp_ofReal_mul_I, mul_one]
  have hρ0 : (fun ρ : ℝ => ρ) =o[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h := (isBigO_kummerU_at_zero_b_two ((0 : ℕ) + 1 + I * η)).comp_tendsto
      tendsto_neg_two_I_mul_nhdsGT_zero
    have hlog : (fun ρ : ℝ => (ρ : ℂ) * log (-2 * I * ρ : ℂ)) =o[𝓝[>] 0]
        (fun _ : ℝ => (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have hc : Continuous (fun ρ : ℝ => (((2 * ρ) * Real.log (2 * ρ) / 2 : ℝ) : ℂ) -
          π / 2 * I * ρ) := by
        have : Continuous fun ρ : ℝ => (2 * ρ) * Real.log (2 * ρ) :=
          Real.continuous_mul_log.comp (by fun_prop : Continuous fun ρ : ℝ => 2 * ρ)
        fun_prop
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [mul_zero, Real.log_zero, zero_div, ofReal_zero, sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ' : (0 : ℝ) < ρ := hρ
      rw [log_neg_two_I_mul hρ']
      push_cast
      ring
    refine IsBigO.trans_isLittleO (g := fun ρ : ℝ => (ρ : ℂ) ^ (0 + 1) *
        log (-2 * I * ρ : ℂ)) ?_ ?_
    · refine (hpre.mul h).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < ρ from hρ).ne'
      simp only [Function.comp_apply, Nat.cast_zero, mul_zero, zero_add]
      rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.Gamma_one, show (1 : ℂ) - 2 = -1 by norm_num,
        cpow_neg_one]
    · simpa using hlog
  · have hb : 2 ≤ (2 * (ℓ : ℂ) + 2).re := by simp
    have hb2 : (2 * (ℓ : ℂ) + 2) ≠ 2 := by
      intro h; have := congrArg Complex.re h; simp at this; omega
    have h := (isBigO_kummerU_at_zero_re_ge_two ((ℓ : ℂ) + 1 + I * η) _ hb hb2).comp_tendsto
      tendsto_neg_two_I_mul_nhdsGT_zero
    have hz : ((fun z : ℂ => z ^ (2 - (2 * (ℓ : ℂ) + 2).re : ℂ)) ∘ fun ρ : ℝ => (-2 * I * ρ : ℂ))
        =O[𝓝[>] 0] (fun ρ : ℝ => ((ρ : ℂ) ^ (2 * ℓ))⁻¹) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ' : (0 : ℝ) < ρ := hρ
      simp only [Function.comp_apply]
      rw [show (2 - (2 * (ℓ : ℂ) + 2).re : ℂ) = -((2 * ℓ : ℕ) : ℂ) by simp, cpow_neg,
        cpow_natCast, norm_inv, norm_inv, norm_pow, norm_pow, one_mul]
      have h1 : ‖(-2 * I * ρ : ℂ)‖ = 2 * ρ := by
        simp [abs_of_pos hρ']
      have h2 : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρ']
      rw [h1, h2]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hρ'.le (by linarith) _
    have hO := hpre.mul (h.trans hz)
    have hC0 : (fun ρ : ℝ => (ρ : ℂ)) =o[𝓝[>] 0] (fun _ : ℝ => (1 : ℂ)) := by
      rw [isLittleO_one_iff]
      exact ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).trans
        (by simp)
    have hw : (fun ρ : ℝ => ((ρ : ℂ) ^ ℓ)⁻¹) =O[𝓝[>] 0] (fun ρ : ℝ => (ρ ^ ℓ)⁻¹) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun ρ => by simp)
    have hl0 := hC0.mul_isBigO (isBigO_refl (fun ρ : ℝ => ((ρ : ℂ) ^ ℓ)⁻¹) (𝓝[>] (0 : ℝ)))
    simp only [one_mul] at hl0
    have hl := hl0.trans_isBigO hw
    refine (hO.trans_isLittleO ?_)
    refine IsBigO.trans_isLittleO ?_ hl
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < ρ from hρ).ne'
    rw [one_mul]
    apply le_of_eq
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    field_simp
    ring

/-- `ρ^{-m} = o(ρ^{-(m+j)})` as `ρ → 0+`, `j ≥ 1`. -/
private lemma inv_pow_isLittleO_inv_pow_add (m j : ℕ) (hj : 1 ≤ j) :
    (fun ρ : ℝ => (ρ ^ m)⁻¹) =o[𝓝[>] 0] (fun ρ : ℝ => (ρ ^ (m + j))⁻¹) := by
  have h1 : (fun ρ : ℝ => ρ ^ j) =o[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have := ((continuous_pow j).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [zero_pow (by omega : j ≠ 0)] using this
  have := h1.mul_isBigO (isBigO_refl (fun ρ : ℝ => (ρ ^ (m + j))⁻¹) (𝓝[>] (0 : ℝ)))
  simp only [one_mul] at this
  refine this.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have : ρ ≠ 0 := (show (0 : ℝ) < ρ from hρ).ne'
  rw [pow_add]; field_simp

/-- DLMF 33.5.2 for `G_ℓ` itself. -/
private lemma coulombG_isEquivalent_nhdsGT_zero (ℓ : ℕ) (η : ℝ) :
    coulombG ℓ η ~[𝓝[>] 0] (fun ρ => (ρ ^ ℓ)⁻¹ / ((2 * ℓ + 1) * coulombC ℓ η)) := by
  set v : ℝ → ℝ := fun ρ => (ρ ^ ℓ)⁻¹ / ((2 * ℓ + 1) * coulombC ℓ η) with hv
  have hC := coulombC_pos ℓ η
  have hk : 0 < (2 * (ℓ : ℝ) + 1) * coulombC ℓ η := by positivity
  have hvO : (fun ρ : ℝ => (ρ ^ ℓ)⁻¹) =O[𝓝[>] 0] v := by
    refine IsBigO.of_bound ((2 * ℓ + 1) * coulombC ℓ η) (Eventually.of_forall fun ρ => ?_)
    simp only [hv, norm_div, Real.norm_eq_abs, abs_of_pos hk]
    rw [mul_div_cancel₀ _ hk.ne']
  have hrem := ((coulombHPlus_remainder_isLittleO ℓ η).trans_isBigO hvO)
  set r : ℝ → ℂ := fun ρ => coulombAPlus ℓ η * (ρ : ℂ) ^ (ℓ + 1) * exp (I * ρ) *
      (kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ) -
        Gamma ((2 * ℓ + 2 : ℂ) - 1) / Gamma ((ℓ : ℂ) + 1 + I * η) *
          (-2 * I * ρ : ℂ) ^ (1 - (2 * ℓ + 2 : ℂ))) with hr
  have h1 : (fun ρ => (r ρ).re) =o[𝓝[>] 0] v :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun ρ => by
      rw [one_mul, Real.norm_eq_abs]; exact abs_re_le_norm _)).trans_isLittleO hrem
  have hcos : (fun ρ : ℝ => Real.cos ρ - 1) =o[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have hc : Continuous (fun ρ : ℝ => Real.cos ρ - 1) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.cos_zero, sub_self] at this
    exact this
  have h2 := hcos.mul_isBigO (isBigO_refl v (𝓝[>] (0 : ℝ)))
  simp only [one_mul] at h2
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : (0 : ℝ) < ρ := hρ
  have hH := coulombHPlus_eq ℓ η hρ'
  have hL := coulombHPlus_leading_term_eq ℓ η hρ'
  have : coulombHPlus ℓ η ρ = r ρ + exp (I * ρ) * (v ρ : ℂ) := by
    rw [hH, hr, hv]; simp only; rw [← hL]; ring
  simp only [Pi.sub_apply]
  rw [coulombG, this, add_re, mul_comm (exp _), re_ofReal_mul, mul_comm I, exp_ofReal_mul_I_re]
  ring

/-- **DLMF 33.5.2**: `G_ℓ(η,ρ) ∼ ρ^{-ℓ}/((2ℓ+1) C_ℓ(η))` (`ℓ ≥ 0`) and
`G_ℓ'(η,ρ) ∼ -ℓ ρ^{-ℓ-1}/((2ℓ+1) C_ℓ(η))` (`ℓ ≥ 1`) as `ρ → 0+`. -/
@[dlmf 33.5.E2]
theorem coulombG_isEquivalent_zero (ℓ : ℕ) (η : ℝ) :
    coulombG ℓ η ~[𝓝[>] 0] (fun ρ => (ρ ^ ℓ)⁻¹ / ((2 * ℓ + 1) * coulombC ℓ η)) ∧
      (1 ≤ ℓ → deriv (coulombG ℓ η) ~[𝓝[>] 0]
        (fun ρ => -(ℓ * (ρ ^ (ℓ + 1))⁻¹) / ((2 * ℓ + 1) * coulombC ℓ η))) := by
  refine ⟨coulombG_isEquivalent_nhdsGT_zero ℓ η, fun hℓ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hGl := coulombG_isEquivalent_nhdsGT_zero (m + 1) η
  have hGm := coulombG_isEquivalent_nhdsGT_zero m η
  have hl : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  -- `S_ℓ ∼ ℓ/ρ`
  have hS : (fun ρ => recurrenceS (m + 1) η ρ) ~[𝓝[>] 0]
      (fun ρ : ℝ => ((m + 1 : ℕ) : ℝ) / ρ) := by
    have h0 : (fun _ : ℝ => η / ((m + 1 : ℕ) : ℝ)) =o[𝓝[>] 0]
        (fun ρ : ℝ => ((m + 1 : ℕ) : ℝ) / ρ) := by
      have := (inv_pow_isLittleO_inv_pow_add 0 1 le_rfl).const_mul_left (η / ((m + 1 : ℕ) : ℝ))
      refine (this.const_mul_right' (c := ((m + 1 : ℕ) : ℝ)) (isUnit_iff_ne_zero.mpr hl.ne')
        ).congr' (Eventually.of_forall fun ρ => by simp) (Eventually.of_forall fun ρ => ?_)
      simp [div_eq_mul_inv]
    refine (IsEquivalent.refl.add_isLittleO h0).congr_left ?_
    filter_upwards with ρ
    simp [recurrenceS]
  have hprod := (hS.mul hGl).neg
  have hw : (fun ρ : ℝ => recurrenceR (m + 1) η * coulombG m η ρ) =o[𝓝[>] 0]
      (fun ρ => -(((m + 1 : ℕ) : ℝ) * (ρ ^ (m + 1 + 1))⁻¹) /
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) * coulombC (m + 1) η)) := by
    have hC := coulombC_pos (m + 1) η
    have hc : -(((m + 1 : ℕ) : ℝ)) / ((2 * ((m + 1 : ℕ) : ℝ) + 1) * coulombC (m + 1) η) ≠ 0 := by
      apply div_ne_zero (by linarith) (by positivity)
    refine (hGm.isBigO.const_mul_left (recurrenceR (m + 1) η)).trans_isLittleO ?_
    have h1 : (fun ρ : ℝ => (ρ ^ m)⁻¹ / ((2 * m + 1) * coulombC m η)) =o[𝓝[>] 0]
        (fun ρ : ℝ => (ρ ^ (m + 2))⁻¹) :=
      (inv_pow_isLittleO_inv_pow_add m 2 (by norm_num)).const_mul_left
        ((2 * m + 1) * coulombC m η)⁻¹ |>.congr_left (fun ρ => by ring)
    refine (h1.const_mul_right' (c := -(((m + 1 : ℕ) : ℝ)) /
      ((2 * ((m + 1 : ℕ) : ℝ) + 1) * coulombC (m + 1) η)) (isUnit_iff_ne_zero.mpr hc)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun ρ => ?_)
    simp only
    ring
  have hprod' := hprod.congr_right (w := fun ρ => -(((m + 1 : ℕ) : ℝ) * (ρ ^ (m + 1 + 1))⁻¹) /
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) * coulombC (m + 1) η)) (by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with ρ hρ
    have hρ' : ρ ≠ 0 := (show (0 : ℝ) < ρ from hρ).ne'
    have hC := coulombC_pos (m + 1) η
    have hk : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    show -((((m + 1 : ℕ) : ℝ)) / ρ * ((ρ ^ (m + 1))⁻¹ /
      ((2 * ((m + 1 : ℕ) : ℝ) + 1) * coulombC (m + 1) η))) = _
    field_simp
    ring)
  refine (hprod'.add_isLittleO hw).congr_left ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [deriv_coulombG_lower m η (show (0 : ℝ) < ρ from hρ)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-! ### §33.5(ii) `η = 0` -/

/-- **DLMF 33.5.6**: `C_ℓ(0) = 2^ℓ ℓ!/(2ℓ+1)! = 1/(2ℓ+1)!!`. -/
@[dlmf 33.5.E6]
theorem coulombC_zero (ℓ : ℕ) :
    coulombC ℓ 0 = 2 ^ ℓ * ℓ ! / (2 * ℓ + 1)! ∧ coulombC ℓ 0 = 1 / ((2 * ℓ + 1)‼ : ℝ) := by
  have h1 : coulombC ℓ 0 = 2 ^ ℓ * ℓ ! / (2 * ℓ + 1)! := by
    rw [coulombC]
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one, Complex.ofReal_zero,
      add_zero]
    rw [show ((ℓ : ℂ) + 1) = ((ℓ : ℕ) : ℂ) + 1 from rfl, Complex.Gamma_nat_eq_factorial,
      Complex.norm_natCast]
  refine ⟨h1, ?_⟩
  rw [h1, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  have h0 : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (ℓ ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp

/-- **DLMF 33.5.3, regular function**: `F_ℓ(0,ρ) = ρ j_ℓ(ρ)`. -/
@[dlmf 33.5.E3]
theorem coulombF_zero_eq_sphericalJ (ℓ : ℕ) (ρ : ℝ) :
    (coulombF ℓ 0 ρ : ℂ) = ρ * DLMF.Bessel.sphericalJ ℓ ρ := by
  set ν : ℂ := (ℓ : ℂ) + 1 / 2
  have hν : ∀ k : ℕ, ν + 1 ≠ -k := fun k h => by
    have := congrArg Complex.re h; simp [ν] at this
    linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2ν : ∀ k : ℕ, 2 * ν + 1 ≠ -k := fun k h => by
    have := congrArg Complex.re h; simp [ν] at this
    linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hK := kummerM_eq_exp_mul_regularized0F1 hν h2ν (2 * I * ρ)
  rw [show ν + 1 / 2 = (ℓ : ℂ) + 1 - I * ((0 : ℝ) : ℂ) by simp [ν]; ring,
    show 2 * ν + 1 = 2 * (ℓ : ℂ) + 2 by simp [ν]; ring,
    show (2 * I * (ρ : ℂ)) ^ 2 / 16 = -(ρ : ℂ) ^ 2 / 4 by ring_nf; rw [I_sq]; ring,
    show ν + 1 = (ℓ : ℂ) + 3 / 2 by simp [ν]; ring] at hK
  have hG : Gamma ((ℓ : ℂ) + 3 / 2) = (((2 * (ℓ + 1) - 1 : ℕ)‼ : ℝ) * √π / 2 ^ (ℓ + 1) : ℝ) := by
    rw [← Real.Gamma_nat_add_half, ← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  rw [ofReal_coulombF, coulombWave, hK, (coulombC_zero ℓ).2, DLMF.Bessel.sphericalJ, hG,
    show 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 by omega]
  have he : exp (-I * ρ) * exp (2 * I * ρ / 2) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hd : (((2 * ℓ + 1)‼ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  generalize regularizedHGFun ∅ {(ℓ : ℂ) + 3 / 2} (-(ρ : ℂ) ^ 2 / 4) = R
  generalize exp (-I * ρ) = E1 at he ⊢
  generalize exp (2 * I * ρ / 2) = E2 at he ⊢
  push_cast
  field_simp
  linear_combination ((ρ : ℂ) ^ (ℓ + 1) * R) * he

/-- `θ_ℓ(0,ρ) = ρ - ℓπ/2`. -/
private lemma coulombTheta_eta_zero (ℓ : ℕ) (ρ : ℝ) : coulombTheta ℓ 0 ρ = ρ - ℓ * π / 2 := by
  have : coulombSigma ℓ 0 = 0 := by
    rw [coulombSigma]
    simp only [ofReal_zero, mul_zero, add_zero]
    rw [show (ℓ : ℂ) + 1 = ((ℓ : ℕ) : ℂ) + 1 from rfl, Complex.Gamma_nat_eq_factorial]
    rw [← ofReal_natCast, arg_ofReal_of_nonneg (by positivity)]
  rw [coulombTheta, this]; ring

/-- `√(2ρ) π/(2√π) = √(πρ/2)`. -/
private lemma sqrt_two_mul_mul_pi_div_eq_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt (2 * ρ) * π / (2 * Real.sqrt π) = Real.sqrt (π * ρ / 2) := by
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : Real.sqrt (π * ρ / 2) * Real.sqrt 2 = Real.sqrt π * Real.sqrt ρ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  have h3 : Real.sqrt (2 * ρ) = Real.sqrt 2 * Real.sqrt ρ := Real.sqrt_mul (by norm_num) _
  have h4 := Real.sq_sqrt Real.pi_pos.le
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h6 : 0 < Real.sqrt 2 := by positivity
  rw [h3]
  field_simp
  apply mul_left_cancel₀ h6.ne'
  linear_combination Real.sqrt ρ * π * h5 - 2 * Real.sqrt ρ * h4 - 2 * Real.sqrt π * h2

/-- `H^+_ℓ(0,ρ) = (πρ/2)^{1/2} (i J_{ℓ+1/2}(ρ) - Y_{ℓ+1/2}(ρ))`, `ρ > 0`, via DLMF 13.6.10
and 10.27.8. -/
private lemma coulombHPlus_eta_zero_eq_bessel (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ 0 ρ = Real.sqrt (π * ρ / 2) *
      (I * Complex.besselJ (ℓ + 1 / 2) ρ - besselY (ℓ + 1 / 2) ρ) := by
  set ν : ℂ := (ℓ : ℂ) + 1 / 2
  have hz : (-I * ρ : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp [hρ.ne']
  have hU := kummerU_besselK ν (-I * ρ) hz
  have hH := hankelH1_eq_besselK ν (z := (ρ : ℂ)) (by simp [hρ]) (by
    rw [arg_ofReal_of_nonneg hρ.le]; linarith [Real.pi_pos])
  have hw : (-2 * I * ρ : ℂ) ≠ 0 := by simp [hρ.ne', I_ne_zero]
  rw [coulombHPlus, coulombTheta_eta_zero]
  simp only [ofReal_zero, mul_zero, add_zero]
  rw [show (ℓ : ℂ) + 1 = ν + 1 / 2 by simp [ν]; ring, show 2 * (ℓ : ℂ) + 2 = 2 * ν + 1 by
    simp [ν]; ring, show (-2 * I * ρ : ℂ) = 2 * (-I * ρ) by ring, hU]
  have hw2 : (2 * (-I * ρ) : ℂ) ≠ 0 := by
    rw [← show (-2 * I * ρ : ℂ) = 2 * (-I * ρ) by ring]; exact hw
  have hpow : (2 * (-I * ρ) : ℂ) ^ (ν + 1 / 2) * (2 * (-I * ρ) : ℂ) ^ (-ν) =
      (Real.sqrt (2 * ρ) : ℂ) * exp (-(π / 4) * I) := by
    rw [← cpow_add _ _ hw2, show ν + 1 / 2 + -ν = (1 / 2 : ℂ) by ring,
      show (2 * (-I * ρ) : ℂ) = ((2 * ρ : ℝ) : ℂ) * (-I) by push_cast; ring,
      ofReal_mul_cpow' (by positivity) (neg_ne_zero.mpr I_ne_zero),
      cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I,
      Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hK : besselK ν (-I * ρ) = π * I / 2 * exp (I * ν * π / 2) *
      (Complex.besselJ ν ρ + I * besselY ν ρ) := by
    rw [← hankelH1, hH]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have he : exp (I * ν * π / 2) * exp (-(I * ν * π / 2)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    field_simp
    simp only [show -(I * (ρ : ℂ)) = -I * ρ by ring]
    have he2 : exp (I * π * ν / 2) * exp (-(I * π * ν / 2)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    linear_combination (-(besselK ν (-I * ρ))) * he2
  have hE : exp (I * ((ρ - ℓ * π / 2 : ℝ) : ℂ)) * exp (-(π / 4) * I) * exp (-I * ρ) *
      exp (I * ν * π / 2) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    simp only [ν]; push_cast; ring_nf; exact Complex.exp_zero
  have hS : ((Real.sqrt (2 * ρ) : ℝ) : ℂ) * π / (2 * (Real.sqrt π : ℂ)) =
      (Real.sqrt (π * ρ / 2) : ℂ) := by
    rw [← sqrt_two_mul_mul_pi_div_eq_sqrt hρ]; push_cast; ring
  have hsπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc exp (I * ((ρ - ℓ * π / 2 : ℝ) : ℂ)) * (2 * (-I * ρ) : ℂ) ^ (ν + 1 / 2) *
        (1 / (Real.sqrt π : ℂ) * exp (-I * ρ) * (2 * (-I * ρ) : ℂ) ^ (-ν) * besselK ν (-I * ρ))
      = exp (I * ((ρ - ℓ * π / 2 : ℝ) : ℂ)) * ((2 * (-I * ρ) : ℂ) ^ (ν + 1 / 2) *
          (2 * (-I * ρ) : ℂ) ^ (-ν)) * (1 / (Real.sqrt π : ℂ) * exp (-I * ρ) *
            besselK ν (-I * ρ)) := by ring
    _ = (exp (I * ((ρ - ℓ * π / 2 : ℝ) : ℂ)) * exp (-(π / 4) * I) * exp (-I * ρ) *
          exp (I * ν * π / 2)) * (((Real.sqrt (2 * ρ) : ℝ) : ℂ) * π / (2 * (Real.sqrt π : ℂ))) *
          (I * (Complex.besselJ ν ρ + I * besselY ν ρ)) := by
        rw [hpow, hK]; field_simp
    _ = _ := by
        rw [hE, hS, one_mul]
        ring_nf; rw [I_sq]; ring

/-- `F_ℓ(0,ρ) = (πρ/2)^{1/2} J_{ℓ+1/2}(ρ)`, `ρ > 0`. -/
private lemma coulombF_eta_zero_eq_besselJ (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (coulombF ℓ 0 ρ : ℂ) = Real.sqrt (π * ρ / 2) * Complex.besselJ (ℓ + 1 / 2) ρ := by
  rw [coulombF_zero_eq_sphericalJ, DLMF.Bessel.sphericalJ, DLMF.Bessel.besselJ_eq_regularized]
  have hρ2 : (0 : ℝ) < ρ / 2 := by positivity
  have hc : ((ρ : ℂ) / 2) ^ ((ℓ : ℂ) + 1 / 2) =
      ((ρ : ℂ) / 2) ^ ℓ * (Real.sqrt (ρ / 2) : ℂ) := by
    rw [cpow_add _ _ (by simp [hρ.ne']), cpow_natCast, Real.sqrt_eq_rpow,
      ofReal_cpow hρ2.le]
    push_cast; ring_nf
  rw [hc, show (ℓ : ℂ) + 1 / 2 + 1 = (ℓ : ℂ) + 3 / 2 by ring,
    show -((ρ : ℂ) ^ 2 / 4) = -(ρ : ℂ) ^ 2 / 4 by ring]
  have h1 : Real.sqrt (π * ρ / 2) * Real.sqrt (ρ / 2) = Real.sqrt π * (ρ / 2) := by
    rw [← Real.sqrt_mul (by positivity), show π * ρ / 2 * (ρ / 2) = π * (ρ / 2) ^ 2 by ring,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hρ2.le]
  have h1' : (Real.sqrt (π * ρ / 2) : ℂ) * (Real.sqrt (ρ / 2) : ℂ) =
      (Real.sqrt π : ℂ) * ((ρ : ℂ) / 2) := by exact_mod_cast h1
  generalize regularizedHGFun ∅ {(ℓ : ℂ) + 3 / 2} (-(ρ : ℂ) ^ 2 / 4) = R
  rw [show ∀ A B C D : ℂ, A * (B * C * D) = (A * C) * (B * D) from fun _ _ _ _ => by ring, h1',
    div_pow]
  field_simp
  ring

/-- **DLMF 33.5.3, irregular function**: `G_ℓ(0,ρ) = -ρ y_ℓ(ρ)` with
`y_ℓ(ρ) = (π/(2ρ))^{1/2} Y_{ℓ+1/2}(ρ)` (DLMF 10.47.3), `ρ > 0`. -/
@[dlmf 33.5.E3]
theorem coulombG_zero_eq_sphericalY (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (coulombG ℓ 0 ρ : ℂ) = -(ρ * (Real.sqrt (π / (2 * ρ)) * besselY (ℓ + 1 / 2) ρ)) := by
  have h := (coulombH_eq_G_add_I_mul_F ℓ 0 hρ).1
  rw [coulombHPlus_eta_zero_eq_bessel ℓ hρ, coulombF_eta_zero_eq_besselJ ℓ hρ] at h
  have hs : ρ * Real.sqrt (π / (2 * ρ)) = Real.sqrt (π * ρ / 2) := by
    rw [show Real.sqrt (π * ρ / 2) = Real.sqrt (ρ ^ 2 * (π / (2 * ρ))) by
      congr 1; field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le]
  have hs' : (ρ : ℂ) * (Real.sqrt (π / (2 * ρ)) : ℂ) = (Real.sqrt (π * ρ / 2) : ℂ) := by
    exact_mod_cast hs
  linear_combination -h + besselY (ℓ + 1 / 2) ρ * hs'

/-- **DLMF 33.5.4**: `F_ℓ(0,ρ) = (πρ/2)^{1/2} J_{ℓ+1/2}(ρ)` and
`G_ℓ(0,ρ) = -(πρ/2)^{1/2} Y_{ℓ+1/2}(ρ)`, `ρ > 0`. -/
@[dlmf 33.5.E4]
theorem coulombFG_zero_eq_bessel (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (coulombF ℓ 0 ρ : ℂ) = Real.sqrt (π * ρ / 2) * Complex.besselJ (ℓ + 1 / 2) ρ ∧
      (coulombG ℓ 0 ρ : ℂ) = -(Real.sqrt (π * ρ / 2) * besselY (ℓ + 1 / 2) ρ) := by
  refine ⟨coulombF_eta_zero_eq_besselJ ℓ hρ, ?_⟩
  have h := (coulombH_eq_G_add_I_mul_F ℓ 0 hρ).1
  rw [coulombHPlus_eta_zero_eq_bessel ℓ hρ, coulombF_eta_zero_eq_besselJ ℓ hρ] at h
  linear_combination -h

/-- **DLMF 33.5.5**: `F_0(0,ρ) = sin ρ`, `G_0(0,ρ) = cos ρ`, `H^±_0(0,ρ) = e^{±iρ}`
(`ρ > 0` for `G` and `H^±`). -/
@[dlmf 33.5.E5]
theorem coulomb_zero_zero (ρ : ℝ) :
    coulombF 0 0 ρ = Real.sin ρ ∧ (0 < ρ → coulombG 0 0 ρ = Real.cos ρ ∧
      coulombHPlus 0 0 ρ = exp (I * ρ) ∧ coulombHMinus 0 0 ρ = exp (-(I * ρ))) := by
  have hC : coulombC 0 0 = 1 := by
    rw [(coulombC_zero 0).2]; simp
  have hF : coulombF 0 0 ρ = Real.sin ρ := by
    rcases eq_or_ne ρ 0 with rfl | hρ
    · simp [coulombF, coulombWave]
    have hρ' : (I * ρ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hρ)
    have h := ofReal_coulombF 0 0 ρ
    rw [hC, coulombWave] at h
    simp only [Nat.cast_zero, zero_add, Complex.ofReal_zero, mul_zero, sub_zero,
      pow_one, Complex.ofReal_one, one_mul] at h
    rw [show (2 : ℂ) * I * ρ = 2 * (I * ρ) by ring, kummerM_one_two _ hρ',
      mul_comm I (ρ : ℂ), Complex.sinh_mul_I, ← Complex.ofReal_sin] at h
    have he : exp (-I * ρ) * exp (ρ * I) = 1 := by
      rw [← Complex.exp_add, show -I * (ρ : ℂ) + ρ * I = 0 by ring, Complex.exp_zero]
    have hρ'' : (ρ : ℂ) * I ≠ 0 := by rwa [mul_comm]
    have : (coulombF 0 0 ρ : ℂ) = Real.sin ρ := by
      calc (coulombF 0 0 ρ : ℂ)
          = (exp (-I * ρ) * exp (ρ * I)) * ((Real.sin ρ : ℂ) * (ρ * I)) / (ρ * I) := by
            rw [h]; ring
        _ = Real.sin ρ := by rw [he, one_mul, mul_div_cancel_right₀ _ hρ'']
    exact_mod_cast this
  refine ⟨hF, fun hρ => ?_⟩
  have hz : (-2 * I * ρ : ℂ) ∈ slitPlane := neg_two_I_mul_mem_slitPlane hρ
  have hz0 := slitPlane_ne_zero hz
  have hθ : coulombTheta 0 0 ρ = ρ := by
    simp [coulombTheta, coulombSigma]
  have hP : coulombHPlus 0 0 ρ = exp (I * ρ) := by
    rw [coulombHPlus, hθ]
    simp only [Nat.cast_zero, zero_add, Complex.ofReal_zero, mul_zero, add_zero, cpow_one]
    have hU := kummerU_shift_one 1 hz
    rw [show (1 : ℂ) + 1 = 2 by norm_num, cpow_neg_one] at hU
    rw [hU, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
  have hM : coulombHMinus 0 0 ρ = exp (-(I * ρ)) := by
    rw [coulombHMinus_eq_conj 0 0 hρ, hP, ← Complex.exp_conj]
    simp
  refine ⟨?_, hP, hM⟩
  rw [coulombG, hP, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  ring

end DLMF.Coulomb
