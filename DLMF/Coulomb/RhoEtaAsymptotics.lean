/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import DLMF.Coulomb.ExpansionCoefficients
public import DLMF.Airy.Basic.Definitions
import DLMF.Coulomb.RhoEtaProperties
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.HankelAsymptotics
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.Confluent.BasicProperties.IntegerParametersAndLimits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import DLMF.Bessel.WeberSeries
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Coulomb.Basic.Properties
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.Elementary
public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.SecondKind
/-!
# Coulomb functions: asymptotic expansions for large `ρ` and large `η`

This file proves the amplitude–phase form of the large-`ρ` expansions (DLMF §33.11) and the
transition-region and turning-point expansions for large `η` (DLMF §33.12).

## Main results

* `coulombFG_eq_largeRho`, `deriv_coulombFG_eq_largeRho`, `coulombH_eq_largeRho`: `F_ℓ`, `G_ℓ`,
  their derivatives and `H^±_ℓ` in terms of the amplitudes `f, g, f̂, ĝ` and the phase `θ_ℓ`
  (DLMF 33.11.2–33.11.4).
* `largeRhoFG_isBigO`, `largeRhoFGHat_isBigO`: the expansions of the amplitudes as `ρ → ∞`
  (DLMF 33.11.5–33.11.6).
* `largeRho_wronskian`: the amplitude Wronskian `f ĝ - f̂ g = 1` (DLMF 33.11.7, corrected).
* `largeRhoTerm_spec`: the recurrence for the terms (DLMF 33.11.8–33.11.9).
* `coulomb_zero_transition`, `coulomb_zero_deriv_transition`: the transition-region expansions
  of `F_0`, `G_0` and their derivatives (DLMF 33.12.2, and 33.12.3 corrected).
* `coulomb_zero_turningPoint`, `coulomb_zero_deriv_turningPoint`: the values at the turning
  point `ρ = 2η` (DLMF 33.12.6–33.12.7).
* `coulomb_scaled_equation`: the scaled Coulomb equation (DLMF 33.12.8).
* `tendsto_Gamma_mul_kummerU_nat`: the confluent limit of `Γ(a-n) U(a, n+1, z)` as `|a| → ∞`,
  `az → w` (DLMF 13.2.9 termwise); `tricomi_limit_eq_besselK` identifies it with `K_{2ℓ+1}`.
* `coulombG_isEquivalent_eta_atTop`, `coulombG_zero_deriv_isEquivalent_eta_atTop`,
  `tendsto_coulombG_eta_atBot`: the `G` halves of DLMF 33.10.3, 33.10.5 and 33.10.7, assembled
  in `DLMF.Coulomb.RhoEtaLimits`.

## Implementation notes

The expansion 33.11.1 of `H^±_ℓ` is `hasAsymptoticExpansion_coulombHPlus` and
`hasAsymptoticExpansion_coulombHMinus` in `DLMF.Coulomb.HankelAsymptotics`; this file gives
the equivalent amplitude–phase form. The expansions 33.11.5–33.11.6 are stated in Poincaré form:
the remainder after the terms `k ≤ K` is `O(ρ^{-K-1})`. The transition-region expansions
33.12.2–33.12.3 are uniform for bounded `x = (2η-ρ)/(2η)^{1/3}`; three terms are given, so the
remainder is `O(μ^{-4})`. At the turning point the remainder is `o` of the last printed term.

Two formulas are DLMF errata:

* DLMF 33.11.7 prints `g f̂ - f ĝ = 1`. With `f, g, f̂, ĝ` defined by 33.11.2–33.11.3 one has
  `f ĝ - g f̂ = G_ℓ F_ℓ' - G_ℓ' F_ℓ = 1` (the Wronskian 33.2.12); the printed sign is wrong.
  Already the leading terms show it: `f_0 ĝ_0 - g_0 f̂_0 = 1 - η/ρ → 1`. mpmath at `ℓ = 2`,
  `η = 0.7`, `ρ = 30` gives `g f̂ - f ĝ = -1.0`.
* DLMF 33.12.3 prints the factor of `Ai'(x)` (`Bi'(x)`) as `(B_1 + A_1')/μ + ⋯` without the
  leading `1`. Differentiating the leading term of 33.12.2 (`dx/dρ = -(2η)^{-1/3}`) gives
  `F_0' ∼ -π^{1/2}(2η)^{-1/6} Ai'(x)`, so the factor is `1 + (B_1 + A_1')/μ + ⋯`. mpmath at
  `η = 20, 80, 320` and `x ∈ {-1.3, 0, 0.8}` confirms the corrected form with remainder
  `O((2η)^{-1/6} μ^{-4})`.
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Airy DLMF.Hypergeometric

/-! ### §33.11 Asymptotic expansions for large `ρ` -/

/-- **DLMF 33.11.2**: `F_ℓ = g cos θ_ℓ + f sin θ_ℓ`, `G_ℓ = f cos θ_ℓ - g sin θ_ℓ`. -/
@[dlmf 33.11.E2]
theorem coulombFG_eq_largeRho (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ = largeRhoG ℓ η ρ * Real.cos (coulombTheta ℓ η ρ) +
        largeRhoF ℓ η ρ * Real.sin (coulombTheta ℓ η ρ) ∧
      coulombG ℓ η ρ = largeRhoF ℓ η ρ * Real.cos (coulombTheta ℓ η ρ) -
        largeRhoG ℓ η ρ * Real.sin (coulombTheta ℓ η ρ) := by
  have h := Real.sin_sq_add_cos_sq (coulombTheta ℓ η ρ)
  simp only [largeRhoF, largeRhoG]
  constructor
  · linear_combination (-coulombF ℓ η ρ) * h
  · linear_combination (-coulombG ℓ η ρ) * h

/-- **DLMF 33.11.3**: `F_ℓ' = ĝ cos θ_ℓ + f̂ sin θ_ℓ`, `G_ℓ' = f̂ cos θ_ℓ - ĝ sin θ_ℓ`. -/
@[dlmf 33.11.E3]
theorem deriv_coulombFG_eq_largeRho (ℓ : ℕ) (η ρ : ℝ) :
    deriv (coulombF ℓ η) ρ = largeRhoGHat ℓ η ρ * Real.cos (coulombTheta ℓ η ρ) +
        largeRhoFHat ℓ η ρ * Real.sin (coulombTheta ℓ η ρ) ∧
      deriv (coulombG ℓ η) ρ = largeRhoFHat ℓ η ρ * Real.cos (coulombTheta ℓ η ρ) -
        largeRhoGHat ℓ η ρ * Real.sin (coulombTheta ℓ η ρ) := by
  have h := Real.sin_sq_add_cos_sq (coulombTheta ℓ η ρ)
  simp only [largeRhoFHat, largeRhoGHat]
  constructor
  · linear_combination (-deriv (coulombF ℓ η) ρ) * h
  · linear_combination (-deriv (coulombG ℓ η) ρ) * h

/-- **DLMF 33.11.4**: `H^±_ℓ = e^{±iθ_ℓ} (f ± i g)`, `ρ > 0`. -/
@[dlmf 33.11.E4]
theorem coulombH_eq_largeRho (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ η ρ = exp (I * coulombTheta ℓ η ρ) * (largeRhoF ℓ η ρ + I * largeRhoG ℓ η ρ) ∧
      coulombHMinus ℓ η ρ =
        exp (-(I * coulombTheta ℓ η ρ)) * (largeRhoF ℓ η ρ - I * largeRhoG ℓ η ρ) := by
  obtain ⟨hF, hG⟩ := coulombFG_eq_largeRho ℓ η ρ
  obtain ⟨hP, hM⟩ := coulombH_eq_G_add_I_mul_F ℓ η hρ
  set θ := coulombTheta ℓ η ρ
  have hE : exp (I * θ) = Real.cos θ + I * Real.sin θ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hE' : exp (-(I * θ)) = Real.cos θ - I * Real.sin θ := by
    rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hP, hM, hE, hE', hF, hG]
  constructor <;> (push_cast; ring_nf; rw [I_sq]; ring)

/-- The terms `f_k + i g_k` are the terms of the expansion 33.11.1 of `e^{-iθ_ℓ} H^+_ℓ`. -/
private lemma largeRhoTerm_fst_add_I_mul_eq (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) :
    ((largeRhoTerm ℓ η ρ k).1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.1 =
      ((ρ : ℂ) ^ k)⁻¹ * (pochhammer (I * η - ℓ) k * pochhammer (I * η + ℓ + 1) k /
          (k ! * (2 * I) ^ k)) := by
  induction k with
  | zero => simp [largeRhoTerm, pochhammer]
  | succ k ih =>
    have hs : ((largeRhoTerm ℓ η ρ (k + 1)).1 : ℂ) + I * (largeRhoTerm ℓ η ρ (k + 1)).2.1 =
        (((2 * k + 1) * η / ((2 * k + 2) * ρ) : ℝ) +
          I * (((ℓ : ℝ) * (ℓ + 1) - k * (k + 1) + η ^ 2) / ((2 * k + 2) * ρ) : ℝ)) *
        (((largeRhoTerm ℓ η ρ k).1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.1) := by
      simp only [largeRhoTerm]
      push_cast
      ring_nf
      rw [I_sq]
      ring
    rw [hs, ih, pochhammer_succ, pochhammer_succ, Nat.factorial_succ]
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk2 : (2 * (k : ℂ) + 2) ≠ 0 := by
      rw [show (2 * (k : ℂ) + 2) = 2 * ((k : ℂ) + 1) by ring]; exact mul_ne_zero two_ne_zero hk
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- **The large-`ρ` expansions of `f` and `g`** (DLMF 33.11.5): `f ∼ ∑ f_k`, `g ∼ ∑ g_k` as
`ρ → ∞`, in Poincaré form: the remainder after the terms `k ≤ K` is `O(ρ^{-K-1})`. -/
@[dlmf 33.11.E5]
theorem largeRhoFG_isBigO (ℓ : ℕ) (η : ℝ) (K : ℕ) :
    (fun ρ => largeRhoF ℓ η ρ - ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).1)
        =O[atTop] (fun ρ : ℝ => (ρ ^ (K + 1))⁻¹) ∧
      (fun ρ => largeRhoG ℓ η ρ - ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).2.1)
        =O[atTop] (fun ρ : ℝ => (ρ ^ (K + 1))⁻¹) := by
  set D : ℝ → ℂ := fun ρ => exp (-I * coulombTheta ℓ η ρ) * coulombHPlus ℓ η ρ -
    ∑ k ∈ Finset.range (K + 1), ((ρ : ℂ) ^ k)⁻¹ •
      (pochhammer (I * η - ℓ) k * pochhammer (I * η + ℓ + 1) k / (k ! * (2 * I) ^ k)) with hD
  have h : D =O[atTop] (fun ρ : ℝ => (ρ ^ (K + 1))⁻¹) := by
    rw [← isBigO_norm_right]
    refine ((hasAsymptoticExpansion_coulombHPlus ℓ η (K + 1)).norm_right).congr_right ?_
    intro ρ; simp
  have hDe : ∀ᶠ ρ in atTop, D ρ =
      ((largeRhoF ℓ η ρ - ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).1 : ℝ) : ℂ) +
      I * ((largeRhoG ℓ η ρ - ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).2.1 : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    rw [hD]
    simp only
    rw [(coulombH_eq_largeRho ℓ η hρ).1, ← mul_assoc, ← Complex.exp_add,
      show -I * (coulombTheta ℓ η ρ : ℂ) + I * coulombTheta ℓ η ρ = 0 by ring, Complex.exp_zero,
      one_mul]
    simp only [smul_eq_mul, ← largeRhoTerm_fst_add_I_mul_eq ℓ η hρ.ne']
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  constructor
  · refine IsBigO.trans ?_ h
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hDe] with ρ hρ
    rw [hρ, one_mul]
    refine le_trans ?_ (abs_re_le_norm _)
    simp
  · refine IsBigO.trans ?_ h
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hDe] with ρ hρ
    rw [hρ, one_mul]
    refine le_trans ?_ (abs_im_le_norm _)
    simp

/-- The ray expansion of `z^a U(a,b,z)` along `z = -2iρ`. -/
private lemma hasAsymptoticExpansion_cpow_mul_kummerU_neg_two_I (a b : ℂ) :
    HasAsymptoticExpansion atTop (fun (k : ℕ) (ρ : ℝ) => ((ρ : ℂ) ^ k)⁻¹)
      (fun k => pochhammer a k * pochhammer (a - b + 1) k / (k ! * (2 * I) ^ k))
      (fun ρ : ℝ => ((ρ : ℂ) * (-2 * I)) ^ a * kummerU a b ((ρ : ℂ) * (-2 * I))) := by
  have h := hasAsymptoticExpansion_ray_cpow_mul_kummerU a b
    (c := -2 * I) (by simp [I_ne_zero]) (δ := 1 / 2) (α := π / 4) (by norm_num)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]) ?_
  · refine h.congr_coeff (fun k => ?_)
    simp only [neg_mul, neg_neg]
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hn : ‖(-2 * I : ℂ)‖ = 2 := by simp
    rw [hn]
    simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im,
      re_ofNat, im_ofNat]
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt] <;> norm_num
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- `f̂_k + iĝ_k = i(f_k + ig_k) - (iη + k)(f_k + ig_k)/ρ`. -/
private lemma largeRhoTerm_hat_add_I_mul_eq (ℓ : ℕ) (η ρ : ℝ) (k : ℕ) :
    ((largeRhoTerm ℓ η ρ k).2.2.1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.2.2 =
      I * (((largeRhoTerm ℓ η ρ k).1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.1) -
        (I * η + k) * (((largeRhoTerm ℓ η ρ k).1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.1) / ρ := by
  induction k with
  | zero => simp [largeRhoTerm]; ring
  | succ k ih =>
    set L : ℂ := (((2 * k + 1) * η / ((2 * k + 2) * ρ) : ℝ) +
          I * (((ℓ : ℝ) * (ℓ + 1) - k * (k + 1) + η ^ 2) / ((2 * k + 2) * ρ) : ℝ))
    have hs : ((largeRhoTerm ℓ η ρ (k + 1)).1 : ℂ) + I * (largeRhoTerm ℓ η ρ (k + 1)).2.1 =
        L * (((largeRhoTerm ℓ η ρ k).1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.1) := by
      simp only [largeRhoTerm, L]
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have hs2 : ((largeRhoTerm ℓ η ρ (k + 1)).2.2.1 : ℂ) + I * (largeRhoTerm ℓ η ρ (k + 1)).2.2.2 =
        L * (((largeRhoTerm ℓ η ρ k).2.2.1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.2.2) -
          (((largeRhoTerm ℓ η ρ (k + 1)).1 : ℂ) + I * (largeRhoTerm ℓ η ρ (k + 1)).2.1) / ρ := by
      simp only [largeRhoTerm, L]
      push_cast
      ring_nf
      rw [I_sq]
      ring
    rw [hs2, ih, hs]
    push_cast
    ring

/-- `f̂ + iĝ = i(1 - η/ρ) E₁ + (A/ρ)(E₁ - E₂)` with `E₁ = z^A U(A,B,z)`,
`E₂ = z^{A+1} U(A+1,B+1,z)`, `z = -2iρ`, `A = ℓ+1+iη`, `B = 2ℓ+2`. -/
private lemma largeRhoFHat_add_I_mul_largeRhoGHat_eq (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((largeRhoFHat ℓ η ρ : ℝ) : ℂ) + I * largeRhoGHat ℓ η ρ =
      I * (1 - η / ρ) * (((ρ : ℂ) * (-2 * I)) ^ ((ℓ : ℂ) + 1 + I * η) *
        kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) ((ρ : ℂ) * (-2 * I))) +
      ((ℓ : ℂ) + 1 + I * η) / ρ *
        ((((ρ : ℂ) * (-2 * I)) ^ ((ℓ : ℂ) + 1 + I * η) *
          kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) ((ρ : ℂ) * (-2 * I))) -
         (((ρ : ℂ) * (-2 * I)) ^ ((ℓ : ℂ) + 1 + I * η + 1) *
          kummerU ((ℓ : ℂ) + 1 + I * η + 1) (2 * ℓ + 2 + 1) ((ρ : ℂ) * (-2 * I)))) := by
  set A : ℂ := (ℓ : ℂ) + 1 + I * η
  set B : ℂ := 2 * ℓ + 2
  set z : ℂ := (ρ : ℂ) * (-2 * I) with hz
  have hzs : z ∈ slitPlane := by
    rw [hz, show (ρ : ℂ) * (-2 * I) = -2 * I * ρ by ring]; exact neg_two_I_mul_mem_slitPlane hρ
  have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the complex function `W(w) = (w (-2i))^A U(A,B,w (-2i))`
  have hlin : HasDerivAt (fun w : ℂ => w * (-2 * I)) (-2 * I) (ρ : ℂ) := by
    simpa using (hasDerivAt_id (ρ : ℂ)).mul_const (-2 * I)
  have hW : HasDerivAt (fun w : ℂ => (w * (-2 * I)) ^ A * kummerU A B (w * (-2 * I)))
      (A * z ^ (A - 1) * (-2 * I) * kummerU A B z +
        z ^ A * (-A * kummerU (A + 1) (B + 1) z * (-2 * I))) (ρ : ℂ) :=
    have hU : HasDerivAt (kummerU A B) (-A * kummerU (A + 1) (B + 1) z) ((ρ : ℂ) * (-2 * I)) :=
      hasDerivAt_kummerU A B hzs
    have hc : HasDerivAt (fun w : ℂ => kummerU A B (w * (-2 * I)))
        (-A * kummerU (A + 1) (B + 1) z * (-2 * I)) (ρ : ℂ) := by
      have := HasDerivAt.comp (ρ : ℂ) hU hlin
      exact this
    (hlin.cpow_const hzs).mul hc
  -- the phase
  have hθ : HasDerivAt (fun x : ℝ => coulombTheta ℓ η x) (1 - η / ρ) ρ := by
    have h1 : HasDerivAt (fun x : ℝ => Real.log (2 * x)) (1 / ρ) ρ := by
      have := ((hasDerivAt_id ρ).const_mul 2).log (by simp [hρ.ne'])
      convert this using 1
      · rfl
      · simp only [id]; field_simp
    have := (((hasDerivAt_id ρ).sub (h1.const_mul η)).sub_const (ℓ * π / 2)).add_const
      (coulombSigma ℓ η)
    convert this using 1
    · funext x; simp [coulombTheta]
    · field_simp
  have hE : HasDerivAt (fun x : ℝ => exp (I * coulombTheta ℓ η x))
      (exp (I * coulombTheta ℓ η ρ) * (I * ((1 - η / ρ : ℝ) : ℂ))) ρ :=
    (hθ.ofReal_comp.const_mul I).cexp
  have hH := hE.mul hW.comp_ofReal
  have hH' : HasDerivAt (fun x : ℝ => coulombHPlus ℓ η x)
      (exp (I * coulombTheta ℓ η ρ) * (I * ((1 - η / ρ : ℝ) : ℂ)) *
          ((z) ^ A * kummerU A B z) +
        exp (I * coulombTheta ℓ η ρ) * (A * z ^ (A - 1) * (-2 * I) * kummerU A B z +
          z ^ A * (-A * kummerU (A + 1) (B + 1) z * (-2 * I)))) ρ := by
    refine hH.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hρ] with x hx
    simp only [coulombHPlus, A, B, Pi.mul_apply]
    rw [show (-2 * I * (x : ℂ)) = x * (-2 * I) by ring, mul_assoc]
  have hd := (hasDerivAt_coulombHPlus ℓ η hρ).unique hH'
  set θ := coulombTheta ℓ η ρ
  have hl : ((largeRhoFHat ℓ η ρ : ℝ) : ℂ) + I * largeRhoGHat ℓ η ρ =
      exp (-I * θ) * (((deriv (coulombG ℓ η) ρ : ℝ) : ℂ) + I * (deriv (coulombF ℓ η) ρ : ℝ)) := by
    rw [show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [largeRhoFHat, largeRhoGHat]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hinv : exp (-I * θ) * exp (I * θ) = 1 := by
    rw [← Complex.exp_add, show -I * (θ : ℂ) + I * θ = 0 by ring, Complex.exp_zero]
  have hsub : z ^ (A - 1) = z ^ A / z := by rw [cpow_sub _ _ hz0, cpow_one]
  have hadd : z ^ (A + 1) = z ^ A * z := by rw [cpow_add _ _ hz0, cpow_one]
  have hzi : z⁻¹ * (-2 * I) = (ρ : ℂ)⁻¹ := by rw [hz]; field_simp
  have hzr : z * (ρ : ℂ)⁻¹ = -2 * I := by rw [hz]; field_simp
  rw [hl, hd, hsub, hadd]
  push_cast
  linear_combination (I * (1 - η / ρ) * (z ^ A * kummerU A B z) +
    A * (z ^ A / z) * (-2 * I) * kummerU A B z +
    z ^ A * (-A * kummerU (A + 1) (B + 1) z * (-2 * I))) * hinv +
    A * z ^ A * kummerU A B z * hzi + A * z ^ A * kummerU (A + 1) (B + 1) z * hzr

/-- **The large-`ρ` expansions of `f̂` and `ĝ`** (DLMF 33.11.6): `f̂ ∼ ∑ f̂_k`, `ĝ ∼ ∑ ĝ_k`
as `ρ → ∞`, in Poincaré form. -/
@[dlmf 33.11.E6]
theorem largeRhoFGHat_isBigO (ℓ : ℕ) (η : ℝ) (K : ℕ) :
    (fun ρ => largeRhoFHat ℓ η ρ - ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).2.2.1)
        =O[atTop] (fun ρ : ℝ => (ρ ^ (K + 1))⁻¹) ∧
      (fun ρ => largeRhoGHat ℓ η ρ - ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).2.2.2)
        =O[atTop] (fun ρ : ℝ => (ρ ^ (K + 1))⁻¹) := by
  set A : ℂ := (ℓ : ℂ) + 1 + I * η with hA
  set B : ℂ := 2 * ℓ + 2 with hB
  set c : ℕ → ℂ := fun k => pochhammer A k * pochhammer (A - B + 1) k / (k ! * (2 * I) ^ k) with hc
  set c' : ℕ → ℂ := fun k => pochhammer (A + 1) k * pochhammer (A + 1 - (B + 1) + 1) k /
    (k ! * (2 * I) ^ k) with hc'
  set E1 : ℝ → ℂ := fun ρ => ((ρ : ℂ) * (-2 * I)) ^ A * kummerU A B ((ρ : ℂ) * (-2 * I))
  set E2 : ℝ → ℂ := fun ρ => ((ρ : ℂ) * (-2 * I)) ^ (A + 1) *
    kummerU (A + 1) (B + 1) ((ρ : ℂ) * (-2 * I))
  set S1 : ℝ → ℂ := fun ρ => ∑ k ∈ Finset.range (K + 1), ((ρ : ℂ) ^ k)⁻¹ • c k
  set S2 : ℝ → ℂ := fun ρ => ∑ k ∈ Finset.range (K + 1), ((ρ : ℂ) ^ k)⁻¹ • c' k
  have hR1 : (fun ρ => E1 ρ - S1 ρ) =O[atTop] (fun ρ : ℝ => ((ρ : ℂ) ^ (K + 1))⁻¹) :=
    hasAsymptoticExpansion_cpow_mul_kummerU_neg_two_I A B (K + 1)
  have hR2 : (fun ρ => E2 ρ - S2 ρ) =O[atTop] (fun ρ : ℝ => ((ρ : ℂ) ^ (K + 1))⁻¹) :=
    hasAsymptoticExpansion_cpow_mul_kummerU_neg_two_I (A + 1) (B + 1) (K + 1)
  have hcc : ∀ k, A * c' k = (A + k) * c k := by
    intro k
    have h1 := pochhammer_succ A k
    have h2 := pochhammer_succ_left A k
    simp only [hc, hc', show A + 1 - (B + 1) + 1 = A - B + 1 by ring]
    rw [mul_div_assoc', ← mul_assoc, ← h2, h1]
    ring
  have hw : ∀ ρ : ℝ, ρ ≠ 0 → ∀ k, ((largeRhoTerm ℓ η ρ k).1 : ℂ) + I * (largeRhoTerm ℓ η ρ k).2.1 =
      ((ρ : ℂ) ^ k)⁻¹ * c k := by
    intro ρ hρ k
    rw [largeRhoTerm_fst_add_I_mul_eq ℓ η hρ k]
    simp only [hc, hA, hB]
    congr 2
    rw [mul_comm]
    congr 2 <;> ring
  set D : ℝ → ℂ := fun ρ => ((largeRhoFHat ℓ η ρ - ∑ k ∈ Finset.range (K + 1),
      (largeRhoTerm ℓ η ρ k).2.2.1 : ℝ) : ℂ) + I * ((largeRhoGHat ℓ η ρ -
      ∑ k ∈ Finset.range (K + 1), (largeRhoTerm ℓ η ρ k).2.2.2 : ℝ) : ℂ) with hD
  have hDe : ∀ᶠ ρ : ℝ in atTop, D ρ =
      (I - I * η / ρ + A / ρ) * (E1 ρ - S1 ρ) - A / ρ * (E2 ρ - S2 ρ) := by
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    have hsum : ∑ k ∈ Finset.range (K + 1), (((largeRhoTerm ℓ η ρ k).2.2.1 : ℂ) +
        I * (largeRhoTerm ℓ η ρ k).2.2.2) = I * (1 - η / ρ) * S1 ρ + A / ρ * (S1 ρ - S2 ρ) := by
      simp only [S1, S2, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [largeRhoTerm_hat_add_I_mul_eq, hw ρ hρ.ne' k]
      linear_combination (((ρ : ℂ) ^ k)⁻¹ / ρ) * hcc k
    have he := largeRhoFHat_add_I_mul_largeRhoGHat_eq ℓ η hρ
    simp only [hD]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have : ((largeRhoFHat ℓ η ρ : ℝ) : ℂ) + I * largeRhoGHat ℓ η ρ =
      I * (1 - η / ρ) * E1 ρ + A / ρ * (E1 ρ - E2 ρ) := he
    linear_combination this - hsum
  have hb : (fun ρ : ℝ => I - I * η / ρ + A / ρ) =O[atTop] (fun _ => (1 : ℂ)) := by
    have : Tendsto (fun ρ : ℝ => I - I * η / ρ + A / ρ) atTop (𝓝 (I - I * η * 0 + A * 0)) := by
      have h0 : Tendsto (fun ρ : ℝ => ((ρ : ℂ))⁻¹) atTop (𝓝 0) := by
        have := ((continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ)))
        simpa [Function.comp_def] using this
      simp only [div_eq_mul_inv]
      exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)).add
        (tendsto_const_nhds.mul h0))
    exact this.isBigO_one ℂ
  have hb2 : (fun ρ : ℝ => A / ρ) =O[atTop] (fun _ => (1 : ℂ)) := by
    have h0 : Tendsto (fun ρ : ℝ => A / ρ) atTop (𝓝 (A * 0)) := by
      simp only [div_eq_mul_inv]
      refine tendsto_const_nhds.mul ?_
      have := ((continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ)))
      simpa [Function.comp_def] using this
    exact h0.isBigO_one ℂ
  have hDc : D =O[atTop] (fun ρ : ℝ => ((ρ : ℂ) ^ (K + 1))⁻¹) := by
    refine IsBigO.congr' ?_ (hDe.mono fun ρ h => h.symm) EventuallyEq.rfl
    refine ((hb.mul hR1).sub (hb2.mul hR2)).congr_right fun ρ => ?_
    simp
  have h : D =O[atTop] (fun ρ : ℝ => (ρ ^ (K + 1))⁻¹) := by
    rw [← isBigO_norm_right]
    refine hDc.norm_right.congr_right ?_
    intro ρ; simp
  constructor
  · refine IsBigO.trans ?_ h
    refine IsBigO.of_bound 1 (Eventually.of_forall fun ρ => ?_)
    rw [one_mul]
    refine le_trans ?_ (abs_re_le_norm _)
    simp [D]
  · refine IsBigO.trans ?_ h
    refine IsBigO.of_bound 1 (Eventually.of_forall fun ρ => ?_)
    rw [one_mul]
    refine le_trans ?_ (abs_im_le_norm _)
    simp [D]

/-- **The amplitude Wronskian** (DLMF 33.11.7, corrected): `f ĝ - f̂ g = 1` for `ρ > 0`.
DLMF prints `g f̂ - f ĝ = 1`, which has the wrong sign (see the module docstring). -/
@[dlmf 33.11.E7]
theorem largeRho_wronskian (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    largeRhoF ℓ η ρ * largeRhoGHat ℓ η ρ - largeRhoG ℓ η ρ * largeRhoFHat ℓ η ρ = 1 := by
  have hW := coulomb_wronskian ℓ η hρ
  have h := Real.sin_sq_add_cos_sq (coulombTheta ℓ η ρ)
  simp only [largeRhoF, largeRhoG, largeRhoFHat, largeRhoGHat]
  linear_combination (coulombG ℓ η ρ * deriv (coulombF ℓ η) ρ -
    deriv (coulombG ℓ η) ρ * coulombF ℓ η ρ) * h + hW

/-- **The recurrence for the terms** (DLMF 33.11.8–33.11.9):
`f_{k+1} = λ_k f_k - μ_k g_k`, `g_{k+1} = λ_k g_k + μ_k f_k`,
`f̂_{k+1} = λ_k f̂_k - μ_k ĝ_k - f_{k+1}/ρ`, `ĝ_{k+1} = λ_k ĝ_k + μ_k f̂_k - g_{k+1}/ρ` with
`λ_k = (2k+1)η/((2k+2)ρ)`, `μ_k = (ℓ(ℓ+1) - k(k+1) + η²)/((2k+2)ρ)`, and
`f_0 = 1`, `g_0 = 0`, `f̂_0 = 0`, `ĝ_0 = 1 - η/ρ`. -/
@[dlmf 33.11.E8, dlmf 33.11.E9]
theorem largeRhoTerm_spec (ℓ : ℕ) (η ρ : ℝ) (k : ℕ) :
    largeRhoTerm ℓ η ρ 0 = (1, 0, 0, 1 - η / ρ) ∧
    let t := largeRhoTerm ℓ η ρ k
    let s := largeRhoTerm ℓ η ρ (k + 1)
    let lam : ℝ := (2 * k + 1) * η / ((2 * k + 2) * ρ)
    let mu : ℝ := ((ℓ : ℝ) * (ℓ + 1) - k * (k + 1) + η ^ 2) / ((2 * k + 2) * ρ)
    s.1 = lam * t.1 - mu * t.2.1 ∧ s.2.1 = lam * t.2.1 + mu * t.1 ∧
      s.2.2.1 = lam * t.2.2.1 - mu * t.2.2.2 - s.1 / ρ ∧
      s.2.2.2 = lam * t.2.2.2 + mu * t.2.2.1 - s.2.1 / ρ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### §33.12 Asymptotic expansions for large `η` -/

/-- **The transition-region expansion of `F_0`, `G_0`** (DLMF 33.12.2): as `η → ∞`, uniformly
for bounded `x = (2η-ρ)/(2η)^{1/3}`,
`F_0 ∼ π^{1/2}(2η)^{1/6} (Ai(x)(1 + B_1/μ + B_2/μ² + ⋯) + Ai'(x)(A_1/μ + A_2/μ² + ⋯))` and the
same with `Bi` for `G_0`, `μ = (2η)^{2/3}`. Stated with the three printed terms and remainder
`O((2η)^{1/6} μ^{-4})`. -/
@[dlmf 33.12.E2]
theorem coulomb_zero_transition (X : ℝ) :
    ∃ K : ℝ, ∀ᶠ η in atTop, ∀ ρ : ℝ, |transitionX η ρ| ≤ X →
      ‖(coulombF 0 η ρ : ℂ) - ((Real.sqrt π * (2 * η) ^ (1 / 6 : ℝ) : ℝ) : ℂ) *
          (airyAi (transitionX η ρ) * (1 + ∑ k ∈ Finset.Icc 1 3,
              transitionB k (transitionX η ρ) / transitionMu η ^ k) +
            airyAiDeriv (transitionX η ρ) * ∑ k ∈ Finset.Icc 1 3,
              transitionA k (transitionX η ρ) / transitionMu η ^ k)‖ ≤
        K * (2 * η) ^ (1 / 6 : ℝ) / transitionMu η ^ 4 ∧
      ‖(coulombG 0 η ρ : ℂ) - ((Real.sqrt π * (2 * η) ^ (1 / 6 : ℝ) : ℝ) : ℂ) *
          (airyBi (transitionX η ρ) * (1 + ∑ k ∈ Finset.Icc 1 3,
              transitionB k (transitionX η ρ) / transitionMu η ^ k) +
            airyBiDeriv (transitionX η ρ) * ∑ k ∈ Finset.Icc 1 3,
              transitionA k (transitionX η ρ) / transitionMu η ^ k)‖ ≤
        K * (2 * η) ^ (1 / 6 : ℝ) / transitionMu η ^ 4 := by
  sorry

/-- **The transition-region expansion of `F_0'`, `G_0'`** (DLMF 33.12.3, corrected): as
`η → ∞`, uniformly for bounded `x`,
`F_0' ∼ -π^{1/2}(2η)^{-1/6} (Ai(x)((B_1'+xA_1)/μ + ⋯) + Ai'(x)(1 + (B_1+A_1')/μ + ⋯))`
(primes on `A_k`, `B_k` are `d/dx`), and the same with `Bi` for `G_0'`; three terms, remainder
`O((2η)^{-1/6} μ^{-4})`. DLMF omits the leading `1` in the factor of `Ai'(x)`. -/
@[dlmf 33.12.E3]
theorem coulomb_zero_deriv_transition (X : ℝ) :
    ∃ K : ℝ, ∀ᶠ η in atTop, ∀ ρ : ℝ, |transitionX η ρ| ≤ X →
      ‖((deriv (coulombF 0 η) ρ : ℝ) : ℂ) + ((Real.sqrt π * (2 * η) ^ (-(1 / 6) : ℝ) : ℝ) : ℂ) *
          (airyAi (transitionX η ρ) * ∑ k ∈ Finset.Icc 1 3,
              (deriv (transitionB k) (transitionX η ρ) +
                transitionX η ρ * transitionA k (transitionX η ρ)) / transitionMu η ^ k +
            airyAiDeriv (transitionX η ρ) * (1 + ∑ k ∈ Finset.Icc 1 3,
              (transitionB k (transitionX η ρ) + deriv (transitionA k) (transitionX η ρ)) /
                transitionMu η ^ k))‖ ≤
        K * (2 * η) ^ (-(1 / 6) : ℝ) / transitionMu η ^ 4 ∧
      ‖((deriv (coulombG 0 η) ρ : ℝ) : ℂ) + ((Real.sqrt π * (2 * η) ^ (-(1 / 6) : ℝ) : ℝ) : ℂ) *
          (airyBi (transitionX η ρ) * ∑ k ∈ Finset.Icc 1 3,
              (deriv (transitionB k) (transitionX η ρ) +
                transitionX η ρ * transitionA k (transitionX η ρ)) / transitionMu η ^ k +
            airyBiDeriv (transitionX η ρ) * (1 + ∑ k ∈ Finset.Icc 1 3,
              (transitionB k (transitionX η ρ) + deriv (transitionA k) (transitionX η ρ)) /
                transitionMu η ^ k))‖ ≤
        K * (2 * η) ^ (-(1 / 6) : ℝ) / transitionMu η ^ 4 := by
  sorry

/-- **`F_0`, `G_0` at the turning point `ρ = 2η`** (DLMF 33.12.6): with `ω = (2η/3)^{1/3}` and
`r = Γ(2/3)/Γ(1/3)`, as `η → ∞`,
`F_0(η,2η), 3^{-1/2} G_0(η,2η) ∼ Γ(1/3) ω^{1/2}/(2√π) (1 ∓ (2/35) r ω^{-4} - (8/2025) ω^{-6}
∓ (5792/4606875) r ω^{-10} - ⋯)`; stated with remainder `o(ω^{1/2-10})`. -/
@[dlmf 33.12.E6]
theorem coulomb_zero_turningPoint :
    (fun η : ℝ => coulombF 0 η (2 * η) -
        Real.Gamma (1 / 3) * ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) / (2 * Real.sqrt π) *
          (1 - 2 / 35 * (Real.Gamma (2 / 3) / Real.Gamma (1 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 4 - 8 / 2025 / ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 6 -
            5792 / 4606875 * (Real.Gamma (2 / 3) / Real.Gamma (1 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 10))
      =o[atTop] (fun η : ℝ => ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (1 / 2 - 10 : ℝ)) ∧
    (fun η : ℝ => coulombG 0 η (2 * η) / Real.sqrt 3 -
        Real.Gamma (1 / 3) * ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) / (2 * Real.sqrt π) *
          (1 + 2 / 35 * (Real.Gamma (2 / 3) / Real.Gamma (1 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 4 - 8 / 2025 / ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 6 +
            5792 / 4606875 * (Real.Gamma (2 / 3) / Real.Gamma (1 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 10))
      =o[atTop] (fun η : ℝ => ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (1 / 2 - 10 : ℝ)) := by
  sorry

/-- **`F_0'`, `G_0'` at the turning point `ρ = 2η`** (DLMF 33.12.7): with `ω = (2η/3)^{1/3}`
and `s = Γ(1/3)/Γ(2/3)`, as `η → ∞`,
`F_0'(η,2η), 3^{-1/2} G_0'(η,2η) ∼ Γ(2/3)/(2√π ω^{1/2}) (±1 + (1/15) s ω^{-2} ± (2/14175) ω^{-6}
+ (1436/2338875) s ω^{-8} ± ⋯)`; stated with remainder `o(ω^{-1/2-8})`. -/
@[dlmf 33.12.E7]
theorem coulomb_zero_deriv_turningPoint :
    (fun η : ℝ => deriv (coulombF 0 η) (2 * η) -
        Real.Gamma (2 / 3) / (2 * Real.sqrt π * ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ)) *
          (1 + 1 / 15 * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 2 + 2 / 14175 / ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 6 +
            1436 / 2338875 * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 8))
      =o[atTop] (fun η : ℝ => ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (-(1 / 2) - 8 : ℝ)) ∧
    (fun η : ℝ => deriv (coulombG 0 η) (2 * η) / Real.sqrt 3 -
        Real.Gamma (2 / 3) / (2 * Real.sqrt π * ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ)) *
          (-1 + 1 / 15 * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 2 - 2 / 14175 / ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 6 +
            1436 / 2338875 * (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
              ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ 8))
      =o[atTop] (fun η : ℝ => ((2 * η / 3) ^ (1 / 3 : ℝ)) ^ (-(1 / 2) - 8 : ℝ)) := by
  sorry

/-- **The scaled Coulomb equation** (DLMF 33.12.8): if `W` solves 33.2.1,
`W'' = -(1 - 2η/ρ - ℓ(ℓ+1)/ρ²) W`, at `ρ = 2ηz`, then `w(z) = W(2ηz)` satisfies
`d²w/dz² = (4η²(1-z)/z + ℓ(ℓ+1)/z²) w` at `z ≠ 0` (`η ≠ 0`). The derivative of `w` is
`2η W'(2ηz)`. -/
@[dlmf 33.12.E8]
theorem coulomb_scaled_equation (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {W W' : ℝ → ℝ}
    (hW : ∀ x, HasDerivAt W (W' x) x) {z : ℝ} (hz : z ≠ 0)
    (hW'' : HasDerivAt W'
      (-(1 - 2 * η / (2 * η * z) - ℓ * (ℓ + 1) / (2 * η * z) ^ 2) * W (2 * η * z)) (2 * η * z)) :
    (∀ y, HasDerivAt (fun y => W (2 * η * y)) (2 * η * W' (2 * η * y)) y) ∧
      HasDerivAt (fun y => 2 * η * W' (2 * η * y))
        ((4 * η ^ 2 * ((1 - z) / z) + ℓ * (ℓ + 1) / z ^ 2) * W (2 * η * z)) z := by
  have hlin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2 * η * y) (2 * η) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul (2 * η)
  refine ⟨fun y => ?_, ?_⟩
  · have := (hW (2 * η * y)).comp y (hlin y)
    rw [show 2 * η * W' (2 * η * y) = W' (2 * η * y) * (2 * η) by ring]
    exact this
  · refine ((hW''.comp z (hlin z)).const_mul (2 * η)).congr_deriv ?_
    field_simp
    ring

/-! ### The confluent limit of `U` and the large-`|η|` limits of `G_ℓ` (DLMF §33.10)

As `|η| → ∞` with `ηρ = c` fixed, `Γ(a-n) U(a, n+1, -2iρ)` with `a = ℓ+1+iη`, `n = 2ℓ+1`
converges termwise in the logarithmic series DLMF 13.2.9 (Tannery's theorem); the limit is
identified with Bessel functions through DLMF 10.8.1 and 10.27.8. These give the `G` conjuncts
of DLMF 33.10.3 and 33.10.7, stated in `DLMF.Coulomb.RhoEtaLimits`. -/

section ConfluentLimit

open MeasureTheory DLMF.Gamma DLMF.Bessel

/-- `ψ(z) = log z - 1/(2z) + μ'(z)` on the slit plane, with Binet's `μ` in Stieltjes form. -/
private theorem digamma_eq_log_sub_add_binetMu_deriv {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.digamma z = log z - 1 / (2 * z) +
      ∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hLG := ((TauCeti.differentiableOn_logGamma z hz).differentiableAt
    (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  rw [TauCeti.deriv_logGamma hz] at hLG
  have hd := (((((hasDerivAt_id z).sub_const (1 / 2)).mul
    (hasDerivAt_log hz)).sub (hasDerivAt_id z)).add_const
      ((1 / 2 : ℂ) * log (2 * Real.pi))).add (hasDerivAt_binetMu hz)
  have he : TauCeti.logGamma =ᶠ[𝓝 z] binetExponent := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact logGamma_eq_binetExponent hw
  rw [hLG.unique (hd.congr_of_eventuallyEq he)]
  simp only [id_eq]
  field_simp
  ring

/-- `‖ψ(z) - log z‖ ≤ 1/(2‖z‖) + 1/(4|Im z|)` for `Re z ≥ 1`, `Im z ≠ 0`. -/
private theorem norm_le_norm_add_ofReal {z : ℂ} (hre : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + t‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

/-- Bound the digamma remainder after subtracting the principal logarithm. -/
private theorem norm_digamma_sub_log_le {z : ℂ} (hre : 1 ≤ z.re) :
    ‖Complex.digamma z - log z‖ ≤ 1 / (2 * ‖z‖) + 1 / (4 * ‖z‖) := by
  have hz : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by linarith))
  rw [digamma_eq_log_sub_add_binetMu_deriv hz,
    show (log z - 1 / (2 * z) + ∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3) -
      log z = -(1 / (2 * z)) + ∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3 by ring]
  refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
  have hy : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hb : ∀ t : ℝ, 0 ≤ t → ‖-2 * (binetWeight t : ℂ) / (z + t) ^ 3‖ ≤
      (1 / (4 * ‖z‖)) * ((1 + t) ^ 2)⁻¹ := by
    intro t ht
    have h1 : 1 + t ≤ ‖z + t‖ := by
      have := re_le_norm (z + t); simp at this; linarith
    have h2 : ‖z‖ ≤ ‖z + t‖ := norm_le_norm_add_ofReal (by linarith) ht
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (binetWeight_nonneg t), norm_pow]
    have hw := binetWeight_le t
    have hden : ‖z‖ * (1 + t) ^ 2 ≤ ‖z + t‖ ^ 3 := by
      rw [show ‖z + t‖ ^ 3 = ‖z + t‖ * ‖z + t‖ ^ 2 by ring]
      exact mul_le_mul h2 (pow_le_pow_left₀ (by linarith) h1 2) (by positivity) (norm_nonneg _)
    rw [div_le_iff₀ (by have := hy.trans_le h2; positivity)]
    calc 2 * binetWeight t ≤ 2 * (1 / 8) := by linarith
      _ = 1 / (4 * ‖z‖) * ((1 + t) ^ 2)⁻¹ * (‖z‖ * (1 + t) ^ 2) := by
        field_simp; norm_num
      _ ≤ _ := by gcongr
  have hint : ∫ t in Ioi (0 : ℝ), (1 / (4 * ‖z‖)) * ((1 + t) ^ 2)⁻¹ = 1 / (4 * ‖z‖) := by
    rw [integral_const_mul]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t : ℝ => -(1 + t)⁻¹)
      (f' := fun t : ℝ => ((1 + t) ^ 2)⁻¹) (a := 0) (m := 0)
      ((continuous_const.add continuous_id).continuousAt.inv₀
        (by norm_num : (1 : ℝ) + 0 ≠ 0)).neg.continuousWithinAt
      (fun t ht => by
        have : (1 + t) ≠ 0 := by simp at ht; linarith
        convert ((((hasDerivAt_id t).const_add 1).inv this).neg) using 1
        · ext; simp
        · simp; ring)
      integrableOn_recip_one_add_sq
      (by
        have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg
        rw [neg_zero] at this
        exact this)
    rw [h]; norm_num
  calc _ ≤ ∫ t in Ioi (0 : ℝ), (1 / (4 * ‖z‖)) * ((1 + t) ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrableOn_recip_one_add_sq.const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t (le_of_lt ht))
    _ = _ := hint

/-- `‖ψ(m+1)‖ ≤ m + 2` for natural `m`. -/
private theorem norm_digamma_nat_add_one_le (m : ℕ) : ‖Complex.digamma ((m : ℂ) + 1)‖ ≤ m + 2 := by
  rw [Complex.digamma_nat_add_one]
  have h1 : (0 : ℝ) ≤ harmonic m := by
    rw [harmonic]; push_cast; positivity
  have h2 : (harmonic m : ℝ) ≤ 1 + m := by
    have := harmonic_le_one_add_log m
    have := Real.log_le_sub_one_of_pos (x := m)
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · linarith [this (by exact_mod_cast hm)]
  have h3 := Real.one_half_lt_eulerMascheroniConstant
  have h4 := Real.eulerMascheroniConstant_lt_two_thirds
  rw [show ((harmonic m : ℚ) : ℂ) - (Real.eulerMascheroniConstant : ℂ) =
    (((harmonic m : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Under the hypotheses of `tendsto_tricomi_log_term`, `z → 0` and `ψ(a) - log a → 0`. -/
private theorem tendsto_zero_and_digamma_sub_log_of_tendsto_mul {ι : Type*} {l : Filter ι} {a z : ι
    → ℂ} {w : ℂ}
    (hre : ∀ᶠ x in l, 1 ≤ (a x).re) (him : Tendsto (fun x => ‖a x‖) l atTop)
    (hw : Tendsto (fun x => a x * z x) l (𝓝 w)) :
    Tendsto z l (𝓝 0) ∧ Tendsto (fun x => Complex.digamma (a x) - log (a x)) l (𝓝 0) := by
  have hnorm := him
  have ha0 : ∀ᶠ x in l, a x ≠ 0 := hre.mono fun x h h0 => by simp [h0] at h; linarith
  have hinv : Tendsto (fun x => (a x)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnorm
  have hz : Tendsto z l (𝓝 0) := by
    have := hw.mul hinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [ha0] with x hx
    field_simp
  refine ⟨hz, squeeze_zero_norm' ?_ (by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (hnorm.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (him.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))))⟩
  filter_upwards [hre] with x hx
  simpa [one_div] using norm_digamma_sub_log_le hx

/-- The terms of the logarithmic series of `U(a, n+1, z)` converge as `a → ∞`, `az → w`,
`log a + log z → λ`, `Re a ≥ 1`. -/
private theorem tendsto_tricomi_log_term {ι : Type*} {l : Filter ι} {a z : ι → ℂ} {w lam : ℂ}
    (n k : ℕ)
    (hre : ∀ᶠ x in l, 1 ≤ (a x).re) (him : Tendsto (fun x => ‖a x‖) l atTop)
    (hw : Tendsto (fun x => a x * z x) l (𝓝 w))
    (hlam : Tendsto (fun x => log (a x) + log (z x)) l (𝓝 lam)) :
    Tendsto (fun x => pochhammer (a x) k / (pochhammer (n + 1 : ℂ) k * k !) * z x ^ k *
        (log (z x) + Complex.digamma (a x + k) - Complex.digamma (1 + k) -
          Complex.digamma (n + k + 1))) l
      (𝓝 (w ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
        (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)))) := by
  obtain ⟨hz, hD⟩ := tendsto_zero_and_digamma_sub_log_of_tendsto_mul hre him hw
  have hP : Tendsto (fun x => pochhammer (a x) k * z x ^ k) l (𝓝 (w ^ k)) := by
    simp_rw [pochhammer_mul_pow]
    rw [show w ^ k = ∏ j ∈ Finset.range k, (w + j * 0) by simp]
    refine tendsto_finsetProd _ fun j _ => ?_
    simpa only [add_mul] using hw.add (hz.const_mul (j : ℂ))
  have hS : Tendsto (fun x => log (z x) + Complex.digamma (a x + k)) l (𝓝 lam) := by
    have hsum : Tendsto (fun x => ∑ j ∈ Finset.range k, (a x + j)⁻¹) l (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _j ∈ Finset.range k, (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun j _ => ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hn : Tendsto (fun x => ‖a x + j‖) l atTop :=
        tendsto_atTop_mono' l (hre.mono fun x hx => by
          simpa using norm_le_norm_add_ofReal (by linarith) (Nat.cast_nonneg j)) him
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hn
    have := (hlam.add hD).add hsum
    rw [add_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hre] with x hx
    rw [Complex.digamma_apply_add_nat (fun m hm => by
      have := congrArg re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])]
    ring
  have := (hP.div_const (pochhammer (n + 1 : ℂ) k * k !)).mul
    ((hS.sub_const (Complex.digamma (1 + k))).sub_const (Complex.digamma (n + k + 1)))
  refine this.congr' (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- `k! ≤ ‖(n+1)_k‖`. -/
theorem factorial_le_norm_pochhammer_nat_add_one (n k : ℕ) :
    (k ! : ℝ) ≤ ‖pochhammer ((n : ℂ) + 1) k‖ := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, norm_mul, Nat.factorial_succ, Nat.cast_mul,
      show (n : ℂ) + 1 + (k : ℂ) = ((n + 1 + k : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    have h : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact (mul_comm _ _).le.trans (mul_le_mul ih h (by positivity) (norm_nonneg _))

/-- A uniform bound for the terms of the logarithmic series of `U(a, n+1, z)`. -/
private theorem norm_tricomi_log_term_le {a z : ℂ} {lam : ℂ} {R : ℝ} (n k : ℕ) (hre : 1 ≤ a.re)
    (hR : ‖a * z‖ ≤ R) (hz : ‖z‖ ≤ 1) (hlam : ‖log a + log z‖ ≤ ‖lam‖ + 1)
    (hD : ‖Complex.digamma a - log a‖ ≤ 1) :
    ‖pochhammer a k / (pochhammer (n + 1 : ℂ) k * k !) * z ^ k *
        (log z + Complex.digamma (a + k) - Complex.digamma (1 + k) -
          Complex.digamma (n + k + 1))‖ ≤ (‖lam‖ + n + 9) * (2 * (R + 1)) ^ k / k ! := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hP : ‖pochhammer a k * z ^ k‖ ≤ (R + 1) ^ k * k ! := by
    rw [pochhammer_mul_pow, norm_prod, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← Finset.card_range k, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [add_mul, show (j : ℂ) * z = (j : ℂ) • z by simp]
    calc _ ≤ ‖a * z‖ + ‖(j : ℂ) • z‖ := norm_add_le _ _
      _ ≤ R + j := by
        rw [norm_smul, Complex.norm_natCast]
        nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      _ ≤ _ := by push_cast; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hsum : ‖∑ j ∈ Finset.range k, (a + j)⁻¹‖ ≤ k := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ))
      fun j _ => ?_).trans (by simp))
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ((le_trans ?_ (re_le_norm _)))
    simp; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hB : ‖log z + Complex.digamma (a + k) - Complex.digamma (1 + k) -
      Complex.digamma (n + k + 1)‖ ≤ (‖lam‖ + n + 9) * 2 ^ k := by
    rw [Complex.digamma_apply_add_nat (fun m hm => by
      have := congrArg re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]),
      show log z + (Complex.digamma a + ∑ j ∈ Finset.range k, (a + j)⁻¹) -
        Complex.digamma (1 + k) - Complex.digamma (n + k + 1) = (log a + log z) +
        (Complex.digamma a - log a) + ∑ j ∈ Finset.range k, (a + j)⁻¹ -
        Complex.digamma ((k : ℕ) + 1) - Complex.digamma (((n + k : ℕ) : ℂ) + 1) by
          push_cast; ring_nf]
    have h1 := norm_digamma_nat_add_one_le k
    have h2 := norm_digamma_nat_add_one_le (n + k)
    have hk : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h0 : (0 : ℝ) ≤ ‖lam‖ + n := by positivity
    generalize log a + log z = X1 at hlam ⊢
    generalize Complex.digamma a - log a = X2 at hD ⊢
    generalize ∑ j ∈ Finset.range k, (a + j)⁻¹ = X3 at hsum ⊢
    generalize Complex.digamma ((k : ℕ) + 1) = X4 at h1 ⊢
    generalize Complex.digamma (((n + k : ℕ) : ℂ) + 1) = X5 at h2 ⊢
    have e1 := norm_sub_le (X1 + X2 + X3 - X4) X5
    have e2 := norm_sub_le (X1 + X2 + X3) X4
    have e3 := norm_add₃_le (a := X1) (b := X2) (c := X3)
    push_cast at h2
    nlinarith
  have hfac : (0 : ℝ) < k ! := by positivity
  rw [show pochhammer a k / (pochhammer (n + 1 : ℂ) k * k !) * z ^ k =
    (pochhammer a k * z ^ k) / (pochhammer (n + 1 : ℂ) k * k !) by ring,
    norm_mul (_ / _), norm_div, norm_mul (pochhammer (n + 1 : ℂ) k), Complex.norm_natCast]
  have hpoch := factorial_le_norm_pochhammer_nat_add_one n k
  calc _ ≤ (R + 1) ^ k * k ! / (k ! * k !) * ((‖lam‖ + n + 9) * 2 ^ k) := by
        refine mul_le_mul (div_le_div₀ (by positivity) hP (by positivity)
          (mul_le_mul_of_nonneg_right hpoch hfac.le)) hB (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

/-- The singular part of DLMF 13.2.9 in product form:
`Γ(x)/Γ(x+n) (1-(x+n)+k)_{n-k} z^{-k} = (-1)^{n-k}/((x+n-k)_k z^k)`. -/
private theorem gamma_div_mul_pochhammer_finite {x z : ℂ} {n k : ℕ} (hk : k ≤ n)
    (hx : ∀ j : ℕ, x ≠ -j) (hz : z ≠ 0) :
    Gamma x / Gamma (x + n) * pochhammer (1 - (x + n) + k) (n - k) * z ^ (-(k : ℂ)) =
      (-1) ^ (n - k) / (pochhammer (x + n - k) k * z ^ k) := by
  have hG := Gamma_add_nat_div_Gamma_eq (n := n) x hx
  have hΓ : Gamma x ≠ 0 := Gamma_ne_zero hx
  have hr := pochhammer_reflect x (n - k)
  rw [show 1 - x - ((n - k : ℕ) : ℂ) = 1 - (x + n) + k by push_cast [hk]; ring] at hr
  have hadd := pochhammer_add x (n - k) k
  rw [Nat.sub_add_cancel hk, show x + ((n - k : ℕ) : ℂ) = x + n - k by push_cast [hk]; ring]
    at hadd
  have hp0 := pochhammer_ne_zero_of_not_neg_nat hx (n - k)
  have hpk : pochhammer (x + n - k) k ≠ 0 := by
    intro h
    have := pochhammer_ne_zero_of_not_neg_nat hx n
    rw [hadd, h, mul_zero] at this
    exact this rfl
  rw [div_eq_iff hΓ, ← pochhammer_def, hadd] at hG
  rw [hG, hr, cpow_neg, cpow_natCast]
  field_simp

/-- If `Re a ≥ 1` and `|a| > n`, then `a - n ∉ -ℕ`. -/
private theorem sub_nat_ne_neg_nat {a : ℂ} {n : ℕ} (hre : 1 ≤ a.re) (hn : (n : ℝ) < ‖a‖) (j : ℕ) :
    a - n ≠ -j := fun hj => by
  have ha : a = ((n - j : ℝ) : ℂ) := by push_cast; linear_combination hj
  rw [ha, ofReal_re] at hre
  rw [ha, norm_real, Real.norm_of_nonneg (by linarith)] at hn
  linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- `(a-k)_k zᵏ → wᵏ` when `az → w` and `z → 0`. -/
private theorem tendsto_pochhammer_sub_mul_pow {ι : Type*} {l : Filter ι} {a z : ι → ℂ} {w : ℂ}
    (k : ℕ) (hw : Tendsto (fun x => a x * z x) l (𝓝 w)) (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun x => pochhammer (a x - k) k * z x ^ k) l (𝓝 (w ^ k)) := by
  simp_rw [pochhammer_mul_pow]
  rw [show w ^ k = ∏ j ∈ Finset.range k, (w + ((j : ℂ) - k) * 0) by simp]
  refine tendsto_finsetProd _ fun j _ => ?_
  have := hw.add (hz.const_mul ((j : ℂ) - k))
  refine this.congr fun x => ?_
  ring

/-- **The confluent limit of `U` at a positive integer second parameter** (DLMF 13.2.9 termwise):
if `Re a ≥ 1`, `|a| → ∞`, `a z → w ≠ 0` and `log a + log z → λ`, then
`Γ(a-n) U(a, n+1, z) → (-1)^{n+1}/n! ∑ₖ wᵏ/((n+1)ₖ k!) (λ - ψ(1+k) - ψ(n+k+1))
  + ∑_{k=1}^n (k-1)! (-1)^{n-k}/((n-k)! wᵏ)`. -/
theorem tendsto_Gamma_mul_kummerU_nat {ι : Type*} {l : Filter ι} {a z : ι → ℂ} {w lam : ℂ}
    (n : ℕ) (hre : ∀ᶠ x in l, 1 ≤ (a x).re) (him : Tendsto (fun x => ‖a x‖) l atTop)
    (hzs : ∀ᶠ x in l, z x ∈ slitPlane) (hw0 : w ≠ 0)
    (hw : Tendsto (fun x => a x * z x) l (𝓝 w))
    (hlam : Tendsto (fun x => log (a x) + log (z x)) l (𝓝 lam)) :
    Tendsto (fun x => Gamma (a x - n) * kummerU (a x) ((n : ℂ) + 1) (z x)) l
      (𝓝 ((-1 : ℂ) ^ (n + 1) / (n ! : ℂ) *
        ∑' k : ℕ, w ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
          (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)) +
        ∑ k ∈ Finset.Icc 1 n, ((k - 1)! : ℂ) / ((n - k)! : ℂ) * ((-1) ^ (n - k) / w ^ k))) := by
  obtain ⟨hz, hD⟩ := tendsto_zero_and_digamma_sub_log_of_tendsto_mul hre him hw
  have hx : ∀ᶠ x in l, ∀ j : ℕ, a x - n ≠ -j := (hre.and (him.eventually_gt_atTop n)).mono
    fun x hx => sub_nat_ne_neg_nat hx.1 hx.2
  set T : ι → ℕ → ℂ := fun x k => pochhammer (a x) k / (pochhammer (n + 1 : ℂ) k * k !) *
    z x ^ k * (log (z x) + Complex.digamma (a x + k) - Complex.digamma (1 + k) -
      Complex.digamma (n + k + 1))
  have heq : ∀ᶠ x in l, Gamma (a x - n) * kummerU (a x) ((n : ℂ) + 1) (z x) =
      (-1 : ℂ) ^ (n + 1) / (n ! : ℂ) * ∑' k, T x k + ∑ k ∈ Finset.Icc 1 n,
        ((k - 1)! : ℂ) / ((n - k)! : ℂ) *
          ((-1) ^ (n - k) / (pochhammer (a x - k) k * z x ^ k)) := by
    filter_upwards [hx, hzs] with x hx hzs
    have hΓ := Gamma_ne_zero hx
    rw [kummerU_nat_denom (a x) n hzs hx, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [T]
      field_simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkn := (Finset.mem_Icc.1 hk).2
      have h := gamma_div_mul_pochhammer_finite hkn hx (slitPlane_ne_zero hzs)
      rw [sub_add_cancel] at h
      rw [← h]
      ring
  have hA : Tendsto (fun x => ∑' k, T x k) l (𝓝 (∑' k : ℕ, w ^ k /
      (pochhammer (n + 1 : ℂ) k * k !) *
        (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k =>
      (‖lam‖ + n + 9) * (2 * (‖w‖ + 1 + 1)) ^ k / k !) ?_
      (fun k => tendsto_tricomi_log_term n k hre him hw hlam) ?_
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial _).mul_left (‖lam‖ + n + 9)
    · have h1 : ∀ᶠ x in l, ‖a x * z x‖ ≤ ‖w‖ + 1 :=
        hw.norm.eventually (eventually_le_nhds (lt_add_one ‖w‖))
      have h2 : ∀ᶠ x in l, ‖z x‖ ≤ 1 := hz.norm.eventually (eventually_le_nhds (by simp))
      have h3 : ∀ᶠ x in l, ‖log (a x) + log (z x)‖ ≤ ‖lam‖ + 1 :=
        hlam.norm.eventually (eventually_le_nhds (lt_add_one _))
      have h4 : ∀ᶠ x in l, ‖Complex.digamma (a x) - log (a x)‖ ≤ 1 :=
        hD.norm.eventually (eventually_le_nhds (by simp))
      filter_upwards [hre, h1, h2, h3, h4] with x hx h1 h2 h3 h4 k
      exact norm_tricomi_log_term_le n k hx h1 h2 h3 h4
  have hB : ∀ k ∈ Finset.Icc 1 n, Tendsto (fun x => ((k - 1)! : ℂ) / ((n - k)! : ℂ) *
      ((-1) ^ (n - k) / (pochhammer (a x - k) k * z x ^ k))) l
      (𝓝 (((k - 1)! : ℂ) / ((n - k)! : ℂ) * ((-1) ^ (n - k) / w ^ k))) := by
    intro k _
    exact ((tendsto_const_nhds (x := ((-1 : ℂ) ^ (n - k)))).div
      (tendsto_pochhammer_sub_mul_pow k hw hz)
      (pow_ne_zero k hw0)).const_mul (((k - 1)! : ℂ) / ((n - k)! : ℂ))
  exact ((hA.const_mul _).add (tendsto_finsetSum _ hB)).congr' (heq.mono fun x hx => hx.symm)



/-- `n! (n+1)_k = (n+k)!`. -/
private theorem factorial_mul_pochhammer_nat_add_one (n k : ℕ) :
    (n ! : ℂ) * pochhammer ((n : ℂ) + 1) k = ((n + k)! : ℂ) := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

/-- The power series of `J_n(2u)`: `∑ₖ uⁿ (-u²)ᵏ/(k!(n+k)!) = J_n(2u)`. -/
private theorem hasSum_besselJ_nat_two_mul (n : ℕ) (u : ℂ) :
    HasSum (fun k : ℕ => u ^ n * ((-u ^ 2) ^ k / ((k ! : ℂ) * ((n + k)! : ℂ))))
      (besselJ n (2 * u)) := by
  rw [besselJ_eq_regularized, regularized0F1_eq_tsum,
    show 2 * u / 2 = u by ring, cpow_natCast, show -((2 * u) ^ 2 / 4) = -u ^ 2 by ring]
  rw [← tsum_mul_left]
  refine ((summable_regularized0F1_term _ _).mul_left (u ^ n)).hasSum.congr_fun fun k => ?_
  rw [show (n : ℂ) + 1 + k = ((n + k : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  field_simp

/-- The singular part of DLMF 13.2.9 at `w = -u²`, reindexed as in DLMF 10.8.1. -/
private theorem sum_Icc_singular_eq (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, ((k - 1)! : ℂ) / ((n - k)! : ℂ) * ((-1) ^ (n - k) / (-u ^ 2) ^ k) =
      (-1) ^ n / (u ^ n) ^ 2 *
        ∑ k ∈ Finset.range n, ((n - k - 1)! : ℂ) / (k ! : ℂ) * (u ^ 2) ^ k := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by
    rfl, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [show n - (n - 1 - j) - 1 = j by omega, show 1 + j - 1 = j by omega,
    show n - (1 + j) = n - 1 - j by omega]
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - j - 1, by omega⟩
  rw [show j + 1 + m - 1 - j = m by omega, neg_pow, pow_add, pow_add, pow_add]
  have : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  field_simp
  ring_nf
  have h1 : (-1 : ℂ) ^ (j * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  rw [h1, mul_one]

/-- The confluent limit of `Γ(a-n) U(a, n+1, z)` at `w = -u²` in Bessel functions:
`uⁿ S(-u², λ) = (-1)^{n+1} ((λ - 2 log u) J_n(2u) + π Y_n(2u))` (DLMF 10.8.1). -/
private theorem tricomi_limit_eq_bessel (n : ℕ) {u : ℂ} (hu : 2 * u ∈ slitPlane) (lam : ℂ) :
    u ^ n * ((-1 : ℂ) ^ (n + 1) / (n ! : ℂ) *
        ∑' k : ℕ, (-u ^ 2) ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
          (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)) +
        ∑ k ∈ Finset.Icc 1 n, ((k - 1)! : ℂ) / ((n - k)! : ℂ) * ((-1) ^ (n - k) / (-u ^ 2) ^ k)) =
      (-1) ^ (n + 1) * ((lam - 2 * log u) * besselJ n (2 * u) + π * besselY n (2 * u)) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu0
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hY := besselY_nat_eq_series n hu
  rw [show 2 * u / 2 = u by ring, show (2 * u) ^ 2 / 4 = u ^ 2 by ring, cpow_neg,
    cpow_natCast] at hY
  have hJ := (hasSum_besselJ_nat_two_mul n u).div_const (u ^ n)
  have hS := ((hJ.mul_left lam).sub hY).mul_left (n ! : ℂ)
  have hterm (k : ℕ) : (-u ^ 2) ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
      (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)) =
      (n ! : ℂ) * (lam * (u ^ n * ((-u ^ 2) ^ k / ((k ! : ℂ) * ((n + k)! : ℂ))) / u ^ n) -
        (Complex.digamma (k + 1) + Complex.digamma (n + k + 1)) * (-u ^ 2) ^ k /
          ((k ! : ℂ) * ((n + k)! : ℂ))) := by
    have hp := factorial_mul_pochhammer_nat_add_one n k
    have hp0 : pochhammer ((n : ℂ) + 1) k ≠ 0 := fun h => by
      rw [h, mul_zero] at hp; exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hp.symm
    rw [← hp, add_comm (1 : ℂ)]
    field_simp
    ring
  rw [tsum_congr hterm, hS.tsum_eq, sum_Icc_singular_eq n hu0]
  field_simp
  ring

/-- `log(ℓ+1+iη) + log(-2ic/η) → log(2c/s) + i(arcsin s - π/2)` when `η/|ℓ+1+iη| → s ≠ 0`. -/
private theorem tendsto_log_add_log_coulomb (ℓ : ℕ) {c s : ℝ} (hc : c ≠ 0) (hs0 : s ≠ 0)
    {l : Filter ℝ} (hs : Tendsto (fun η : ℝ => η / ‖(ℓ : ℂ) + 1 + I * η‖) l (𝓝 s))
    (hρ : ∀ᶠ η in l, 0 < c / η) :
    Tendsto (fun η : ℝ => log ((ℓ : ℂ) + 1 + I * η) + log (-2 * I * ((c / η : ℝ) : ℂ))) l
      (𝓝 ((Real.log (2 * c / s) : ℂ) + (Real.arcsin s - π / 2) * I)) := by
  have hre : Tendsto (fun η : ℝ => Real.log (2 * c / (η / ‖(ℓ : ℂ) + 1 + I * η‖))) l
      (𝓝 (Real.log (2 * c / s))) :=
    ((Real.continuousAt_log (div_ne_zero (mul_ne_zero two_ne_zero hc) hs0)).tendsto.comp
      (tendsto_const_nhds.div hs hs0))
  have him : Tendsto (fun η : ℝ => Real.arcsin (η / ‖(ℓ : ℂ) + 1 + I * η‖)) l
      (𝓝 (Real.arcsin s)) := (Real.continuous_arcsin.tendsto s).comp hs
  have := ((continuous_ofReal.tendsto _).comp hre).add
    ((((continuous_ofReal.tendsto _).comp him).sub_const (π / 2 : ℂ)).mul_const I)
  refine this.congr' ?_
  filter_upwards [hρ] with η hρ
  have ha : 0 < ‖(ℓ : ℂ) + 1 + I * η‖ := norm_pos_iff.2 fun h => by
    have := congrArg re h; simp at this; linarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]
  have hη : η ≠ 0 := fun h => by simp [h] at hρ
  simp only [Function.comp_apply]
  rw [log_neg_two_I_mul hρ]
  apply Complex.ext
  · simp only [add_re, log_re, ofReal_re, mul_re, sub_re, I_re, mul_zero, ofReal_im, I_im,
      sub_im, mul_one]
    norm_num
    rw [← Real.log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
  · simp only [add_im, log_im, ofReal_im, mul_im, sub_re, I_re, mul_zero, ofReal_re, I_im,
      mul_one, sub_im, zero_add]
    rw [arg_of_re_nonneg (by simp; positivity)]
    norm_num
    ring

/-- `η/|ℓ+1+iη| = sign(η) (1 + ((ℓ+1)/η)²)^{-1/2}`. -/
private theorem div_norm_coulomb_eq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    η / ‖(ℓ : ℂ) + 1 + I * η‖ = SignType.sign η * (Real.sqrt (1 + ((ℓ + 1) * η⁻¹) ^ 2))⁻¹ := by
  rw [show (ℓ : ℂ) + 1 + I * η = ((ℓ + 1 : ℝ) : ℂ) + (η : ℂ) * I by push_cast; ring,
    norm_add_mul_I, show (ℓ + 1 : ℝ) ^ 2 + η ^ 2 = η ^ 2 * (1 + ((ℓ + 1) * η⁻¹) ^ 2) by
      field_simp; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have : 0 < Real.sqrt (1 + ((ℓ + 1) * η⁻¹) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rcases hη.lt_or_gt with h | h
  · rw [abs_of_neg h, sign_neg h]; field_simp; simp
  · rw [abs_of_pos h, sign_pos h]; field_simp; simp

/-- `η/|ℓ+1+iη| → sign` along a filter on which `η` has eventually constant sign `σ`. -/
private theorem tendsto_div_norm_coulomb (ℓ : ℕ) {l : Filter ℝ} {σ : ℝ}
    (hl : Tendsto (fun η : ℝ => η⁻¹) l (𝓝 0)) (hσ : ∀ᶠ η in l, η ≠ 0 ∧ SignType.sign η = σ) :
    Tendsto (fun η : ℝ => η / ‖(ℓ : ℂ) + 1 + I * η‖) l (𝓝 σ) := by
  have h := ((((hl.const_mul ((ℓ : ℝ) + 1)).pow 2).const_add 1).sqrt.inv₀ (by simp)).const_mul σ
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one, inv_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hσ] with η ⟨hη, hs⟩
  rw [div_norm_coulomb_eq ℓ hη, hs]

/-- `H^+_ℓ(η,ρ) (2ℓ+1)! C_ℓ(η) = 2^{2ℓ+1} (-1)^ℓ (-i) (a-n)_n ρ^{ℓ+1} e^{iρ} Γ(a-n) U(a, n+1, -2iρ)`
with `a = ℓ+1+iη`, `n = 2ℓ+1`. -/
private theorem coulombHPlus_mul_coulombC_eq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ η ρ * (((2 * ℓ + 1)! * coulombC ℓ η : ℝ) : ℂ) =
      2 ^ (2 * ℓ + 1) * (-1) ^ ℓ * (-I) *
        pochhammer ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) (2 * ℓ + 1) * (ρ : ℂ) ^ (ℓ + 1) *
        exp (I * ρ) * (Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) *
          kummerU ((ℓ : ℂ) + 1 + I * η) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ρ)) := by
  set x : ℂ := (ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)
  have hx : ∀ j : ℕ, x ≠ -j := fun j h => hη (by simpa [x] using congrArg im h)
  have hG := Gamma_add_nat_div_Gamma_eq (n := 2 * ℓ + 1) x hx
  rw [show x + ((2 * ℓ + 1 : ℕ) : ℂ) = (ℓ : ℂ) + 1 + I * η by simp [x],
    div_eq_iff (Gamma_ne_zero hx), ← pochhammer_def] at hG
  rw [coulombHPlus_eq ℓ η hρ, coulombAPlus, coulombC,
    show (((2 * ℓ + 1 : ℕ) : ℂ) + 1) = 2 * ℓ + 2 by push_cast; ring]
  have hn := norm_mul_exp_arg_mul_I (Gamma ((ℓ : ℂ) + 1 + I * η))
  rw [mul_comm _ I] at hn
  have he : exp (η * π / 2) * exp (-(η * π / 2)) = 1 := by rw [← exp_add]; simp
  have hf : (((2 * ℓ + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [coulombSigma_def]
  push_cast at hf ⊢
  field_simp
  linear_combination (-(2 : ℂ) ^ (2 * ℓ + 1) * (ρ : ℂ) ^ (ℓ + 1) *
    kummerU (↑ℓ + 1 + I * ↑η) ((↑ℓ + 1) * 2) (-(I * 2 * ↑ρ))) *
    (exp (I * ↑(Gamma (↑ℓ + 1 + I * ↑η)).arg) * ‖Gamma (↑ℓ + 1 + I * ↑η)‖ * he + hn + hG)

/-- If `Γ(a-n) U(a, n+1, -2ic/η) → L` (`a = ℓ+1+iη`, `n = 2ℓ+1`) as `1/η → 0`, then
`H^+_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ → 2^{2ℓ+1} c^{ℓ+1} L`. -/
private theorem tendsto_coulombHPlus_eta (ℓ : ℕ) {c : ℝ} {l : Filter ℝ}
    (hl : Tendsto (fun η : ℝ => η⁻¹) l (𝓝 0)) (hρ : ∀ᶠ η in l, 0 < c / η) {L : ℂ}
    (hU : Tendsto (fun η : ℝ => Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) *
      kummerU ((ℓ : ℂ) + 1 + I * η) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ((c / η : ℝ) : ℂ))) l
      (𝓝 L)) :
    Tendsto (fun η : ℝ => coulombHPlus ℓ η (c / η) *
        (((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ : ℝ) : ℂ)) l
      (𝓝 (2 ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) * L)) := by
  have hl' : Tendsto (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp hl
  have hP : Tendsto (fun η : ℝ => pochhammer ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ))
      (2 * ℓ + 1) * ((η⁻¹ : ℝ) : ℂ) ^ (2 * ℓ + 1)) l (𝓝 (I ^ (2 * ℓ + 1))) := by
    simp_rw [pochhammer_mul_pow]
    rw [show I ^ (2 * ℓ + 1) = ∏ j ∈ Finset.range (2 * ℓ + 1),
      (I + ((ℓ : ℂ) + 1 - (2 * ℓ + 1 : ℕ) + j) * 0) by simp]
    refine tendsto_finsetProd _ fun j _ => ?_
    refine (tendsto_const_nhds.add (hl'.const_mul _)).congr' ?_
    filter_upwards [hρ] with η hη
    have : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h => by simp [h] at hη
    push_cast
    field_simp
    ring
  have hE : Tendsto (fun η : ℝ => exp (I * ((c / η : ℝ) : ℂ))) l (𝓝 1) := by
    have := ((hl'.const_mul (c : ℂ)).const_mul I).cexp
    simp only [mul_zero, exp_zero] at this
    refine this.congr fun η => ?_
    push_cast; ring_nf
  have := ((hP.mul hE).mul hU).const_mul (2 ^ (2 * ℓ + 1) * (-1) ^ ℓ * (-I) * (c : ℂ) ^ (ℓ + 1))
  rw [show (2 : ℂ) ^ (2 * ℓ + 1) * (-1) ^ ℓ * (-I) * (c : ℂ) ^ (ℓ + 1) *
      (I ^ (2 * ℓ + 1) * 1 * L) = 2 ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) * L by
    have hI : I ^ (2 * ℓ + 1) = I * (-1) ^ ℓ := by rw [pow_succ, pow_mul, I_sq]; ring
    have h1 : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [hI]; linear_combination (2 : ℂ) ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) * L * h1 +
      -(2 : ℂ) ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) * L * ((-1) ^ ℓ) ^ 2 * I_sq] at this
  refine this.congr' ?_
  filter_upwards [hρ] with η hρη
  have hη : η ≠ 0 := fun h => by simp [h] at hρη
  have h := coulombHPlus_mul_coulombC_eq ℓ hη hρη
  have : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
  rw [show (((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ : ℝ) : ℂ) =
    (((2 * ℓ + 1)! * coulombC ℓ η : ℝ) : ℂ) / (η : ℂ) ^ ℓ by push_cast; ring, ← mul_div_assoc, h]
  generalize Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) * kummerU ((ℓ : ℂ) + 1 + I * η)
    (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ((c / η : ℝ) : ℂ)) = GU
  generalize pochhammer ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) (2 * ℓ + 1) = P
  generalize exp (I * ((c / η : ℝ) : ℂ)) = E
  push_cast
  field_simp
  have hk : (η : ℂ) ^ ℓ * ((η : ℂ)⁻¹) ^ (ℓ * 2) = ((η : ℂ)⁻¹) ^ ℓ := by
    rw [show ℓ * 2 = ℓ + ℓ by ring, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ this,
      one_pow, one_mul]
  linear_combination (-(c : ℂ) * (c : ℂ) ^ ℓ * P * (η : ℂ)⁻¹ * E * GU) * hk

/-- `Γ(a-n) U(a, n+1, -2ic/η)` for `a = ℓ+1+iη`, `n = 2ℓ+1`, `|η| → ∞` with `c/η > 0` and
`η/|a| → s`: the confluent limit at `w = 2c`, `λ = log(2c/s) + i(arcsin s - π/2)`. -/
private theorem tendsto_Gamma_mul_kummerU_coulomb (ℓ : ℕ) {c s : ℝ} (hc : c ≠ 0) (hs0 : s ≠ 0)
    {l : Filter ℝ} (hl : Tendsto (fun η : ℝ => η⁻¹) l (𝓝 0))
    (habs : Tendsto (fun η : ℝ => |η|) l atTop)
    (hs : Tendsto (fun η : ℝ => η / ‖(ℓ : ℂ) + 1 + I * η‖) l (𝓝 s))
    (hρ : ∀ᶠ η in l, 0 < c / η) :
    Tendsto (fun η : ℝ => Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) *
      kummerU ((ℓ : ℂ) + 1 + I * η) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ((c / η : ℝ) : ℂ))) l
      (𝓝 ((-1 : ℂ) ^ (2 * ℓ + 1 + 1) / ((2 * ℓ + 1)! : ℂ) *
        ∑' k : ℕ, (2 * c : ℂ) ^ k / (pochhammer ((2 * ℓ + 1 : ℕ) + 1 : ℂ) k * k !) *
          (((Real.log (2 * c / s) : ℂ) + (Real.arcsin s - π / 2) * I) -
            Complex.digamma (1 + k) - Complex.digamma ((2 * ℓ + 1 : ℕ) + k + 1)) +
        ∑ k ∈ Finset.Icc 1 (2 * ℓ + 1), ((k - 1)! : ℂ) / ((2 * ℓ + 1 - k)! : ℂ) *
          ((-1) ^ (2 * ℓ + 1 - k) / (2 * c : ℂ) ^ k))) := by
  refine tendsto_Gamma_mul_kummerU_nat (2 * ℓ + 1) (Eventually.of_forall fun η => by simp)
    (tendsto_atTop_mono (fun η => abs_im_le_norm _) (by simpa using habs)) ?_
    (by exact_mod_cast mul_ne_zero two_ne_zero hc) ?_
    (tendsto_log_add_log_coulomb ℓ hc hs0 hs hρ)
  · filter_upwards [hρ] with η hη using neg_two_I_mul_mem_slitPlane hη
  · have hl' : Tendsto (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) l (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp hl
    have := (hl'.const_mul (-2 * I * c * (ℓ + 1))).const_add (2 * c : ℂ)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hρ] with η hη
    have : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h => by simp [h] at hη
    push_cast
    field_simp
    linear_combination (c * η : ℂ) * I_sq

/-- `exp(-i n π/2) = (-i)^n`. -/
private theorem exp_neg_I_mul_nat_mul_pi_div_two (n : ℕ) : exp (-(I * n * π / 2)) = (-I) ^ n := by
  rw [← exp_neg_I_mul_pi_div_two, ← exp_nat_mul]; ring_nf

/-- The limit of `Γ(a-n) U(a, n+1, z)` at `w = 2c > 0`, `λ = ln(2c)` (`n = 2ℓ+1`), in terms of
`K_{2ℓ+1}` (DLMF 10.8.1 and 10.27.8). -/
theorem tricomi_limit_eq_besselK (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    2 ^ (ℓ + 1) * Real.sqrt (2 * c) * besselK (2 * ℓ + 1) (Real.sqrt (8 * c)) =
      (2 : ℂ) ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) *
        ((-1 : ℂ) ^ (2 * ℓ + 1 + 1) / ((2 * ℓ + 1)! : ℂ) *
          ∑' k : ℕ, (2 * c : ℂ) ^ k / (pochhammer (((2 * ℓ + 1 : ℕ) : ℂ) + 1) k * k !) *
            ((Real.log (2 * c) : ℂ) - Complex.digamma (1 + k) -
              Complex.digamma (((2 * ℓ + 1 : ℕ) : ℂ) + k + 1)) +
          ∑ k ∈ Finset.Icc 1 (2 * ℓ + 1), ((k - 1)! : ℂ) / ((2 * ℓ + 1 - k)! : ℂ) *
            ((-1) ^ (2 * ℓ + 1 - k) / (2 * c : ℂ) ^ k)) := by
  set s : ℝ := Real.sqrt (2 * c) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  have hmem : 2 * (I * s) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp [hs0.ne']
  have hid := tricomi_limit_eq_bessel (2 * ℓ + 1) hmem (Real.log (2 * c) : ℂ)
  rw [show -(I * (s : ℂ)) ^ 2 = 2 * c by rw [mul_pow, I_sq, ← ofReal_pow, hss]; push_cast; ring]
    at hid
  have hI0 : (I * (s : ℂ)) ^ (2 * ℓ + 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hs0.ne'))
  have hlog : (Real.log (2 * c) : ℂ) - 2 * log (I * s) = -(π * I) := by
    rw [log_mul_ofReal s hs0 I I_ne_zero, log_I, ← hss, Real.log_pow]
    push_cast; ring
  have h8 : Real.sqrt (8 * c) = 2 * s := by
    rw [hsdef, show 8 * c = 2 ^ 2 * (2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have harg : arg (2 * (I * (s : ℂ))) = π / 2 :=
    arg_eq_pi_div_two_iff.2 ⟨by simp, by simp [hs0]⟩
  have hK := hankelH1_eq_besselK ((2 * ℓ + 1 : ℕ) : ℂ) hmem (by rw [harg]; linarith [Real.pi_pos])
  have h2s : -I * (2 * (I * (s : ℂ))) = ((2 * s : ℝ) : ℂ) := by
    push_cast; linear_combination (-2 * (s : ℂ)) * I_sq
  rw [hankelH1_def, exp_neg_I_mul_nat_mul_pi_div_two, h2s, ← h8] at hK
  rw [← mul_right_inj' hI0]
  conv_rhs => rw [mul_left_comm, hid, hlog]
  push_cast at hK ⊢
  have hssC : (s : ℂ) ^ 2 = 2 * c := by rw [← ofReal_pow, hss]; push_cast; ring
  have e1 : (I * (s : ℂ)) ^ (2 * ℓ + 1) = I * (-1) ^ ℓ * s * (2 * c) ^ ℓ := by
    rw [mul_pow, pow_succ, pow_mul, pow_succ (s : ℂ), pow_mul, I_sq, hssC]; ring
  have e2 : (-I) ^ (2 * ℓ + 1) = -I * (-1) ^ ℓ := by rw [pow_succ, pow_mul, neg_sq, I_sq]; ring
  have e3 : (-1 : ℂ) ^ (2 * ℓ + 1 + 1) = 1 := by
    rw [show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul]; simp
  rw [e2] at hK
  rw [e1, e3]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hJ : besselJ (2 * ℓ + 1) (2 * (I * s)) = 2 / (π * I) * (-I * (-1) ^ ℓ) *
      besselK (2 * ℓ + 1) (Real.sqrt (8 * c)) - I * besselY (2 * ℓ + 1) (2 * (I * s)) := by
    linear_combination hK
  rw [hJ]
  field_simp
  linear_combination (I * (-1) ^ ℓ * (2 * (c : ℂ)) ^ ℓ * 2 ^ (ℓ + 1) *
    besselK (2 * ℓ + 1) (Real.sqrt (8 * c))) * hssC - (2 ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) *
    π * besselY (2 * ℓ + 1) (I * s * 2)) * I_sq


/-- The `H^+` limit behind DLMF 33.10.3: as `η → +∞` with `c > 0`,
`H^+_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ → 2^{ℓ+1} (2c)^{1/2} K_{2ℓ+1}((8c)^{1/2})`. -/
private theorem tendsto_coulombHPlus_eta_atTop (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun η : ℝ => coulombHPlus ℓ η (c / η) *
        (((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ : ℝ) : ℂ)) atTop
      (𝓝 (2 ^ (ℓ + 1) * Real.sqrt (2 * c) * besselK (2 * ℓ + 1) (Real.sqrt (8 * c)))) := by
  have hρ : ∀ᶠ η : ℝ in atTop, 0 < c / η :=
    (eventually_gt_atTop 0).mono fun η h => div_pos hc h
  have hs := tendsto_div_norm_coulomb ℓ (σ := 1) tendsto_inv_atTop_zero
    ((eventually_gt_atTop 0).mono fun η h => ⟨h.ne', by simp [sign_pos h]⟩)
  have hH := tendsto_coulombHPlus_eta ℓ tendsto_inv_atTop_zero hρ
    (tendsto_Gamma_mul_kummerU_coulomb ℓ hc.ne' one_ne_zero tendsto_inv_atTop_zero
      (tendsto_abs_atTop_atTop) hs hρ)
  rw [Real.arcsin_one, div_one, ofReal_div, ofReal_ofNat, sub_self, zero_mul, add_zero] at hH
  rwa [tricomi_limit_eq_besselK ℓ hc]

/-- **The `G` conjunct of DLMF 33.10.3**: as `η → ∞` with `ηρ = c > 0` fixed,
`G_ℓ ∼ 2(2η)^ℓ/((2ℓ+1)! C_ℓ(η)) (2ηρ)^{1/2} K_{2ℓ+1}((8ηρ)^{1/2})`. -/
theorem coulombG_isEquivalent_eta_atTop (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ)) ~[atTop]
      (fun η => (2 * (2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) * Real.sqrt (2 * c) : ℝ) *
        besselK (2 * ℓ + 1) (Real.sqrt (8 * c))) := by
  obtain ⟨r, hr, hK⟩ := besselK_ofReal_pos (2 * ℓ + 1 : ℝ) (x := Real.sqrt (8 * c))
    (Real.sqrt_pos.2 (by positivity))
  push_cast at hK
  have hH := tendsto_coulombHPlus_eta_atTop ℓ hc
  rw [hK] at hH
  have hRe := (Complex.continuous_re.tendsto _).comp hH
  set M : ℝ := 2 ^ (ℓ + 1) * Real.sqrt (2 * c) * r with hM
  have hM0 : 0 < M := by positivity
  have hlim : Tendsto (fun η : ℝ => ((coulombG ℓ η (c / η) *
      ((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ) / M : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := ((continuous_ofReal.tendsto _).comp (hRe.div_const M))
    rw [show ((2 : ℂ) ^ (ℓ + 1) * (Real.sqrt (2 * c) : ℂ) * (r : ℂ)).re / M = 1 by
      rw [show (2 : ℂ) ^ (ℓ + 1) * (Real.sqrt (2 * c) : ℂ) * (r : ℂ) = ((M : ℝ) : ℂ) by
        rw [hM]; push_cast; ring, ofReal_re, div_self hM0.ne'], ofReal_one] at h
    refine h.congr fun η => ?_
    simp only [Function.comp_apply, re_mul_ofReal, coulombG_def]
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with η hη
  have := (coulombC_pos ℓ η).ne'
  have := hη.ne'
  simp only [Pi.div_apply]
  rw [hK, hM]
  push_cast
  simp only [mul_pow]
  field_simp
  ring

/-- `G_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ → 2^{ℓ+1} (2c)^{1/2} r` as `η → +∞`, `c > 0`, where
`r = K_{2ℓ+1}((8c)^{1/2})` (real). -/
private theorem tendsto_coulombG_mul_eta_atTop (ℓ : ℕ) {c : ℝ} (hc : 0 < c) {r : ℝ}
    (hK : besselK (2 * ℓ + 1) (Real.sqrt (8 * c)) = r) :
    Tendsto (fun η : ℝ => coulombG ℓ η (c / η) * ((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ)) atTop
      (𝓝 (2 ^ (ℓ + 1) * Real.sqrt (2 * c) * r)) := by
  have hH := tendsto_coulombHPlus_eta_atTop ℓ hc
  rw [hK] at hH
  have hRe := (Complex.continuous_re.tendsto _).comp hH
  rw [show (2 : ℂ) ^ (ℓ + 1) * (Real.sqrt (2 * c) : ℂ) * (r : ℂ) =
    ((2 ^ (ℓ + 1) * Real.sqrt (2 * c) * r : ℝ) : ℂ) by push_cast; ring, ofReal_re] at hRe
  exact hRe.congr fun η => by simp only [Function.comp_apply, re_mul_ofReal, coulombG_def]

/-- `(1/c + 1) 2s K_1(2s) - 2s K_3(2s) = -4 K_0(2s)` for `s = (2c)^{1/2} > 0` (DLMF 10.29.1). -/
private theorem besselK_coulomb_deriv_identity {c : ℝ} (hc : 0 < c) :
    (1 / c + 1) * (2 * Real.sqrt (2 * c) * besselK 1 (Real.sqrt (8 * c))) -
      2 * Real.sqrt (2 * c) * besselK 3 (Real.sqrt (8 * c)) =
      -4 * besselK 0 (Real.sqrt (8 * c)) := by
  set s : ℝ := Real.sqrt (2 * c) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have h8 : Real.sqrt (8 * c) = 2 * s := by
    rw [hsdef, show 8 * c = 2 ^ 2 * (2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hz : ((2 * s : ℝ) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simp [hs0]
  have h1 := besselK_add_sub 1 hz
  have h2 := besselK_add_sub 2 hz
  rw [show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) - 1 = 0 by norm_num] at h1
  rw [show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) - 1 = 1 by norm_num] at h2
  have hc' : (c : ℂ) = (s : ℂ) ^ 2 / 2 := by
    rw [← ofReal_pow, hsdef, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  rw [h8, hc']
  push_cast at h1 h2 ⊢
  field_simp at h1 h2 ⊢
  linear_combination 4 * h1 + 2 * (s : ℂ) * h2

/-- The `G` conjunct of DLMF 33.10.5, given the asymptotic form of `C_0(η)` (DLMF 33.10.6): as
`η → ∞` with `ηρ = c > 0` fixed, `G_0' ∼ -2 e^{πη} (2η/π)^{1/2} K_0((8ηρ)^{1/2})`. -/
theorem coulombG_zero_deriv_isEquivalent_eta_atTop {c : ℝ} (hc : 0 < c)
    (hC : (fun η => coulombC 0 η) ~[atTop]
      (fun η => Real.sqrt (2 * π * η) * Real.exp (-π * η))) :
    (fun η : ℝ => ((deriv (coulombG 0 η) (c / η) : ℝ) : ℂ)) ~[atTop]
      (fun η => (-2 * Real.exp (π * η) * Real.sqrt (2 * η / π) : ℝ) *
        besselK 0 (Real.sqrt (8 * c))) := by
  have hx : 0 < Real.sqrt (8 * c) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨k0, hk0, hK0⟩ := besselK_ofReal_pos 0 hx
  obtain ⟨k1, -, hK1⟩ := besselK_ofReal_pos 1 hx
  obtain ⟨k3, -, hK3⟩ := besselK_ofReal_pos 3 hx
  push_cast at hK0 hK1 hK3
  have hG0 := tendsto_coulombG_mul_eta_atTop 0 hc (r := k1)
    (by rw [show (2 : ℂ) * ((0 : ℕ) : ℂ) + 1 = 1 by norm_num]; exact hK1)
  have hG1 := tendsto_coulombG_mul_eta_atTop 1 hc (r := k3)
    (by rw [show (2 : ℂ) * ((1 : ℕ) : ℂ) + 1 = 3 by norm_num]; exact hK3)
  have hid := besselK_coulomb_deriv_identity hc
  rw [hK0, hK1, hK3] at hid
  have hid' : (1 / c + 1) * (2 ^ (0 + 1) * Real.sqrt (2 * c) * k1) -
      2 ^ (1 + 1) * Real.sqrt (2 * c) * k3 / 2 = -4 * k0 := by
    apply ofReal_injective; push_cast; linear_combination hid
  have hB := (hG0.const_mul (1 / c + 1)).sub (hG1.div_const 2)
  rw [hid'] at hB
  have hk : -4 * k0 ≠ 0 := by positivity
  have hD : (fun η : ℝ => deriv (coulombG 0 η) (c / η)) ~[atTop]
      (fun η => η / (Real.sqrt (2 * π * η) * Real.exp (-π * η)) * (-4 * k0)) := by
    refine (((IsEquivalent.refl (u := fun η : ℝ => η)).div hC).mul
      ((isEquivalent_const_iff_tendsto hk).2 hB)).congr_left ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    have hρ : 0 < c / η := div_pos hc hη
    have h0 := (coulombC_pos 0 η).ne'
    have := (coulombC_pos 1 η).ne'
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [deriv_coulombG_upper 0 η hρ, recurrenceS_def, recurrenceR_eq_coulombC_div 0 η]
    norm_num
    field_simp
    ring
  have hev : (fun η => η / (Real.sqrt (2 * π * η) * Real.exp (-π * η)) * (-4 * k0)) =ᶠ[atTop]
      fun η => -2 * Real.exp (π * η) * Real.sqrt (2 * η / π) * k0 := by
    filter_upwards [eventually_gt_atTop 0] with η hη
    have hsq : Real.sqrt (2 * π * η) * Real.sqrt (2 * η / π) = 2 * η := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * π * η * (2 * η / π) = (2 * η) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have he : Real.exp (π * η) * Real.exp (-π * η) = 1 := by
      rw [← Real.exp_add]; simp
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (2 * k0 * Real.sqrt (2 * π * η) * Real.sqrt (2 * η / π)) * he +
      2 * k0 * hsq
  have key : ∀ {u v : ℝ → ℝ}, u ~[atTop] v → (fun x => (u x : ℂ)) ~[atTop] (fun x => (v x : ℂ)) :=
    fun {u v} h => by
      rw [IsEquivalent, ← isLittleO_norm_norm]
      simpa [← ofReal_sub, norm_real, Function.comp_def] using h.isLittleO.norm_norm
  convert key (hD.congr_right hev) using 2 with η
  rw [hK0]
  push_cast
  ring

/-- The limit of `Γ(a-n) U(a, n+1, z)` at `w = 2c < 0` (`n = 2ℓ+1`, `u = (-2c)^{1/2}`, `λ` as in
`tendsto_Gamma_mul_kummerU_coulomb` with `s = -1`) in terms of `J_n(2u)` and `Y_n(2u)`
(DLMF 10.8.1). -/
theorem tricomi_limit_eq_besselY (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    (-1 : ℂ) ^ (2 * ℓ + 1 + 1) / ((2 * ℓ + 1)! : ℂ) *
        ∑' k : ℕ, (2 * c : ℂ) ^ k / (pochhammer (((2 * ℓ + 1 : ℕ) : ℂ) + 1) k * k !) *
          (((Real.log (2 * c / -1) : ℂ) + (Real.arcsin (-1) - π / 2) * I) -
            Complex.digamma (1 + k) - Complex.digamma (((2 * ℓ + 1 : ℕ) : ℂ) + k + 1)) +
        ∑ k ∈ Finset.Icc 1 (2 * ℓ + 1), ((k - 1)! : ℂ) / ((2 * ℓ + 1 - k)! : ℂ) *
          ((-1) ^ (2 * ℓ + 1 - k) / (2 * c : ℂ) ^ k) =
      (-1) ^ (2 * ℓ + 1 + 1) *
        (-(π * I) * besselJ ((2 * ℓ + 1 : ℕ) : ℂ) (2 * (Real.sqrt (-2 * c) : ℂ)) +
          π * besselY ((2 * ℓ + 1 : ℕ) : ℂ) (2 * (Real.sqrt (-2 * c) : ℂ))) /
        (Real.sqrt (-2 * c) : ℂ) ^ (2 * ℓ + 1) := by
  set u : ℝ := Real.sqrt (-2 * c)
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have huu : u ^ 2 = -2 * c := Real.sq_sqrt (by linarith)
  have hmem : 2 * (u : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simp [hu0]
  have hid := tricomi_limit_eq_bessel (2 * ℓ + 1) hmem
    ((Real.log (2 * c / -1) : ℂ) + (Real.arcsin (-1) - π / 2) * I)
  rw [show -(u : ℂ) ^ 2 = 2 * c by rw [← ofReal_pow, huu]; push_cast; ring] at hid
  have hlog : (Real.log (2 * c / -1) : ℂ) + (Real.arcsin (-1) - π / 2) * I - 2 * log u =
      -(π * I) := by
    rw [← ofReal_log hu0.le, Real.arcsin_neg_one, show 2 * c / -1 = u ^ 2 by rw [huu]; ring,
      Real.log_pow]
    push_cast; ring
  have hun : (u : ℂ) ^ (2 * ℓ + 1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hu0.ne')
  rw [hlog, mul_comm] at hid
  exact eq_div_of_mul_eq hun hid

/-- `2^{2ℓ+1} c^{ℓ+1} π y/u^{2ℓ+1}/(-π(-2)^ℓ) = u y` when `u² = -2c`, `u > 0`. -/
private theorem atBot_value_eq (ℓ : ℕ) {c u : ℝ} (y : ℝ) (hu0 : 0 < u) (huu : u ^ 2 = -2 * c) :
    2 ^ (2 * ℓ + 1) * c ^ (ℓ + 1) * π * y / u ^ (2 * ℓ + 1) / (-π * (-2) ^ ℓ) = u * y := by
  have hc' : c = -(u ^ 2) / 2 := by linarith
  rw [hc', show (-(u ^ 2) / 2 : ℝ) = (-1) * (u ^ 2 / 2) by ring,
    show (-2 : ℝ) = (-1) * 2 by ring, mul_pow, mul_pow]
  have := Real.pi_pos
  have h2 : (1 / 2 : ℝ) ^ ℓ * 2 ^ ℓ = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (u ^ 2 * u ^ (ℓ * 2) * y * (-1) ^ ℓ * 2 ^ ℓ) * h2

/-- **The `G` conjunct of DLMF 33.10.7** (error `o(1)`): as `η → -∞` with `ηρ = c < 0` fixed,
`G_ℓ (2ℓ+1)! C_ℓ(η)/(-π(-2η)^ℓ) → (-2c)^{1/2} Y_{2ℓ+1}((-8c)^{1/2})`. -/
theorem tendsto_coulombG_eta_atBot (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ) /
        ((-π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) : ℝ) : ℂ)) atBot
      (𝓝 (Real.sqrt (-2 * c) * besselY (2 * ℓ + 1) (Real.sqrt (-8 * c)))) := by
  have hρ : ∀ᶠ η : ℝ in atBot, 0 < c / η :=
    (eventually_lt_atBot 0).mono fun η h => div_pos_of_neg_of_neg hc h
  have hs := tendsto_div_norm_coulomb ℓ (σ := -1) tendsto_inv_atBot_zero
    ((eventually_lt_atBot 0).mono fun η h => ⟨h.ne, by simp [sign_neg h]⟩)
  have hH := tendsto_coulombHPlus_eta ℓ tendsto_inv_atBot_zero hρ
    (tendsto_Gamma_mul_kummerU_coulomb ℓ hc.ne (by norm_num) tendsto_inv_atBot_zero
      tendsto_abs_atBot_atTop hs hρ)
  rw [tricomi_limit_eq_besselY ℓ hc] at hH
  set u : ℝ := Real.sqrt (-2 * c) with hudef
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have huu : u ^ 2 = -2 * c := Real.sq_sqrt (by linarith)
  have h8 : Real.sqrt (-8 * c) = 2 * u := by
    rw [hudef, show -8 * c = 2 ^ 2 * (-2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hRe := (Complex.continuous_re.tendsto _).comp hH
  simp only [Function.comp_def, re_mul_ofReal, ← coulombG_def] at hRe
  obtain ⟨y, hy⟩ : ∃ y : ℝ, besselY (2 * ℓ + 1) (2 * (u : ℂ)) = y := ⟨_, by
    have := besselY_ofReal_eq_re (2 * ℓ + 1) (2 * u) (by positivity)
    push_cast at this; exact this⟩
  obtain ⟨j, hj⟩ : ∃ j : ℝ, besselJ (2 * ℓ + 1) (2 * (u : ℂ)) = j := ⟨_, by
    have := besselJ_ofReal_eq_re (2 * ℓ + 1) (2 * u) (by positivity)
    push_cast at this; exact this⟩
  rw [h8]
  push_cast at hRe ⊢
  rw [hy, hj] at hRe
  rw [hy]
  have e3 : (-1 : ℂ) ^ (2 * ℓ + 1 + 1) = 1 := by
    rw [show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul]; simp
  set A : ℝ := 2 ^ (2 * ℓ + 1) * c ^ (ℓ + 1) * π * y / u ^ (2 * ℓ + 1) with hA
  have hE : (2 : ℂ) ^ (2 * ℓ + 1) * (c : ℂ) ^ (ℓ + 1) * ((-1) ^ (2 * ℓ + 1 + 1) *
      (-(π * I) * (j : ℂ) + π * (y : ℂ)) / (u : ℂ) ^ (2 * ℓ + 1)) =
      (A : ℂ) + ((-(2 ^ (2 * ℓ + 1) * c ^ (ℓ + 1) * π * j / u ^ (2 * ℓ + 1)) : ℝ) : ℂ) * I := by
    rw [e3, hA]; push_cast; field_simp; ring
  rw [hE] at hRe
  simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at hRe
  have hval : A / (-π * (-2) ^ ℓ) = u * y := atBot_value_eq ℓ y hu0 huu
  have h := (continuous_ofReal.tendsto _).comp (hRe.div_const (-π * (-2) ^ ℓ))
  rw [hval] at h
  push_cast at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with η hη
  have := (coulombC_pos ℓ η).ne'
  have := hη.ne
  have := Real.pi_ne_zero
  simp only [Function.comp_apply]
  push_cast
  simp only [mul_pow]
  field_simp

end ConfluentLimit

end DLMF.Coulomb
