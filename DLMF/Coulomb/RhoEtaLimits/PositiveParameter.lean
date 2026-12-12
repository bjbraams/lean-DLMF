/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import DLMF.Bessel.Basic.Definitions
import all DLMF.Coulomb.RhoEtaLimits.PhaseAndNormalization
import all DLMF.Coulomb.RhoEtaLimits.FixedProduct
import DLMF.Coulomb.Basic.Properties
import DLMF.Coulomb.RhoEtaAsymptotics
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Elementary
import DLMFMathlib.Analysis.Asymptotics.Isometry

/-!
# Coulomb waves at large positive parameter

For `η → +∞` and `ηρ = c > 0`, `coulomb_isEquivalent_eta_atTop` gives the equivalents
of `F_ℓ` and `G_ℓ` in terms of the modified Bessel functions `I` and `K`.
The order-zero specializations include the radial derivatives (DLMF 33.10.3–5).
Real equivalents pass to complex scalars by `RCLike.isEquivalent_ofReal_iff`.
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Bessel

/-- `(2c)^{1/2} I_{2ℓ+1}((8c)^{1/2}) = (2c)^{ℓ+1} ₀F̃₁(;2ℓ+2;2c)` for `c > 0`. -/
private lemma sqrt_mul_besselI_eq (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (2 * c) : ℂ) * besselI (2 * ℓ + 1) (Real.sqrt (8 * c)) =
      ((2 * c) ^ (ℓ + 1) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c) := by
  have h8 : Real.sqrt (8 * c) = 2 * Real.sqrt (2 * c) := by
    rw [show 8 * c = 2 ^ 2 * (2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs : (Real.sqrt (2 * c) : ℂ) ^ 2 = 2 * c := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  rw [besselI_def, h8, show (2 * (ℓ : ℂ) + 1 + 1) = 2 * ℓ + 2 by ring]
  push_cast
  rw [show (2 * (Real.sqrt (2 * c) : ℂ)) ^ 2 / 4 = 2 * c by rw [mul_pow, hs]; ring,
    show 2 * (Real.sqrt (2 * c) : ℂ) / 2 = Real.sqrt (2 * c) by ring,
    show (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    ← mul_assoc, ← pow_succ', show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul, hs]

/-- **DLMF 33.10.3**: as `η → ∞` with `ηρ = c > 0` fixed,
`F_ℓ ∼ (2ℓ+1)! C_ℓ(η)/(2η)^{ℓ+1} (2ηρ)^{1/2} I_{2ℓ+1}((8ηρ)^{1/2})` and
`G_ℓ ∼ 2(2η)^ℓ/((2ℓ+1)! C_ℓ(η)) (2ηρ)^{1/2} K_{2ℓ+1}((8ηρ)^{1/2})`. -/
@[dlmf 33.10.E3]
theorem coulomb_isEquivalent_eta_atTop (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ)) ~[atTop]
      (fun η => ((2 * ℓ + 1)! * coulombC ℓ η / (2 * η) ^ (ℓ + 1) * Real.sqrt (2 * c) : ℝ) *
        besselI (2 * ℓ + 1) (Real.sqrt (8 * c))) ∧
    (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ)) ~[atTop]
      (fun η => (2 * (2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) * Real.sqrt (2 * c) : ℝ) *
        besselK (2 * ℓ + 1) (Real.sqrt (8 * c))) := by
  refine ⟨?_, coulombG_isEquivalent_eta_atTop ℓ hc⟩
  have hl0 : ∀ᶠ η : ℝ in atTop, η ≠ 0 := (eventually_gt_atTop 0).mono fun η h => h.ne'
  have h := (tendsto_coulombF_eta ℓ hc.ne' tendsto_inv_atTop_zero hl0).const_mul
    (((2 * c) ^ (ℓ + 1) : ℂ) / (2 * ℓ + 1)!)
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * ℓ + 1).factorial_ne_zero
  rw [← mul_assoc, div_mul_cancel₀ _ hf, ← sqrt_mul_besselI_eq ℓ hc] at h
  set K : ℂ := (Real.sqrt (2 * c) : ℂ) * besselI (2 * ℓ + 1) (Real.sqrt (8 * c)) with hK
  have hK0 : K ≠ 0 := by
    obtain ⟨r, hr, hI⟩ := besselI_ofReal_pos (ν := 2 * ℓ + 1) (x := Real.sqrt (8 * c))
      (by have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith) (Real.sqrt_pos.2 (by positivity))
    push_cast at hI
    rw [hK, hI]
    exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
      (ofReal_ne_zero.2 hr.ne')
  refine isEquivalent_of_tendsto_one ?_
  have h' := h.div_const K
  rw [div_self hK0] at h'
  refine h'.congr' ?_
  filter_upwards [hl0] with η hη
  have := right_ne_zero_of_mul hK0
  have := ofReal_ne_zero.2 (coulombC_pos ℓ η).ne'
  have := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity : 0 < 2 * c)).ne'
  have := ofReal_ne_zero.2 hc.ne'
  have := ofReal_ne_zero.2 hη
  simp only [Pi.div_apply, hK]
  push_cast
  field_simp
  rw [div_pow, mul_pow, mul_pow]
  field_simp

/-- The square-root algebra behind DLMF 33.10.4. -/
private lemma sqrt_two_pi_mul_sqrt_two_div {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    Real.sqrt (2 * π * η) * Real.sqrt (2 * c) / (2 * η) = Real.sqrt (π * (c / η)) := by
  rw [← Real.sqrt_mul (by positivity), div_eq_iff (by positivity),
    show 2 * π * η * (2 * c) = π * (c / η) * (2 * η) ^ 2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **DLMF 33.10.4**: as `η → ∞` with `ηρ = c > 0` fixed,
`F_0 ∼ e^{-πη} (πρ)^{1/2} I_1((8ηρ)^{1/2})` and `G_0 ∼ 2 e^{πη} (ρ/π)^{1/2} K_1((8ηρ)^{1/2})`. -/
@[dlmf 33.10.E4]
theorem coulomb_zero_isEquivalent_eta_atTop {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => (coulombF 0 η (c / η) : ℂ)) ~[atTop]
      (fun η => (Real.exp (-π * η) * Real.sqrt (π * (c / η)) : ℝ) *
        besselI 1 (Real.sqrt (8 * c))) ∧
    (fun η : ℝ => (coulombG 0 η (c / η) : ℂ)) ~[atTop]
      (fun η => (2 * Real.exp (π * η) * Real.sqrt (c / η / π) : ℝ) *
        besselK 1 (Real.sqrt (8 * c))) := by
  obtain ⟨hF, hG⟩ := coulomb_isEquivalent_eta_atTop 0 hc
  have hC := coulombC_zero_isEquivalent_atTop
  simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hF hG
  have cast_mul {p q : ℝ → ℝ} (h : p ~[atTop] q) (K : ℂ) :
      (fun η => (p η : ℂ) * K) ~[atTop] (fun η => (q η : ℂ) * K) :=
    ((RCLike.isEquivalent_ofReal_iff (K := ℂ)).2 h).mul IsEquivalent.refl
  refine ⟨hF.trans (cast_mul ?_ _), hG.trans (cast_mul ?_ _)⟩
  · refine (hC.mul (IsEquivalent.refl (u := fun η : ℝ => Real.sqrt (2 * c) / (2 * η)))).congr_left
      ?_ |>.congr_right ?_
    · exact Eventually.of_forall fun η => by simp only [Pi.mul_apply]; ring
    · filter_upwards [eventually_gt_atTop 0] with η hη
      simp only [Pi.mul_apply]
      rw [← sqrt_two_pi_mul_sqrt_two_div hη hc]
      ring
  · refine (hC.inv.mul (IsEquivalent.refl (u := fun _ : ℝ => 2 * Real.sqrt (2 * c)))).congr_left
      ?_ |>.congr_right ?_
    · exact Eventually.of_forall fun η => by simp only [Pi.mul_apply, Pi.inv_apply]; ring
    · filter_upwards [eventually_gt_atTop 0] with η hη
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [show c / η / π = 2 * c / (2 * π * η) by field_simp, Real.sqrt_div (by positivity),
        show -π * η = -(π * η) by ring, Real.exp_neg]
      have : 0 < Real.sqrt (2 * π * η) := Real.sqrt_pos.2 (by positivity)
      field_simp

/-- **DLMF 33.10.5**: as `η → ∞` with `ηρ = c > 0` fixed,
`F_0' ∼ e^{-πη} (2πη)^{1/2} I_0((8ηρ)^{1/2})` and
`G_0' ∼ -2 e^{πη} (2η/π)^{1/2} K_0((8ηρ)^{1/2})` (derivatives in `ρ` at `ρ = c/η`). -/
@[dlmf 33.10.E5]
theorem coulomb_zero_deriv_isEquivalent_eta_atTop {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ)) ~[atTop]
      (fun η => (Real.exp (-π * η) * Real.sqrt (2 * π * η) : ℝ) *
        besselI 0 (Real.sqrt (8 * c))) ∧
    (fun η : ℝ => ((deriv (coulombG 0 η) (c / η) : ℝ) : ℂ)) ~[atTop]
      (fun η => (-2 * Real.exp (π * η) * Real.sqrt (2 * η / π) : ℝ) *
        besselK 0 (Real.sqrt (8 * c))) := by
  refine ⟨?_, coulombG_zero_deriv_isEquivalent_eta_atTop hc coulombC_zero_isEquivalent_atTop⟩
  have hl0 : ∀ᶠ η : ℝ in atTop, η ≠ 0 := (eventually_gt_atTop 0).mono fun η h => h.ne'
  have hX0 := tendsto_coulombF_eta 0 hc.ne' tendsto_inv_atTop_zero hl0
  have hX1 := tendsto_coulombF_eta 1 hc.ne' tendsto_inv_atTop_zero hl0
  have hr : Tendsto (fun η : ℝ => (1 : ℂ) + ((η⁻¹ : ℝ) : ℂ) ^ 2) atTop (𝓝 1) := by
    simpa using (((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).pow 2).const_add
      (1 : ℂ)
  set Q : ℝ → ℂ := fun η => (1 + c : ℂ) * ((coulombF 0 η (c / η) : ℂ) /
      ((coulombC 0 η * (c / η) ^ (0 + 1) : ℝ) : ℂ)) - (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) *
      ((c : ℂ) ^ 2 / 3) * ((coulombF 1 η (c / η) : ℂ) /
      ((coulombC 1 η * (c / η) ^ (1 + 1) : ℝ) : ℂ))
  have hI : besselI 0 (Real.sqrt (8 * c)) =
      regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)} (2 * c) := by
    rw [besselI_def, cpow_zero, one_mul, zero_add, ← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring_nf
  have hQ : Tendsto Q atTop (𝓝 (besselI 0 (Real.sqrt (8 * c)))) := by
    have := (hX0.const_mul (1 + c : ℂ)).sub ((hr.mul_const ((c : ℂ) ^ 2 / 3)).mul hX1)
    convert this using 2
    rw [hI, one_mul, coulomb_eta_deriv_limit]
  have hQe : ∀ᶠ η in atTop, (coulombC 0 η : ℂ) * Q η = ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) :=
    (eventually_gt_atTop 0).mono fun η hη =>
      (deriv_coulombF_zero_eta_eq hc.ne' hη.ne' (div_pos hc hη)).symm
  have hC := coulombC_zero_isEquivalent_atTop
  have hCc : (fun η => (coulombC 0 η : ℂ)) ~[atTop]
      (fun η => ((Real.exp (-π * η) * Real.sqrt (2 * π * η) : ℝ) : ℂ)) := by
    have := (RCLike.isEquivalent_ofReal_iff (K := ℂ)).2 hC
    exact this.congr_right (Eventually.of_forall fun η =>
      congrArg Complex.ofReal (mul_comm (Real.sqrt (2 * π * η)) (Real.exp (-π * η))))
  have hI0 : besselI 0 (Real.sqrt (8 * c)) ≠ 0 := by
    obtain ⟨r, hr, hI'⟩ := besselI_ofReal_pos (ν := 0) (x := Real.sqrt (8 * c)) (by norm_num)
      (Real.sqrt_pos.2 (by positivity))
    push_cast at hI'
    exact hI' ▸ ofReal_ne_zero.2 hr.ne'
  exact (hCc.mul ((isEquivalent_const_iff_tendsto hI0).2 hQ)).congr_left hQe

end DLMF.Coulomb
