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
import DLMF.Coulomb.RhoEtaRate

/-!
# Coulomb waves at large negative parameter

For `η → -∞` and `ηρ = c < 0`, `coulomb_eta_atBot'` gives the limits of normalized
`F_ℓ` and `G_ℓ` in terms of the Bessel functions `J` and `Y`.
The order-zero estimates `coulomb_zero_eta_atBot'` and `coulomb_zero_deriv_eta_atBot`
control the waves and their radial derivatives (DLMF 33.10.7–9).
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Bessel

/-- `1 = O(|η|^{1/4})` as `η → -∞`. -/
private theorem isBigO_one_abs_rpow_quarter_atBot :
    (fun _ : ℝ => (1 : ℝ)) =O[atBot] (fun η : ℝ => |η| ^ (1 / 4 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
  rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _)]
  exact Real.one_le_rpow (by rw [abs_of_neg (by linarith : η < 0)]; linarith) (by norm_num)

/-- `|η|^{-1/2} = O(|η|^{-1/4})` as `η → -∞`. -/
private theorem isBigO_abs_rpow_neg_half_quarter_atBot :
    (fun η : ℝ => |η| ^ (-(1 / 2) : ℝ)) =O[atBot] (fun η : ℝ => |η| ^ (-(1 / 4) : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _)]
  exact Real.rpow_le_rpow_of_exponent_le
    (by rw [abs_of_neg (by linarith : η < 0)]; linarith) (by norm_num)

/-- `(-2c)^{1/2} J_{2ℓ+1}((-8c)^{1/2}) = (-2c)^{ℓ+1} ₀F̃₁(;2ℓ+2;2c)` for `c < 0`. -/
private lemma sqrt_mul_besselJ_eq (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    (Real.sqrt (-2 * c) : ℂ) * Complex.besselJ (2 * ℓ + 1) (Real.sqrt (-8 * c)) =
      ((-2 * c) ^ (ℓ + 1) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c) := by
  have h8 : Real.sqrt (-8 * c) = 2 * Real.sqrt (-2 * c) := by
    rw [show -8 * c = 2 ^ 2 * (-2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs : (Real.sqrt (-2 * c) : ℂ) ^ 2 = -2 * c := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  rw [besselJ_eq_regularized, h8, show (2 * (ℓ : ℂ) + 1 + 1) = 2 * ℓ + 2 by ring]
  push_cast
  rw [show -((2 * (Real.sqrt (-2 * c) : ℂ)) ^ 2 / 4) = 2 * c by rw [mul_pow, hs]; ring,
    show 2 * (Real.sqrt (-2 * c) : ℂ) / 2 = Real.sqrt (-2 * c) by ring,
    show (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    ← mul_assoc, ← pow_succ', show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul, hs]

/-- Stronger than DLMF 33.10.7, which has the error `o(|η|^{1/4})`: as `η → -∞` with
`ηρ = c < 0` fixed, `F_ℓ (-2η)^{ℓ+1}/((2ℓ+1)! C_ℓ(η)) → (-2c)^{1/2} J_{2ℓ+1}((-8c)^{1/2})` and
`G_ℓ (2ℓ+1)! C_ℓ(η)/(-π(-2η)^ℓ) → (-2c)^{1/2} Y_{2ℓ+1}((-8c)^{1/2})`. -/
@[dlmf 33.10.E7 "stronger than DLMF: error o(1) in place of o(|η|^{1/4})"]
theorem coulomb_eta_atBot' (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ) /
        (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ)) atBot
      (𝓝 (Real.sqrt (-2 * c) * Complex.besselJ (2 * ℓ + 1) (Real.sqrt (-8 * c)))) ∧
    Tendsto (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ) /
        ((-π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) : ℝ) : ℂ)) atBot
      (𝓝 (Real.sqrt (-2 * c) * besselY (2 * ℓ + 1) (Real.sqrt (-8 * c)))) := by
  refine ⟨?_, tendsto_coulombG_eta_atBot ℓ hc⟩
  have hl0 : ∀ᶠ η : ℝ in atBot, η ≠ 0 := (eventually_lt_atBot 0).mono fun η h => h.ne
  have h := (tendsto_coulombF_eta ℓ hc.ne tendsto_inv_atBot_zero hl0).const_mul
    (((-2 * c) ^ (ℓ + 1) : ℂ) / (2 * ℓ + 1)!)
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * ℓ + 1).factorial_ne_zero
  rw [← mul_assoc, div_mul_cancel₀ _ hf] at h
  rw [sqrt_mul_besselJ_eq ℓ hc]
  refine h.congr' ?_
  filter_upwards [hl0] with η hη
  have := ofReal_ne_zero.2 (coulombC_pos ℓ η).ne'
  have := ofReal_ne_zero.2 hc.ne
  have := ofReal_ne_zero.2 hη
  push_cast
  rw [div_pow, mul_pow, mul_pow]
  field_simp

/-- **DLMF 33.10.7**: as `η → -∞` with `ηρ = c < 0` fixed,
`F_ℓ = (2ℓ+1)! C_ℓ(η)/(-2η)^{ℓ+1} ((-2ηρ)^{1/2} J_{2ℓ+1}((-8ηρ)^{1/2}) + o(|η|^{1/4}))` and
`G_ℓ = -π(-2η)^ℓ/((2ℓ+1)! C_ℓ(η)) ((-2ηρ)^{1/2} Y_{2ℓ+1}((-8ηρ)^{1/2}) + o(|η|^{1/4}))`
(as printed). The bracketed main terms do not depend on `η`, so the error term
`o(|η|^{1/4})` exceeds them and this form says only that the brackets are `o(|η|^{1/4})`;
`coulomb_eta_atBot'` has the error `o(1)`. -/
@[dlmf 33.10.E7]
theorem coulomb_eta_atBot (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ) /
        (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ) -
        Real.sqrt (-2 * c) * Complex.besselJ (2 * ℓ + 1) (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) ∧
    (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ) /
        ((-π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) : ℝ) : ℂ) -
        Real.sqrt (-2 * c) * besselY (2 * ℓ + 1) (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) := by
  obtain ⟨hF, hG⟩ := coulomb_eta_atBot' ℓ hc
  exact ⟨((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hF)).trans_isBigO
      isBigO_one_abs_rpow_quarter_atBot,
    ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hG)).trans_isBigO
      isBigO_one_abs_rpow_quarter_atBot⟩

/-- If `u/D → L` with `D ∼ D₀` and `D₀ = O(w)`, then `u - D₀ L = o(w)`. -/
private lemma sub_ofReal_mul_isLittleO {l : Filter ℝ} {u : ℝ → ℂ} {D D₀ w : ℝ → ℝ} {L : ℂ}
    (hD : D ~[l] D₀) (hD₀ : D₀ =O[l] w) (hne : ∀ᶠ η in l, D η ≠ 0)
    (hu : Tendsto (fun η => u η / D η) l (𝓝 L)) :
    (fun η => u η - (D₀ η : ℂ) * L) =o[l] w := by
  have h1 : (fun η => (D η : ℂ) * (u η / D η - L)) =o[l] (fun η => w η * 1) :=
    (isBigO_ofReal_left.2 (hD.isBigO.trans hD₀)).mul_isLittleO
      ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hu))
  have h2 : (fun η => ((D η - D₀ η : ℝ) : ℂ) * L) =o[l] (fun η => w η * 1) :=
    (isLittleO_ofReal_left.2 (hD.isLittleO.trans_isBigO hD₀)).mul_isBigO (isBigO_const_const _
      one_ne_zero _)
  simp only [mul_one] at h1 h2
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with η hη
  have : (D η : ℂ) ≠ 0 := by exact_mod_cast hη
  push_cast
  field_simp
  ring

/-- `√(-2πη)/(-2η) = O(|η|^{-1/2})` as `η → -∞`. -/
private lemma sqrt_div_isBigO_atBot :
    (fun η : ℝ => Real.sqrt (-2 * π * η) / (-2 * η)) =O[atBot]
      (fun η : ℝ => |η| ^ (-(1 / 2) : ℝ)) := by
  refine IsBigO.of_bound (Real.sqrt (2 * π)) ?_
  filter_upwards [eventually_lt_atBot 0] with η hη
  have h0 : 0 < -η := by linarith
  rw [abs_of_neg hη, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg h0.le _), Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow,
    show -2 * π * η = 2 * π * -η by ring, Real.sqrt_mul (by positivity),
    abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
  have hs : 0 < Real.sqrt (-η) := Real.sqrt_pos.2 h0
  rw [div_le_iff₀ (by linarith), show -2 * η = 2 * (Real.sqrt (-η) * Real.sqrt (-η)) by
    rw [Real.mul_self_sqrt h0.le]; ring]
  field_simp
  nlinarith [Real.sqrt_nonneg (2 * π)]

/-- The square-root algebra behind DLMF 33.10.8. -/
private lemma sqrt_div_mul_sqrt_atBot {η c : ℝ} (hη : η < 0) (hc : c < 0) :
    Real.sqrt (-2 * π * η) / (-2 * η) * Real.sqrt (-2 * c) = Real.sqrt (π * (c / η)) := by
  have h0 : 0 < -2 * η := by linarith
  rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by nlinarith [Real.pi_pos]), div_eq_iff h0.ne',
    show -2 * π * η * (-2 * c) = π * (c / η) * (-2 * η) ^ 2 by field_simp,
    Real.sqrt_mul (mul_nonneg Real.pi_pos.le (div_nonneg_of_nonpos hc.le hη.le)),
    Real.sqrt_sq h0.le]

/-- Stronger than DLMF 33.10.8, which has the error `o(|η|^{-1/4})`: as `η → -∞` with `ηρ = c < 0`
fixed, `F_0 = (πρ)^{1/2} J_1((-8ηρ)^{1/2}) + o(|η|^{-1/2})` and
`G_0 = -(πρ)^{1/2} Y_1((-8ηρ)^{1/2}) + o(|η|^{-1/2})`, so the error is smaller than the main
terms. -/
@[dlmf 33.10.E8 "stronger than DLMF: error o(|η|^{-1/2}) in place of o(|η|^{-1/4})"]
theorem coulomb_zero_eta_atBot' {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => (coulombF 0 η (c / η) : ℂ) -
        Real.sqrt (π * (c / η)) * Complex.besselJ 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 2) : ℝ)) ∧
    (fun η : ℝ => (coulombG 0 η (c / η) : ℂ) +
        Real.sqrt (π * (c / η)) * besselY 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨hF, hG⟩ := coulomb_eta_atBot' 0 hc
  have hC := coulombC_zero_isEquivalent_atBot
  simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hF hG
  have hneg : ∀ᶠ η : ℝ in atBot, η < 0 := eventually_lt_atBot 0
  constructor
  · have hD : (fun η => (2 * 0 + 1)! * coulombC 0 η / (-2 * η) ^ (0 + 1)) ~[atBot]
        (fun η => Real.sqrt (-2 * π * η) / (-2 * η)) :=
      (hC.mul (IsEquivalent.refl (u := fun η : ℝ => 1 / (-2 * η)))).congr_left
        (Eventually.of_forall fun η => by simp only [Pi.mul_apply]; ring) |>.congr_right
        (Eventually.of_forall fun η => by simp only [Pi.mul_apply]; ring)
    have h := sub_ofReal_mul_isLittleO hD sqrt_div_isBigO_atBot ?_ hF
    · refine h.congr' ?_ EventuallyEq.rfl
      filter_upwards [hneg] with η hη
      rw [← mul_assoc, ← ofReal_mul, sqrt_div_mul_sqrt_atBot hη hc]
    · filter_upwards [hneg] with η hη
      have := coulombC_pos 0 η
      have : 0 < -2 * η := by linarith
      positivity
  · have hE : (fun η => -π * (-2 * η) ^ 0 / ((2 * 0 + 1)! * coulombC 0 η)) ~[atBot]
        (fun η => -(Real.sqrt (-2 * π * η) / (-2 * η))) := by
      refine (hC.inv.mul (IsEquivalent.refl (u := fun _ : ℝ => -π))).congr_left
        (Eventually.of_forall fun η => by simp only [Pi.mul_apply, Pi.inv_apply]; ring)
        |>.congr_right ?_
      filter_upwards [hneg] with η hη
      simp only [Pi.mul_apply, Pi.inv_apply]
      have hp : 0 < -2 * π * η := by nlinarith [Real.pi_pos]
      have key : -2 * η = Real.sqrt (-2 * π * η) * Real.sqrt (-2 * π * η) / π := by
        rw [Real.mul_self_sqrt hp.le]; field_simp
      rw [key]
      field_simp
    have h := sub_ofReal_mul_isLittleO hE sqrt_div_isBigO_atBot.neg_left ?_ hG
    · refine h.congr' ?_ EventuallyEq.rfl
      filter_upwards [hneg] with η hη
      rw [← mul_assoc, ← ofReal_mul, neg_mul, sqrt_div_mul_sqrt_atBot hη hc]
      push_cast
      ring
    · filter_upwards with η
      have := coulombC_pos 0 η
      have := Real.pi_pos
      simp
      positivity

/-- **DLMF 33.10.8**: as `η → -∞` with `ηρ = c < 0` fixed,
`F_0 = (πρ)^{1/2} J_1((-8ηρ)^{1/2}) + o(|η|^{-1/4})` and
`G_0 = -(πρ)^{1/2} Y_1((-8ηρ)^{1/2}) + o(|η|^{-1/4})`, as printed. Since `ρ = c/η`, the main
terms are `O(|η|^{-1/2})`, smaller than the error term, so this form only says that `F_0` and `G_0`
are `o(|η|^{-1/4})`; `coulomb_zero_eta_atBot'` has the error `o(|η|^{-1/2})`. -/
@[dlmf 33.10.E8]
theorem coulomb_zero_eta_atBot {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => (coulombF 0 η (c / η) : ℂ) -
        Real.sqrt (π * (c / η)) * Complex.besselJ 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 4) : ℝ)) ∧
    (fun η : ℝ => (coulombG 0 η (c / η) : ℂ) +
        Real.sqrt (π * (c / η)) * besselY 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨hF, hG⟩ := coulomb_zero_eta_atBot' hc
  exact ⟨hF.trans_isBigO isBigO_abs_rpow_neg_half_quarter_atBot,
    hG.trans_isBigO isBigO_abs_rpow_neg_half_quarter_atBot⟩

/-- `C_0(η) - (-2πη)^{1/2} → 0` as `η → -∞` (the difference is exponentially small). -/
private lemma tendsto_coulombC_zero_sub_sqrt_atBot :
    Tendsto (fun η => coulombC 0 η - Real.sqrt (-2 * π * η)) atBot (𝓝 0) := by
  have hx : Tendsto (fun η : ℝ => -2 * π * η) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (by linarith [Real.pi_pos]) |>.congr fun η => rfl
  have ha : Tendsto (fun η : ℝ => (1 + 2 * (-2 * π * η)) * Real.exp (-(-2 * π * η))) atBot
      (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hx
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    have := h0.add (h1.const_mul 2)
    rw [mul_zero, add_zero] at this
    refine this.congr fun η => ?_
    simp only [Function.comp, pow_zero, pow_one]
    ring
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [eventually_lt_atBot (-1)] with η hη
  set x := -2 * π * η with hxdef
  set q := Real.exp (-x) with hq
  have hxpos : 1 ≤ x := by nlinarith [Real.two_le_pi]
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 / 2 := by
    have : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_two]
    linarith
  set C := coulombC 0 η
  have hC : 0 < C := coulombC_pos 0 η
  have hC2 : C ^ 2 * (1 - q) = x := by
    have h := coulombC_zero_sq (show η ≠ 0 by linarith)
    have he : Real.exp (π * η) ^ 2 = q := by
      rw [← Real.exp_nat_mul, hq, hxdef]; congr 1; push_cast; ring
    rw [he] at h
    have hq1' : q - 1 ≠ 0 := by linarith
    rw [h, hxdef]
    field_simp
    ring
  set s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hCs : s ≤ C := by
    have : x ≤ C ^ 2 := by nlinarith
    calc s ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt this
      _ = C := Real.sqrt_sq hC.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h1 : C - s ≤ C * q := by
    have : (C - s) * (C + s) = C ^ 2 * q := by nlinarith
    nlinarith
  have h2 : C ≤ 1 + 2 * x := by nlinarith
  calc C - s ≤ C * q := h1
    _ ≤ (1 + 2 * x) * q := by gcongr

/-- **DLMF 33.10.9**: as `η → -∞` with `ηρ = c < 0` fixed,
`F_0' = (-2πη)^{1/2} J_0((-8ηρ)^{1/2}) + o(|η|^{1/4})` and
`G_0' = -(-2πη)^{1/2} Y_0((-8ηρ)^{1/2}) + o(|η|^{1/4})` (derivatives in `ρ` at `ρ = c/η`). -/
@[dlmf 33.10.E9]
theorem coulomb_zero_deriv_eta_atBot {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) -
        Real.sqrt (-2 * π * η) * Complex.besselJ 0 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) ∧
    (fun η : ℝ => ((deriv (coulombG 0 η) (c / η) : ℝ) : ℂ) +
        Real.sqrt (-2 * π * η) * besselY 0 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) := by
  refine ⟨?_, coulombG_zero_deriv_eta_atBot hc⟩
  have hl0 : ∀ᶠ η : ℝ in atBot, η ≠ 0 := (eventually_lt_atBot 0).mono fun η h => h.ne
  have hX0 := isBigO_coulombF_eta 0 hc.ne tendsto_inv_atBot_zero hl0
  have hX1 := isBigO_coulombF_eta 1 hc.ne tendsto_inv_atBot_zero hl0
  have hT1 := tendsto_coulombF_eta 1 hc.ne tendsto_inv_atBot_zero hl0
  set X0 : ℝ → ℂ := fun η => (coulombF 0 η (c / η) : ℂ) /
    ((coulombC 0 η * (c / η) ^ (0 + 1) : ℝ) : ℂ)
  set X1 : ℝ → ℂ := fun η => (coulombF 1 η (c / η) : ℂ) /
    ((coulombC 1 η * (c / η) ^ (1 + 1) : ℝ) : ℂ)
  set L0 : ℂ := ((2 * 0 + 1)! : ℕ) * regularizedHGFun (∅ : Multiset ℂ)
    {(2 * ((0 : ℕ) : ℂ) + 2 : ℂ)} (2 * c) with hL0
  set L1 : ℂ := ((2 * 1 + 1)! : ℕ) * regularizedHGFun (∅ : Multiset ℂ)
    {(2 * ((1 : ℕ) : ℂ) + 2 : ℂ)} (2 * c) with hL1
  set Jv : ℂ := Complex.besselJ 0 (Real.sqrt (-8 * c)) with hJv
  have hJ : (1 + c : ℂ) * L0 - (c : ℂ) ^ 2 / 3 * L1 = Jv := by
    have h8 : (Real.sqrt (-8 * c) : ℂ) ^ 2 = -8 * c := by
      rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
    rw [hJv, besselJ_eq_regularized, cpow_zero, one_mul, zero_add, h8,
      show -(-8 * (c : ℂ) / 4) = 2 * c by ring, hL0, hL1]
    exact coulomb_eta_deriv_limit c
  -- the rate `Q - J_0 = O(1/η)`
  have hQ : (fun η : ℝ => ((1 + c : ℂ) * X0 η - (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) * ((c : ℂ) ^ 2 / 3) *
      X1 η) - Jv) =O[atBot] (fun η : ℝ => η⁻¹) := by
    have hinv : (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) =O[atBot] (fun η : ℝ => η⁻¹) :=
      isBigO_ofReal_left.2 (isBigO_refl _ _)
    have h2 := hinv.mul ((((continuous_ofReal.tendsto 0).comp tendsto_inv_atBot_zero).mul
      hT1).isBigO_one ℝ)
    simp only [mul_one] at h2
    have := ((hX0.const_mul_left (1 + c : ℂ)).sub (hX1.const_mul_left ((c : ℂ) ^ 2 / 3))).sub
      (h2.const_mul_left ((c : ℂ) ^ 2 / 3))
    refine this.congr' (Eventually.of_forall fun η => ?_) EventuallyEq.rfl
    simp only [X0, X1, Function.comp_apply]
    rw [← hJ]
    ring
  have hsq : Tendsto (fun η : ℝ => Real.sqrt (-2 * π * η) * η⁻¹) atBot (𝓝 0) := by
    have h := (sqrt_div_isBigO_atBot.const_mul_left (-2)).trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_abs_atBot_atTop)
    refine h.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with η hη
    have : -2 * η ≠ 0 := by linarith
    field_simp
  have hCd := tendsto_coulombC_zero_sub_sqrt_atBot
  have hCinv : Tendsto (fun η : ℝ => coulombC 0 η * η⁻¹) atBot (𝓝 0) := by
    simpa [sub_mul] using (hCd.mul tendsto_inv_atBot_zero).add hsq
  have hmain : Tendsto (fun η : ℝ => ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) -
      Real.sqrt (-2 * π * η) * Jv) atBot (𝓝 0) := by
    have hA : Tendsto (fun η : ℝ => (coulombC 0 η : ℂ) * ((1 + c : ℂ) * X0 η -
        (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) * ((c : ℂ) ^ 2 / 3) * X1 η - Jv)) atBot (𝓝 0) :=
      ((isBigO_ofReal_left.2 (isBigO_refl (fun η => coulombC 0 η) atBot)).mul hQ).trans_tendsto
        hCinv
    have hB : Tendsto (fun η : ℝ => ((coulombC 0 η - Real.sqrt (-2 * π * η) : ℝ) : ℂ) * Jv)
        atBot (𝓝 0) := by simpa using ((continuous_ofReal.tendsto 0).comp hCd).mul_const Jv
    refine (add_zero (0 : ℂ) ▸ hA.add hB).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with η hη
    rw [deriv_coulombF_zero_eta_eq hc.ne hη.ne (div_pos_of_neg_of_neg hc hη)]
    simp only [X0, X1]
    push_cast
    ring
  exact ((isLittleO_one_iff ℝ).2 hmain).trans_isBigO isBigO_one_abs_rpow_quarter_atBot

end DLMF.Coulomb
