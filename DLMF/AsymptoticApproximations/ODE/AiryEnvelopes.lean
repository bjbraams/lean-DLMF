/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic
public import DLMF.Airy.Basic.ModulusPhase
public import DLMF.Airy.Zeros.RealAndAi
import DLMF.Airy.RealAsymptotics
import DLMFMathlib.Analysis.Asymptotics.CoefficientLimits
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import DLMFMathlib.Analysis.Asymptotics.HalfLineBoundedness
import DLMF.Airy.ModulusPhase.ReciprocalExpansions
import DLMF.Airy.ModulusPhase.Nicholson
import DLMF.Airy.ModulusTools
public import DLMF.AsymptoticApproximations.ODE.AiryEnvelopeData

/-!
# Weighted real Airy envelopes

The transition point is the existing canonical `airyEnvCrit`. These weighted
moduli differ from the unweighted DLMF Chapter 9 modulus on the positive side.
The phases are normalized functions and the error constants are suprema
over the real line. Source:
Olver, *Asymptotics and Special Functions*, Chapter 11, §2, pp. 394–397.
The first phase level `pi/4` identifies the transition; the real Wronskian
controls the positive Airy ratio. The balanced value vector and the argument of
the derivative vector give the exact weighted phase representations.
The real Airy leading terms give the weighted moduli and exponential weight at
positive infinity; the squared-modulus expansions give both moduli at negative infinity.
These limits and continuity imply finite, strictly positive supremum constants.
The zeros of `Ai`, `Bi`, `Ai'` and `Bi'` interlace below the transition point
(`zero_interlacing_below_transition`, `derivative_zero_interlacing_below_transition`;
Olver, Chapter 11, Lemma 5.1, pp. 403–405).
The weight, moduli, phases, error constants and the phase representations are defined and
proved in `DLMF.AsymptoticApproximations.ODE.AiryEnvelopeData`.
-/

public noncomputable section

open Filter Set Asymptotics
open DLMF.Airy
open scoped Real Topology Asymptotics

namespace DLMF.AsymptoticApproximations.Real.AiryEnvelope

/-- Continuity and the two source phase normalizations.
Olver, Chapter 11, §2, p. 395. -/
theorem phase_properties : Continuous phase ∧ Continuous derivativePhase ∧
    phase airyEnvCrit = Real.pi / 4 ∧ Tendsto derivativePhase atTop (𝓝 (-Real.pi / 4)) := by
  refine ⟨continuous_phases.1, continuous_phases.2, ?_, tendsto_derivativePhase⟩
  rw [phase_def, ite_eq_left le_rfl]
  exact transition_phase_and_signs.1

/-- The weight and the existing Ai/Bi envelopes agree with `M/E` and `M*E`.
Olver, Chapter 11, §2, pp. 395–396; DLMF 2.8.20–2.8.21. -/
theorem modulus_envelope (x : ℝ) :
    modulus x / weight x = envelopeAi x ∧ modulus x * weight x = envelopeBi x := by
  by_cases hx : x ≤ airyEnvCrit
  · simp only [weight_of_le hx, modulus, envelopeAi, envelopeBi, hx, ite_true,
      one_mul, div_one, mul_one, Airy.Real.airyAi, Airy.Real.airyBi, and_self]
  · have hx' : airyEnvCrit < x := lt_of_not_ge hx
    have hpos := transition_phase_and_signs.2.1 x hx'.le
    have hwpos : 0 < weight x := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)
    have hbal := weight_mul_airyAi_eq_airyBi_div_weight hx'
    have hM : modulus x = Real.sqrt 2 * (weight x * Airy.Real.airyAi x) := by
      rw [modulus, ← hbal]
      rw [show (weight x * Airy.Real.airyAi x) ^ 2 +
        (weight x * Airy.Real.airyAi x) ^ 2 =
          2 * (weight x * Airy.Real.airyAi x) ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (mul_pos hwpos hpos.1).le]
    simp only [envelopeAi, envelopeBi, hx, ite_false]
    rw [hM]
    constructor
    · dsimp only [Airy.Real.airyAi] at *
      field_simp
    · have hb := (eq_div_iff hwpos.ne').mp hbal
      dsimp only [Airy.Real.airyBi] at hb ⊢
      linear_combination Real.sqrt 2 * hb

/-- The balanced weighted modulus has square `2 Ai Bi` to the right of the transition. -/
theorem modulus_sq_of_gt {x : ℝ} (hx : airyEnvCrit < x) :
    modulus x ^ 2 = 2 * Airy.Real.airyAi x * Airy.Real.airyBi x := by
  have hbal := weight_mul_airyAi_eq_airyBi_div_weight hx
  have hwpos : 0 < weight x := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)
  have he := (eq_div_iff hwpos.ne').mp hbal
  rw [modulus, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← hbal]
  linear_combination 2 * Airy.Real.airyAi x * he

/-- The square of the positive-axis weighted modulus has its algebraic leading term. -/
theorem modulus_sq_isEquivalent_atTop :
    (fun x : ℝ => modulus x ^ 2) ~[atTop]
      (fun x : ℝ => |x| ^ (-1 / 2 : ℝ) / Real.pi) := by
  have hp := (IsEquivalent.refl (l := atTop) (u := fun _ : ℝ => (2 : ℝ))).mul
    (DLMF.Airy.Real.airyAi_isEquivalent.mul DLMF.Airy.Real.airyBi_isEquivalent)
  refine (hp.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop airyEnvCrit] with x hx
    dsimp only [Pi.mul_apply]
    rw [modulus_sq_of_gt hx]
    ring
  · filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Pi.mul_apply]
    have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    calc
      _ = 1 / (Real.sqrt Real.pi ^ 2 * (x ^ (1 / 4 : ℝ)) ^ 2) := by
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.rpow_pos_of_pos hx (1 / 4 : ℝ)).ne']
      _ = _ := by
        rw [hp, hq, abs_of_pos hx,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le]
        simp only [mul_inv_rev, div_eq_mul_inv, one_mul]

/-- The positive-axis weighted modulus has the normalized algebraic leading term. -/
theorem modulus_isEquivalent_atTop :
    modulus ~[atTop] (fun x : ℝ => |x| ^ (-1 / 4 : ℝ) / Real.sqrt Real.pi) := by
  have hs := Asymptotics.IsEquivalent.rpow
    (fun x : ℝ => div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) Real.pi_pos.le)
    modulus_sq_isEquivalent_atTop (r := (1 / 2 : ℝ))
  refine (hs.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (modulus_properties.2.2 x).1.le]
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow,
      Real.sqrt_div (Real.rpow_nonneg (abs_nonneg x) (-1 / 2 : ℝ)),
      Real.sqrt_eq_rpow (|x| ^ (-1 / 2 : ℝ)), ← Real.rpow_mul (abs_nonneg x)]
    congr 2
    norm_num

/-- The two weighted moduli have their normalized algebraic equivalents at negative infinity. -/
theorem moduli_isEquivalent_atBot :
    (modulus ~[atBot] fun x : ℝ => |x| ^ (-1 / 4 : ℝ) / Real.sqrt Real.pi) ∧
      (derivativeModulus ~[atBot] fun x : ℝ => |x| ^ (1 / 4 : ℝ) / Real.sqrt Real.pi) := by
  have hscale (g : ℝ → ℝ) : (fun x : ℝ => g x * x ^ (-(3 : ℤ))) =o[atBot] g := by
    have hi : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0) := tendsto_id.inv_tendsto_atBot
    have hp : Tendsto (fun x : ℝ => x ^ (-(3 : ℤ))) atBot (𝓝 0) := by
      simpa only [zpow_neg, zpow_ofNat, inv_pow, zero_pow (by norm_num : 3 ≠ 0)] using hi.pow 3
    have hs : (fun x : ℝ => x ^ (-(3 : ℤ))) =o[atBot] (fun _ : ℝ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr hp
    simpa only [Pi.mul_apply, mul_one] using (isBigO_refl g atBot).mul_isLittleO hs
  have hM : (fun x : ℝ => airyModulus x ^ 2) ~[atBot]
      (fun x : ℝ => (-x) ^ (-1 / 2 : ℝ) / Real.pi) := by
    have he := airyModulus_asymptotic.isEquivalent_leading
      (by simpa using hscale (fun x : ℝ => (-x) ^ (-1 / 2 : ℝ) / Real.pi))
      (by norm_num [airyModulusCoeff])
    simpa [airyModulusCoeff] using he
  have hN : (fun x : ℝ => airyDerivModulus x ^ 2) ~[atBot]
      (fun x : ℝ => (-x) ^ (1 / 2 : ℝ) / Real.pi) := by
    have he := airyDerivModulus_asymptotic.isEquivalent_leading
      (by simpa using hscale (fun x : ℝ => (-x) ^ (1 / 2 : ℝ) / Real.pi))
      (by norm_num [airyDerivModulusCoeff, airyModulusCoeff])
    simpa [airyDerivModulusCoeff, airyModulusCoeff] using he
  have hM' : (fun x : ℝ => modulus x ^ 2) ~[atBot]
      (fun x : ℝ => |x| ^ (-1 / 2 : ℝ) / Real.pi) := by
    refine (hM.congr_left ?_).congr_right ?_
    · filter_upwards [eventually_le_atBot airyEnvCrit] with x hx
      simp only [modulus, weight_of_le hx, one_mul, div_one, airyModulus]
    · filter_upwards [eventually_lt_atBot 0] with x hx
      rw [abs_of_neg hx]
  have hN' : (fun x : ℝ => derivativeModulus x ^ 2) ~[atBot]
      (fun x : ℝ => |x| ^ (1 / 2 : ℝ) / Real.pi) := by
    refine (hN.congr_left ?_).congr_right ?_
    · filter_upwards [eventually_le_atBot airyEnvCrit] with x hx
      simp only [derivativeModulus, weight_of_le hx, one_mul, div_one, airyDerivModulus]
    · filter_upwards [eventually_lt_atBot 0] with x hx
      rw [abs_of_neg hx]
  have hroot (f : ℝ → ℝ) (p : ℝ) (hf : ∀ x, 0 ≤ f x)
      (hs : (fun x : ℝ => f x ^ 2) ~[atBot]
        (fun x : ℝ => |x| ^ (2 * p) / Real.pi)) :
      f ~[atBot] (fun x : ℝ => |x| ^ p / Real.sqrt Real.pi) := by
    have he := Asymptotics.IsEquivalent.rpow
      (fun x : ℝ => div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) Real.pi_pos.le)
      hs (r := (1 / 2 : ℝ))
    refine (he.congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun x => ?_
      simp only [Pi.pow_apply]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hf x)]
    · refine Eventually.of_forall fun x => ?_
      simp only [Pi.pow_apply]
      rw [← Real.sqrt_eq_rpow,
        Real.sqrt_div (Real.rpow_nonneg (abs_nonneg x) (2 * p)),
        Real.sqrt_eq_rpow (|x| ^ (2 * p)), ← Real.rpow_mul (abs_nonneg x),
        show (2 * p) * (1 / 2 : ℝ) = p by ring]
  constructor
  · apply hroot modulus (-1 / 4) (fun x => (modulus_properties.2.2 x).1.le)
    simpa only [show 2 * (-1 / 4 : ℝ) = -1 / 2 by ring] using hM'
  · apply hroot derivativeModulus (1 / 4) (fun x => (modulus_properties.2.2 x).2.le)
    simpa only [show 2 * (1 / 4 : ℝ) = 1 / 2 by ring] using hN'

/-- The growing-axis derivative modulus has its normalized algebraic leading term. -/
theorem derivativeModulus_isEquivalent_atTop :
    derivativeModulus ~[atTop] (fun x : ℝ => |x| ^ (1 / 4 : ℝ) / Real.sqrt Real.pi) := by
  let g := fun x : ℝ => |x| ^ (1 / 2 : ℝ) / (2 * Real.pi)
  have hgp : 0 ≤ g := fun x =>
    div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (by positivity)
  have hfirst : (fun x : ℝ => Airy.Real.airyBi x / Airy.Real.airyAi x *
      Airy.Real.airyAiDeriv x ^ 2) ~[atTop] g := by
    have he := (DLMF.Airy.Real.airyBi_isEquivalent.div DLMF.Airy.Real.airyAi_isEquivalent).mul
      (DLMF.Airy.Real.airyAiDeriv_isEquivalent.pow 2)
    refine he.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    calc
      _ = (x ^ (1 / 4 : ℝ)) ^ 2 / (2 * Real.sqrt Real.pi ^ 2) := by
        simp only [Real.exp_neg]
        field_simp [Real.exp_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.rpow_pos_of_pos hx (1 / 4 : ℝ)).ne']
      _ = g x := by dsimp only [g]; rw [hp, hq, abs_of_pos hx]
  have hsecond : (fun x : ℝ => Airy.Real.airyAi x / Airy.Real.airyBi x *
      Airy.Real.airyBiDeriv x ^ 2) ~[atTop] g := by
    have he := (DLMF.Airy.Real.airyAi_isEquivalent.div DLMF.Airy.Real.airyBi_isEquivalent).mul
      (DLMF.Airy.Real.airyBiDeriv_isEquivalent.pow 2)
    refine he.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    calc
      _ = (x ^ (1 / 4 : ℝ)) ^ 2 / (2 * Real.sqrt Real.pi ^ 2) := by
        simp only [Real.exp_neg]
        field_simp [Real.exp_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.rpow_pos_of_pos hx (1 / 4 : ℝ)).ne']
      _ = g x := by dsimp only [g]; rw [hp, hq, abs_of_pos hx]
  have hsum := IsEquivalent.add_add_of_nonneg hgp hgp hfirst hsecond
  have hN : (fun x : ℝ => derivativeModulus x ^ 2) ~[atTop]
      (fun x : ℝ => |x| ^ (1 / 2 : ℝ) / Real.pi) := by
    refine (hsum.congr_left ?_).congr_right ?_
    · filter_upwards [eventually_gt_atTop airyEnvCrit] with x hx
      have hp := transition_phase_and_signs.2.1 x hx.le
      have hw2 : weight x ^ 2 = Airy.Real.airyBi x / Airy.Real.airyAi x := by
        rw [weight_of_gt hx, Real.sq_sqrt (div_pos hp.2 hp.1).le]
      simp only [Pi.add_apply]
      rw [derivativeModulus, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        mul_pow, div_pow, hw2, div_div_eq_mul_div]
      ring
    · refine Eventually.of_forall fun x => ?_
      dsimp only [Pi.add_apply, g]
      ring
  have hs := Asymptotics.IsEquivalent.rpow
    (fun x : ℝ => div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) Real.pi_pos.le)
    hN (r := (1 / 2 : ℝ))
  refine (hs.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (modulus_properties.2.2 x).2.le]
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow,
      Real.sqrt_div (Real.rpow_nonneg (abs_nonneg x) (1 / 2 : ℝ)),
      Real.sqrt_eq_rpow (|x| ^ (1 / 2 : ℝ)), ← Real.rpow_mul (abs_nonneg x)]
    congr 2
    norm_num

/-- The function modulus has the same normalized algebraic equivalent at both
real infinities. Olver, Chapter 11, §2, pp. 395–396. -/
theorem modulus_isEquivalent :
    (modulus ~[atTop] fun x : ℝ => |x| ^ (-1 / 4 : ℝ) / Real.sqrt Real.pi) ∧
      (modulus ~[atBot] fun x : ℝ => |x| ^ (-1 / 4 : ℝ) / Real.sqrt Real.pi) :=
  ⟨modulus_isEquivalent_atTop, moduli_isEquivalent_atBot.1⟩

/-- The derivative modulus grows with exponent `1/4` at both real infinities.
Olver, Chapter 11, §2, pp. 395–396. -/
theorem derivativeModulus_isEquivalent :
    (derivativeModulus ~[atTop] fun x : ℝ => |x| ^ (1 / 4 : ℝ) / Real.sqrt Real.pi) ∧
      (derivativeModulus ~[atBot] fun x : ℝ => |x| ^ (1 / 4 : ℝ) / Real.sqrt Real.pi) :=
  ⟨derivativeModulus_isEquivalent_atTop, moduli_isEquivalent_atBot.2⟩

/-- The weight has exactly the growing Airy exponential normalization.
Olver, Chapter 11, §2, pp. 395–396. -/
theorem weight_isEquivalent :
    weight ~[atTop] fun x : ℝ => Real.sqrt 2 * Real.exp ((2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
  have hr := DLMF.Airy.Real.airyBi_isEquivalent.div DLMF.Airy.Real.airyAi_isEquivalent
  have ht : (fun x : ℝ => Airy.Real.airyBi x / Airy.Real.airyAi x) ~[atTop]
      (fun x : ℝ => 2 * Real.exp (2 * DLMF.Airy.airyZeta x)) := by
    refine hr.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Pi.div_apply]
    rw [Real.exp_neg, show 2 * DLMF.Airy.airyZeta x =
      DLMF.Airy.airyZeta x + DLMF.Airy.airyZeta x by ring, Real.exp_add]
    field_simp [Real.exp_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.rpow_pos_of_pos hx (1 / 4 : ℝ)).ne']
  have hs := Asymptotics.IsEquivalent.rpow
    (fun x : ℝ => (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).le)
    ht (r := (1 / 2 : ℝ))
  refine (hs.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop airyEnvCrit] with x hx
    simp only [Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow, weight_of_gt hx]
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have he : Real.exp (2 * DLMF.Airy.airyZeta x) =
        Real.exp (DLMF.Airy.airyZeta x) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
    rfl

/-- The normalized squared weighted Airy modulus tends to one at both real infinities. -/
theorem tendsto_normalized_modulus_sq :
    Tendsto (fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2) atBot (𝓝 1) := by
  have hnorm {l : Filter ℝ}
      (hm : modulus ~[l] (fun x : ℝ => |x| ^ (-1 / 4 : ℝ) / Real.sqrt Real.pi))
      (hne : ∀ᶠ x in l, x ≠ 0) :
      Tendsto (fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2) l (𝓝 1) := by
    have hs := (IsEquivalent.refl (u := fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ)) (l := l)).mul
      (hm.pow 2)
    apply IsEquivalent.tendsto_const
    refine hs.congr_right ?_
    filter_upwards [hne] with x hx
    dsimp only [Pi.mul_apply, Pi.pow_apply, Function.const_apply]
    have hxpos : 0 < |x| := abs_pos.mpr hx
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_mul_natCast hxpos.le]
    norm_num only [show (-1 / 4 : ℝ) * 2 = -(1 / 2 : ℝ) by ring]
    rw [Real.rpow_neg hxpos.le]
    field_simp [(Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ)).ne', Real.pi_ne_zero]
  exact ⟨hnorm modulus_isEquivalent.1
    ((eventually_gt_atTop 0).mono fun _ hx => hx.ne'),
    hnorm modulus_isEquivalent.2
    ((eventually_lt_atBot 0).mono fun _ hx => hx.ne)⟩

/-- The normalized squared weighted Airy modulus has a global finite upper bound. -/
theorem bddAbove_range_normalized_modulus_sq :
    BddAbove (range fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2) := by
  let F : ℝ → ℝ := fun x => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2
  have hc : Continuous F :=
    (continuous_const.mul (continuous_abs.rpow_const (by norm_num))).mul
      (modulus_properties.1.pow 2)
  have ht : Tendsto F atTop (𝓝 1) := tendsto_normalized_modulus_sq.1
  have hb : Tendsto (fun x => F (-x)) atTop (𝓝 1) :=
    tendsto_normalized_modulus_sq.2.comp tendsto_neg_atTop_atBot
  obtain ⟨A, hA, hboundA⟩ := hc.continuousOn
    |>.exists_pos_norm_le_of_tendsto_nhdsGT_of_isBoundedUnder
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht.norm.isBoundedUnder_le
  obtain ⟨B, hB, hboundB⟩ := (hc.comp continuous_neg).continuousOn
    |>.exists_pos_norm_le_of_tendsto_nhdsGT_of_isBoundedUnder
      ((hc.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      hb.norm.isBoundedUnder_le
  refine ⟨max A B, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : 0 < x
  · exact (le_abs_self (F x)).trans ((hboundA x hx).trans (le_max_left _ _))
  · by_cases hxn : x < 0
    · have he : - -x = x := neg_neg x
      have hh : |F x| ≤ B := by
        simpa only [Real.norm_eq_abs, Function.comp_apply, he] using hboundB (-x) (neg_pos.mpr hxn)
      exact (le_abs_self (F x)).trans (hh.trans (le_max_right _ _))
    · have hx0 : x = 0 := le_antisymm (le_of_not_gt hx) (le_of_not_gt hxn)
      subst x
      simpa only [F, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        mul_zero, zero_mul] using (hA.le.trans (le_max_left A B))

/-- The two component densities are bounded by the full squared-modulus density. -/
theorem component_error_densities_le (x : ℝ) :
    Real.pi * weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |DLMF.Airy.Real.airyAi x| ≤
        Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2 ∧
    Real.pi / weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |DLMF.Airy.Real.airyBi x| ≤
        Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2 := by
  have hw : 0 < weight x := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)
  have hM := (modulus_properties.2.2 x).1
  have hs : modulus x ^ 2 = (weight x * DLMF.Airy.Real.airyAi x) ^ 2 +
      (DLMF.Airy.Real.airyBi x / weight x) ^ 2 := by
    rw [modulus_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hA : weight x * |DLMF.Airy.Real.airyAi x| ≤ modulus x := by
    rw [← abs_of_pos hw, ← abs_mul]
    nlinarith [sq_nonneg (DLMF.Airy.Real.airyBi x / weight x), sq_abs
      (weight x * DLMF.Airy.Real.airyAi x), abs_nonneg (weight x * DLMF.Airy.Real.airyAi x)]
  have hB : |DLMF.Airy.Real.airyBi x| / weight x ≤ modulus x := by
    rw [← abs_of_pos hw, ← abs_div]
    nlinarith [sq_nonneg (weight x * DLMF.Airy.Real.airyAi x),
      sq_abs (DLMF.Airy.Real.airyBi x / weight x),
      abs_nonneg (DLMF.Airy.Real.airyBi x / weight x)]
  have hp : 0 ≤ Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x := by positivity
  constructor
  · convert mul_le_mul_of_nonneg_left hA hp using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hB hp using 1 <;> ring

/-- All three supremum constants are finite positive bounds for their defining
expressions. Olver, Chapter 11, §2, pp. 396–397. -/
theorem errorConstant_bounds :
    BddAbove (range fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2) ∧
    BddAbove (range fun x : ℝ =>
      Real.pi * weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyAi x|) ∧
    BddAbove (range fun x : ℝ =>
      Real.pi / weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyBi x|) ∧
    0 < errorConstant ∧ 0 < aiErrorConstant ∧ 0 < biErrorConstant ∧ ∀ x : ℝ,
      Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2 ≤ errorConstant ∧
      Real.pi * weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyAi x| ≤ aiErrorConstant ∧
      Real.pi / weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyBi x| ≤
        biErrorConstant := by
  have hb := bddAbove_range_normalized_modulus_sq
  obtain ⟨C, hC⟩ := bddAbove_range_normalized_modulus_sq
  have hA : BddAbove (range fun x : ℝ => Real.pi * weight x * modulus x *
      |x| ^ (1 / 2 : ℝ) * |DLMF.Airy.Real.airyAi x|) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (component_error_densities_le x).1.trans (hC (mem_range_self x))
  have hB : BddAbove (range fun x : ℝ => Real.pi / weight x * modulus x *
      |x| ^ (1 / 2 : ℝ) * |DLMF.Airy.Real.airyBi x|) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (component_error_densities_le x).2.trans (hC (mem_range_self x))
  have hpos := transition_phase_and_signs.2.1 1
    (transition_properties.1.le.trans (by norm_num : (0 : ℝ) ≤ 1))
  obtain ⟨hAi, hBi⟩ := hpos
  have ha : 0 < |DLMF.Airy.Real.airyAi 1| := abs_pos.mpr hAi.ne'
  have hbpos : 0 < |DLMF.Airy.Real.airyBi 1| := abs_pos.mpr hBi.ne'
  have hM := (modulus_properties.2.2 1).1
  have hw : 0 < weight 1 := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 1)
  have hbounds (x : ℝ) := And.intro
    (le_csSup hb (mem_range_self x))
    (And.intro (le_csSup hA (mem_range_self x)) (le_csSup hB (mem_range_self x)))
  refine ⟨hb, hA, hB, ?_, ?_, ?_, hbounds⟩
  · exact lt_of_lt_of_le (by positivity) (hbounds 1).1
  · exact lt_of_lt_of_le (by positivity) (hbounds 1).2.1
  · exact lt_of_lt_of_le (by positivity) (hbounds 1).2.2

/-- The derivative of `Ai` is still negative at the largest `Ai=Bi` crossing. -/
theorem airyAiDeriv_transition_neg : Airy.Real.airyAiDeriv airyEnvCrit < 0 := by
  let C : ℝ → ℝ := fun x => Airy.Real.airyAi x * Airy.Real.airyAiDeriv x +
    Airy.Real.airyBi x * Airy.Real.airyBiDeriv x
  have hcross : C airyEnvCrit < C 0 := by
    dsimp only [C]
    rw [ModulusPhase.cross_eq_integral, ModulusPhase.cross_eq_integral]
    apply div_lt_div_of_pos_right _ (by positivity)
    dsimp only [ModulusPhase.kernel1]
    exact ModulusPhase.integral_exp_strictMono
      (fun t ht => by positivity)
      (fun a => ModulusPhase.integrableOn_exp_pow a 1) transition_properties.1
  have hW := wronskian_airyReal 0
  have hCzero : Real.sqrt 3 * C 0 = 1 / Real.pi := by
    dsimp only [C]
    rw [Airy.Real.airyBi_zero_eq, Airy.Real.airyBiDeriv_zero_eq] at hW ⊢
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination hW - Real.sqrt 3 *
      Airy.Real.airyAi 0 * Airy.Real.airyAiDeriv 0 * hs
  have hs : 1 < Real.sqrt 3 := by
    have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hCpos : 0 < C 0 := by nlinarith [one_div_pos.mpr Real.pi_pos]
  have hCbound : C 0 < 1 / Real.pi := by nlinarith
  have hWc := wronskian_airyReal airyEnvCrit
  have hval : Airy.Real.airyBi airyEnvCrit = Airy.Real.airyAi airyEnvCrit :=
    transition_properties.2.1.symm
  have hA := (transition_phase_and_signs.2.1 airyEnvCrit le_rfl).1
  rw [hval] at hWc
  dsimp only [C] at hcross
  rw [hval] at hcross
  nlinarith

/-- The canonical derivative phase is negative at the transition point. -/
theorem derivativePhase_transition_neg : airyDerivPhase airyEnvCrit < 0 := by
  have hθ := derivativePhase_transition_mem_Ioo
  have hn := airyAiDeriv_transition_neg
  by_contra h
  have hs : 0 ≤ Real.sin (airyDerivPhase airyEnvCrit) :=
    Real.sin_nonneg_of_mem_Icc ⟨le_of_not_gt h, by linarith [hθ.2, Real.pi_pos]⟩
  rw [Airy.Real.airyAiDeriv_modulus_phase] at hn
  exact (mul_nonneg (airyDerivModulus_pos _).le hs).not_gt hn

/-- The complete value-zero chain starts below the largest `Ai=Bi` crossing.
Olver, Chapter 11, Lemma5.1, pp. 403–405. -/
theorem zero_interlacing_below_transition :
    DLMF.AsymptoticApproximations.airyEnvCrit > airyBiZero 1 ∧
      ∀ n : ℕ, 1 ≤ n → airyBiZero n > airyAiZero n ∧ airyAiZero n > airyBiZero (n + 1) := by
  have horder {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
      (hxy : airyPhase y < airyPhase x) : x < y := by
    by_contra hn
    have he := airy_phase_monotone.antitoneOn hy hx (le_of_not_gt hn)
    exact (not_lt_of_ge he) hxy
  have hπ := Real.pi_pos
  have hc := AsymptoticApproximations.Real.AiryEnvelope.transition_properties.1
  have hpc := AsymptoticApproximations.Real.AiryEnvelope.transition_phase_and_signs.1
  have hfirst := phaseZeroData_airyBi.spec (k := 1) le_rfl
  constructor
  · exact horder hfirst.1.le hc.le (by
      rw [hpc]
      have he : airyPhase (airyBiZero 1) = -Real.pi / 2 + Real.pi := by
        simpa only [airyBiZero, Nat.cast_one, one_mul, neg_div] using hfirst.2.2.2
      rw [he]
      linarith)
  · intro n hn
    have ha := phaseZeroData_airyAi.spec hn
    have hb := phaseZeroData_airyBi.spec hn
    have hbnext := phaseZeroData_airyBi.spec (k := n + 1) (by omega)
    have hpa : airyPhase (airyAiZero n) = (n : ℝ) * Real.pi := by
      simpa only [airyAiZero, zero_add] using ha.2.2.2
    have hpb : airyPhase (airyBiZero n) = -Real.pi / 2 + (n : ℝ) * Real.pi := by
      simpa only [airyBiZero, neg_div] using hb.2.2.2
    have hpbnext : airyPhase (airyBiZero (n + 1)) =
        -Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * Real.pi := by
      simpa only [airyBiZero, neg_div] using hbnext.2.2.2
    constructor
    · exact horder ha.1.le hb.1.le (by rw [hpa, hpb]; linarith)
    · exact horder hbnext.1.le ha.1.le (by
        rw [hpa, hpbnext]
        push_cast
        linarith)

/-- The complete derivative-zero chain starts below the same crossing.
Olver, Chapter 11, Lemma5.1, pp. 403–405. -/
theorem derivative_zero_interlacing_below_transition :
    DLMF.AsymptoticApproximations.airyEnvCrit > airyAiDerivZero 1 ∧
      ∀ n : ℕ, 1 ≤ n → airyAiDerivZero n > airyBiDerivZero n ∧
        airyBiDerivZero n > airyAiDerivZero (n + 1) := by
  have horder {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
      (hxy : airyDerivPhase y < airyDerivPhase x) : x < y := by
    by_contra hn
    have he := airy_derivPhase_monotone.antitoneOn hy hx (le_of_not_gt hn)
    exact (not_lt_of_ge he) hxy
  have hπ := Real.pi_pos
  have hc := AsymptoticApproximations.Real.AiryEnvelope.transition_properties.1
  have hpc := AsymptoticApproximations.Real.AiryEnvelope.derivativePhase_transition_neg
  have hfirst := phaseZeroData_airyAiDeriv.spec (k := 1) le_rfl
  constructor
  · exact horder hfirst.1.le hc.le (by
      have he : airyDerivPhase (airyAiDerivZero 1) = 0 := by
        simpa only [airyAiDerivZero, Nat.cast_one, one_mul, neg_add_cancel] using hfirst.2.2.2
      rw [he]
      exact hpc)
  · intro n hn
    have ha := phaseZeroData_airyAiDeriv.spec hn
    have hb := phaseZeroData_airyBiDeriv.spec hn
    have hanext := phaseZeroData_airyAiDeriv.spec (k := n + 1) (by omega)
    have hpa : airyDerivPhase (airyAiDerivZero n) = -Real.pi + (n : ℝ) * Real.pi := by
      simpa only [airyAiDerivZero] using ha.2.2.2
    have hpb : airyDerivPhase (airyBiDerivZero n) = -Real.pi / 2 + (n : ℝ) * Real.pi := by
      simpa only [airyBiDerivZero, neg_div] using hb.2.2.2
    have hpanext : airyDerivPhase (airyAiDerivZero (n + 1)) =
        -Real.pi + ((n + 1 : ℕ) : ℝ) * Real.pi := by
      simpa only [airyAiDerivZero] using hanext.2.2.2
    constructor
    · exact horder hb.1.le ha.1.le (by rw [hpa, hpb]; linarith)
    · exact horder hanext.1.le hb.1.le (by
        rw [hpb, hpanext]
        push_cast
        linarith)

end DLMF.AsymptoticApproximations.Real.AiryEnvelope
