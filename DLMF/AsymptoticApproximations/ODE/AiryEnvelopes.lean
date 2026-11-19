/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.Basic
public import DLMF.Airy.Basic.ModulusPhase
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import DLMF.Airy.Zeros.RealAndAi
import DLMF.Airy.RealAsymptotics
import DLMFMathlib.Analysis.Asymptotics.CoefficientLimits
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import DLMFMathlib.Analysis.Asymptotics.HalfLineBoundedness
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Piecewise

/-!
# Weighted real Airy envelopes

The transition point is the existing canonical `airyEnvCrit`. These weighted
moduli differ from the unweighted DLMF Chapter 9 modulus on the positive side.
The phases are actual normalized functions and the error constants are actual
suprema, without replacing them by numerical approximations. Source:
Olver, *Asymptotics and Special Functions*, Chapter 11, §2, pp. 394–397.
The first phase level `pi/4` identifies the transition; the real Wronskian
controls the positive Airy ratio. The balanced value vector and the argument of
the derivative vector give the exact weighted phase representations.
The real Airy leading terms give the weighted moduli and exponential weight at
positive infinity; the squared-modulus expansions give both moduli at negative infinity.
These limits and continuity imply finite, strictly positive supremum constants.
-/

public noncomputable section

open Filter Set Asymptotics
open DLMF.Airy
open scoped Real Topology Asymptotics

namespace DLMF.AsymptoticApproximations.Real.AiryEnvelope

/-- Olver's Airy weight `E`, with transition at the largest root `Ai=Bi`.
Olver, Chapter 11, §2, pp. 394–395. -/
@[expose]
def weight (x : ℝ) : ℝ :=
  if x ≤ airyEnvCrit then 1 else Real.sqrt (Airy.Real.airyBi x / Airy.Real.airyAi x)

/-- The two defining branches of the Airy weight. -/
theorem weight_def (x : ℝ) : weight x =
    if x ≤ airyEnvCrit then 1 else Real.sqrt (Airy.Real.airyBi x / Airy.Real.airyAi x) := rfl

/-- The oscillatory branch of the weight is one. -/
theorem weight_of_le {x : ℝ} (hx : x ≤ airyEnvCrit) : weight x = 1 := by
  simp [weight, hx]

/-- The exponential branch of the weight balances Ai and Bi. -/
theorem weight_of_gt {x : ℝ} (hx : airyEnvCrit < x) :
    weight x = Real.sqrt (Airy.Real.airyBi x / Airy.Real.airyAi x) := by
  simp [weight, hx.not_ge]

/-- The weighted Airy modulus `M`. Olver, Chapter 11, §2, p. 395. -/
@[expose]
def modulus (x : ℝ) : ℝ :=
  Real.sqrt ((weight x * Airy.Real.airyAi x) ^ 2 + (Airy.Real.airyBi x / weight x) ^ 2)

/-- The defining weighted sum of squares for `M`. -/
theorem modulus_def (x : ℝ) : modulus x =
    Real.sqrt ((weight x * Airy.Real.airyAi x) ^ 2 +
      (Airy.Real.airyBi x / weight x) ^ 2) := rfl

/-- The weighted derivative modulus `N`. Olver, Chapter 11, §2, p. 395. -/
@[expose]
def derivativeModulus (x : ℝ) : ℝ :=
  Real.sqrt ((weight x * Airy.Real.airyAiDeriv x) ^ 2 +
    (Airy.Real.airyBiDeriv x / weight x) ^ 2)

/-- The defining weighted derivative sum of squares. -/
theorem derivativeModulus_def (x : ℝ) : derivativeModulus x =
    Real.sqrt ((weight x * Airy.Real.airyAiDeriv x) ^ 2 +
      (Airy.Real.airyBiDeriv x / weight x) ^ 2) := rfl

/-- The continuous Airy phase with value `pi/4` at the transition point.
To its right the two weighted function values agree. Olver, Chapter 11, §2, p. 395. -/
@[expose]
def phase (x : ℝ) : ℝ := if x ≤ airyEnvCrit then airyPhase x else Real.pi / 4

/-- The defining normalized phase branches. -/
theorem phase_def (x : ℝ) : phase x =
    if x ≤ airyEnvCrit then airyPhase x else Real.pi / 4 := rfl

/-- The continuous weighted derivative phase. On the exponential side the vector
lies in the fourth quadrant, so its principal argument supplies the branch whose
limit is `-pi/4`. Olver, Chapter 11, §2, p. 395. -/
@[expose]
def derivativePhase (x : ℝ) : ℝ :=
  if x ≤ airyEnvCrit then airyDerivPhase x else
    Complex.arg ((Airy.Real.airyBiDeriv x / weight x : ℝ) +
      Complex.I * (weight x * Airy.Real.airyAiDeriv x : ℝ))

/-- The defining derivative-phase branches. -/
theorem derivativePhase_def (x : ℝ) : derivativePhase x =
    if x ≤ airyEnvCrit then airyDerivPhase x else
      Complex.arg ((Airy.Real.airyBiDeriv x / weight x : ℝ) +
        Complex.I * (weight x * Airy.Real.airyAiDeriv x : ℝ)) := rfl

/-- The Airy error constant `Lambda` is a supremum, with no numerical approximation.
Olver, Chapter 11, §2, p. 396. -/
@[expose]
def errorConstant : ℝ := sSup (range fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2)

/-- The defining supremum of `Lambda`. -/
theorem errorConstant_def : errorConstant =
    sSup (range fun x : ℝ => Real.pi * |x| ^ (1 / 2 : ℝ) * modulus x ^ 2) := rfl

/-- The Ai-specific error constant `mu_1`. Olver, Chapter 11, §2, p. 396. -/
@[expose]
def aiErrorConstant : ℝ := sSup (range fun x : ℝ =>
  Real.pi * weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyAi x|)

/-- The defining supremum of `mu_1`. -/
theorem aiErrorConstant_def : aiErrorConstant = sSup (range fun x : ℝ =>
    Real.pi * weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyAi x|) := rfl

/-- The Bi-specific error constant `mu_2`. Olver, Chapter 11, §2, p. 396. -/
@[expose]
def biErrorConstant : ℝ := sSup (range fun x : ℝ =>
  Real.pi / weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyBi x|)

/-- The defining supremum of `mu_2`. -/
theorem biErrorConstant_def : biErrorConstant = sSup (range fun x : ℝ =>
    Real.pi / weight x * modulus x * |x| ^ (1 / 2 : ℝ) * |Airy.Real.airyBi x|) := rfl

/-- The first phase level `pi/4` is a negative Airy crossing. Both Airy values
are positive from that point onwards, and their ratio is strictly increasing. -/
theorem exists_negative_airyAi_eq_airyBi :
    ∃ c : ℝ, c < 0 ∧ airyPhase c = Real.pi / 4 ∧
      Airy.Real.airyAi c = Airy.Real.airyBi c ∧
      (∀ x : ℝ, c ≤ x → 0 < Airy.Real.airyAi x ∧ 0 < Airy.Real.airyBi x) ∧
      StrictMonoOn (fun x => Airy.Real.airyBi x / Airy.Real.airyAi x) (Ici c) := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc, hpc⟩ := phaseZeroData_airyAi.exists_level
    (L := Real.pi / 4) (by rw [airyPhase_zero]; linarith)
  have hcneg : c < 0 := lt_of_le_of_ne hc (by
    intro he
    rw [he, airyPhase_zero] at hpc
    linarith)
  have hpos (x : ℝ) (hx : c ≤ x) :
      0 < Airy.Real.airyAi x ∧ 0 < Airy.Real.airyBi x := by
    by_cases hx0 : x ≤ 0
    · have hlow : Real.pi / 6 ≤ airyPhase x := by
        rw [← airyPhase_zero]
        exact airy_phase_monotone.antitoneOn hx0 (mem_Iic.mpr le_rfl) hx0
      have hhigh : airyPhase x ≤ Real.pi / 4 := by
        rw [← hpc]
        exact airy_phase_monotone.antitoneOn hc hx0 hx
      rw [Airy.Real.airyAi_modulus_phase, Airy.Real.airyBi_modulus_phase]
      exact ⟨mul_pos (airyModulus_pos x)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
        mul_pos (airyModulus_pos x)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩
    · exact ⟨Airy.Real.airyAi_pos (le_of_not_ge hx0), Airy.Real.airyBi_pos (le_of_not_ge hx0)⟩
  have hcross : Airy.Real.airyAi c = Airy.Real.airyBi c := by
    rw [Airy.Real.airyAi_modulus_phase, Airy.Real.airyBi_modulus_phase, hpc,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hratio (x : ℝ) (hx : c ≤ x) :
      HasDerivAt (fun x => Airy.Real.airyBi x / Airy.Real.airyAi x)
        (1 / (Real.pi * Airy.Real.airyAi x ^ 2)) x := by
    apply ((Airy.Real.hasDerivAt_airyBi x).div (Airy.Real.hasDerivAt_airyAi x)
      (hpos x hx).1.ne').congr_deriv
    have hW := wronskian_airyReal x
    field_simp [Real.pi_ne_zero, (hpos x hx).1.ne'] at hW ⊢
    linear_combination hW
  have hmono : StrictMonoOn (fun x => Airy.Real.airyBi x / Airy.Real.airyAi x) (Ici c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c) ?_ ?_
    · exact fun x hx => (hratio x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : c ≤ x := le_of_lt (by simpa only [interior_Ici, mem_Ioi] using hx)
      rw [(hratio x hx').deriv]
      exact one_div_pos.mpr (mul_pos hπ (pow_pos (hpos x hx').1 2))
  exact ⟨c, hcneg, hpc, hcross, hpos, hmono⟩

/-- The transition point exists, is negative, and is the largest real crossing.
Olver, Chapter 11, §2, p. 394. -/
theorem transition_properties :
    airyEnvCrit < 0 ∧ Airy.Real.airyAi airyEnvCrit = Airy.Real.airyBi airyEnvCrit ∧
      ∀ x : ℝ, Airy.Real.airyAi x = Airy.Real.airyBi x → x ≤ airyEnvCrit := by
  obtain ⟨c, hc, hpc, hcross, hpos, hmono⟩ := exists_negative_airyAi_eq_airyBi
  have hcrossC : airyAi c = airyBi c := by
    rw [airyAi_ofReal_eq, airyBi_ofReal_eq, hcross]
  have hgreat (x : ℝ) (hx : Airy.Real.airyAi x = Airy.Real.airyBi x) : x ≤ c := by
    by_contra hn
    have hcx : c < x := lt_of_not_ge hn
    have hr := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hcx.le) hcx
    dsimp only at hr
    rw [← hcross, div_self (hpos c le_rfl).1.ne', ← hx,
      div_self (hpos x hcx.le).1.ne'] at hr
    exact lt_irrefl _ hr
  have heq : airyEnvCrit = c := by
    apply IsLUB.csSup_eq (s := {x : ℝ | x ≤ 0 ∧ airyAi x = airyBi x})
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact hgreat x (by
          simpa only [airyAi_ofReal_eq, airyBi_ofReal_eq, Complex.ofReal_inj] using hx.2)
      · intro b hb
        exact hb ⟨hc.le, hcrossC⟩
    · exact ⟨c, hc.le, hcrossC⟩
  rw [heq]
  exact ⟨hc, hcross, hgreat⟩

/-- The first phase crossing gives the positive Airy interval and the monotone
ratio which defines the growing weight. -/
theorem transition_phase_and_signs :
    airyPhase airyEnvCrit = Real.pi / 4 ∧
      (∀ x : ℝ, airyEnvCrit ≤ x → 0 < Airy.Real.airyAi x ∧ 0 < Airy.Real.airyBi x) ∧
      StrictMonoOn (fun x => Airy.Real.airyBi x / Airy.Real.airyAi x) (Ici airyEnvCrit) := by
  obtain ⟨c, hc, hpc, hcross, hpos, hmono⟩ := exists_negative_airyAi_eq_airyBi
  have hcle : c ≤ airyEnvCrit := transition_properties.2.2 c hcross
  have heq : c = airyEnvCrit := by
    apply le_antisymm hcle
    by_contra hn
    have hc_lt : c < airyEnvCrit := lt_of_not_ge hn
    have hr := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hcle) hc_lt
    dsimp only at hr
    rw [← hcross, div_self (hpos c le_rfl).1.ne',
      ← transition_properties.2.1, div_self (hpos _ hcle).1.ne'] at hr
    exact lt_irrefl _ hr
  rw [← heq]
  exact ⟨hpc, hpos, hmono⟩

/-- The weight is continuous, at least one, and nondecreasing.
Olver, Chapter 11, §2, pp. 394–395. -/
theorem weight_properties : Continuous weight ∧ Monotone weight ∧ ∀ x, 1 ≤ weight x := by
  obtain ⟨hphase, hpos, hmono⟩ := transition_phase_and_signs
  have hcross := transition_properties.2.1
  let R := fun x => Airy.Real.airyBi x / Airy.Real.airyAi x
  have hR₀ : R airyEnvCrit = 1 := by
    dsimp only [R]
    rw [← hcross, div_self (hpos _ le_rfl).1.ne']
  have hRone (x : ℝ) (hx : airyEnvCrit ≤ x) : 1 ≤ R x := by
    have he := hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    exact hR₀ ▸ he
  have hsqrt (x : ℝ) (hx : airyEnvCrit ≤ x) : 1 ≤ Real.sqrt (R x) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hRone x hx)
  have hRc : ContinuousOn R (Ici airyEnvCrit) := by
    have hAc : Continuous Airy.Real.airyAi := continuous_iff_continuousAt.mpr fun x =>
      (Airy.Real.hasDerivAt_airyAi x).continuousAt
    have hBc : Continuous Airy.Real.airyBi := continuous_iff_continuousAt.mpr fun x =>
      (Airy.Real.hasDerivAt_airyBi x).continuousAt
    exact hBc.continuousOn.div hAc.continuousOn (fun x hx => (hpos x hx).1.ne')
  have hwc : Continuous weight := by
    apply continuous_if (p := fun x : ℝ => x ≤ airyEnvCrit)
    · intro x hx
      have hfront : frontier {x : ℝ | x ≤ airyEnvCrit} = {airyEnvCrit} :=
        frontier_Iic
      have he : x = airyEnvCrit := by
        simpa only [hfront, mem_singleton_iff] using hx
      subst x
      simpa only [R, Real.sqrt_one] using (congrArg Real.sqrt hR₀).symm
    · exact continuousOn_const
    · have hset : {x : ℝ | ¬x ≤ airyEnvCrit} = Ioi airyEnvCrit := by
        ext x
        exact not_le
      rw [hset, closure_Ioi]
      exact Real.continuous_sqrt.comp_continuousOn hRc
  refine ⟨hwc, ?_, ?_⟩
  · intro x y hxy
    by_cases hy : y ≤ airyEnvCrit
    · rw [weight_of_le (hxy.trans hy), weight_of_le hy]
    · have hy' : airyEnvCrit < y := lt_of_not_ge hy
      by_cases hx : x ≤ airyEnvCrit
      · rw [weight_of_le hx, weight_of_gt hy']
        exact hsqrt y hy'.le
      · have hx' : airyEnvCrit < x := lt_of_not_ge hx
        rw [weight_of_gt hx', weight_of_gt hy']
        exact Real.sqrt_le_sqrt (hmono.monotoneOn hx'.le hy'.le hxy)
  · intro x
    by_cases hx : x ≤ airyEnvCrit
    · rw [weight_of_le hx]
    · rw [weight_of_gt (lt_of_not_ge hx)]
      exact hsqrt x (le_of_not_ge hx)

/-- Both weighted moduli are continuous and strictly positive.
Olver, Chapter 11, §2, p. 395. -/
theorem modulus_properties : Continuous modulus ∧ Continuous derivativeModulus ∧
    ∀ x, 0 < modulus x ∧ 0 < derivativeModulus x := by
  have hw := weight_properties
  have hwpos (x : ℝ) : 0 < weight x := lt_of_lt_of_le zero_lt_one (hw.2.2 x)
  have hAc : Continuous Airy.Real.airyAi := continuous_iff_continuousAt.mpr fun x =>
    (Airy.Real.hasDerivAt_airyAi x).continuousAt
  have hBc : Continuous Airy.Real.airyBi := continuous_iff_continuousAt.mpr fun x =>
    (Airy.Real.hasDerivAt_airyBi x).continuousAt
  have hAdc : Continuous Airy.Real.airyAiDeriv := continuous_iff_continuousAt.mpr fun x =>
    (Airy.Real.hasDerivAt_airyAiDeriv x).continuousAt
  have hBdc : Continuous Airy.Real.airyBiDeriv := continuous_iff_continuousAt.mpr fun x =>
    (Airy.Real.hasDerivAt_airyBiDeriv x).continuousAt
  have hMc : Continuous modulus := Real.continuous_sqrt.comp
    (((hw.1.mul hAc).pow 2).add ((hBc.div hw.1 (fun x => (hwpos x).ne')).pow 2))
  have hNc : Continuous derivativeModulus := Real.continuous_sqrt.comp
    (((hw.1.mul hAdc).pow 2).add ((hBdc.div hw.1 (fun x => (hwpos x).ne')).pow 2))
  refine ⟨hMc, hNc, fun x => ?_⟩
  have hMpos : 0 < (weight x * Airy.Real.airyAi x) ^ 2 +
      (Airy.Real.airyBi x / weight x) ^ 2 := by
    apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
    intro he
    obtain ⟨ha, hb⟩ := sq_add_sq_eq_zero.mp he.symm
    have ha₀ : Airy.Real.airyAi x = 0 := (mul_eq_zero.mp ha).resolve_left (hwpos x).ne'
    have hb₀ : Airy.Real.airyBi x = 0 := (div_eq_zero_iff.mp hb).resolve_right (hwpos x).ne'
    have hW := wronskian_airyReal x
    rw [ha₀, hb₀, zero_mul, mul_zero, sub_zero] at hW
    exact one_div_ne_zero Real.pi_ne_zero hW.symm
  have hNpos : 0 < (weight x * Airy.Real.airyAiDeriv x) ^ 2 +
      (Airy.Real.airyBiDeriv x / weight x) ^ 2 := by
    apply lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
    intro he
    obtain ⟨ha, hb⟩ := sq_add_sq_eq_zero.mp he.symm
    have ha₀ : Airy.Real.airyAiDeriv x = 0 := (mul_eq_zero.mp ha).resolve_left (hwpos x).ne'
    have hb₀ : Airy.Real.airyBiDeriv x = 0 :=
      (div_eq_zero_iff.mp hb).resolve_right (hwpos x).ne'
    have hW := wronskian_airyReal x
    rw [ha₀, hb₀, zero_mul, mul_zero, sub_zero] at hW
    exact one_div_ne_zero Real.pi_ne_zero hW.symm
  exact ⟨Real.sqrt_pos.mpr hMpos, Real.sqrt_pos.mpr hNpos⟩

/-- To the right of the transition, the weight balances the two positive Airy values. -/
theorem weight_mul_airyAi_eq_airyBi_div_weight {x : ℝ} (hx : airyEnvCrit < x) :
    weight x * Airy.Real.airyAi x = Airy.Real.airyBi x / weight x := by
  have hpos := transition_phase_and_signs.2.1 x hx.le
  have hwpos : 0 < weight x := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)
  have hw2 : weight x ^ 2 = Airy.Real.airyBi x / Airy.Real.airyAi x := by
    rw [weight_of_gt hx, Real.sq_sqrt (div_pos hpos.2 hpos.1).le]
  apply (eq_div_iff hwpos.ne').mpr
  calc
    weight x * Airy.Real.airyAi x * weight x = weight x ^ 2 * Airy.Real.airyAi x := by ring
    _ = Airy.Real.airyBi x := by rw [hw2, div_mul_cancel₀ _ hpos.1.ne']

/-- The actual phases give all four weighted sine/cosine representations.
Olver, Chapter 11, §2, p. 395. -/
theorem phase_representations (x : ℝ) :
    weight x * Airy.Real.airyAi x = modulus x * Real.sin (phase x) ∧
    Airy.Real.airyBi x / weight x = modulus x * Real.cos (phase x) ∧
    weight x * Airy.Real.airyAiDeriv x = derivativeModulus x * Real.sin (derivativePhase x) ∧
    Airy.Real.airyBiDeriv x / weight x = derivativeModulus x * Real.cos (derivativePhase x) := by
  by_cases hx : x ≤ airyEnvCrit
  · simpa only [weight_of_le hx, phase, derivativePhase, hx, ite_true, modulus,
      derivativeModulus, one_mul, div_one, airyModulus, airyDerivModulus] using
      And.intro (Airy.Real.airyAi_modulus_phase (x := x))
        ⟨Airy.Real.airyBi_modulus_phase, Airy.Real.airyAiDeriv_modulus_phase,
          Airy.Real.airyBiDeriv_modulus_phase⟩
  · have hx' : airyEnvCrit < x := lt_of_not_ge hx
    have hwpos : 0 < weight x := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)
    have hpos := transition_phase_and_signs.2.1 x hx'.le
    have hbal := weight_mul_airyAi_eq_airyBi_div_weight hx'
    have hM : modulus x = Real.sqrt 2 * (weight x * Airy.Real.airyAi x) := by
      rw [modulus, ← hbal]
      rw [show (weight x * Airy.Real.airyAi x) ^ 2 +
        (weight x * Airy.Real.airyAi x) ^ 2 =
          2 * (weight x * Airy.Real.airyAi x) ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (mul_pos hwpos hpos.1).le]
    let Z : ℂ := (Airy.Real.airyBiDeriv x / weight x : ℝ) +
      Complex.I * (weight x * Airy.Real.airyAiDeriv x : ℝ)
    have hZre : Z.re = Airy.Real.airyBiDeriv x / weight x := by simp [Z]
    have hZim : Z.im = weight x * Airy.Real.airyAiDeriv x := by simp [Z]
    have hZN : ‖Z‖ = derivativeModulus x := by
      rw [Complex.norm_def, Complex.normSq_apply, hZre, hZim, derivativeModulus]
      congr 1
      ring
    simp only [phase, derivativePhase, hx, ite_false, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hM]
      linear_combination -(weight x * Airy.Real.airyAi x / 2) *
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    · rw [← hbal, hM]
      linear_combination -(weight x * Airy.Real.airyAi x / 2) *
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    · exact hZim.symm.trans ((Complex.norm_mul_sin_arg Z).symm.trans (by rw [hZN]))
    · exact hZre.symm.trans ((Complex.norm_mul_cos_arg Z).symm.trans (by rw [hZN]))

/-- The derivative of `Bi` stays positive to the right of the Airy transition. -/
theorem airyBiDeriv_pos_of_transition_le {x : ℝ} (hx : airyEnvCrit ≤ x) :
    0 < Airy.Real.airyBiDeriv x := by
  have hc : Continuous Airy.Real.airyBiDeriv := continuous_iff_continuousAt.mpr fun t =>
    (Airy.Real.hasDerivAt_airyBiDeriv t).continuousAt
  by_cases hx0 : 0 ≤ x
  · by_contra hn
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hx0 hc.continuousOn
      (show 0 ∈ Icc (Airy.Real.airyBiDeriv x) (Airy.Real.airyBiDeriv 0) from
        ⟨le_of_not_gt hn, Airy.Real.airyBiDeriv_zero_pos.le⟩)
    have hneg := airyBiDeriv_real_zeros_negative heq
    linarith [ht.1]
  · have hanti : AntitoneOn Airy.Real.airyBiDeriv (Icc airyEnvCrit 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
        (fun t _ => (Airy.Real.hasDerivAt_airyBiDeriv t).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have ht' : t ∈ Icc airyEnvCrit 0 := interior_subset ht
      rw [(Airy.Real.hasDerivAt_airyBiDeriv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg ht'.2
        (transition_phase_and_signs.2.1 t ht'.1).2.le
    exact lt_of_lt_of_le Airy.Real.airyBiDeriv_zero_pos
      (hanti ⟨hx, (le_of_not_ge hx0)⟩ ⟨transition_properties.1.le, le_rfl⟩
        (le_of_not_ge hx0))

/-- The canonical derivative phase at the transition lies in its principal right-half-plane
branch. -/
theorem derivativePhase_transition_mem_Ioo :
    airyDerivPhase airyEnvCrit ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hπ := Real.pi_pos
  have hl := airy_derivPhase_monotone
    (mem_Iic.mpr transition_properties.1.le) (mem_Iic.mpr le_rfl) transition_properties.1
  rw [airyDerivPhase_zero] at hl
  refine ⟨by linarith, ?_⟩
  by_contra hn
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' transition_properties.1.le
    airyDerivPhase_continuous.continuousOn
    (show Real.pi / 2 ∈ Icc (airyDerivPhase 0) (airyDerivPhase airyEnvCrit) from
      ⟨by rw [airyDerivPhase_zero]; linarith, le_of_not_gt hn⟩)
  have hp := airyBiDeriv_pos_of_transition_le ht.1
  rw [Airy.Real.airyBiDeriv_modulus_phase, heq, Real.cos_pi_div_two, mul_zero] at hp
  exact lt_irrefl _ hp

/-- The argument of the weighted derivative vector agrees with the canonical phase at
its transition point. -/
theorem arg_derivativeVector_transition :
    Complex.arg ((Airy.Real.airyBiDeriv airyEnvCrit / weight airyEnvCrit : ℝ) +
      Complex.I * (weight airyEnvCrit * Airy.Real.airyAiDeriv airyEnvCrit : ℝ)) =
      airyDerivPhase airyEnvCrit := by
  have hθ := derivativePhase_transition_mem_Ioo
  have hπ := Real.pi_pos
  rw [weight_of_le le_rfl, div_one, one_mul,
    Airy.Real.airyBiDeriv_modulus_phase, Airy.Real.airyAiDeriv_modulus_phase]
  simp only [Complex.ofReal_mul]
  calc
    Complex.arg ((airyDerivModulus airyEnvCrit : ℂ) * Real.cos (airyDerivPhase airyEnvCrit) +
        Complex.I * ((airyDerivModulus airyEnvCrit : ℂ) *
          Real.sin (airyDerivPhase airyEnvCrit))) =
        Complex.arg ((airyDerivModulus airyEnvCrit : ℂ) *
          (Real.cos (airyDerivPhase airyEnvCrit) +
            Real.sin (airyDerivPhase airyEnvCrit) * Complex.I)) := by congr 1; ring
    _ = airyDerivPhase airyEnvCrit := by
      simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
        (Complex.arg_mul_cos_add_sin_mul_I (r := airyDerivModulus airyEnvCrit)
          (θ := airyDerivPhase airyEnvCrit) (airyDerivModulus_pos _)
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)

/-- Both weighted Airy phases are continuous across the canonical transition. -/
theorem continuous_phases : Continuous phase ∧ Continuous derivativePhase := by
  have hfront : frontier {x : ℝ | x ≤ airyEnvCrit} = {airyEnvCrit} := frontier_Iic
  have hset : {x : ℝ | ¬x ≤ airyEnvCrit} = Ioi airyEnvCrit := by ext x; exact not_le
  have hp : Continuous phase := by
    apply continuous_if (p := fun x : ℝ => x ≤ airyEnvCrit)
    · intro x hx
      have he : x = airyEnvCrit := by simpa only [hfront, mem_singleton_iff] using hx
      subst x
      exact transition_phase_and_signs.1
    · exact airyPhase_continuous.continuousOn
    · exact continuousOn_const
  have hw := weight_properties.1
  have hw0 (x : ℝ) : weight x ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)).ne'
  have hAc : Continuous Airy.Real.airyAiDeriv := continuous_iff_continuousAt.mpr fun x =>
    (Airy.Real.hasDerivAt_airyAiDeriv x).continuousAt
  have hBc : Continuous Airy.Real.airyBiDeriv := continuous_iff_continuousAt.mpr fun x =>
    (Airy.Real.hasDerivAt_airyBiDeriv x).continuousAt
  let Z : ℝ → ℂ := fun x => (Airy.Real.airyBiDeriv x / weight x : ℝ) +
    Complex.I * (weight x * Airy.Real.airyAiDeriv x : ℝ)
  have hZ : Continuous Z := (Complex.continuous_ofReal.comp (hBc.div hw hw0)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (hw.mul hAc)))
  have harg : ContinuousOn (fun x => Complex.arg (Z x)) (Ici airyEnvCrit) := by
    refine Complex.continuousOn_arg.comp hZ.continuousOn ?_
    intro x hx
    apply Complex.mem_slitPlane_iff.mpr
    left
    dsimp only [Z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact div_pos (airyBiDeriv_pos_of_transition_le hx)
      (lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x))
  refine ⟨hp, ?_⟩
  apply continuous_if (p := fun x : ℝ => x ≤ airyEnvCrit)
  · intro x hx
    have he : x = airyEnvCrit := by simpa only [hfront, mem_singleton_iff] using hx
    subst x
    exact arg_derivativeVector_transition.symm
  · exact airyDerivPhase_continuous.continuousOn
  · rw [hset, closure_Ioi]
    exact harg


/-- The ratio of weighted derivative components tends to minus one. -/
theorem tendsto_weighted_derivative_ratio :
    Tendsto (fun x : ℝ => weight x ^ 2 * Airy.Real.airyAiDeriv x /
      Airy.Real.airyBiDeriv x) atTop (𝓝 (-1)) := by
  have he := (Airy.Real.airyBi_isEquivalent.div Airy.Real.airyAi_isEquivalent).mul
    (Airy.Real.airyAiDeriv_isEquivalent.div Airy.Real.airyBiDeriv_isEquivalent)
  apply IsEquivalent.tendsto_const
  refine (he.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop airyEnvCrit] with x hx
    dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [weight_of_gt hx, Real.sq_sqrt
      (div_pos (transition_phase_and_signs.2.1 x hx.le).2
        (transition_phase_and_signs.2.1 x hx.le).1).le]
    ring
  · filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Pi.div_apply, Pi.mul_apply, Function.const_apply]
    simp only [Real.exp_neg]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.rpow_pos_of_pos hx (1 / 4 : ℝ)).ne', (Real.exp_pos _).ne']

/-- The weighted Airy derivative phase has its prescribed fourth-quadrant limit. -/
theorem tendsto_derivativePhase :
    Tendsto derivativePhase atTop (𝓝 (-Real.pi / 4)) := by
  have hπ := Real.pi_pos
  let T : ℝ → ℝ := fun x => weight x ^ 2 * Airy.Real.airyAiDeriv x /
    Airy.Real.airyBiDeriv x
  have hT : Tendsto T atTop (𝓝 (-1)) := tendsto_weighted_derivative_ratio
  have hZ : Tendsto (fun x => (1 : ℂ) + Complex.I * (T x : ℂ)) atTop
      (𝓝 (1 - Complex.I)) := by
    have he := (tendsto_const_nhds (x := (1 : ℂ))).add
      ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hT))
    simpa only [Function.comp_apply, Complex.ofReal_neg, Complex.ofReal_one,
      mul_neg, mul_one, sub_eq_add_neg] using he
  have harg : ContinuousAt Complex.arg (1 - Complex.I) := by
    apply Complex.continuousAt_arg
    apply Complex.mem_slitPlane_iff.mpr
    left
    norm_num
  have hvalue : Complex.arg (1 - Complex.I) = -Real.pi / 4 := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have he : (1 - Complex.I : ℂ) = (Real.sqrt 2 : ℂ) *
        (Real.cos (-Real.pi / 4) + Real.sin (-Real.pi / 4) * Complex.I) := by
      rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> simp only [Complex.sub_re, Complex.one_re, Complex.I_re,
        Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
      all_goals nlinarith
    rw [he]
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
      (Complex.arg_mul_cos_add_sin_mul_I (r := Real.sqrt 2) (θ := -Real.pi / 4)
        hs ⟨by linarith, by linarith⟩)
  rw [← hvalue]
  refine (harg.tendsto.comp hZ).congr' ?_
  filter_upwards [eventually_gt_atTop airyEnvCrit] with x hx
  dsimp only [Function.comp_apply, derivativePhase]
  rw [ite_eq_right hx.not_ge]
  have hB := airyBiDeriv_pos_of_transition_le hx.le
  have hw : 0 < weight x := lt_of_lt_of_le zero_lt_one (weight_properties.2.2 x)
  have he : ((Airy.Real.airyBiDeriv x / weight x : ℝ) +
      Complex.I * (weight x * Airy.Real.airyAiDeriv x : ℝ) : ℂ) =
        ((Airy.Real.airyBiDeriv x / weight x : ℝ) : ℂ) *
          (1 + Complex.I * (T x : ℂ)) := by
    dsimp only [T]
    push_cast
    field_simp [hw.ne', hB.ne']
  rw [he, Complex.arg_real_mul _ (div_pos hB hw)]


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


end DLMF.AsymptoticApproximations.Real.AiryEnvelope
