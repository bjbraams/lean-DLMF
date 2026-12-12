/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Integrals.Basic
public import DLMF.AsymptoticApproximations.Integrals.ExpansionCoefficients
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMFMathlib.Analysis.Analytic.QuadraticInverse
import DLMFMathlib.Analysis.Analytic.RealQuadraticInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Normed.Algebra.SquareRoot
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Asymptotics.Bleistein.UniformBound

/-!
# The cosine-phase endpoint coalescence example

Olver, *Asymptotics and Special Functions*, Chapter 9, §10,
pp. 346–351. The monotone inverse is defined on both sides
of its saddle. All endpoint derivatives are taken within the physical interval,
so the coalesced case a=0 is included.
The canonical Gaussian moment scaling uses TauCeti's Bleistein remainder theorem
on an amplitude consisting of a single monomial.
-/

public noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace DLMF.AsymptoticApproximations.CosineEndpoint

/-- The cosine phase in Olver, Chapter 9, §10, pp. 346–351. -/
@[expose]
def phase (a θ : ℝ) : ℝ := Real.cos θ + θ * Real.sin a

/-- The endpoint distance of the canonical quadratic saddle. -/
@[expose]
def saddle (a : ℝ) : ℝ := Real.sqrt (2 * (phase a a - 1))

/-- The transformed upper endpoint of the finite cosine integral. -/
@[expose]
def upperEndpoint (a : ℝ) : ℝ :=
  saddle a + Real.sqrt (2 * (phase a a - phase a (Real.pi / 2)))

/-- The two monotone branches of the cosine-phase inverse.
Olver, Chapter 9, §10, pp. 346–351. -/
@[expose]
def inverse (a w : ℝ) : ℝ :=
  if w ≤ saddle a then
    Function.invFunOn (phase a) (Icc 0 a) (1 + saddle a * w - w ^ 2 / 2)
  else Function.invFunOn (phase a) (Icc a (Real.pi / 2))
    (1 + saddle a * w - w ^ 2 / 2)

/-- The inverse-Jacobian Taylor coefficient, including the one-sided
coalesced endpoint. Olver, Chapter 9, §10. -/
@[expose]
def coefficient (s : ℕ) (a : ℝ) : ℝ :=
  iteratedDerivWithin s (derivWithin (inverse a) (Icc 0 (upperEndpoint a)))
    (Icc 0 (upperEndpoint a)) (saddle a) / s.factorial

/-- The Gaussian moment with its original centered lower endpoint.
Olver, Chapter 9, §10, pp. 346–351. -/
@[expose]
def moment (s : ℕ) (a x : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), Real.exp (-x * (w - saddle a) ^ 2 / 2) * (w - saddle a) ^ s

/-- The defining cosine phase. -/
theorem phase_def (a θ : ℝ) : phase a θ = Real.cos θ + θ * Real.sin a := rfl

/-- The defining saddle-distance normalization. -/
theorem saddle_def (a : ℝ) : saddle a = Real.sqrt (2 * (phase a a - 1)) := rfl

/-- The defining transformed upper endpoint. -/
theorem upperEndpoint_def (a : ℝ) : upperEndpoint a =
    saddle a + Real.sqrt (2 * (phase a a - phase a (Real.pi / 2))) := rfl

/-- The defining pair of monotone inverse branches. -/
theorem inverse_def (a w : ℝ) : inverse a w =
    if w ≤ saddle a then
      Function.invFunOn (phase a) (Icc 0 a) (1 + saddle a * w - w ^ 2 / 2)
    else Function.invFunOn (phase a) (Icc a (Real.pi / 2))
      (1 + saddle a * w - w ^ 2 / 2) := rfl

/-- The defining derivative coefficient. -/
theorem coefficient_def (s : ℕ) (a : ℝ) : coefficient s a =
    iteratedDerivWithin s (derivWithin (inverse a) (Icc 0 (upperEndpoint a)))
      (Icc 0 (upperEndpoint a)) (saddle a) / s.factorial := rfl

/-- The defining convergent Gaussian moment. -/
theorem moment_def (s : ℕ) (a x : ℝ) : moment s a x =
    ∫ w in Ioi (0 : ℝ), Real.exp (-x * (w - saddle a) ^ 2 / 2) *
      (w - saddle a) ^ s := rfl

/-- First derivative of the cosine endpoint phase. -/
private theorem phase_deriv (a θ : ℝ) :
    deriv (phase a) θ = -Real.sin θ + Real.sin a :=
  ((Real.hasDerivAt_cos θ).add ((hasDerivAt_id θ).mul_const (Real.sin a))).deriv.trans
    (by rw [one_mul])

/-- Second derivative of the cosine endpoint phase. -/
private theorem phase_second_deriv (a θ : ℝ) :
    iteratedDeriv 2 (phase a) θ = -Real.cos θ := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
    funext (phase_deriv a)]
  exact ((Real.hasDerivAt_sin θ).neg.add_const (Real.sin a)).deriv

/-- The cosine phase is strictly increasing up to its saddle and strictly decreasing
afterwards. -/
private theorem phase_mono_anti {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    StrictMonoOn (phase a) (Icc 0 a) ∧ StrictAntiOn (phase a) (Icc a (Real.pi / 2)) := by
  have hc : Continuous (phase a) := by unfold phase; fun_prop
  have haI : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ha.1, ha.2.le⟩
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 a) hc.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Icc a _) hc.continuousOn ?_⟩
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [phase_deriv]
    have hsin := Real.strictMonoOn_sin
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hθ.1.le, hθ.2.le.trans ha.2.le⟩ haI hθ.2
    linarith
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [phase_deriv]
    have hsin := Real.strictMonoOn_sin haI ⟨haI.1.trans hθ.1.le, hθ.2.le⟩ hθ.1
    linarith

section InverseBranches

/-- Quadratic comparison phase with a stationary point at the transformed saddle. -/
private def cosineQuadratic (a w : ℝ) : ℝ := 1 + saddle a * w - w ^ 2 / 2

/-- The quadratic has the same maximum value as the original phase. -/
private theorem cosineQuadratic_eq {a : ℝ} (h : 1 ≤ phase a a) (w : ℝ) :
    cosineQuadratic a w = phase a a - (w - saddle a) ^ 2 / 2 := by
  have hsq : saddle a ^ 2 = 2 * (phase a a - 1) := Real.sq_sqrt (by linarith)
  unfold cosineQuadratic
  linear_combination hsq / 2

/-- Matching the ranges of the monotone phase and quadratic gives their inverse branches. -/
private theorem mapsTo_cosineInverse_branches {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    MapsTo (cosineQuadratic a) (Icc 0 (saddle a)) (Icc (phase a 0) (phase a a)) ∧
    MapsTo (cosineQuadratic a) (Icc (saddle a) (upperEndpoint a))
      (Icc (phase a (Real.pi / 2)) (phase a a)) ∧
    cosineQuadratic a (saddle a) = phase a a ∧
    cosineQuadratic a (upperEndpoint a) = phase a (Real.pi / 2) := by
  have ⟨hm, hn⟩ := phase_mono_anti ha
  have h0 : phase a 0 = 1 := by simp [phase]
  have hmax := hm.monotoneOn (left_mem_Icc.mpr ha.1) (right_mem_Icc.mpr ha.1) ha.1
  rw [h0] at hmax
  have hright := hn.antitoneOn (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2.le
  let d := Real.sqrt (2 * (phase a a - phase a (Real.pi / 2)))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = 2 * (phase a a - phase a (Real.pi / 2)) := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [h0]
    refine ⟨?_, ?_⟩
    · have hprod := mul_nonneg hw.1 (sub_nonneg.mpr hw.2)
      dsimp [cosineQuadratic]
      nlinarith [sq_nonneg w]
    · rw [cosineQuadratic_eq hmax]
      nlinarith [sq_nonneg (w - saddle a)]
  · intro w hw
    have hwd : 0 ≤ w - saddle a := sub_nonneg.mpr hw.1
    have hwd' : w - saddle a ≤ d := by
      exact sub_le_iff_le_add.mpr (by simpa only [upperEndpoint, d, add_comm] using hw.2)
    rw [cosineQuadratic_eq hmax]
    exact ⟨by linarith [pow_le_pow_left₀ hwd hwd' 2], by nlinarith [sq_nonneg (w - saddle a)]⟩
  · rw [cosineQuadratic_eq hmax, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
  · rw [cosineQuadratic_eq hmax]
    change phase a a - (saddle a + d - saddle a) ^ 2 / 2 = _
    rw [add_sub_cancel_left, hd2]
    ring

end InverseBranches

/-- The inverse exactly matches the two phases and endpoint/saddle values.
Olver, Chapter 9, §10, pp. 346–351. -/
theorem inverse_spec {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    StrictMonoOn (inverse a) (Icc 0 (upperEndpoint a)) ∧
      inverse a 0 = 0 ∧ inverse a (saddle a) = a ∧
      inverse a (upperEndpoint a) = Real.pi / 2 ∧
      ∀ w ∈ Icc 0 (upperEndpoint a),
        phase a (inverse a w) = 1 + saddle a * w - w ^ 2 / 2 := by
  obtain ⟨hm, hn⟩ := phase_mono_anti ha
  obtain ⟨hqL, hqR, hqS, hqU⟩ := mapsTo_cosineInverse_branches ha
  have hc : Continuous (phase a) := by unfold phase; fun_prop
  have hL : SurjOn (phase a) (Icc 0 a) (Icc (phase a 0) (phase a a)) :=
    (hc.continuousOn.image_Icc_of_monotoneOn ha.1 hm.monotoneOn).ge
  have hR : SurjOn (phase a) (Icc a (Real.pi / 2)) (Icc (phase a (Real.pi / 2)) (phase a a)) :=
    (hc.continuousOn.image_Icc_of_antitoneOn ha.2.le hn.antitoneOn).ge
  have hleft {w : ℝ} (hw : w ∈ Icc 0 (saddle a)) :
      inverse a w ∈ Icc 0 a ∧ phase a (inverse a w) = cosineQuadratic a w := by
    rw [inverse, ite_eq_left hw.2]
    exact ⟨hL.mapsTo_invFunOn (hqL hw), hL.rightInvOn_invFunOn (hqL hw)⟩
  have hright {w : ℝ} (hw : w ∈ Icc (saddle a) (upperEndpoint a)) (hs : saddle a < w) :
      inverse a w ∈ Icc a (Real.pi / 2) ∧ phase a (inverse a w) = cosineQuadratic a w := by
    rw [inverse, ite_eq_right hs.not_ge]
    exact ⟨hR.mapsTo_invFunOn (hqR hw), hR.rightInvOn_invFunOn (hqR hw)⟩
  have hU : saddle a < upperEndpoint a := lt_add_of_pos_right _ (Real.sqrt_pos.mpr
    (by linarith [hn (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2]))
  have hS : 0 ≤ saddle a := Real.sqrt_nonneg _
  have h0 : inverse a 0 = 0 := by
    rw [inverse, ite_eq_left hS]
    have h : 1 + saddle a * 0 - (0 : ℝ) ^ 2 / 2 = phase a 0 := by simp [phase]
    rw [h]
    exact hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr ha.1)
  have hS' : inverse a (saddle a) = a := by
    change (if saddle a ≤ saddle a then Function.invFunOn (phase a) (Icc 0 a)
      (cosineQuadratic a (saddle a)) else _) = _
    rw [ite_eq_left le_rfl, hqS]
    exact hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr ha.1)
  have hU' : inverse a (upperEndpoint a) = Real.pi / 2 := by
    change (if upperEndpoint a ≤ saddle a then _ else
      Function.invFunOn (phase a) (Icc a (Real.pi / 2)) (cosineQuadratic a (upperEndpoint a))) = _
    rw [ite_eq_right hU.not_ge, hqU]
    exact hn.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr ha.2.le)
  refine ⟨?_, h0, hS', hU', ?_⟩
  · intro x hx y hy hxy
    by_cases hys : y ≤ saddle a
    · have hxL := hleft ⟨hx.1, hxy.le.trans hys⟩
      have hyL := hleft ⟨hy.1, hys⟩
      apply (hm.lt_iff_lt hxL.1 hyL.1).mp
      rw [hxL.2, hyL.2]
      have h := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hxy.trans_le hys))
      dsimp [cosineQuadratic]
      nlinarith
    · have hyR := hright ⟨le_of_not_ge hys, hy.2⟩ (lt_of_not_ge hys)
      by_cases hxs : x ≤ saddle a
      · have hxL := hleft ⟨hx.1, hxs⟩
        have hya : a < inverse a y := by
          apply (hn.lt_iff_gt hyR.1 (left_mem_Icc.mpr ha.2.le)).mp
          rw [hyR.2, ← hqS]
          have h := sq_pos_of_ne_zero (sub_ne_zero.mpr (lt_of_not_ge hys).ne')
          dsimp [cosineQuadratic]
          nlinarith
        exact hxL.1.2.trans_lt hya
      · have hxR := hright ⟨le_of_not_ge hxs, hx.2⟩ (lt_of_not_ge hxs)
        apply (hn.lt_iff_gt hyR.1 hxR.1).mp
        rw [hyR.2, hxR.2]
        have h := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (lt_of_not_ge hxs))
        dsimp [cosineQuadratic]
        nlinarith
  · intro w hw
    rcases le_or_gt w (saddle a) with hs | hs
    · exact (hleft ⟨hw.1, hs⟩).2
    · exact (hright ⟨hs.le, hw.2⟩ hs).2

/-- The transformed saddle lies below the upper endpoint. -/
private theorem saddle_lt_upperEndpoint {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    saddle a < upperEndpoint a := by
  have hn := (phase_mono_anti ha).2
  exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr
    (by linarith [hn (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2]))

/-- The phase at the saddle is at least one. -/
private theorem phase_saddle_ge_one {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    1 ≤ phase a a := by
  have hm := (phase_mono_anti ha).1.monotoneOn
    (left_mem_Icc.mpr ha.1) (right_mem_Icc.mpr ha.1) ha.1
  simpa only [phase_def a 0, Real.cos_zero, zero_mul, add_zero] using hm

/-- A real analytic continuation of the inverse across its quadratic saddle. -/
private theorem exists_inverse_analytic {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G (saddle a) ∧ G (saddle a) = a ∧
      HasDerivAt G (1 / Real.sqrt (Real.cos a)) (saddle a) ∧
      ∀ᶠ w in 𝓝 (saddle a), phase a (G w) = cosineQuadratic a w := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ha.1, ha.2⟩
  have hp : AnalyticAt ℝ (phase a) a := by
    unfold phase
    exact Real.analyticAt_cos.add (analyticAt_id.mul analyticAt_const)
  have hp' : deriv (phase a) a = 0 := by rw [phase_deriv, neg_add_cancel]
  have hp'' : iteratedDeriv 2 (phase a) a ≠ 0 := by
    rw [phase_second_deriv]
    exact neg_ne_zero.mpr hcos.ne'
  obtain ⟨g, hg, hg0, hgd, hgp⟩ := Real.exists_analytic_quadratic_inverse hp hp' hp''
  let c := Real.sqrt (Real.cos a)
  have hc : 0 < c := Real.sqrt_pos.mpr hcos
  let L : ℝ → ℝ := fun w => (w - saddle a) / c
  have hL : AnalyticAt ℝ L (saddle a) := by dsimp [L]; fun_prop
  have hL0 : L (saddle a) = 0 := by simp [L]
  have hLd : HasDerivAt L (1 / c) (saddle a) :=
    (((hasDerivAt_id _).sub_const _).div_const _)
  have hLt : Tendsto L (𝓝 (saddle a)) (𝓝 0) := hL0 ▸ hL.continuousAt.tendsto
  refine ⟨g ∘ L, hg.comp_of_eq hL hL0, by simpa only [Function.comp_apply, hL0] using hg0,
    ?_, ?_⟩
  · simpa only [one_mul] using hgd.comp_of_eq (saddle a) hLd hL0.symm
  · filter_upwards [hLt.eventually hgp] with w hw
    rw [phase_second_deriv, show L w = (w - saddle a) / c from rfl, div_pow,
      show c ^ 2 = Real.cos a from Real.sq_sqrt hcos.le] at hw
    rw [Function.comp_apply, cosineQuadratic_eq (phase_saddle_ge_one ha)]
    field_simp [hcos.ne'] at hw
    change phase a (g ((w - saddle a) / c)) = _
    linear_combination hw / 2

/-- Local agreement of inverse coordinates from the phase identity. -/
private theorem eventuallyEq_inverse_of_phase {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    {G : ℝ → ℝ} (hG0 : G (saddle a) = a)
    (hGd : HasDerivAt G (1 / Real.sqrt (Real.cos a)) (saddle a))
    (hGp : ∀ᶠ w in 𝓝 (saddle a), phase a (G w) = cosineQuadratic a w) :
    inverse a =ᶠ[𝓝[Icc 0 (upperEndpoint a)] (saddle a)] G := by
  have ⟨hm, hn⟩ := phase_mono_anti ha
  have hpos : 0 < 1 / Real.sqrt (Real.cos a) := by
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (Real.cos_pos_of_mem_Ioo
      ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ha.1, ha.2⟩))
  have hs : ∀ᶠ w in 𝓝[≠] saddle a, 0 < slope G (saddle a) w :=
    (hasDerivAt_iff_tendsto_slope.mp hGd).eventually (eventually_gt_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hs
  have hgt : Tendsto G (𝓝 (saddle a)) (𝓝 a) := by
    have ht := hGd.continuousAt.tendsto
    rwa [hG0] at ht
  have htop : ∀ᶠ w in 𝓝 (saddle a), G w < Real.pi / 2 :=
    hgt.eventually (eventually_lt_nhds ha.2)
  have hbot : ∀ᶠ w in 𝓝 (saddle a), 0 < a → 0 ≤ G w := by
    by_cases h : 0 < a
    · exact (hgt.eventually (eventually_gt_nhds h)).mono fun _ hw _ => hw.le
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hrestrict := nhdsWithin_le_nhds (s := Icc 0 (upperEndpoint a)) (a := saddle a)
  filter_upwards [hs.filter_mono hrestrict, hGp.filter_mono hrestrict,
    htop.filter_mono hrestrict, hbot.filter_mono hrestrict,
    self_mem_nhdsWithin (a := saddle a) (s := Icc 0 (upperEndpoint a))]
    with w hwSlope hwPhase hwTop hwBot hwInt
  rcases lt_trichotomy w (saddle a) with hwL | rfl | hwR
  · have hga : G w < a := by
      rw [← hG0]
      exact (slope_pos_iff_gt hwL).mp (hwSlope (by simpa using hwL.ne))
    have ha' : 0 < a := by
      by_contra! h
      have ha0 : a = 0 := le_antisymm h ha.1
      have hz : saddle a = 0 := by simp [ha0, saddle, phase]
      exact (not_lt_of_ge hwInt.1) (hz ▸ hwL)
    rw [inverse, ite_eq_left hwL.le]
    change Function.invFunOn (phase a) (Icc 0 a) (cosineQuadratic a w) = G w
    rw [← hwPhase]
    exact hm.injOn.leftInvOn_invFunOn ⟨hwBot ha', hga.le⟩
  · exact (inverse_spec ha).2.2.1.trans hG0.symm
  · have hga : a < G w := by
      rw [← hG0]
      exact (slope_pos_iff_of_le hwR.le).mp (hwSlope (by simpa using hwR.ne'))
    rw [inverse, ite_eq_right hwR.not_ge]
    change Function.invFunOn (phase a) (Icc a (Real.pi / 2)) (cosineQuadratic a w) = G w
    rw [← hwPhase]
    exact hn.injOn.leftInvOn_invFunOn ⟨hga.le, hwTop.le⟩

/-- Local agreement of the inverse Jacobians. -/
private theorem eventuallyEq_inverse_jacobian {a w₀ : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    {G : ℝ → ℝ} (hG : AnalyticAt ℝ G w₀)
    (he : inverse a =ᶠ[𝓝[Icc 0 (upperEndpoint a)] w₀] G) :
    derivWithin (inverse a) (Icc 0 (upperEndpoint a)) =ᶠ[𝓝[Icc 0 (upperEndpoint a)] w₀]
      deriv G := by
  let S := Icc 0 (upperEndpoint a)
  have hU := (Real.sqrt_nonneg (2 * (phase a a - 1))).trans_lt (saddle_lt_upperEndpoint ha)
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hU
  have he' : ∀ᶠ w in 𝓝[S] w₀, inverse a =ᶠ[𝓝[S] w] G :=
    eventually_eventually_nhdsWithin.mpr he
  have hd : ∀ᶠ w in 𝓝[S] w₀, DifferentiableAt ℝ G w :=
    (hG.eventually_analyticAt.mono fun _ hw => hw.differentiableAt).filter_mono nhdsWithin_le_nhds
  filter_upwards [he', hd, self_mem_nhdsWithin (s := S) (a := w₀)] with w hw hwd hwS
  exact (hw.derivWithin_eq_of_mem hwS).trans
    (hwd.hasDerivAt.hasDerivWithinAt.derivWithin (hu _ hwS))

/-- Local agreement of functions implies equality of the expansion coefficient. -/
private theorem coefficient_eq_of_eventuallyEq {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    {G : ℝ → ℝ} (hG : AnalyticAt ℝ G (saddle a))
    (he : derivWithin (inverse a) (Icc 0 (upperEndpoint a))
      =ᶠ[𝓝[Icc 0 (upperEndpoint a)] (saddle a)] deriv G) (s : ℕ) :
    coefficient s a = iteratedDeriv s (deriv G) (saddle a) / s.factorial := by
  have hU := saddle_lt_upperEndpoint ha
  have hS : 0 ≤ saddle a := Real.sqrt_nonneg _
  have hx : saddle a ∈ Icc 0 (upperEndpoint a) := ⟨hS, hU.le⟩
  rw [coefficient_def, he.iteratedDerivWithin_eq (he.eq_of_nhdsWithin hx),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hS.trans_lt hU)) hG.deriv.contDiffAt hx]

/-- The inverse Jacobian has a convergent Taylor germ, including at the
coalesced saddle. Olver, Chapter 9, §10, pp. 346–351. -/
theorem hasSum_inverse_jacobian {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Icc 0 (upperEndpoint a), |w - saddle a| < ε →
      HasSum (fun s : ℕ => coefficient s a * (w - saddle a) ^ s)
        (derivWithin (inverse a) (Icc 0 (upperEndpoint a)) w) := by
  obtain ⟨G, hG, hG0, hGd, hGp⟩ := exists_inverse_analytic ha
  have hi := eventuallyEq_inverse_of_phase ha hG0 hGd hGp
  have he := eventuallyEq_inverse_jacobian ha hG hi
  obtain ⟨r, hr⟩ := hG.deriv.hasFPowerSeriesAt
  have hball : ∀ᶠ w in 𝓝 (saddle a), w ∈ Metric.eball (saddle a) r :=
    Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr.r_pos)
  have hwithin : ∀ᶠ w in 𝓝 (saddle a), w ∈ Icc 0 (upperEndpoint a) →
      derivWithin (inverse a) (Icc 0 (upperEndpoint a)) w = deriv G w :=
    eventually_nhdsWithin_iff.mp he
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hball.and hwithin)
  refine ⟨ε, hε, fun w hw hdist => ?_⟩
  obtain ⟨hwball, hwe⟩ := hnear w (by simpa only [Metric.mem_ball, Real.dist_eq] using hdist)
  rw [hwe hw]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    coefficient_eq_of_eventuallyEq ha hG he] using
    hr.hasSum_sub hwball

/-- Analyticity of real iterated derivatives. -/
private theorem analyticAt_iteratedDeriv_real {f : ℝ → ℝ} {x : ℝ}
    (h : AnalyticAt ℝ f x) (n : ℕ) : AnalyticAt ℝ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- Derivative of a real iterated derivative. -/
private theorem hasDerivAt_iteratedDeriv_real {f : ℝ → ℝ} {x : ℝ}
    (h : AnalyticAt ℝ f x) (n : ℕ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  simpa only [iteratedDeriv_succ] using
    (analyticAt_iteratedDeriv_real h n).differentiableAt.hasDerivAt

/-- At a critical value, only the first three inner derivatives enter the
fourth derivative of the composition. -/
private theorem iteratedDeriv_comp_four_of_critical {f g : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f (g x)) (hg : AnalyticAt ℝ g x) (hcrit : deriv f (g x) = 0) :
    iteratedDeriv 4 (f ∘ g) x =
      iteratedDeriv 4 f (g x) * deriv g x ^ 4 +
      6 * iteratedDeriv 3 f (g x) * deriv g x ^ 2 * iteratedDeriv 2 g x +
      iteratedDeriv 2 f (g x) * (3 * iteratedDeriv 2 g x ^ 2 +
        4 * deriv g x * iteratedDeriv 3 g x) := by
  have he : iteratedDeriv 3 (f ∘ g) =ᶠ[𝓝 x] fun z =>
      iteratedDeriv 3 f (g z) * deriv g z ^ 3 +
      3 * iteratedDeriv 2 f (g z) * iteratedDeriv 2 g z * deriv g z +
      deriv f (g z) * iteratedDeriv 3 g z := by
    filter_upwards [hg.eventually_analyticAt,
      hg.continuousAt.tendsto.eventually hf.eventually_analyticAt] with z hgz hfz
    exact iteratedDeriv_comp_three hfz.contDiffAt hgz.contDiffAt
  have hg₁ := hg.differentiableAt.hasDerivAt
  have hg₂ : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_real hg 1
  have hf₁ : HasDerivAt (deriv f) (iteratedDeriv 2 f (g x)) (g x) := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_real hf 1
  have hA := ((hasDerivAt_iteratedDeriv_real hf 3).comp x hg₁).mul (hg₂.pow 3)
  have hB := (((hasDerivAt_iteratedDeriv_real hf 2).comp x hg₁).const_mul 3
    |>.mul (hasDerivAt_iteratedDeriv_real hg 2)).mul hg₂
  have hC := (hf₁.comp x hg₁).mul (hasDerivAt_iteratedDeriv_real hg 3)
  have hd := (hA.add hB).add hC
  change HasDerivAt (fun z => iteratedDeriv 3 f (g z) * deriv g z ^ 3 +
    3 * iteratedDeriv 2 f (g z) * iteratedDeriv 2 g z * deriv g z +
    deriv f (g z) * iteratedDeriv 3 g z) _ x at hd
  rw [show iteratedDeriv 4 (f ∘ g) = deriv (iteratedDeriv 3 (f ∘ g)) from iteratedDeriv_succ,
    he.deriv_eq, hd.deriv]
  norm_num [Function.comp_apply, hcrit, Pi.mul_apply, Pi.pow_apply]
  ring

/-- Third derivative of the cosine phase. -/
private theorem phase_third_deriv (a θ : ℝ) :
    iteratedDeriv 3 (phase a) θ = Real.sin θ := by
  rw [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ, funext (phase_second_deriv a)]
  change deriv (-Real.cos) θ = _
  simpa only [neg_neg] using (Real.hasDerivAt_cos θ).neg.deriv

/-- Fourth derivative of the cosine phase. -/
private theorem phase_fourth_deriv (a θ : ℝ) :
    iteratedDeriv 4 (phase a) θ = Real.cos θ := by
  rw [show (4 : ℕ) = 3 + 1 by decide, iteratedDeriv_succ, funext (phase_third_deriv a)]
  exact (Real.hasDerivAt_sin θ).deriv

/-- Derivative of the comparison quadratic. -/
private theorem cosineQuadratic_deriv (a w : ℝ) :
    deriv (cosineQuadratic a) w = saddle a - w := by
  have h := ((hasDerivAt_id w).const_mul (saddle a)).const_add (1 : ℝ) |>.sub
    (((hasDerivAt_id w).pow 2).div_const 2)
  change HasDerivAt (cosineQuadratic a) _ w at h
  rw [h.deriv]
  simp only [id_eq]
  ring

/-- The third derivative of the comparison quadratic vanishes. -/
private theorem cosineQuadratic_third_deriv (a : ℝ) :
    iteratedDeriv 3 (cosineQuadratic a) = fun _ => 0 := by
  have h2 (w : ℝ) : iteratedDeriv 2 (cosineQuadratic a) w = -1 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
      funext (cosineQuadratic_deriv a)]
    exact ((hasDerivAt_id w).const_sub (saddle a)).deriv
  rw [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ, funext h2, deriv_const']

/-- Derivatives of the inverse cosine chart. -/
private theorem cosineInverse_derivatives {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    {G : ℝ → ℝ} (hG : AnalyticAt ℝ G (saddle a)) (hG0 : G (saddle a) = a)
    (hGd : HasDerivAt G (1 / Real.sqrt (Real.cos a)) (saddle a))
    (hGp : ∀ᶠ w in 𝓝 (saddle a), phase a (G w) = cosineQuadratic a w) :
    iteratedDeriv 2 G (saddle a) = Real.sin a / (3 * Real.cos a ^ 2) ∧
    iteratedDeriv 3 G (saddle a) =
      (5 - 2 * Real.cos a ^ 2) / (12 * Real.sqrt (Real.cos a) ^ 7) := by
  let c := Real.sqrt (Real.cos a)
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ha.1, ha.2⟩
  have hc : 0 < c := Real.sqrt_pos.mpr hcos
  have hc2 : c ^ 2 = Real.cos a := Real.sq_sqrt hcos.le
  have hp : AnalyticAt ℝ (phase a) (G (saddle a)) := by
    unfold phase
    exact Real.analyticAt_cos.add (analyticAt_id.mul analyticAt_const)
  have hcrit : deriv (phase a) (G (saddle a)) = 0 := by rw [hG0, phase_deriv, neg_add_cancel]
  have he : phase a ∘ G =ᶠ[𝓝 (saddle a)] cosineQuadratic a := hGp
  have h3 := iteratedDeriv_comp_three hp.contDiffAt hG.contDiffAt
  rw [he.iteratedDeriv_eq 3, cosineQuadratic_third_deriv, hcrit, zero_mul, add_zero,
    hG0, phase_third_deriv, phase_second_deriv, hGd.deriv, ← hc2, Real.sqrt_sq hc.le] at h3
  change (0 : ℝ) = Real.sin a * (1 / c) ^ 3 +
    3 * -(c ^ 2) * iteratedDeriv 2 G (saddle a) * (1 / c) at h3
  have hE : iteratedDeriv 2 G (saddle a) = Real.sin a / (3 * c ^ 4) := by
    field_simp [hc.ne'] at h3 ⊢
    linear_combination h3
  have h4 := iteratedDeriv_comp_four_of_critical hp hG hcrit
  have hq4 : iteratedDeriv 4 (cosineQuadratic a) (saddle a) = 0 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, iteratedDeriv_succ, cosineQuadratic_third_deriv,
      deriv_const]
  rw [he.iteratedDeriv_eq 4, hq4, hG0, phase_fourth_deriv, phase_third_deriv,
    phase_second_deriv, hGd.deriv, hE, ← hc2, Real.sqrt_sq hc.le] at h4
  change (0 : ℝ) = c ^ 2 * (1 / c) ^ 4 + 6 * Real.sin a * (1 / c) ^ 2 *
    (Real.sin a / (3 * c ^ 4)) + -(c ^ 2) *
      (3 * (Real.sin a / (3 * c ^ 4)) ^ 2 + 4 * (1 / c) * iteratedDeriv 3 G (saddle a)) at h4
  refine ⟨by rw [hE, ← hc2]; ring, ?_⟩
  change _ = (5 - 2 * Real.cos a ^ 2) / (12 * c ^ 7)
  have htrig := Real.sin_sq_add_cos_sq a
  rw [← hc2] at htrig ⊢
  field_simp [hc.ne'] at h4 ⊢
  linear_combination h4 + 5 * htrig

/-- The first three coefficients of the exact inverse Jacobian.
Olver, Chapter 9, §10, pp. 346–351. -/
theorem first_coefficients {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    coefficient 0 a = (Real.cos a) ^ (-1 / 2 : ℝ) ∧
      coefficient 1 a = Real.sin a / (3 * Real.cos a ^ 2) ∧
      coefficient 2 a = (5 - 2 * Real.cos a ^ 2) /
        (24 * Real.cos a ^ (7 / 2 : ℝ)) := by
  obtain ⟨G, hG, hG0, hGd, hGp⟩ := exists_inverse_analytic ha
  have hi := eventuallyEq_inverse_of_phase ha hG0 hGd hGp
  have hcoeff := coefficient_eq_of_eventuallyEq ha hG (eventuallyEq_inverse_jacobian ha hG hi)
  have ⟨h2, h3⟩ := cosineInverse_derivatives ha hG hG0 hGd hGp
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ha.1, ha.2⟩
  have hrpow : Real.cos a ^ (7 / 2 : ℝ) = Real.sqrt (Real.cos a) ^ 7 := by
    rw [show (7 / 2 : ℝ) = (1 / 2 : ℝ) * (7 : ℕ) by norm_num,
      Real.rpow_mul_natCast hc.le, ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0, iteratedDeriv_zero, hGd.deriv, Real.sqrt_eq_rpow, Nat.factorial_zero,
      Nat.cast_one, div_one,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hc.le, one_div]
  · rw [hcoeff 1, ← iteratedDeriv_succ', h2]
    norm_num
  · rw [hcoeff 2, ← iteratedDeriv_succ', h3, hrpow]
    norm_num
    ring

/-- The moments are the canonical Bleistein moments after Gaussian scaling.
Olver, Chapter 9, §10, pp. 346–351. -/
theorem moment_eq_bleisteinF (s : ℕ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    moment s a x = Real.exp (-x * saddle a ^ 2 / 2) *
      x ^ (-((s : ℝ) + 1) / 2) * bleisteinF 1 s (saddle a * Real.sqrt x) := by
  let φ (j : ℕ) : ℝ := if j = s then 1 else 0
  have hs : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hsum (w : ℝ) :
      ∑ j ∈ Finset.range (s + 1), (w - saddle a) ^ j • φ j = (w - saddle a) ^ s := by
    simp [φ, smul_eq_mul, mul_ite, Finset.sum_ite_eq', hs]
  have hrem (w : ℝ) (_hw : 0 < w) :
      ‖(w - saddle a) ^ s - ∑ j ∈ Finset.range (s + 1), (w - saddle a) ^ j • φ j‖ ≤
        0 * |w - saddle a| ^ (s + 1) := by
    rw [hsum, sub_self, norm_zero, zero_mul]
  have hm : Continuous (fun w : ℝ => (w - saddle a) ^ s) := by fun_prop
  have h := TauCeti.norm_bleistein_remainder_le (lam := 1) one_pos hx
    hm.aestronglyMeasurable hrem
  have hF : TauCeti.bleisteinF 1 s (saddle a * Real.sqrt x) =
      bleisteinF 1 s (saddle a * Real.sqrt x) := by
    simp only [TauCeti.bleisteinF_def, bleisteinF_def, neg_div]
  simp only [zero_mul, mul_zero, norm_le_zero_iff, sub_eq_zero, sub_self, Real.rpow_zero,
    mul_one, smul_eq_mul, φ, mul_ite, Finset.sum_ite_eq', hs, hF] at h
  simp only [neg_mul, ite_true] at h
  have hexp : -(1 : ℝ) / 2 + -(s : ℝ) / 2 = -((s : ℝ) + 1) / 2 := by ring
  have hscale : x ^ (-(1 : ℝ) / 2) * x ^ (-(s : ℝ) / 2) = x ^ (-((s : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hx, hexp]
  rw [moment_def]
  have hphase (w : ℝ) : -x * (w - saddle a) ^ 2 / 2 =
      -x * saddle a ^ 2 / 2 + -(x * (w ^ 2 / 2 - saddle a * w)) := by ring
  simp_rw [hphase, Real.exp_add, mul_assoc]
  rw [integral_const_mul, h, ← hscale]
  ring

section Uniform

/-- Divide by the square of the argument using half the second derivative at zero. -/
private def quadraticQuotient (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then iteratedDeriv 2 f 0 / 2 else f x / x ^ 2

/-- Analytic extension of a quadratic quotient at a double zero. -/
private theorem analyticAt_quadraticQuotient {f : ℝ → ℝ}
    (h : ∀ x, AnalyticAt ℝ f x) (h0 : f 0 = 0) (hd : deriv f 0 = 0) (x : ℝ) :
    AnalyticAt ℝ (quadraticQuotient f) x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨H, hH, hH0, he⟩ := (h 0).exists_quadratic_factor_of_deriv_eq_zero hd
    apply hH.congr
    filter_upwards [he] with y hy
    by_cases hzero : y = 0
    · simpa only [quadraticQuotient, hzero, ite_true] using hH0
    · rw [quadraticQuotient, ite_eq_right hzero, eq_comm, div_eq_iff (pow_ne_zero _ hzero)]
      rw [h0, sub_zero, mul_comm] at hy
      exact hy
  · have hq : AnalyticAt ℝ (fun y => f y / y ^ 2) x :=
      (h x).div (analyticAt_id.pow 2) (pow_ne_zero _ hx)
    apply hq.congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [quadraticQuotient, ite_eq_right hy]

/-- Quadratic quotient of one minus cosine. -/
private def cosineDefect : ℝ → ℝ := quadraticQuotient (fun x => 1 - Real.cos x)

/-- Quadratic quotient of the argument minus its sine. -/
private def sineDefect : ℝ → ℝ := quadraticQuotient (fun x => x - Real.sin x)

/-- Real analyticity of the cosine quotient. -/
private theorem analyticAt_cosineDefect (x : ℝ) : AnalyticAt ℝ cosineDefect x := by
  refine analyticAt_quadraticQuotient (fun _ => analyticAt_const.sub Real.analyticAt_cos)
    (by simp) ?_ x
  exact ((Real.hasDerivAt_cos 0).const_sub 1).deriv.trans (by simp)

/-- Real analyticity of the sine quotient. -/
private theorem analyticAt_sineDefect (x : ℝ) : AnalyticAt ℝ sineDefect x := by
  refine analyticAt_quadraticQuotient (fun _ => analyticAt_id.sub Real.analyticAt_sin)
    (by simp) ?_ x
  exact ((hasDerivAt_id 0).sub (Real.hasDerivAt_sin 0)).deriv.trans (by simp)

/-- The cosine quotient equals one half at the origin. -/
private theorem cosineDefect_zero : cosineDefect 0 = 1 / 2 := by
  have hd : deriv (fun x : ℝ => 1 - Real.cos x) = Real.sin := by
    funext x
    simpa only [neg_neg] using ((Real.hasDerivAt_cos x).const_sub 1).deriv
  simp only [cosineDefect, quadraticQuotient, ite_true]
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hd,
    (Real.hasDerivAt_sin 0).deriv, Real.cos_zero]

/-- The sine quotient vanishes at the origin. -/
private theorem sineDefect_zero : sineDefect 0 = 0 := by
  have hd : deriv (fun x : ℝ => x - Real.sin x) = fun x => 1 - Real.cos x := by
    funext x
    exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).deriv
  simp only [sineDefect, quadraticQuotient, ite_true]
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hd,
    ((Real.hasDerivAt_cos 0).const_sub 1).deriv]
  simp

/-- The factor left after dividing the cosine-phase defect at its saddle by
the square of the displacement. -/
private def phaseQuadraticFactor (p : ℝ × ℝ) : ℝ :=
  Real.cos p.1 * cosineDefect (p.2 - p.1) - Real.sin p.1 * sineDefect (p.2 - p.1)

/-- Analyticity of the quadratic factor of the phase difference. -/
private theorem analyticAt_phaseQuadraticFactor (p : ℝ × ℝ) :
    AnalyticAt ℝ phaseQuadraticFactor p := by
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p
  have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p
  have hd := h₂.sub h₁
  exact ((Real.analyticAt_cos.comp h₁).mul ((analyticAt_cosineDefect _).comp hd)).sub
    ((Real.analyticAt_sin.comp h₁).mul ((analyticAt_sineDefect _).comp hd))

/-- Extract the squared distance to the saddle from the phase difference. -/
private theorem phase_sub_eq_mul_factor (a t : ℝ) :
    phase a a - phase a t = (t - a) ^ 2 * phaseQuadraticFactor (a, t) := by
  by_cases h : t = a
  · simp [h]
  have hcos : Real.cos t =
      Real.cos a * Real.cos (t - a) - Real.sin a * Real.sin (t - a) := by
    rw [← Real.cos_add, add_sub_cancel]
  have hd : t - a ≠ 0 := sub_ne_zero.mpr h
  simp only [phase, phaseQuadraticFactor, cosineDefect, sineDefect, quadraticQuotient,
    ite_eq_right hd, hcos]
  field_simp [hd]
  ring_nf

/-- Positivity of the quadratic factor on the admissible region. -/
private theorem phaseQuadraticFactor_pos {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) : 0 < phaseQuadraticFactor (a, t) := by
  rcases lt_trichotomy t a with h | rfl | h
  · have hm := (phase_mono_anti ha).1 ⟨ht.1, h.le⟩ ⟨ha.1, le_rfl⟩ h
    exact pos_of_mul_pos_right
      (by rw [← phase_sub_eq_mul_factor]; exact sub_pos.mpr hm) (sq_nonneg _)
  · have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
      ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ha.1, ha.2⟩
    simpa only [phaseQuadraticFactor, sub_self, cosineDefect_zero, sineDefect_zero,
      mul_zero, sub_zero, ← div_eq_mul_inv, one_div, mul_one] using half_pos hc
  · have hn := (phase_mono_anti ha).2 ⟨le_rfl, ha.2.le⟩ ⟨h.le, ht.2⟩ h
    exact pos_of_mul_pos_right
      (by rw [← phase_sub_eq_mul_factor]; exact sub_pos.mpr hn) (sq_nonneg _)

/-- Analyticity of the square root at positive arguments. -/
private theorem analyticAt_sqrt_positive {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ Real.sqrt x := by
  let L : ℝ → ℝ := fun y => y / x
  have hL : AnalyticAt ℝ L x := analyticAt_id.div_const
  have hLx : L x = 1 := div_self hx.ne'
  have hL' : Tendsto L (𝓝 x) (𝓝 1) := by
    simpa only [hLx] using hL.continuousAt.tendsto
  let T := TauCeti.sqrtNearOne ℝ
  have hT : AnalyticAt ℝ T 1 := TauCeti.analyticAt_sqrtNearOne
  have hT1 : T 1 = 1 := TauCeti.sqrtNearOne_one
  have hP : AnalyticAt ℝ (T ∘ L) x := hT.comp_of_eq hL hLx
  have htend : Tendsto (T ∘ L) (𝓝 x) (𝓝 1) := by
    simpa only [Function.comp_apply, hLx, hT1] using hP.continuousAt.tendsto
  have hpos : ∀ᶠ y in 𝓝 x, 0 < T (L y) := htend.eventually (eventually_gt_nhds zero_lt_one)
  have he := hL'.eventually (TauCeti.eventually_mul_self_sqrtNearOne (A := ℝ))
  apply (hP.mul (analyticAt_const (v := Real.sqrt x))).congr
  filter_upwards [hpos, he] with y hy hy'
  have hs : (T (L y) * Real.sqrt x) ^ 2 = y := by
    rw [mul_pow, pow_two (T (L y)), show T (L y) * T (L y) = L y from hy',
      Real.sq_sqrt hx.le, show L y = y / x from rfl, div_mul_cancel₀ _ hx.ne']
  change T (L y) * Real.sqrt x = Real.sqrt y
  rw [← Real.sqrt_sq (mul_nonneg hy.le (Real.sqrt_nonneg _)), hs]

/-- Signed square-root coordinate centered at the stationary point. -/
private def centeredChart (p : ℝ × ℝ) : ℝ :=
  (p.2 - p.1) * Real.sqrt (2 * phaseQuadraticFactor p)

/-- Joint analyticity of the centered coordinate. -/
private theorem analyticAt_centeredChart {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) : AnalyticAt ℝ centeredChart (a, t) := by
  have harg : AnalyticAt ℝ (fun p => 2 * phaseQuadraticFactor p) (a, t) :=
    analyticAt_const.mul (analyticAt_phaseQuadraticFactor (a, t))
  have hpos := mul_pos (by norm_num : (0 : ℝ) < 2) (phaseQuadraticFactor_pos ha ht)
  have hs : AnalyticAt ℝ (fun p => Real.sqrt (2 * phaseQuadraticFactor p)) (a, t) :=
    (analyticAt_sqrt_positive (x := 2 * phaseQuadraticFactor (a, t)) hpos).comp_of_eq harg rfl
  have hd : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2 - p.1) (a, t) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (a, t)
  exact hd.mul hs

/-- Square of the centered coordinate as twice the phase drop. -/
private theorem centeredChart_sq {a t : ℝ} (h : 0 ≤ phaseQuadraticFactor (a, t)) :
    centeredChart (a, t) ^ 2 = 2 * (phase a a - phase a t) := by
  rw [centeredChart, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) h),
    phase_sub_eq_mul_factor]
  ring

/-- Partial derivative in the second coordinate. -/
private def secondPartial (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- Analyticity of the second-coordinate partial derivative. -/
private theorem analyticAt_secondPartial {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : AnalyticAt ℝ f p) : AnalyticAt ℝ (secondPartial f) p :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp h.fderiv

/-- Analyticity after fixing the first coordinate. -/
private theorem analyticAt_slice {f : ℝ × ℝ → ℝ} {a t : ℝ}
    (h : AnalyticAt ℝ f (a, t)) : AnalyticAt ℝ (fun u => f (a, u)) t :=
  h.comp (analyticAt_const.prod analyticAt_id)

/-- Derivative of the slice with the first coordinate fixed. -/
private theorem hasDerivAt_slice {f : ℝ × ℝ → ℝ} {a t : ℝ}
    (h : DifferentiableAt ℝ f (a, t)) :
    HasDerivAt (fun u => f (a, u)) (secondPartial f (a, t)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))

/-- Partial derivative of the centered coordinate at the saddle. -/
private theorem secondPartial_centeredChart_self {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    secondPartial centeredChart (a, a) = Real.sqrt (2 * phaseQuadraticFactor (a, a)) := by
  have hp := phaseQuadraticFactor_pos ha ⟨ha.1, ha.2.le⟩
  have hA := analyticAt_phaseQuadraticFactor (a, a)
  have harg : AnalyticAt ℝ (fun t => 2 * phaseQuadraticFactor (a, t)) a :=
    analyticAt_const.mul (analyticAt_slice hA)
  have hc : DifferentiableAt ℝ (fun t => Real.sqrt (2 * phaseQuadraticFactor (a, t))) a :=
    ((analyticAt_sqrt_positive (x := 2 * phaseQuadraticFactor (a, a))
      (mul_pos (by norm_num) hp)).comp_of_eq harg rfl).differentiableAt
  have hder := (((hasDerivAt_id a).sub_const a).mul hc.hasDerivAt).deriv
  simp only [id_eq, sub_self, zero_mul, one_mul, add_zero] at hder
  exact (hasDerivAt_slice
    (analyticAt_centeredChart ha ⟨ha.1, ha.2.le⟩).differentiableAt).deriv.symm.trans hder

/-- Differentiate the square identity of the centered coordinate. -/
private theorem centeredChart_mul_secondPartial {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) :
    centeredChart (a, t) * secondPartial centeredChart (a, t) = Real.sin t - Real.sin a := by
  have hA := analyticAt_slice (analyticAt_phaseQuadraticFactor (a, t))
  have hpos : ∀ᶠ u in 𝓝 t, 0 < phaseQuadraticFactor (a, u) :=
    hA.continuousAt.tendsto.eventually (eventually_gt_nhds (phaseQuadraticFactor_pos ha ht))
  have he : (fun u => centeredChart (a, u) ^ 2) =ᶠ[𝓝 t] fun u => 2 * (phase a a - phase a u) :=
    hpos.mono fun _ hu => centeredChart_sq hu.le
  have hD := (hasDerivAt_slice (analyticAt_centeredChart ha ht).differentiableAt).pow 2
  have hpa : AnalyticAt ℝ (phase a) t :=
    Real.analyticAt_cos.add (analyticAt_id.mul analyticAt_const)
  have hP := hpa.differentiableAt.hasDerivAt
  rw [phase_deriv] at hP
  have hP2 := ((hP.const_sub (phase a a)).const_mul 2).deriv
  have h := hD.deriv.symm.trans (he.deriv_eq.trans hP2)
  norm_num at h
  linear_combination h / 2

/-- Positivity of the partial derivative of the centered coordinate. -/
private theorem secondPartial_centeredChart_pos {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) : 0 < secondPartial centeredChart (a, t) := by
  have hq := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2)
    (phaseQuadraticFactor_pos ha ht))
  have h₁ : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ha.1, ha.2.le⟩
  have h₂ : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1, ht.2⟩
  have he := centeredChart_mul_secondPartial ha ht
  rcases lt_trichotomy t a with h | rfl | h
  · have hC : centeredChart (a, t) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr h) hq
    have hS := Real.strictMonoOn_sin h₂ h₁ h
    by_contra! h
    linarith only [he, hS, mul_nonneg_of_nonpos_of_nonpos hC.le h]
  · rwa [secondPartial_centeredChart_self ha]
  · have hC : 0 < centeredChart (a, t) := mul_pos (sub_pos.mpr h) hq
    have hS := Real.strictMonoOn_sin h₁ h₂ h
    by_contra! h
    linarith only [he, hS, mul_nonpos_of_nonneg_of_nonpos hC.le h]

/-- Quadratic normal coordinate obtained by translating the centered chart. -/
private def forwardChart (a t : ℝ) : ℝ := saddle a + centeredChart (a, t)

/-- Analyticity of the forward coordinate. -/
private theorem analyticAt_forwardChart {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) : AnalyticAt ℝ (forwardChart a) t :=
  analyticAt_const.add (analyticAt_slice (analyticAt_centeredChart ha ht))

/-- Derivative of the forward coordinate in the integration variable. -/
private theorem hasDerivAt_forwardChart {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) :
    HasDerivAt (forwardChart a) (secondPartial centeredChart (a, t)) t :=
  (hasDerivAt_slice (analyticAt_centeredChart ha ht).differentiableAt).const_add _

/-- The inverse coordinate takes values in the original interval. -/
private theorem mapsTo_inverse {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    MapsTo (inverse a) (Icc 0 (upperEndpoint a)) (Icc 0 (Real.pi / 2)) := by
  intro w hw
  have h := inverse_spec ha
  have hu : 0 ≤ upperEndpoint a := (Real.sqrt_nonneg _).trans (saddle_lt_upperEndpoint ha).le
  exact ⟨h.2.1 ▸ h.1.monotoneOn (left_mem_Icc.mpr hu) hw hw.1,
    h.2.2.2.1 ▸ h.1.monotoneOn hw (right_mem_Icc.mpr hu) hw.2⟩

/-- Composition of the forward and inverse coordinates. -/
private theorem forwardChart_inverse {a w : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (hw : w ∈ Icc 0 (upperEndpoint a)) : forwardChart a (inverse a w) = w := by
  have hinv := inverse_spec ha
  have ht := mapsTo_inverse ha hw
  have hc := phaseQuadraticFactor_pos ha ht
  have hS : saddle a ∈ Icc 0 (upperEndpoint a) :=
    ⟨Real.sqrt_nonneg _, (saddle_lt_upperEndpoint ha).le⟩
  have hphase : phase a (inverse a w) = cosineQuadratic a w := hinv.2.2.2.2 w hw
  have hsq : centeredChart (a, inverse a w) ^ 2 = (w - saddle a) ^ 2 := by
    rw [centeredChart_sq hc.le, hphase, cosineQuadratic_eq (phase_saddle_ge_one ha)]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [forwardChart, h]
    ring
  rcases lt_trichotomy w (saddle a) with hL | rfl | hR
  · have hlt : inverse a w < a := by
      simpa only [hinv.2.2.1] using hinv.1 hw hS hL
    have hC : centeredChart (a, inverse a w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (Real.sqrt_nonneg _)
    linarith
  · rw [hinv.2.2.1, forwardChart, centeredChart, sub_self, zero_mul, add_zero]
  · have hlt : a < inverse a w := by
      simpa only [hinv.2.2.1] using hinv.1 hS hw hR
    have hC : 0 ≤ centeredChart (a, inverse a w) :=
      mul_nonneg (sub_nonneg.mpr hlt.le) (Real.sqrt_nonneg _)
    linarith

/-- Continuity of the inverse on the transformed interval. -/
private theorem continuousOn_inverse {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    ContinuousOn (inverse a) (Icc 0 (upperEndpoint a)) := by
  let T := Icc (0 : ℝ) (Real.pi / 2)
  let S := Icc (0 : ℝ) (upperEndpoint a)
  have hc : ContinuousOn (forwardChart a) T := fun t ht =>
    (analyticAt_forwardChart ha ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (forwardChart a) T :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 _) hc fun t ht => by
      have ht' : t ∈ T := interior_subset ht
      rw [(hasDerivAt_forwardChart ha ht').deriv]
      exact secondPartial_centeredChart_pos ha ht'
  have hu : 0 ≤ upperEndpoint a := (Real.sqrt_nonneg _).trans (saddle_lt_upperEndpoint ha).le
  have ha0 : forwardChart a 0 = 0 := by
    simpa only [(inverse_spec ha).2.1] using forwardChart_inverse ha (left_mem_Icc.mpr hu)
  have hau : forwardChart a (Real.pi / 2) = upperEndpoint a := by
    simpa only [(inverse_spec ha).2.2.2.1] using forwardChart_inverse ha (right_mem_Icc.mpr hu)
  have hi : forwardChart a '' T = S := by
    rw [hc.image_Icc_of_monotoneOn Real.pi_div_two_pos.le hm.monotoneOn, ha0, hau]
  have hb : BijOn (forwardChart a) T S :=
    ⟨fun t ht => hi.le (mem_image_of_mem _ ht), hm.injOn, hi.ge⟩
  let e := hb.equiv (forwardChart a)
  have hce : Continuous e := by
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : Continuous e.symm := hce.continuous_symm_of_equiv_compact_to_t2
  have hEq : S.domRestrict (inverse a) = fun w : S => (e.symm w : ℝ) := by
    funext w
    have hfw : forwardChart a (e.symm w : ℝ) = (w : ℝ) :=
      congrArg Subtype.val (e.apply_symm_apply w)
    exact hm.injOn (mapsTo_inverse ha w.2) (e.symm w).2
      ((forwardChart_inverse ha w.2).trans hfw.symm)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (S.domRestrict (inverse a))
  rw [hEq]
  exact continuous_subtype_val.comp he

/-- Local inverse chart for the phase transformation. -/
private theorem exists_local_inverse_chart {a w : ℝ}
    (ha : a ∈ Ico 0 (Real.pi / 2)) (hw : w ∈ Icc 0 (upperEndpoint a)) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G w ∧
      HasDerivAt G (secondPartial centeredChart (a, inverse a w))⁻¹ w ∧
      inverse a =ᶠ[𝓝[Icc 0 (upperEndpoint a)] w] G := by
  let t := inverse a w
  have ht : t ∈ Icc 0 (Real.pi / 2) := mapsTo_inverse ha hw
  have hA := analyticAt_forwardChart ha ht
  have hD := hasDerivAt_forwardChart ha ht
  have hnonzero : deriv (forwardChart a) t ≠ 0 := by
    rw [hD.deriv]
    exact (secondPartial_centeredChart_pos ha ht).ne'
  let G := hA.hasStrictDerivAt.localInverse (forwardChart a) (deriv (forwardChart a) t) t hnonzero
  have htw : forwardChart a t = w := forwardChart_inverse ha hw
  have hlocal := hA.hasStrictDerivAt.eventually_left_inverse hnonzero
  have hT : Tendsto (inverse a) (𝓝[Icc 0 (upperEndpoint a)] w) (𝓝 t) :=
    ((continuousOn_inverse ha) w hw).tendsto
  refine ⟨G, ?_, ?_, ?_⟩
  · simpa only [htw] using hA.analyticAt_localInverse hnonzero
  · simpa only [htw, hD.deriv] using (hA.hasStrictDerivAt.to_localInverse hnonzero).hasDerivAt
  · filter_upwards [hT.eventually hlocal, self_mem_nhdsWithin] with u hu huS
    change G (forwardChart a (inverse a u)) = inverse a u at hu
    rwa [forwardChart_inverse ha huS, eq_comm] at hu

/-- Iterated derivative of the inverse Jacobian in local coordinates. -/
private def inverseJacobianJet : ℕ → (ℝ × ℝ → ℝ)
  | 0 => fun p => (secondPartial centeredChart p)⁻¹
  | n + 1 => fun p => secondPartial (inverseJacobianJet n) p * (secondPartial centeredChart p)⁻¹

/-- Analyticity of the local inverse Jacobian derivatives. -/
private theorem analyticAt_inverseJacobianJet {a t : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) (n : ℕ) : AnalyticAt ℝ (inverseJacobianJet n) (a, t) := by
  have hbase : AnalyticAt ℝ (inverseJacobianJet 0) (a, t) := by
    exact (analyticAt_secondPartial (analyticAt_centeredChart ha ht)).inv
      (secondPartial_centeredChart_pos ha ht).ne'
  induction n with
  | zero => exact hbase
  | succ n ih => exact (analyticAt_secondPartial ih).mul hbase

/-- Derivative of the inverse within the transformed interval. -/
private theorem hasDerivWithinAt_inverse {a w : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2))
    (hw : w ∈ Icc 0 (upperEndpoint a)) :
    HasDerivWithinAt (inverse a) (inverseJacobianJet 0 (a, inverse a w)) (Icc 0 (upperEndpoint a))
      w := by
  obtain ⟨G, _, hd, he⟩ := exists_local_inverse_chart ha hw
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he hw

/-- Smoothness of the inverse Jacobian up to the endpoints. -/
private theorem contDiffOn_inverseJacobian {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) (n : ℕ) :
    ContDiffOn ℝ n (derivWithin (inverse a) (Icc 0 (upperEndpoint a)))
      (Icc 0 (upperEndpoint a)) := by
  intro w hw
  obtain ⟨G, hG, _, he⟩ := exists_local_inverse_chart ha hw
  have he' := eventuallyEq_inverse_jacobian ha hG he
  exact hG.deriv.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem he' hw

/-- Identify derivatives within the interval with the analytic inverse Jacobian derivatives. -/
private theorem iteratedDerivWithin_inverseJacobian {a : ℝ}
    (ha : a ∈ Ico 0 (Real.pi / 2)) (n : ℕ) :
    EqOn (iteratedDerivWithin n (derivWithin (inverse a) (Icc 0 (upperEndpoint a)))
      (Icc 0 (upperEndpoint a))) (fun w => inverseJacobianJet n (a, inverse a w))
      (Icc 0 (upperEndpoint a)) := by
  let S := Icc 0 (upperEndpoint a)
  have h0 := (Real.sqrt_nonneg (2 * (phase a a - 1))).trans_lt (saddle_lt_upperEndpoint ha)
  have hdiff : UniqueDiffOn ℝ S := uniqueDiffOn_Icc h0
  induction n with
  | zero =>
    intro w hw
    rw [iteratedDerivWithin_zero]
    exact (hasDerivWithinAt_inverse ha hw).derivWithin (hdiff w hw)
  | succ n ih =>
    intro w hw
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hw)]
    have hf := (analyticAt_inverseJacobianJet ha (mapsTo_inverse ha hw) n).differentiableAt
    have hc := (hasDerivAt_slice hf).comp_hasDerivWithinAt w (hasDerivWithinAt_inverse ha hw)
    exact hc.derivWithin (hdiff w hw)

/-- Uniform bound on derivatives of the inverse Jacobian. -/
private theorem exists_uniform_inverseJacobianJet_bound {a₀ : ℝ}
    (ha₀ : a₀ ∈ Ico 0 (Real.pi / 2)) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc 0 a₀, ∀ t ∈ Icc 0 (Real.pi / 2),
      |inverseJacobianJet n (a, t)| ≤ C := by
  let K := Icc 0 a₀ ×ˢ Icc 0 (Real.pi / 2)
  have hc : ContinuousOn (inverseJacobianJet n) K := fun ⟨a, t⟩ ht =>
    (analyticAt_inverseJacobianJet ⟨ht.1.1, ht.1.2.trans_lt ha₀.2⟩ ht.2 n
      ).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun a ha t ht => ?_⟩
  have h := hC (a, t) ⟨ha, ht⟩
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self C]

/-- Uniform bound on the expansion coefficients. -/
private theorem uniform_coefficient_bound {a₀ : ℝ} (ha₀ : a₀ ∈ Ico 0 (Real.pi / 2)) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc 0 a₀, |coefficient n a| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_uniform_inverseJacobianJet_bound ha₀ n
  refine ⟨C, hC, fun a ha => ?_⟩
  have ha' : a ∈ Ico 0 (Real.pi / 2) := ⟨ha.1, ha.2.trans_lt ha₀.2⟩
  have hS : saddle a ∈ Icc 0 (upperEndpoint a) :=
    ⟨Real.sqrt_nonneg _, (saddle_lt_upperEndpoint ha').le⟩
  rw [coefficient_def, iteratedDerivWithin_inverseJacobian ha' n hS]
  change |inverseJacobianJet n (a, inverse a (saddle a)) / n.factorial| ≤ C
  rw [(inverse_spec ha').2.2.1, abs_div, Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast n.factorial_pos)).trans
    (h a ha a ⟨ha.1, ha'.2.le⟩)

/-- Taylor polynomial of the inverse Jacobian on the interval joining two points. -/
private theorem taylorWithinEval_inverseJacobian_uIcc {a w : ℝ}
    (ha : a ∈ Ico 0 (Real.pi / 2)) (hw : w ∈ Icc 0 (upperEndpoint a))
    (hne : saddle a ≠ w) (n : ℕ) :
    taylorWithinEval (derivWithin (inverse a) (Icc 0 (upperEndpoint a))) n
      (uIcc (saddle a) w) (saddle a) w =
        ∑ j ∈ Finset.range (n + 1), coefficient j a * (w - saddle a) ^ j := by
  let S := Icc 0 (upperEndpoint a)
  have hS : saddle a ∈ S := ⟨Real.sqrt_nonneg _, (saddle_lt_upperEndpoint ha).le⟩
  have hsub : uIcc (saddle a) w ⊆ S := fun _ hz =>
    ⟨(le_min hS.1 hw.1).trans hz.1, hz.2.trans (max_le hS.2 hw.2)⟩
  have hU : 0 < upperEndpoint a := hS.1.trans_lt (saddle_lt_upperEndpoint ha)
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coefficient_def, smul_eq_mul]
  have he := iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc hne)
    (uniqueDiffOn_Icc hU) (contDiffOn_inverseJacobian ha j) left_mem_uIcc
  simp only [iteratedDerivWithin, he]
  ring

/-- Taylor remainder estimate for the inverse Jacobian. -/
private theorem abs_inverseJacobian_sub_sum {a₀ : ℝ} (ha₀ : a₀ ∈ Ico 0 (Real.pi / 2)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc 0 a₀, ∀ w ∈ Icc 0 (upperEndpoint a),
      |derivWithin (inverse a) (Icc 0 (upperEndpoint a)) w -
        ∑ j ∈ Finset.range N, coefficient j a * (w - saddle a) ^ j| ≤ C * |w - saddle a| ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_inverseJacobianJet_bound ha₀ N
  refine ⟨C, hC, fun a ha w hw => ?_⟩
  have ha' : a ∈ Ico 0 (Real.pi / 2) := ⟨ha.1, ha.2.trans_lt ha₀.2⟩
  have hS : saddle a ∈ Icc 0 (upperEndpoint a) :=
    ⟨Real.sqrt_nonneg _, (saddle_lt_upperEndpoint ha').le⟩
  cases N with
  | zero =>
    have hjet := iteratedDerivWithin_inverseJacobian ha' 0 hw
    rw [iteratedDerivWithin_zero] at hjet
    rw [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, hjet]
    exact hbound a ha (inverse a w) (mapsTo_inverse ha' hw)
  | succ n =>
    by_cases h : saddle a = w
    · subst w
      rw [Finset.sum_eq_single 0]
      · simp [coefficient_def]
      · intro j _ hj
        simp [hj]
      · simp
    · let f := derivWithin (inverse a) (Icc 0 (upperEndpoint a))
      have hsub : uIcc (saddle a) w ⊆ Icc 0 (upperEndpoint a) := fun _ hs =>
        ⟨(le_min hS.1 hw.1).trans hs.1, hs.2.trans (max_le hS.2 hw.2)⟩
      have hf : ContDiffOn ℝ (n + 1) f (Icc 0 (upperEndpoint a)) :=
        contDiffOn_inverseJacobian ha' (n + 1)
      obtain ⟨v, hv, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h (hf.mono hsub)
      have hv' : v ∈ Ioo 0 (upperEndpoint a) :=
        ⟨(le_min hS.1 hw.1).trans_lt hv.1, hv.2.trans_le (max_le hS.2 hw.2)⟩
      have hU : 0 < upperEndpoint a := hS.1.trans_lt (saddle_lt_upperEndpoint ha')
      have hjet : |iteratedDeriv (n + 1) f v| ≤ C := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hU)
          (hf.contDiffAt (Icc_mem_nhds hv'.1 hv'.2)) (Ioo_subset_Icc_self hv'),
          iteratedDerivWithin_inverseJacobian ha' (n + 1) (Ioo_subset_Icc_self hv')]
        exact hbound a ha (inverse a v) (mapsTo_inverse ha' (Ioo_subset_Icc_self hv'))
      rw [taylorWithinEval_inverseJacobian_uIcc ha' hw h] at he
      change |f w - _| ≤ _
      rw [he, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      refine (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) ?_).trans ?_
      · exact_mod_cast (n + 1).factorial_pos
      · exact mul_le_mul_of_nonneg_right hjet (pow_nonneg (abs_nonneg _) _)

/-- Inverse Jacobian extended by zero outside the transformed interval. -/
private def cutoffJacobian (a : ℝ) : ℝ → ℝ :=
  (Ioc 0 (upperEndpoint a)).indicator (derivWithin (inverse a) (Icc 0 (upperEndpoint a)))

/-- Almost everywhere strong measurability of the extended Jacobian. -/
private theorem aestronglyMeasurable_cutoffJacobian {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    AEStronglyMeasurable (cutoffJacobian a) (volume.restrict (Ioi 0)) := by
  apply (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact ((contDiffOn_inverseJacobian ha 0).continuousOn.mono
    Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

/-- Uniform separation of the saddle from the upper endpoint. -/
private theorem exists_uniform_gap {a₀ : ℝ} (ha₀ : a₀ ∈ Ico 0 (Real.pi / 2)) :
    ∃ δ > 0, ∀ a ∈ Icc 0 a₀, δ ≤ upperEndpoint a - saddle a := by
  let gap := fun a => upperEndpoint a - saddle a
  have hc : Continuous gap := by unfold gap upperEndpoint saddle phase; fun_prop
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ha₀.1) hc.continuousOn
  have ha' : a ∈ Ico 0 (Real.pi / 2) := ⟨ha.1, ha.2.trans_lt ha₀.2⟩
  exact ⟨gap a, sub_pos.mpr (saddle_lt_upperEndpoint ha'), fun _ ht => hmin ht⟩

/-- Taylor error estimate after extending the Jacobian by zero. -/
private theorem abs_cutoffJacobian_sub_sum {a₀ : ℝ} (ha₀ : a₀ ∈ Ico 0 (Real.pi / 2)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc 0 a₀, ∀ w > 0,
      ‖cutoffJacobian a w - ∑ j ∈ Finset.range N, (w - saddle a) ^ j • coefficient j a‖ ≤
        C * |w - saddle a| ^ N := by
  obtain ⟨δ, hδ, hgap⟩ := exists_uniform_gap ha₀
  obtain ⟨C, hC, hfit⟩ := abs_inverseJacobian_sub_sum ha₀ N
  choose D hD hcoeff using uniform_coefficient_bound ha₀
  let M := ∑ j ∈ Finset.range N, D j / δ ^ (N - j)
  refine ⟨max C M, hC.trans_le (le_max_left _ _), fun a ha w hw => ?_⟩
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm ((w - saddle a) ^ _) (coefficient _ a)]
  rcases le_or_gt w (upperEndpoint a) with h | h
  · rw [cutoffJacobian, indicator_of_mem (show w ∈ Ioc 0 (upperEndpoint a) from ⟨hw, h⟩)]
    exact (hfit a ha w ⟨hw.le, h⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hn : w ∉ Ioc 0 (upperEndpoint a) := fun hwS => h.not_ge hwS.2
    rw [cutoffJacobian, indicator_of_notMem hn, zero_sub, abs_neg]
    have hd : δ ≤ |w - saddle a| :=
      (hgap a ha).trans ((sub_le_sub_right h.le _).trans (le_abs_self _))
    have hj (j : ℕ) (hj : j ∈ Finset.range N) :
        |coefficient j a * (w - saddle a) ^ j| ≤
          D j / δ ^ (N - j) * |w - saddle a| ^ N := by
      have hj' := (Finset.mem_range.mp hj).le
      have hpow : |w - saddle a| ^ j ≤ |w - saddle a| ^ N / δ ^ (N - j) := by
        apply (le_div_iff₀ (pow_pos hδ _)).mpr
        nth_rw 2 [← Nat.add_sub_of_le hj']
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd _) (pow_nonneg (abs_nonneg _) _)
      rw [abs_mul, abs_pow]
      calc
        _ ≤ D j * (|w - saddle a| ^ N / δ ^ (N - j)) :=
          mul_le_mul (hcoeff j a ha) hpow (pow_nonneg (abs_nonneg _) _) (hD j).le
        _ = _ := by ring
    calc
      _ ≤ ∑ j ∈ Finset.range N, |coefficient j a * (w - saddle a) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, D j / δ ^ (N - j) * |w - saddle a| ^ N :=
        Finset.sum_le_sum hj
      _ = M * |w - saddle a| ^ N := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Change variables from the original phase to its quadratic normal form. -/
private theorem integral_exp_phase_eq {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) (x : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (x * phase a θ)) =
      Real.exp x * ∫ w in Ioi (0 : ℝ),
        Real.exp (-x * (w ^ 2 / 2 - saddle a * w)) * cutoffJacobian a w := by
  let S := Icc 0 (upperEndpoint a)
  have hU : 0 < upperEndpoint a :=
    (Real.sqrt_nonneg (2 * (phase a a - 1))).trans_lt (saddle_lt_upperEndpoint ha)
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hU
  have hinv := inverse_spec ha
  have himage := (continuousOn_inverse ha).image_Icc_of_monotoneOn hU.le hinv.1.monotoneOn
  rw [hinv.2.1, hinv.2.2.2.1] at himage
  have hD (w : ℝ) (hw : w ∈ S) :=
    (hasDerivWithinAt_inverse ha hw).derivWithin (hu _ hw)
  have hder (w : ℝ) (hw : w ∈ S) :
      HasDerivWithinAt (inverse a) (derivWithin (inverse a) S w) S w :=
    (hasDerivWithinAt_inverse ha hw).congr_deriv (hD w hw).symm
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hder
    hinv.1.injOn (fun θ => Real.exp (x * phase a θ))
  rw [himage] at hchange
  rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, ← integral_Icc_eq_integral_Ioc,
    hchange]
  have hval (w : ℝ) (hw : w ∈ S) :
      |derivWithin (inverse a) S w| • Real.exp (x * phase a (inverse a w)) =
        Real.exp x * (Real.exp (-x * (w ^ 2 / 2 - saddle a * w)) *
          derivWithin (inverse a) S w) := by
    have hpos : 0 ≤ derivWithin (inverse a) S w := by
      rw [hD w hw]
      exact (inv_pos.mpr (secondPartial_centeredChart_pos ha (mapsTo_inverse ha hw))).le
    have hE : Real.exp (x * phase a (inverse a w)) =
        Real.exp x * Real.exp (-x * (w ^ 2 / 2 - saddle a * w)) := by
      rw [← Real.exp_add, hinv.2.2.2.2 w hw]
      congr 1
      ring
    rw [abs_of_nonneg hpos, smul_eq_mul, hE]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hval, integral_const_mul,
    integral_Icc_eq_integral_Ioc]
  congr 1
  have hF : (fun w : ℝ => Real.exp (-x * (w ^ 2 / 2 - saddle a * w)) * cutoffJacobian a w) =
      (Ioc 0 (upperEndpoint a)).indicator (fun w => Real.exp (-x * (w ^ 2 / 2 - saddle a * w)) *
        derivWithin (inverse a) S w) := by
    funext w
    exact (Set.indicator_smul_apply _ (fun w => Real.exp (-x * (w ^ 2 / 2 - saddle a * w)))
      (derivWithin (inverse a) S) w).symm
  rw [hF, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- Gaussian multiplied by an absolute monomial. -/
private def gaussianAbs (N : ℕ) (u : ℝ) : ℝ := Real.exp (-(u ^ 2 / 2)) * |u| ^ N

/-- Integrability of all absolute Gaussian moments. -/
private theorem integrable_gaussianAbs (N : ℕ) : Integrable (gaussianAbs N) := by
  have hn : (-1 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hn).norm
  refine h.congr (Eventually.of_forall fun u => ?_)
  dsimp only [gaussianAbs]
  rw [Real.norm_eq_abs, Real.rpow_natCast, abs_mul, abs_pow, Real.abs_exp]
  rw [mul_comm]
  congr 2
  ring

/-- Absolute Gaussian moment augmented by one. -/
private def gaussianMass (N : ℕ) : ℝ := (∫ u : ℝ, gaussianAbs N u) + 1

/-- The augmented Gaussian moment is positive. -/
private theorem gaussianMass_pos (N : ℕ) : 0 < gaussianMass N :=
  add_pos_of_nonneg_of_pos (integral_nonneg (fun _ => by unfold gaussianAbs; positivity)) one_pos

/-- Bound the Bleistein moment at parameter one by a shifted absolute Gaussian moment. -/
private theorem bleisteinG_one_le (N : ℕ) (y : ℝ) :
    TauCeti.bleisteinG 1 N y ≤ Real.exp (y ^ 2 / 2) * gaussianMass N := by
  have hint : Integrable (fun u => gaussianAbs N (u - y)) := by
    simpa only [sub_eq_add_neg] using (integrable_gaussianAbs N).comp_add_right (-y)
  have h := setIntegral_le_integral (s := Ioi (0 : ℝ)) hint
    (Eventually.of_forall fun u => by dsimp only [gaussianAbs, Pi.zero_apply]; positivity)
  have he (u : ℝ) : Real.exp (-u ^ 2 / 2 + y * u) =
      Real.exp (y ^ 2 / 2) * Real.exp (-((u - y) ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [TauCeti.bleisteinG_def]
  simp only [sub_self, Real.rpow_zero, mul_one]
  simp_rw [he, mul_assoc]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change _ ≤ (∫ u : ℝ, gaussianAbs N u) + 1
  apply h.trans
  rw [show (fun u : ℝ => gaussianAbs N (u - y)) = (fun u => gaussianAbs N (u + -y)) from
    funext fun _ => by rw [sub_eq_add_neg], integral_add_right_eq_self]
  exact le_add_of_nonneg_right zero_le_one

/-- Identity relating the squared saddle coordinate to the phase maximum. -/
private theorem saddle_sq {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) :
    saddle a ^ 2 = 2 * (phase a a - 1) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr (phase_saddle_ge_one ha)))

/-- Center the phase exponential at the saddle. -/
private theorem exp_phase_centering {a : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) (x : ℝ) :
    Real.exp (x * phase a a) * Real.exp (-x * saddle a ^ 2 / 2) = Real.exp x := by
  rw [← Real.exp_add, saddle_sq ha]
  congr 1
  ring

/-- Combine the exponential weights using the squared saddle identity. -/
private theorem exp_mul_exp_squared_saddle {a x : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) (hx : 0 ≤ x) :
    Real.exp x * Real.exp ((saddle a * Real.sqrt x) ^ 2 / 2) = Real.exp (x * phase a a) := by
  rw [← Real.exp_add, mul_pow, Real.sq_sqrt hx, saddle_sq ha]
  congr 1
  ring

/-- Collect the integrated Taylor terms as a sum of moments. -/
private theorem sum_moment_eq {a x : ℝ} (ha : a ∈ Ico 0 (Real.pi / 2)) (hx : 0 < x)
    (N : ℕ) :
    Real.exp (x * phase a a) * ∑ j ∈ Finset.range N, coefficient j a * moment j a x =
      Real.exp x * (x ^ (-(1 : ℝ) / 2) * ∑ j ∈ Finset.range N,
        (TauCeti.bleisteinF 1 j (saddle a * Real.sqrt x) * x ^ (-(j : ℝ) / 2)) *
          coefficient j a) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbridge : TauCeti.bleisteinF 1 j (saddle a * Real.sqrt x) =
      bleisteinF 1 j (saddle a * Real.sqrt x) := by
    simp only [TauCeti.bleisteinF_def, bleisteinF_def, neg_div]
  have hscale : x ^ (-((j : ℝ) + 1) / 2) = x ^ (-(1 : ℝ) / 2) * x ^ (-(j : ℝ) / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [moment_eq_bleisteinF j a hx, hbridge, hscale, ← exp_phase_centering ha x]
  ring

end Uniform

/-- The full concrete uniform endpoint expansion, including a=0.
Olver, Chapter 9, §10, pp. 346–351. -/
theorem exists_uniform_remainder_le {a₀ : ℝ} (ha₀ : a₀ ∈ Ico 0 (Real.pi / 2))
    (N : ℕ) :
    ∃ C X : ℝ, 0 < C ∧ 0 < X ∧ ∀ a ∈ Icc 0 a₀, ∀ x : ℝ, X ≤ x →
      |(∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (x * phase a θ)) -
        Real.exp (x * phase a a) * ∑ s ∈ Finset.range N, coefficient s a * moment s a x| ≤
          C * Real.exp (x * phase a a) * x ^ (-((N : ℝ) + 1) / 2) := by
  obtain ⟨M, hM, hfit⟩ := abs_cutoffJacobian_sub_sum ha₀ N
  refine ⟨M * gaussianMass N, 1, mul_pos hM (gaussianMass_pos N), one_pos, fun a ha x hx => ?_⟩
  have ha' : a ∈ Ico 0 (Real.pi / 2) := ⟨ha.1, ha.2.trans_lt ha₀.2⟩
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hB := TauCeti.norm_bleistein_remainder_le (lam := 1) one_pos hx'
    (aestronglyMeasurable_cutoffJacobian ha') (hfit a ha)
  simp only [Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one, smul_eq_mul] at hB
  have hval : |(∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (x * phase a θ)) -
        Real.exp (x * phase a a) * ∑ s ∈ Finset.range N, coefficient s a * moment s a x| ≤
      Real.exp x * (M * x ^ (-((N : ℝ) + 1) / 2) *
        TauCeti.bleisteinG 1 N (saddle a * Real.sqrt x)) := by
    rw [integral_exp_phase_eq ha', sum_moment_eq ha' hx', ← mul_sub, abs_mul,
      Real.abs_exp]
    exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
  refine hval.trans ?_
  calc
    _ ≤ Real.exp x * (M * x ^ (-((N : ℝ) + 1) / 2) *
        (Real.exp ((saddle a * Real.sqrt x) ^ 2 / 2) * gaussianMass N)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (bleisteinG_one_le N _) (by positivity)) (Real.exp_pos _).le
    _ = M * gaussianMass N * (Real.exp x * Real.exp ((saddle a * Real.sqrt x) ^ 2 / 2)) *
        x ^ (-((N : ℝ) + 1) / 2) := by ring
    _ = _ := by rw [exp_mul_exp_squared_saddle ha' hx'.le]

end DLMF.AsymptoticApproximations.CosineEndpoint
