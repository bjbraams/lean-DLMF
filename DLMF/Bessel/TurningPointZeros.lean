/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.TurningPointExpansion
public import DLMF.Bessel.FourierBessel
public import DLMF.Airy.Zeros.RealAndAi
import DLMF.Bessel.TransitionScaleContour
import DLMF.Bessel.TurningPointZeroLocalization
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large-order Bessel zeros and Airy inversion

Complete increasing zero enumerations retain the first-zero indexing. The
coordinate expansions are uniform in the zero index; inversion back to the
original variable retains the derivative of that inverse. Derivative-zero
corrections are not declared analytic at zero: they have an additional reciprocal
Airy-zero term. Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
§6, pp. 405–408, and §10, pp. 424–426.
-/

public noncomputable section

open Complex Set Filter ODE Asymptotics
open scoped Real Topology Asymptotics

namespace DLMF.Bessel

/-- Error after the first displacement correction at a simple analytic zero. -/
private theorem isBigO_sub_first_zero_correction {F G : ℂ → ℂ} {a : ℝ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z) (hz : F z = 0)
    (hD : deriv F z ≠ 0) (ha : Tendsto a atTop (𝓝 z))
    (hR : (fun m : ℝ => F (a m) + G (a m) * (m : ℂ)⁻¹ ^ (2 : ℕ)) =O[atTop]
      (fun m : ℝ => (m : ℂ)⁻¹ ^ (4 : ℕ))) :
    (fun m : ℝ => a m - z + (G z / deriv F z) * (m : ℂ)⁻¹ ^ (2 : ℕ)) =O[atTop]
      (fun m : ℝ => (m : ℂ)⁻¹ ^ (4 : ℕ)) := by
  let v (m : ℝ) : ℂ := (m : ℂ)⁻¹
  let d (m : ℝ) := a m - z
  let S := dslope F z
  let D := deriv F z
  have hV : Tendsto v atTop (𝓝 0) := by
    simpa only [v, ← ofReal_inv, ← ofReal_zero, Function.comp_def] using
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hV2 : (fun m => v m ^ (2 : ℕ)) =O[atTop] (fun _ => (1 : ℂ)) := by
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide)] using (hV.pow 2).isBigO_one ℂ
  have hV4 : (fun m => v m ^ (4 : ℕ)) =O[atTop] fun m => v m ^ (2 : ℕ) := by
    simpa only [one_mul, ← pow_add] using
      hV2.mul (isBigO_refl (fun m => v m ^ (2 : ℕ)) atTop)
  have hG1 := (hG.continuousAt.tendsto.comp ha).isBigO_one ℂ
  have hG2 : (fun m => G (a m) * v m ^ (2 : ℕ)) =O[atTop] fun m => v m ^ (2 : ℕ) := by
    simpa only [Function.comp_def, one_mul] using
      hG1.mul (isBigO_refl (fun m => v m ^ (2 : ℕ)) atTop)
  have hFO : (fun m => F (a m)) =O[atTop] (fun m => v m ^ (2 : ℕ)) := by
    refine ((hR.trans hV4).sub hG2).congr_left fun m => ?_
    dsimp only [v]
    ring
  have hS : AnalyticAt ℂ S z := hF.dslope z
  have hSz : S z = D := dslope_same F z
  have hTS : Tendsto (fun m => S (a m)) atTop (𝓝 D) := by
    simpa only [Function.comp_def, hSz] using hS.continuousAt.tendsto.comp ha
  have hSinv := (hTS.inv₀ hD).isBigO_one ℂ
  have hFs (m : ℝ) : d m * S (a m) = F (a m) := by
    simpa only [S, d, smul_eq_mul, hz, sub_zero] using sub_smul_dslope F z (a m)
  have hd : d =O[atTop] fun m => v m ^ (2 : ℕ) := by
    have h := hFO.mul hSinv
    simp only [mul_one] at h
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [hTS.eventually_ne hD] with m hm
    rw [← hFs, mul_assoc, mul_inv_cancel₀ hm, mul_one]
  have hS' : (fun m => S (a m) - D) =O[atTop] d := by
    simpa only [Function.comp_def, hSz, d] using
      hS.differentiableAt.hasDerivAt.isBigO_sub.comp_tendsto ha
  have hFR : (fun m => F (a m) - D * d m) =O[atTop] fun m => v m ^ (4 : ℕ) := by
    refine ((hd.mul (hS'.trans hd)).congr_left fun m => ?_).congr_right fun m => ?_
    · rw [← hFs]
      ring
    · ring
  have hG' := (hG.differentiableAt.hasDerivAt.isBigO_sub.comp_tendsto ha).trans hd
  have hGR : (fun m => (G (a m) - G z) * v m ^ (2 : ℕ)) =O[atTop] fun m => v m ^ (4 : ℕ) := by
    refine (hG'.mul (isBigO_refl (fun m => v m ^ (2 : ℕ)) atTop)).congr_right fun m => ?_
    ring
  have hSum : (fun m => D * d m + G z * v m ^ (2 : ℕ)) =O[atTop] fun m => v m ^ (4 : ℕ) := by
    refine ((hR.sub hFR).sub hGR).congr_left fun m => ?_
    dsimp only [v]
    ring
  refine (hSum.const_mul_left D⁻¹).congr_left fun m => ?_
  dsimp only [d, v, D]
  field_simp [hD]

/-- The order \(m^{-2}\) correction to the normalized Airy comparison. -/
private def airyTransitionCorrection (x : ℂ) : ℂ :=
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  (-(x / 5) * TransitionScale.scaledAiryAi x +
    3 * c * x ^ 2 / 10 * DLMF.Airy.airyAiDeriv (-(c : ℂ) * x))

/-- Estimate the Airy approximation at a rescaled Bessel J zero. -/
private theorem isBigO_airy_model_at_besselJ_zero
    (j : ℝ → ℕ → ℝ) (hj : ∀ ν : ℝ, 0 < ν → IsPositiveBesselZeroSequence ν (j ν))
    (n : ℕ) {z : ℝ} (hu : Tendsto (fun m : ℝ => (j (m ^ 3) n - m ^ 3) / m) atTop (𝓝 z)) :
    let b (m : ℝ) : ℂ := ↑((j (m ^ 3) n - m ^ 3) / m)
    (fun m => TransitionScale.scaledAiryAi (b m) + airyTransitionCorrection (b m) *
      (m : ℂ)⁻¹ ^ (2 : ℕ)) =O[atTop] (fun m : ℝ => (m : ℂ)⁻¹ ^ (4 : ℕ)) := by
  intro b
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  let F := TransitionScale.scaledAiryAi
  let G := airyTransitionCorrection
  let v (m : ℝ) : ℂ := (m : ℂ)⁻¹
  have hb : Tendsto b atTop (𝓝 (z : ℂ)) := continuous_ofReal.continuousAt.tendsto.comp hu
  let A : ℝ := ‖(z : ℂ)‖ + 1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAb : ∀ᶠ m in atTop, ‖b m‖ ≤ A :=
    hb.norm.eventually_le_const (by dsimp only [A]; linarith)
  obtain ⟨C, M, _, hM, hEstimate⟩ :=
    TransitionScale.exists_norm_besselJ_quinticOrder_sub_airy_le hA
  refine IsBigO.of_bound (C / c) ?_
  filter_upwards [hAb, eventually_ge_atTop M] with m hmA hm
  have hm0 := hM.trans_le hm
  have hArg : (m : ℂ) ^ 3 + b m * m = (j (m ^ 3) n : ℂ) := by
    dsimp only [b]
    rw [← ofReal_pow, ← ofReal_mul, ← ofReal_add]
    apply congrArg ofReal
    field_simp [hm0.ne']
    ring
  have hJ : besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + b m * m) = 0 := by
    rw [hArg, ← ofReal_pow]
    exact (hj _ (pow_pos hm0 3)).eq_zero n
  have h := hEstimate m hm (b m) hmA
  change ‖besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + b m * m) -
    (c / m : ℝ) * (F (b m) + G (b m) / (m : ℂ) ^ 2)‖ ≤ C / m ^ 5 at h
  rw [hJ, zero_sub, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv (G (b m)), ← inv_pow] at h
  change ‖F (b m) + G (b m) * v m ^ (2 : ℕ)‖ ≤ C / c * ‖v m ^ (4 : ℕ)‖
  have hm' : 0 ≤ m / c := (div_pos hm0 hc).le
  have h' := mul_le_mul_of_nonneg_left h hm'
  have hleft : (m / c) * (c / m) = 1 := by field_simp [hm0.ne', hc.ne']
  rw [← mul_assoc, hleft, one_mul] at h'
  refine h'.trans_eq ?_
  dsimp only [v]
  rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hm0.le]
  field_simp [hm0.ne', hc.ne']

/-- Fixed-index Bessel J zero estimate in the cube-root parameter. -/
private theorem isBigO_besselJ_fixed_zero_in_cube_root
    (j : ℝ → ℕ → ℝ) (hj : ∀ ν : ℝ, 0 < ν → IsPositiveBesselZeroSequence ν (j ν)) (n : ℕ) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    let z := -DLMF.Airy.airyAiZero (n + 1) / c
    let B := 3 * z ^ 2 / 10
    (fun m : ℝ => j (m ^ 3) n - m ^ 3 - z * m - B / m) =O[atTop]
      (fun m : ℝ => (m ^ 3)⁻¹) := by
  intro c z B
  let a := DLMF.Airy.airyAiZero (n + 1)
  have hc : 0 < c := by positivity
  let u (m : ℝ) := (j (m ^ 3) n - m ^ 3) / m
  let b (m : ℝ) : ℂ := u m
  let F := TransitionScale.scaledAiryAi
  let G := airyTransitionCorrection
  let v (m : ℝ) : ℂ := (m : ℂ)⁻¹
  have hu : Tendsto u atTop (𝓝 z) := TransitionScale.tendsto_besselJ_fixed_zero_scaled j hj n
  have hb : Tendsto b atTop (𝓝 (z : ℂ)) := continuous_ofReal.continuousAt.tendsto.comp hu
  have hF : AnalyticAt ℂ F (z : ℂ) :=
    TransitionScale.analyticOnNhd_scaledAiryAi _ (mem_univ _)
  have hG : AnalyticAt ℂ G (z : ℂ) := by
    have hd : Differentiable ℂ DLMF.Airy.airyAiDeriv :=
      fun x => (DLMF.Airy.hasDerivAt_airyAiDeriv x).differentiableAt
    have ha : AnalyticAt ℂ (fun x : ℂ => DLMF.Airy.airyAiDeriv (-(c : ℂ) * x)) (z : ℂ) :=
      (hd.analyticAt _).comp (by fun_prop)
    dsimp only [G, airyTransitionCorrection]
    exact ((by fun_prop : AnalyticAt ℂ (fun x : ℂ => -(x / 5)) (z : ℂ)).mul hF).add
      ((by fun_prop : AnalyticAt ℂ (fun x : ℂ => 3 * c * x ^ 2 / 10) (z : ℂ)).mul ha)
  have hz0 : F (z : ℂ) = 0 := by
    have ha0 := (DLMF.Airy.airyAiZero_spec (by omega : 1 ≤ n + 1)).2.1
    have he : -c * z = a := by dsimp only [z, a]; field_simp [hc.ne']
    rw [show F (z : ℂ) = _ from TransitionScale.scaledAiryAi_ofReal z]
    change (↑(DLMF.Airy.Real.airyAi (-c * z)) : ℂ) = 0
    rw [he, ha0, ofReal_zero]
  have hD : deriv F (z : ℂ) ≠ 0 := TransitionScale.scaledAiryAi_deriv_ne_zero hz0
  have hGz : G (z : ℂ) / deriv F (z : ℂ) = (↑(-B) : ℂ) := by
    apply (div_eq_iff hD).mpr
    have h := (TransitionScale.hasDerivAt_scaledAiryAi (z : ℂ)).deriv
    change deriv F (z : ℂ) = DLMF.Airy.airyAiDeriv (-(c : ℂ) * z) * -(c : ℂ) at h
    rw [h]
    have hF0 : TransitionScale.scaledAiryAi (z : ℂ) = 0 := hz0
    simp only [G, airyTransitionCorrection, hF0, mul_zero, zero_add, B]
    push_cast
    ring
  have hR := isBigO_airy_model_at_besselJ_zero j hj n hu
  have hcor := isBigO_sub_first_zero_correction hF hG hz0 hD hb hR
  change (fun m => b m - (z : ℂ) + (G (z : ℂ) / deriv F (z : ℂ)) * v m ^ (2 : ℕ))
    =O[atTop] (fun m => v m ^ (4 : ℕ)) at hcor
  rw [hGz] at hcor
  have hreal : (fun m : ℝ => u m - z - B * m⁻¹ ^ (2 : ℕ)) =O[atTop]
      (fun m : ℝ => m⁻¹ ^ (4 : ℕ)) := by
    have h' : (fun m => (↑(u m - z - B * m⁻¹ ^ (2 : ℕ)) : ℂ)) =O[atTop]
        (fun m : ℝ => (↑(m⁻¹ ^ (4 : ℕ)) : ℂ)) := by
      refine (hcor.congr_left fun m => ?_).congr_right fun m => ?_
      · dsimp only [b, v]
        push_cast
        ring
      · simp only [v, ofReal_inv, ofReal_pow]
    obtain ⟨K, hK⟩ := h'.bound
    exact IsBigO.of_bound K (by simpa only [norm_real] using hK)
  refine (hreal.mul (isBigO_refl (fun m : ℝ => m) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    dsimp only [u]
    field_simp [hm.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    field_simp [hm.ne']

/-- The fixed-index first three terms of a positive `J_nu` zero, including the
source's exact powers of two and the complete enumeration convention.
Olver, Chapter 11, §6, pp. 407–408. -/
@[dlmf 10.21.E32 "special case: first three terms of the expansion of j_{ν,m}, O(ν^{-1}) error"]
theorem Real.isBigO_besselJ_fixed_zero_turningPoint
    (j : ℝ → ℕ → ℝ) (hj : ∀ ν : ℝ, 0 < ν → IsPositiveBesselZeroSequence ν (j ν)) (n : ℕ) :
    (fun ν : ℝ => j ν n - ν + DLMF.Airy.airyAiZero (n + 1) * (ν / 2) ^ (1 / 3 : ℝ) -
      (3 * DLMF.Airy.airyAiZero (n + 1) ^ 2 / 20) * (ν / 2) ^ (-1 / 3 : ℝ)) =O[atTop]
      (fun ν : ℝ => ν⁻¹) := by
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  let a := DLMF.Airy.airyAiZero (n + 1)
  let z := -a / c
  let B := 3 * z ^ 2 / 10
  have hc : 0 < c := by positivity
  have hc3 : c ^ 3 = 2 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h3 := isBigO_besselJ_fixed_zero_in_cube_root j hj n
  have ht := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  refine (h3.comp_tendsto ht).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    let m := ν ^ (1 / 3 : ℝ)
    have hm3 : m ^ 3 = ν := by
      dsimp only [m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]
      norm_num
    have hr : (ν / 2) ^ (1 / 3 : ℝ) = m / c :=
      Real.div_rpow hν.le (by norm_num : (0 : ℝ) ≤ 2) _
    have hi : (ν / 2) ^ (-1 / 3 : ℝ) = c / m := by
      rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.rpow_neg (by positivity), hr, inv_div]
    have hB : B = (3 * a ^ 2 / 20) * c := by
      dsimp only [B, z]
      field_simp [hc.ne']
      nlinarith only [congrArg (fun t : ℝ => a ^ 2 * t) hc3]
    change j (m ^ 3) n - m ^ 3 - z * m - B / m =
      j ν n - ν + a * (ν / 2) ^ (1 / 3 : ℝ) - (3 * a ^ 2 / 20) * (ν / 2) ^ (-1 / 3 : ℝ)
    rw [hm3, hr, hi, hB]
    dsimp only [z]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    change ((ν ^ (1 / 3 : ℝ)) ^ (3 : ℕ))⁻¹ = ν⁻¹
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]
    norm_num

/-- All positive `J` and `Y` zeros admit the same implicit turning-point
inversion coefficients, uniformly in the zero index. The first coefficient is
exactly `-B_0`. The statement stays in the action coordinate, so it does not
assert a uniform bound for an unbounded derivative of its inverse at infinity.
Olver, Chapter 11, §10, pp. 424–426. -/
theorem TurningPoint.exists_uniform_zero_coordinate_coefficients
    {A B : ℕ → ℂ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence TurningPoint.perturbation A B
      (TurningPoint.coordinate '' slitPlane))
    (hnormal : ∀ s : ℕ, 0 < s → Tendsto (fun x : ℝ => A s x) atBot (𝓝 0))
    (j : Fin 2 → ℝ → ℕ → ℝ)
    (hpos : ∀ k ν n, 0 < ν → 0 < j k ν n)
    (hmono : ∀ k ν, 0 < ν → StrictMono (j k ν))
    (hunbounded : ∀ k ν, 0 < ν → Tendsto (j k ν) atTop atTop)
    (hzeros : ∀ (k : Fin 2) (ν x : ℝ), 0 < ν → 0 < x →
      ((if k = 0 then besselJ ν x else besselY ν x) = 0 ↔ ∃ n, j k ν n = x)) :
    ∃ Z : ℕ → ℝ → ℝ,
      (∀ s, AnalyticOnNhd ℝ (Z s) (Iic 0)) ∧
      (∀ x : ℝ, x ≤ 0 → Z 0 x = x ∧ Z 1 x = -(B 0 x).re) ∧
      ∀ N : ℕ, 0 < N → ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
        ∀ (ν : ℝ) (k : Fin 2) (n : ℕ), R ≤ ν →
          let a := if k = 0 then DLMF.Airy.airyAiZero (n + 1)
            else DLMF.Airy.airyBiZero (n + 1)
          let α := a / ν ^ (2 / 3 : ℝ)
          ‖TurningPoint.coordinate (j k ν n / ν) -
            ((∑ s ∈ Finset.range N, Z s α / ν ^ (2 * s)) : ℝ)‖ ≤ C / ν ^ (2 * N) := by
  sorry

end DLMF.Bessel
