module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import DLMF.Elliptic.Basic.Jacobi
import DLMF.Elliptic.Basic.Integrals
import DLMF.Elliptic.Complete
import DLMF.Elliptic.JacobiIdentities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Elliptic data for the Lamé-to-Mathieu limit

Near zero the squared modulus may be clamped away from one. The reflected coordinate
transformation then has a fixed endpoint and depends continuously on the parameter.
-/

noncomputable section

open Set Filter MeasureTheory DLMF.Elliptic
open scoped Real Topology

namespace DLMF.Lame

/-- Truncated elliptic parameter used in the Mathieu limit. -/
private def limitEllipticParameter (k : ℝ) : ℝ := min (k ^ 2) (1 / 2)

/-- The truncated parameter stays below the singular value one. -/
private theorem limitEllipticParameter_lt_one (k : ℝ) : limitEllipticParameter k < 1 :=
  (min_le_right _ _).trans_lt (by norm_num)

/-- The truncated parameter is nonnegative. -/
private theorem limitEllipticParameter_nonneg (k : ℝ) : 0 ≤ limitEllipticParameter k :=
  le_min (sq_nonneg _) (by norm_num)

/-- Near zero the parameter is the square of the modulus. -/
private theorem limitEllipticParameter_eq {k : ℝ} (hk : k ^ 2 ≤ 1 / 2) :
    limitEllipticParameter k = k ^ 2 := min_eq_left hk

/-- The truncation preserves continuity. -/
private theorem continuous_limitEllipticParameter : Continuous limitEllipticParameter :=
  (continuous_id.pow 2).min continuous_const

/-- Complete elliptic integral for the truncated parameter. -/
private def limitEllipticK (k : ℝ) : ℝ :=
  Real.completeEllipticKOfParameter (limitEllipticParameter k)

/-- The complete integral is strictly positive. -/
private theorem limitEllipticK_pos (k : ℝ) : 0 < limitEllipticK k :=
  Real.completeEllipticKOfParameter_pos (limitEllipticParameter_lt_one k)

/-- The complete integral depends continuously on the modulus. -/
private theorem continuous_limitEllipticK : Continuous limitEllipticK := by
  apply continuous_iff_continuousAt.mpr
  intro k
  exact (Real.continuousAt_completeEllipticKOfParameter (limitEllipticParameter_lt_one k)).comp
    continuous_limitEllipticParameter.continuousAt

/-- At zero modulus the complete integral is π/2. -/
private theorem limitEllipticK_zero : limitEllipticK 0 = π / 2 := by
  simp [limitEllipticK, limitEllipticParameter, Real.completeEllipticKOfParameter_zero]

/-- Scale converting the trigonometric quarter period to the elliptic one. -/
private def limitEllipticScale (k : ℝ) : ℝ := limitEllipticK k / (π / 2)

/-- The period scale is positive. -/
private theorem limitEllipticScale_pos (k : ℝ) : 0 < limitEllipticScale k :=
  div_pos (limitEllipticK_pos k) (half_pos Real.pi_pos)

/-- The period scale varies continuously. -/
private theorem continuous_limitEllipticScale : Continuous limitEllipticScale :=
  continuous_limitEllipticK.div_const _

/-- The scale is one at zero modulus. -/
private theorem limitEllipticScale_zero : limitEllipticScale 0 = 1 := by
  rw [limitEllipticScale, limitEllipticK_zero, div_self (half_pos Real.pi_pos).ne']

/-- The scale takes π/2 to the elliptic quarter period. -/
private theorem limitEllipticScale_mul_half_pi (k : ℝ) :
    limitEllipticScale k * (π / 2) = limitEllipticK k := by
  rw [limitEllipticScale, div_mul_cancel₀ _ (half_pos Real.pi_pos).ne']

/-- Joint continuity of the incomplete first integral with truncated parameter. -/
private theorem continuous_uncurry_limitEllipticF :
    Continuous (fun p : ℝ × ℝ => Real.incompleteEllipticFOfParameter p.2
      (limitEllipticParameter p.1)) := by
  simp only [Real.incompleteEllipticFOfParameter_def]
  apply intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0)
    (f := fun k t => (1 - limitEllipticParameter k * Real.sin t ^ 2) ^ (-(1 / 2) : ℝ))
  apply Continuous.rpow_const
    (continuous_const.sub ((continuous_limitEllipticParameter.comp continuous_fst).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2)))
  intro p
  apply Or.inl
  have H := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one p.2) (limitEllipticParameter_nonneg p.1)
  have h := limitEllipticParameter_lt_one p.1
  change 1 - limitEllipticParameter p.1 * Real.sin p.2 ^ 2 ≠ 0
  linarith

/-- Joint continuity of the corresponding Jacobi amplitude. -/
private theorem continuous_uncurry_limitEllipticAm :
    Continuous (fun p : ℝ × ℝ => Real.jacobiAmOfParameter p.2 (limitEllipticParameter p.1)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨k, x⟩
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let z := Real.jacobiAmOfParameter x (limitEllipticParameter k)
  let F (k w : ℝ) := Real.incompleteEllipticFOfParameter w (limitEllipticParameter k)
  have hF (w : ℝ) : Continuous (fun p : ℝ × ℝ => F p.1 w) :=
    continuous_uncurry_limitEllipticF.comp (continuous_fst.prodMk continuous_const)
  have hAm (r u : ℝ) : F r (Real.jacobiAmOfParameter u (limitEllipticParameter r)) = u :=
    Real.incompleteEllipticFOfParameter_jacobiAmOfParameter (limitEllipticParameter_lt_one r) u
  have hmono (r : ℝ) : StrictMono (F r) :=
    (Real.incompleteEllipticFOfParameterOrderIso (limitEllipticParameter_lt_one r)).strictMono
  have hb : F k z = x := hAm k x
  have hlo : F k (z - ε) < x := (hmono k (sub_lt_self _ hε)).trans_eq hb
  have hhi : x < F k (z + ε) := hb.symm.trans_lt (hmono k (lt_add_of_pos_right _ hε))
  have hl : ∀ᶠ p : ℝ × ℝ in 𝓝 (k, x), F p.1 (z - ε) < p.2 :=
    (hF (z - ε)).continuousAt.tendsto.eventually_lt continuous_snd.continuousAt.tendsto hlo
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 (k, x), p.2 < F p.1 (z + ε) :=
    continuous_snd.continuousAt.tendsto.eventually_lt (hF (z + ε)).continuousAt.tendsto hhi
  filter_upwards [hl, hh] with p hp₁ hp₂
  let w := Real.jacobiAmOfParameter p.2 (limitEllipticParameter p.1)
  have hw : F p.1 w = p.2 := hAm p.1 p.2
  rw [← hw] at hp₁ hp₂
  change dist w z < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hmono p.1).lt_iff_lt.mp hp₁],
    by linarith [(hmono p.1).lt_iff_lt.mp hp₂]⟩

/-- Joint continuity of the Jacobi sine for the truncated parameter. -/
private theorem continuous_uncurry_limitEllipticSn :
    Continuous (fun p : ℝ × ℝ => Real.jacobiSnOfParameter p.2 (limitEllipticParameter p.1)) :=
  Real.continuous_sin.comp continuous_uncurry_limitEllipticAm

/-- Joint continuity of the Jacobi delta amplitude for the truncated parameter. -/
private theorem continuous_uncurry_limitEllipticDn :
    Continuous (fun p : ℝ × ℝ => Real.jacobiDnOfParameter p.2 (limitEllipticParameter p.1)) := by
  change Continuous (fun p : ℝ × ℝ => (1 - limitEllipticParameter p.1 *
    Real.jacobiSnOfParameter p.2 (limitEllipticParameter p.1) ^ 2) ^ (1 / 2 : ℝ))
  exact (continuous_const.sub ((continuous_limitEllipticParameter.comp continuous_fst).mul
    (continuous_uncurry_limitEllipticSn.pow 2))).rpow_const (fun _ => Or.inr (by norm_num))

/-- Rescaled Lamé potential for passage to the Mathieu equation. -/
private def lameMathieuPotential (θ k u : ℝ) : ℝ :=
  limitEllipticScale k ^ 2 * (4 * θ *
    Real.jacobiSnOfParameter (limitEllipticK k - limitEllipticScale k * u)
      (limitEllipticParameter k) ^ 2) - 2 * θ

/-- The rescaled potential is jointly continuous in modulus and position. -/
private theorem continuous_uncurry_lameMathieuPotential (θ : ℝ) :
    Continuous (fun p : ℝ × ℝ => lameMathieuPotential θ p.1 p.2) := by
  have hk := continuous_limitEllipticK.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hs := continuous_limitEllipticScale.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hSn := continuous_uncurry_limitEllipticSn.comp
    (continuous_fst.prodMk (hk.sub (hs.mul continuous_snd)))
  exact (((hs.pow 2).mul (hSn.pow 2 |>.const_mul (4 * θ))).sub continuous_const)

/-- At zero modulus the rescaled potential reduces to the Mathieu cosine potential. -/
private theorem lameMathieuPotential_zero (θ : ℝ) :
    lameMathieuPotential θ 0 = fun u => 2 * θ * Real.cos (2 * u) := by
  funext u
  have hm : limitEllipticParameter 0 = 0 := by norm_num [limitEllipticParameter]
  simp only [lameMathieuPotential, limitEllipticK_zero, limitEllipticScale_zero,
    one_pow, one_mul, hm, Real.jacobiSnOfParameter_def, Real.jacobiAmOfParameter_zero_param,
    Real.sin_pi_div_two_sub, Real.cos_two_mul]
  ring

/-- Uniform spatial bound on the rescaled potential in terms of the elliptic scale. -/
private theorem abs_lameMathieuPotential_le (θ k u : ℝ) :
    |lameMathieuPotential θ k u| ≤ 4 * |θ| * limitEllipticScale k ^ 2 + 2 * |θ| := by
  unfold lameMathieuPotential
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (sq_nonneg (limitEllipticScale k)), abs_of_nonneg
    (sq_nonneg (Real.jacobiSnOfParameter _ _)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_two]
  let x := limitEllipticK k - limitEllipticScale k * u
  let m := limitEllipticParameter k
  have h := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq x m
  have hs : Real.jacobiSnOfParameter x m ^ 2 ≤ 1 := by
    linarith [sq_nonneg (Real.jacobiCnOfParameter x m)]
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * |θ|))
    (sq_nonneg (limitEllipticScale k))
  change limitEllipticScale k ^ 2 * (4 * |θ| * Real.jacobiSnOfParameter x m ^ 2) +
      2 * |θ| ≤ _
  linarith only [he]

end DLMF.Lame
