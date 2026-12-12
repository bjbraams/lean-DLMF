/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Spheroidal.CutPlaneSolutions
import DLMFMathlib.Analysis.ODE.ExponentialAsymptotics
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The irregular singularity at infinity of the spheroidal equation

On the positive real ray, the substitution `w = v / √(x² - 1)` reduces the equation to
normal form with an integrable perturbation of a constant coefficient. The normalized
solutions at positive infinity continue to the complex cut plane by uniqueness.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology Real

namespace DLMF.Spheroidal.IrregularInfinity

/-- Removing the first derivative from the differential equation leaves this integrable tail. -/
private def potential (lam μ : ℂ) (x : ℝ) : ℂ :=
  lam / ((x : ℂ) ^ 2 - 1) + (μ ^ 2 - 1) / ((x : ℂ) ^ 2 - 1) ^ 2

/-- The quadratic denominator is nonzero above one. -/
private lemma ofReal_sq_sub_one_ne_zero {x : ℝ} (hx : 1 < x) : (x : ℂ) ^ 2 - 1 ≠ 0 := by
  have h : 0 < x ^ 2 - 1 := by nlinarith
  exact_mod_cast h.ne'

/-- Potential continuous above two. -/
private lemma continuousOn_potential (lam μ : ℂ) : ContinuousOn (potential lam μ) (Ioi 2) := by
  have h (x : ℝ) (hx : x ∈ Ioi (2 : ℝ)) :=
    ofReal_sq_sub_one_ne_zero (lt_trans (by norm_num : (1 : ℝ) < 2) hx)
  have hq : Continuous (fun x : ℝ => (x : ℂ) ^ 2 - 1) := by fun_prop
  exact (continuousOn_const.div hq.continuousOn h).add
    (continuousOn_const.div (hq.pow 2).continuousOn fun x hx => pow_ne_zero 2 (h x hx))

/-- Inverse-square bound on the potential above two. -/
private lemma norm_potential_le (lam μ : ℂ) {x : ℝ} (hx : 2 < x) :
    ‖potential lam μ x‖ ≤ (2 * (‖lam‖ + ‖μ ^ 2 - 1‖)) * x ^ (-(2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ x ^ 2 - 1 := by nlinarith
  have hq' : x ^ 2 / 2 ≤ x ^ 2 - 1 := by nlinarith
  have hcast : ‖(x : ℂ) ^ 2 - 1‖ = x ^ 2 - 1 := by
    exact (by norm_cast; rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] :
      ‖(x : ℂ) ^ 2 - 1‖ = x ^ 2 - 1)
  have hl (a : ℝ) (ha : 0 ≤ a) : a / (x ^ 2 - 1) ≤ a / (x ^ 2 / 2) :=
    div_le_div_of_nonneg_left ha (by positivity) hq'
  have hr (a : ℝ) (ha : 0 ≤ a) : a / (x ^ 2 - 1) ^ 2 ≤ a / (x ^ 2 - 1) :=
    div_le_div_of_nonneg_left ha (by linarith) (by nlinarith [sq_nonneg (x ^ 2 - 2)])
  unfold potential
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, hcast, Real.rpow_neg hx0.le, Real.rpow_two]
  calc
    _ ≤ ‖lam‖ / (x ^ 2 / 2) + ‖μ ^ 2 - 1‖ / (x ^ 2 / 2) :=
      add_le_add (hl _ (norm_nonneg _)) ((hr _ (norm_nonneg _)).trans (hl _ (norm_nonneg _)))
    _ = _ := by ring

/-- Absolute integrability of the potential on tails above two. -/
private lemma integrableOn_norm_potential (lam μ : ℂ) {c : ℝ} (hc : 2 < c) :
    IntegrableOn (fun t => ‖potential lam μ t‖) (Ioi c) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) (by linarith : 0 < c))
    |>.const_mul (2 * (‖lam‖ + ‖μ ^ 2 - 1‖))
  refine hi.mono' ?_ ?_
  · exact ((continuousOn_potential lam μ).mono (Ioi_subset_Ioi hc.le)).norm.aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [norm_norm] using norm_potential_le lam μ (hc.trans ht)

/-- The factor in the substitution that removes the first derivative. -/
private def weight (x : ℝ) : ℂ := (↑(Real.sqrt (x ^ 2 - 1)) : ℂ)⁻¹

/-- The logarithmic derivative of the positive-real weight. -/
private def logarithmicDerivative (x : ℝ) : ℂ := -(x : ℂ) / ((x : ℂ) ^ 2 - 1)

/-- Derivative of the weight in logarithmic form. -/
private lemma hasDerivAt_weight {x : ℝ} (hx : 1 < x) :
    HasDerivAt weight (logarithmicDerivative x * weight x) x := by
  have hq : 0 < x ^ 2 - 1 := by nlinarith
  have hs : (↑(Real.sqrt (x ^ 2 - 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have hsq : (↑(Real.sqrt (x ^ 2 - 1)) : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt hq.le
  have h := (Real.hasDerivAt_sqrt hq.ne').comp x ((hasDerivAt_pow 2 x).sub_const 1)
  apply (h.ofReal_comp.inv hs).congr_deriv
  simp only [logarithmicDerivative, weight, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one]
  push_cast
  rw [← hsq]
  field_simp

/-- Derivative of the logarithmic derivative above one. -/
private lemma hasDerivAt_logarithmicDerivative {x : ℝ} (hx : 1 < x) :
    HasDerivAt logarithmicDerivative (((x : ℂ) ^ 2 + 1) / ((x : ℂ) ^ 2 - 1) ^ 2) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 - 1) ((2 : ℂ) * x) x := by
    simpa using (h.pow 2).sub_const 1
  have hn : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1) x := h.neg
  apply (hn.div hq (ofReal_sq_sub_one_ne_zero hx)).congr_deriv
  ring

/-- The first-derivative coefficient after solving the exterior equation for the second
derivative. -/
private def firstCoefficient (x : ℝ) : ℂ := 2 * x / (1 - (x : ℂ) ^ 2)

/-- The zeroth-order coefficient after solving the exterior equation for the second derivative. -/
private def secondCoefficient (lam γ2 μ : ℂ) (x : ℝ) : ℂ :=
  -((lam + γ2 * (1 - (x : ℂ) ^ 2) - μ ^ 2 / (1 - (x : ℂ) ^ 2)) / (1 - (x : ℂ) ^ 2))

/-- The opposite quadratic denominator is nonzero above one. -/
private lemma ofReal_one_sub_sq_ne_zero {x : ℝ} (hx : 1 < x) : 1 - (x : ℂ) ^ 2 ≠ 0 := by
  rw [← neg_sub]
  exact neg_ne_zero.mpr (ofReal_sq_sub_one_ne_zero hx)

/-- Continuity of the polynomial denominator. -/
private lemma continuous_one_sub_ofReal_sq : Continuous (fun x : ℝ => 1 - (x : ℂ) ^ 2) := by
  fun_prop

/-- First coefficient continuous beyond the right singular point. -/
private lemma continuousOn_firstCoefficient {b : ℝ} (hb : 1 ≤ b) :
    ContinuousOn firstCoefficient (Ioi b) :=
  ContinuousOn.div (by fun_prop : ContinuousOn (fun x : ℝ => (2 : ℂ) * x) (Ioi b))
    continuous_one_sub_ofReal_sq.continuousOn
    (fun _ hx => ofReal_one_sub_sq_ne_zero (hb.trans_lt hx))

/-- Second coefficient continuous beyond the right singular point. -/
private lemma continuousOn_secondCoefficient (lam γ2 μ : ℂ) {b : ℝ} (hb : 1 ≤ b) :
    ContinuousOn (secondCoefficient lam γ2 μ) (Ioi b) := by
  have h (x : ℝ) (hx : x ∈ Ioi b) := ofReal_one_sub_sq_ne_zero (hb.trans_lt hx)
  have hq := continuous_one_sub_ofReal_sq.continuousOn (s := Ioi b)
  exact ((continuousOn_const.add (continuousOn_const.mul hq)).sub
    (continuousOn_const.div hq h)).div hq h |>.neg

/-- Multiplication by the weight sends a normal-form solution to the spheroidal equation. -/
private lemma hasDerivAt_mul_weight_of_reduced {k lam γ2 μ : ℂ} (hk : k ^ 2 = -γ2)
    {x : ℝ} (hx : 1 < x) {v v' : ℝ → ℂ}
    (hv : HasDerivAt v (v' x) x) (hv' : HasDerivAt v' ((k ^ 2 + potential lam μ x) * v x) x) :
    let w : ℝ → ℂ := fun t => weight t * v t
    let w' : ℝ → ℂ := fun t => logarithmicDerivative t * w t + weight t * v' t
    HasDerivAt w (w' x) x ∧
      HasDerivAt w' (firstCoefficient x • w' x + secondCoefficient lam γ2 μ x • w x) x := by
  dsimp only
  have hd := hasDerivAt_weight hx
  have h₁ : HasDerivAt (fun t => weight t * v t)
      (logarithmicDerivative x * (weight x * v x) + weight x * v' x) x :=
    (hd.mul hv).congr_deriv (by rw [mul_assoc])
  refine ⟨h₁, (((hasDerivAt_logarithmicDerivative hx).mul h₁).add
    (hd.mul hv')).congr_deriv ?_⟩
  have hq := ofReal_sq_sub_one_ne_zero hx
  have hq' := ofReal_one_sub_sq_ne_zero hx
  simp only [firstCoefficient, secondCoefficient, logarithmicDerivative, potential, smul_eq_mul, hk]
  field_simp
  ring

/-- The weight differs from the reciprocal of the positive real argument by a relative error
that tends to zero. -/
private lemma tendsto_mul_weight_atTop :
    Tendsto (fun x : ℝ => (x : ℂ) * weight x) atTop (𝓝 1) := by
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).const_sub 1
  have hs : Tendsto (fun x : ℝ => Real.sqrt (1 - x ^ (-(2 : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hi : Tendsto (fun x : ℝ => (↑((Real.sqrt (1 - x ^ (-(2 : ℝ))))⁻¹) : ℂ)) atTop (𝓝 1) := by
    simpa using tendsto_ofReal_iff.mpr (hs.inv₀ one_ne_zero)
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  unfold weight
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have h : x ^ 2 - 1 = x ^ 2 * (1 - (x ^ 2)⁻¹) := by field_simp [hx0.ne']
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hx0, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]

/-- The exterior slit domain is contained in the usual spheroidal cut plane. -/
private lemma exterior_subset_spheroidalCutPlane :
    {z : ℂ | 1 < ‖z‖ ∧ z + 1 ∈ slitPlane} ⊆ spheroidalCutPlane := by
  intro z hz
  rw [mem_spheroidalCutPlane_iff']
  by_cases him : z.im = 0
  · have hpos : -1 < z.re := by
      rcases mem_slitPlane_iff.1 hz.2 with h | h
      · simp only [add_re, one_re] at h
        linarith
      · simp [him] at h
    have hz0 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hn : ‖z‖ = |z.re| := (congrArg norm hz0).trans (by simp [Real.norm_eq_abs])
    have h := hz.1
    rw [hn] at h
    exact Or.inr (by rcases abs_cases z.re <;> linarith)
  · exact Or.inl him

/-- Real arguments above one belong to the spheroidal cut plane. -/
private lemma ofReal_mem_spheroidalCutPlane {x : ℝ} (hx : 1 < x) :
    (x : ℂ) ∈ spheroidalCutPlane :=
  mem_spheroidalCutPlane_iff'.2 (Or.inr (by simpa using hx))

/-- The values and first derivative of a complex solution obey the same equation when
restricted to the real ray. -/
private lemma hasDerivAt_of_isSpheroidalSolutionOn_cutPlane {lam γ2 μ : ℂ} {W : ℂ → ℂ}
    (hW : IsSpheroidalSolutionOn lam γ2 μ spheroidalCutPlane W) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => W t) (deriv W x) x ∧
      HasDerivAt (fun t : ℝ => deriv W t)
        (firstCoefficient x • deriv W x + secondCoefficient lam γ2 μ x • W x) x := by
  have hm := ofReal_mem_spheroidalCutPlane hx
  have hL := (isSpheroidalSolutionOn_iff_isLinearODE2SolutionOn isOpen_spheroidalCutPlane
    (fun z hz => one_sub_sq_ne_zero_of_mem_spheroidalCutPlane hz)).1 hW _ hm
  refine ⟨(hW.differentiableAt _ hm).hasDerivAt.comp_ofReal, hL.2.comp_ofReal.congr_deriv ?_⟩
  simp only [firstCoefficient, secondCoefficient, Pi.zero_apply, smul_eq_mul]
  ring

/-- The spheroidal equation has the two normalized exponential solutions at infinity. -/
private theorem exists_isSpheroidalSolutionOn_exterior_asymptotic (lam μ γ : ℂ) (hγ : γ ≠ 0) :
    ∀ s : ℂ, s = 1 ∨ s = -1 → ∃ w : ℂ → ℂ,
      IsSpheroidalSolutionOn lam (γ ^ 2) μ {z : ℂ | 1 < ‖z‖ ∧ z + 1 ∈ slitPlane} w ∧
      Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (-(s * I * γ * x)) * w x) atTop (𝓝 1) := by
  intro s hs
  let k := -(s * I * γ)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hk : k ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs0 I_ne_zero) hγ)
  have hksq : k ^ 2 = -(γ ^ 2) := by
    rcases hs with rfl | rfl <;> simp [k, mul_pow, I_sq]
  obtain ⟨b, hb, v, v', hv, hvlim⟩ := ODE.exists_solution_tendsto_exp_mul hk
    (continuousOn_potential lam μ) (fun _ hx => integrableOn_norm_potential lam μ hx)
  let w : ℝ → ℂ := fun t => weight t * v t
  let w' : ℝ → ℂ := fun t => logarithmicDerivative t * w t + weight t * v' t
  have hb' : (1 : ℝ) ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans hb
  have hw (x : ℝ) (hx : x ∈ Ioi b) : HasDerivAt w (w' x) x ∧
      HasDerivAt w' (firstCoefficient x • w' x + secondCoefficient lam (γ ^ 2) μ x • w x) x :=
    hasDerivAt_mul_weight_of_reduced hksq (hb'.trans_lt hx) (hv x hx).1 (hv x hx).2
  let a := b + 1
  have ha : a ∈ Ioi b := by change b < b + 1; linarith
  obtain ⟨W, hW, hW₀, hW₁⟩ := exists_isSpheroidalSolutionOn
    (lam := lam) (γ2 := γ ^ 2) (μ := μ) isOpen_spheroidalCutPlane
    isSimplyConnected_spheroidalCutPlane
    (fun z hz => one_sub_sq_ne_zero_of_mem_spheroidalCutPlane hz)
    (ofReal_mem_spheroidalCutPlane (hb'.trans_lt ha)) (w a) (w' a)
  have hWw := ODE.eqOn_of_linear_ode (𝕜 := ℂ) (E := ℂ) isOpen_Ioi ordConnected_Ioi ha
    (continuousOn_firstCoefficient hb') (continuousOn_secondCoefficient lam (γ ^ 2) μ hb')
    (fun x hx => hasDerivAt_of_isSpheroidalSolutionOn_cutPlane hW (hb'.trans_lt hx)) hw hW₀ hW₁
  refine ⟨W, hW.mono exterior_subset_spheroidalCutPlane, ?_⟩
  have hlim := tendsto_mul_weight_atTop.mul hvlim
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop b] with x hx
  rw [show W (x : ℂ) = w x from hWw.1 (show x ∈ Ioi b from hx)]
  simp only [k, neg_mul, w]
  ring

end DLMF.Spheroidal.IrregularInfinity
