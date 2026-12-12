/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.Basic.IncompleteGamma
import DLMF.Statistical.IncompleteGamma
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Confluent.JointRegularizedParameters
import DLMF.Confluent.IncompleteGamma
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import DLMFMathlib.Analysis.Complex.CriticalPointNormalForm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Continuation past a double parameter zero of the incomplete Gamma function

Near a stationary parameter zero, the argument is an analytic function of the parameter.
If its quadratic coefficient is negative, the imaginary ray of a local conformal coordinate
gives the upper-half-plane trajectory as the real argument increases.
-/

public noncomputable section

open Complex DLMF.Statistical Filter Metric Set
open scoped Real Topology

namespace DLMF.Confluent.IncompleteGammaZeros

/-- Joint analyticity of Tricomi’s incomplete gamma function. -/
private theorem analyticAt_tricomiIncompleteGamma_joint (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => tricomiIncompleteGamma q.1 q.2) p := by
  have hc : Differentiable ℂ (fun q : ℂ × ℂ => ((1 : ℂ), q.1 + 1, q.2)) := by fun_prop
  have he := differentiable_regularizedKummer_parameters_argument.comp hc
  have hReg := analyticOnNhd_prod_of_continuous_of_differentiable he.continuous
    (fun z => he.comp (f := fun a : ℂ => (a, z)) (by fun_prop))
    (fun a => he.comp (f := fun z : ℂ => (a, z)) (by fun_prop))
  exact ((analyticAt_snd.neg).cexp).mul (hReg p (mem_univ p))

/-- The argument derivative at a parameter zero is real and strictly positive. -/
private theorem deriv_argument_at_parameter_zero {a x : ℝ} (hx : 0 < x)
    (hΓ : 0 < Real.Gamma a) (ha : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ))
    (hzero : tricomiIncompleteGamma a x = 0) :
    ∃ B : ℝ, 0 < B ∧ deriv (tricomiIncompleteGamma (a : ℂ)) (x : ℂ) = B := by
  let A : ℂ := a
  let X : ℂ := x
  have hX : X ∈ slitPlane := Or.inl hx
  have hX₀ := slitPlane_ne_zero hX
  have hd : HasDerivAt (fun z => Gamma A - upperIncompleteGamma A z)
      (X ^ (A - 1) * exp (-X)) X := by
    have h := (hasDerivAt_upperIncompleteGamma_complex A hX).const_sub (Gamma A)
    simpa only [neg_mul, neg_neg] using h
  have hval : Gamma A - upperIncompleteGamma A X = 0 := by
    have hg := lowerIncompleteGamma_add_upperIncompleteGamma ha hX₀
    rw [tricomiIncompleteGamma_eq ha hX₀, div_eq_zero_iff, mul_eq_zero] at hzero
    have hG := Gamma_ne_zero ha
    have hpow : X ^ (-A) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hX₀)
    rw [or_iff_left hG, or_iff_right hpow] at hzero
    linear_combination -hg + hzero
  have hp : DifferentiableAt ℂ (fun z : ℂ => z ^ (-A)) X :=
    differentiableAt_id.cpow_const hX
  have hp' := hp.hasDerivAt
  have hh := (hp'.mul hd).div_const (Gamma A)
  rw [hval, mul_zero, zero_add] at hh
  have hfin : HasDerivAt (tricomiIncompleteGamma A)
      (X ^ (-A) * (X ^ (A - 1) * exp (-X)) / Gamma A) X := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_slitPlane.mem_nhds hX] with z hz
    rw [tricomiIncompleteGamma_eq ha (slitPlane_ne_zero hz)]
    have hg := lowerIncompleteGamma_add_upperIncompleteGamma ha (slitPlane_ne_zero hz)
    change z ^ (-A) * lowerIncompleteGamma A z / Gamma A =
      z ^ (-A) * (Gamma A - upperIncompleteGamma A z) / Gamma A
    rw [show lowerIncompleteGamma A z = Gamma A - upperIncompleteGamma A z by
      linear_combination hg]
  let B := x ^ (-a) * (x ^ (a - 1) * Real.exp (-x)) / Real.Gamma a
  refine ⟨B, ?_, ?_⟩
  · exact div_pos (mul_pos (Real.rpow_pos_of_pos hx _)
      (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))) hΓ
  · rw [hfin.deriv]
    simp only [B, A, X, ofReal_div, ofReal_mul, Complex.ofReal_cpow hx.le,
      ofReal_neg, ofReal_sub, ofReal_one, Complex.Gamma_ofReal, ofReal_exp]

/-- Imaginary part of the inverse positive phase. -/
private theorem inverse_positive_phase_im {e : OpenPartialHomeomorph ℂ ℂ} {a c : ℝ}
    (hc : 0 < c) (he₀ : e.symm 0 = (a : ℂ))
    (hd : HasDerivAt e.symm ((c : ℂ)⁻¹) 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (e.symm (I * t)).im := by
  have heq : HasDerivAt (fun z : ℂ => -I * e.symm (I * z)) ((c : ℂ)⁻¹) 0 := by
    have h₀ : HasDerivAt e.symm ((c : ℂ)⁻¹) ((fun z : ℂ => I * id z) 0) := by
      simpa only [id_eq, mul_zero] using hd
    have h' := (h₀.comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul I)).const_mul (-I)
    have hI : -I * I = 1 := by rw [neg_mul, ← pow_two, I_sq, neg_neg]
    refine h'.congr_deriv ?_
    rw [mul_one, mul_comm ((c : ℂ)⁻¹) I, ← mul_assoc, hI, one_mul]
  have him := heq.real_of_complex
  have hm : HasDerivAt (fun t : ℝ => (e.symm (I * t)).im) c⁻¹ 0 := by
    simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, I_re, I_im, neg_zero,
      neg_one_mul, zero_mul, zero_sub, neg_neg, ← ofReal_inv, ofReal_re] using him
  have ht := (hasDerivAt_iff_tendsto_slope.mp hm).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
      fun t ht => by simpa using ht.ne'))
  have hpos := (tendsto_order.1 ht).1 0 (inv_pos.mpr hc)
  filter_upwards [hpos, self_mem_nhdsWithin] with t hs ht
  have hreal : (e.symm (I * (0 : ℝ))).im = 0 := by
    rw [ofReal_zero, mul_zero, he₀, ofReal_im]
  rw [slope_def_field, sub_zero, hreal, sub_zero] at hs
  rwa [← zero_div t, div_lt_div_iff_of_pos_right ht] at hs

/-- Analyticity of the divided difference in the parameter. -/
private theorem analyticAt_parameter_secant {a x : ℂ} {χ : ℂ → ℂ}
    (hχ : AnalyticAt ℂ χ a) (hχ0 : χ a = x) :
    AnalyticAt ℂ (fun z => dslope (tricomiIncompleteGamma z) x (χ z)) a := by
  let G : ℂ × ℂ → ℂ := fun p => dslope (tricomiIncompleteGamma p.1) x p.2
  have hG : AnalyticAt ℂ G (a, x) := by
    apply analyticOnNhd_dslope_snd
      (F := fun p : ℂ × ℂ => tricomiIncompleteGamma p.1 p.2) (c := x) _ (a, x) (mem_univ _)
    intro p _
    exact analyticAt_tricomiIncompleteGamma_joint p
  let graph : ℂ → ℂ × ℂ := fun z => (z, χ z)
  have hgraph : AnalyticAt ℂ graph a := analyticAt_id.prod hχ
  have he : graph a = (a, x) := Prod.ext rfl hχ0
  have hh : AnalyticAt ℂ (G ∘ graph) a := hG.comp_of_eq hgraph he
  exact hh.congr (Eventually.of_forall fun _ => rfl)

/-- Existence of a local argument phase. -/
private theorem exists_argument_phase {a x : ℝ} (hx : 0 < x) (hΓ : 0 < Real.Gamma a)
    (ha : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ))
    (hzero : tricomiIncompleteGamma a x = 0)
    (hfirst : deriv (fun b : ℂ => tricomiIncompleteGamma b x) a = 0)
    {D : ℝ} (hD : 0 < D)
    (hsecond : iteratedDeriv 2 (fun b : ℂ => tricomiIncompleteGamma b x) a = D) :
    ∃ c : ℝ, 0 < c ∧ ∃ w : ℂ → ℂ, AnalyticAt ℂ w (a : ℂ) ∧ w a = 0 ∧
      HasDerivAt w (c : ℂ) (a : ℂ) ∧
        ∀ᶠ z in 𝓝 (a : ℂ), tricomiIncompleteGamma z ((x : ℂ) - w z ^ 2) = 0 := by
  let A : ℂ := a
  let X : ℂ := x
  let F : ℂ × ℂ → ℂ := fun p => tricomiIncompleteGamma p.1 p.2
  obtain ⟨B, hB, hArg⟩ := deriv_argument_at_parameter_zero hx hΓ ha hzero
  have hF (p : ℂ × ℂ) : AnalyticAt ℂ F p := analyticAt_tricomiIncompleteGamma_joint p
  have hArg' : deriv (fun z => F (A, z)) X ≠ 0 :=
    hArg ▸ ofReal_ne_zero.mpr hB.ne'
  obtain ⟨χ, hχ, hχ0, hχz, _⟩ :=
    (hF (A, X)).exists_analyticAt_eventually_eq_zero_iff hzero hArg'
  have hχ0' : χ A = X := hχ0
  let U : ℂ → ℂ := fun z => F (z, X)
  have hU : AnalyticAt ℂ U A :=
    (hF (A, X)).comp_of_eq
      (show AnalyticAt ℂ (fun z : ℂ => (z, X)) A from analyticAt_id.prod analyticAt_const) rfl
  have hfirstU : iteratedDeriv 1 U A = 0 := by rw [iteratedDeriv_one]; exact hfirst
  have hsecondU : iteratedDeriv 2 U A = (D : ℂ) := hsecond
  obtain ⟨E, hE, hEeq⟩ := Complex.exists_sub_eq_pow_mul_of_iteratedDeriv
    (m := 2) (c := (D : ℂ) / 2) hU (by decide)
    (by intro k hk hk'; interval_cases k; exact hfirstU)
    (by rw [hsecondU, Nat.factorial_two, Nat.cast_ofNat])
  let g : ℂ → ℂ := fun z => (D : ℂ) / 2 + (z - A) * E (z - A)
  have hg : AnalyticAt ℂ g A := by
    have haff : AnalyticAt ℂ (fun z => z - A) A := analyticAt_id.sub analyticAt_const
    have hh := hE.comp_of_eq haff (sub_self A)
    exact analyticAt_const.add (haff.mul hh)
  have hg_eq : ∀ᶠ z in 𝓝 A, F (z, X) = (z - A) ^ 2 * g z := by
    have hcont : ContinuousAt (fun z : ℂ => z - A) A := by fun_prop
    have ht : Tendsto (fun z : ℂ => z - A) (𝓝 A) (𝓝 0) := by
      simpa only [sub_self] using hcont.tendsto
    filter_upwards [ht.eventually hEeq] with z hz
    change U (A + (z - A)) - U A = (z - A) ^ 2 * g z at hz
    rw [show A + (z - A) = z by ring, show U A = 0 from hzero, sub_zero] at hz
    exact hz
  let b : ℂ → ℂ := fun z => dslope (fun w => F (z, w)) X (χ z)
  have hb : AnalyticAt ℂ b A := analyticAt_parameter_secant hχ hχ0'
  have hb0 : b A = B := by
    dsimp [b]
    rw [hχ0', dslope_same]
    exact hArg
  have hb_ne : b A ≠ 0 := by rw [hb0, ofReal_ne_zero]; exact hB.ne'
  let P : ℂ → ℂ := fun z => g z / b z
  have hP : AnalyticAt ℂ P A := hg.div hb hb_ne
  let c : ℝ := Real.sqrt ((D / 2) / B)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hP0 : P A = (((D / 2) / B : ℝ) : ℂ) := by simp [P, g, hb0]
  have hPslit : P A ∈ slitPlane := by rw [hP0]; exact Or.inl (by simp; positivity)
  let S : ℂ → ℂ := fun z => P z ^ (1 / 2 : ℂ)
  have hS : AnalyticAt ℂ S A := hP.cpow analyticAt_const hPslit
  have hS0 : S A = (c : ℂ) := by
    rw [show S A = P A ^ (1 / 2 : ℂ) from rfl, hP0, show c = ((D / 2) / B) ^ (1 / 2 : ℝ)
      by dsimp [c]; rw [Real.sqrt_eq_rpow]]
    have h := (Complex.ofReal_cpow (x := (D / 2) / B) (by positivity) (1 / 2)).symm
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using h
  let w : ℂ → ℂ := fun z => (z - A) * S z
  have hw : AnalyticAt ℂ w A := (analyticAt_id.sub analyticAt_const).mul hS
  have hw0 : w A = 0 := by simp [w]
  have hwD : HasDerivAt w (c : ℂ) A := by
    have h := ((hasDerivAt_id A).sub_const A).mul hS.differentiableAt.hasDerivAt
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [id_eq, hS0, sub_self, zero_mul, one_mul, add_zero]
  have hSq : ∀ᶠ z in 𝓝 A, χ z = X - w z ^ 2 := by
    have hbne : ∀ᶠ z in 𝓝 A, b z ≠ 0 := hb.continuousAt.eventually_ne hb_ne
    filter_upwards [hχz, hg_eq, hbne] with z hz hz' hbz
    have hsub := sub_smul_dslope (fun u => F (z, u)) X (χ z)
    change (χ z - X) * b z = F (z, χ z) - F (z, X) at hsub
    rw [hz, hz', zero_sub] at hsub
    have hpow : (S z) ^ 2 = P z := by
      dsimp [S]
      rw [← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num, cpow_one]
    change χ z = X - ((z - A) * S z) ^ 2
    rw [mul_pow, hpow]
    change χ z = X - (z - A) ^ 2 * (g z / b z)
    have hq := (eq_div_iff hbz).mpr hsub
    calc
      χ z = X + (χ z - X) := by ring
      _ = _ := by rw [hq]; ring
  refine ⟨c, hc, w, hw, hw0, hwD, ?_⟩
  filter_upwards [hSq, hχz] with z hq hz
  change F (z, X - w z ^ 2) = 0
  rw [← hq]
  exact hz

/-- At a positive-argument double parameter zero with positive second real derivative, the
real argument increasing past coalescence gives a continuous branch of upper-half-plane zeros. -/
theorem exists_upper_parameter_zero_branch {a x : ℝ} (hx : 0 < x) (hΓ : 0 < Real.Gamma a)
    (ha : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ))
    (hzero : tricomiIncompleteGamma a x = 0)
    (hfirst : deriv (fun b : ℂ => tricomiIncompleteGamma b x) a = 0)
    {D : ℝ} (hD : 0 < D)
    (hsecond : iteratedDeriv 2 (fun b : ℂ => tricomiIncompleteGamma b x) a = D) :
    ∃ δ > 0, ∃ f : ℝ → ℂ, ContinuousOn f (Icc x (x + δ)) ∧ f x = a ∧
      ∀ y ∈ Ioc x (x + δ), 0 < (f y).im ∧ tricomiIncompleteGamma (f y) y = 0 := by
  let A : ℂ := a
  let X : ℂ := x
  obtain ⟨c, hc, w, hw, hw0, hwD, hWeq⟩ := exists_argument_phase hx hΓ ha hzero hfirst hD hsecond
  let dom : Set ℂ := {z | tricomiIncompleteGamma z (X - w z ^ 2) = 0}
  have hdom : dom ∈ 𝓝 A := hWeq
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 (c : ℂ) (ofReal_ne_zero.mpr hc.ne'))
  have hL : fderiv ℂ w A = L := by
    rw [hwD.hasFDerivAt.fderiv]
    ext
    simp [L, mul_comm]
  obtain ⟨e, he, heA, heSub, _, heInv⟩ := hw.exists_openPartialHomeomorph hL hdom
  have he0 : e A = 0 := (congrFun he A).trans hw0
  have ht0 : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source heA
  have hei : e.symm 0 = A := he0 ▸ e.left_inv heA
  have hInvD : HasDerivAt e.symm ((c : ℂ)⁻¹) 0 := by
    have hh := (heInv 0 ht0).differentiableAt.hasDerivAt
    have hd : HasDerivAt w (c : ℂ) (e.symm 0) := by rw [hei]; exact hwD
    have hcomp := hd.comp 0 hh
    have hiden : HasDerivAt (fun z => w (e.symm z)) 1 0 := by
      apply (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds ht0] with z hz
      have hh := e.right_inv hz
      change w (e.symm z) = z
      exact he ▸ hh
    have hcoef := hcomp.unique hiden
    refine hh.congr_deriv ?_
    rw [← one_div, eq_div_iff (ofReal_ne_zero.mpr hc.ne'), mul_comm]
    exact hcoef
  have him := inverse_positive_phase_im hc hei hInvD
  have htarg : ∀ᶠ t : ℝ in 𝓝[>] 0, I * t ∈ e.target := by
    have hcont : ContinuousAt (fun t : ℝ => I * (t : ℂ)) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (e.open_target.mem_nhds (by simpa using ht0)))
  obtain ⟨ε, hε, hNear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (him.and htarg)
  let δ := ε ^ 2
  have hδ : 0 < δ := sq_pos_of_pos hε
  let phase : ℝ → ℂ := fun y => I * (Real.sqrt (y - x) : ℂ)
  let f : ℝ → ℂ := fun y => e.symm (phase y)
  have hmap (y : ℝ) (hy : y ∈ Ioc x (x + δ)) :
      0 < (f y).im ∧ phase y ∈ e.target := by
    apply hNear
    refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr hy.1), ?_⟩
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by linarith [hy.2])
  have hphase0 : phase x = 0 := by simp [phase]
  have hF0 : f x = a := by rw [show f x = e.symm (phase x) from rfl, hphase0, hei]
  have hFcont : ContinuousOn f (Icc x (x + δ)) := by
    have hpc : Continuous phase := by unfold phase; fun_prop
    apply e.symm.continuousOn.comp hpc.continuousOn
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy'
    · change phase x ∈ e.target
      rw [hphase0]
      exact ht0
    · exact (hmap y ⟨hy', hy.2⟩).2
  refine ⟨δ, hδ, f, hFcont, hF0, fun y hy => ⟨(hmap y hy).1, ?_⟩⟩
  have hphase := (hmap y hy).2
  have hz : f y ∈ e.source := e.map_target hphase
  have hp := heSub hz
  have heq : w (f y) = phase y := by simpa only [← he, f] using e.right_inv hphase
  change tricomiIncompleteGamma (f y) (X - w (f y) ^ 2) = 0 at hp
  have hχy : X - w (f y) ^ 2 = (y : ℂ) := by
    rw [heq]
    change X - (I * (Real.sqrt (y - x) : ℂ)) ^ 2 = (y : ℂ)
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hy.1.le), ofReal_sub]
    unfold X
    ring
  rwa [hχy] at hp

end DLMF.Confluent.IncompleteGammaZeros
