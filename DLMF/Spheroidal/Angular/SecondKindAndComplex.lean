/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.Ferrers
public import DLMF.Legendre.Basic.Associated
import DLMF.Spheroidal.Angular.FirstKind
import DLMF.Spheroidal.FerrersTools
import DLMF.Spheroidal.FerrersProperties
import DLMF.Spheroidal.CutPlaneSolutions
import DLMF.Spheroidal.Existence
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Continuation.BoundaryValues
import DLMF.Spheroidal.Basic.Equation
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Second-kind and complex angular spheroidal functions

The functions `Qs` on `(-1, 1)` and the complex continuations `PsC`, `QsC`
satisfy the equations, Wronskians, Legendre limits and boundary relations of
DLMF §§30.5–30.6, with Flammer's normalization from §30.1.

## Main results

* `spheroidalQs_gamma_zero`.
* `wronskian_spheroidalPs_spheroidalQs`.
* `spheroidalPsC_gamma_zero`.
* `tendsto_spheroidalQsC_boundary_upper`.
-/

public noncomputable section

open Complex Set Filter MeasureTheory DLMF.Legendre
open scoped Topology Real Nat

namespace DLMF.Spheroidal

/-- `𝖰s^m_n(x, γ²)` solves 30.2.1 on `(-1, 1)` with `μ = m`, `λ = λ^m_n(γ²)` (DLMF 30.5.1).
Proved from `exists_isSpheroidalQs`. -/
@[dlmf 30.5.E1]
theorem Real.isSpheroidalSolution_spheroidalQs {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) :
    DLMF.Spheroidal.Real.IsSpheroidalSolution (spheroidalEigenvalue n m γ2) γ2 m
      (fun x => spheroidalQs n m x γ2) :=
  (spheroidalQs_spec hmn γ2 hf).ode

/-- **Parity** (DLMF 30.5.2): `𝖰s^m_n(-x, γ²) = (-1)^{n-m+1} 𝖰s^m_n(x, γ²)` on `(-1, 1)`.
Proved from the characterization (`exists_isSpheroidalQs`). -/
@[dlmf 30.5.E2]
theorem spheroidalQs_neg {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    spheroidalQs n m (-x) γ2 = (-1) ^ (n - m + 1) * spheroidalQs n m x γ2 :=
  (spheroidalQs_spec hmn γ2 hf).parity x hx

/-! #### Proof of the Legendre limit 30.5.3 -/

/-- `𝖯^m_N(x)` is real for `-1 < x < 1`. -/
private lemma im_ferrersP_natCast (N m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (ferrersP N m x).im = 0 := by
  have := ferrersP_real (N : ℝ) (m : ℝ) hx
  simpa using this

/-- `∫ 𝖯^m_n 𝖯^m_ν` over `(-1, 1)` for integer degrees, through `P^{(m)}`. -/
private lemma integral_re_ferrersP_mul_re_ferrersP {m n ν : ℕ} (hn : m ≤ n) :
    ∫ x in (-1 : ℝ)..1, (ferrersP n m x).re * (ferrersP ν m x).re =
      if n = ν then 2 * ((n + m).factorial : ℝ) / ((2 * n + 1) * (n - m).factorial) else 0 := by
  rw [← integral_weight_mul_jet_mul_jet hn ν]
  apply intervalIntegral_neg_one_one_congr_Ioo
  intro x hx
  have h := congrArg Complex.re (OrthogonalityIntegrals.ferrersP_mul n ν m hx)
  rw [jet_ofReal_eq_re n m x, jet_ofReal_eq_re ν m x,
    show ((1 : ℂ) - (x : ℂ) ^ 2) ^ m = (((1 - x ^ 2) ^ m : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_mul, ← ofReal_mul, ofReal_re, Complex.mul_re, im_ferrersP_natCast n m hx,
    im_ferrersP_natCast ν m hx, mul_zero, sub_zero] at h
  exact h

/-- `𝖯s^m_n(x, 0) = 𝖯^m_n(x)` (real form). -/
private lemma spheroidalPs_gamma_zero_eq_re {n m : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    spheroidalPs n m x 0 = (ferrersP n m x).re := by
  rw [← spheroidalPs_gamma_zero hmn hx, ofReal_re]

/-- **The coefficients at `γ = 0`**: `a^m_{n,k}(0) = δ_{k,0}`. -/
private lemma spheroidalCoeff_gamma_zero {n m : ℕ} (hmn : m ≤ n) (k : ℤ) :
    spheroidalCoeff n m 0 k = if k = 0 then 1 else 0 := by
  unfold spheroidalCoeff
  by_cases h1 : -(((n - m) / 2 : ℕ) : ℤ) ≤ k
  · simp only [h1, ↓reduceIte]
    unfold spheroidalCoeffMain
    obtain ⟨ν, hν⟩ : ∃ ν : ℕ, (ν : ℤ) = n + 2 * k := ⟨(n + 2 * k).toNat, by omega⟩
    have hc : ((n : ℂ) + 2 * (k : ℂ)) = (ν : ℂ) := by exact_mod_cast hν.symm
    have hI : ∫ x in (-1 : ℝ)..1, spheroidalPs n m x 0 * (ferrersP ((n : ℂ) + 2 * (k : ℂ))
        m x).re = if n = ν then 2 * ((n + m).factorial : ℝ) /
          ((2 * n + 1) * (n - m).factorial) else 0 := by
      rw [← integral_re_ferrersP_mul_re_ferrersP hmn]
      apply intervalIntegral_neg_one_one_congr_Ioo
      intro x hx
      rw [hc, spheroidalPs_gamma_zero_eq_re hmn hx]
    rw [hI]
    by_cases hk : k = 0
    · subst hk
      have hnν : n = ν := by omega
      subst hnν
      have h1' : ((n : ℤ) - m + 2 * (0 : ℤ)).toNat = n - m := by omega
      have h2' : ((n : ℤ) + m + 2 * (0 : ℤ)).toNat = n + m := by omega
      rw [h1', h2']
      have hf1 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((n + m).factorial : ℝ) ≠ 0 := by positivity
      have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      simp only [zpow_zero, Int.cast_zero, mul_zero, add_zero, one_mul, ↓reduceIte]
      field_simp
    · simp only [show n ≠ ν by omega, hk, ↓reduceIte, mul_zero]
  · simp only [h1, ↓reduceIte, show k ≠ 0 by omega]
    by_cases h2 : -(((n + m) / 2 : ℕ) : ℤ) ≤ k
    · simp only [h2, ↓reduceIte]
      have hF : spheroidalFwd n m 0 ((n + m) / 2 - (n - m) / 2 + 1) = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, (n + m) / 2 - (n - m) / 2 + 1 = j + 2 :=
          ⟨(n + m) / 2 - (n - m) / 2 - 1, by omega⟩
        rw [hj, spheroidalFwd]
        simp [spheroidalRecurrenceC]
      rw [hF, div_zero]
    · simp only [h2, ↓reduceIte]

/-- `A^m_n(0) = 1`. -/
private lemma spheroidalA_gamma_zero {n m : ℕ} (hmn : m ≤ n) : spheroidalA n m 0 = 1 := by
  unfold spheroidalA
  simp_rw [spheroidalCoeff_gamma_zero hmn]
  rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
  simp

/-- `A^{-m}_n(0) = 1`. -/
private lemma spheroidalANeg_gamma_zero {n m : ℕ} (hmn : m ≤ n) : spheroidalANeg n m 0 = 1 := by
  unfold spheroidalANeg
  rw [tsum_eq_single 0 (fun k hk => by
    unfold spheroidalCoeffNeg
    split_ifs <;> simp [spheroidalCoeff_gamma_zero hmn, hk])]
  unfold spheroidalCoeffNeg
  simp only [Left.neg_nonpos_iff, Nat.cast_nonneg, ↓reduceIte, spheroidalCoeff_gamma_zero hmn,
    zpow_zero, one_mul, mul_one]
  have h1' : ((n : ℤ) - m + 2 * (0 : ℤ)).toNat = n - m := by omega
  have h2' : ((n : ℤ) + m + 2 * (0 : ℤ)).toNat = n + m := by omega
  rw [h1', h2']
  have hf1 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((n + m).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Solutions of 30.2.1 on `(-1, 1)` in second-order form `f'' = p f' + q f`. -/
private lemma Real.isSpheroidalSolution_hasDerivAt_deriv {lam γ2 μ : ℝ} {f : ℝ → ℝ}
    (hf : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ f) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f)
      ((2 * t / (1 - t ^ 2)) • deriv f t +
        (-(lam + γ2 * (1 - t ^ 2) - μ ^ 2 / (1 - t ^ 2)) / (1 - t ^ 2)) • f t) t := by
  intro t ht
  refine ⟨(hf.differentiableAt t ht).hasDerivAt, ?_⟩
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hW := hf.hasDerivAt t ht
  have hs : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_sub 1
  have hq := hW.div hs h1.ne'
  have hev : (fun s => (1 - s ^ 2) * deriv f s / (1 - s ^ 2)) =ᶠ[𝓝 t] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
    have : 1 - s ^ 2 ≠ 0 := by nlinarith [hs'.1, hs'.2]
    field_simp
  refine (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [smul_eq_mul]
  field_simp
  ring

/-- **Uniqueness** for 30.2.1 on `(-1, 1)`: two solutions with the same value and derivative at a
point of `(-1, 1)` coincide there. -/
private lemma Real.isSpheroidalSolution_eqOn_of_eq_of_deriv_eq {lam γ2 μ : ℝ} {f g : ℝ → ℝ}
    (hf : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ f)
    (hg : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ g) {x0 : ℝ} (hx0 : x0 ∈ Ioo (-1 : ℝ) 1)
    (h0 : f x0 = g x0) (h1 : deriv f x0 = deriv g x0) : EqOn f g (Ioo (-1 : ℝ) 1) := by
  have hp : ContinuousOn (fun t : ℝ => 2 * t / (1 - t ^ 2)) (Ioo (-1 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by nlinarith [ht.1, ht.2]
  have hq : ContinuousOn (fun t : ℝ => -(lam + γ2 * (1 - t ^ 2) - μ ^ 2 / (1 - t ^ 2)) /
      (1 - t ^ 2)) (Ioo (-1 : ℝ) 1) := by
    have hne : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 ≠ 0 := fun t ht => by nlinarith [ht.1, ht.2]
    refine ContinuousOn.div ?_ (by fun_prop) hne
    exact ((continuousOn_const.add (continuousOn_const.mul (by fun_prop))).sub
      (continuousOn_const.div (by fun_prop) hne)).neg
  exact (ODE.eqOn_of_linear_ode isOpen_Ioo ordConnected_Ioo hx0 hp hq
      (DLMF.Spheroidal.Real.isSpheroidalSolution_hasDerivAt_deriv hf)
    (DLMF.Spheroidal.Real.isSpheroidalSolution_hasDerivAt_deriv hg) h0 h1).1

/-- Solutions of 30.2.1 on `(-1, 1)` form a vector space: `f + c g` is a solution. -/
private lemma Real.isSpheroidalSolution_add_mul {lam γ2 μ : ℝ} {f g : ℝ → ℝ}
    (hf : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ f)
    (hg : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ g) (c : ℝ) :
    DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ (fun x => f x + c * g x) := by
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun x => f x + c * g x) t = deriv f t + c * deriv g t :=
    fun t ht => ((hf.differentiableAt t ht).hasDerivAt.add
      ((hg.differentiableAt t ht).hasDerivAt.const_mul c)).deriv
  refine ⟨fun t ht => ((hf.differentiableAt t ht).add
    ((hg.differentiableAt t ht).const_mul c)), fun t ht => ?_⟩
  have h := (hf.hasDerivAt t ht).add ((hg.hasDerivAt t ht).const_mul c)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [hd s hs, Pi.add_apply]
  ring

/-- **Uniqueness of `𝖰s`**: two functions with the characterization `IsSpheroidalQs` agree on
`(-1, 1)` (their difference is a multiple of `𝖯s` of the wrong parity). -/
private lemma isSpheroidalQs_eqOn {n m : ℕ} (hmn : m ≤ n) {γ2 : ℝ} {f g : ℝ → ℝ}
    (hf : IsSpheroidalQs n m γ2 f) (hg : IsSpheroidalQs n m γ2 g) :
    EqOn f g (Ioo (-1 : ℝ) 1) := by
  set P : ℝ → ℝ := fun t => spheroidalPs n m t γ2 with hP
  have hPs := DLMF.Spheroidal.Real.isSpheroidalSolution_spheroidalPs hmn γ2
  obtain ⟨x0, hx0, hP0⟩ : ∃ x0 ∈ Ioo (-1 : ℝ) 1, P x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := integral_spheroidalPs_sq hmn γ2
    rw [intervalIntegral_neg_one_one_congr_Ioo (f₂ := fun _ => (0 : ℝ)) (fun x hx => by
      rw [show spheroidalPs n m x γ2 = 0 from hcon x hx]; ring)] at h
    have : (0 : ℝ) < 2 / (2 * n + 1) * (((n + m).factorial : ℝ) / (n - m).factorial) := by
      positivity
    rw [intervalIntegral.integral_zero] at h
    linarith
  set c := (f x0 - g x0) / P x0 with hc
  have hcP : c * P x0 = f x0 - g x0 := by simp only [hc]; field_simp
  clear_value c
  have hG := DLMF.Spheroidal.Real.isSpheroidalSolution_add_mul hg.ode hPs c
  have hdG : deriv (fun x => g x + c * P x) x0 = deriv g x0 + c * deriv P x0 :=
    ((hg.ode.differentiableAt x0 hx0).hasDerivAt.add
      ((hPs.differentiableAt x0 hx0).hasDerivAt.const_mul c)).deriv
  have hW := (hf.wronskian x0 hx0).trans (hg.wronskian x0 hx0).symm
  change P x0 * deriv f x0 - deriv P x0 * f x0 = P x0 * deriv g x0 - deriv P x0 * g x0 at hW
  have hfG : EqOn f (fun x => g x + c * P x) (Ioo (-1 : ℝ) 1) := by
    refine DLMF.Spheroidal.Real.isSpheroidalSolution_eqOn_of_eq_of_deriv_eq hf.ode hG hx0
        (by show f x0 = g x0 + c * P x0; linarith) ?_
    rw [hdG]
    have : P x0 * (deriv f x0 - deriv g x0 - c * deriv P x0) = 0 := by
      linear_combination hW - deriv P x0 * hcP
    have := (mul_eq_zero.mp this).resolve_left hP0
    linarith
  have hc0 : c = 0 := by
    have hm : -x0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
    have e1 := hfG hx0
    have e2 := hfG hm
    have p1 := hf.parity x0 hx0
    have p2 := hg.parity x0 hx0
    have p3 : P (-x0) = (-1) ^ (n - m) * P x0 := spheroidalPs_neg hmn x0 γ2
    simp only at e1 e2
    rw [p1, p2, p3] at e2
    have hs : ((-1 : ℝ) ^ (n - m + 1)) = -(-1) ^ (n - m) := by rw [pow_succ]; ring
    rw [hs] at e2
    have h2 : (-1 : ℝ) ^ (n - m) * (2 * c * P x0) = 0 := by
      linear_combination -((-1) ^ (n - m) * e1 + e2)
    have hne : ((-1 : ℝ) ^ (n - m)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have := (mul_eq_zero.mp h2).resolve_left hne
    have := (mul_eq_zero.mp this).resolve_right hP0
    linarith
  intro x hx
  rw [hfG hx, hc0]
  simp

/-- The real part of a real-valued Ferrers solution solves 30.2.1 with `γ = 0`. -/
private lemma Real.isSpheroidalSolution_re_of_isFerrersSolution {ν μ : ℝ} {F : ℝ → ℂ}
    (hF : IsFerrersSolution ν μ F) :
    DLMF.Spheroidal.Real.IsSpheroidalSolution (ν * (ν + 1)) 0 μ (fun x => (F x).re) := by
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => (F t).re) (deriv F x).re x :=
    fun x hx => by
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hF x hx).1.hasDerivAt
  refine ⟨fun x hx => (hd x hx).differentiableAt, fun x hx => ?_⟩
  obtain ⟨-, f2, hf2, heq⟩ := hF x hx
  have h2 : HasDerivAt (fun t => (deriv F t).re) f2.re x := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf2
  have hs : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_sub 1
  have hev : (fun t => (1 - t ^ 2) * deriv (fun t => (F t).re) t) =ᶠ[𝓝 x]
      (fun t => (1 - t ^ 2) * (deriv F t).re) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [(hd t ht).deriv]
  refine ((hs.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
  have e3 : ((ν : ℂ) * ((ν : ℂ) + 1) - (μ : ℂ) ^ 2 / (1 - (x : ℂ) ^ 2)) =
      ((ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  have e1 : (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) := by push_cast; rfl
  rw [e3, e1, e2] at heq
  have h := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h
  linear_combination h

/-- `𝖰^m_n` solves the Ferrers equation. -/
private lemma isFerrersSolution_ferrersQ (ν μ : ℂ) : IsFerrersSolution ν μ (ferrersQ ν μ) :=
  ((ferrersEven_isFerrersSolution ν μ).add_smul (ferrersOdd_isFerrersSolution ν μ) _ _).congr
    (ferrersQ_eqOn_even_odd ν μ).symm

/-- `𝖯^μ_ν` solves the Ferrers equation (regular case). -/
private lemma isFerrersSolution_ferrersP {ν μ : ℂ} (h : LegendreQRegular ν μ) :
    IsFerrersSolution ν μ (ferrersP ν μ) :=
  ((ferrersEven_isFerrersSolution ν μ).add_smul (ferrersOdd_isFerrersSolution ν μ) _ _).congr
    (ferrersP_regular_eqOn h).symm

/-- `𝖰^m_n` is regular for integer `n, m ≥ 0`. -/
private lemma legendreQRegular_natCast (n m : ℕ) : LegendreQRegular (n : ℂ) (m : ℂ) := by
  intro k h
  have := congrArg Complex.re h
  simp at this
  have h1 : (0 : ℝ) ≤ n + m := by positivity
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- **The Legendre limit** (DLMF 30.5.3): `𝖰s^m_n(x, 0) = 𝖰^m_n(x)` on `(-1, 1)`.
Proved: at `γ = 0`, `a^m_{n,k} = δ_{k0}` and `A^{±m}_n = 1`, so `𝖰^m_n` satisfies the
characterization `IsSpheroidalQs`, which determines `𝖰s` on `(-1, 1)`
(`isSpheroidalQs_eqOn`). -/
@[dlmf 30.5.E3]
theorem spheroidalQs_gamma_zero {n m : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (spheroidalQs n m x 0 : ℂ) = ferrersQ n m x := by
  have hreg := legendreQRegular_natCast n m
  have hQim : ∀ y ∈ Ioo (-1 : ℝ) 1, (ferrersQ n m y).im = 0 := fun y hy => by
    have := ferrersQ_real (n : ℝ) (m : ℝ) hy
    simpa using this
  set f₀ : ℝ → ℝ := fun y => if y ∈ Ioo (-1 : ℝ) 1 then (ferrersQ n m y).re else 0 with hf₀
  have hf₀I : ∀ y ∈ Ioo (-1 : ℝ) 1, f₀ y = (ferrersQ n m y).re := fun y hy => by
    simp only [hf₀, hy, ↓reduceIte]
  have hQsol : IsFerrersSolution ((n : ℝ) : ℂ) ((m : ℝ) : ℂ) (ferrersQ n m) := by
    simpa using isFerrersSolution_ferrersQ (n : ℂ) (m : ℂ)
  have hPsol : IsFerrersSolution (n : ℂ) (m : ℂ) (ferrersP n m) := isFerrersSolution_ferrersP hreg
  have hdQ : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv f₀ y = (deriv (ferrersQ n m) y).re := by
    intro y hy
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hQsol y hy).1.hasDerivAt
    refine HasDerivAt.deriv ?_
    refine (h.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    simp [hf₀I t ht]
  have hdP : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv (fun t => spheroidalPs n m t 0) y =
      (deriv (ferrersP n m) y).re := by
    intro y hy
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hPsol y hy).1.hasDerivAt
    refine HasDerivAt.deriv ?_
    refine (h.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    simp [spheroidalPs_gamma_zero_eq_re hmn ht]
  have hQs : IsSpheroidalQs n m 0 f₀ := by
    refine ⟨?_, fun y hy => ?_, fun y hy => ?_, fun y hy => by simp only [hf₀, hy, ↓reduceIte]⟩
    · rw [spheroidalEigenvalue_gamma_zero hmn]
      exact DLMF.Spheroidal.Real.IsSpheroidalSolution.congr
          (DLMF.Spheroidal.Real.isSpheroidalSolution_re_of_isFerrersSolution hQsol)
        (fun y hy => (hf₀I y hy).symm)
    · have hy' : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hf₀I _ hy', hf₀I _ hy, ferrersQ_neg_of_add_eq_nat (N := n + m) (by push_cast; ring) y,
        show ((-1 : ℂ) ^ (n + m + 1)) = (((-1 : ℝ) ^ (n - m + 1) : ℝ) : ℂ) by
          rw [show n + m + 1 = (n - m + 1) + 2 * m by omega, pow_add, pow_mul]; push_cast; ring,
        re_ofReal_mul]
    · rw [hdQ y hy, hdP y hy, hf₀I y hy, spheroidalPs_gamma_zero_eq_re hmn hy,
          spheroidalA_gamma_zero hmn,
        spheroidalANeg_gamma_zero hmn, mul_one, mul_one]
      have hW := wronskian_ferrersP_ferrersQ (n : ℂ) (m : ℂ) hreg hy
      unfold ODE.wronskian at hW
      have hG1 : Complex.Gamma ((n : ℂ) + m + 1) = ((n + m).factorial : ℂ) := by
        rw [← Complex.Gamma_nat_eq_factorial]; push_cast; ring_nf
      have hG2 : Complex.Gamma ((n : ℂ) - m + 1) = ((n - m).factorial : ℂ) := by
        rw [← Complex.Gamma_nat_eq_factorial, Nat.cast_sub hmn]
      rw [hG1, hG2, show (((n + m).factorial : ℂ) / (((n - m).factorial : ℂ) * (1 - (y : ℂ) ^ 2)))
        = ((((n + m).factorial : ℝ) / ((1 - y ^ 2) * (n - m).factorial) : ℝ) : ℂ) by
          push_cast; ring] at hW
      have h := congrArg Complex.re hW
      rw [ofReal_re, Complex.sub_re, Complex.mul_re, Complex.mul_re,
        im_ferrersP_natCast n m hy, hQim y hy, zero_mul, zero_mul, sub_zero, sub_zero] at h
      linarith
  have hex : ∃ f, IsSpheroidalQs n m 0 f := ⟨f₀, hQs⟩
  have hu := isSpheroidalQs_eqOn hmn hex.choose_spec hQs hx
  simp only [spheroidalQs, hex, ↓reduceDIte]
  rw [hu, hf₀I x hx]
  exact Complex.ext (by simp) (by simp [hQim x hx])

/-- **Wronskian** (DLMF 30.5.4): `𝒲{𝖯s^m_n, 𝖰s^m_n} = (n+m)!/((1-x²)(n-m)!) A^m_n A^{-m}_n`.
Proved from the characterization (`exists_isSpheroidalQs`). -/
@[dlmf 30.5.E4]
theorem wronskian_spheroidalPs_spheroidalQs {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    spheroidalPs n m x γ2 * deriv (fun t => spheroidalQs n m t γ2) x -
        deriv (fun t => spheroidalPs n m t γ2) x * spheroidalQs n m x γ2 =
      ((n + m).factorial : ℝ) / ((1 - x ^ 2) * (n - m).factorial) *
        spheroidalA n m γ2 * spheroidalANeg n m γ2 :=
  (spheroidalQs_spec hmn γ2 hf).wronskian x hx

/-- **Nonvanishing** (DLMF 30.5.4, 30.11.4): `A^m_n(γ²) A^{-m}_n(γ²) ≠ 0` (when `𝖰s` exists). -/
@[dlmf 30.5.E4, dlmf 30.11.E4]
theorem spheroidalA_mul_spheroidalANeg_ne_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) :
    spheroidalA n m γ2 * spheroidalANeg n m γ2 ≠ 0 := by
  sorry

/-! ### Functions of complex argument (§30.6) -/

/-- **`𝑃s^m_n(z, γ²)` is analytic on `ℂ ∖ (-∞, 1]`** (DLMF 30.6.1). Proved. -/
@[dlmf 30.6.E1]
theorem differentiableOn_spheroidalPsC {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    DifferentiableOn ℂ (fun z => spheroidalPsC n m z γ2) spheroidalCutPlane := by
  intro z hz
  have hz1 : z - 1 ∈ slitPlane := hz
  have hz2 : z + 1 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz1 ⊢
    rcases hz1 with h | h
    · left; simp at h ⊢; linarith
    · right; simpa using h
  have hG := (spheroidalPsFactor_spec hmn γ2).factor.differentiable
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold spheroidalPsC
  refine (((differentiableAt_const _).mul ?_).mul ?_).mul (hG z)
  · exact (differentiableAt_id.sub_const 1).cpow_const (by simpa using hz1)
  · exact (differentiableAt_id.add_const 1).cpow_const (by simpa using hz2)

/-- **`𝑃s^m_n(z, γ²)` is real on `(1, ∞)`** (DLMF 30.6.1). Proved. -/
@[dlmf 30.6.E1]
theorem spheroidalPsC_im_eq_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {x : ℝ} (hx : 1 < x) :
    (spheroidalPsC n m x γ2).im = 0 := by
  have hreal := (spheroidalPsFactor_spec hmn γ2).real x
  have hG : spheroidalPsFactor n m γ2 x = ((spheroidalPsFactor n m γ2 x).re : ℂ) :=
    Complex.ext (by simp) (by simp [hreal])
  have h1 : ((x : ℂ) - 1) ^ ((m : ℂ) / 2) = (((x - 1) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
  have h2 : ((x : ℂ) + 1) ^ ((m : ℂ) / 2) = (((x + 1) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
  rw [spheroidalPsC, h1, h2, hG]
  have : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  simp only [← Complex.ofReal_mul, Complex.ofReal_im]

/-- `𝑃s^m_n(z, γ²)` solves 30.2.1 on `ℂ ∖ (-∞, 1]` with `μ = m`, `λ = λ^m_n(γ²)` (DLMF 30.6.1). -/
@[dlmf 30.6.E1]
theorem isSpheroidalSolutionOn_spheroidalPsC {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    IsSpheroidalSolutionOn (spheroidalEigenvalue n m γ2) γ2 m spheroidalCutPlane
      (fun z => spheroidalPsC n m z γ2) := by
  have hG := spheroidalPsFactor_spec hmn γ2
  have hopen : IsOpen spheroidalCutPlane :=
    isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
  have hmem : ∀ z ∈ spheroidalCutPlane, z - 1 ∈ slitPlane ∧ z + 1 ∈ slitPlane := by
    intro z hz
    have hz1 : z - 1 ∈ slitPlane := hz
    refine ⟨hz1, ?_⟩
    rw [mem_slitPlane_iff] at hz1 ⊢
    rcases hz1 with h | h
    · left; simp at h ⊢; linarith
    · right; simpa using h
  have hU1 : ∀ z ∈ spheroidalCutPlane, 1 - z ^ 2 ≠ 0 := by
    intro z hz
    have h1 := slitPlane_ne_zero (hmem z hz).1
    have h2 := slitPlane_ne_zero (hmem z hz).2
    rw [show 1 - z ^ 2 = -((z - 1) * (z + 1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h1 h2)
  refine isSpheroidalSolutionOn_mul_of_isSpheroidalFactor hG.factor hopen hU1
    (h := fun z => (-1) ^ m * (z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2)) ?_
  intro z hz
  obtain ⟨h1, h2⟩ := hmem z hz
  have h1' := slitPlane_ne_zero h1
  have h2' := slitPlane_ne_zero h2
  have d1 := ((hasDerivAt_id z).sub_const 1).cpow_const (c := (m : ℂ) / 2) h1
  have d2 := ((hasDerivAt_id z).add_const 1).cpow_const (c := (m : ℂ) / 2) h2
  refine ((d1.mul d2).const_mul ((-1 : ℂ) ^ m)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact Filter.Eventually.of_forall fun w => by simp [mul_assoc]
  · simp only [id]
    rw [Complex.cpow_sub _ _ h1', Complex.cpow_sub _ _ h2', Complex.cpow_one, Complex.cpow_one]
    have h3 := hU1 z hz
    field_simp
    ring

/-- `𝑄s^m_n(z, γ²)` solves 30.2.1 on `ℂ ∖ (-∞, 1]` (DLMF 30.6.1). Proved from
`existsUnique_isSpheroidalQsC`. -/
@[dlmf 30.6.E1]
theorem isSpheroidalSolutionOn_spheroidalQsC {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) :
    IsSpheroidalSolutionOn (spheroidalEigenvalue n m γ2) γ2 m spheroidalCutPlane
      (fun z => spheroidalQsC n m z γ2) :=
  (spheroidalQsC_spec hmn γ2 hf).ode

/-- **`𝑄s^m_n(z, γ²)` is real on `(1, ∞)`** (DLMF 30.6.1). -/
@[dlmf 30.6.E1]
theorem spheroidalQsC_im_eq_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {x : ℝ} (hx : 1 < x) :
    (spheroidalQsC n m x γ2).im = 0 := by
  sorry

/-- Boundary limits of `𝑃s` along a filter on `ε` approaching `0`, given the limit of
`log(x + εi - 1)`. -/
private lemma tendsto_spheroidalPsC_of_tendsto_log {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) {L : Filter ℝ} (hL : L ≤ 𝓝 0) {θ : ℂ}
    (hlog : Tendsto (fun ε : ℝ => Complex.log (x + ε * I - 1)) L
      (𝓝 ((Real.log (1 - x) : ℂ) + θ)))
    (hne : ∀ᶠ ε : ℝ in L, (x : ℂ) + (ε : ℂ) * I - 1 ≠ 0) :
    Tendsto (fun ε : ℝ => spheroidalPsC n m (x + ε * I) γ2) L
      (𝓝 ((-1) ^ m * Complex.exp (θ * ((m : ℂ) / 2)) * spheroidalPs n m x γ2)) := by
  have hG := spheroidalPsFactor_spec hmn γ2
  have hpath : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) L (𝓝 (x : ℂ)) := by
    refine Tendsto.mono_left ?_ hL
    have : Continuous fun ε : ℝ => (x : ℂ) + ε * I := by fun_prop
    simpa using this.tendsto 0
  have h1 : Tendsto (fun ε : ℝ => ((x : ℂ) + ε * I - 1) ^ ((m : ℂ) / 2)) L
      (𝓝 (Complex.exp (((Real.log (1 - x) : ℂ) + θ) * ((m : ℂ) / 2)))) := by
    have := (Complex.continuous_exp.tendsto _).comp (hlog.mul_const ((m : ℂ) / 2))
    refine this.congr' ?_
    filter_upwards [hne] with ε hε
    simp [Complex.cpow_def_of_ne_zero hε]
  have hx1 : ((x : ℂ) + 1) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simp; linarith [hx.1]
  have h2 : Tendsto (fun ε : ℝ => ((x : ℂ) + ε * I + 1) ^ ((m : ℂ) / 2)) L
      (𝓝 (((x : ℂ) + 1) ^ ((m : ℂ) / 2))) :=
    (continuousAt_cpow_const hx1).tendsto.comp (hpath.add_const 1)
  have h3 : Tendsto (fun ε : ℝ => spheroidalPsFactor n m γ2 ((x : ℂ) + ε * I)) L
      (𝓝 (spheroidalPsFactor n m γ2 x)) :=
    (hG.factor.differentiable.continuous.tendsto _).comp hpath
  have := ((tendsto_const_nhds (x := ((-1 : ℂ) ^ m))).mul h1).mul h2 |>.mul h3
  have hfun : (fun ε : ℝ => spheroidalPsC n m (x + ε * I) γ2) = fun ε : ℝ =>
      (-1) ^ m * ((x : ℂ) + ε * I - 1) ^ ((m : ℂ) / 2) * ((x : ℂ) + ε * I + 1) ^ ((m : ℂ) / 2) *
        spheroidalPsFactor n m γ2 ((x : ℂ) + ε * I) := rfl
  rw [hfun]
  convert this using 2
  have hpos1 : 0 < 1 - x := by linarith [hx.2]
  have hpos2 : 0 < 1 + x := by linarith [hx.1]
  have e1 : Complex.exp (((Real.log (1 - x) : ℂ) + θ) * ((m : ℂ) / 2)) =
      (((1 - x) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (θ * ((m : ℂ) / 2)) := by
    rw [add_mul, Complex.exp_add, Real.rpow_def_of_pos hpos1]
    push_cast; ring_nf
  have e2 : ((x : ℂ) + 1) ^ ((m : ℂ) / 2) = (((1 + x) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hpos2.le]; push_cast; ring_nf
  have e3 : spheroidalPsFactor n m γ2 x = ((spheroidalPsFactor n m γ2 x).re : ℂ) :=
    Complex.ext (by simp) (by simp [hG.real])
  rw [e1, e2, e3]
  simp only [spheroidalPs]
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.mul_rpow hpos1.le hpos2.le]
  push_cast; ring

/-- **Boundary values of `𝑃s`** (DLMF 30.6.4): `𝑃s^m_n(x ± i0, γ²) = (∓i)^m 𝖯s^m_n(x, γ²)` for
`-1 < x < 1`. -/
@[dlmf 30.6.E4]
theorem tendsto_spheroidalPsC_boundary {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => spheroidalPsC n m (x + ε * I) γ2) (𝓝[>] 0)
        (𝓝 ((-I) ^ m * spheroidalPs n m x γ2)) ∧
      Tendsto (fun ε : ℝ => spheroidalPsC n m (x + ε * I) γ2) (𝓝[<] 0)
        (𝓝 (I ^ m * spheroidalPs n m x γ2)) := by
  have hc_re : ((x : ℂ) - 1).re < 0 := by simp; linarith [hx.2]
  have hc_im : ((x : ℂ) - 1).im = 0 := by simp
  have hnorm : ‖(x : ℂ) - 1‖ = 1 - x := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])]
    ring
  have hpath : Continuous fun ε : ℝ => (x : ℂ) + ε * I - 1 := by fun_prop
  constructor
  · have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hc_re hc_im).comp
      (f := fun ε : ℝ => (x : ℂ) + ε * I - 1) (x := 𝓝[>] 0) (by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (hpath.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          simpa using le_of_lt hε)
    rw [hnorm] at hlog
    have hne : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (x : ℂ) + (ε : ℂ) * I - 1 ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε h
      have := congrArg Complex.im h; simp at this; exact (ne_of_gt hε) this
    have := tendsto_spheroidalPsC_of_tendsto_log hmn γ2 hx nhdsWithin_le_nhds hlog hne
    convert this using 2
    rw [show (π : ℂ) * I * ((m : ℂ) / 2) = m * (π / 2 * I) by ring, Complex.exp_nat_mul,
      Complex.exp_pi_div_two_mul_I, ← mul_pow]
    ring_nf
  · have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hc_re hc_im).comp
      (f := fun ε : ℝ => (x : ℂ) + ε * I - 1) (x := 𝓝[<] 0) (by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (hpath.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          simpa using hε)
    rw [hnorm, sub_eq_add_neg] at hlog
    have hne : ∀ᶠ ε : ℝ in 𝓝[<] (0 : ℝ), (x : ℂ) + (ε : ℂ) * I - 1 ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε h
      have := congrArg Complex.im h; simp at this; exact (ne_of_lt hε) this
    have := tendsto_spheroidalPsC_of_tendsto_log hmn γ2 hx nhdsWithin_le_nhds hlog hne
    convert this using 2
    rw [show -((π : ℂ) * I) * ((m : ℂ) / 2) = m * (-(π / 2 * I)) by ring, Complex.exp_nat_mul,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, ← mul_pow]
    rw [inv_I]
    ring_nf

/-- The nondivergence form at zero parameter gives a spheroidal solution. -/
private theorem isSpheroidalSolutionOn_zero_of_legendreEquation {f : ℂ → ℂ} (n m : ℕ)
    (hf : AnalyticOnNhd ℂ f spheroidalCutPlane)
    (he : ∀ z ∈ spheroidalCutPlane,
      (1 - z ^ 2) * iteratedDeriv 2 f z - 2 * z * deriv f z +
        ((n : ℂ) * (n + 1) - (m : ℂ) ^ 2 / (1 - z ^ 2)) * f z = 0) :
    IsSpheroidalSolutionOn ((n : ℂ) * (n + 1)) 0 m spheroidalCutPlane f := by
  refine ⟨fun z hz => (hf z hz).differentiableAt, fun z hz => ?_⟩
  have hd : HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hf z hz).deriv.differentiableAt.hasDerivAt
  have hh : HasDerivAt (fun t : ℂ => 1 - t ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_sub 1
  refine (hh.mul hd).congr_deriv ?_
  simp only [zero_mul, add_zero]
  linear_combination he z hz

/-- Two cut-plane solutions with the same upper boundary limits agree on the cut plane. -/
private theorem eqOn_cutPlane_of_upper_limits {lam γ2 μ : ℂ} {f g : ℂ → ℂ}
    (hf : IsSpheroidalSolutionOn lam γ2 μ spheroidalCutPlane f)
    (hg : IsSpheroidalSolutionOn lam γ2 μ spheroidalCutPlane g) {L : ℝ → ℂ}
    (hb : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto (fun ε : ℝ => f (x + ε * I)) (𝓝[>] 0) (𝓝 (L x)))
    (hc : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto (fun ε : ℝ => g (x + ε * I)) (𝓝[>] 0) (𝓝 (L x))) :
    EqOn f g spheroidalCutPlane := by
  classical
  have he (v : ℂ → ℂ) : EqOn v (spheroidalCutPlane.piecewise v 0) spheroidalCutPlane :=
    fun z hz => (Set.piecewise_eq_of_mem _ _ _ hz).symm
  have hlim (x : ℝ) (v : ℂ → ℂ) : (fun ε : ℝ => v (x + ε * I)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => spheroidalCutPlane.piecewise v 0 (x + ε * I)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact he v (mem_spheroidalCutPlane_iff'.2 (Or.inl (by simpa using (ne_of_gt hε))))
  have hzero (v : ℂ → ℂ) (z : ℂ) (hz : z ∉ spheroidalCutPlane) :
      spheroidalCutPlane.piecewise v 0 z = 0 := by simp [hz]
  have h := eq_of_isSpheroidalSolutionOn_cutPlane_boundary
    (hf.congr isOpen_spheroidalCutPlane (he f)) (hg.congr isOpen_spheroidalCutPlane (he g))
    (hzero f) (hzero g)
    (fun x hx => (hb x hx).congr' (hlim x f)) (fun x hx => (hc x hx).congr' (hlim x g))
  intro z hz
  simpa only [Set.piecewise_eq_of_mem _ _ _ hz] using congrFun h z

/-- The integer-order phase on the upper side of the Legendre cut. -/
private theorem exp_neg_natCast_pi_mul_I_div_two (m : ℕ) :
    Complex.exp (-((m : ℂ) * π * I / 2)) = (-I) ^ m := by
  rw [show -((m : ℂ) * π * I / 2) = m * -(π / 2 * I) by ring, Complex.exp_nat_mul,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- At zero spheroidal parameter the upper boundary data of the Legendre second kind
agree with the normalization fixing the complex spheroidal function. -/
private theorem tendsto_associatedQ_upper_natCast (n m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => associatedQ n m (x + ε * I)) (𝓝[>] 0)
      (𝓝 ((-I) ^ m * (ferrersQ n m x - I * π / 2 * ferrersP n m x))) := by
  have hreg : LegendreQRegular (n : ℂ) m := by
    intro k hk
    have := congrArg Complex.re hk
    simp only [add_re, natCast_re, neg_re, one_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m,
      Nat.cast_nonneg (α := ℝ) k]
  have hGamma : Complex.Gamma ((n : ℂ) + m + 1) ≠ 0 := by
    rw [← Nat.cast_add, Complex.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_ne_zero (n + m)
  have h := (olverQ_boundary_value (n : ℂ) m hreg 1 (Or.inl rfl) hx).const_mul
    (Complex.exp ((m : ℂ) * π * I) * Complex.Gamma ((n : ℂ) + m + 1))
  have hphase : Complex.exp ((m : ℂ) * π * I) * Complex.exp ((m : ℂ) * π * I / 2) =
      (-I) ^ m := by
    rw [← Complex.exp_add, show (m : ℂ) * π * I + m * π * I / 2 =
      -(m * π * I / 2) + (2 * m : ℕ) * (π * I) by push_cast; ring]
    rw [Complex.exp_add, exp_neg_natCast_pi_mul_I_div_two, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
    simp [pow_mul]
  have heq : Complex.exp ((m : ℂ) * π * I) * Complex.Gamma ((n : ℂ) + m + 1) *
      (Complex.exp ((m : ℂ) * π * I / 2) / Complex.Gamma ((n : ℂ) + m + 1) *
        (ferrersQ n m x - π * I / 2 * ferrersP n m x)) =
      (-I) ^ m * (ferrersQ n m x - I * π / 2 * ferrersP n m x) := by
    rw [show (π : ℂ) * I / 2 = I * π / 2 by ring]
    rw [← hphase]
    field_simp [hGamma]
  simpa only [associatedQ, ofReal_one, one_mul, mul_comm I, heq] using h

/-- **The Legendre limits** (DLMF 30.6.2): `𝑃s^m_n(z, 0) = P^m_n(z)` and
`𝑄s^m_n(z, 0) = Q^m_n(z)` on `ℂ ∖ (-∞, 1]`. -/
@[dlmf 30.6.E2]
theorem spheroidalPsC_gamma_zero {n m : ℕ} (hmn : m ≤ n) {z : ℂ} (hz : z ∈ spheroidalCutPlane) :
    spheroidalPsC n m z 0 = associatedP n m z ∧ spheroidalQsC n m z 0 = associatedQ n m z := by
  have he := spheroidalEigenvalue_gamma_zero hmn
  have hP := isSpheroidalSolutionOn_spheroidalPsC hmn 0
  have hQ := (spheroidalQsC_spec' hmn 0).ode
  rw [he] at hP hQ
  push_cast at hP hQ
  constructor
  · have hb (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) := (tendsto_spheroidalPsC_boundary hmn 0 hx).1
    have hPb (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
        Tendsto (fun ε : ℝ => associatedP n m (x + ε * I)) (𝓝[>] 0)
          (𝓝 ((-I) ^ m * (spheroidalPs n m x 0 : ℂ))) := by
      have h := associatedP_boundary_upper (n : ℂ) m hx
      rw [spheroidalPs_gamma_zero hmn hx]
      simpa only [one_mul, mul_comm I, show -(1 : ℂ) * m * π * I / 2 =
        -((m : ℂ) * π * I / 2) by ring, exp_neg_natCast_pi_mul_I_div_two] using h
    exact eqOn_cutPlane_of_upper_limits hP
      (isSpheroidalSolutionOn_zero_of_legendreEquation n m (associatedP_analytic n m)
        (fun _ hw => associatedP_ode n m hw)) hb hPb hz
  · have hQa : AnalyticOnNhd ℂ (associatedQ n m) spheroidalCutPlane := by
      intro w hw
      exact analyticAt_const.mul (olverQ_analytic n m w hw)
    have hQode (w : ℂ) (hw : w ∈ spheroidalCutPlane) :
        (1 - w ^ 2) * iteratedDeriv 2 (associatedQ n m) w - 2 * w * deriv (associatedQ n m) w +
          ((n : ℂ) * (n + 1) - (m : ℂ) ^ 2 / (1 - w ^ 2)) * associatedQ n m w = 0 := by
      have hform : associatedQ n m = fun y =>
          Complex.exp ((m : ℂ) * π * I) * Complex.Gamma ((n : ℂ) + m + 1) * olverQ n m y :=
        funext (associatedQ_def n m)
      rw [hform, iteratedDeriv_const_mul_field, deriv_const_mul_field]
      linear_combination (Complex.exp ((m : ℂ) * π * I) *
        Complex.Gamma ((n : ℂ) + m + 1)) * olverQ_ode n m hw
    have hQb (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) := (spheroidalQsC_spec' hmn 0).boundary x hx
    refine eqOn_cutPlane_of_upper_limits hQ
      (isSpheroidalSolutionOn_zero_of_legendreEquation n m hQa hQode) hQb (fun x hx => ?_) hz
    rw [spheroidalQs_gamma_zero hmn hx, spheroidalPs_gamma_zero hmn hx]
    exact tendsto_associatedQ_upper_natCast n m hx

/-- **Boundary values of `𝑄s` from above** (DLMF 30.6.5, upper signs):
`𝑄s^m_n(x + i0, γ²) = (-i)^m (𝖰s^m_n(x, γ²) - (iπ/2) 𝖯s^m_n(x, γ²))`. Proved from the
characterization (`existsUnique_isSpheroidalQsC`). -/
@[dlmf 30.6.E5]
theorem tendsto_spheroidalQsC_boundary_upper {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => spheroidalQsC n m (x + ε * I) γ2) (𝓝[>] 0)
      (𝓝 ((-I) ^ m * (spheroidalQs n m x γ2 - I * π / 2 * spheroidalPs n m x γ2))) :=
  (spheroidalQsC_spec hmn γ2 hf).boundary x hx

/-- Reflection symmetry of `𝑄s^m_n(z, γ²)`: `𝑄s(z̄) = conj 𝑄s(z)` on `ℂ ∖ (-∞, 1]`, from the
reality on `(1, ∞)` (`spheroidalQsC_im_eq_zero`) and the identity theorem. -/
theorem spheroidalQsC_conj {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {z : ℂ}
    (hz : z ∈ spheroidalCutPlane) :
    spheroidalQsC n m ((starRingEnd ℂ) z) γ2 = (starRingEnd ℂ) (spheroidalQsC n m z γ2) := by
  set F : ℂ → ℂ := fun z => spheroidalQsC n m z γ2
  have hF : ∀ w ∈ spheroidalCutPlane, DifferentiableAt ℂ F w :=
    (spheroidalQsC_spec hmn γ2 hf).ode.differentiableAt
  have hconj : ∀ w, w ∈ spheroidalCutPlane → (starRingEnd ℂ) w ∈ spheroidalCutPlane := by
    intro w hw
    rw [mem_spheroidalCutPlane_iff'] at hw ⊢
    simpa using hw
  have hU := isOpen_spheroidalCutPlane
  have hFa : AnalyticOnNhd ℂ F spheroidalCutPlane :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hF w hw).differentiableWithinAt) hU
  have hGa : AnalyticOnNhd ℂ (fun w => (starRingEnd ℂ) (F ((starRingEnd ℂ) w)))
      spheroidalCutPlane :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => ((differentiableAt_conj_conj_iff (f := F) (x := w)).2
        (hF _ (hconj w hw))).differentiableWithinAt) hU
  have h2 : (2 : ℂ) ∈ spheroidalCutPlane := by
    rw [mem_spheroidalCutPlane_iff']; right; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
      (fun w => (starRingEnd ℂ) (F ((starRingEnd ℂ) w))) w = F w := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 2).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by
          simpa [← Complex.ofReal_ofNat] using hx)
    refine ht.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono
      nhdsWithin_le_nhds] with x hx
    simp only [Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.2 (spheroidalQsC_im_eq_zero hmn γ2 hf hx)
  have := hGa.eqOn_of_preconnected_of_frequently_eq hFa
    (starConvex_spheroidalCutPlane.isPathConnected h2).isConnected.isPreconnected h2 hfreq
    (hconj z hz)
  simpa [F] using this.symm

/-- **Boundary values of `𝑄s` from below** (DLMF 30.6.5, lower signs):
`𝑄s^m_n(x - i0, γ²) = i^m (𝖰s^m_n(x, γ²) + (iπ/2) 𝖯s^m_n(x, γ²))`. Proved from the upper
boundary values and the reflection symmetry `spheroidalQsC_conj`. -/
@[dlmf 30.6.E5]
theorem tendsto_spheroidalQsC_boundary_lower {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => spheroidalQsC n m (x + ε * I) γ2) (𝓝[<] 0)
      (𝓝 (I ^ m * (spheroidalQs n m x γ2 + I * π / 2 * spheroidalPs n m x γ2))) := by
  have hup := (spheroidalQsC_spec hmn γ2 hf).boundary x hx
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε hε => neg_pos.2 hε)
  have hlim := ((Complex.continuous_conj.tendsto _).comp (hup.comp hneg))
  have hval : (starRingEnd ℂ) ((-I) ^ m * (spheroidalQs n m x γ2 - I * π / 2 *
      spheroidalPs n m x γ2)) = I ^ m * (spheroidalQs n m x γ2 + I * π / 2 *
        spheroidalPs n m x γ2) := by
    simp only [map_mul, map_pow, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal,
      map_div₀, map_ofNat, neg_neg]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hmem : (x : ℂ) + ((-ε : ℝ) : ℂ) * I ∈ spheroidalCutPlane := by
    rw [mem_spheroidalCutPlane_iff']; left; simpa using hε.ne
  simp only [Function.comp_apply]
  rw [show (x : ℂ) + ε * I = (starRingEnd ℂ) ((x : ℂ) + ((-ε : ℝ) : ℂ) * I) by
    simp, spheroidalQsC_conj hmn γ2 hf hmem]

/-- **Wronskian** (DLMF 30.6.3):
`𝒲{𝑃s^m_n, 𝑄s^m_n} = (-1)^m (n+m)!/((1-z²)(n-m)!) A^m_n A^{-m}_n` on `ℂ ∖ (-∞, 1]`. Stronger than
DLMF, which assumes that the forward recursion of §30.8(ii) does not vanish. Both sides are
computed from the boundary values from above (`wronskian_cutPlane_of_boundary`) and 30.5.4. -/
@[dlmf 30.6.E3]
theorem wronskian_spheroidalPsC_spheroidalQsC' {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) {z : ℂ}
    (hz : z ∈ spheroidalCutPlane) :
    spheroidalPsC n m z γ2 * deriv (fun t => spheroidalQsC n m t γ2) z -
        deriv (fun t => spheroidalPsC n m t γ2) z * spheroidalQsC n m z γ2 =
      (-1) ^ m * ((n + m).factorial : ℂ) / ((1 - z ^ 2) * (n - m).factorial) *
        spheroidalA n m γ2 * spheroidalANeg n m γ2 := by
  have hP := DLMF.Spheroidal.Real.isSpheroidalSolution_spheroidalPs hmn γ2
  have hQs := spheroidalQs_spec' hmn γ2
  have hQC := spheroidalQsC_spec' hmn γ2
  have hPC : IsSpheroidalSolutionOn (spheroidalEigenvalue n m γ2 : ℝ) (γ2 : ℝ) ((m : ℝ) : ℂ)
      spheroidalCutPlane (fun z => spheroidalPsC n m z γ2) := by
    simpa using isSpheroidalSolutionOn_spheroidalPsC hmn γ2
  have hQC' : IsSpheroidalSolutionOn (spheroidalEigenvalue n m γ2 : ℝ) (γ2 : ℝ) ((m : ℝ) : ℂ)
      spheroidalCutPlane (fun z => spheroidalQsC n m z γ2) := by
    simpa using hQC.ode
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hW := wronskian_cutPlane_of_boundary hPC hQC' hP hP hQs.ode hP
    (c₁ := (-I) ^ m) (c₂ := 0) (d₁ := (-I) ^ m) (d₂ := -((-I) ^ m * (I * π / 2)))
    (fun x hx => by convert (tendsto_spheroidalPsC_boundary hmn γ2 hx).1 using 2; ring)
    (fun x hx => by convert hQC.boundary x hx using 2; ring) hz h0
  have hw0 := hQs.wronskian 0 h0
  have hz1 := one_sub_sq_ne_zero_of_mem_spheroidalCutPlane hz
  have hI : ((-I) ^ m) ^ 2 = (-1 : ℂ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hw0' : ((spheroidalPs n m 0 γ2 : ℝ) : ℂ) *
        ((deriv (fun t => spheroidalQs n m t γ2) 0 : ℝ) : ℂ) -
        ((deriv (fun t => spheroidalPs n m t γ2) 0 : ℝ) : ℂ) * ((spheroidalQs n m 0 γ2 : ℝ) : ℂ) =
      ((n + m).factorial : ℂ) / (n - m).factorial * spheroidalA n m γ2 *
        spheroidalANeg n m γ2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hw0
    push_cast at this ⊢
    rw [this]; ring
  have key : (1 - z ^ 2) * (spheroidalPsC n m z γ2 * deriv (fun t => spheroidalQsC n m t γ2) z -
        deriv (fun t => spheroidalPsC n m t γ2) z * spheroidalQsC n m z γ2) =
      (-1) ^ m * (((n + m).factorial : ℂ) / (n - m).factorial * spheroidalA n m γ2 *
        spheroidalANeg n m γ2) := by
    rw [hW, ← hw0', ← hI]
    push_cast
    ring
  field_simp
  linear_combination key


/-- **Wronskian** (DLMF 30.6.3):
`𝒲{𝑃s^m_n, 𝑄s^m_n} = (-1)^m (n+m)!/((1-z²)(n-m)!) A^m_n A^{-m}_n` on `ℂ ∖ (-∞, 1]`. Proved by
`wronskian_spheroidalPsC_spheroidalQsC'`, which does not need the hypothesis. -/
@[dlmf 30.6.E3]
theorem wronskian_spheroidalPsC_spheroidalQsC {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    (_hf : spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1) ≠ 0) {z : ℂ}
    (hz : z ∈ spheroidalCutPlane) :
    spheroidalPsC n m z γ2 * deriv (fun t => spheroidalQsC n m t γ2) z -
        deriv (fun t => spheroidalPsC n m t γ2) z * spheroidalQsC n m z γ2 =
      (-1) ^ m * ((n + m).factorial : ℂ) / ((1 - z ^ 2) * (n - m).factorial) *
        spheroidalA n m γ2 * spheroidalANeg n m γ2 :=
  wronskian_spheroidalPsC_spheroidalQsC' hmn γ2 hz

/-! ### Flammer's normalization (§30.1) -/

/-- **Flammer's normalization, `n - m` even** (DLMF 30.1.2):
`S^{(1)}_{mn}(γ, 0) = (-1)^m 𝖯^m_n(0)`. Proved from the sign convention of §30.4(i). -/
@[dlmf 30.1.E2]
theorem flammerS1_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (h : Even (n - m)) :
    flammerS1 n m γ2 0 = (-1) ^ m * (ferrersP n m 0).re := by
  have hne : spheroidalPs n m 0 γ2 ≠ 0 := by
    intro h0
    have := spheroidalPs_zero_sign hmn γ2 h
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  simp only [flammerS1, flammerD, h, ite_true]
  field_simp

/-- **Flammer's normalization, `n - m` odd** (DLMF 30.1.2):
`dS^{(1)}_{mn}(γ, x)/dx|_{x=0} = (-1)^m d𝖯^m_n(x)/dx|_{x=0}`. Proved from the sign convention of
§30.4(i). -/
@[dlmf 30.1.E2]
theorem flammerS1_deriv_zero {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) (h : Odd (n - m)) :
    deriv (fun x => flammerS1 n m γ2 x) 0 =
      (-1) ^ m * deriv (fun x : ℝ => (ferrersP n m x).re) 0 := by
  have hne : deriv (fun x => spheroidalPs n m x γ2) 0 ≠ 0 := by
    intro h0
    have := spheroidalPs_deriv_zero_sign hmn γ2 h
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hodd : ¬ Even (n - m) := Nat.not_even_iff_odd.mpr h
  simp only [flammerS1]
  rw [deriv_const_mul_field']
  simp only [flammerD, hodd, ite_false]
  field_simp

end DLMF.Spheroidal
