/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import DLMF.Elliptic.Basic.Amplitude
public import DLMF.JacobiElliptic.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMF.Elliptic.JacobiIdentities
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.Addition.SymmetricAndThreePoint
import DLMF.JacobiElliptic.Addition.ThetaAndQuotients
import DLMF.JacobiElliptic.AnalyticProperties
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Theta.SeriesAndZeros
import DLMF.Elliptic.Complete
import Carlson.Elliptic.Addition
import Mathlib.Analysis.ODE.ExistUnique
import DLMF.JacobiElliptic.Basic.Properties
import DLMF.Elliptic.Basic.Jacobi
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real Jacobian elliptic functions

The Jacobian functions on the real line, the bridge to TauCeti's real functions, and the
values of Table 22.5.2 at `K/2`, `3K/2`, `iK'/2` and `3iK'/2`.

## Main definitions

* `AbsImLtRe`: the condition `|Im a| < Re a`, an argument in `(-π/4, π/4)`.

## Main results

* `jacobiSn_ofReal`, `jacobiCn_ofReal`, `jacobiDn_ofReal`: for `0 < k < 1` and real `u`,
  the complex `sn, cn, dn` are the real-variable functions defined through the amplitude.
* `jacobiSn_ofReal_eq_tauCeti`, `jacobiCn_ofReal_eq_tauCeti`, `jacobiDn_ofReal_eq_tauCeti` and
  `Real.jacobiAmOfParameter_sq_eq_jacobiAm`: the bridges to TauCeti's real `am, sn, cn, dn`
  (`TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic`), for `0 < k < 1`.
* `jacobiSnCnDn_half_completeEllipticK`, `jacobiSnCnDn_three_halves_completeEllipticK`,
  `jacobiSnCnDn_half_I_mul_completeEllipticKPrime`,
  `jacobiSnCnDn_three_halves_I_mul_completeEllipticKPrime`: Table 22.5.2.

-/

public section

open Complex DLMF.Elliptic Filter

open scoped Real Topology

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-! ### Real bridges (DLMF 22.2.4–22.2.6 on the real line)

For `0 < k < 1` and real `u`, the theta-quotient `sn, cn, dn` agree with the amplitude-based
`Real.jacobiSnOfParameter, Real.jacobiCnOfParameter, Real.jacobiDnOfParameter` of parameter
`m = k²`: both triples solve `s' = cd, c' = -sd, d' = -k²sc` with `(s, c, d)(0) = (0, 1, 1)`, so
they agree by ODE uniqueness (`ODE_solution_unique_of_mem_Ioo`). -/

/-- For real `0 < k < 1`, the complex `sn, cn, dn` have no pole on the real line. -/
theorem jacobiLetterTheta_n_ne_zero_of_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiLetterTheta .n (jacobiThetaArgument u k) (jacobiTau k) ≠ 0 := by
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  have hτ := jacobiTau_im_pos hk
  have hK := completeEllipticK_ofReal (k := k) (by nlinarith)
  have hKpos : 0 < Real.completeEllipticKOfParameter (k ^ 2) :=
      Real.completeEllipticKOfParameter_pos (by nlinarith)
  have hz : jacobiThetaArgument u k =
      ((u / (2 * Real.completeEllipticKOfParameter (k ^ 2)) : ℝ) : ℂ) * π := by
    rw [jacobiThetaArgument, hK]; push_cast; field_simp
  rw [hz, jacobiLetterTheta]
  exact div_ne_zero (jacobiThetaTau_real_mul_pi_ne_zero hτ _).1
      (by simpa using (jacobiThetaTau_real_mul_pi_ne_zero hτ 0).1)

open Set in
/-- Joint real-line identification of the complex and real `sn, cn, dn` (ODE uniqueness). -/
private lemma jacobiSn_cnk_dnk_ofReal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiSn u k = (Real.jacobiSnOfParameter u (k ^ 2) : ℂ) ∧
      jacobiCn u k = (Real.jacobiCnOfParameter u (k ^ 2) : ℂ) ∧
      jacobiDn u k = (Real.jacobiDnOfParameter u (k ^ 2) : ℂ) := by
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  have hm : k ^ 2 < 1 := by nlinarith
  set f : ℝ → ℂ × ℂ × ℂ := fun t => (jacobiSn t k, jacobiCn t k, jacobiDn t k) with hf
  set g : ℝ → ℂ × ℂ × ℂ := fun t =>
    ((Real.jacobiSnOfParameter t (k ^ 2) : ℂ), (Real.jacobiCnOfParameter t (k ^ 2) : ℂ),
      (Real.jacobiDnOfParameter t (k ^ 2) : ℂ)) with hg
  set v : ℝ → ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun _ x =>
    (x.2.1 * x.2.2, -(x.1 * x.2.2), -((k : ℂ) ^ 2 * x.1 * x.2.1)) with hv
  have hf' : ∀ t : ℝ, HasDerivAt f (v t (f t)) t := fun t => by
    have hz := jacobiLetterTheta_n_ne_zero_of_real hk0 hk1 t
    exact ((hasDerivAt_jacobiSn hk hz).comp_ofReal).prodMk
      (((hasDerivAt_jacobiCn hk hz).comp_ofReal).prodMk
        ((hasDerivAt_jacobiDn hk hz).comp_ofReal))
  have hg' : ∀ t : ℝ, HasDerivAt g (v t (g t)) t := fun t => by
    have h1 := (Real.hasDerivAt_jacobiSnOfParameter hm t).ofReal_comp
    have h2 := (Real.hasDerivAt_jacobiCnOfParameter hm t).ofReal_comp
    have h3 := (Real.hasDerivAt_jacobiDnOfParameter hm t).ofReal_comp
    refine (HasDerivAt.prodMk h1 (HasDerivAt.prodMk h2 h3)).congr_deriv ?_
    simp only [hv, hg]; push_cast; rfl
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg' t).continuousAt
  set a : ℝ := -(|u| + 1)
  set b : ℝ := |u| + 1
  obtain ⟨Rf, hRf⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hfc.continuousOn
  obtain ⟨Rg, hRg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hgc.continuousOn
  set R := max Rf Rg
  have hvL : LocallyLipschitz (v 0) := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    simp only [hv]; fun_prop
  obtain ⟨L, hL⟩ := (hvL.locallyLipschitzOn
      (s := Metric.closedBall 0 R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)
  have h0 : f 0 = g 0 := by
    simp only [hf, hg, ofReal_zero, jacobiSn_zero hk, jacobiCn_zero hk, jacobiDn_zero hk,
      Real.jacobiSnOfParameter, Real.jacobiCnOfParameter, Real.jacobiDnOfParameter,
          Real.jacobiAmOfParameter_zero hm]
    norm_num
  have hu : u ∈ Ioo a b := ⟨by simp only [a]; linarith [neg_abs_le u], by
    simp only [b]; linarith [le_abs_self u]⟩
  have key := ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => Metric.closedBall 0 R)
    (K := L) (a := a) (b := b) (t₀ := 0) (fun t _ => hL)
    ⟨by simp only [a]; linarith [abs_nonneg u], by simp only [b]; linarith [abs_nonneg u]⟩
    (fun t ht => ⟨hf' t, mem_closedBall_zero_iff.mpr ((hRf t (Ioo_subset_Icc_self ht)).trans
      (le_max_left _ _))⟩)
    (fun t ht => ⟨hg' t, mem_closedBall_zero_iff.mpr ((hRg t (Ioo_subset_Icc_self ht)).trans
      (le_max_right _ _))⟩) h0 hu
  simp only [hf, hg, Prod.mk.injEq] at key
  exact key

/-- Bridge to the real-variable `sn` (defined through the amplitude):
for `0 < k < 1` and real `u`, `sn(u, k) = Real.jacobiSnOfParameter u (k²)`. -/
@[dlmf 22.2.E4 "real bridge: 0 < k < 1, real argument; parameter m = k²"]
theorem jacobiSn_ofReal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiSn u k = (Real.jacobiSnOfParameter u (k ^ 2) : ℂ) :=
  (jacobiSn_cnk_dnk_ofReal hk0 hk1 u).1

/-- Bridge to the real-variable `cn`: for `0 < k < 1` and real `u`,
`cn(u, k) = Real.jacobiCnOfParameter u (k²)`. -/
@[dlmf 22.2.E5 "real bridge: 0 < k < 1, real argument; parameter m = k²"]
theorem jacobiCn_ofReal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiCn u k = (Real.jacobiCnOfParameter u (k ^ 2) : ℂ) :=
  (jacobiSn_cnk_dnk_ofReal hk0 hk1 u).2.1

/-- Bridge to the real-variable `dn`: for `0 < k < 1` and real `u`,
`dn(u, k) = Real.jacobiDnOfParameter u (k²)`. -/
@[dlmf 22.2.E6 "real bridge: 0 < k < 1, real argument; parameter m = k²"]
theorem jacobiDn_ofReal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiDn u k = (Real.jacobiDnOfParameter u (k ^ 2) : ℂ) :=
  (jacobiSn_cnk_dnk_ofReal hk0 hk1 u).2.2

/-! ### Bridge to TauCeti's real Jacobian elliptic functions

TauCeti defines the real `am`, `sn`, `cn`, `dn` with the modulus first (`TauCeti.Real.jacobiAm k`,
for `k² < 1`) as the inverse of Legendre's `F(φ, k)`; the parameter forms
`Real.jacobiAmOfParameter u m` of `DLMF.Elliptic` invert `F(φ|m)`. The two agree at `m = k²`. -/

/-- Legendre's incomplete integral of the first kind in the parameter, `F(φ|k²)`, is TauCeti's
`F(φ, k)` in the modulus, for all real `φ` and `k`. -/
theorem Real.incompleteEllipticFOfParameter_sq_eq_legendreF (φ k : ℝ) :
    DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ (k ^ 2) = TauCeti.Real.legendreF φ k := by
  rw [DLMF.Elliptic.Real.incompleteEllipticFOfParameter, TauCeti.Real.legendreF_def]; norm_num

/-- For `k² < 1`, the amplitude `am(u|k²)` is TauCeti's `am(u, k)`. -/
theorem Real.jacobiAmOfParameter_sq_eq_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    DLMF.Elliptic.Real.jacobiAmOfParameter u (k ^ 2) = TauCeti.Real.jacobiAm k u := by
  refine ((TauCeti.Real.jacobiAm_eq_iff hk).2 ?_).symm
  rw [← Real.incompleteEllipticFOfParameter_sq_eq_legendreF,
    DLMF.Elliptic.Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hk]

/-- For `k² < 1`, `sn(u|k²)` is TauCeti's `sn(u, k)`. -/
theorem Real.jacobiSnOfParameter_sq_eq_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    DLMF.Elliptic.Real.jacobiSnOfParameter u (k ^ 2) = TauCeti.Real.jacobiSn k u := by
  rw [DLMF.Elliptic.Real.jacobiSnOfParameter, TauCeti.Real.jacobiSn_def,
    Real.jacobiAmOfParameter_sq_eq_jacobiAm hk]

/-- For `k² < 1`, `cn(u|k²)` is TauCeti's `cn(u, k)`. -/
theorem Real.jacobiCnOfParameter_sq_eq_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    DLMF.Elliptic.Real.jacobiCnOfParameter u (k ^ 2) = TauCeti.Real.jacobiCn k u := by
  rw [DLMF.Elliptic.Real.jacobiCnOfParameter, TauCeti.Real.jacobiCn_def,
    Real.jacobiAmOfParameter_sq_eq_jacobiAm hk]

/-- For `k² < 1`, `dn(u|k²)` is TauCeti's `dn(u, k)`. -/
theorem Real.jacobiDnOfParameter_sq_eq_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    DLMF.Elliptic.Real.jacobiDnOfParameter u (k ^ 2) = TauCeti.Real.jacobiDn k u := by
  rw [DLMF.Elliptic.Real.jacobiDnOfParameter, TauCeti.Real.jacobiDn_def,
    Real.jacobiSnOfParameter_sq_eq_jacobiSn hk, Real.sqrt_eq_rpow]

/-- Bridge to TauCeti: for `0 < k < 1` and real `u`, the theta-quotient `sn(u, k)` is TauCeti's
real `sn(u, k)`. -/
theorem jacobiSn_ofReal_eq_tauCeti {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiSn u k = (TauCeti.Real.jacobiSn k u : ℂ) := by
  rw [jacobiSn_ofReal hk0 hk1, Real.jacobiSnOfParameter_sq_eq_jacobiSn (by nlinarith)]

/-- Bridge to TauCeti: for `0 < k < 1` and real `u`, the theta-quotient `cn(u, k)` is TauCeti's
real `cn(u, k)`. -/
theorem jacobiCn_ofReal_eq_tauCeti {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiCn u k = (TauCeti.Real.jacobiCn k u : ℂ) := by
  rw [jacobiCn_ofReal hk0 hk1, Real.jacobiCnOfParameter_sq_eq_jacobiCn (by nlinarith)]

/-- Bridge to TauCeti: for `0 < k < 1` and real `u`, the theta-quotient `dn(u, k)` is TauCeti's
real `dn(u, k)`. -/
theorem jacobiDn_ofReal_eq_tauCeti {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (u : ℝ) :
    jacobiDn u k = (TauCeti.Real.jacobiDn k u : ℂ) := by
  rw [jacobiDn_ofReal hk0 hk1, Real.jacobiDnOfParameter_sq_eq_jacobiDn (by nlinarith)]

/-- The principal square root of `w` with `Re w > 0` has positive real part. -/
lemma re_cpow_one_half_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w ^ (1 / 2 : ℂ)).re :=
  Carlson.re_cpow_half_pos (Or.inl hw)

/-- `w^{-1/2}` has positive real part when `Re w > 0`. -/
private lemma re_cpow_neg_one_half_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w ^ (-(1 / 2) : ℂ)).re := by
  rw [cpow_neg, inv_re]
  have h := re_cpow_one_half_pos hw
  exact div_pos h (normSq_pos.mpr fun h0 => by rw [h0] at h; simp at h)

/-- `Re (a/(1 + a)) > 0` when `Re a > 0`. -/
private lemma re_div_one_add_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a / (1 + a)).re := by
  have h1 : (1 + a) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  rw [div_re]
  have hn : 0 < normSq (1 + a) := normSq_pos.mpr h1
  have : a.re * (1 + a).re / normSq (1 + a) + a.im * (1 + a).im / normSq (1 + a) =
      (a.re * (1 + a.re) + a.im * a.im) / normSq (1 + a) := by
    simp only [add_re, one_re, add_im, one_im, zero_add]; ring
  rw [this]
  exact div_pos (by nlinarith [mul_self_nonneg a.im]) hn

/-- `(w^{-1/2})² = 1/w` for every complex `w`. -/
lemma cpow_neg_one_half_sq (w : ℂ) : (w ^ (-(1 / 2) : ℂ)) ^ 2 = w⁻¹ := by
  rw [cpow_neg, inv_pow, Carlson.cpow_half_sq]

/-- The complementary modulus of `k ∈ jacobiModulusDomain` has positive real part. -/
lemma re_jacobiComodulus_pos {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    0 < (jacobiComodulus k).re := (jacobiComodulus_mem_jacobiModulusDomain hk).1

/-- The complementary modulus `k' = √(1 - k²)` is holomorphic on `jacobiModulusDomain`. -/
lemma differentiableAt_jacobiComodulus {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    DifferentiableAt ℂ jacobiComodulus k := by
  have hk' := hk
  rw [jacobiModulusDomain_eq] at hk'
  exact (by fun_prop : DifferentiableAt ℂ (fun k : ℂ => 1 - k ^ 2) k).cpow_const hk'.2

/-- Square-root branch selection by the identity theorem. -/
lemma eqOn_of_sq_eq_of_re_pos {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f jacobiModulusDomain)
    (hg : DifferentiableOn ℂ g jacobiModulusDomain)
    (hsq : ∀ x : ℝ, 0 < x → x < 1 → f x ^ 2 = g x ^ 2)
    (hfr : ∀ x : ℝ, 0 < x → x < 1 → 0 < (f x).re)
    (hgr : ∀ x : ℝ, 0 < x → x < 1 → 0 < (g x).re) : Set.EqOn f g jacobiModulusDomain := by
  refine eqOn_jacobiModulusDomain_of_real hf hg fun x h0 h1 => ?_
  have h : (f x - g x) * (f x + g x) = 0 := by linear_combination hsq x h0 h1
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg re h
    simp only [add_re, zero_re] at this
    linarith [hfr x h0 h1, hgr x h0 h1]

/-- Composition of Glaisher's quotient at a constant real theta argument with `τ(k)`. -/
private lemma differentiableOn_jacobiGlaisher_comp_jacobiTau (p q : JacobiLetter) (c : ℂ)
    (hq : ∀ τ : ℂ, 0 < τ.im → jacobiLetterTheta q c τ ≠ 0) :
    DifferentiableOn ℂ (fun k => jacobiGlaisher p q c (jacobiTau k)) jacobiModulusDomain := by
  refine differentiableOn_comp_jacobiTau fun τ hτ => ?_
  have hl : ∀ r : JacobiLetter, DifferentiableAt ℂ (fun σ => jacobiLetterTheta r c σ) τ :=
    fun r => (differentiableAt_jacobiLetterTheta_uncurry r (x := (c, τ)) hτ).comp τ
      (f := fun σ : ℂ => (c, σ)) (by fun_prop)
  unfold jacobiGlaisher
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte]; exact differentiableAt_const _
  · simp only [hpq, ↓reduceIte]; exact (hl p).div (hl q) (hq τ hτ)

/-- The theta argument of `K/2` is `π/4`, for `k ∈ jacobiModulusDomain`. -/
private lemma jacobiThetaArgument_completeEllipticK_div_two {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiThetaArgument (completeEllipticK k / 2) k = ((1 / 4 : ℝ) : ℂ) * π := by
  have := completeEllipticK_ne_zero hk
  rw [jacobiThetaArgument]; push_cast; field_simp; ring

/-- No normalized theta function of a letter vanishes at `π/4`, for `Im τ > 0`. -/
private lemma jacobiLetterTheta_pi_div_four_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (r : JacobiLetter) :
    jacobiLetterTheta r (((1 / 4 : ℝ) : ℂ) * π) τ ≠ 0 := by
  obtain ⟨h4, h3, h1⟩ := jacobiThetaTau_real_mul_pi_ne_zero hτ (1 / 4)
  have n2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have n3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have n4 := jacobiThetaFourTau_zero_ne_zero hτ
  have hnz : ∀ m : ℤ, (1 / 4 : ℝ) ≠ m := by
    intro m hm
    have h1 : (0 : ℝ) < m := by rw [← hm]; norm_num
    have h2 : (m : ℝ) < 1 := by rw [← hm]; norm_num
    have : (0 : ℤ) < m := by exact_mod_cast h1
    have : m < 1 := by exact_mod_cast h2
    omega
  have hnz' : ∀ m : ℤ, (-(1 / 4) : ℝ) ≠ m := by
    intro m hm
    have h1 : (-1 : ℝ) < m := by rw [← hm]; norm_num
    have h2 : (m : ℝ) < 0 := by rw [← hm]; norm_num
    have : (-1 : ℤ) < m := by exact_mod_cast h1
    have : m < 0 := by exact_mod_cast h2
    omega
  cases r <;> simp only [jacobiLetterTheta]
  · exact mul_ne_zero (div_ne_zero n3 (mul_ne_zero n2 n4)) (h1 hnz)
  · refine div_ne_zero ?_ n2
    have h := (jacobiThetaTau_real_mul_pi_ne_zero hτ (-(1 / 4))).2.2 hnz'
    have e : jacobiThetaOneTau (((-(1 / 4) : ℝ) : ℂ) * π) τ =
        -jacobiThetaTwoTau (((1 / 4 : ℝ) : ℂ) * π) τ := by
      rw [jacobiThetaOneTau]; congr 2; push_cast; ring
    rw [e] at h; exact fun h' => h (by rw [h', neg_zero])
  · exact div_ne_zero h3 n3
  · exact div_ne_zero h4 n4

/-- For `m < 1`, the real amplitude `u ↦ am(u, m)` is strictly increasing. -/
theorem strictMono_jacobiAmOfParameter {m : ℝ} (hm : m < 1) : StrictMono fun u =>
    Real.jacobiAmOfParameter u m := by
  simp only [Real.jacobiAmOfParameter, hm, ↓reduceDIte]
  exact (Real.incompleteEllipticFOfParameterOrderIso hm).symm.strictMono

/-- The values at `K/2` up to the choice of square roots. -/
lemma jacobi_completeEllipticK_div_two_relations {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiDn (completeEllipticK k / 2) k ^ 2 = jacobiComodulus k ∧
      jacobiSn (completeEllipticK k / 2) k ^ 2 * (1 + jacobiComodulus k) = 1 ∧
      jacobiCn (completeEllipticK k / 2) k =
        jacobiSn (completeEllipticK k / 2) k * jacobiDn (completeEllipticK k / 2) k := by
  have hτ := jacobiTau_im_pos hk
  set u := completeEllipticK k / 2 with hu
  have hreg : ∀ r, IsJacobiRegular r u k := fun r => by
    unfold IsJacobiRegular; rw [hu, jacobiThetaArgument_completeEllipticK_div_two hk];
        exact jacobiLetterTheta_pi_div_four_ne_zero hτ r
  have hd : jacobiDn u k ≠ 0 := jacobiPQ_ne_zero (by decide) (hreg .d) (hreg .n)
  have hm : -u + completeEllipticK k = u := by rw [hu]; ring
  have e1 := (jacobiSn_shift hk (-u)).1
  have e3 := (jacobiDn_shift hk (-u)).1
  rw [hm] at e1 e3
  rw [jacobiCd, jacobiPQ_neg, ← jacobiCd] at e1
  rw [jacobiNd, jacobiPQ_neg, ← jacobiNd] at e3
  simp only [ne_eq, reduceCtorEq, not_true_eq_false,
    ↓reduceIte] at e1 e3
  obtain ⟨-, -, -, -, -, -, hsd, hcd, hnd⟩ := jacobiPQ_eq_div_of_regular_n (hreg .n)
  rw [hcd] at e1; rw [hnd] at e3
  obtain ⟨hsc, -⟩ := jacobi_sq_sum hk (hreg .n)
  have hdd : jacobiDn u k ^ 2 = jacobiComodulus k := by
    field_simp at e3; linear_combination e3
  refine ⟨hdd, ?_, ?_⟩
  · field_simp at e1
    have hc : jacobiCn u k = jacobiSn u k * jacobiDn u k := by linear_combination -e1
    rw [hc] at hsc
    linear_combination hsc - jacobiSn u k ^ 2 * hdd
  · field_simp at e1; linear_combination -e1

/-- Table 22.5.2: `sn`, `cn`, `dn` at `z = K/2` (principal powers). -/
@[dlmf 22.5.T2]
theorem jacobiSnCnDn_half_completeEllipticK {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiSn (completeEllipticK k / 2) k = (1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ) ∧
      jacobiCn (completeEllipticK k / 2) k = (jacobiComodulus k / (1 + jacobiComodulus k)) ^
          (1 / 2 : ℂ) ∧
      jacobiDn (completeEllipticK k / 2) k = jacobiComodulus k ^ (1 / 2 : ℂ) := by
  -- holomorphy of the three left-hand sides
  have hL : ∀ p q : JacobiLetter, q ≠ .s → DifferentiableOn ℂ
      (fun k => jacobiPQ p q (completeEllipticK k / 2) k) jacobiModulusDomain := by
    intro p q _
    refine (differentiableOn_jacobiGlaisher_comp_jacobiTau p q _
      fun τ hτ => jacobiLetterTheta_pi_div_four_ne_zero hτ q).congr fun k hk => ?_
    simp only [jacobiPQ, jacobiThetaArgument_completeEllipticK_div_two hk]
  have hkd : DifferentiableOn ℂ jacobiComodulus jacobiModulusDomain := fun k hk =>
    (differentiableAt_jacobiComodulus hk).differentiableWithinAt
  have hslit : ∀ {w : ℂ}, 0 < w.re → w ∈ slitPlane := fun h => Or.inl h
  have h1re : ∀ k ∈ jacobiModulusDomain, 0 < (1 + jacobiComodulus k).re := fun k hk => by
    simp only [add_re, one_re]; linarith [re_jacobiComodulus_pos hk]
  -- real positivity of the left-hand sides
  have hreal : ∀ x : ℝ, 0 < x → x < 1 → ∀ p : JacobiLetter, p ≠ .s → ∀ q : JacobiLetter,
      jacobiPQ q .n (completeEllipticK x / 2) x = jacobiPQ q .n
        ((Real.completeEllipticKOfParameter (x ^ 2) / 2 : ℝ) : ℂ) x := by
    intro x h0 h1 _ _ q
    rw [completeEllipticK_ofReal (by nlinarith)]; push_cast; rfl
  have hm : ∀ x : ℝ, 0 < x → x < 1 → x ^ 2 < 1 := fun x h0 h1 => by nlinarith
  have hamm : ∀ x : ℝ, 0 < x → x < 1 →
      0 < Real.jacobiAmOfParameter (Real.completeEllipticKOfParameter (x ^ 2) / 2) (x ^ 2) ∧
        Real.jacobiAmOfParameter (Real.completeEllipticKOfParameter (x ^ 2) / 2)
            (x ^ 2) < π / 2 := by
    intro x h0 h1
    have hK := Real.completeEllipticKOfParameter_pos (hm x h0 h1)
    have a := strictMono_jacobiAmOfParameter (hm x h0 h1)
        (show 0 < Real.completeEllipticKOfParameter (x ^ 2) / 2 by
      positivity)
    have b := strictMono_jacobiAmOfParameter (hm x h0 h1)
      (show Real.completeEllipticKOfParameter (x ^ 2) / 2 <
          Real.completeEllipticKOfParameter (x ^ 2) by linarith)
    simp only [Real.jacobiAmOfParameter_zero (hm x h0 h1),
        Real.jacobiAmOfParameter_completeEllipticKOfParameter (hm x h0 h1)] at a b
    exact ⟨a, b⟩
  refine ⟨?_, ?_, ?_⟩
  · refine eqOn_of_sq_eq_of_re_pos (f := fun k => jacobiSn (completeEllipticK k / 2) k)
      (g := fun k => (1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ)) (hL .s .n (by decide))
      ?_ (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) hk
    · intro k hk
      exact ((hkd k hk).const_add 1).cpow_const (hslit (h1re k hk))
        |>.differentiableAt (isOpen_jacobiModulusDomain.mem_nhds hk) |>.differentiableWithinAt
    · have h := (jacobi_completeEllipticK_div_two_relations
          (ofReal_mem_jacobiModulusDomain h0 h1)).2.1
      have hne : (1 + jacobiComodulus x) ≠ 0 := fun h' => by
        have := h1re x (ofReal_mem_jacobiModulusDomain h0 h1); rw [h'] at this; simp at this
      rw [cpow_neg_one_half_sq]
      field_simp
      linear_combination h
    · simp only [jacobiSn]
      rw [hreal x h0 h1 .c (by decide) .s, ← jacobiSn, jacobiSn_ofReal h0 h1, ofReal_re,
        Real.jacobiSnOfParameter]
      exact Real.sin_pos_of_pos_of_lt_pi (hamm x h0 h1).1 (by linarith [(hamm x h0 h1).2,
        Real.pi_pos])
    · exact re_cpow_neg_one_half_pos (h1re x (ofReal_mem_jacobiModulusDomain h0 h1))
  · have hne : ∀ k ∈ jacobiModulusDomain, (1 + jacobiComodulus k) ≠ 0 := fun k hk h' => by
      have := h1re k hk; rw [h'] at this; simp at this
    refine eqOn_of_sq_eq_of_re_pos (f := fun k => jacobiCn (completeEllipticK k / 2) k)
      (g := fun k => (jacobiComodulus k / (1 + jacobiComodulus k)) ^ (1 / 2 : ℂ))
      (hL .c .n (by decide)) ?_ (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) hk
    · intro k hk
      exact ((hkd k hk).div ((hkd k hk).const_add 1) (hne k hk)).cpow_const
        (hslit (re_div_one_add_pos (re_jacobiComodulus_pos hk)))
        |>.differentiableAt (isOpen_jacobiModulusDomain.mem_nhds hk) |>.differentiableWithinAt
    · obtain ⟨hd, hs, hc⟩ :=
          jacobi_completeEllipticK_div_two_relations (ofReal_mem_jacobiModulusDomain h0 h1)
      have hn := hne x (ofReal_mem_jacobiModulusDomain h0 h1)
      rw [Carlson.cpow_half_sq, hc, mul_pow, hd]
      field_simp
      linear_combination jacobiComodulus x * hs
    · simp only [jacobiCn]
      rw [hreal x h0 h1 .c (by decide) .c, ← jacobiCn, jacobiCn_ofReal h0 h1, ofReal_re,
        Real.jacobiCnOfParameter]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(hamm x h0 h1).1, Real.pi_pos],
        (hamm x h0 h1).2⟩
    · exact re_cpow_one_half_pos (re_div_one_add_pos
        (re_jacobiComodulus_pos (ofReal_mem_jacobiModulusDomain h0 h1)))
  · refine eqOn_of_sq_eq_of_re_pos (f := fun k => jacobiDn (completeEllipticK k / 2) k)
      (g := fun k => jacobiComodulus k ^ (1 / 2 : ℂ))
      (hL .d .n (by decide)) ?_ (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) hk
    · intro k hk
      exact (hkd k hk).cpow_const (hslit (re_jacobiComodulus_pos hk))
        |>.differentiableAt (isOpen_jacobiModulusDomain.mem_nhds hk) |>.differentiableWithinAt
    · rw [Carlson.cpow_half_sq];
          exact (jacobi_completeEllipticK_div_two_relations
              (ofReal_mem_jacobiModulusDomain h0 h1)).1
    · simp only [jacobiDn]
      rw [hreal x h0 h1 .c (by decide) .d, ← jacobiDn, jacobiDn_ofReal h0 h1, ofReal_re]
      exact Real.jacobiDnOfParameter_pos (hm x h0 h1) _
    · exact re_cpow_one_half_pos (re_jacobiComodulus_pos (ofReal_mem_jacobiModulusDomain h0 h1))

/-- Table 22.5.2: `sn`, `cn`, `dn` at `z = 3K/2` (principal powers). -/
@[dlmf 22.5.T2]
theorem jacobiSnCnDn_three_halves_completeEllipticK {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiSn (3 * completeEllipticK k / 2) k = (1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ) ∧
      jacobiCn (3 * completeEllipticK k / 2) k = -(jacobiComodulus k / (1 + jacobiComodulus k)) ^
          (1 / 2 : ℂ) ∧
      jacobiDn (3 * completeEllipticK k / 2) k = jacobiComodulus k ^ (1 / 2 : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := jacobiSnCnDn_half_completeEllipticK hk
  have e : 3 * completeEllipticK k / 2 = -(completeEllipticK k / 2) + 2 *
      completeEllipticK k := by ring
  rw [e, (jacobiSn_shift hk _).2.2.2.1, (jacobiCn_shift hk _).2.2.2.1,
    (jacobiDn_shift hk _).2.2.2.1, jacobiSn, jacobiCn, jacobiDn, jacobiPQ_neg,
    jacobiPQ_neg, jacobiPQ_neg, ← jacobiSn, ← jacobiCn, ← jacobiDn, h1, h2, h3]
  simp

/-- `|Im a| < Re a` (argument in `(-π/4, π/4)`). -/
@[expose]
def AbsImLtRe (a : ℂ) : Prop := |a.im| < a.re

/-- If `Re w > 0`, then `√w` satisfies `|Im √w| < Re √w`. -/
private lemma abs_im_lt_re_cpow_one_half {w : ℂ} (hw : 0 < w.re) : AbsImLtRe (w ^ (1 / 2 : ℂ)) := by
  have h := Carlson.cpow_half_sq w
  have hr := re_cpow_one_half_pos hw
  set a := w ^ (1 / 2 : ℂ)
  have : w.re = a.re ^ 2 - a.im ^ 2 := by rw [← h]; simp [pow_two]
  unfold AbsImLtRe
  rw [abs_lt]; constructor <;> nlinarith

/-- The sector `|Im a| < Re a` is closed under inversion. -/
private lemma abs_im_lt_re_inv {a : ℂ} (ha : AbsImLtRe a) : AbsImLtRe a⁻¹ := by
  unfold AbsImLtRe at *
  have h0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hn := normSq_pos.mpr h0
  rw [inv_re, inv_im, neg_div, abs_neg, abs_div, abs_of_pos hn]
  exact div_lt_div_of_pos_right ha hn

/-- A point of the sector `|Im a| < Re a` has positive real part. -/
private lemma re_pos_of_abs_im_lt_re {a : ℂ} (ha : AbsImLtRe a) : 0 < a.re :=
  lt_of_le_of_lt (abs_nonneg _) ha

/-- The product of two points of the sector `|Im a| < Re a` has positive real part. -/
private lemma re_mul_pos_of_abs_im_lt_re {a b : ℂ} (ha : AbsImLtRe a) (hb : AbsImLtRe b) : 0 <
    (a * b).re := by
  unfold AbsImLtRe at ha hb
  rw [mul_re]
  have := abs_mul a.im b.im
  have h1 : a.im * b.im ≤ |a.im| * |b.im| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |a.im| * |b.im| < a.re * b.re := mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
  linarith

/-- Uniqueness of a square root with positive real part. -/
lemma eq_of_sq_eq_of_re_pos {a b : ℂ} (h : a ^ 2 = b ^ 2) (ha : 0 < a.re) (hb : 0 < b.re) :
    a = b := by
  have h' : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h' | h'
  · exact sub_eq_zero.mp h'
  · have := congrArg re h'; simp only [add_re, zero_re] at this; linarith

/-- The complementary modulus is an involution on `jacobiModulusDomain`: `(k')' = k`. -/
private lemma jacobiComodulus_jacobiComodulus {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiComodulus (jacobiComodulus k) = k := by
  have hsl : k ^ 2 ∈ slitPlane := by
    rcases sq_im_ne_zero_or_mem_Ioo_of_mem_jacobiModulusDomain hk with h | ⟨-, h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  rw [jacobiComodulus, jacobiComodulus_sq, sub_sub_cancel]
  exact eq_of_sq_eq_of_re_pos (Carlson.cpow_half_sq _) (Carlson.re_cpow_half_pos hsl) hk.1

/-- Table 22.5.2: `sn`, `cn`, `dn` at `z = iK'/2` (principal powers). -/
@[dlmf 22.5.T2]
theorem jacobiSnCnDn_half_I_mul_completeEllipticKPrime {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiSn (I * completeEllipticKPrime k / 2) k = I * k ^ (-(1 / 2) : ℂ) ∧
      jacobiCn (I * completeEllipticKPrime k / 2) k = (1 + k) ^ (1 / 2 : ℂ) * k ^ (-(1 / 2) : ℂ) ∧
      jacobiDn (I * completeEllipticKPrime k / 2) k = (1 + k) ^ (1 / 2 : ℂ) := by
  have hk' := jacobiComodulus_mem_jacobiModulusDomain hk
  have hkk := jacobiComodulus_jacobiComodulus hk
  obtain ⟨s1, c1, d1⟩ := jacobiSnCnDn_half_completeEllipticK hk'
  rw [hkk] at s1 c1 d1
  have hτ' := jacobiTau_im_pos hk'
  have hreg : IsJacobiRegular .n (completeEllipticK (jacobiComodulus k) / 2)
      (jacobiComodulus k) := by
    unfold IsJacobiRegular; rw [jacobiThetaArgument_completeEllipticK_div_two hk'];
        exact jacobiLetterTheta_pi_div_four_ne_zero hτ' _
  obtain ⟨-, -, -, hsc, hdc, hnc, -, -, -⟩ := jacobiPQ_eq_div_of_regular_n hreg
  obtain ⟨t1, t2, t3, -⟩ := jacobi_imaginary_transformation hk
    (completeEllipticK (jacobiComodulus k) / 2)
  have e : I * completeEllipticKPrime k / 2 = I * (completeEllipticK (jacobiComodulus k) / 2) := by
    rw [completeEllipticK_jacobiComodulus_eq_completeEllipticKPrime]; ring
  rw [e, t1, t2, t3, hsc, hdc, hnc, s1, c1, d1]
  have hk0 : k ≠ 0 := fun h => by have := hk.1; rw [h] at this; simp at this
  have hre1 : 0 < (1 + k).re := by simp only [add_re, one_re]; linarith [hk.1]
  have h1k : 1 + k ≠ 0 := fun h => by rw [h] at hre1; simp at hre1
  have hq := re_div_one_add_pos hk.1
  have gS : AbsImLtRe ((1 + k) ^ (-(1 / 2) : ℂ)) := by
    rw [cpow_neg]; exact abs_im_lt_re_inv (abs_im_lt_re_cpow_one_half hre1)
  have gC := abs_im_lt_re_cpow_one_half hq
  have gCi := abs_im_lt_re_inv gC
  have gK : AbsImLtRe (k ^ (-(1 / 2) : ℂ)) := by
    rw [cpow_neg]; exact abs_im_lt_re_inv (abs_im_lt_re_cpow_one_half hk.1)
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    refine eq_of_sq_eq_of_re_pos ?_
        (by rw [div_eq_mul_inv]; exact re_mul_pos_of_abs_im_lt_re gS gCi)
      (re_pos_of_abs_im_lt_re gK)
    rw [div_pow, cpow_neg_one_half_sq, Carlson.cpow_half_sq, cpow_neg_one_half_sq]
    field_simp
  · refine eq_of_sq_eq_of_re_pos ?_ (by rw [one_div]; exact re_pos_of_abs_im_lt_re gCi)
      (re_mul_pos_of_abs_im_lt_re (abs_im_lt_re_cpow_one_half hre1) gK)
    rw [div_pow, mul_pow, cpow_neg_one_half_sq, Carlson.cpow_half_sq, Carlson.cpow_half_sq]
    field_simp
  · have hr : 0 < (k ^ (1 / 2 : ℂ) / (k / (1 + k)) ^ (1 / 2 : ℂ)).re := by
      rw [div_eq_mul_inv]; exact re_mul_pos_of_abs_im_lt_re (abs_im_lt_re_cpow_one_half hk.1) gCi
    refine eq_of_sq_eq_of_re_pos ?_ hr (re_cpow_one_half_pos hre1)
    rw [div_pow, Carlson.cpow_half_sq, Carlson.cpow_half_sq, Carlson.cpow_half_sq]
    field_simp

/-- Table 22.5.2: `sn`, `cn`, `dn` at `z = 3iK'/2` (principal powers). -/
@[dlmf 22.5.T2]
theorem jacobiSnCnDn_three_halves_I_mul_completeEllipticKPrime
    {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiSn (3 * (I * completeEllipticKPrime k) / 2) k = -(I * k ^ (-(1 / 2) : ℂ)) ∧
      jacobiCn (3 * (I * completeEllipticKPrime k) / 2) k =
          -((1 + k) ^ (1 / 2 : ℂ) * k ^ (-(1 / 2) : ℂ)) ∧
      jacobiDn (3 * (I * completeEllipticKPrime k) / 2) k = -(1 + k) ^ (1 / 2 : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := jacobiSnCnDn_half_I_mul_completeEllipticKPrime hk
  have e : 3 * (I * completeEllipticKPrime k) / 2 = -(I * completeEllipticKPrime k / 2) +
      2 * (I * completeEllipticKPrime k) := by ring
  rw [e, (jacobiSn_shift hk _).2.2.2.2.2, (jacobiCn_shift hk _).2.2.2.2.2,
    (jacobiDn_shift hk _).2.2.2.2.2, jacobiSn, jacobiCn, jacobiDn, jacobiPQ_neg,
    jacobiPQ_neg, jacobiPQ_neg, ← jacobiSn, ← jacobiCn, ← jacobiDn, h1, h2, h3]
  simp

/-- `θ₄((a + bτ)π | τ) ≠ 0` for real `a`, `b` with `b` not a half-odd integer, for `Im τ > 0`. -/
private lemma jacobiThetaFourTau_ne_zero_of_ne_half {τ : ℂ} (hτ : 0 < τ.im) (a b : ℝ)
    (hb : ∀ n : ℤ, b ≠ n + 1 / 2) :
    jacobiThetaFourTau (((a : ℂ) + b * τ) * π) τ ≠ 0 := by
  rw [Ne, (DLMF.Theta.jacobiThetaTau_eq_zero_iff hτ _).2.2.2]
  rintro ⟨m, n, h⟩
  have h' : ((a - m : ℝ) : ℂ) + ((b - (n + 1 / 2) : ℝ) : ℂ) * τ = 0 := by
    have := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) h
    push_cast; linear_combination this
  have := DLMF.Theta.eq_zero_of_lattice_point_eq_zero hτ (a := a - m) (b := b - (n + 1 / 2))
    (by rw [h', zero_mul])
  exact hb n (by linarith [this.2])

/-- The letter `n` is regular at `iK'/2`, for `k ∈ jacobiModulusDomain`. -/
lemma isJacobiRegular_n_I_mul_completeEllipticKPrime_div_two {k : ℂ}
    (hk : k ∈ jacobiModulusDomain) :
    IsJacobiRegular .n (I * completeEllipticKPrime k / 2) k := by
  have hτ := jacobiTau_im_pos hk
  have hK := completeEllipticK_ne_zero hk
  unfold IsJacobiRegular
  have hz : jacobiThetaArgument (I * completeEllipticKPrime k / 2) k =
      (((0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * jacobiTau k) * π := by
    rw [jacobiThetaArgument, jacobiTau]; push_cast; field_simp; ring
  rw [hz, jacobiLetterTheta]
  refine div_ne_zero (jacobiThetaFourTau_ne_zero_of_ne_half hτ 0 (1 / 4) fun n h => ?_)
    (jacobiThetaFourTau_zero_ne_zero hτ)
  have h1 : (4 * n + 1 : ℝ) = 0 := by linarith
  have h2 : (4 * n + 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

/-- Every letter is regular at `K/2`, for `k ∈ jacobiModulusDomain`. -/
lemma isJacobiRegular_completeEllipticK_div_two {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (r : JacobiLetter) :
    IsJacobiRegular r (completeEllipticK k / 2) k := by
  unfold IsJacobiRegular; rw [jacobiThetaArgument_completeEllipticK_div_two hk]
  exact jacobiLetterTheta_pi_div_four_ne_zero (jacobiTau_im_pos hk) r

end DLMF.JacobiElliptic
end
end
