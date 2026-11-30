/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Theta.Basic.Definitions
public import DLMF.Weierstrass.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.Theta.ZeroValues
import DLMF.Weierstrass.Addition.AdditionAndDuplication
import DLMF.Theta.Identities.AdditionAndLanden
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Periodicity
import DLMF.Elliptic.Basic.ThetaPeriodicity
import DLMF.Weierstrass.Basic.LatticesAndSigma
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.RemovableSingularity
public import DLMF.Weierstrass.Relations.SigmaTheta

/-!
# Weierstrass functions in terms of theta functions

Theta-function representations of the lattice roots, of `℘`, of `η₁` and of `σ`
(DLMF 23.6.2–23.6.12). The construction of `σ` from `θ₁`, Legendre's relation (DLMF 23.2.14)
and the quasi-periodicity of `σ` along lattice vectors (DLMF 23.2.17) live in
`DLMF.Weierstrass.Relations.SigmaTheta`.

## Main results

* `weierstrassZeta_eq_jacobiThetaOneTau_logDeriv`: `ζ` as a logarithmic derivative of `θ₁`
  (DLMF 23.6.13).
* `e_one_eq_theta`
, `e_two_eq_theta`, `e_three_eq_theta`: DLMF 23.6.2–23.6.4.
* `weierstrassP_sub_e_one_eq_theta`, `weierstrassP_sub_e_two_eq_theta`,
  `weierstrassP_sub_e_three_eq_theta`: DLMF 23.6.5–23.6.7.
* `eta_one_eq_theta`: DLMF 23.6.8.
* `weierstrassSigma_eq_theta`: DLMF 23.6.9.
* `weierstrassSigma_ω₁_eq_theta`, `weierstrassSigma_ω₂_eq_theta`,
  `weierstrassSigma_ω₃_eq_theta`: DLMF 23.6.10–23.6.12, with `q^{1/4} = e^{iπτ/4}`.

## Implementation notes

The conventions for theta functions are described in the module docstring of
`DLMF.Weierstrass.Relations`.
-/

public section

open Complex PeriodPair DLMF.Elliptic DLMF.Theta DLMF.JacobiElliptic MeasureTheory

open scoped Real

open Filter Topology

noncomputable section

namespace DLMF.Weierstrass

namespace HalfPeriods

variable (H : HalfPeriods)

/-- For an entire `φ` with `φ(0) = 0`, `φ'(0) ≠ 0`, `φ''(0) = 0`:
`(φ'/φ)'(w) + 1/w² → φ'''(0)/(3φ'(0))` as `w → 0`. -/
private lemma tendsto_deriv_logDeriv_add_inv_sq {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (h0 : φ 0 = 0)
    (hc : deriv φ 0 ≠ 0) (h2 : iteratedDeriv 2 φ 0 = 0) :
    Tendsto (fun w => deriv (fun z => deriv φ z / φ z) w + 1 / w ^ 2) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 3 φ 0 / (3 * deriv φ 0))) := by
  set ψ := dslope φ 0 with hψdef
  have hψ : Differentiable ℂ ψ := fun x =>
    (((Complex.differentiableOn_dslope Filter.univ_mem).mpr hφ.differentiableOn) x
      (Set.mem_univ x)).differentiableAt Filter.univ_mem
  have hψ1 : Differentiable ℂ (deriv ψ) := fun z => ((hψ.analyticAt z).deriv).differentiableAt
  have hψ2 : Differentiable ℂ (deriv (deriv ψ)) := fun z =>
    ((hψ1.analyticAt z).deriv).differentiableAt
  have hφψ : φ = fun w => w * ψ w := by
    funext w; have := sub_smul_dslope_of_zero h0 w; simp only [sub_zero, smul_eq_mul] at this
    exact this.symm
  have hψ0 : ψ 0 = deriv φ 0 := dslope_same φ 0
  have hd1 : deriv φ = fun w => ψ w + w * deriv ψ w := by
    funext w; rw [hφψ]
    have h : HasDerivAt (fun w => w * ψ w) (1 * ψ w + w * deriv ψ w) w :=
      (hasDerivAt_id' w).mul (hψ w).hasDerivAt
    rw [h.deriv]; ring
  have hd2 : deriv (deriv φ) = fun w => 2 * deriv ψ w + w * deriv (deriv ψ) w := by
    funext w; rw [hd1]
    have h : HasDerivAt (fun w => ψ w + w * deriv ψ w)
        (deriv ψ w + (1 * deriv ψ w + w * deriv (deriv ψ) w)) w :=
      (hψ w).hasDerivAt.add ((hasDerivAt_id' w).mul (hψ1 w).hasDerivAt)
    rw [h.deriv]; ring
  have hd3 : deriv (deriv (deriv φ)) 0 = 3 * deriv (deriv ψ) 0 := by
    rw [hd2]
    have h : HasDerivAt (fun w => 2 * deriv ψ w + w * deriv (deriv ψ) w)
        (2 * deriv (deriv ψ) 0 + (1 * deriv (deriv ψ) 0 + 0 * deriv (deriv (deriv ψ)) 0)) 0 :=
      ((hψ1 0).hasDerivAt.const_mul 2).add ((hasDerivAt_id' 0).mul (hψ2 0).hasDerivAt)
    rw [h.deriv]; ring
  have hi2 : iteratedDeriv 2 φ 0 = 2 * deriv ψ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  have hi3 : iteratedDeriv 3 φ 0 = 3 * deriv (deriv ψ) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3]
  have hψ'0 : deriv ψ 0 = 0 := by
    have := h2; rw [hi2] at this; simpa using this
  have hψne : ψ 0 ≠ 0 := by rwa [hψ0]
  set U : Set ℂ := {w | ψ w ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun hψ.continuous continuous_const
  have hU0 : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds hψne
  set R : ℂ → ℂ := fun w => (deriv (deriv ψ) w * ψ w - deriv ψ w ^ 2) / ψ w ^ 2 with hR
  have hRc : ContinuousAt R 0 := by
    have : ContinuousAt (fun w => (deriv (deriv ψ) w * ψ w - deriv ψ w ^ 2)) 0 :=
      ((hψ2.continuous.mul hψ.continuous).sub (hψ1.continuous.pow 2)).continuousAt
    exact this.div (hψ.continuous.pow 2).continuousAt (pow_ne_zero 2 hψne)
  have hR0 : R 0 = iteratedDeriv 3 φ 0 / (3 * deriv φ 0) := by
    simp only [hR, hψ'0, hi3, ← hψ0]; field_simp; ring
  rw [← hR0]
  refine (hRc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hU0, self_mem_nhdsWithin] with w hw hw0
  have hw0' : w ≠ 0 := hw0
  have hψw : ψ w ≠ 0 := hw
  -- `φ'/φ = 1/z + ψ'/ψ` near `w`
  have hev : (fun z => deriv φ z / φ z) =ᶠ[𝓝 w] fun z => z⁻¹ + deriv ψ z / ψ z := by
    filter_upwards [hUo.mem_nhds hw, isOpen_ne.mem_nhds hw0'] with z hz hz0
    have hz' : ψ z ≠ 0 := hz
    have hz0' : z ≠ 0 := hz0
    rw [hd1, hφψ]; field_simp
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun z => z⁻¹ + deriv ψ z / ψ z)
      (-(w ^ 2)⁻¹ + (deriv (deriv ψ) w * ψ w - deriv ψ w * deriv ψ w) / ψ w ^ 2) w :=
    (hasDerivAt_inv hw0').add ((hψ1 w).hasDerivAt.div (hψ w).hasDerivAt hψw)
  rw [h.deriv]
  simp only [hR]
  field_simp
  ring

/-- Derivative of the theta expression of 23.6.9. -/
private lemma hasDerivAt_weierstrassSigmaTheta (u : ℂ) :
    HasDerivAt H.weierstrassSigmaTheta
      (H.weierstrassSigmaTheta u * (H.eta 1 / H.ω₁ * u) +
        2 * H.ω₁ * cexp (H.eta 1 * u ^ 2 / (2 * H.ω₁)) *
          (deriv (fun w => jacobiThetaOneTau w H.tau) (π * u / (2 * H.ω₁)) * (π / (2 * H.ω₁))) /
          (π * jacobiThetaOneDerivNullTau H.tau)) u := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hθ := (H.differentiable_jacobiThetaOneTau_tau (π * u / (2 * H.ω₁))).hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ => π * z / (2 * H.ω₁)) (π * 1 / (2 * H.ω₁)) u :=
    ((hasDerivAt_id u).const_mul (π : ℂ)).div_const _
  have h1 := hθ.comp u hlin
  have hE : HasDerivAt (fun z : ℂ => cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)))
      (cexp (H.eta 1 * u ^ 2 / (2 * H.ω₁)) * (H.eta 1 * (↑2 * u ^ (2 - 1)) / (2 * H.ω₁))) u := by
    have := ((hasDerivAt_pow 2 u).const_mul (H.eta 1)).div_const (2 * H.ω₁)
    exact this.cexp
  have h := ((hE.const_mul (2 * H.ω₁)).mul h1).div_const (π * jacobiThetaOneDerivNullTau H.tau)
  convert h using 1
  · funext x; simp only [weierstrassSigmaTheta, Pi.mul_apply, Function.comp_def]
  · simp only [weierstrassSigmaTheta, Function.comp_def]
    field_simp
    ring

/-- DLMF 23.6.13 (helper form). -/
lemma weierstrassZeta_eq_jacobiThetaOneTau_logDeriv {u : ℂ} (hu : u ∉ H.lattice) :
    H.weierstrassZeta u = H.eta 1 / H.ω₁ * u + π / (2 * H.ω₁) *
      (deriv (fun z ↦ jacobiThetaOneTau z H.tau) (π * u / (2 * H.ω₁)) /
        jacobiThetaOneTau (π * u / (2 * H.ω₁)) H.tau) := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hσ : Weierstrass.weierstrassSigma H.periodPair = H.weierstrassSigmaTheta :=
    funext H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1
  have hne : H.weierstrassSigmaTheta u ≠ 0 := fun h =>
      hu ((H.weierstrassSigmaTheta_eq_zero_iff u).mp h)
  have hθ : jacobiThetaOneTau (π * u / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h; apply hne; simp [weierstrassSigmaTheta, h]
  rw [HalfPeriods.weierstrassZeta, weierstrassZeta_eq_deriv_div _ hu, hσ,
    (H.hasDerivAt_weierstrassSigmaTheta u).deriv, add_div, mul_div_cancel_left₀ _ hne]
  congr 1
  simp only [weierstrassSigmaTheta]
  field_simp

/-- `℘(u) = -η₁/ω₁ - (π/(2ω₁))² (θ₁'/θ₁)'(πu/(2ω₁))` for `u ∉ 𝕃`. -/
lemma weierstrassP_eq_neg_deriv_jacobiThetaOneTau_logDeriv {u : ℂ} (hu : u ∉ H.lattice) :
    H.weierstrassP u = -(H.eta 1 / H.ω₁) - (π / (2 * H.ω₁)) ^ 2 *
      deriv (fun z ↦ deriv (fun w ↦ jacobiThetaOneTau w H.tau) z / jacobiThetaOneTau z H.tau)
        (π * u / (2 * H.ω₁)) := by
  have hω := H.ω₁_ne_zero
  set θ : ℂ → ℂ := fun w => jacobiThetaOneTau w H.tau with hθdef
  have hθd : Differentiable ℂ θ := H.differentiable_jacobiThetaOneTau_tau
  have hθ'd : Differentiable ℂ (deriv θ) := fun z => ((hθd.analyticAt z).deriv).differentiableAt
  have hθne : ∀ v, v ∉ H.lattice → θ (π * v / (2 * H.ω₁)) ≠ 0 := by
    intro v hv h
    apply hv
    apply (H.weierstrassSigmaTheta_eq_zero_iff v).mp
    simp only [weierstrassSigmaTheta, div_eq_zero_iff, mul_eq_zero, exp_ne_zero, or_false]
    exact Or.inl (Or.inr h)
  have hopen : IsOpen (H.latticeᶜ : Set ℂ) := H.periodPair.isClosed_lattice.isOpen_compl
  have hev : Weierstrass.weierstrassZeta H.periodPair =ᶠ[𝓝 u] fun v => H.eta 1 / H.ω₁ * v +
      π / (2 * H.ω₁) * (deriv θ (π * v / (2 * H.ω₁)) / θ (π * v / (2 * H.ω₁))) := by
    filter_upwards [hopen.mem_nhds hu] with v hv using
        H.weierstrassZeta_eq_jacobiThetaOneTau_logDeriv hv
  have hL : HasDerivAt (fun z => deriv θ z / θ z)
      (deriv (fun z => deriv θ z / θ z) (π * u / (2 * H.ω₁))) (π * u / (2 * H.ω₁)) :=
    (((hθ'd _).div (hθd _) (hθne u hu))).hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ => π * z / (2 * H.ω₁)) (π * 1 / (2 * H.ω₁)) u :=
    ((hasDerivAt_id u).const_mul (π : ℂ)).div_const _
  have hR := (((hasDerivAt_id u).const_mul (H.eta 1 / H.ω₁)).add
    ((hL.comp u hlin).const_mul (π / (2 * H.ω₁))))
  have h := ((hasDerivAt_weierstrassZeta H.periodPair hu).congr_of_eventuallyEq hev.symm).unique hR
  simp only [HalfPeriods.weierstrassP]
  linear_combination -h

/-- DLMF 23.6.8 (helper form): `η₁ = -(π²/(12ω₁)) θ₁'''(0)/θ₁'(0)`. -/
lemma eta_one_eq_thetaOneTripleDerivNull :
    H.eta 1 = -(π ^ 2 / (12 * H.ω₁)) *
      (thetaOneTripleDerivNull H.tau / jacobiThetaOneDerivNullTau H.tau) := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set s : ℂ := π / (2 * H.ω₁) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero hπ (mul_ne_zero two_ne_zero hω)
  have hθ0 : jacobiThetaOneTau 0 H.tau = 0 := by
    simpa using jacobiThetaOneTau_lattice_eq_zero H.tau 0 0
  have hlog := tendsto_deriv_logDeriv_add_inv_sq H.differentiable_jacobiThetaOneTau_tau hθ0 hD
    (jacobiTheta_iteratedDeriv_zero_values H.tau).1
  have hmap : Tendsto (fun u : ℂ => s * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u : ℂ => s * u) (𝓝 0) (𝓝 (s * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_ne_zero hs0 hu
  have hA := ((hlog.comp hmap).const_mul (s ^ 2)).const_sub (-(H.eta 1 / H.ω₁))
  have hP : Tendsto (fun u => H.weierstrassP u - 1 / u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have := (analyticAt_weierstrassP_sub H.periodPair (zero_mem _)).continuousAt.tendsto
    simp only [sub_zero, PeriodPair.weierstrassP_zero] at this
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), H.weierstrassP u - 1 / u ^ 2 =
      -(H.eta 1 / H.ω₁) - s ^ 2 * ((fun w => deriv (fun z => deriv (fun w ↦ jacobiThetaOneTau w
        H.tau) z / jacobiThetaOneTau z H.tau) w + 1 / w ^ 2) ∘
        fun u => s * u) u := by
    filter_upwards [nhdsWithin_le_nhds (H.periodPair.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with u h1 h2
    have hu : u ∉ H.lattice := fun h => h1 ⟨h, h2⟩
    have hu0 : u ≠ 0 := h2
    rw [H.weierstrassP_eq_neg_deriv_jacobiThetaOneTau_logDeriv hu]
    simp only [Function.comp_apply]
    rw [show π * u / (2 * H.ω₁) = s * u by rw [hs]; ring]
    have hsu : s * u ≠ 0 := mul_ne_zero hs0 hu0
    field_simp
    rw [hs]
    field_simp
    ring
  have := tendsto_nhds_unique hP (hA.congr' (hev.mono fun u hu => hu.symm))
  rw [thetaOneTripleDerivNull]
  rw [hs, show deriv (fun w => jacobiThetaOneTau w H.tau) 0 = jacobiThetaOneDerivNullTau H.tau
    from rfl] at this
  field_simp at this ⊢
  linear_combination this

/-- `℘(z) - ℘(a) = -(πθ₁'(0))²/(4ω₁²) · θ₁(w+b)θ₁(w-b)/(θ₁(w)²θ₁(b)²)`, `w = πz/(2ω₁)`,
`b = πa/(2ω₁)`, for `z, a ∉ 𝕃`. -/
private lemma weierstrassP_sub_weierstrassP_eq_jacobiThetaOneTau {z a : ℂ} (hz : z ∉ H.lattice)
    (ha : a ∉ H.lattice) :
    H.weierstrassP z - H.weierstrassP a =
      -((π * jacobiThetaOneDerivNullTau H.tau) ^ 2 / (4 * H.ω₁ ^ 2)) *
        (jacobiThetaOneTau (π * z / (2 * H.ω₁) + π * a / (2 * H.ω₁)) H.tau *
          jacobiThetaOneTau (π * z / (2 * H.ω₁) - π * a / (2 * H.ω₁)) H.tau /
          (jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau ^ 2 *
            jacobiThetaOneTau (π * a / (2 * H.ω₁)) H.tau ^ 2)) := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 := weierstrassSigma_add_mul_sub H.periodPair hz ha
  have hσ := H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1
  rw [← HalfPeriods.weierstrassSigma, ← HalfPeriods.weierstrassSigma,
    ← HalfPeriods.weierstrassSigma, ← HalfPeriods.weierstrassSigma] at h3
  simp only [hσ, weierstrassSigmaTheta] at h3
  have hθz : jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h; apply hz; apply (H.weierstrassSigmaTheta_eq_zero_iff z).mp
    simp only [weierstrassSigmaTheta, h, mul_zero, zero_div]
  have hθa : jacobiThetaOneTau (π * a / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h; apply ha; apply (H.weierstrassSigmaTheta_eq_zero_iff a).mp
    simp only [weierstrassSigmaTheta, h, mul_zero, zero_div]
  rw [show π * (z + a) / (2 * H.ω₁) = π * z / (2 * H.ω₁) + π * a / (2 * H.ω₁) by ring,
    show π * (z - a) / (2 * H.ω₁) = π * z / (2 * H.ω₁) - π * a / (2 * H.ω₁) by ring] at h3
  have hE : cexp (H.eta 1 * (z + a) ^ 2 / (2 * H.ω₁)) * cexp (H.eta 1 * (z - a) ^ 2 / (2 * H.ω₁)) =
      cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) ^ 2 * cexp (H.eta 1 * a ^ 2 / (2 * H.ω₁)) ^ 2 := by
    rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have hez := exp_ne_zero (H.eta 1 * z ^ 2 / (2 * H.ω₁))
  have hea := exp_ne_zero (H.eta 1 * a ^ 2 / (2 * H.ω₁))
  simp only [HalfPeriods.weierstrassP]
  rw [← neg_sub, ← h3]
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁) + π * a / (2 * H.ω₁)) H.tau = Tp at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁) - π * a / (2 * H.ω₁)) H.tau = Tm at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau = Tz at *
  generalize jacobiThetaOneTau (π * a / (2 * H.ω₁)) H.tau = Ta at *
  generalize cexp (H.eta 1 * (z + a) ^ 2 / (2 * H.ω₁)) = Ep at *
  generalize cexp (H.eta 1 * (z - a) ^ 2 / (2 * H.ω₁)) = Em at *
  generalize cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) = Ez at *
  generalize cexp (H.eta 1 * a ^ 2 / (2 * H.ω₁)) = Ea at *
  field_simp
  linear_combination (-4 * Tp * Tm) * hE

/-- `θ₁(w ± π/2) = ±θ₂(w)`. -/
lemma jacobiThetaOneTau_add_sub_half_pi (w τ : ℂ) :
    jacobiThetaOneTau (w + π / 2) τ = jacobiThetaTwoTau w τ ∧
      jacobiThetaOneTau (w - π / 2) τ = -jacobiThetaTwoTau w τ := by
  refine ⟨(jacobiThetaTwoTau_half_periods w τ).1.symm, ?_⟩
  have h1 := (jacobiThetaTwoTau_half_periods (w - π) τ).1
  have h2 := jacobiThetaTwoTau_add_lattice (w - π) τ 1 0
  norm_num at h2
  rw [show w - π + π / 2 = w - π / 2 by ring] at h1
  rw [← h1]; linear_combination h2

/-- `e^{iπτ/2} θ₁(w + πτ/2) θ₁(w - πτ/2) = θ₄(w)²`. -/
private lemma exp_mul_jacobiThetaOneTau_add_sub_half_tau (w τ : ℂ) :
    cexp (π * I * τ / 2) * (jacobiThetaOneTau (w + π * τ / 2) τ *
      jacobiThetaOneTau (w - π * τ / 2) τ) = jacobiThetaFourTau w τ ^ 2 := by
  have h1 := (jacobiThetaFourTau_half_periods w τ).2.1
  have h2 := (jacobiThetaFourTau_half_periods (-w) τ).2.1
  rw [jacobiThetaFourTau_neg] at h2
  have hodd := jacobiThetaOneTau_neg (w - π * τ / 2) τ
  rw [show -(w - π * τ / 2) = -w + π * τ / 2 by ring] at hodd
  rw [pow_two]
  nth_rewrite 1 [h1]; rw [h2, hodd, thetaMultiplierM, thetaMultiplierM]
  have e : cexp (I * w + π * I * τ / 4) * cexp (I * -w + π * I * τ / 4) = cexp (π * I * τ / 2) := by
    rw [← exp_add]; congr 1; ring
  have hI : I ^ 2 = -1 := I_sq
  linear_combination (jacobiThetaOneTau (w + π * τ / 2) τ * jacobiThetaOneTau (w - π * τ / 2) τ *
    I ^ 2) * e + (cexp (π * I * τ / 2) * jacobiThetaOneTau (w + π * τ / 2) τ *
    jacobiThetaOneTau (w - π * τ / 2) τ) * hI

/-- `e^{iπτ/2} θ₁(w + c) θ₁(w - c) = -θ₃(w)²`, `c = π/2 + πτ/2`. -/
private lemma exp_mul_jacobiThetaOneTau_add_sub_half_pi_add_half_tau (w τ : ℂ) :
    cexp (π * I * τ / 2) * (jacobiThetaOneTau (w + (π / 2 + π * τ / 2)) τ *
      jacobiThetaOneTau (w - (π / 2 + π * τ / 2)) τ) = -jacobiThetaThreeTau w τ ^ 2 := by
  have h1 := (jacobiThetaThreeTau_half_periods w τ).2.2
  have h2 := (jacobiThetaThreeTau_half_periods (-w) τ).2.2
  rw [jacobiThetaThreeTau_neg] at h2
  have hodd := jacobiThetaOneTau_neg (w - (π / 2 + π * τ / 2)) τ
  rw [show -(w - (π / 2 + π * τ / 2)) = -w + π / 2 + π * τ / 2 by ring] at hodd
  rw [show w + (π / 2 + π * τ / 2) = w + π / 2 + π * τ / 2 by ring, pow_two]
  nth_rewrite 1 [h1]; rw [h2, hodd, thetaMultiplierM, thetaMultiplierM]
  have e : cexp (I * w + π * I * τ / 4) * cexp (I * -w + π * I * τ / 4) = cexp (π * I * τ / 2) := by
    rw [← exp_add]; congr 1; ring
  linear_combination (-(jacobiThetaOneTau (w + π / 2 + π * τ / 2) τ *
    jacobiThetaOneTau (w - (π / 2 + π * τ / 2)) τ)) * e

/-- 23.6.5 (helper form). -/
theorem weierstrassP_sub_e_one_eq_jacobiTheta_sq {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 1 =
      (π * jacobiThetaThreeTau 0 H.tau * jacobiThetaFourTau 0 H.tau *
          jacobiThetaTwoTau (π * z / (2 * H.ω₁)) H.tau /
        (2 * H.ω₁ * jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau)) ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : H.ω₁ ∉ H.lattice := H.halfPeriod_notMem (j := 1) (by simp)
  have h := H.weierstrassP_sub_weierstrassP_eq_jacobiThetaOneTau hz ha
  rw [show π * H.ω₁ / (2 * H.ω₁) = π / 2 by field_simp, (jacobiThetaOneTau_add_sub_half_pi _ _).1,
    (jacobiThetaOneTau_add_sub_half_pi _ _).2, show (π : ℂ) / 2 = 0 + π / 2 by ring,
    (jacobiThetaOneTau_add_sub_half_pi _ _).1, jacobiThetaOneDerivNullTau_eq_mul H.tau_im_pos] at h
  have hθz : jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h0; apply hz; apply (H.weierstrassSigmaTheta_eq_zero_iff z).mp
    simp only [weierstrassSigmaTheta, h0, mul_zero, zero_div]
  have h2 := (jacobiThetaNullTau_ne_zero H.tau_im_pos).1
  rw [HalfPeriods.e, halfPeriod_one, h]
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at h2 ⊢
  field_simp
  ring

/-- 23.6.7 (helper form). -/
theorem weierstrassP_sub_e_three_eq_jacobiTheta_sq {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 3 =
      (π * jacobiThetaTwoTau 0 H.tau * jacobiThetaThreeTau 0 H.tau *
          jacobiThetaFourTau (π * z / (2 * H.ω₁)) H.tau /
        (2 * H.ω₁ * jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau)) ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : H.ω₃ ∉ H.lattice := H.halfPeriod_notMem (j := 3) (by simp)
  have h := H.weierstrassP_sub_weierstrassP_eq_jacobiThetaOneTau hz ha
  rw [show π * H.ω₃ / (2 * H.ω₁) = π * H.tau / 2 by rw [HalfPeriods.tau]; field_simp,
    jacobiThetaOneDerivNullTau_eq_mul H.tau_im_pos] at h
  have s1 := exp_mul_jacobiThetaOneTau_add_sub_half_tau (π * z / (2 * H.ω₁)) H.tau
  have s0 := exp_mul_jacobiThetaOneTau_add_sub_half_tau 0 H.tau
  rw [zero_add, zero_sub, jacobiThetaOneTau_neg] at s0
  have hθz : jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h0; apply hz; apply (H.weierstrassSigmaTheta_eq_zero_iff z).mp
    simp only [weierstrassSigmaTheta, h0, mul_zero, zero_div]
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4 h
  have hb : jacobiThetaOneTau (π * H.tau / 2) H.tau ≠ 0 := by
    intro h0; rw [h0] at s0; simp at s0; exact n4 (by simpa using s0.symm)
  have hE := exp_ne_zero (π * I * H.tau / 2)
  rw [HalfPeriods.e, halfPeriod_three, h]
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁) + π * H.tau / 2) H.tau = A at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁) - π * H.tau / 2) H.tau = B at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau = T at *
  generalize jacobiThetaOneTau (π * H.tau / 2) H.tau = Tb at *
  generalize cexp (π * I * H.tau / 2) = E at *
  generalize jacobiThetaFourTau (π * z / (2 * H.ω₁)) H.tau = F at *
  field_simp
  linear_combination (4 * A * B) * s0 + (4 * Tb ^ 2) * s1

/-- 23.6.6 (helper form). -/
theorem weierstrassP_sub_e_two_eq_jacobiTheta_sq {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 2 =
      (π * jacobiThetaTwoTau 0 H.tau * jacobiThetaFourTau 0 H.tau *
          jacobiThetaThreeTau (π * z / (2 * H.ω₁)) H.tau /
        (2 * H.ω₁ * jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau)) ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : H.ω₂ ∉ H.lattice := H.halfPeriod_notMem (j := 2) (by simp)
  have h := H.weierstrassP_sub_weierstrassP_eq_jacobiThetaOneTau hz ha
  rw [show π * H.ω₂ / (2 * H.ω₁) = -(π / 2 + π * H.tau / 2) by
      rw [HalfPeriods.tau, HalfPeriods.ω₂]; field_simp; ring,
    sub_neg_eq_add, ← sub_eq_add_neg, jacobiThetaOneTau_neg,
    jacobiThetaOneDerivNullTau_eq_mul H.tau_im_pos] at h
  have s1 := exp_mul_jacobiThetaOneTau_add_sub_half_pi_add_half_tau (π * z / (2 * H.ω₁)) H.tau
  have s0 := exp_mul_jacobiThetaOneTau_add_sub_half_pi_add_half_tau 0 H.tau
  rw [zero_add, zero_sub, jacobiThetaOneTau_neg] at s0
  have hθz : jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h0; apply hz; apply (H.weierstrassSigmaTheta_eq_zero_iff z).mp
    simp only [weierstrassSigmaTheta, h0, mul_zero, zero_div]
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4 h
  have hb : jacobiThetaOneTau (π / 2 + π * H.tau / 2) H.tau ≠ 0 := by
    intro h0; rw [h0] at s0
    have : jacobiThetaThreeTau 0 H.tau ^ 2 = 0 := by linear_combination s0
    exact n3 (pow_eq_zero_iff two_ne_zero |>.mp this)
  rw [HalfPeriods.e, halfPeriod_two, h]
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁) + (π / 2 + π * H.tau / 2)) H.tau = A at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁) - (π / 2 + π * H.tau / 2)) H.tau = B at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau = T at *
  generalize jacobiThetaOneTau (π / 2 + π * H.tau / 2) H.tau = Tb at *
  generalize cexp (π * I * H.tau / 2) = E at *
  generalize jacobiThetaThreeTau (π * z / (2 * H.ω₁)) H.tau = F at *
  field_simp
  linear_combination (-4 * A * B) * s0 + (-4 * Tb ^ 2) * s1

/-- `e₁ - e₃ = (π/(2ω₁))² θ₃⁴` and `e₁ - e₂ = (π/(2ω₁))² θ₄⁴`. -/
theorem e_one_sub_e_three_and_e_one_sub_e_two :
    H.e 1 - H.e 3 = (π / (2 * H.ω₁)) ^ 2 * jacobiThetaThreeTau 0 H.tau ^ 4 ∧
      H.e 1 - H.e 2 = (π / (2 * H.ω₁)) ^ 2 * jacobiThetaFourTau 0 H.tau ^ 4 := by
  have hω := H.ω₁_ne_zero
  have ha : H.ω₁ ∉ H.lattice := H.halfPeriod_notMem (j := 1) (by simp)
  have e1 : H.e 1 = H.weierstrassP H.ω₁ := rfl
  have hw : π * H.ω₁ / (2 * H.ω₁) = 0 + π / 2 := by rw [zero_add]; field_simp
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have t1 : jacobiThetaOneTau (0 + π / 2) H.tau = jacobiThetaTwoTau 0 H.tau :=
    (jacobiThetaOneTau_add_sub_half_pi _ _).1
  have t4 : jacobiThetaFourTau (0 + π / 2) H.tau = jacobiThetaThreeTau 0 H.tau :=
    (jacobiThetaThreeTau_half_periods 0 H.tau).1.symm
  have t3 : jacobiThetaThreeTau (0 + π / 2) H.tau = jacobiThetaFourTau 0 H.tau :=
    (jacobiThetaFourTau_half_periods 0 H.tau).1.symm
  constructor
  · rw [e1, weierstrassP_sub_e_three_eq_jacobiTheta_sq H ha, hw, t1, t4]; field_simp
  · rw [e1, weierstrassP_sub_e_two_eq_jacobiTheta_sq H ha, hw, t1, t3]; field_simp

/-- 23.6.2 (helper form). -/
private lemma e_one_eq_jacobiThetaNull :
    H.e 1 = π ^ 2 / (12 * H.ω₁ ^ 2) *
      (jacobiThetaTwoTau 0 H.tau ^ 4 + 2 * jacobiThetaFourTau 0 H.tau ^ 4) := by
  obtain ⟨d3, d2⟩ := H.e_one_sub_e_three_and_e_one_sub_e_two
  have hs := H.e_sum
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  have hω := H.ω₁_ne_zero
  field_simp at d3 d2 ⊢
  linear_combination d3 + d2 + 4 * H.ω₁ ^ 2 * hs + π ^ 2 * hj

/-- DLMF 23.6.2: `e₁ = π²/(12ω₁²) (θ₂⁴(0,q) + 2θ₄⁴(0,q))`. -/
@[dlmf 23.6.E2]
theorem e_one_eq_theta :
    H.e 1 = π ^ 2 / (12 * H.ω₁ ^ 2) *
      (jacobiThetaTwoTau 0 H.tau ^ 4 + 2 * jacobiThetaFourTau 0 H.tau ^ 4) := by
  exact H.e_one_eq_jacobiThetaNull

/-- DLMF 23.6.3: `e₂ = π²/(12ω₁²) (θ₂⁴(0,q) - θ₄⁴(0,q))`. -/
@[dlmf 23.6.E3]
theorem e_two_eq_theta :
    H.e 2 = π ^ 2 / (12 * H.ω₁ ^ 2) *
      (jacobiThetaTwoTau 0 H.tau ^ 4 - jacobiThetaFourTau 0 H.tau ^ 4) := by
  have := H.e_one_eq_jacobiThetaNull
  have d := H.e_one_sub_e_three_and_e_one_sub_e_two.2
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  have hω := H.ω₁_ne_zero
  field_simp at this d ⊢
  linear_combination this - 3 * d

/-- DLMF 23.6.4: `e₃ = -π²/(12ω₁²) (2θ₂⁴(0,q) + θ₄⁴(0,q))`. -/
@[dlmf 23.6.E4]
theorem e_three_eq_theta :
    H.e 3 = -(π ^ 2 / (12 * H.ω₁ ^ 2)) *
      (2 * jacobiThetaTwoTau 0 H.tau ^ 4 + jacobiThetaFourTau 0 H.tau ^ 4) := by
  have := H.e_one_eq_jacobiThetaNull
  have d := H.e_one_sub_e_three_and_e_one_sub_e_two.1
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  have hω := H.ω₁_ne_zero
  field_simp at this d ⊢
  linear_combination this - 3 * d - 3 * π ^ 2 * hj

/-- DLMF 23.6.5: `℘(z) - e₁ = (π θ₃(0,q) θ₄(0,q) θ₂(πz/(2ω₁),q) / (2ω₁ θ₁(πz/(2ω₁),q)))²`,
`z ∉ 𝕃`. -/
@[dlmf 23.6.E5]
theorem weierstrassP_sub_e_one_eq_theta {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 1 =
      (π * jacobiThetaThreeTau 0 H.tau * jacobiThetaFourTau 0 H.tau *
          jacobiThetaTwoTau (π * z / (2 * H.ω₁)) H.tau /
        (2 * H.ω₁ * jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau)) ^ 2 := by
  exact H.weierstrassP_sub_e_one_eq_jacobiTheta_sq hz

/-- DLMF 23.6.6: `℘(z) - e₂ = (π θ₂(0,q) θ₄(0,q) θ₃(πz/(2ω₁),q) / (2ω₁ θ₁(πz/(2ω₁),q)))²`,
`z ∉ 𝕃`. -/
@[dlmf 23.6.E6]
theorem weierstrassP_sub_e_two_eq_theta {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 2 =
      (π * jacobiThetaTwoTau 0 H.tau * jacobiThetaFourTau 0 H.tau *
          jacobiThetaThreeTau (π * z / (2 * H.ω₁)) H.tau /
        (2 * H.ω₁ * jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau)) ^ 2 := by
  exact H.weierstrassP_sub_e_two_eq_jacobiTheta_sq hz

/-- DLMF 23.6.7: `℘(z) - e₃ = (π θ₂(0,q) θ₃(0,q) θ₄(πz/(2ω₁),q) / (2ω₁ θ₁(πz/(2ω₁),q)))²`,
`z ∉ 𝕃`. -/
@[dlmf 23.6.E7]
theorem weierstrassP_sub_e_three_eq_theta {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 3 =
      (π * jacobiThetaTwoTau 0 H.tau * jacobiThetaThreeTau 0 H.tau *
          jacobiThetaFourTau (π * z / (2 * H.ω₁)) H.tau /
        (2 * H.ω₁ * jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau)) ^ 2 := by
  exact H.weierstrassP_sub_e_three_eq_jacobiTheta_sq hz

/-- DLMF 23.6.8: `η₁ = -(π²/(12ω₁)) θ₁'''(0,q)/θ₁'(0,q)`. -/
@[dlmf 23.6.E8]
theorem eta_one_eq_theta :
    H.eta 1 = -(π ^ 2 / (12 * H.ω₁)) *
      (thetaOneTripleDerivNull H.tau / jacobiThetaOneDerivNullTau H.tau) := by
  exact H.eta_one_eq_thetaOneTripleDerivNull

/-- DLMF 23.6.9: `σ(z) = 2ω₁ exp(η₁z²/(2ω₁)) θ₁(πz/(2ω₁),q)/(π θ₁'(0,q))`, `z ∈ ℂ`. -/
@[dlmf 23.6.E9]
theorem weierstrassSigma_eq_theta (z : ℂ) :
    H.weierstrassSigma z = 2 * H.ω₁ * cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) *
      jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau / (π * jacobiThetaOneDerivNullTau H.tau) := by
  exact H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1 z

/-- DLMF 23.6.10: `σ(ω₁) = 2ω₁ exp(η₁ω₁/2) θ₂(0,q)/(π θ₁'(0,q))`. -/
@[dlmf 23.6.E10]
theorem weierstrassSigma_ω₁_eq_theta :
    H.weierstrassSigma H.ω₁ = 2 * H.ω₁ * cexp (H.eta 1 * H.ω₁ / 2) * jacobiThetaTwoTau 0 H.tau /
      (π * jacobiThetaOneDerivNullTau H.tau) := by
  have hω := H.ω₁_ne_zero
  rw [H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1, weierstrassSigmaTheta,
    show π * H.ω₁ / (2 * H.ω₁) = 0 + π / 2 by rw [zero_add]; field_simp,
    (jacobiThetaOneTau_add_sub_half_pi _ _).1,
    show H.eta 1 * H.ω₁ ^ 2 / (2 * H.ω₁) = H.eta 1 * H.ω₁ / 2 by field_simp]

/-- DLMF 23.6.11: `σ(ω₂) = -2ω₁ exp(η₁(ω₁τ² + ω₃ - ω₂)/2) θ₃(0,q)/(π q^{1/4} θ₁'(0,q))`,
with `q^{1/4} = e^{iπτ/4}`. -/
@[dlmf 23.6.E11]
theorem weierstrassSigma_ω₂_eq_theta :
    H.weierstrassSigma H.ω₂ = -(2 * H.ω₁) *
      cexp (H.eta 1 * (H.ω₁ * H.tau ^ 2 + H.ω₃ - H.ω₂) / 2) * jacobiThetaThreeTau 0 H.tau /
        (π * cexp (π * I * H.tau / 4) * jacobiThetaOneDerivNullTau H.tau) := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have a := (jacobiThetaThreeTau_half_periods 0 H.tau).2.2
  rw [H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1, weierstrassSigmaTheta,
    show π * H.ω₂ / (2 * H.ω₁) = -(0 + π / 2 + π * H.tau / 2) by
      rw [HalfPeriods.tau, HalfPeriods.ω₂]; field_simp; ring,
    show H.eta 1 * H.ω₂ ^ 2 / (2 * H.ω₁) = H.eta 1 * (H.ω₁ * H.tau ^ 2 + H.ω₃ - H.ω₂) / 2 by
      rw [HalfPeriods.tau, HalfPeriods.ω₂]; field_simp; ring,
    jacobiThetaOneTau_neg, a, thetaMultiplierM, mul_zero, zero_add]
  have he := exp_ne_zero (π * I * H.tau / 4)
  simp only [zero_add]
  field_simp

/-- DLMF 23.6.12: `σ(ω₃) = 2iω₁ exp(η₁ω₁τ²/2) θ₄(0,q)/(π q^{1/4} θ₁'(0,q))`, with
`q^{1/4} = e^{iπτ/4}`. -/
@[dlmf 23.6.E12]
theorem weierstrassSigma_ω₃_eq_theta :
    H.weierstrassSigma H.ω₃ = 2 * I * H.ω₁ * cexp (H.eta 1 * H.ω₁ * H.tau ^ 2 / 2) *
      jacobiThetaFourTau 0 H.tau /
        (π * cexp (π * I * H.tau / 4) * jacobiThetaOneDerivNullTau H.tau) := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have b := (jacobiThetaFourTau_half_periods 0 H.tau).2.1
  rw [H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1, weierstrassSigmaTheta,
    show π * H.ω₃ / (2 * H.ω₁) = 0 + π * H.tau / 2 by rw [HalfPeriods.tau, zero_add]; field_simp,
    show H.eta 1 * H.ω₃ ^ 2 / (2 * H.ω₁) = H.eta 1 * H.ω₁ * H.tau ^ 2 / 2 by
      rw [HalfPeriods.tau]; field_simp, b, thetaMultiplierM, mul_zero, zero_add]
  have he := exp_ne_zero (π * I * H.tau / 4)
  simp only [zero_add]
  field_simp
  rw [show (I : ℂ) ^ 2 = -1 from I_sq]
  ring

end HalfPeriods
end DLMF.Weierstrass
end
end
