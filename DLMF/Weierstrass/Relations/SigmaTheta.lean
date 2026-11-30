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

/-!
# `σ` in terms of `θ₁`

Weierstrass `σ` through `θ₁` (DLMF 23.6.9), Legendre's relation (DLMF 23.2.14) and the
quasi-periodicity of `σ` along lattice vectors (DLMF 23.2.17).

## Main definitions

* `thetaOneTripleDerivNull`: `θ₁'''(0|τ)`.
* `weierstrassSigmaTheta`: the theta-function expression of DLMF 23.6.9.

## Main results

* `weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three`: DLMF 23.6.9 together with
  Legendre's relation in the form `η₃ = η₁ω₃/ω₁ - πi/(2ω₁)`.

* `legendre_relation`: DLMF 23.2.14, Legendre's relation.
* `weierstrassSigma_add_lattice`: DLMF 23.2.17.
-/

public section

open Complex PeriodPair DLMF.Elliptic DLMF.Theta DLMF.JacobiElliptic MeasureTheory

open scoped Real

open Filter Topology

noncomputable section

namespace DLMF.Weierstrass

namespace HalfPeriods

variable (H : HalfPeriods)

/-- `θ₁'''(0|τ)`. -/
@[expose]
def thetaOneTripleDerivNull (τ : ℂ) : ℂ := iteratedDeriv 3 (fun z ↦ jacobiThetaOneTau z τ) 0

/-! ### Helpers (p23R1): `σ` in terms of `θ₁`, Legendre's relation, `℘` in theta form -/
/-- A function periodic in `2ω₁` and `2ω₃` is periodic for the whole lattice. -/
private lemma periodic_lattice_of_periodic_two_mul {F : Type*} {g : ℂ → F}
    (h1 : ∀ z, g (z + 2 * H.ω₁) = g z)
    (h3 : ∀ z, g (z + 2 * H.ω₃) = g z) : ∀ z w, w ∈ H.lattice → g (z + w) = g z := by
  intro z w hw
  obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hw
  have p1 : Function.Periodic g (2 * H.ω₁) := h1
  have p3 : Function.Periodic g (2 * H.ω₃) := h3
  have := ((p1.int_mul m).add_period (p3.int_mul n)) z
  rw [← this]; congr 1; ring

/-- An entire nonvanishing `Q` with `Q(z + 2ω₁) = Q(z)` and
`Q(z + 2ω₃) = e^{2c(z + ω₃)} Q(z)` has `c = 0` and is constant. -/
private lemma eq_const_of_quasiPeriodic_ne_zero {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hne : ∀ z, Q z ≠ 0)
    (h1 : ∀ z, Q (z + 2 * H.ω₁) = Q z) (c : ℂ)
    (h3 : ∀ z, Q (z + 2 * H.ω₃) = cexp (2 * c * (z + H.ω₃)) * Q z) :
    c = 0 ∧ ∀ z, Q z = Q 0 := by
  have hQ' : Differentiable ℂ (deriv Q) := fun z => ((hQ.analyticAt z).deriv).differentiableAt
  set k : ℂ → ℂ := fun z => deriv Q z / Q z with hk
  have hkd : Differentiable ℂ k := hQ'.div hQ hne
  have hd1 : ∀ z, deriv Q (z + 2 * H.ω₁) = deriv Q z := by
    intro z
    have := congrArg (fun F => deriv F z) (funext h1 : (fun z => Q (z + 2 * H.ω₁)) = Q)
    simpa [deriv_comp_add_const] using this
  have hd3 : ∀ z, deriv Q (z + 2 * H.ω₃) =
      cexp (2 * c * (z + H.ω₃)) * (2 * c * Q z + deriv Q z) := by
    intro z
    have hE : HasDerivAt (fun z => cexp (2 * c * (z + H.ω₃)))
        (cexp (2 * c * (z + H.ω₃)) * (2 * c)) z := by
      have := ((hasDerivAt_id z).add_const H.ω₃).const_mul (2 * c)
      simpa using this.cexp
    have h := (hE.mul (hQ z).hasDerivAt)
    have e : (fun z => Q (z + 2 * H.ω₃)) = fun z => cexp (2 * c * (z + H.ω₃)) * Q z := funext h3
    have h' := ((hQ (z + 2 * H.ω₃)).hasDerivAt.comp_add_const z (2 * H.ω₃))
    rw [e] at h'
    rw [h'.unique h]; ring
  have hk1 : ∀ z, k (z + 2 * H.ω₁) = k z := fun z => by simp only [hk, hd1, h1]
  have hk3 : ∀ z, k (z + 2 * H.ω₃) = k z + 2 * c := by
    intro z
    simp only [hk, hd3, h3]
    have := hne z
    field_simp
    ring
  set m := deriv k with hm
  have hmd : Differentiable ℂ m := fun z => ((hkd.analyticAt z).deriv).differentiableAt
  have hm1 : ∀ z, m (z + 2 * H.ω₁) = m z := by
    intro z
    have := congrArg (fun F => deriv F z) (funext hk1 : (fun z => k (z + 2 * H.ω₁)) = k)
    simpa [hm, deriv_comp_add_const] using this
  have hm3 : ∀ z, m (z + 2 * H.ω₃) = m z := by
    intro z
    have e : (fun z => k (z + 2 * H.ω₃)) = fun z => k z + 2 * c := funext hk3
    have := congrArg (fun F => deriv F z) e
    simpa [hm, deriv_comp_add_const] using this
  have hc := IsZLattice.isCompact_range_of_periodic H.periodPair.lattice m hmd.continuous
    (H.periodic_lattice_of_periodic_two_mul hm1 hm3)
  have hmc : ∀ z, m z = m 0 := fun z => hmd.apply_eq_apply_of_bounded hc.isBounded z 0
  -- `k z = m 0 * z + k 0`
  have hlin : ∀ z, k z = m 0 * z + k 0 := by
    have hd : ∀ z, deriv (fun z => k z - m 0 * z) z = 0 := by
      intro z
      have h : HasDerivAt (fun z => k z - m 0 * z) (deriv k z - m 0 * 1) z :=
        (hkd z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (m 0))
      rw [h.deriv, ← hm, hmc z]; ring
    have hdf : Differentiable ℂ (fun z => k z - m 0 * z) := hkd.sub (by fun_prop)
    intro z
    have := is_const_of_deriv_eq_zero hdf hd z 0
    simp at this
    linear_combination this
  have hα : m 0 = 0 := by
    have := hk1 0
    rw [hlin, hlin 0] at this
    have hω := H.ω₁_ne_zero
    have : m 0 * (2 * H.ω₁) = 0 := by linear_combination this
    simpa [hω] using this
  have hc0 : c = 0 := by
    have := hk3 0
    rw [hlin, hlin 0, hα] at this
    linear_combination -this / 2
  refine ⟨hc0, ?_⟩
  have h3' : ∀ z, Q (z + 2 * H.ω₃) = Q z := fun z => by rw [h3, hc0]; simp
  have hcQ := IsZLattice.isCompact_range_of_periodic H.periodPair.lattice Q hQ.continuous
    (H.periodic_lattice_of_periodic_two_mul h1 h3')
  exact fun z => hQ.apply_eq_apply_of_bounded hcQ.isBounded z 0

open Classical in
/-- Order of an entire function with simple zeros exactly on the lattice. -/
private lemma meromorphicOrderAt_of_simple_zeros_lattice {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hz : ∀ x, f x = 0 ↔ x ∈ H.lattice) (hd : ∀ x ∈ H.lattice, deriv f x ≠ 0) (x : ℂ) :
    meromorphicOrderAt f x = if x ∈ H.lattice then 1 else 0 := by
  have ha : AnalyticAt ℂ f x := hf.analyticAt x
  rw [ha.meromorphicOrderAt_eq]
  split_ifs with hx
  · rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hz x).mpr hx) (hd x hx)]
    rfl
  · rw [ha.analyticOrderAt_eq_zero.mpr (fun h => hx ((hz x).mp h))]
    rfl

/-- Characterisation of `σ`: an entire `f` with simple zeros exactly on the lattice,
`f'(0) = 1`, `f(z + 2ω₁) = -e^{2η₁(z+ω₁)} f(z)` and `f(z + 2ω₃) = -e^{2b(z+ω₃)} f(z)` equals `σ`,
and then `b = η₃`. -/
private lemma weierstrassSigma_eq_of_zeros_quasiPeriodic {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hz : ∀ x, f x = 0 ↔ x ∈ H.lattice) (hd : ∀ x ∈ H.lattice, deriv f x ≠ 0)
    (hd0 : deriv f 0 = 1)
    (h1 : ∀ z, f (z + 2 * H.ω₁) = -cexp (2 * H.eta 1 * (z + H.ω₁)) * f z) (b : ℂ)
    (h3 : ∀ z, f (z + 2 * H.ω₃) = -cexp (2 * b * (z + H.ω₃)) * f z) :
    (∀ z, H.weierstrassSigma z = f z) ∧ b = H.eta 3 := by
  set σ := H.weierstrassSigma with hσ
  have hσd : Differentiable ℂ σ := differentiable_weierstrassSigma H.periodPair
  have hσz : ∀ x, σ x = 0 ↔ x ∈ H.lattice := fun x => weierstrassSigma_eq_zero_iff H.periodPair
  have hσ1 : ∀ z, σ (z + 2 * H.ω₁) = -cexp (2 * H.eta 1 * (z + H.ω₁)) * σ z := fun z =>
    H.weierstrassSigma_add_two_mul_halfPeriod z (j := 1) (by simp)
  have hσ3 : ∀ z, σ (z + 2 * H.ω₃) = -cexp (2 * H.eta 3 * (z + H.ω₃)) * σ z := fun z =>
    H.weierstrassSigma_add_two_mul_halfPeriod z (j := 3) (by simp)
  set g : ℂ → ℂ := fun z => σ z * (f z)⁻¹ with hg
  have hgm : MeromorphicOn g Set.univ := fun x _ =>
    (hσd.analyticAt x).meromorphicAt.mul (hf.analyticAt x).meromorphicAt.inv
  have hord : ∀ x, meromorphicOrderAt g x = 0 := by
    intro x
    show meromorphicOrderAt (σ * f⁻¹) x = 0
    rw [meromorphicOrderAt_mul (hσd.analyticAt x).meromorphicAt
      (hf.analyticAt x).meromorphicAt.inv, meromorphicOrderAt_inv,
      H.meromorphicOrderAt_of_simple_zeros_lattice hf hz hd x,
      H.meromorphicOrderAt_of_simple_zeros_lattice hσd hσz
          (fun x hx => deriv_weierstrassSigma_ne_zero _ hx) x]
    split_ifs <;> rfl
  set Q := toMeromorphicNFOn g Set.univ with hQ
  have hQnf : ∀ x, MeromorphicNFAt Q x := fun x =>
    meromorphicNFOn_toMeromorphicNFOn g Set.univ (Set.mem_univ x)
  have hQg : ∀ x, Q =ᶠ[𝓝[≠] x] g := fun x =>
      hgm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ x)
  have hQord : ∀ x, meromorphicOrderAt Q x = 0 := fun x => by
    rw [meromorphicOrderAt_congr (hQg x)]; exact hord x
  have hQan : ∀ x, AnalyticAt ℂ Q x := fun x =>
    (hQnf x).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hQord x])
  have hQd : Differentiable ℂ Q := fun x => (hQan x).differentiableAt
  have hQne : ∀ x, Q x ≠ 0 := fun x => (hQnf x).meromorphicOrderAt_eq_zero_iff.mp (hQord x)
  -- transfer quasi-periodicity from `g` to `Q`
  have htrans : ∀ (w : ℂ) (E : ℂ → ℂ), Continuous E → (∀ z, g (z + w) = E z * g z) →
      ∀ z, Q (z + w) = E z * Q z := by
    intro w E hE hgw z
    have hmap : Tendsto (fun y => y + w) (𝓝[≠] z) (𝓝[≠] (z + w)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.add continuous_const : Continuous fun y : ℂ => y + w).tendsto z
          |>.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa using hy
    have l1 : Tendsto (fun y => Q (y + w)) (𝓝[≠] z) (𝓝 (Q (z + w))) :=
      ((hQd.continuous.comp (continuous_id.add continuous_const :
        Continuous fun y : ℂ => y + w)).tendsto z).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun y => E y * Q y) (𝓝[≠] z) (𝓝 (E z * Q z)) :=
      ((hE.mul hQd.continuous).tendsto z).mono_left nhdsWithin_le_nhds
    have hev : (fun y => Q (y + w)) =ᶠ[𝓝[≠] z] fun y => E y * Q y := by
      filter_upwards [hmap.eventually (hQg (z + w)), hQg z] with y hy1 hy2
      rw [hy1, hy2, hgw y]
    exact tendsto_nhds_unique (l1.congr' hev) l2
  have hg1 : ∀ z, g (z + 2 * H.ω₁) = (fun _ => (1 : ℂ)) z * g z := by
    intro z
    simp only [hg, hσ1, h1, mul_inv, one_mul]
    have := exp_ne_zero (2 * H.eta 1 * (z + H.ω₁))
    field_simp
  have hg3 : ∀ z, g (z + 2 * H.ω₃) =
      (fun z => cexp (2 * (H.eta 3 - b) * (z + H.ω₃))) z * g z := by
    intro z
    simp only [hg, hσ3, h3, mul_inv]
    have e : cexp (2 * (H.eta 3 - b) * (z + H.ω₃)) =
        cexp (2 * H.eta 3 * (z + H.ω₃)) * (cexp (2 * b * (z + H.ω₃)))⁻¹ := by
      rw [← exp_neg, ← exp_add]; ring_nf
    rw [e]
    ring
  have hQ1 := htrans _ _ continuous_const hg1
  have hQ3 := htrans _ _ (by fun_prop) hg3
  obtain ⟨hc, hQc⟩ := H.eq_const_of_quasiPeriodic_ne_zero hQd hQne
      (fun z => by simpa using hQ1 z) _ hQ3
  -- the value at `0`
  have hT1 : Tendsto (fun w => σ w / w) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_weierstrassSigma_zero H.periodPair))
    refine this.congr' (Eventually.of_forall fun w => ?_)
    simp [slope_def_field, hσ, weierstrassSigma_eq_zero_of_mem _ (zero_mem _)]
  have hf0 : f 0 = 0 := (hz 0).mpr (zero_mem _)
  have hT2 : Tendsto (fun w => f w / w) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have := hasDerivAt_iff_tendsto_slope.mp (hd0 ▸ (hf 0).hasDerivAt)
    refine this.congr' (Eventually.of_forall fun w => ?_)
    simp [slope_def_field, hf0]
  have hlim : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 1)) := by
    refine (hT1.div hT2 one_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    simp only [hg]
    rw [Pi.div_apply, div_div_div_cancel_right₀ hw0, div_eq_mul_inv]
  have hQ0 : Q 0 = 1 := by
    have := tendsto_nhds_unique ((hQd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      (hlim.congr' (hQg 0).symm)
    simpa using this
  refine ⟨fun z => ?_, by linear_combination -hc / 1⟩
  by_cases hzl : z ∈ H.lattice
  · rw [(hσz z).mpr hzl, (hz z).mpr hzl]
  · have hfz : f z ≠ 0 := fun h => hzl ((hz z).mp h)
    have hgc : ContinuousAt g z := (hσd z).continuousAt.mul ((hf z).continuousAt.inv₀ hfz)
    have := tendsto_nhds_unique ((hQd.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
      ((hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hQg z).symm)
    rw [hQc z, hQ0] at this
    simp only [hg] at this
    field_simp at this
    exact this.symm

/-- The theta-function expression of DLMF 23.6.9. -/
@[expose]
noncomputable def weierstrassSigmaTheta (z : ℂ) : ℂ :=
  2 * H.ω₁ * cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) *
    jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau / (π * jacobiThetaOneDerivNullTau H.tau)

/-- `θ₁'(0|τ) ≠ 0`. -/
lemma jacobiThetaOneDerivNullTau_tau_ne_zero : jacobiThetaOneDerivNullTau H.tau ≠ 0 := by
  have hτ := H.tau_im_pos
  rw [jacobiThetaOneDerivNullTau_eq_mul hτ]
  obtain ⟨a, b, c⟩ := jacobiThetaNullTau_ne_zero hτ
  exact mul_ne_zero (mul_ne_zero a b) c

/-- `θ₁(·|τ)` is entire. -/
lemma differentiable_jacobiThetaOneTau_tau : Differentiable ℂ
    (fun w => jacobiThetaOneTau w H.tau) := by
  simpa [jacobiThetaTau] using differentiable_jacobiThetaTau 1 H.tau_im_pos

/-- The theta expression of 23.6.9 is entire. -/
private lemma differentiable_weierstrassSigmaTheta : Differentiable ℂ H.weierstrassSigmaTheta := by
  have := H.differentiable_jacobiThetaOneTau_tau
  unfold weierstrassSigmaTheta
  have h2 : Differentiable ℂ (fun z : ℂ => jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau) :=
    this.comp (by fun_prop)
  fun_prop

/-- Quasi-periodicity of the theta expression over the whole lattice. -/
private lemma weierstrassSigmaTheta_add_lattice (m n : ℤ) (z : ℂ) :
    H.weierstrassSigmaTheta (z + (2 * m * H.ω₁ + 2 * n * H.ω₃)) =
      cexp (H.eta 1 * ((z + (2 * m * H.ω₁ + 2 * n * H.ω₃)) ^ 2 - z ^ 2) / (2 * H.ω₁)) *
        ((-1 : ℂ) ^ (m + n) * cexp (-(π * I * H.tau * n ^ 2)) *
          cexp (-2 * I * n * (π * z / (2 * H.ω₁)))) * H.weierstrassSigmaTheta z := by
  have hω := H.ω₁_ne_zero
  unfold weierstrassSigmaTheta
  have e : π * (z + (2 * m * H.ω₁ + 2 * n * H.ω₃)) / (2 * H.ω₁) =
      π * z / (2 * H.ω₁) + (m + n * H.tau) * π := by
    rw [HalfPeriods.tau]; field_simp
  rw [e, jacobiThetaOneTau_add_lattice]
  have ee : cexp (H.eta 1 * (z + (2 * m * H.ω₁ + 2 * n * H.ω₃)) ^ 2 / (2 * H.ω₁)) =
      cexp (H.eta 1 * ((z + (2 * m * H.ω₁ + 2 * n * H.ω₃)) ^ 2 - z ^ 2) / (2 * H.ω₁)) *
        cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) := by
    rw [← exp_add]; congr 1; ring
  rw [ee]
  ring

/-- Zeros of the theta expression: exactly the lattice. -/
lemma weierstrassSigmaTheta_eq_zero_iff (x : ℂ) : H.weierstrassSigmaTheta x = 0 ↔ x ∈
    H.lattice := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold weierstrassSigmaTheta
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    (jacobiThetaTau_eq_zero_iff H.tau_im_pos _).1, H.mem_lattice_iff]
  simp only [two_ne_zero, hω, exp_ne_zero, hπ, hD, false_or, or_false, mul_eq_zero]
  refine exists₂_congr fun m n => ?_
  rw [HalfPeriods.tau]
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h; rw [h]; field_simp

/-- The theta expression has derivative `1` at `0`. -/
private lemma hasDerivAt_weierstrassSigmaTheta_zero : HasDerivAt H.weierstrassSigmaTheta 1 0 := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hθ : HasDerivAt (fun w => jacobiThetaOneTau w H.tau) (jacobiThetaOneDerivNullTau H.tau)
      (π * 0 / (2 * H.ω₁)) := by
    rw [mul_zero, zero_div]; exact (H.differentiable_jacobiThetaOneTau_tau 0).hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ => π * z / (2 * H.ω₁)) (π * 1 / (2 * H.ω₁)) 0 :=
    ((hasDerivAt_id 0).const_mul (π : ℂ)).div_const _
  have h1 := hθ.comp 0 hlin
  have hE : HasDerivAt (fun z : ℂ => cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)))
      (cexp (H.eta 1 * 0 ^ 2 / (2 * H.ω₁)) * (H.eta 1 * (2 * 0) / (2 * H.ω₁))) 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (H.eta 1)).div_const (2 * H.ω₁)
    simpa using this.cexp
  have h := ((hE.const_mul (2 * H.ω₁)).mul h1).div_const (π * jacobiThetaOneDerivNullTau H.tau)
  convert h using 1
  · funext x; simp only [weierstrassSigmaTheta, Pi.mul_apply, Function.comp_def]
  · simp only [Function.comp_def, mul_zero, zero_div, zero_mul]
    field_simp
    simp

/-- The zeros of the theta expression are simple. -/
private lemma deriv_weierstrassSigmaTheta_ne_zero (x : ℂ) (hx : x ∈ H.lattice) :
    deriv H.weierstrassSigmaTheta x ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hx
  set l := 2 * m * H.ω₁ + 2 * n * H.ω₃
  set U : ℂ → ℂ := fun z => cexp (H.eta 1 * ((z + l) ^ 2 - z ^ 2) / (2 * H.ω₁)) *
    ((-1 : ℂ) ^ (m + n) * cexp (-(π * I * H.tau * n ^ 2)) *
      cexp (-2 * I * n * (π * z / (2 * H.ω₁)))) with hU
  have hUd : Differentiable ℂ U := by rw [hU]; fun_prop
  have e : (fun z => H.weierstrassSigmaTheta (z + l)) = fun z => U z * H.weierstrassSigmaTheta z :=
    funext fun z => H.weierstrassSigmaTheta_add_lattice m n z
  have h0 := H.hasDerivAt_weierstrassSigmaTheta_zero
  have hF0 : H.weierstrassSigmaTheta 0 = 0 :=
      (H.weierstrassSigmaTheta_eq_zero_iff 0).mpr (zero_mem _)
  have hA : HasDerivAt (fun z => H.weierstrassSigmaTheta (z + l))
      (deriv H.weierstrassSigmaTheta l) 0 := by
    have := (H.differentiable_weierstrassSigmaTheta (0 + l)).hasDerivAt.comp_add_const 0 l
    simpa using this
  rw [e] at hA
  have hB := (hUd 0).hasDerivAt.mul h0
  rw [hA.unique hB, hF0, mul_zero, zero_add, mul_one, hU]
  have : ((-1 : ℂ) ^ (m + n)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  simp only
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (mul_ne_zero this (exp_ne_zero _))
    (exp_ne_zero _))

/-- DLMF 23.6.9 together with Legendre's relation in the form
`η₃ = η₁ω₃/ω₁ - πi/(2ω₁)`. -/
theorem weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three :
    (∀ z, H.weierstrassSigma z = H.weierstrassSigmaTheta z) ∧
      H.eta 1 * H.ω₃ / H.ω₁ - π * I / (2 * H.ω₁) = H.eta 3 := by
  have hω := H.ω₁_ne_zero
  refine H.weierstrassSigma_eq_of_zeros_quasiPeriodic H.differentiable_weierstrassSigmaTheta
      H.weierstrassSigmaTheta_eq_zero_iff
    H.deriv_weierstrassSigmaTheta_ne_zero H.hasDerivAt_weierstrassSigmaTheta_zero.deriv ?_ _ ?_
  · intro z
    have := H.weierstrassSigmaTheta_add_lattice 1 0 z
    simp only [Int.cast_one, Int.cast_zero, mul_one, zero_mul, add_zero, mul_zero,
      exp_zero, zpow_one] at this
    rw [this]
    have e : cexp (H.eta 1 * ((z + 2 * H.ω₁) ^ 2 - z ^ 2) / (2 * H.ω₁)) =
        cexp (2 * H.eta 1 * (z + H.ω₁)) := by congr 1; field_simp; ring
    rw [e]; simp
  · intro z
    have := H.weierstrassSigmaTheta_add_lattice 0 1 z
    simp only [Int.cast_one, Int.cast_zero, mul_one, zero_mul, zero_add, mul_zero, one_pow,
      zpow_one] at this
    rw [this]
    have e : cexp (H.eta 1 * ((z + 2 * H.ω₃) ^ 2 - z ^ 2) / (2 * H.ω₁)) *
        (cexp (-(π * I * H.tau)) * cexp (-2 * I * (π * z / (2 * H.ω₁)))) =
        cexp (2 * (H.eta 1 * H.ω₃ / H.ω₁ - π * I / (2 * H.ω₁)) * (z + H.ω₃)) := by
      rw [← exp_add, ← exp_add]; congr 1; rw [HalfPeriods.tau]; field_simp; ring
    rw [← e]; ring

/-- DLMF 23.2.14 (Legendre's relation):
`η₃ω₂ - η₂ω₃ = η₂ω₁ - η₁ω₂ = η₁ω₃ - η₃ω₁ = πi/2`. -/
@[dlmf 23.2.E14]
theorem legendre_relation :
    H.eta 3 * H.ω₂ - H.eta 2 * H.ω₃ = π * I / 2 ∧
      H.eta 2 * H.ω₁ - H.eta 1 * H.ω₂ = π * I / 2 ∧
      H.eta 1 * H.ω₃ - H.eta 3 * H.ω₁ = π * I / 2 := by
  have hω := H.ω₁_ne_zero
  have hL := H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.2
  have h3 : H.eta 1 * H.ω₃ - H.eta 3 * H.ω₁ = π * I / 2 := by
    rw [← hL]; field_simp; ring
  have he : H.eta 2 = -H.eta 1 - H.eta 3 := by
    linear_combination H.eta_one_add_eta_two_add_eta_three
  refine ⟨?_, ?_, h3⟩ <;> rw [he, ω₂] <;> linear_combination h3

/-- `σ(z + 2mω_j) = (-1)^m e^{2mη_j(z + mω_j)} σ(z)` for `m ∈ ℤ`. -/
private lemma weierstrassSigma_add_two_mul_int_mul_halfPeriod {j : ℕ}
    (hj : j ∈ ({1, 2, 3} : Finset ℕ)) (m : ℤ) :
    ∀ z, H.weierstrassSigma (z + 2 * m * H.halfPeriod j) =
      (-1 : ℂ) ^ m * cexp (2 * m * H.eta j * (z + m * H.halfPeriod j)) *
        H.weierstrassSigma z := by
  have h1 := fun z => H.weierstrassSigma_add_two_mul_halfPeriod z hj
  set ω := H.halfPeriod j
  set η := H.eta j
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  induction m using Int.induction_on with
  | zero => intro z; simp
  | succ m ih =>
    intro z
    push_cast at ih ⊢
    rw [show z + 2 * (m + 1) * ω = (z + 2 * m * ω) + 2 * ω by ring, h1, ih, zpow_add_one₀ hm1]
    have : cexp (2 * η * (z + 2 * m * ω + ω)) * cexp (2 * m * η * (z + m * ω)) =
        cexp (2 * (m + 1) * η * (z + (m + 1) * ω)) := by
      rw [← exp_add]; congr 1; ring
    rw [← this]; ring
  | pred m ih =>
    intro z
    push_cast at ih ⊢
    have key := h1 (z + 2 * (-(m : ℂ) - 1) * ω)
    rw [show z + 2 * (-(m : ℂ) - 1) * ω + 2 * ω = z + 2 * (-(m : ℂ)) * ω by ring, ih] at key
    rw [zpow_sub_one₀ hm1, inv_neg, inv_one]
    have he : cexp (2 * η * (z + 2 * (-(m : ℂ) - 1) * ω + ω)) *
        cexp (2 * (-(m : ℂ) - 1) * η * (z + (-(m : ℂ) - 1) * ω)) =
        cexp (2 * (-(m : ℂ)) * η * (z + (-(m : ℂ)) * ω)) := by
      rw [← exp_add]; congr 1; ring
    have hne : cexp (2 * η * (z + 2 * (-(m : ℂ) - 1) * ω + ω)) ≠ 0 := exp_ne_zero _
    have hpow : ((-1 : ℂ) ^ (-(m : ℤ))) ≠ 0 := zpow_ne_zero _ hm1
    apply mul_left_cancel₀ hne
    rw [mul_comm] at key
    linear_combination key + ((-1 : ℂ) ^ (-(m : ℤ)) * H.weierstrassSigma z) * he

/-- DLMF 23.2.17: for `j ≠ k` in `{1, 2, 3}` and `m, n ∈ ℤ`,
`σ(z + 2mω_j + 2nω_k)/σ(z) = (-1)^{m+n+mn} exp((2mη_j + 2nη_k)(mω_j + nω_k + z))`.
Stated in multiplied-out form, valid for all `z` (both sides vanish on `𝕃`). -/
@[dlmf 23.2.E17]
theorem weierstrassSigma_add_lattice (z : ℂ) {j k : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ))
    (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (hjk : j ≠ k) (m n : ℤ) :
    H.weierstrassSigma (z + 2 * m * H.halfPeriod j + 2 * n * H.halfPeriod k) =
      (-1 : ℂ) ^ (m + n + m * n) *
        cexp ((2 * m * H.eta j + 2 * n * H.eta k) * (m * H.halfPeriod j + n * H.halfPeriod k + z)) *
        H.weierstrassSigma z := by
  have hd : cexp (2 * (H.eta k * H.halfPeriod j - H.eta j * H.halfPeriod k)) = -1 := by
    obtain ⟨l1, l2, l3⟩ := H.legendre_relation
    have hpi : cexp (π * I) = -1 := exp_pi_mul_I
    have hpi' : cexp (-(π * I)) = -1 := by rw [exp_neg, hpi]; norm_num
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false] at hjk <;>
      simp only [halfPeriod_one, halfPeriod_two, halfPeriod_three]
    · rw [← hpi]; congr 1; linear_combination (2 : ℂ) * l2
    · rw [← hpi']; congr 1; linear_combination (-2 : ℂ) * l3
    · rw [← hpi']; congr 1; linear_combination (-2 : ℂ) * l2
    · rw [← hpi]; congr 1; linear_combination (2 : ℂ) * l1
    · rw [← hpi]; congr 1; linear_combination (2 : ℂ) * l3
    · rw [← hpi']; congr 1; linear_combination (-2 : ℂ) * l1
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [H.weierstrassSigma_add_two_mul_int_mul_halfPeriod hk n,
      H.weierstrassSigma_add_two_mul_int_mul_halfPeriod hj m,
    zpow_add₀ hm1, zpow_add₀ hm1]
  have hmn : (-1 : ℂ) ^ (m * n) =
      cexp (((m * n : ℤ) : ℂ) * (2 * (H.eta k * H.halfPeriod j - H.eta j * H.halfPeriod k))) := by
    rw [exp_int_mul, hd]
  rw [hmn]
  have : cexp (2 * n * H.eta k * (z + 2 * m * H.halfPeriod j + n * H.halfPeriod k)) *
      cexp (2 * m * H.eta j * (z + m * H.halfPeriod j)) =
      cexp (((m * n : ℤ) : ℂ) * (2 * (H.eta k * H.halfPeriod j - H.eta j * H.halfPeriod k))) *
      cexp ((2 * m * H.eta j + 2 * n * H.eta k) *
        (m * H.halfPeriod j + n * H.halfPeriod k + z)) := by
    rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
  linear_combination ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n * H.weierstrassSigma z) * this

end HalfPeriods
end DLMF.Weierstrass
end
end
