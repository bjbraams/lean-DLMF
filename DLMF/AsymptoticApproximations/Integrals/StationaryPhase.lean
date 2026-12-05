/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# The method of stationary phase (DLMF §2.3(iv))

## Main results

* `stationaryPhase_watson`: the analogue of Watson's lemma for `∫₀^∞ e^{ixt} q(t) dt`
  (DLMF 2.3.20).
* `stationaryPhase_endpoint`, `stationaryPhase_endpoint_infinite`: `∫ₐᵇ e^{ixp(t)} q(t) dt`
  with the stationary point (if any) at `a`, with the functions `Pₛ = stationaryPhaseP p q s`
  of 2.3.21 (DLMF 2.3.19, 2.3.21–2.3.23).

## Implementation notes

"Infinitely differentiable expansions" (DLMF) are expansions whose termwise derivatives of every
order are expansions of the derivatives; the derivative of `t^ν` of order `k` is
`ν(ν-1)⋯(ν-k+1) t^{ν-k}` (`descPochhammer`). Integrals over infinite ranges, and integrals that
DLMF requires to converge "uniformly for all sufficiently large `x`", are limits of integrals
over `[c, T]` as `T → ∞`, uniformly in `x ≥ x₀`. When two endpoint series appear (2.3.23), each
is interpreted separately (§2.1(iii)): the remainder after `N` terms of the first and `M` terms
of the second is `O(x^{-(N+λ)/μ}) + O(x^{-M-1})`.

Restriction: in 2.3.23 with `p(b)` finite, `b` is finite here; in case (d) (`p(b) = ∞`) the
range is `(a, ∞)`.
-/

public noncomputable section

open MeasureTheory Set Filter Finset Asymptotics Complex
open scoped Topology Real ContDiff

namespace DLMF.AsymptoticApproximations

/-- DLMF 2.3.20: let `q` be infinitely differentiable on `(0, ∞)` with the infinitely
differentiable expansion `q(t) ∼ ∑ aₛ t^{(s+λ-μ)/μ}` as `t → 0⁺` (2.3.7, `λ, μ > 0`), and let each
`∫^∞ e^{ixt} q^{(s)}(t) dt` converge at `∞` uniformly for `x ≥ x₀`. Then the (improper) integral
`I(x) = ∫₀^∞ e^{ixt} q(t) dt` satisfies
`I(x) ∼ ∑ exp((s+λ)πi/(2μ)) Γ((s+λ)/μ) aₛ x^{-(s+λ)/μ}` as `x → +∞`. Here
`I(x) = ∫₀¹ e^{ixt} q(t) dt + lim_{T→∞} ∫₁ᵀ e^{ixt} q(t) dt`. -/
@[dlmf 2.3.E20, dlmf 2.3.iv]
theorem stationaryPhase_watson {q : ℝ → ℂ} {a : ℕ → ℂ} {lam mu x₀ : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hq : ContDiffOn ℝ ∞ q (Ioi 0))
    (hexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] 0)
      (fun (s : ℕ) (t : ℝ) => t ^ (((s : ℝ) + lam - mu) / mu - k))
      (fun s => (descPochhammer ℝ k).eval (((s : ℝ) + lam - mu) / mu) • a s) (iteratedDeriv k q))
    {L : ℕ → ℝ → ℂ}
    (hunif : ∀ s : ℕ, TendstoUniformlyOn (fun (T x : ℝ) =>
      ∫ t in (1 : ℝ)..T, Complex.exp (I * x * t) * iteratedDeriv s q t) (L s) atTop (Ici x₀)) :
    HasAsymptoticExpansion atTop (fun (s : ℕ) (x : ℝ) => x ^ (-(((s : ℝ) + lam) / mu)))
      (fun s => Complex.exp (((s : ℂ) + lam) * π * I / (2 * mu)) *
        Real.Gamma (((s : ℝ) + lam) / mu) * a s)
      (fun x => (∫ t in (0 : ℝ)..1, Complex.exp (I * x * t) * q t) + L 0 x) := by
  sorry

/-- DLMF 2.3.19, 2.3.21, 2.3.23 (stationary phase, `p(b)` finite): let `a < b`, and assume
(a) on `(a, b)`, `p` and `q` are infinitely differentiable and `p' > 0`;
(b) as `t → a⁺`, the expansions 2.3.14 hold and are infinitely differentiable, `λ, μ, p₀ > 0`;
(c) `p(t) → p(b)` as `t → b⁻`, and each `Pₛ(t)` of 2.3.21 tends to a finite limit `Pₛ(b)`.
Then, with `bₛ` as in §2.3(iii),
`∫ₐᵇ e^{ixp(t)} q(t) dt ∼ e^{ixp(a)} ∑ exp((s+λ)πi/(2μ)) Γ((s+λ)/μ) bₛ x^{-(s+λ)/μ}
- e^{ixp(b)} ∑ Pₛ(b) (i/x)^{s+1}` as `x → +∞`, each series interpreted separately. -/
@[dlmf 2.3.E19, dlmf 2.3.E21, dlmf 2.3.E23, dlmf 2.3.iv]
theorem stationaryPhase_endpoint {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}
    {a b lam mu pb : ℝ} {Pb : ℕ → ℂ} (hab : a < b) (hlam : 0 < lam) (hmu : 0 < mu)
    (hp0 : 0 < pc 0) (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (hq : ContDiffOn ℝ ∞ q (Ioo a b))
    (hp' : ∀ t ∈ Ioo a b, 0 < deriv p t)
    (hpexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + mu) * pc s)
      (iteratedDeriv k fun t => p t - p a))
    (hqexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1 - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + lam - 1) • qc s) (iteratedDeriv k q))
    (hpb : Tendsto p (𝓝[<] b) (𝓝 pb))
    (hPb : ∀ s, Tendsto (stationaryPhaseP p q s) (𝓝[<] b) (𝓝 (Pb s))) (N M : ℕ) :
    (fun x : ℝ => (∫ t in Ioo a b, Complex.exp (I * x * p t) * q t) -
        Complex.exp (I * x * p a) * ∑ s ∈ range N,
          Complex.exp (((s : ℂ) + lam) * π * I / (2 * mu)) *
          Real.Gamma (((s : ℝ) + lam) / mu) *
          laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s *
          (x : ℂ) ^ (-(((s : ℂ) + lam) / mu)) +
        Complex.exp (I * x * pb) * ∑ s ∈ range M, Pb s * (I / x) ^ (s + 1))
      =O[atTop] fun x => x ^ (-(((N : ℝ) + lam) / mu)) + x ^ (-((M : ℝ) + 1)) := by
  sorry

/-! ### Proof of DLMF 2.3.22–2.3.23, case (d) -/

/-- Each `Pₛ` is smooth on an open set where `p` and `q` are smooth and `p' ≠ 0`. -/
private lemma contDiffOn_stationaryPhaseP {p : ℝ → ℝ} {q : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U) (hp' : ∀ t ∈ U, deriv p t ≠ 0) :
    ∀ s, ContDiffOn ℝ ∞ (stationaryPhaseP p q s) U := by
  have hd : ContDiffOn ℝ ∞ (fun t => (deriv p t)⁻¹) U :=
    (hp.deriv_of_isOpen hU (by simp)).inv hp'
  have key : ∀ g : ℝ → ℂ, ContDiffOn ℝ ∞ g U →
      ContDiffOn ℝ ∞ (fun t => g t / Complex.ofReal (deriv p t)) U := fun g hg =>
    (hd.smul hg).congr fun t _ => by
      simp only [Pi.smul_apply', Complex.real_smul, div_eq_inv_mul, ofReal_inv]
  intro s
  induction s with
  | zero => exact key q hq
  | succ s ih => exact key _ (ih.deriv_of_isOpen hU (by simp))

/-- One integration by parts in 2.3.22: with `E(t) = e^{ixp(t)}`,
`E(T)Pₛ(T) = E(b)Pₛ(b) + ix ∫_b^T E Pₛ p' + ∫_b^T E Pₛ₊₁ p'`. -/
private lemma stationaryPhase_ibp {p : ℝ → ℝ} {q : ℝ → ℂ} {a b T x : ℝ} (hab : a < b)
    (hbT : b ≤ T) (hp : ContDiffOn ℝ ∞ p (Ioi a)) (hq : ContDiffOn ℝ ∞ q (Ioi a))
    (hp' : ∀ t ∈ Ioi a, 0 < deriv p t) (s : ℕ) :
    Complex.exp (I * x * p T) * stationaryPhaseP p q s T =
      Complex.exp (I * x * p b) * stationaryPhaseP p q s b +
      I * x * (∫ t in b..T, Complex.exp (I * x * p t) * stationaryPhaseP p q s t * deriv p t) +
      ∫ t in b..T, Complex.exp (I * x * p t) * stationaryPhaseP p q (s + 1) t * deriv p t := by
  have hP := contDiffOn_stationaryPhaseP isOpen_Ioi hp hq fun t ht => (hp' t ht).ne'
  have hsub : uIcc b T ⊆ Ioi a := by
    rw [uIcc_of_le hbT]; exact fun t ht => hab.trans_le ht.1
  have hpd : ContinuousOn (deriv p) (Ioi a) :=
    (hp.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).continuousOn
  have hE : ContinuousOn (fun t => Complex.exp (I * x * p t)) (Ioi a) :=
    (continuous_ofReal.comp_continuousOn hp.continuousOn |>.const_smul (I * x)).cexp
  have hc : ∀ k, ContinuousOn (fun t => Complex.exp (I * x * p t) * stationaryPhaseP p q k t *
      deriv p t) (Ioi a) := fun k =>
    (hE.mul (hP k).continuousOn).mul (continuous_ofReal.comp_continuousOn hpd)
  have hderiv : ∀ t ∈ uIcc b T, HasDerivAt
      (fun t => Complex.exp (I * x * p t) * stationaryPhaseP p q s t)
      (I * x * (Complex.exp (I * x * p t) * stationaryPhaseP p q s t * deriv p t) +
        Complex.exp (I * x * p t) * stationaryPhaseP p q (s + 1) t * deriv p t) t := by
    intro t ht
    have ht' : Ioi a ∈ 𝓝 t := Ioi_mem_nhds (hsub ht)
    have h1 := (((hp.differentiableOn (by simp)).differentiableAt ht').hasDerivAt.ofReal_comp
      |>.const_mul (I * x)).cexp
    have h2 := (((hP s).differentiableOn (by simp)).differentiableAt ht').hasDerivAt
    convert h1.mul h2 using 1
    have hne : ((deriv p t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hp' t (hsub ht)).ne'
    simp only [stationaryPhaseP]
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hc s).const_smul (I * x)).add (hc (s + 1)) |>.mono hsub).intervalIntegrable
  rw [intervalIntegral.integral_add (((hc s).mono hsub).intervalIntegrable.const_mul _)
    ((hc (s + 1)).mono hsub).intervalIntegrable, intervalIntegral.integral_const_mul] at h
  linear_combination -h

/-- `e^{ip(T)}` takes every value `e^{ic}` at arbitrarily large `T` when `p → ∞` continuously. -/
private lemma frequently_exp_mul_I_eq {p : ℝ → ℝ} {b : ℝ} (hpc : ContinuousOn p (Ici b))
    (hpinf : Tendsto p atTop atTop) (c : ℝ) :
    ∃ᶠ T in atTop, Complex.exp (I * p T) = Complex.exp (I * c) := by
  rw [frequently_atTop]
  intro k
  set k' := max k b
  obtain ⟨T₂, hT₂, hT₂k⟩ := ((hpinf.eventually_ge_atTop (p k' + 2 * π)).and
    (eventually_ge_atTop k')).exists
  set m : ℤ := ⌈(p k' - c) / (2 * π)⌉
  have hm1 : (p k' - c) / (2 * π) ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (p k' - c) / (2 * π) + 1 := Int.ceil_lt_add_one _
  have h2π : 0 < 2 * π := by positivity
  rw [div_le_iff₀ h2π] at hm1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ h2π] at hm2
  obtain ⟨T, hT, hpT⟩ := intermediate_value_Icc hT₂k
    (hpc.mono fun t ht => (le_max_right k b).trans ht.1)
    (show c + 2 * π * m ∈ Icc (p k') (p T₂) from ⟨by nlinarith, by nlinarith⟩)
  refine ⟨T, (le_max_left k b).trans hT.1, ?_⟩
  rw [hpT]
  push_cast
  rw [show I * (c + 2 * π * m) = I * c + m * (2 * π * I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If `e^{ixp(T)} g(T)` converges as `T → ∞` for every `x ≥ x₁`, and `p → ∞` continuously, then
`g(T) → 0`. -/
private lemma tendsto_zero_of_tendsto_exp_mul {p : ℝ → ℝ} {g : ℝ → ℂ} {b x₁ : ℝ}
    (hpc : ContinuousOn p (Ici b)) (hpinf : Tendsto p atTop atTop)
    (hlim : ∀ x, x₁ ≤ x → ∃ ℓ, Tendsto (fun T => Complex.exp (I * x * p T) * g T) atTop (𝓝 ℓ)) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨ℓ₁, h₁⟩ := hlim x₁ le_rfl
  obtain ⟨ℓ₂, h₂⟩ := hlim (x₁ + 1) (by linarith)
  have hn : ∀ x T : ℝ, ‖Complex.exp (I * x * p T) * g T‖ = ‖g T‖ := by
    intro x T
    rw [norm_mul, Complex.norm_exp]
    simp
  have hg : Tendsto (fun T => ‖g T‖) atTop (𝓝 ‖ℓ₁‖) := by simpa only [hn] using h₁.norm
  by_cases hr : ‖ℓ₁‖ = 0
  · rw [hr] at hg
    exact tendsto_zero_iff_norm_tendsto_zero.2 hg
  exfalso
  have hℓ₁ : ℓ₁ ≠ 0 := norm_ne_zero_iff.1 hr
  have hgne : ∀ᶠ T in atTop, g T ≠ 0 :=
    (hg.eventually (lt_mem_nhds (norm_pos_iff.2 hℓ₁))).mono fun T hT => norm_pos_iff.1 hT
  have he : Tendsto (fun T => Complex.exp (I * p T)) atTop (𝓝 (ℓ₂ / ℓ₁)) := by
    refine (h₂.div h₁ hℓ₁).congr' ?_
    filter_upwards [hgne] with T hT
    simp only [Pi.div_apply]
    rw [show I * ((x₁ + 1 : ℝ) : ℂ) * p T = I * x₁ * p T + I * p T by push_cast; ring,
      Complex.exp_add]
    field_simp [Complex.exp_ne_zero]
  have h1 := tendsto_nhds_unique_of_frequently_eq he tendsto_const_nhds
    (frequently_exp_mul_I_eq hpc hpinf 0)
  have h2 := tendsto_nhds_unique_of_frequently_eq he tendsto_const_nhds
    (frequently_exp_mul_I_eq hpc hpinf π)
  rw [h1, mul_comm I (π : ℂ), Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The tail of 2.3.22 by repeated integration by parts: for `x ≥ max x₀ 1`,
`L₀(x) = e^{ixp(a+1)} ∑_{s<M} Pₛ(a+1) (i/x)^{s+1} + (i/x)^M L_M(x)`. -/
private lemma stationaryPhase_tail_eq {p : ℝ → ℝ} {q : ℝ → ℂ} {a x₀ : ℝ}
    (hp : ContDiffOn ℝ ∞ p (Ioi a)) (hq : ContDiffOn ℝ ∞ q (Ioi a))
    (hp' : ∀ t ∈ Ioi a, 0 < deriv p t) (hpinf : Tendsto p atTop atTop) {L : ℕ → ℝ → ℂ}
    (hunif : ∀ s : ℕ, TendstoUniformlyOn (fun (T x : ℝ) => ∫ t in (a + 1)..T,
      Complex.exp (I * x * p t) * stationaryPhaseP p q s t * deriv p t) (L s) atTop (Ici x₀))
    (M : ℕ) {x : ℝ} (hx : max x₀ 1 ≤ x) :
    L 0 x = Complex.exp (I * x * p (a + 1)) * ∑ s ∈ range M,
      stationaryPhaseP p q s (a + 1) * (I / x) ^ (s + 1) + (I / x) ^ M * L M x := by
  set P := stationaryPhaseP p q
  set E : ℝ → ℝ → ℂ := fun x t => Complex.exp (I * x * p t)
  have hab : a < a + 1 := by linarith
  have hpc : ContinuousOn p (Ici (a + 1)) :=
    hp.continuousOn.mono fun t ht => hab.trans_le ht
  have hnE : ∀ x t : ℝ, ‖E x t‖ = 1 := fun x t => by
    simp only [E, Complex.norm_exp]
    simp
  -- the integrated-by-parts identity in the limit `T → ∞`
  have hT : ∀ s, ∀ x ∈ Ici x₀, Tendsto (fun T => E x T * P s T) atTop
      (𝓝 (E x (a + 1) * P s (a + 1) + I * x * L s x + L (s + 1) x)) := by
    intro s x hx
    refine ((tendsto_const_nhds.add (((hunif s).tendsto_at hx).const_mul (I * x))).add
      ((hunif (s + 1)).tendsto_at hx)).congr' ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with T hT
    exact (stationaryPhase_ibp hab hT hp hq hp' s).symm
  have hPlim : ∀ s, Tendsto (P s) atTop (𝓝 0) := fun s =>
    tendsto_zero_of_tendsto_exp_mul hpc hpinf fun x hx => ⟨_, hT s x hx⟩
  have hrec : ∀ s, ∀ x, max x₀ 1 ≤ x →
      L s x = I / x * (E x (a + 1) * P s (a + 1) + L (s + 1) x) := by
    intro s x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [le_max_right x₀ 1])
    have h0 : Tendsto (fun T => E x T * P s T) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simpa only [norm_mul, hnE, one_mul, norm_zero] using (hPlim s).norm
    have h := tendsto_nhds_unique (hT s x ((le_max_left x₀ 1).trans hx)) h0
    field_simp
    linear_combination (-I) * h + (L s x * x) * I_sq
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, hrec M x hx, sum_range_succ]
    ring

/-- A limit of `∫_b^T e^{ixp} G p'`, uniform in `x ≥ x₀`, is bounded in `x ≥ x₀`. -/
private lemma exists_bound_of_tendstoUniformlyOn {p : ℝ → ℝ} {G : ℝ → ℂ} {b x₀ : ℝ}
    {L : ℝ → ℂ} (hunif : TendstoUniformlyOn (fun (T x : ℝ) => ∫ t in b..T,
      Complex.exp (I * x * p t) * G t * deriv p t) L atTop (Ici x₀)) :
    ∃ K, ∀ x ∈ Ici x₀, ‖L x‖ ≤ K := by
  obtain ⟨T, hT1, hT2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos).and
    (eventually_ge_atTop b)).exists
  refine ⟨1 + ∫ t in b..T, ‖G t * deriv p t‖, fun x hx => ?_⟩
  have h1 := hT1 x hx
  have h2 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => Complex.exp (I * x * p t) * G t * deriv p t) hT2
  have h3 : (∫ t in b..T, ‖Complex.exp (I * x * p t) * G t * deriv p t‖) =
      ∫ t in b..T, ‖G t * deriv p t‖ := by
    congr 1
    funext t
    rw [mul_assoc, norm_mul, Complex.norm_exp]
    simp
  rw [dist_eq_norm] at h1
  linarith [norm_le_norm_add_norm_sub' (L x)
    (∫ t in b..T, Complex.exp (I * x * p t) * G t * deriv p t), norm_sub_rev
    (L x) (∫ t in b..T, Complex.exp (I * x * p t) * G t * deriv p t)]

-- stronger than DLMF: the hypothesis `P₀(t) → 0` is not needed.
/-- DLMF 2.3.22–2.3.23, case (d): under (a), (b) of `stationaryPhase_endpoint` on `(a, ∞)`, if
`p(t) → ∞` as `t → ∞` and each integral `∫^∞ e^{ixp(t)} Pₛ(t) p'(t) dt` (2.3.22) converges
uniformly for `x ≥ x₀`, then the second sum in 2.3.23 is absent:
`I(x) ∼ e^{ixp(a)} ∑ exp((s+λ)πi/(2μ)) Γ((s+λ)/μ) bₛ x^{-(s+λ)/μ}`, where
`I(x) = ∫ₐ^{a+1} e^{ixp} q + lim_{T→∞} ∫_{a+1}^T e^{ixp} q`. Stronger than DLMF, which also
assumes `P₀(t) → 0` as `t → ∞`. -/
@[dlmf 2.3.E22, dlmf 2.3.E23, dlmf 2.3.iv]
theorem stationaryPhase_endpoint_infinite' {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}
    {a lam mu x₀ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp0 : 0 < pc 0) (hp : ContDiffOn ℝ ∞ p (Ioi a)) (hq : ContDiffOn ℝ ∞ q (Ioi a))
    (hp' : ∀ t ∈ Ioi a, 0 < deriv p t)
    (hpexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + mu) * pc s)
      (iteratedDeriv k fun t => p t - p a))
    (hqexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1 - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + lam - 1) • qc s) (iteratedDeriv k q))
    (hpinf : Tendsto p atTop atTop)
    {L : ℕ → ℝ → ℂ}
    (hunif : ∀ s : ℕ, TendstoUniformlyOn (fun (T x : ℝ) => ∫ t in (a + 1)..T,
      Complex.exp (I * x * p t) * stationaryPhaseP p q s t * deriv p t) (L s) atTop (Ici x₀)) :
    HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Complex.exp (I * x * p a) * (x : ℂ) ^ (-(((s : ℂ) + lam) / mu)))
      (fun s => Complex.exp (((s : ℂ) + lam) * π * I / (2 * mu)) *
        Real.Gamma (((s : ℝ) + lam) / mu) *
        laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s)
      (fun x => (∫ t in Ioo a (a + 1), Complex.exp (I * x * p t) * q t) + L 0 x) := by
  set P := stationaryPhaseP p q
  have hab : a < a + 1 := by linarith
  have hPs := contDiffOn_stationaryPhaseP isOpen_Ioi hp hq fun t ht => (hp' t ht).ne'
  have hnE : ∀ x t : ℝ, ‖Complex.exp (I * x * p t)‖ = 1 := fun x t => by
    rw [Complex.norm_exp]
    simp
  intro N
  set M := ⌈((N : ℝ) + lam) / mu⌉₊
  have hM : ((N : ℝ) + lam) / mu ≤ M := Nat.le_ceil _
  obtain ⟨K, hK⟩ := exists_bound_of_tendstoUniformlyOn (hunif M)
  have hfin := stationaryPhase_endpoint (b := a + 1) (pb := p (a + 1))
    (Pb := fun s => P s (a + 1)) hab hlam hmu hp0 (hp.mono Ioo_subset_Ioi_self)
    (hq.mono Ioo_subset_Ioi_self) (fun t ht => hp' t ht.1) hpexp hqexp
    ((hp.continuousOn.continuousAt (Ioi_mem_nhds hab)).tendsto.mono_left nhdsWithin_le_nhds)
    (fun s => ((hPs s).continuousOn.continuousAt (Ioi_mem_nhds hab)).tendsto.mono_left
      nhdsWithin_le_nhds) N M
  set g : ℝ → ℝ := fun x => x ^ (-(((N : ℝ) + lam) / mu))
  have hφ : g =O[atTop] fun x : ℝ =>
      Complex.exp (I * x * p a) * (x : ℂ) ^ (-(((N : ℂ) + lam) / mu)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_mul, hnE, one_mul, norm_cpow_eq_rpow_re_of_pos hx, one_mul,
      Real.norm_of_nonneg (by positivity)]
    simp [g]
  have hsum : (fun x : ℝ => x ^ (-(((N : ℝ) + lam) / mu)) + x ^ (-((M : ℝ) + 1))) =O[atTop] g := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have h1 : x ^ (-((M : ℝ) + 1)) ≤ x ^ (-(((N : ℝ) + lam) / mu)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  have htail : (fun x : ℝ => (I / x) ^ M * L M x) =O[atTop] g := by
    refine IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop (max x₀ 1)] with x hx
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    have hKx := hK x ((le_max_left _ _).trans hx)
    rw [norm_mul, norm_pow, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / x) ^ M ≤ x ^ (-(((N : ℝ) + lam) / mu)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (1 / x) ^ M * ‖L M x‖ ≤ x ^ (-(((N : ℝ) + lam) / mu)) * K :=
          mul_le_mul h1 hKx (norm_nonneg _) (by positivity)
      _ = K * g x := mul_comm _ _
  refine IsBigO.trans ?_ hφ
  refine ((hfin.trans hsum).add htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max x₀ 1)] with x hx
  rw [stationaryPhase_tail_eq hp hq hp' hpinf hunif M hx, mul_sum]
  simp only [smul_eq_mul]
  rw [sum_congr rfl fun (n : ℕ) _ => show Complex.exp (I * x * p a) *
      (Complex.exp (((n : ℂ) + lam) * π * I / (2 * mu)) * Real.Gamma (((n : ℝ) + lam) / mu) *
        laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu n *
        (x : ℂ) ^ (-(((n : ℂ) + lam) / mu))) =
      Complex.exp (I * x * p a) * (x : ℂ) ^ (-(((n : ℂ) + lam) / mu)) *
        (Complex.exp (((n : ℂ) + lam) * π * I / (2 * mu)) * Real.Gamma (((n : ℝ) + lam) / mu) *
          laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu n) by ring]
  ring

/-- DLMF 2.3.22–2.3.23, case (d): under (a), (b) of `stationaryPhase_endpoint` on `(a, ∞)`, if
`p(t) → ∞`, `P₀(t) → 0` as `t → ∞` and each integral `∫^∞ e^{ixp(t)} Pₛ(t) p'(t) dt` (2.3.22)
converges uniformly for `x ≥ x₀`, then the second sum in 2.3.23 is absent:
`I(x) ∼ e^{ixp(a)} ∑ exp((s+λ)πi/(2μ)) Γ((s+λ)/μ) bₛ x^{-(s+λ)/μ}`, where
`I(x) = ∫ₐ^{a+1} e^{ixp} q + lim_{T→∞} ∫_{a+1}^T e^{ixp} q`. -/
@[dlmf 2.3.E22, dlmf 2.3.E23, dlmf 2.3.iv]
theorem stationaryPhase_endpoint_infinite {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}
    {a lam mu x₀ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp0 : 0 < pc 0) (hp : ContDiffOn ℝ ∞ p (Ioi a)) (hq : ContDiffOn ℝ ∞ q (Ioi a))
    (hp' : ∀ t ∈ Ioi a, 0 < deriv p t)
    (hpexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + mu) * pc s)
      (iteratedDeriv k fun t => p t - p a))
    (hqexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1 - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + lam - 1) • qc s) (iteratedDeriv k q))
    (hpinf : Tendsto p atTop atTop) (_hP0 : Tendsto (stationaryPhaseP p q 0) atTop (𝓝 0))
    {L : ℕ → ℝ → ℂ}
    (hunif : ∀ s : ℕ, TendstoUniformlyOn (fun (T x : ℝ) => ∫ t in (a + 1)..T,
      Complex.exp (I * x * p t) * stationaryPhaseP p q s t * deriv p t) (L s) atTop (Ici x₀)) :
    HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Complex.exp (I * x * p a) * (x : ℂ) ^ (-(((s : ℂ) + lam) / mu)))
      (fun s => Complex.exp (((s : ℂ) + lam) * π * I / (2 * mu)) *
        Real.Gamma (((s : ℝ) + lam) / mu) *
        laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s)
      (fun x => (∫ t in Ioo a (a + 1), Complex.exp (I * x * p t) * q t) + L 0 x) :=
  stationaryPhase_endpoint_infinite' hlam hmu hp0 hp hq hp' hpexp hqexp hpinf hunif

end DLMF.AsymptoticApproximations
