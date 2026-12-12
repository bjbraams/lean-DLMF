/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Integrals.Basic
public import DLMF.AsymptoticApproximations.Integrals.ExpansionCoefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.AsymptoticApproximations.Integrals.Laplace
import DLMFMathlib.Analysis.Asymptotics.FourierWatson
import DLMFMathlib.Analysis.Asymptotics.RamifiedDerivativeBounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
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
  let β (s : ℕ) := ((s : ℝ) + lam) / mu
  have hβ0 : 0 < β 0 := by simpa [β] using div_pos hlam hmu
  have hβmono : Monotone β := fun m n h =>
    div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr h) lam) hmu.le
  have hβtop : Tendsto β atTop atTop :=
    (tendsto_atTop_add_const_right _ lam tendsto_natCast_atTop_atTop).atTop_div_const hmu
  have he (s : ℕ) : ((s : ℝ) + lam - mu) / mu = β s - 1 := by
    rw [sub_div, div_self hmu.ne']
  have hexp' (j : ℕ) : HasAsymptoticExpansion (𝓝[>] 0)
      (fun s (t : ℝ) => t ^ (β s - 1 - j))
      (fun s => (descPochhammer ℝ j).eval (β s - 1) • a s) (iteratedDeriv j q) := by
    simpa only [he] using hexp j
  refine (hasAsymptoticExpansion_improperFourier_of_rpow_derivatives hq hβ0 hβmono hβtop
    hexp' hunif).congr_coeff fun s => ?_
  have hphase : (β s : ℂ) * π * I / 2 = ((s : ℂ) + lam) * π * I / (2 * mu) := by
    simp only [β, ofReal_div, ofReal_add, ofReal_natCast]
    field_simp [ofReal_ne_zero.mpr hmu.ne']
  rw [hphase]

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

/-- The derivatives of the phase amplitudes have the endpoint bounds dictated by
the recursion and the leading phase power. -/
private lemma isBigO_stationaryPhaseP_of_derivative_bounds {p : ℝ → ℝ} {q : ℝ → ℂ}
    {a b lam mu : ℝ} (hab : a < b) (hp : ContDiffOn ℝ ∞ p (Ioo a b))
    (hq : ContDiffOn ℝ ∞ q (Ioo a b)) (hd : ∀ t ∈ Ioo a b, 0 < deriv p t)
    (hPd : ∀ s, ContDiffOn ℝ ∞ (stationaryPhaseP p q s) (Ioo a b))
    (hInv : HasRpowDerivativeBounds (fun t => (deriv p t)⁻¹) a (-(mu - 1)))
    (hQ : HasRpowDerivativeBounds q a (lam - 1)) (s : ℕ) :
    HasRpowDerivativeBounds (stationaryPhaseP p q s) a (lam - (s + 1) * mu) := by
  have hc : ContDiffOn ℝ ∞ (fun t => (deriv p t)⁻¹) (Ioo a b) :=
    (hp.deriv_of_isOpen isOpen_Ioo (by simp)).inv (fun t ht => (hd t ht).ne')
  have himp (f : ℝ → ℂ) (c : ℝ) (hf : ContDiffOn ℝ ∞ f (Ioo a b))
      (hf' : HasRpowDerivativeBounds f a c) :
      HasRpowDerivativeBounds (fun t => f t / Complex.ofReal (deriv p t)) a (-(mu - 1) + c) := by
    convert HasRpowDerivativeBounds.smul hab hc hf hInv hf' using 1
    funext t
    simp only [Pi.smul_apply', Complex.real_smul, ofReal_inv, div_eq_inv_mul]
  induction s with
  | zero =>
    rw [stationaryPhaseP]
    exact (by simpa only [Nat.cast_zero, zero_add, one_mul, neg_sub,
      show 1 - mu + (lam - 1) = lam - mu by ring] using himp q (lam - 1) hq hQ)
  | succ s ih =>
    have H := himp (deriv (stationaryPhaseP p q s)) (lam - (s + 1) * mu - 1)
      ((hPd s).deriv_of_isOpen isOpen_Ioo (by simp)) ih.deriv
    rw [stationaryPhaseP]
    convert H using 1
    push_cast
    ring

/-- The derivative of the phase change agrees with that of the phase. -/
private lemma hasDerivAt_phase_change {p : ℝ → ℝ} {a b : ℝ}
    {e : OpenPartialHomeomorph ℝ ℝ} (he : EqOn (⇑e) (fun t => p t - p a) (Ioo a b))
    (hp : ContDiffOn ℝ ∞ p (Ioo a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt e (deriv p t) t := by
  refine (((hp.differentiableOn (by simp)).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt.sub_const (p a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact he hs

/-- Differentiating with respect to the increasing phase gives the recursion defining `Pₛ`. -/
private lemma contDiffOn_and_iteratedDeriv_stationaryPhase_pullback {p : ℝ → ℝ} {q : ℝ → ℂ}
    {a b : ℝ} {U : Set ℝ} {e : OpenPartialHomeomorph ℝ ℝ} (hs : e.source = Ioo a b)
    (ht : e.target = U) (he : EqOn (⇑e) (fun t => p t - p a) (Ioo a b))
    (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (hd : ∀ t ∈ Ioo a b, 0 < deriv p t)
    (hPc : ∀ j, ContDiffOn ℝ ∞ (stationaryPhaseP p q j) (Ioo a b)) :
    ContDiffOn ℝ ∞ (fun v => stationaryPhaseP p q 0 (e.symm v)) U ∧
      ∀ j, EqOn (iteratedDeriv j (fun v => stationaryPhaseP p q 0 (e.symm v)))
        (fun v => stationaryPhaseP p q j (e.symm v)) U := by
  have hm : MapsTo e.symm U (Ioo a b) := fun v hv => hs ▸ e.map_target (ht.symm ▸ hv)
  have hc : ContDiffOn ℝ ∞ e.symm U := by
    intro v hv
    have hu := hm hv
    exact (e.contDiffAt_symm_deriv (hd _ hu).ne' (ht.symm ▸ hv) (hasDerivAt_phase_change he hp hu)
      (((hp.contDiffAt (Ioo_mem_nhds hu.1 hu.2)).sub contDiffAt_const).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht'
        exact he ht'))).contDiffWithinAt
  have hDeriv (j : ℕ) (v : ℝ) (hv : v ∈ U) :
      HasDerivAt (fun v => stationaryPhaseP p q j (e.symm v))
        (stationaryPhaseP p q (j + 1) (e.symm v)) v := by
    have hu := hm hv
    have hpD := e.hasDerivAt_symm (ht.symm ▸ hv) (hd _ hu).ne' (hasDerivAt_phase_change he hp hu)
    have hP := ((hPc j).differentiableOn (by simp)).differentiableAt (Ioo_mem_nhds hu.1 hu.2)
    convert hP.hasDerivAt.scomp v hpD using 1 <;>
      first | rfl | simp only [stationaryPhaseP, Complex.real_smul, ofReal_inv, div_eq_inv_mul]
  refine ⟨(hPc 0).comp hc hm, fun j => ?_⟩
  have hU : IsOpen U := ht ▸ e.open_target
  induction j with
  | zero => exact fun v _ => by rw [iteratedDeriv_zero]
  | succ j ih =>
    intro v hv
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun v => stationaryPhaseP p q 0 (e.symm v)) =ᶠ[𝓝 v]
        fun v => stationaryPhaseP p q j (e.symm v) := by
      filter_upwards [hU.mem_nhds hv] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    exact (hDeriv j v hv).deriv

/-- Substitution by the increasing phase in the Fourier integral. -/
private lemma integral_eq_stationaryPhase_pullback {p : ℝ → ℝ} {q : ℝ → ℂ}
    {a b B : ℝ} {e : OpenPartialHomeomorph ℝ ℝ} (hs : e.source = Ioo a b)
    (ht : e.target = Ioo 0 B) (he : EqOn (⇑e) (fun t => p t - p a) (Ioo a b))
    (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (hd : ∀ t ∈ Ioo a b, 0 < deriv p t) (x : ℝ) :
    (∫ t in Ioo a b, exp (I * x * p t) * q t) =
      exp (I * x * p a) *
        ∫ v in Ioo 0 B, exp (I * x * v) * stationaryPhaseP p q 0 (e.symm v) := by
  have heD (t : ℝ) (ht' : t ∈ Ioo a b) : HasDerivWithinAt e (deriv p t) (Ioo a b) t :=
    (hasDerivAt_phase_change he hp ht').hasDerivWithinAt
  have hImg : e '' Ioo a b = Ioo 0 B := by
    rw [← hs, ← ht]
    exact e.image_source_eq_target
  rw [← integral_const_mul, ← hImg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo heD
      (hs ▸ e.injOn)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t htt => ?_
  have hpt := hd t htt
  have hphase : exp (I * (x : ℂ) * p a) * exp (I * x * e t) = exp (I * x * p t) := by
    rw [← exp_add]
    congr 1
    rw [he htt, ofReal_sub]
    ring
  rw [e.left_inv (hs.symm ▸ htt), stationaryPhaseP, abs_of_pos hpt, Complex.real_smul,
    ← hphase]
  field_simp [ofReal_ne_zero.mpr hpt.ne']

/-- The amplitude in phase coordinates has the Laplace coefficients at zero. -/
private lemma hasAsymptoticExpansion_stationaryPhase_pullback {p : ℝ → ℝ} {q : ℝ → ℂ}
    {a b B lam mu : ℝ} (hB : 0 < B) (hmu : 0 < mu) {e : OpenPartialHomeomorph ℝ ℝ}
    (hs : e.source = Ioo a b) (ht : e.target = Ioo 0 B)
    (he : EqOn (⇑e) (fun t => p t - p a) (Ioo a b))
    (hι : Tendsto e.symm (𝓝[>] 0) (𝓝[>] a)) {c : ℕ → ℂ}
    (hexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (p t - p a) ^ (((s : ℝ) + lam - mu) / mu)) c
      (fun t => q t / Complex.ofReal (deriv p t))) :
    HasAsymptoticExpansion (𝓝[>] 0)
      (fun s (v : ℝ) => v ^ (((s : ℝ) + lam) / mu - 1)) c
      (fun v => stationaryPhaseP p q 0 (e.symm v)) := by
  refine ((hexp.comp_tendsto hι).congr_scale fun s => ?_).congr'
    (Eventually.of_forall fun _ => by simp only [stationaryPhaseP, Function.comp_apply])
  filter_upwards [Ioo_mem_nhdsGT hB] with v hv
  have htv : v ∈ e.target := ht.symm ▸ hv
  have htv' : e.symm v ∈ Ioo a b := hs ▸ e.map_target htv
  have h := he htv'
  rw [e.right_inv htv] at h
  change v = p (e.symm v) - p a at h
  change (p (e.symm v) - p a) ^ (((s : ℝ) + lam - mu) / mu) = _
  rw [← h, sub_div, div_self hmu.ne']

/-- The derivative power bounds persist under substitution by the leading phase power. -/
private lemma exists_isBigO_iteratedDeriv_stationaryPhase_pullback {p : ℝ → ℝ} {q : ℝ → ℂ}
    {a b B lam mu : ℝ} (hB : 0 < B) (hmu : 0 < mu) {e : OpenPartialHomeomorph ℝ ℝ}
    (hs : e.source = Ioo a b) (ht : e.target = Ioo 0 B)
    (he : EqOn (⇑e) (fun t => p t - p a) (Ioo a b))
    (hι : Tendsto e.symm (𝓝[>] 0) (𝓝[>] a)) {pc : ℕ → ℝ} (hp0 : 0 < pc 0)
    (hexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun s : ℕ => fun t : ℝ => (t - a) ^ ((s : ℝ) + mu)) pc (fun t => p t - p a))
    (hP : ∀ s, HasRpowDerivativeBounds (stationaryPhaseP p q s) a (lam - (s + 1) * mu))
    (hF : ∀ j, EqOn (iteratedDeriv j (fun v => stationaryPhaseP p q 0 (e.symm v)))
      (fun v => stationaryPhaseP p q j (e.symm v)) (Ioo 0 B)) (j : ℕ) :
    ∃ d : ℝ, iteratedDeriv j (fun v => stationaryPhaseP p q 0 (e.symm v)) =O[𝓝[>] 0]
      fun t => t ^ d := by
  let r : ℝ := lam - (j + 1) * mu
  have hR : stationaryPhaseP p q j =O[𝓝[>] a] fun t => (t - a) ^ r := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] using hP j 0
  refine ⟨r / mu, ((hR.trans (isBigO_rpow_phase_change hmu hp0 hexp r)).comp_tendsto hι).congr'
    ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hB] with v hv
    exact (hF j hv).symm
  · filter_upwards [Ioo_mem_nhdsGT hB] with v hv
    have htv : v ∈ e.target := ht.symm ▸ hv
    have h := he (hs ▸ e.map_target htv)
    rw [e.right_inv htv] at h
    change v = p (e.symm v) - p a at h
    change (p (e.symm v) - p a) ^ (r / mu) = _
    rw [← h]

/-- The oscillatory factor for the initial phase has modulus one, so it leaves the
error order invariant. -/
private lemma isBigO_fourierIntegral_phase_factor {f : ℝ → ℂ} {g : ℝ → ℝ} (h : f =O[atTop] g)
    (a : ℝ) : (fun x : ℝ => exp (I * x * a) * f x) =O[atTop] g := by
  obtain ⟨C, hC⟩ := h.isBigOWith
  exact IsBigO.of_bound C (hC.bound.mono fun x hx => by
    have he : ‖exp (I * (x : ℂ) * a)‖ = 1 := by rw [Complex.norm_exp]; simp
    simpa only [norm_mul, he, one_mul] using hx)


/-- Reintroducing the initial phase and writing the real frequency powers as complex powers
gives the stationary-phase estimate in the original coordinates. -/
private lemma isBigO_stationaryPhase_of_phase_coordinate_expansion {p : ℝ → ℝ}
    {q F : ℝ → ℂ} {a b pb lam mu : ℝ} (hmu : 0 < mu) {β : ℕ → ℝ}
    (hβ : ∀ s, β s = ((s : ℝ) + lam) / mu) {c : ℕ → ℂ} {Pb : ℕ → ℂ}
    (hI : ∀ x : ℝ, (∫ t in Ioo a b, exp (I * x * p t) * q t) =
      exp (I * x * p a) * ∫ v in Ioo 0 (pb - p a), exp (I * x * v) * F v) (N M : ℕ)
    (h : (fun x : ℝ => (∫ t in Ioo 0 (pb - p a), exp (I * x * t) * F t) -
        (∑ s ∈ range N, (x ^ (-β s)) •
          (exp ((β s : ℂ) * π * I / 2) * Real.Gamma (β s) * c s)) +
        exp (I * x * ((pb - p a : ℝ) : ℂ)) * (∑ s ∈ range M, Pb s * (I / x) ^ (s + 1))) =O[atTop]
      fun x : ℝ => x ^ (-β N) + x ^ (-((M : ℝ) + 1))) :
    (fun x : ℝ => (∫ t in Ioo a b, exp (I * x * p t) * q t) -
        exp (I * x * p a) * ∑ s ∈ range N, exp (((s : ℂ) + lam) * π * I / (2 * mu)) *
          Real.Gamma (((s : ℝ) + lam) / mu) * c s * (x : ℂ) ^ (-(((s : ℂ) + lam) / mu)) +
        exp (I * x * pb) * ∑ s ∈ range M, Pb s * (I / x) ^ (s + 1))
      =O[atTop] fun x => x ^ (-(((N : ℝ) + lam) / mu)) + x ^ (-((M : ℝ) + 1)) := by
  refine (isBigO_fourierIntegral_phase_factor h (p a)).congr' ?_
    (Eventually.of_forall fun x => by rw [hβ N])
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hxphase (s : ℕ) : (β s : ℂ) * π * I / 2 = ((s : ℂ) + lam) * π * I / (2 * mu) := by
    simp only [hβ, ofReal_div, ofReal_add, ofReal_natCast]
    field_simp [ofReal_ne_zero.mpr hmu.ne']
  have hxpow (s : ℕ) : ((x ^ (-β s) : ℝ) : ℂ) = (x : ℂ) ^ (-(((s : ℂ) + lam) / mu)) := by
    rw [ofReal_cpow hx.le]
    simp only [hβ, ofReal_neg, ofReal_div, ofReal_add, ofReal_natCast]
  rw [hI x]
  simp only [Complex.real_smul, hxphase, hxpow]
  have hPb' : exp (I * (x : ℂ) * pb) = exp (I * x * p a) * exp (I * x * ((pb - p a : ℝ) : ℂ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [hPb', ← mul_sub]
  simp only [mul_assoc]
  rw [← mul_add]
  congr 2
  congr 1
  exact sum_congr rfl fun s _ => by rw [hβ s]; ring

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
  let β (s : ℕ) := ((s : ℝ) + lam) / mu
  have hβ0 : 0 < β 0 := by simpa [β] using div_pos hlam hmu
  have hβ : Monotone β := fun m n h =>
    div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr h) lam) hmu.le
  have hβtop : Tendsto β atTop atTop :=
    (tendsto_atTop_add_const_right _ lam tendsto_natCast_atTop_atTop).atTop_div_const hmu
  have hp₀ : HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu)) pc (fun t => p t - p a) := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, descPochhammer_zero,
      Polynomial.eval_one, one_mul] using hpexp 0
  have hq₀ : HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1)) qc q := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, descPochhammer_zero,
      Polynomial.eval_one, one_smul] using hqexp 0
  have hp₁ := hasAsymptoticExpansion_deriv_of_phase hab hp (by simpa using hpexp 1)
  let B := pb - p a
  obtain ⟨hB, e, hs, ht, he, hι₀, hιB⟩ :=
    exists_openPartialHomeomorph_phase_change hab hp hp' (tendsto_phase_of_expansion hmu hp₀) hpb
  let F : ℝ → ℂ := fun v => stationaryPhaseP p q 0 (e.symm v)
  have hPc := contDiffOn_stationaryPhaseP isOpen_Ioo hp hq fun t ht => (hp' t ht).ne'
  obtain ⟨hFc, hFd⟩ := contDiffOn_and_iteratedDeriv_stationaryPhase_pullback hs ht he hp hp' hPc
  have hFormula := hasAsymptoticExpansion_stationaryPhase_pullback hB hmu hs ht he hι₀
    (laplaceCoeff_hasAsymptoticExpansion hlam hmu hp0 hp₀ hp₁ hq₀)
  have hQ : HasRpowDerivativeBounds q a (lam - 1) := by
    intro j
    simpa only [Finset.range_zero, sum_empty, sub_zero, Nat.cast_zero, zero_add] using
      (hqexp j).isBigO 0
  have hP := isBigO_stationaryPhaseP_of_derivative_bounds hab hp hq hp' hPc
    (hasRpowDerivativeBounds_inv_deriv_of_phase_expansion hab hmu hp0 hp hp' hpexp) hQ
  have hGrowth := exists_isBigO_iteratedDeriv_stationaryPhase_pullback hB hmu hs ht he hι₀
    hp0 hp₀ hP hFd
  have hLim (j : ℕ) : Tendsto (iteratedDeriv j F) (𝓝[<] B) (𝓝 (Pb j)) := by
    refine ((hPb j).comp hιB).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hB] with v hv
    exact (hFd j hv).symm
  have h := isBigO_fourierIntegral_sub_endpoint_expansions (β := β) hB hFc
    hβ0 hβ hβtop hFormula hGrowth hLim N M
  exact isBigO_stationaryPhase_of_phase_coordinate_expansion (β := β) hmu (fun _ => rfl)
    (integral_eq_stationaryPhase_pullback hs ht he hp hp') N M h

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
