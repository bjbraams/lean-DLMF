/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Continuation.LogarithmicBranches
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DLMF.Legendre.Continuation.MovingPoint

/-!
# Monodromy of associated Legendre solutions

Explicit transport of `P^{-μ}_ν` around loops encircling the singular point `1`
(DLMF 14.24.3). The transport of `𝑸^μ_ν` around the confocal ellipse (DLMF 14.24.2) lives in
`DLMF.Legendre.Continuation.MovingPoint`.

## Main definitions

* `Transport.regularFactor`, `Transport.transportedValue`, `Transport.transportedDeriv`,
  `Transport.loopLog`: the regular factor of `P^{-μ}_ν`, the transported value and derivative, and a
  continuous logarithm of `γ - 1` along the loop.

## Main results

* `Transport.isTransport_of_local`, `Transport.isTransport_branch`: transports from local solutions,
  and the transport of `P^{-μ}_ν` with a continuous logarithm.
* `Transport.contDiff_loop`: the loop is `C¹`.
* `associatedP_one_continuation`: DLMF 14.24.3.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat ComplexConjugate

namespace DLMF.Legendre

/-! ### Helpers for DLMF 14.24.3: transport of `P^{-μ}_ν` around `1` (namespace `Transport`) -/

/-- A pair `(u, v)` is a Legendre transport along `γ` if near each `t₀` it is `(f ∘ γ, f' ∘ γ)`
for a local solution `f` of the Legendre equation at `γ(t₀)`. -/
theorem Transport.isTransport_of_local (ν μ : ℂ) {γ : ℝ → ℂ} (hγ : Differentiable ℝ γ) {u v : ℝ → ℂ}
    (hloc : ∀ t₀ ∈ Icc (0:ℝ) 1, ∃ f f1 : ℂ → ℂ, ∃ f2 : ℂ, HasDerivAt f (f1 (γ t₀)) (γ t₀) ∧
      HasDerivAt f1 f2 (γ t₀) ∧ 1 - γ t₀ ^ 2 ≠ 0 ∧
      (1 - γ t₀ ^ 2) * f2 - 2 * γ t₀ * f1 (γ t₀) + (ν*(ν+1) - μ^2/(1 - γ t₀ ^ 2)) * f (γ t₀) = 0 ∧
      ∀ᶠ t in 𝓝[Icc 0 1] t₀, u t = f (γ t) ∧ v t = f1 (γ t)) :
    IsLegendreTransport ν μ γ (u 0) (v 0) u v := by
  have hd : ∀ t₀ ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (deriv γ t₀ * v t₀) (Icc 0 1) t₀ ∧
      HasDerivWithinAt v (deriv γ t₀ * (2 * γ t₀ * v t₀ - (ν*(ν+1) - μ^2/(1 - γ t₀ ^ 2)) * u t₀) /
        (1 - γ t₀ ^ 2)) (Icc 0 1) t₀ := by
    intro t₀ ht₀
    obtain ⟨f, f1, f2, hf, hf1, hne, hode, hev⟩ := hloc t₀ ht₀
    have hg := (hγ t₀).hasDerivAt
    have hu0 : u t₀ = f (γ t₀) := (hev.self_of_nhdsWithin ht₀).1
    have hv0 : v t₀ = f1 (γ t₀) := (hev.self_of_nhdsWithin ht₀).2
    have hA := (hf.comp t₀ hg).hasDerivWithinAt (s := Icc 0 1)
    have hB := (hf1.comp t₀ hg).hasDerivWithinAt (s := Icc 0 1)
    refine ⟨(hA.congr_of_eventuallyEq (hev.mono fun t h => h.1) hu0).congr_deriv ?_,
      (hB.congr_of_eventuallyEq (hev.mono fun t h => h.2) hv0).congr_deriv ?_⟩
    · rw [hv0]; ring
    · rw [hv0, hu0, eq_div_iff hne]
      linear_combination (deriv γ t₀) * hode
  refine ⟨rfl, rfl, fun t ht => (hd t ht).1.continuousWithinAt,
    fun t ht => (hd t ht).2.continuousWithinAt, hd⟩

/-- A function continuous within `s` at `t₀` with locally constant exponential is locally
constant. -/
theorem Transport.eventually_eq_of_exp {d : ℝ → ℂ} {s : Set ℝ} {t₀ : ℝ}
    (hd : ContinuousWithinAt d s t₀) (he : ∀ᶠ t in 𝓝[s] t₀, exp (d t) = exp (d t₀)) :
    ∀ᶠ t in 𝓝[s] t₀, d t = d t₀ := by
  have hn : ∀ᶠ t in 𝓝[s] t₀, ‖d t - d t₀‖ < 2*π := by
    have := (hd.tendsto.sub_const (d t₀)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hn, he] with t h1 h2
  have h3 : exp (d t - d t₀) = 1 := by rw [exp_sub, h2, div_self (exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h3
  rw [hn] at h1
  have : ‖(n:ℂ) * (2*π*I)‖ = |(n:ℝ)| * (2*π) := by
    rw [norm_mul, norm_intCast]; simp [abs_of_pos Real.pi_pos]
  rw [this] at h1
  have hn0 : n = 0 := by
    have : |(n:ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have : |n| < 1 := by exact_mod_cast this
    have := abs_lt.mp this
    omega
  rw [hn0] at hn; simp at hn; linear_combination hn

/-- The regular factor `(w+1)^{-μ/2} 𝐅(ν+1, -ν; 1+μ; (1-w)/2)` of `P^{-μ}_ν`. -/
@[expose]
noncomputable def Transport.regularFactor (ν μ w : ℂ) : ℂ :=
  exp (-μ/2*log (w+1)) * regularizedGaussHypergeometric (ν+1) (-ν) (1+μ) ((1-w)/2)

/-- The defining equation of `regularFactor`. -/
theorem Transport.regularFactor_def (ν μ w : ℂ) :
    regularFactor ν μ w =
      exp (-μ/2*log (w+1)) * regularizedGaussHypergeometric (ν+1) (-ν) (1+μ) ((1-w)/2) := rfl

/-- `P^{-μ}_ν(w) = e^{μ log(w-1)/2} K(w)`. -/
theorem Transport.associatedP_eq (ν μ w : ℂ) :
    associatedP ν (-μ) w = exp (μ/2*log (w-1)) * Transport.regularFactor ν μ w := by
  rw [associatedP, Transport.regularFactor, show (1:ℂ) - -μ = 1+μ by ring, ← mul_assoc, ← exp_add]
  congr 2; ring

/-- `𝖯^{-μ}_ν(w) = e^{μ log(1-w)/2} K(w)` (continued into the disk). -/
theorem Transport.ferrersPCont_eq (ν μ w : ℂ) :
    ferrersPCont ν (-μ) w = exp (μ/2*log (1-w)) * Transport.regularFactor ν μ w := by
  rw [ferrersPCont, Transport.regularFactor, show (1:ℂ) - -μ = 1+μ by ring, ← mul_assoc,
                                                                        ← exp_add, add_comm 1 w]
  congr 2; ring

/-- `K` is analytic where `w + 1 ∉ (-∞, 0]` and `(1-w)/2 ∉ [1, ∞)`. -/
theorem Transport.regularFactor_analyticAt (ν μ : ℂ) {w : ℂ} (hp : w+1 ∈ slitPlane)
    (hc : (1-w)/2 ∈ cutPlane) :
    AnalyticAt ℂ (Transport.regularFactor ν μ) w := by
  have hG : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric (ν+1) (-ν) (1+μ) ((1-w)/2)) w :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (by fun_prop) rfl
  have hE : AnalyticAt ℂ (fun w : ℂ => exp (-μ/2*log (w+1))) w := by
    fun_prop (disch := assumption)
  exact hE.mul hG

/-- Derivative of `e^{μL/2} K` for a branch `L` of `log(w-1)` (up to constants). -/
theorem Transport.hasDerivAt_branch (ν μ : ℂ) {L : ℂ → ℂ} {w : ℂ} (hL : HasDerivAt L (1/(w-1)) w)
    (hK : DifferentiableAt ℂ (Transport.regularFactor ν μ) w) :
    HasDerivAt (fun w => exp (μ/2*L w) * Transport.regularFactor ν μ w)
      (exp (μ/2*L w) * (μ/2*Transport.regularFactor ν μ w/(w-1) +
          deriv (Transport.regularFactor ν μ) w)) w := by
  have h := ((hL.const_mul (μ/2)).cexp).mul hK.hasDerivAt
  convert h using 1; ring

/-- `(log(w-1))' = 1/(w-1)`. -/
theorem Transport.hasDerivAt_log_sub_one {w : ℂ} (hw : w-1 ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => log (w-1)) (1/(w-1)) w := by
  simpa using ((hasDerivAt_id w).sub_const 1).clog hw

/-- `(log(1-w))' = 1/(w-1)`. -/
theorem Transport.hasDerivAt_log_one_sub {w : ℂ} (hw : 1-w ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => log (1-w)) (1/(w-1)) w := by
  have h := ((hasDerivAt_id' w).const_sub 1).clog hw
  have hne : 1 - w ≠ 0 := slitPlane_ne_zero hw
  have hne' : w - 1 ≠ 0 := fun h => hne (by linear_combination -h)
  convert h using 1
  field_simp
  ring

/-- The Legendre equation for `𝖯^μ_ν` continued into the unit disk. -/
theorem Transport.ferrersPCont_ode (ν μ : ℂ) {w : ℂ} (hw : w ∈ Metric.ball (0:ℂ) 1) :
    (1-w^2)*iteratedDeriv 2 (ferrersPCont ν μ) w-2*w*deriv (ferrersPCont ν μ) w+
      (ν*(ν+1)-μ^2/(1-w^2))*ferrersPCont ν μ w=0 := by
  set F := ferrersPCont ν μ
  set B := Metric.ball (0:ℂ) 1
  have hF := ferrersPCont_analytic ν μ
  have hne : ∀ w ∈ B, 1 - w^2 ≠ 0 := fun w hw => slitPlane_ne_zero
      (mem_slitPlane_and_cutPlane_of_mem_ball hw).2.2.2.1
  have hE : AnalyticOnNhd ℂ (fun w => (1-w^2)*iteratedDeriv 2 F w-2*w*deriv F w+
      (ν*(ν+1)-μ^2/(1-w^2))*F w) B := by
    intro w hw
    have h2 : AnalyticAt ℂ (iteratedDeriv 2 F) w := by
      rw [iteratedDeriv_eq_iterate]; exact hF.iterated_deriv 2 w hw
    have h1 := hF.deriv w hw
    have h0 := hF w hw
    have hd : AnalyticAt ℂ (fun w : ℂ => μ^2/(1-w^2)) w :=
      analyticAt_const.div (by fun_prop) (hne w hw)
    have h1' : AnalyticAt ℂ (deriv F) w := h1
    have h0' : AnalyticAt ℂ F w := h0
    exact (((analyticAt_const.sub (analyticAt_id.pow 2)).fun_mul h2).fun_sub
      ((analyticAt_const.fun_mul analyticAt_id).fun_mul h1')).fun_add
          ((analyticAt_const.fun_sub hd).fun_mul h0')
  have hI : (I/2 : ℂ) ∈ B := by
    simp only [B, Metric.mem_ball, dist_zero_right, norm_div, norm_I]; norm_num
  have hev : (fun w => (1-w^2)*iteratedDeriv 2 F w-2*w*deriv F w+
      (ν*(ν+1)-μ^2/(1-w^2))*F w) =ᶠ[𝓝 (I/2)] 0 := by
    have hV : IsOpen (B ∩ {w : ℂ | 0 < w.im}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
    have hI' : (I/2:ℂ) ∈ B ∩ {w : ℂ | 0 < w.im} := ⟨hI, by simp⟩
    filter_upwards [hV.mem_nhds hI'] with w ⟨hwB, hwi⟩
    have hloc : F =ᶠ[𝓝 w] fun w => exp (μ*π*I/2) * associatedP ν μ w := by
      filter_upwards [hV.mem_nhds ⟨hwB, hwi⟩] with y ⟨_, hyi⟩
      have := associatedP_eq_ferrersPCont (s := 1) (Or.inl rfl) ν μ (z := y) (by simpa using hyi)
      have e : exp (μ*π*I/2) * exp (-((1:ℝ):ℂ)*μ*π*I/2) = 1 := by
        rw [← exp_add]; push_cast; ring_nf; exact exp_zero
      rw [this, ← mul_assoc, e, one_mul]
    have hw1 : w - 1 ∈ slitPlane := Or.inr (by simp; exact hwi.ne')
    have hd1 := hloc.deriv_eq
    have hd2 := (hloc.iteratedDeriv 2).self_of_nhds
    rw [iteratedDeriv_const_mul_field] at hd2
    rw [show deriv (fun w => exp (μ*π*I/2) * associatedP ν μ w) w =
      exp (μ*π*I/2) * deriv (associatedP ν μ) w from deriv_const_mul _
        (associatedP_analytic ν μ w hw1).differentiableAt] at hd1
    have hode := associatedP_ode ν μ hw1
    simp only [Pi.zero_apply]
    rw [hd2, hd1, hloc.self_of_nhds]
    linear_combination exp (μ*π*I/2) * hode
  exact hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hI hev hw

/-- The transported value `e^{μℓ(t)/2} K(γ(t))`, with `ℓ` a continuous logarithm of `γ - 1`. -/
@[expose]
noncomputable def Transport.transportedValue (ν μ : ℂ) (γ ℓ : ℝ → ℂ) (t : ℝ) : ℂ :=
  exp (μ/2*ℓ t) * Transport.regularFactor ν μ (γ t)

/-- The defining equation of `transportedValue`. -/
theorem Transport.transportedValue_def (ν μ : ℂ) (γ ℓ : ℝ → ℂ) (t : ℝ) :
    transportedValue ν μ γ ℓ t = exp (μ/2*ℓ t) * Transport.regularFactor ν μ (γ t) := rfl

/-- The transported derivative `e^{μℓ(t)/2} (μ K/(2(γ-1)) + K')(γ(t))`. -/
@[expose]
noncomputable def Transport.transportedDeriv (ν μ : ℂ) (γ ℓ : ℝ → ℂ) (t : ℝ) : ℂ :=
  exp (μ/2*ℓ t) * (μ/2*Transport.regularFactor ν μ (γ t)/(γ t - 1) +
      deriv (Transport.regularFactor ν μ) (γ t))

/-- The defining equation of `transportedDeriv`. -/
theorem Transport.transportedDeriv_def (ν μ : ℂ) (γ ℓ : ℝ → ℂ) (t : ℝ) :
    transportedDeriv ν μ γ ℓ t =
      exp (μ/2*ℓ t) * (μ/2*Transport.regularFactor ν μ (γ t)/(γ t - 1) +
          deriv (Transport.regularFactor ν μ) (γ t)) := rfl

/-- Local data for `Transport.isTransport_of_local` from a local branch `L` of `log(w-1)` (up to a
constant) and a solution `F = e^{μL/2} K` of the Legendre equation near `γ(t₀)`. -/
theorem Transport.local_branch (ν μ : ℂ) {γ : ℝ → ℂ} (hγ : Differentiable ℝ γ) {ℓ : ℝ → ℂ}
    (hℓ : ContinuousOn ℓ (Icc 0 1)) (hexp : ∀ t ∈ Icc (0:ℝ) 1, exp (ℓ t) = γ t - 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1) {L F : ℂ → ℂ} {U : Set ℂ} {κ : ℂ} (hU : IsOpen U)
    (hw₀ : γ t₀ ∈ U) (hLd : ∀ w ∈ U, HasDerivAt L (1/(w-1)) w)
    (hLexp : ∀ w ∈ U, exp (L w) = κ * (w - 1)) (hκ : κ ≠ 0)
    (hFeq : ∀ w, F w = exp (μ/2*L w) * Transport.regularFactor ν μ w)
    (hKd : ∀ w ∈ U, DifferentiableAt ℂ (Transport.regularFactor ν μ) w) (hFa : AnalyticOnNhd ℂ F U)
    (hode : ∀ w ∈ U, (1-w^2)*iteratedDeriv 2 F w-2*w*deriv F w+(ν*(ν+1)-μ^2/(1-w^2))*F w=0)
    (hne : ∀ w ∈ U, 1 - w^2 ≠ 0) :
    ∃ f f1 : ℂ → ℂ, ∃ f2 : ℂ, HasDerivAt f (f1 (γ t₀)) (γ t₀) ∧
      HasDerivAt f1 f2 (γ t₀) ∧ 1 - γ t₀ ^ 2 ≠ 0 ∧
      (1 - γ t₀ ^ 2) * f2 - 2 * γ t₀ * f1 (γ t₀) + (ν*(ν+1) - μ^2/(1 - γ t₀ ^ 2)) * f (γ t₀) = 0 ∧
      ∀ᶠ t in 𝓝[Icc 0 1] t₀, Transport.transportedValue ν μ γ ℓ t = f (γ t) ∧
          Transport.transportedDeriv ν μ γ ℓ t = f1 (γ t) := by
  set w₀ := γ t₀
  have hne1 : ∀ w ∈ U, w - 1 ≠ 0 := fun w hw h => hne w hw (by
    rw [show w = 1 by linear_combination h]; ring)
  have hγU : ∀ᶠ t in 𝓝 t₀, γ t ∈ U := (hγ t₀).continuousAt.preimage_mem_nhds (hU.mem_nhds hw₀)
  set d : ℝ → ℂ := fun t => ℓ t - L (γ t)
  have hdc : ContinuousWithinAt d (Icc 0 1) t₀ :=
    (hℓ t₀ ht₀).sub (((hLd w₀ hw₀).differentiableAt.continuousAt.comp
      (hγ t₀).continuousAt).continuousWithinAt)
  have hdexp : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ U → exp (d t) = κ⁻¹ := by
    intro t ht hU'
    simp only [d]
    rw [exp_sub, hexp t ht, hLexp _ hU']
    field_simp [hne1 _ hU']
  have hd := Transport.eventually_eq_of_exp hdc (by
    filter_upwards [nhdsWithin_le_nhds hγU, self_mem_nhdsWithin] with t h1 h2
    rw [hdexp t h2 h1, hdexp t₀ ht₀ hw₀])
  set c := exp (μ/2*d t₀)
  have hF' : ∀ w ∈ U, deriv F w = exp (μ/2*L w) *
      (μ/2*Transport.regularFactor ν μ w/(w-1) + deriv (Transport.regularFactor ν μ) w) := by
    intro w hw
    have he : F = fun w => exp (μ/2*L w) * Transport.regularFactor ν μ w := funext hFeq
    rw [he]; exact (Transport.hasDerivAt_branch ν μ (hLd w hw) (hKd w hw)).deriv
  refine ⟨fun w => c * F w, fun w => c * deriv F w, c * iteratedDeriv 2 F w₀,
    ((hFa w₀ hw₀).differentiableAt.hasDerivAt).const_mul c, ?_, hne w₀ hw₀, ?_, ?_⟩
  · have h := ((hFa.deriv w₀ hw₀).differentiableAt.hasDerivAt).const_mul c
    rwa [iteratedDeriv_succ, iteratedDeriv_one]
  · linear_combination c * hode w₀ hw₀
  · filter_upwards [hd, nhdsWithin_le_nhds hγU] with t hdt hUt
    have hl : ℓ t = L (γ t) + d t₀ := by rw [← hdt]; simp only [d]; ring
    have hE : exp (μ/2*ℓ t) = c * exp (μ/2*L (γ t)) := by
      rw [hl, ← exp_add]; congr 1; ring
    refine ⟨?_, ?_⟩
    · simp only [Transport.transportedValue]; rw [hE, hFeq]; ring
    · simp only [Transport.transportedDeriv]; rw [hE, hF' _ hUt]; ring

/-- Transport of `P^{-μ}_ν` along a path that stays in `ℂ ∖ (-∞, 1]` or in the unit disk:
`u = e^{μℓ/2} K(γ)`, `ℓ` a continuous logarithm of `γ - 1`. -/
theorem Transport.isTransport_branch (ν μ : ℂ) {γ : ℝ → ℂ} (hγ : Differentiable ℝ γ) {ℓ : ℝ → ℂ}
    (hℓ : ContinuousOn ℓ (Icc 0 1)) (hexp : ∀ t ∈ Icc (0:ℝ) 1, exp (ℓ t) = γ t - 1)
    (hdom : ∀ t ∈ Icc (0:ℝ) 1, γ t - 1 ∈ slitPlane ∨ γ t ∈ Metric.ball (0:ℂ) 1) :
    IsLegendreTransport ν μ γ (Transport.transportedValue ν μ γ ℓ 0)
        (Transport.transportedDeriv ν μ γ ℓ 0) (Transport.transportedValue ν μ γ ℓ)
      (Transport.transportedDeriv ν μ γ ℓ) := by
  refine Transport.isTransport_of_local ν μ hγ fun t₀ ht₀ => ?_
  rcases hdom t₀ ht₀ with hs | hb
  · have hp : ∀ w : ℂ, w - 1 ∈ slitPlane → w + 1 ∈ slitPlane := fun w hw => by
      simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hw
    refine Transport.local_branch ν μ hγ hℓ hexp ht₀ (L := fun w => log (w-1))
        (F := associatedP ν (-μ))
      (U := {w | w-1 ∈ slitPlane}) (κ := 1) Complex.isOpen_setOf_sub_one_mem_slitPlane hs
      (fun w hw => Transport.hasDerivAt_log_sub_one hw)
      (fun w hw => by simp [exp_log (slitPlane_ne_zero hw)]) one_ne_zero
          (Transport.associatedP_eq ν μ)
      (fun w hw => (Transport.regularFactor_analyticAt ν μ (hp w hw)
        (mem_cutPlane_of_one_add (by simpa [add_comm] using hp w hw))).differentiableAt)
      (associatedP_analytic ν (-μ)) (fun w hw => by
        have := associatedP_ode ν (-μ) hw; rwa [neg_sq] at this) (fun w hw => ?_)
    have h1 := slitPlane_ne_zero (show w - 1 ∈ slitPlane from hw)
    have h2 := slitPlane_ne_zero (hp w hw)
    intro h; apply mul_ne_zero h1 h2; linear_combination -h
  · refine Transport.local_branch ν μ hγ hℓ hexp ht₀ (L := fun w => log (1-w))
        (F := ferrersPCont ν (-μ))
      (U := Metric.ball (0:ℂ) 1) (κ := -1) Metric.isOpen_ball hb
      (fun w hw => Transport.hasDerivAt_log_one_sub (mem_slitPlane_and_cutPlane_of_mem_ball hw).2.1)
      (fun w hw =>
          by rw [exp_log (slitPlane_ne_zero (mem_slitPlane_and_cutPlane_of_mem_ball hw).2.1)]; ring)
      (by norm_num) (Transport.ferrersPCont_eq ν μ)
      (fun w hw => (Transport.regularFactor_analyticAt ν μ
          (by simpa [add_comm] using (mem_slitPlane_and_cutPlane_of_mem_ball hw).1)
        (mem_slitPlane_and_cutPlane_of_mem_ball hw).2.2.1).differentiableAt)
      (ferrersPCont_analytic ν (-μ)) (fun w hw => by
        have := Transport.ferrersPCont_ode ν (-μ) hw; rwa [neg_sq] at this)
      (fun w hw => slitPlane_ne_zero (mem_slitPlane_and_cutPlane_of_mem_ball hw).2.2.2.1)

/-- Gluing two everywhere-differentiable functions that agree to first order at `a`. -/
theorem Transport.hasDerivAt_piecewise {f g f' g' : ℝ → ℂ} {a : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (ha : f a = g a) (ha' : f' a = g' a) (t : ℝ) :
    HasDerivAt (fun t => if t ≤ a then f t else g t) (if t ≤ a then f' t else g' t) t := by
  rcases lt_trichotomy t a with h | h | h
  · simp only [h.le, ↓reduceIte]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [le_of_lt (show x < a from hx)]
  · rw [h]
    simp only [le_refl, ↓reduceIte]
    have h1 : HasDerivWithinAt (fun x => if x ≤ a then f x else g x) (f' a) (Iic a) a :=
      (hf a).hasDerivWithinAt.congr (fun x hx => by simp [show x ≤ a from hx]) (by simp)
    have h2 : HasDerivWithinAt (fun x => if x ≤ a then f x else g x) (f' a) (Ici a) a := by
      rw [ha']
      refine (hg a).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [ha])
      rcases eq_or_lt_of_le (show a ≤ x from hx) with h | h
      · rw [← h]; simp [ha]
      · simp [not_le.mpr h]
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · simp only [not_le.mpr h, ↓reduceIte]
    refine (hg t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp [not_le.mpr (show a < x from hx)]

/-- Gluing two functions continuous on adjacent closed intervals. -/
theorem Transport.continuousOn_piecewise {f g : ℝ → ℂ} {p a q : ℝ} (hf : ContinuousOn f (Icc p a))
    (hg : ContinuousOn g (Icc a q)) (ha : f a = g a) :
    ContinuousOn (fun t => if t ≤ a then f t else g t) (Icc p q) := by
  have h1 : ContinuousOn (fun t => if t ≤ a then f t else g t) (Icc p a) :=
    hf.congr fun x hx => by simp [hx.2]
  have h2 : ContinuousOn (fun t => if t ≤ a then f t else g t) (Icc a q) := hg.congr fun x hx => by
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]; simp [ha]
    · simp [not_le.mpr h]
  refine (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).mono fun x hx => ?_
  rcases le_total x a with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

/-- `ℂ ∖ (-∞, 0]` is star-shaped about `1/2`. -/
theorem Transport.starConvex_mem {w : ℂ} (hw : w ∈ slitPlane) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) * w + r * (1/2) ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  rcases eq_or_lt_of_le hr1 with h | h
  · left; rw [h]; norm_num
  · by_cases hi : w.im = 0
    · left
      have : 0 < w.re := hw.resolve_right (not_not.mpr hi)
      simp; nlinarith
    · right; simp [hi]; exact fun h' => by linarith

/-- The smooth step maps `[0, 1]` into `[0, 1]`. -/
theorem Transport.smoothStep_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ legendreSmoothStep x ∧ legendreSmoothStep x ≤ 1 := by
  unfold legendreSmoothStep
  constructor
  · nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg (sq_nonneg (1-x)) (by linarith : (0:ℝ) ≤ 1+2*x)]

/-- Derivative of `t ↦ S(3t-c)`. -/
theorem Transport.hasDerivAt_smoothStep (c : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((legendreSmoothStep (3*t-c) : ℝ) : ℂ))
      (((6*(3*t-c)-6*(3*t-c)^2)*3 : ℝ) : ℂ) t := by
  have h : HasDerivAt (fun t : ℝ => legendreSmoothStep (3*t-c)) ((6*(3*t-c)-6*(3*t-c)^2)*3) t := by
    unfold legendreSmoothStep
    have h1 : HasDerivAt (fun t : ℝ => 3*t-c) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const c
    have := ((h1.pow 2).const_mul 3).sub ((h1.pow 3).const_mul 2)
    convert this using 1; push_cast; ring
  exact h.ofReal_comp

/-- The derivative `(6x-6x²)·3` of `t ↦ S(3t-c)`. -/
@[expose]
noncomputable def Transport.smoothStepDeriv (c t : ℝ) : ℂ := (((6*(3*t-c)-6*(3*t-c)^2)*3 : ℝ) : ℂ)

/-- The defining equation of `smoothStepDeriv`. -/
theorem Transport.smoothStepDeriv_def (c t : ℝ) :
    smoothStepDeriv c t = (((6*(3*t-c)-6*(3*t-c)^2)*3 : ℝ) : ℂ) := rfl

/-- The derivative of `legendreOneLoop`. -/
@[expose]
noncomputable def Transport.loopDeriv (z : ℂ) (s : ℤ) (t : ℝ) : ℂ :=
  if t ≤ 1/3 then Transport.smoothStepDeriv 0 t*(3/2-z) else if t ≤ 2/3 then
    1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1))*(2*π*I*s*Transport.smoothStepDeriv 1 t) else
        Transport.smoothStepDeriv 2 t*(z-3/2)

/-- The defining equation of `loopDeriv`. -/
theorem Transport.loopDeriv_def (z : ℂ) (s : ℤ) (t : ℝ) :
    loopDeriv z s t =
      if t ≤ 1/3 then Transport.smoothStepDeriv 0 t*(3/2-z) else if t ≤ 2/3 then
        1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1))*(2*π*I*s*Transport.smoothStepDeriv 1 t) else
            Transport.smoothStepDeriv 2 t*(z-3/2) := rfl

/-- `e^{2πis S(1)} = 1`. -/
theorem Transport.exp_two_pi_smoothStep (s : ℤ) : exp
    (2*π*I*s*((legendreSmoothStep (3*(2/3:ℝ)-1) : ℝ) : ℂ)) = 1 := by
  rw [show legendreSmoothStep (3*(2/3:ℝ)-1) = 1 by unfold legendreSmoothStep; norm_num]
  rw [show 2*π*I*(s:ℂ)*((1:ℝ):ℂ) = (s:ℂ)*(2*π*I) by push_cast; ring]
  exact exp_int_mul_two_pi_mul_I s

/-- `legendreOneLoop` is differentiable, with derivative `Transport.loopDeriv`. -/
theorem Transport.hasDerivAt_loop (z : ℂ) (s : ℤ) (t : ℝ) :
    HasDerivAt (legendreOneLoop z s) (Transport.loopDeriv z s t) t := by
  have hA : ∀ t, HasDerivAt (fun t : ℝ => z+legendreSmoothStep (3*t)*(3/2-z))
      (Transport.smoothStepDeriv 0 t*(3/2-z)) t := by
    intro t
    have := ((Transport.hasDerivAt_smoothStep 0 t).mul_const (3/2-z)).const_add z
    simpa [Transport.smoothStepDeriv] using this
  have hB : ∀ t, HasDerivAt (fun t : ℝ => 1+1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1)))
      (1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1))*(2*π*I*s*Transport.smoothStepDeriv 1 t)) t := by
    intro t
    have := ((((Transport.hasDerivAt_smoothStep 1 t).const_mul (2*π*I*s)).cexp).const_mul
        (1/2)).const_add 1
    convert this using 1
    simp only [Transport.smoothStepDeriv]; ring
  have hC : ∀ t, HasDerivAt (fun t : ℝ => 3/2+legendreSmoothStep (3*t-2)*(z-3/2))
      (Transport.smoothStepDeriv 2 t*(z-3/2)) t := by
    intro t
    have := ((Transport.hasDerivAt_smoothStep 2 t).mul_const (z-3/2)).const_add (3/2)
    simpa [Transport.smoothStepDeriv] using this
  have hBC := Transport.hasDerivAt_piecewise (a := 2/3) hB hC (by
      rw [Transport.exp_two_pi_smoothStep]; unfold legendreSmoothStep; norm_num)
    (by unfold Transport.smoothStepDeriv; norm_num)
  have h := Transport.hasDerivAt_piecewise (a := 1/3) hA hBC (by
      unfold legendreSmoothStep; norm_num) (by unfold Transport.smoothStepDeriv; norm_num) t
  exact h

/-- The derivative of `legendreOneLoop` is continuous. -/
theorem Transport.continuous_loopDeriv (z : ℂ) (s : ℤ) : Continuous (Transport.loopDeriv z s) := by
  have hS : ∀ c, Continuous (Transport.smoothStepDeriv c) := fun c => by
      unfold Transport.smoothStepDeriv; fun_prop
  have hS' : Continuous fun t : ℝ => ((legendreSmoothStep (3*t-1) : ℝ) : ℂ) := by
    unfold legendreSmoothStep; fun_prop
  unfold Transport.loopDeriv
  refine Continuous.if_le ((hS 0).mul continuous_const)
    (Continuous.if_le (by fun_prop) ((hS 2).mul continuous_const) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro x hx; rw [hx]; unfold Transport.smoothStepDeriv; norm_num
  · intro x hx; rw [hx]; unfold Transport.smoothStepDeriv; norm_num

/-- `legendreOneLoop` is `C¹`. -/
theorem Transport.contDiff_loop (z : ℂ) (s : ℤ) : ContDiff ℝ 1 (legendreOneLoop z s) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (Transport.hasDerivAt_loop z s t).differentiableAt, ?_⟩
  have : deriv (legendreOneLoop z s) = Transport.loopDeriv z s :=
    funext fun t => (Transport.hasDerivAt_loop z s t).deriv
  rw [this]; exact Transport.continuous_loopDeriv z s

/-- A continuous logarithm of `γ - 1` along `legendreOneLoop`. -/
@[expose]
noncomputable def Transport.loopLog (z : ℂ) (s : ℤ) (t : ℝ) : ℂ :=
  if t ≤ 1/3 then log (z+legendreSmoothStep (3*t)*(3/2-z)-1) else if t ≤ 2/3 then
    log (1/2)+2*π*I*s*legendreSmoothStep (3*t-1) else
        log (3/2+legendreSmoothStep (3*t-2)*(z-3/2)-1)+2*π*I*s

/-- The defining equation of `loopLog`. -/
theorem Transport.loopLog_def (z : ℂ) (s : ℤ) (t : ℝ) :
    loopLog z s t =
      if t ≤ 1/3 then log (z+legendreSmoothStep (3*t)*(3/2-z)-1) else if t ≤ 2/3 then
        log (1/2)+2*π*I*s*legendreSmoothStep (3*t-1) else
            log (3/2+legendreSmoothStep (3*t-2)*(z-3/2)-1)+2*π*I*s := rfl

/-- The first leg of `legendreOneLoop` stays in `ℂ ∖ (-∞, 1]`. -/
theorem Transport.mem_first {z : ℂ} (hz : z-1 ∈ slitPlane) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/3)) :
    z+legendreSmoothStep (3*t)*(3/2-z)-1 ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := Transport.smoothStep_mem (x := 3*t) (by linarith [ht.1]) (by linarith [ht.2])
  have := Transport.starConvex_mem hz h0 h1
  convert this using 1; ring

/-- The last leg of `legendreOneLoop` stays in `ℂ ∖ (-∞, 1]`. -/
theorem Transport.mem_last {z : ℂ} (hz : z-1 ∈ slitPlane) {t : ℝ} (ht : t ∈ Icc (2/3:ℝ) 1) :
    3/2+legendreSmoothStep (3*t-2)*(z-3/2)-1 ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := Transport.smoothStep_mem (x := 3*t-2) (by linarith [ht.1]) (by linarith [ht.2])
  have := Transport.starConvex_mem hz (r := 1 - legendreSmoothStep (3*t-2))
      (by linarith) (by linarith)
  convert this using 1; push_cast; ring

/-- `e^{ℓ(t)} = γ(t) - 1` along `legendreOneLoop`. -/
theorem Transport.exp_loopLog {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    exp (Transport.loopLog z s t) = legendreOneLoop z s t - 1 := by
  unfold Transport.loopLog legendreOneLoop
  split_ifs with h1 h2
  · exact exp_log (slitPlane_ne_zero (Transport.mem_first hz ⟨ht.1, h1⟩))
  · rw [exp_add, exp_log (by norm_num)]; ring
  · rw [exp_add, exp_log (slitPlane_ne_zero (Transport.mem_last hz ⟨by linarith, ht.2⟩)),
      show 2*π*I*(s:ℂ) = (s:ℂ)*(2*π*I) by ring, exp_int_mul_two_pi_mul_I, mul_one]

/-- `Transport.loopLog` is continuous on `[0, 1]`. -/
theorem Transport.continuousOn_loopLog {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) :
    ContinuousOn (Transport.loopLog z s) (Icc 0 1) := by
  have hS : ∀ c : ℝ, Continuous fun t : ℝ => ((legendreSmoothStep (3*t-c) : ℝ) : ℂ) := fun c => by
    unfold legendreSmoothStep; fun_prop
  have hS0 : Continuous fun t : ℝ => ((legendreSmoothStep (3*t) : ℝ) : ℂ) := by
    unfold legendreSmoothStep; fun_prop
  unfold Transport.loopLog
  refine Transport.continuousOn_piecewise (p := 0) (a := 1/3) (q := 1) ?_ ?_ ?_
  · intro t ht
    have hc : Continuous (fun t : ℝ => z+(legendreSmoothStep (3*t):ℂ)*(3/2-z)-1) :=
      (continuous_const.add (hS0.mul continuous_const)).sub continuous_const
    exact (hc.continuousAt.clog (Transport.mem_first hz ht)).continuousWithinAt
  · refine Transport.continuousOn_piecewise (p := 1/3) (a := 2/3) (q := 1)
      (continuous_const.add (continuous_const.mul (hS 1))).continuousOn ?_ ?_
    · intro t ht
      have hc : Continuous (fun t : ℝ => 3/2+(legendreSmoothStep (3*t-2):ℂ)*(z-3/2)-1) :=
        (continuous_const.add ((hS 2).mul continuous_const)).sub continuous_const
      exact ((hc.continuousAt.clog (Transport.mem_last hz ht)).add
        continuousAt_const).continuousWithinAt
    · unfold legendreSmoothStep; norm_num
  · simp only [show (1/3:ℝ) ≤ 2/3 by norm_num, ↓reduceIte]
    unfold legendreSmoothStep; norm_num

/-- Each point of `legendreOneLoop` lies in `ℂ ∖ (-∞, 1]` or in the unit disk. -/
theorem Transport.loop_domain {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    legendreOneLoop z s t - 1 ∈ slitPlane ∨ legendreOneLoop z s t ∈ Metric.ball (0:ℂ) 1 := by
  unfold legendreOneLoop
  split_ifs with h1 h2
  · exact Or.inl (Transport.mem_first hz ⟨ht.1, h1⟩)
  · set w : ℂ := 1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1))
    have hw : 1 + w - 1 = w := by ring
    rw [hw]
    by_cases hm : w ∈ slitPlane
    · exact Or.inl hm
    · right
      have hn : ‖w‖ = 1/2 := by
        simp only [w, norm_mul, norm_exp]
        simp
      rw [mem_slitPlane_iff] at hm
      push Not at hm
      have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hm.2])
      have habs : |w.re| = 1/2 := by rw [← hn, hw', norm_real, Real.norm_eq_abs]; simp
      have hre : w.re = -1/2 := by
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 1/2) |>.mp habs with h | h
        · linarith [hm.1]
        · linarith
      rw [hw', hre]
      simp only [Metric.mem_ball, dist_zero_right]
      rw [show (1:ℂ) + (((-1/2:ℝ)):ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring, norm_real]
      norm_num
  · exact Or.inl (Transport.mem_last hz ⟨by linarith, ht.2⟩)

/-- associatedP one continuation. The transport is `e^{μℓ(t)/2} K(γ(t))`, `ℓ` a continuous
logarithm of `γ - 1` along the loop (`Transport.isTransport_branch`), so `ℓ(1) = log(z-1) + 2πis`.
-/
@[dlmf 14.24.E3]
theorem associatedP_one_continuation (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) :
    legendreOneContinued (associatedP ν (-μ)) ν μ z s=exp (s*μ*π*I)*associatedP ν (-μ) z := by
  have hγd : Differentiable ℝ (legendreOneLoop z s) := fun t =>
      (Transport.hasDerivAt_loop z s t).differentiableAt
  have huv := Transport.isTransport_branch ν μ hγd (Transport.continuousOn_loopLog hz s)
    (fun t ht => Transport.exp_loopLog hz s ht) (fun t ht => Transport.loop_domain hz s ht)
  have hreg : ∀ t ∈ Icc (0:ℝ) 1, legendreOneLoop z s t ≠ 1 ∧ legendreOneLoop z s t ≠ -1 := by
    intro t ht
    rcases Transport.loop_domain hz s ht with h | h
    · refine ⟨fun h1 => slitPlane_ne_zero h (by rw [h1]; ring), fun h1 => ?_⟩
      rw [h1] at h; norm_num [mem_slitPlane_iff] at h
    · have hn : ‖legendreOneLoop z s t‖ < 1 := by simpa using h
      refine ⟨fun h1 => by rw [h1] at hn; simp at hn, fun h1 => by rw [h1] at hn; simp at hn⟩
  have key := legendreTransport_unique ν μ _ _ (legendreOneLoop z s)
      (Transport.contDiff_loop z s) hreg huv
  have hγ0 : legendreOneLoop z s 0 = z := by
    simp only [legendreOneLoop]; unfold legendreSmoothStep; norm_num
  have hγ1 : legendreOneLoop z s 1 = z := by
    simp only [legendreOneLoop]; unfold legendreSmoothStep; norm_num
  have hℓ0 : Transport.loopLog z s 0 = log (z-1) := by
    simp only [Transport.loopLog]; unfold legendreSmoothStep; norm_num
  have hℓ1 : Transport.loopLog z s 1 = log (z-1) + 2*π*I*s := by
    simp only [Transport.loopLog]; unfold legendreSmoothStep; norm_num
  have hp : z + 1 ∈ slitPlane := by simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hz
  have hKd : DifferentiableAt ℂ (Transport.regularFactor ν μ) z :=
      (Transport.regularFactor_analyticAt ν μ hp
    (mem_cutPlane_of_one_add (by simpa [add_comm] using hp))).differentiableAt
  have hu0 : Transport.transportedValue ν μ (legendreOneLoop z s) (Transport.loopLog z s) 0 =
      associatedP ν (-μ) z := by
    rw [Transport.transportedValue, hγ0, hℓ0, Transport.associatedP_eq]
  have hv0 : Transport.transportedDeriv ν μ (legendreOneLoop z s) (Transport.loopLog z s) 0 =
      deriv (associatedP ν (-μ)) z := by
    have he : associatedP ν (-μ) = fun w => exp (μ/2*log (w-1)) * Transport.regularFactor ν μ w :=
      funext (Transport.associatedP_eq ν μ)
    rw [he, (Transport.hasDerivAt_branch ν μ (Transport.hasDerivAt_log_sub_one hz) hKd).deriv,
        Transport.transportedDeriv,
      hγ0, hℓ0]
  rw [hu0, hv0] at key
  unfold legendreOneContinued
  rw [key, Transport.transportedValue, hγ1, hℓ1, Transport.associatedP_eq, ← mul_assoc, ← exp_add]
  congr 2; ring

end DLMF.Legendre
end
