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

/-!
# The Joukowski map and moving-point transport

The Joukowski map, the moving point for the explicit transport, and the transport of `𝑸^μ_ν`
around the confocal ellipse (DLMF 14.24.2).

## Main definitions

* `EllipseTransport.movingPoint`, `EllipseTransport.transport`: the moving point
  `w(t) = ζ e^{-sπit}` and the explicit transport of `𝑸^μ_ν` along the ellipse path.
* `legendreSmoothStep`, `legendreOneLoop`: a smooth joining parameter and the loop from `z` to
  `3/2`, around `1` `s` times, and back.
* `legendreOneContinued`: the value obtained by continuing a solution along that loop.

## Main results

* `EllipseTransport.joukowski_mem`, `EllipseTransport.zeta_joukowski`, `EllipseTransport.path_eq`:
  the ellipse path is the Joukowski image `J(w(t))`.
* `EllipseTransport.transport_deriv`, `EllipseTransport.transport_zero`: the explicit transport
  solves the Legendre system with the right initial data.
* `olverQ_ellipse_continuation`: DLMF 14.24.2.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat ComplexConjugate

namespace DLMF.Legendre

/-! ### Helpers for DLMF 14.24.2: the explicit transport of `𝑸^μ_ν` along the ellipse -/

/-- The Joukowski map `J(w) = (w + w⁻¹)/2` sends `{|w| < 1} ∖ (-∞, 0]` into `ℂ ∖ (-∞, 1]`. -/
theorem EllipseTransport.joukowski_mem {w : ℂ} (hw1 : ‖w‖ < 1) (hw : w ∈ slitPlane) :
    (w + w⁻¹)/2 - 1 ∈ slitPlane := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hn : 0 < normSq w := normSq_pos.mpr hw0
  have hn1 : normSq w < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  rw [mem_slitPlane_iff]
  by_cases hb : w.im = 0
  · left
    have ha : 0 < w.re := by
      rcases mem_slitPlane_iff.mp hw with h | h
      · exact h
      · exact absurd hb h
    have hnq : normSq w = w.re^2 := by rw [normSq_apply, hb]; ring
    simp only [sub_re, div_re, add_re, inv_re, one_re, hnq]
    norm_num
    have : w.re < 1 := by nlinarith
    have e : (w.re + w.re / w.re ^ 2) * 2 / 4 - 1 = (w.re - 1)^2/(2*w.re) := by field_simp; ring
    have := div_pos (pow_pos (show (0:ℝ) < 1 - w.re by linarith) 2) (by linarith : (0:ℝ) < 2*w.re)
    rw [show (1 - w.re)^2 = (w.re - 1)^2 by ring] at this
    linarith
  · right
    simp only [sub_im, div_im, add_im, inv_im, one_im]
    norm_num
    intro h
    have : w.im * (1 - 1/normSq w) = 0 := by
      field_simp; field_simp at h; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hb h1
    · have : 1/normSq w = 1 := by linarith
      rw [div_eq_one_iff_eq hn.ne'] at this; linarith

/-- `ζ(J(w)) = w` for `|w| < 1`, `w ∉ (-∞, 0]`. -/
theorem EllipseTransport.zeta_joukowski {w : ℂ} (hw1 : ‖w‖ < 1) (hw : w ∈ slitPlane) :
    ExteriorIntegral.invJoukowski ((w + w⁻¹)/2) = w := by
  have hm := EllipseTransport.joukowski_mem hw1 hw
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have h := ExteriorIntegral.invJoukowski_mul hm
  set y := ExteriorIntegral.invJoukowski ((w + w⁻¹)/2)
  have hy : (y - w) * (y - w⁻¹) = 0 := by
    have : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    linear_combination -h + this
  rcases mul_eq_zero.mp hy with h1 | h1
  · linear_combination h1
  · exfalso
    have hy1 : ‖y‖ < 1 := ExteriorIntegral.norm_invJoukowski_lt_one hm
    rw [show y = w⁻¹ by linear_combination h1, norm_inv] at hy1
    have := (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw1
    linarith

/-- The moving point `w(t) = ζ e^{-sπit}` of DLMF 14.24.2. -/
@[expose]
noncomputable def EllipseTransport.movingPoint (ζ : ℂ) (s : ℤ) (t : ℝ) : ℂ := ζ * exp (-(s:ℂ)*π*I*t)

/-- The defining equation of `movingPoint`. -/
theorem EllipseTransport.movingPoint_def (ζ : ℂ) (s : ℤ) (t : ℝ) :
    movingPoint ζ s t = ζ * exp (-(s:ℂ)*π*I*t) := rfl

/-- The ellipse path is `J(w(t))`. -/
theorem EllipseTransport.path_eq {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) (t : ℝ) :
    legendreEllipsePath z s t =
        (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t +
            (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t)⁻¹)/2 := by
  have h0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have hq : z + exp ((log (z-1) + log (z+1))/2) = (ExteriorIntegral.invJoukowski z)⁻¹ := by
    have := ExteriorIntegral.invJoukowski_mul hz
    have h2 : z + exp ((log (z-1) + log (z+1))/2) = 2*z - ExteriorIntegral.invJoukowski z := by
      simp only [ExteriorIntegral.invJoukowski, ExteriorIntegral.sqrtSqSubOne]; ring
    rw [h2]; exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
  simp only [legendreEllipsePath, EllipseTransport.movingPoint]
  rw [hq, mul_inv, inv_inv, ← exp_neg, show -(-(s:ℂ)*π*I*t) = (s:ℂ)*π*I*t by ring,
    show -(s:ℂ)*π*I*t = -(s:ℂ)*π*I*t from rfl]
  ring

/-- `|w(t)| = |ζ|`. -/
theorem EllipseTransport.norm_movingPoint (ζ : ℂ) (s : ℤ) (t : ℝ) : ‖EllipseTransport.movingPoint ζ
    s t‖ = ‖ζ‖ := by
  rw [EllipseTransport.movingPoint, norm_mul, norm_exp]
  simp

/-- The derivative of `w(t)`. -/
theorem EllipseTransport.hasDerivAt_movingPoint (ζ : ℂ) (s : ℤ) (t : ℝ) :
    HasDerivAt (EllipseTransport.movingPoint ζ s)
        (-(s:ℂ)*π*I * EllipseTransport.movingPoint ζ s t) t := by
  have h := ((hasDerivAt_id (t:ℂ)).const_mul (-(s:ℂ)*π*I)).cexp.const_mul ζ
  have h2 := h.comp_ofReal
  simp only [EllipseTransport.movingPoint]
  convert h2 using 1
  · ext t; simp only [EllipseTransport.movingPoint, id]
  · simp only [id]; ring_nf

/-- The explicit transport of `𝑸^μ_ν` along the ellipse path:
`u(t) = √π (1-w²)^μ ζ^{ν+1} e^{-(ν+1)sπit} 𝐅(μ+1/2, ν+μ+1; ν+3/2; w²)`, `w = ζ e^{-sπit}`. -/
@[expose]
noncomputable def EllipseTransport.transport (ν μ ζ : ℂ) (s : ℤ) (t : ℝ) : ℂ :=
  Real.sqrt π * (1 - EllipseTransport.movingPoint ζ s t ^ 2)^μ *
      (ζ^(ν+1) * exp (-(ν+1)*((s:ℂ)*π*I*t))) *
    regularizedGaussHypergeometric (μ+1/2) (ν+μ+1) (ν+3/2) (EllipseTransport.movingPoint ζ s t ^ 2)

/-- The defining equation of `transport`. -/
theorem EllipseTransport.transport_def (ν μ ζ : ℂ) (s : ℤ) (t : ℝ) :
    transport ν μ ζ s t =
      Real.sqrt π * (1 - EllipseTransport.movingPoint ζ s t ^ 2)^μ *
          (ζ^(ν+1) * exp (-(ν+1)*((s:ℂ)*π*I*t))) *
        regularizedGaussHypergeometric (μ+1/2) (ν+μ+1) (ν+3/2)
          (EllipseTransport.movingPoint ζ s t ^ 2) :=
  rfl

/-- Locally along the path, the transport is a constant multiple of `𝑸^μ_ν(σ z)`, `σ = ±1`. -/
theorem EllipseTransport.transport_local (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) {σ : ℂ}
    (hσ : σ = 1 ∨ σ = -1) {t₀ : ℝ}
        (ht₀ : σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s
        t₀ ∈ slitPlane) :
    ∀ᶠ t in 𝓝 t₀, (σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s
        t ∈ slitPlane) ∧
      EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s t =
      exp ((ν+1)*(log (ExteriorIntegral.invJoukowski z) -
          (log (σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t₀) +
              (s:ℂ)*π*I*t₀))) *
        olverQ ν μ (σ * ((EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t +
            (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t)⁻¹)/2)) := by
  set ζ := ExteriorIntegral.invJoukowski z with hζ
  have hζ0 : ζ ≠ 0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have hζ1 : ‖ζ‖ < 1 := ExteriorIntegral.norm_invJoukowski_lt_one hz
  set w := EllipseTransport.movingPoint ζ s with hw
  have hσ2 : σ^2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ2
  have hwc : Continuous w := by
    rw [hw]; unfold EllipseTransport.movingPoint; fun_prop
  have hU : ∀ᶠ t in 𝓝 t₀, σ * w t ∈ slitPlane :=
    ((continuous_const.mul hwc).continuousAt (x := t₀)).preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds ht₀)
  obtain ⟨l, r, hlr, hsub⟩ := hU.exists_Ioo_subset
  set h : ℝ → ℂ := fun t => log (σ * w t) + (s:ℂ)*π*I*t with hh
  have hdh : ∀ t ∈ Ioo l r, HasDerivAt h 0 t := by
    intro t ht
    have hm : σ * w t ∈ slitPlane := hsub ht
    have h1 := ((EllipseTransport.hasDerivAt_movingPoint ζ s t).const_mul σ).clog_real hm
    have h2 : HasDerivAt (fun t : ℝ => (s:ℂ)*π*I*t) ((s:ℂ)*π*I) t := by
      have := ((hasDerivAt_id (t:ℂ)).const_mul ((s:ℂ)*π*I)).comp_ofReal
      simpa using this
    convert h1.add h2 using 1
    have hw0 : w t ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hm; exact slitPlane_ne_zero hm rfl
    have hinv : EllipseTransport.movingPoint ζ s t * (EllipseTransport.movingPoint ζ s t)⁻¹ = 1 :=
        mul_inv_cancel₀ hw0
    field_simp
    linear_combination ((s:ℂ)*π*I) * hinv
  have hconst : ∀ t ∈ Ioo l r, h t = h t₀ := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hdh x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hdh x hx).deriv) ht hlr
  filter_upwards [isOpen_Ioo.mem_nhds hlr] with t ht
  have hm : σ * w t ∈ slitPlane := hsub ht
  refine ⟨hm, ?_⟩
  have hn : ‖σ * w t‖ < 1 := by
    rw [norm_mul, show ‖σ‖ = 1 by rcases hσ with h | h <;> rw [h] <;> simp, one_mul, hw,
      EllipseTransport.norm_movingPoint]; exact hζ1
  have hJ := EllipseTransport.joukowski_mem hn hm
  have hσJ : σ * ((w t + (w t)⁻¹)/2) = (σ * w t + (σ * w t)⁻¹)/2 := by
    rcases hσ with h | h
    · rw [h]; simp
    · rw [h]; simp; ring
  rw [hσJ, OlverQZetaForm.olverQ_eq_rhs ν μ hJ, EllipseTransport.zeta_joukowski hn hm,
      OlverQZetaForm.rhs, EllipseTransport.transport]
  have hw0 : σ * w t ≠ 0 := slitPlane_ne_zero hm
  have hsq : (σ * w t)^2 = w t ^ 2 := by rw [mul_pow, hσ2, one_mul]
  have hht := hconst t ht
  simp only [hh] at hht
  have hp : (σ * w t)^(ν+1) = exp ((ν+1)*(log (σ * w t₀) + (s:ℂ)*π*I*t₀ - (s:ℂ)*π*I*t)) := by
    rw [cpow_def_of_ne_zero hw0, ← hht]; congr 1; ring
  have hz' : ζ^(ν+1) = exp ((ν+1) * log ζ) := by rw [cpow_def_of_ne_zero hζ0]; ring_nf
  rw [hsq, hp, hz']
  have e : exp ((ν+1) * log ζ) * exp (-(ν+1)*((s:ℂ)*π*I*t)) =
      exp ((ν+1)*(log ζ - (log (σ * w t₀) + (s:ℂ)*π*I*t₀))) *
        exp ((ν+1)*(log (σ * w t₀) + (s:ℂ)*π*I*t₀ - (s:ℂ)*π*I*t)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [e]; ring

/-- The derivative of the ellipse path, `γ'(t) = -sπi (w - w⁻¹)/2`. -/
@[expose]
noncomputable def EllipseTransport.pathDeriv (ζ : ℂ) (s : ℤ) (t : ℝ) : ℂ :=
  -(s:ℂ)*π*I * (EllipseTransport.movingPoint ζ s t - (EllipseTransport.movingPoint ζ s t)⁻¹)/2

/-- The defining equation of `pathDeriv`. -/
theorem EllipseTransport.pathDeriv_def (ζ : ℂ) (s : ℤ) (t : ℝ) :
    pathDeriv ζ s t =
      -(s:ℂ)*π*I * (EllipseTransport.movingPoint ζ s t - (EllipseTransport.movingPoint ζ s t)⁻¹)/2
        :=
  rfl

/-- `w(t) ≠ 0`. -/
theorem EllipseTransport.movingPoint_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (s : ℤ) (t : ℝ) :
    EllipseTransport.movingPoint ζ s t ≠ 0 :=
  mul_ne_zero hζ (exp_ne_zero _)

/-- The ellipse path has derivative `EllipseTransport.pathDeriv`. -/
theorem EllipseTransport.hasDerivAt_path {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) (t : ℝ) :
    HasDerivAt (legendreEllipsePath z s)
        (EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s t) t := by
  have h0 := EllipseTransport.movingPoint_ne_zero (ExteriorIntegral.invJoukowski_ne_zero hz) s t
  have hw := EllipseTransport.hasDerivAt_movingPoint (ExteriorIntegral.invJoukowski z) s t
  have h := (hw.add (hw.inv h0)).div_const 2
  have he : legendreEllipsePath z s = fun t =>
      (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t +
          (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t)⁻¹)/2 :=
    funext fun t => EllipseTransport.path_eq hz s t
  rw [he]
  convert h using 1
  simp only [EllipseTransport.pathDeriv]
  field_simp
  ring

/-- `γ'(t) ≠ 0` for `s ≠ 0`. -/
theorem EllipseTransport.pathDeriv_ne_zero {z : ℂ} (hz : z-1 ∈ slitPlane) {s : ℤ}
    (hs : s ≠ 0) (t : ℝ) :
    EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s t ≠ 0 := by
  have h0 := EllipseTransport.movingPoint_ne_zero (ExteriorIntegral.invJoukowski_ne_zero hz) s t
  have hn : ‖EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t‖ < 1 := by
    rw [EllipseTransport.norm_movingPoint]; exact ExteriorIntegral.norm_invJoukowski_lt_one hz
  simp only [EllipseTransport.pathDeriv]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hs))
    (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero) ?_) two_ne_zero
  intro h
  have h1 : EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t ^ 2 = 1 := by
    field_simp at h; linear_combination h
  have := congrArg norm h1
  rw [norm_pow, norm_one] at this
  nlinarith [norm_nonneg (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t)]

/-- A nonzero point outside `ℂ ∖ (-∞, 0]` has its negative inside. -/
theorem EllipseTransport.neg_mem_slitPlane {w : ℂ} (hw0 : w ≠ 0) (hw : w ∉ slitPlane) : -w ∈
    slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  push Not at hw
  left
  have : w.re ≠ 0 := fun h => hw0 (Complex.ext (by simp [h]) (by simp [hw.2]))
  simp only [neg_re]
  exact neg_pos.mpr (lt_of_le_of_ne hw.1 this)

/-- Local data at each point of the path: `u = c 𝑸(σ γ)` near `t₀`. -/
theorem EllipseTransport.transport_local' (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane)
    (s : ℤ) (t₀ : ℝ) :
    ∃ c σ : ℂ, σ^2 = 1 ∧ ∀ᶠ t in 𝓝 t₀, σ * legendreEllipsePath z s t - 1 ∈ slitPlane ∧
      EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s t = c *
          olverQ ν μ (σ * legendreEllipsePath z s t) := by
  have h0 := EllipseTransport.movingPoint_ne_zero (ExteriorIntegral.invJoukowski_ne_zero hz) s t₀
  have key : ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → σ *
      EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t₀ ∈ slitPlane →
      ∃ c σ : ℂ, σ^2 = 1 ∧ ∀ᶠ t in 𝓝 t₀, σ * legendreEllipsePath z s t - 1 ∈ slitPlane ∧
      EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s t = c *
          olverQ ν μ (σ * legendreEllipsePath z s t) := by
    intro σ hσ hm
    refine ⟨exp ((ν+1)*(log (ExteriorIntegral.invJoukowski z) -
        (log (σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t₀) +
      (s:ℂ)*π*I*t₀))), σ, by rcases hσ with h | h <;> rw [h] <;> norm_num, ?_⟩
    filter_upwards [EllipseTransport.transport_local ν μ hz s hσ hm] with t ⟨hmt, he⟩
    have hn : ‖σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t‖ < 1 := by
      rw [norm_mul, show ‖σ‖ = 1 by rcases hσ with h | h <;> rw [h] <;> simp, one_mul,
        EllipseTransport.norm_movingPoint]; exact ExteriorIntegral.norm_invJoukowski_lt_one hz
    have hσJ : σ * ((EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t +
        (EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t)⁻¹)/2) =
        (σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t +
            (σ * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t)⁻¹)/2 := by
      rcases hσ with h | h
      · rw [h]; simp
      · rw [h]; simp; ring
    rw [EllipseTransport.path_eq hz s t]
    refine ⟨?_, he⟩
    rw [hσJ]; exact EllipseTransport.joukowski_mem hn hmt
  by_cases hm : EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t₀ ∈ slitPlane
  · exact key 1 (Or.inl rfl) (by rwa [one_mul])
  · exact key (-1) (Or.inr rfl)
        (by rw [neg_one_mul]; exact EllipseTransport.neg_mem_slitPlane h0 hm)

/-- The transport `u` satisfies the first-order Legendre system along the ellipse path, with
`v = u'/γ'`. -/
theorem EllipseTransport.transport_deriv (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) {s : ℤ}
    (hs : s ≠ 0) (t₀ : ℝ) :
    HasDerivAt (EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s)
      (deriv (legendreEllipsePath z s) t₀ *
          (deriv (EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s) t₀ /
        EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s t₀)) t₀ ∧
    HasDerivAt (fun t =>
        deriv (EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s) t /
        EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s t)
      (deriv (legendreEllipsePath z s) t₀ * (2 * legendreEllipsePath z s t₀ *
        (deriv (EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s) t₀ /
            EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s t₀) -
        (ν*(ν+1) - μ^2/(1 - (legendreEllipsePath z s t₀)^2)) *
            EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s t₀) /
        (1 - (legendreEllipsePath z s t₀)^2)) t₀ := by
  obtain ⟨c, σ, hσ2, hev⟩ := EllipseTransport.transport_local' ν μ hz s t₀
  set γ := legendreEllipsePath z s with hγdef
  set u := EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s with hudef
  set gd := EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s with hgd
  set Q := olverQ ν μ with hQdef
  have hγ : ∀ t, HasDerivAt γ (gd t) t := EllipseTransport.hasDerivAt_path hz s
  have hdγ : ∀ t, deriv γ t = gd t := fun t => (hγ t).deriv
  have hgd0 : ∀ t, gd t ≠ 0 := EllipseTransport.pathDeriv_ne_zero hz hs
  have hf : ∀ t, σ * γ t - 1 ∈ slitPlane →
      HasDerivAt (fun t => c * Q (σ * γ t)) (c * (deriv Q (σ * γ t) * (σ * gd t))) t := by
    intro t ht
    have hQ : HasDerivAt Q (deriv Q (σ * γ t)) (σ * γ t) :=
      (olverQ_analytic ν μ _ ht).differentiableAt.hasDerivAt
    exact (hQ.comp t ((hγ t).const_mul σ)).const_mul c
  have hloc : ∀ᶠ t in 𝓝 t₀, σ * γ t - 1 ∈ slitPlane ∧
      HasDerivAt u (c * (deriv Q (σ * γ t) * (σ * gd t))) t := by
    filter_upwards [hev.eventually_nhds] with t ht
    have hm := ht.self_of_nhds.1
    refine ⟨hm, (hf t hm).congr_of_eventuallyEq ?_⟩
    filter_upwards [ht] with y hy using hy.2
  have hV : ∀ᶠ t in 𝓝 t₀, deriv u t / gd t = c * σ * deriv Q (σ * γ t) := by
    filter_upwards [hloc] with t ⟨_, ht⟩
    rw [ht.deriv]; field_simp [hgd0 t]
  obtain ⟨hm0, hu0⟩ := hloc.self_of_nhds
  have hV0 := hV.self_of_nhds
  rw [hdγ, hV0]
  have hQ2 : HasDerivAt (deriv Q) (iteratedDeriv 2 Q (σ * γ t₀)) (σ * γ t₀) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (olverQ_analytic ν μ _ hm0).deriv.differentiableAt.hasDerivAt
  have hg := ((hQ2.comp t₀ ((hγ t₀).const_mul σ)).const_mul (c*σ))
  have hode := olverQ_ode ν μ hm0
  have hγ2 : (σ * γ t₀)^2 = γ t₀ ^ 2 := by rw [mul_pow, hσ2, one_mul]
  rw [hγ2] at hode
  have hev0 := hev.self_of_nhds
  refine ⟨?_, ?_⟩
  · convert hu0 using 1; ring
  · refine (hg.congr_of_eventuallyEq hV).congr_deriv ?_
    rw [hev0.2]
    have h1 : 1 - γ t₀ ^ 2 ≠ 0 := by
      rw [← hγ2]
      have ha : σ * γ t₀ - 1 ≠ 0 := slitPlane_ne_zero hm0
      have hb : σ * γ t₀ + 1 ≠ 0 := by
        intro h; rw [show σ * γ t₀ - 1 = -2 by linear_combination h] at hm0
        rw [mem_slitPlane_iff] at hm0; norm_num at hm0
      have : 1 - (σ * γ t₀)^2 = -((σ * γ t₀ - 1) * (σ * γ t₀ + 1)) := by ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero ha hb)
    rw [← hQdef] at hode
    generalize Q (σ * γ t₀) = A at hode ⊢
    generalize deriv Q (σ * γ t₀) = B at hode ⊢
    generalize iteratedDeriv 2 Q (σ * γ t₀) = C at hode ⊢
    have hode' : (1 - γ t₀ ^ 2)^2 * C - 2 * (σ * γ t₀) * B * (1 - γ t₀ ^ 2) +
        (ν * (ν + 1) * (1 - γ t₀ ^ 2) - μ ^ 2) * A = 0 := by
      field_simp at hode; linear_combination hode
    field_simp
    linear_combination (c * gd t₀ * (1 - γ t₀ ^ 2)^2 * C) * hσ2 +
      (c * gd t₀) * hode'

/-- The ellipse path avoids `±1`. -/
theorem EllipseTransport.path_ne {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) (t : ℝ) :
    legendreEllipsePath z s t ≠ 1 ∧ legendreEllipsePath z s t ≠ -1 := by
  have h0 := EllipseTransport.movingPoint_ne_zero (ExteriorIntegral.invJoukowski_ne_zero hz) s t
  have hn : ‖EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t‖ < 1 := by
    rw [EllipseTransport.norm_movingPoint]; exact ExteriorIntegral.norm_invJoukowski_lt_one hz
  rw [EllipseTransport.path_eq hz s t]
  set w := EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s t
  have key : ∀ σ : ℂ, σ^2 = 1 → (w + w⁻¹)/2 ≠ σ := by
    intro σ hσ h
    have h1 : (w - σ)^2 = 0 := by
      field_simp at h; linear_combination h + hσ
    have h2 : w = σ := by linear_combination pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h1
    have h3 : ‖σ‖ = 1 := by
      have := congrArg norm hσ; rw [norm_pow, norm_one] at this
      nlinarith [norm_nonneg σ]
    rw [h2, h3] at hn; exact lt_irrefl _ hn
  exact ⟨key 1 (by norm_num), key (-1) (by norm_num)⟩

/-- The initial data of the transport: `u(0) = 𝑸^μ_ν(z)`, `u'(0) = γ'(0) 𝑸'(z)`. -/
theorem EllipseTransport.transport_zero (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) :
    EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s 0 = olverQ ν μ z ∧
    HasDerivAt (EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s)
      (deriv (olverQ ν μ) z *
          EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s 0) 0 := by
  have hw0 : EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s 0 =
      ExteriorIntegral.invJoukowski z := by simp [EllipseTransport.movingPoint]
  have hm : (1:ℂ) * EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s 0 ∈
      slitPlane := by
    rw [one_mul, hw0]; exact ExteriorIntegral.invJoukowski_mem_slitPlane hz
  have hev := EllipseTransport.transport_local ν μ hz s (Or.inl rfl) hm
  rw [one_mul, hw0] at hev
  simp only [ofReal_zero, mul_zero, add_zero, sub_self, exp_zero, one_mul] at hev
  have hγ0 : legendreEllipsePath z s 0 = z := by
    rw [EllipseTransport.path_eq hz s 0, hw0, ExteriorIntegral.two_mul_eq hz |>.symm]; ring
  have hev' : EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s =ᶠ[𝓝 0] fun t =>
      olverQ ν μ (legendreEllipsePath z s t) := by
    filter_upwards [hev] with t ht
    rw [ht.2, EllipseTransport.path_eq hz s t]
  refine ⟨by rw [hev'.self_of_nhds]; show olverQ ν μ (legendreEllipsePath z s 0) = _; rw [hγ0], ?_⟩
  have hQ : HasDerivAt (olverQ ν μ) (deriv (olverQ ν μ) z) (legendreEllipsePath z s 0) := by
    rw [hγ0]; exact (olverQ_analytic ν μ z hz).differentiableAt.hasDerivAt
  exact (hQ.comp 0 (EllipseTransport.hasDerivAt_path hz s 0)).congr_of_eventuallyEq hev'

-- DLMF 14.24.1 `associatedP_ellipse_continuation` is stated below, after 14.24.2 and 14.24.3, which
-- its proof uses.

/-- olverQ ellipse continuation. Along the ellipse `γ(t) = J(w(t))`, `w(t) = ζ e^{-sπit}`, the
transport is `√π (1-w²)^μ ζ^{ν+1} e^{-(ν+1)sπit} 𝐅(μ+1/2, ν+μ+1; ν+3/2; w²)`
(`EllipseTransport.transport`), locally a multiple of `𝑸^μ_ν(±γ)` by the `ζ`-form
`OlverQZetaForm.olverQ_eq_rhs`. -/
@[dlmf 14.24.E2]
theorem olverQ_ellipse_continuation (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) (s : ℤ) :
    legendreEllipseContinued (olverQ ν μ) ν μ z s=(-1:ℂ)^s*exp (-s*ν*π*I)*olverQ ν μ z := by
  have hreg : ∀ t ∈ Icc (0:ℝ) 1, legendreEllipsePath z s t ≠ 1 ∧ legendreEllipsePath z s t ≠ -1 :=
    fun t _ => EllipseTransport.path_ne hz s t
  have hγc : ContDiff ℝ 1 (legendreEllipsePath z s) := by
    have he : legendreEllipsePath z s = fun t : ℝ =>
        ((z + exp ((log (z-1) + log (z+1))/2)) * exp ((s:ℂ)*π*I * ofRealCLM t) +
          (z + exp ((log (z-1) + log (z+1))/2))⁻¹ * exp ((-(s:ℂ))*π*I * ofRealCLM t))/2 := by
      funext t; simp only [legendreEllipsePath, ofRealCLM_apply]
    rw [he]
    have h1 : ContDiff ℝ 1 (fun t : ℝ => ofRealCLM t) := ofRealCLM.contDiff
    fun_prop
  obtain ⟨hu0, hd0⟩ := EllipseTransport.transport_zero ν μ hz s
  by_cases hs : s = 0
  · subst hs
    have hγ : legendreEllipsePath z 0 = fun _ => z := funext fun t => by
      have hw : EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) 0 t =
          ExteriorIntegral.invJoukowski z := by simp [EllipseTransport.movingPoint]
      rw [EllipseTransport.path_eq hz 0 t, hw, ← ExteriorIntegral.two_mul_eq hz]; ring
    have hd : ∀ t, deriv (legendreEllipsePath z 0) t = 0 := fun t => by rw [hγ]; simp
    have huv : IsLegendreTransport ν μ (legendreEllipsePath z 0) (olverQ ν μ z)
        (deriv (olverQ ν μ) z)
        (fun _ => olverQ ν μ z) (fun _ => deriv (olverQ ν μ) z) := by
      refine ⟨rfl, rfl, continuousOn_const, continuousOn_const, fun t _ => ⟨?_, ?_⟩⟩
      · rw [hd, zero_mul]; exact hasDerivWithinAt_const _ _ _
      · rw [hd, zero_mul, zero_div]; exact hasDerivWithinAt_const _ _ _
    rw [legendreEllipseContinued, legendreTransport_unique _ _ _ _ _ hγc hreg huv]
    simp
  · set u := EllipseTransport.transport ν μ (ExteriorIntegral.invJoukowski z) s with hudef
    set gd := EllipseTransport.pathDeriv (ExteriorIntegral.invJoukowski z) s with hgd
    have hD := EllipseTransport.transport_deriv ν μ hz hs
    have huv : IsLegendreTransport ν μ (legendreEllipsePath z s) (olverQ ν μ z)
        (deriv (olverQ ν μ) z)
        u (fun t => deriv u t / gd t) := by
      refine ⟨hu0, ?_, fun t _ => (hD t).1.continuousAt.continuousWithinAt,
        fun t _ => (hD t).2.continuousAt.continuousWithinAt,
        fun t _ => ⟨(hD t).1.hasDerivWithinAt, (hD t).2.hasDerivWithinAt⟩⟩
      show deriv u 0 / gd 0 = _
      rw [hd0.deriv, mul_div_assoc, div_self (EllipseTransport.pathDeriv_ne_zero hz hs 0), mul_one]
    rw [legendreEllipseContinued, legendreTransport_unique _ _ _ _ _ hγc hreg huv, hudef,
        EllipseTransport.transport,
      OlverQZetaForm.olverQ_eq_rhs ν μ hz, OlverQZetaForm.rhs]
    have hw1 : EllipseTransport.movingPoint (ExteriorIntegral.invJoukowski z) s 1 ^ 2 =
        ExteriorIntegral.invJoukowski z ^ 2 := by
      rw [EllipseTransport.movingPoint, mul_pow, ← exp_nat_mul]
      have : exp (((2:ℕ):ℂ) * (-(s:ℂ)*π*I*((1:ℝ):ℂ))) = 1 := by
        rw [show ((2:ℕ):ℂ) * (-(s:ℂ)*π*I*((1:ℝ):ℂ)) = ((-s:ℤ):ℂ) * (2*π*I) by push_cast; ring]
        exact exp_int_mul_two_pi_mul_I _
      rw [this, mul_one]
    have hexp : exp (-(ν+1)*((s:ℂ)*π*I*((1:ℝ):ℂ))) = (-1:ℂ)^s * exp (-s*ν*π*I) := by
      rw [show -(ν+1)*((s:ℂ)*π*I*((1:ℝ):ℂ)) = (s:ℂ) * (-(π*I)) + -s*ν*π*I by push_cast; ring,
        exp_add, exp_int_mul, exp_neg, exp_pi_mul_I]
      norm_num
    rw [hw1, hexp]; ring

/-- Smooth joining parameter with zero derivatives at both endpoints. -/
@[expose]
def legendreSmoothStep (t : ℝ) : ℝ :=
  3*t^2-2*t^3

/-- The defining equation of `legendreSmoothStep`. -/
theorem legendreSmoothStep_def (t : ℝ) :
    legendreSmoothStep t = 3*t^2-2*t^3 := rfl

/-- A joined path from z to 3/2, s circuits about one of radius 1/2, and back; minus one is not
enclosed. -/
@[expose]
def legendreOneLoop (z : ℂ) (s : ℤ) (t : ℝ) : ℂ :=
  if t ≤ 1/3 then z+legendreSmoothStep (3*t)*(3/2-z) else if t ≤ 2/3 then
      1+1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1)) else 3/2+legendreSmoothStep (3*t-2)*(z-3/2)

/-- The defining equation of `legendreOneLoop`. -/
theorem legendreOneLoop_def (z : ℂ) (s : ℤ) (t : ℝ) :
    legendreOneLoop z s t =
      if t ≤ 1/3 then z+legendreSmoothStep (3*t)*(3/2-z) else if t ≤ 2/3 then
          1+1/2*exp (2*π*I*s*legendreSmoothStep (3*t-1)) else 3/2+legendreSmoothStep
            (3*t-2)*(z-3/2) :=
  rfl

/-- The value obtained by continuing the solution `F` of the associated Legendre equation (with its
derivative at `z`) along a loop from `z` that makes `s` circuits around the branch point `1` but not
around `-1` (used for DLMF 14.24.3–4). -/
@[expose]
def legendreOneContinued (F : ℂ → ℂ) (ν μ z : ℂ) (s : ℤ) : ℂ :=
  legendreTransport ν μ (legendreOneLoop z s) (F z) (deriv F z)

/-- The defining equation of `legendreOneContinued`. -/
theorem legendreOneContinued_def (F : ℂ → ℂ) (ν μ z : ℂ) (s : ℤ) :
    legendreOneContinued F ν μ z s = legendreTransport ν μ (legendreOneLoop z s) (F z) (deriv F z)
      :=
  rfl

end DLMF.Legendre
end
