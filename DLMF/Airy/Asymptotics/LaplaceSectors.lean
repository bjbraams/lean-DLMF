/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import DLMF.IncompleteGamma.Basic.Definitions
public import Mathlib.RingTheory.Binomial
public import DLMF.Airy.Basic.Definitions
import DLMF.Airy.StieltjesForm
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Airy.Relations.BesselRepresentations
import DLMF.Airy.Relations.BesselIJRepresentations
import DLMF.Confluent.TricomiRotated
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DLMF.Airy.Asymptotics.RotatedLaplaceIntegrals

/-!
# Airy expansions on rotated Laplace sectors

Tricomi's Laplace representations of `Ai` and `Ai'` rotated onto open sectors, and the
resulting Poincaré expansions of the normalized `Ai` and `Ai'` in `|arg z| ≤ π - δ` (DLMF §9.7).
The coefficients `u_k`, `v_k`, the expansion data and Watson's lemma for the rotated kernel live
in `DLMF.Airy.Asymptotics.RotatedLaplaceIntegrals`.

## Main results

* `RotatedExpansions.eq_of_anchor`: an entire function given by the Airy–Tricomi Laplace integral
  on `|arg z| < π/3` equals the rotated integral on the open sector `|(3/2) arg z + θ| < π/2`.
* `RotatedExpansions.airyAi_anchor`, `RotatedExpansions.airyAiDeriv_anchor`: Tricomi's Laplace
  integrals for `Ai` and `Ai'` on `|arg z| < π/3`.
* `RotatedExpansions.expansion`: the generic Airy expansion on a closed rotated sector.
* `RotatedExpansions.glue`: expansions on every closed rotated sector glue to `|arg z| ≤ π - δ`.
* `RotatedExpansions.airyAi_expansion`, `RotatedExpansions.airyAiDeriv_expansion`: Poincaré
  expansions of the normalized `Ai` and `Ai'` in `|arg z| ≤ π - δ` (DLMF 9.7.5, 9.7.6).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### Continuation of the Airy–Tricomi representation to rotated sectors -/

/-- `airyLogZeta` is holomorphic on the slit plane. -/
theorem RotatedExpansions.differentiableAt_logZeta {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ airyLogZeta z := by
  unfold airyLogZeta
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul (differentiableAt_log hz))

/-- `ζ` is holomorphic on the slit plane. -/
theorem RotatedExpansions.differentiableAt_zeta {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ airyZetaComplex z := by
  unfold airyZetaComplex
  exact (differentiableAt_const _).mul (differentiableAt_id.cpow (differentiableAt_const _) hz)

/-- `2ζ e^{iy} = exp (log 2 + L + iy)`. -/
theorem RotatedExpansions.two_zeta_mul_exp {z : ℂ} (hz : z ≠ 0) (y : ℝ) :
    2 * airyZetaComplex z * exp (y * I) = exp (log 2 + airyLogZeta z + y * I) := by
  rw [exp_add, exp_log_two_add_airyLogZeta hz]

/-- The real part of `exp (log 2 + L + iy)`. -/
theorem RotatedExpansions.re_W (z : ℂ) (y : ℝ) :
    (exp (log 2 + airyLogZeta z + y * I)).re =
      Real.exp (log 2 + airyLogZeta z).re * Real.cos (3 / 2 * arg z + y) := by
  rw [Complex.exp_re]
  congr 2
  · simp
  · rw [add_im, im_log_two_add_airyLogZeta]
    simp

/-- `Re (2 e^{ζ̃(z)} e^{iy}) > 0` when `|(3/2) arg z + y| < π/2`, with `ζ̃` the log-plane `ζ`. -/
theorem RotatedExpansions.re_W_pos (z : ℂ) {y : ℝ} (hy : |3 / 2 * arg z + y| < π / 2) :
    0 < (exp (log 2 + airyLogZeta z + y * I)).re := by
  rw [RotatedExpansions.re_W]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    linarith [abs_lt.mp hy]

/-- The rotated Tricomi integral `A e^{pL - ζ} Γ(a)⁻¹ e^{iθ} L_θ(2 e^{ζ̃ + iθ})` is holomorphic on
the part of the slit plane where `Re (2 e^{ζ̃(z) + iθ}) > 0`. -/
private lemma RotatedExpansions.differentiableOn_rotation (A p : ℂ) (a β : ℝ) (ha : 0 < a) {θ : ℝ}
    (hθ : |θ| < π) :
    DifferentiableOn ℂ (fun z => A * exp (p * airyLogZeta z - airyZetaComplex z) *
      (1 / Gamma a * (exp (θ * I) *
          RotatedExpansions.laplace a β θ (exp (log 2 + airyLogZeta z + θ * I)))))
      (slitPlane ∩ (fun w => exp (log 2 + airyLogZeta w + θ * I)) ⁻¹' {W : ℂ | 0 < W.re}) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have hW : DifferentiableAt ℂ (fun w => exp (log 2 + airyLogZeta w + θ * I)) w :=
    (((differentiableAt_const _).add (RotatedExpansions.differentiableAt_logZeta hw.1)).add
      (differentiableAt_const _)).cexp
  have hL := ((RotatedExpansions.differentiableOn_laplace a β ha hθ).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hw.2)).comp w hW
  exact ((differentiableAt_const _).mul (((differentiableAt_const _).mul
    (RotatedExpansions.differentiableAt_logZeta hw.1)).sub
        (RotatedExpansions.differentiableAt_zeta hw.1)).cexp).mul
    ((differentiableAt_const _).mul ((differentiableAt_const _).mul hL))

/-- **The Airy–Tricomi representation in a rotated sector.** If an entire function `f` equals
`A e^{pL - ζ} Γ(a)⁻¹ ∫₀^∞ e^{-2ζt} t^{a-1}(1+t)^β dt` for `|arg z| < π/3`, then, for every
`|θ| < π`, it equals the rotated integral on the whole open sector `|(3/2) arg z + θ| < π/2`. -/
theorem RotatedExpansions.eq_of_anchor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A p : ℂ) (a β : ℝ)
    (ha : 0 < a)
    (hanchor : ∀ z : ℂ, z ≠ 0 → |arg z| < π / 3 → f z =
      A * exp (p * airyLogZeta z - airyZetaComplex z) * (1 / Gamma a *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * airyZetaComplex z * t)) *
            RotatedExpansions.kernel a β t))
    {θ : ℝ} (hθ : |θ| < π) {z : ℂ} (hz : z ≠ 0) (hzθ : |3 / 2 * arg z + θ| < π / 2) :
    f z = A * exp (p * airyLogZeta z - airyZetaComplex z) *
      (1 / Gamma a * (exp (θ * I) *
          RotatedExpansions.laplace a β θ (exp (log 2 + airyLogZeta z + θ * I)))) := by
  have hπ := Real.pi_pos
  have hθ' := abs_lt.mp hθ
  set g : ℂ → ℂ := fun z => A * exp (p * airyLogZeta z - airyZetaComplex z) *
      (1 / Gamma a * (exp (θ * I) *
          RotatedExpansions.laplace a β θ (exp (log 2 + airyLogZeta z + θ * I))))
    with hg
  set α1 : ℝ := 2 / 3 * (-(π / 2) - θ)
  set α2 : ℝ := 2 / 3 * (π / 2 - θ)
  set U : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) '' (Ioi 0 ×ˢ Ioo α1 α2) with hU
  have hUc : IsPreconnected U :=
    (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous
      fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)).continuousOn
  have hmemU : ∀ w : ℂ, w ≠ 0 → |3 / 2 * arg w + θ| < π / 2 → w ∈ U := by
    intro w hw hwθ
    refine ⟨(‖w‖, arg w), ⟨norm_pos_iff.mpr hw, ?_, ?_⟩, norm_mul_exp_arg_mul_I w⟩ <;>
      simp only [α1, α2] <;> linarith [abs_lt.mp hwθ]
  have hUsub : ∀ w ∈ U, w ∈ slitPlane ∧ |3 / 2 * arg w + θ| < π / 2 := by
    rintro w ⟨⟨r, u⟩, ⟨hr, hu1, hu2⟩, rfl⟩
    simp only [α1, α2] at hu1 hu2
    have hr' : (0 : ℝ) < r := hr
    have hu : |u| < π := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨RotatedExpansions.mem_slitPlane hr' hu, ?_⟩
    simp only
    rw [RotatedExpansions.arg_ofReal_mul_exp hr' (by linarith) (by linarith)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- the open set where `g` is holomorphic
  set O : Set ℂ := slitPlane ∩ (fun w => exp (log 2 + airyLogZeta w + θ * I)) ⁻¹'
    {W : ℂ | 0 < W.re} with hO
  have hWc : ContinuousOn (fun w => exp (log 2 + airyLogZeta w + θ * I)) slitPlane := fun w hw =>
    ((((differentiableAt_const _).add (RotatedExpansions.differentiableAt_logZeta hw)).add
      (differentiableAt_const _)).cexp).continuousAt.continuousWithinAt
  have hOo : IsOpen O := hWc.isOpen_inter_preimage isOpen_slitPlane
    (isOpen_lt continuous_const continuous_re)
  have hgd : DifferentiableOn ℂ g O := RotatedExpansions.differentiableOn_rotation A p a β ha hθ
  have hUO : U ⊆ O := fun w hw => ⟨(hUsub w hw).1, RotatedExpansions.re_W_pos w (hUsub w hw).2⟩
  have hfa : AnalyticOnNhd ℂ f U := fun w _ => hf.analyticAt w
  have hga : AnalyticOnNhd ℂ g U := fun w hw => hgd.analyticOnNhd hOo w (hUO hw)
  -- the base point and the eventual equality
  set z0 : ℂ := ((1 : ℝ) : ℂ) * exp ((-(θ / 3) : ℝ) * I) with hz0
  have hz0U : z0 ∈ U := ⟨(1, -(θ / 3)), ⟨(one_pos : (0:ℝ) < 1), by simp only [α1]; linarith,
    by simp only [α2]; linarith⟩, rfl⟩
  have harg0 : arg z0 = -(θ / 3) :=
      RotatedExpansions.arg_ofReal_mul_exp one_pos (by linarith) (by linarith)
  set V : Set ℂ := slitPlane ∩ arg ⁻¹' {u : ℝ | |u| < π / 3 ∧ |3 / 2 * u + θ| < π / 2} with hV
  have hargc : ContinuousOn arg slitPlane := fun w hw => (continuousAt_arg hw).continuousWithinAt
  have hVo : IsOpen V := hargc.isOpen_inter_preimage isOpen_slitPlane
    ((isOpen_lt (continuous_abs) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun u : ℝ => |3 / 2 * u + θ|) continuous_const))
  have hz0V : z0 ∈ V := by
    refine ⟨(hUsub z0 hz0U).1, ?_, ?_⟩ <;> simp only [harg0] <;>
      rw [abs_lt] <;> constructor <;> linarith
  have hev : f =ᶠ[𝓝 z0] g := by
    filter_upwards [hVo.mem_nhds hz0V] with w hw
    obtain ⟨hws, hw1, hw2⟩ := hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hws
    rw [hanchor w hw0 hw1]
    simp only [hg]
    congr 2
    rw [← RotatedExpansions.two_zeta_mul_exp hw0 θ]
    refine RotatedExpansions.laplace_rotate a β ha hθ fun y hy => ?_
    rw [RotatedExpansions.two_zeta_mul_exp hw0 y]
    refine RotatedExpansions.re_W_pos w ?_
    have h1 := abs_lt.mp hw1
    have h2 := abs_lt.mp hw2
    rcases le_total 0 θ with h | h
    · rw [uIcc_of_le h] at hy
      exact abs_lt.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    · rw [uIcc_of_ge h] at hy
      exact abs_lt.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga hUc hz0U hev (hmemU z hz hzθ)

/-- `re (2ζ) > 0` for `|arg z| < π/3`. -/
theorem RotatedExpansions.re_two_zeta_pos {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < π / 3) :
    0 < (2 * airyZetaComplex z).re := by
  have h := RotatedExpansions.re_W_pos z (y := 0) (by rw [add_zero, abs_mul]; norm_num; linarith)
  rwa [← RotatedExpansions.two_zeta_mul_exp hz 0, ofReal_zero, zero_mul, exp_zero, mul_one] at h

/-- The anchor for `Ai`: Tricomi's Laplace integral on `|arg z| < π/3`. -/
theorem RotatedExpansions.airyAi_anchor {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < π / 3) :
    airyAi z = ((3 : ℂ) ^ (-1 / 6 : ℂ) / Real.sqrt π) *
      exp ((2 / 3) * airyLogZeta z - airyZetaComplex z) * (1 / Gamma ((5 / 6 : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * airyZetaComplex z * t)) *
          RotatedExpansions.kernel (5 / 6) (-1 / 6) t) := by
  rw [airyAi_eq_kummerU hz (harg.trans (by linarith [Real.pi_pos])),
    kummerU_laplace (by norm_num) (RotatedExpansions.re_two_zeta_pos hz harg)]
  have hG : Gamma ((5 / 6 : ℝ) : ℂ) = Gamma (5 / 6) := by push_cast; ring_nf
  have hI : ∀ t : ℝ, Complex.exp (-(2 * airyZetaComplex z) * t) * (t : ℂ) ^ ((5 : ℂ) / 6 - 1) *
      (1 + (t : ℂ)) ^ ((5 : ℂ) / 3 - 5 / 6 - 1) = Complex.exp (-(2 * airyZetaComplex z * t)) *
        RotatedExpansions.kernel (5 / 6) (-1 / 6) t := by
    intro t
    simp only [RotatedExpansions.kernel]
    rw [show (((5 / 6 : ℝ) : ℂ) - 1) = 5 / 6 - 1 by push_cast; ring,
      show (((-1 / 6 : ℝ)) : ℂ) = 5 / 3 - 5 / 6 - 1 by push_cast; ring]
    ring_nf
  simp_rw [hI, hG]

/-- The anchor for `Ai'`: Tricomi's Laplace integral on `|arg z| < π/3`. -/
theorem RotatedExpansions.airyAiDeriv_anchor {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < π / 3) :
    airyAiDeriv z = (-((3 : ℂ) ^ (1 / 6 : ℂ) / Real.sqrt π)) *
      exp ((4 / 3) * airyLogZeta z - airyZetaComplex z) * (1 / Gamma ((7 / 6 : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * airyZetaComplex z * t)) *
          RotatedExpansions.kernel (7 / 6) (1 / 6) t) := by
  rw [airyAiDeriv_eq_kummerU hz (harg.trans (by linarith [Real.pi_pos])),
    kummerU_laplace (by norm_num) (RotatedExpansions.re_two_zeta_pos hz harg)]
  have hG : Gamma ((7 / 6 : ℝ) : ℂ) = Gamma (7 / 6) := by push_cast; ring_nf
  have hI : ∀ t : ℝ, Complex.exp (-(2 * airyZetaComplex z) * t) * (t : ℂ) ^ ((7 : ℂ) / 6 - 1) *
      (1 + (t : ℂ)) ^ ((7 : ℂ) / 3 - 7 / 6 - 1) = Complex.exp (-(2 * airyZetaComplex z * t)) *
        RotatedExpansions.kernel (7 / 6) (1 / 6) t := by
    intro t
    simp only [RotatedExpansions.kernel]
    rw [show (((7 / 6 : ℝ) : ℂ) - 1) = 7 / 6 - 1 by push_cast; ring,
      show (((1 / 6 : ℝ)) : ℂ) = 7 / 3 - 7 / 6 - 1 by push_cast; ring]
    ring_nf
  simp_rw [hI, hG]

/-! ### Expansions on closed rotated sectors -/

/-- `z → ∞` with `|(3/2) arg z + θ| ≤ γ`. -/
@[expose]
def RotatedExpansions.filter (θ γ : ℝ) : Filter ℂ :=
  comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ |3 / 2 * arg z + θ| ≤ γ}

/-- Eventually along `RotatedExpansions.filter θ γ`, `z ≠ 0` and `|(3/2) arg z + θ| ≤ γ`. -/
theorem RotatedExpansions.eventually_mem (θ γ : ℝ) :
    ∀ᶠ z in RotatedExpansions.filter θ γ, z ≠ 0 ∧ |3 / 2 * arg z + θ| ≤ γ :=
  mem_inf_of_right (mem_principal_self _)

/-- `‖2ζ‖ = (4/3) ‖z‖^{3/2}`. -/
theorem RotatedExpansions.norm_two_zeta (z : ℂ) : ‖2 * airyZetaComplex z‖ = 4 / 3 *
    ‖z‖ ^ (3 / 2 : ℝ) := by
  rw [airyZetaComplex, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_mul,
    norm_cpow_real]
  norm_num
  ring

/-- The rotated variable `W = 2ζ e^{iθ}` tends to infinity in the sector `cos γ |W| ≤ re W`. -/
theorem RotatedExpansions.tendsto_W (θ : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < π / 2) :
    Tendsto (fun z => exp (log 2 + airyLogZeta z + θ * I)) (RotatedExpansions.filter θ γ)
      (sectorAtTop (Real.cos γ)) := by
  have hnorm : ∀ z : ℂ, z ≠ 0 →
      ‖exp (log 2 + airyLogZeta z + θ * I)‖ = 4 / 3 * ‖z‖ ^ (3 / 2 : ℝ) := by
    intro z hz
    rw [← RotatedExpansions.two_zeta_mul_exp hz θ, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      RotatedExpansions.norm_two_zeta]
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · have h : Tendsto (fun z : ℂ => 4 / 3 * ‖z‖ ^ (3 / 2 : ℝ))
        (RotatedExpansions.filter θ γ) atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (tendsto_comap.mono_left inf_le_left)).const_mul_atTop (by norm_num)
    refine h.congr' ?_
    filter_upwards [RotatedExpansions.eventually_mem θ γ] with z hz
    simp only [Function.comp_apply]
    rw [hnorm z hz.1]
  · filter_upwards [RotatedExpansions.eventually_mem θ γ] with z hz
    show Real.cos γ * ‖exp (log 2 + airyLogZeta z + θ * I)‖ ≤
        (exp (log 2 + airyLogZeta z + θ * I)).re
    rw [RotatedExpansions.re_W, Complex.norm_exp]
    have : Real.cos γ ≤ Real.cos (3 / 2 * arg z + θ) := by
      rw [← Real.cos_abs (3 / 2 * arg z + θ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz.2
    have he : (log 2 + airyLogZeta z + θ * I).re = (log 2 + airyLogZeta z).re := by simp
    rw [he, mul_comm]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-- `W^{-s} = exp (-s (log 2 + L + iθ))` on the closed rotated sector. -/
theorem RotatedExpansions.W_cpow {z : ℂ} {θ γ : ℝ} (hγ : γ < π / 2)
    (hz : |3 / 2 * arg z + θ| ≤ γ) (s : ℂ) :
    exp (log 2 + airyLogZeta z + θ * I) ^ s = exp (s * (log 2 + airyLogZeta z + θ * I)) := by
  have him : (log 2 + airyLogZeta z + θ * I).im = 3 / 2 * arg z + θ := by
    rw [add_im, im_log_two_add_airyLogZeta]; simp
  rw [cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by rw [him]; linarith [abs_le.mp hz, Real.pi_pos])
    (by rw [him]; linarith [abs_le.mp hz, Real.pi_pos]), mul_comm]

/-- **The generic Airy expansion on a closed rotated sector.** -/
theorem RotatedExpansions.expansion (a β : ℝ) (ha : 0 < a) {θ : ℝ} (hθ : |θ| < π)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < π / 2) {f ε : ℂ → ℂ} (κ : ℂ)
    (hf : ∀ᶠ z in RotatedExpansions.filter θ γ, f z = ε z * (exp (θ * I) *
      RotatedExpansions.laplace a β θ (exp (log 2 + airyLogZeta z + θ * I))))
    (hε : ∀ᶠ z in RotatedExpansions.filter θ γ, ε z * exp (-(a * (log 2 + airyLogZeta z))) = κ) :
    HasAsymptoticExpansion (RotatedExpansions.filter θ γ)
        (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (fun n => κ * (Gamma ((n : ℂ) + a) * Ring.choose (β : ℂ) n) / 2 ^ n) f := by
  have hW := (RotatedExpansions.hasAsymptoticExpansion a β ha hθ (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hγ⟩)).comp_tendsto (RotatedExpansions.tendsto_W θ hγ0 hγ)
  have h1 := hW.smul_left ε
  have h2 := h1.smul_scale (κ := fun n : ℕ => κ * exp (-(θ * I * ((n : ℂ) + a))) / 2 ^ n)
    (ψ := fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) fun n => by
      filter_upwards [RotatedExpansions.eventually_mem θ γ, hε] with z hz hεz
      rw [RotatedExpansions.W_cpow hγ hz.2, ← hεz]
      have h2z : exp (log 2 + airyLogZeta z) = 2 * airyZetaComplex z :=
        exp_log_two_add_airyLogZeta hz.1
      have hsplit : exp (-((n : ℂ) + a) * (log 2 + airyLogZeta z + θ * I)) =
          exp (-(a * (log 2 + airyLogZeta z))) * exp (-(θ * I * ((n : ℂ) + a))) *
            (exp (log 2 + airyLogZeta z) ^ n)⁻¹ := by
        rw [← exp_nat_mul, ← exp_neg, ← exp_add, ← exp_add]
        congr 1; ring
      rw [hsplit, h2z, mul_pow]
      ring
  refine (h2.congr_coeff (congrFun ?_)).congr' ?_
  · funext n
    simp only [smul_eq_mul]
    have : exp (-(θ * I * ((n : ℂ) + a))) * exp (θ * I * ((n : ℂ) + a)) = 1 := by
      rw [← exp_add]; simp
    field_simp
    linear_combination (κ * Gamma ((n : ℂ) + a) * Ring.choose (β : ℂ) n) * this
  · filter_upwards [hf] with z hz
    rw [hz]
    simp only [Function.comp_apply, smul_eq_mul]

/-! ### The Airy coefficients -/

/-- The rising factorial `(x)_n` commutes with the cast `ℝ → ℂ`. -/
theorem RotatedExpansions.ascPochhammer_ofReal (n : ℕ) (x : ℝ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

/-- `Γ(n + x)/Γ(x) = (x)_n` for real `x > 0`. -/
theorem RotatedExpansions.gamma_ratio (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Gamma ((n : ℂ) + x) / Gamma x = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  rw [add_comm, Gamma_add_nat_div_Gamma_eq, RotatedExpansions.ascPochhammer_ofReal]
  intro k h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `binom(-x, n) = (-1)^n (x)_n / n!`. -/
theorem RotatedExpansions.choose_ofReal_neg (n : ℕ) (x : ℝ) :
    Ring.choose ((-x : ℝ) : ℂ) n =
      (-1) ^ n * (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) / n.factorial := by
  rw [ofReal_neg, ring_choose_neg_eq_pochhammer, pochhammer, RotatedExpansions.ascPochhammer_ofReal]

/-- The Ai coefficients: `Γ(n+5/6)/Γ(5/6) · binom(-1/6, n) / 2^n = (-1)^n u_n`. -/
theorem RotatedExpansions.coeff_ai (n : ℕ) :
    1 / Gamma ((5 / 6 : ℝ) : ℂ) * (Gamma ((n : ℂ) + ((5 / 6 : ℝ) : ℂ)) *
      Ring.choose (((-1 / 6 : ℝ)) : ℂ) n) / 2 ^ n = airyExpansionCoeff .ai n := by
  have hG : Gamma ((5 / 6 : ℝ) : ℂ) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp)
  have h1 := RotatedExpansions.gamma_ratio n (x := 5 / 6) (by norm_num)
  have h2 := RotatedExpansions.choose_ofReal_neg n (1 / 6)
  rw [show ((-1 / 6 : ℝ)) = -(1 / 6 : ℝ) by ring, h2]
  rw [div_eq_iff hG] at h1
  simp only [airyExpansionCoeff, airyU]
  rw [h1]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  generalize Gamma ((5 / 6 : ℝ) : ℂ) = G at hG ⊢
  push_cast
  field_simp

/-- `(7/6)_n = (6n + 1) (1/6)_n`. -/
theorem RotatedExpansions.pochhammer_seven_sixths (n : ℕ) :
    (ascPochhammer ℝ n).eval (7 / 6) = (6 * n + 1) * (ascPochhammer ℝ n).eval (1 / 6) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

/-- `(-1/6)_n (1 - 6n) = (5/6)_n`. -/
theorem RotatedExpansions.pochhammer_neg_sixth (n : ℕ) :
    (ascPochhammer ℝ n).eval (-1 / 6) * (1 - 6 * n) = (ascPochhammer ℝ n).eval (5 / 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← ih]; push_cast; ring

/-- The Ai' coefficients: `Γ(n+7/6)/Γ(7/6) · binom(1/6, n) / 2^n = (-1)^n v_n`. -/
theorem RotatedExpansions.coeff_aiDeriv (n : ℕ) :
    1 / Gamma ((7 / 6 : ℝ) : ℂ) * (Gamma ((n : ℂ) + ((7 / 6 : ℝ) : ℂ)) *
      Ring.choose (((1 / 6 : ℝ)) : ℂ) n) / 2 ^ n = airyExpansionCoeff .aiDeriv n := by
  have hG : Gamma ((7 / 6 : ℝ) : ℂ) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp)
  have h1 := RotatedExpansions.gamma_ratio n (x := 7 / 6) (by norm_num)
  have h2 := RotatedExpansions.choose_ofReal_neg n (-1 / 6)
  rw [show ((1 / 6 : ℝ)) = -(-1 / 6 : ℝ) by ring, h2]
  rw [div_eq_iff hG] at h1
  simp only [airyExpansionCoeff, airyV, airyU]
  rw [h1, RotatedExpansions.pochhammer_seven_sixths, ← RotatedExpansions.pochhammer_neg_sixth]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h6 : (1 - 6 * (n : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    have h' : (6 * n : ℝ) = 1 := by linarith
    have : (6 * n : ℕ) = 1 := by exact_mod_cast h'
    omega
  generalize Gamma ((7 / 6 : ℝ) : ℂ) = G at hG ⊢
  push_cast
  field_simp

/-! ### The normalized Ai, Ai' on closed rotated sectors -/

/-- A product of powers and exponentials of `ζ̃(z)` equals `1` once the exponents cancel. -/
theorem RotatedExpansions.exp_combine {z : ℂ} (hz : z ≠ 0) (c3 p q a : ℂ)
    (hkey : log 2 + c3 * log 3 + p * (log 2 - log 3 + 3 / 2 * log z) + q * log z -
      a * (log 2 + (log 2 - log 3 + 3 / 2 * log z)) = 0) :
    2 * (3 : ℂ) ^ c3 * exp (p * airyLogZeta z) * z ^ q * exp (-(a * (log 2 + airyLogZeta z))) =
      1 := by
  rw [cpow_def_of_ne_zero hz, cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), airyLogZeta,
    log_two_thirds]
  calc 2 * exp (log 3 * c3) * exp (p * (log 2 - log 3 + 3 / 2 * log z)) * exp (log z * q) *
        exp (-(a * (log 2 + (log 2 - log 3 + 3 / 2 * log z))))
      = exp (log 2) * exp (log 3 * c3) * exp (p * (log 2 - log 3 + 3 / 2 * log z)) *
          exp (log z * q) * exp (-(a * (log 2 + (log 2 - log 3 + 3 / 2 * log z)))) := by
        rw [exp_log two_ne_zero]
    _ = exp (log 2 + c3 * log 3 + p * (log 2 - log 3 + 3 / 2 * log z) + q * log z -
          a * (log 2 + (log 2 - log 3 + 3 / 2 * log z))) := by
        simp only [← exp_add]; congr 1; ring
    _ = 1 := by rw [hkey, exp_zero]

/-- The normalized `Ai` on a closed rotated sector. -/
theorem RotatedExpansions.airyAi_expansion_piece {θ : ℝ} (hθ : |θ| < π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < π / 2) :
    HasAsymptoticExpansion (RotatedExpansions.filter θ γ)
        (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (airyExpansionCoeff .ai) (fun z => airyAi z / airyPrefactor .ai z) := by
  have hG : Gamma ((5 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h := RotatedExpansions.expansion (5 / 6) (-1 / 6) (by norm_num) hθ hγ0 hγ
    (f := fun z => airyAi z / airyPrefactor .ai z)
    (ε := fun z => 2 * (3 : ℂ) ^ (-1 / 6 : ℂ) * exp (2 / 3 * airyLogZeta z) * z ^ (1 / 4 : ℂ) /
      Gamma ((5 / 6 : ℝ) : ℂ)) (1 / Gamma ((5 / 6 : ℝ) : ℂ)) ?_ ?_
  · exact h.congr_coeff (RotatedExpansions.coeff_ai)
  · filter_upwards [RotatedExpansions.eventually_mem θ γ] with z hz
    have hz0 := hz.1
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    rw [RotatedExpansions.eq_of_anchor differentiable_airyAi _ _ (5 / 6) (-1 / 6) (by norm_num)
      (fun w hw harg => RotatedExpansions.airyAi_anchor hw harg) hθ hz0
      (lt_of_le_of_lt hz.2 hγ)]
    simp only [airyPrefactor]
    rw [exp_sub]
    have hE : exp (airyZetaComplex z) * exp (-airyZetaComplex z) = 1 := by
      rw [← exp_add]; simp
    field_simp
    linear_combination (-RotatedExpansions.laplace (5 / 6) (-(1 / 6)) θ
      (exp (log 2 + airyLogZeta z + θ * I))) * hE
  · filter_upwards [RotatedExpansions.eventually_mem θ γ] with z hz
    rw [div_mul_eq_mul_div, RotatedExpansions.exp_combine hz.1 _ _ _ _ (by push_cast; ring)]

/-- The normalized `Ai'` on a closed rotated sector. -/
theorem RotatedExpansions.airyAiDeriv_expansion_piece {θ : ℝ} (hθ : |θ| < π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < π / 2) :
    HasAsymptoticExpansion (RotatedExpansions.filter θ γ)
        (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (airyExpansionCoeff .aiDeriv) (fun z => airyAiDeriv z / airyPrefactor .aiDeriv z) := by
  have hG : Gamma ((7 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h := RotatedExpansions.expansion (7 / 6) (1 / 6) (by norm_num) hθ hγ0 hγ
    (f := fun z => airyAiDeriv z / airyPrefactor .aiDeriv z)
    (ε := fun z => 2 * (3 : ℂ) ^ (1 / 6 : ℂ) * exp (4 / 3 * airyLogZeta z) * z ^ (-1 / 4 : ℂ) /
      Gamma ((7 / 6 : ℝ) : ℂ)) (1 / Gamma ((7 / 6 : ℝ) : ℂ)) ?_ ?_
  · exact h.congr_coeff (RotatedExpansions.coeff_aiDeriv)
  · filter_upwards [RotatedExpansions.eventually_mem θ γ] with z hz
    have hz0 := hz.1
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    have hqq : z ^ (-(1 / 4) : ℂ) * z ^ (1 / 4 : ℂ) = 1 := by
      rw [← cpow_add _ _ hz0]; norm_num
    have hE : exp (airyZetaComplex z) * exp (-airyZetaComplex z) = 1 := by
      rw [← exp_add]; simp
    rw [RotatedExpansions.eq_of_anchor
        (hf := fun w => (hasDerivAt_airyAiDeriv w).differentiableAt) _ _
      (7 / 6) (1 / 6) (by norm_num)
          (fun w hw harg => RotatedExpansions.airyAiDeriv_anchor hw harg) hθ hz0
      (lt_of_le_of_lt hz.2 hγ)]
    simp only [airyPrefactor]
    rw [exp_sub]
    field_simp
    linear_combination (-RotatedExpansions.laplace (7 / 6) (1 / 6) θ
        (exp (log 2 + airyLogZeta z + θ * I)) *
      z ^ (1 / 4 : ℂ) * z ^ (-(1 / 4) : ℂ)) * hE +
      (-RotatedExpansions.laplace (7 / 6) (1 / 6) θ (exp (log 2 + airyLogZeta z + θ * I))) * hqq
  · filter_upwards [RotatedExpansions.eventually_mem θ γ] with z hz
    rw [div_mul_eq_mul_div, RotatedExpansions.exp_combine hz.1 _ _ _ _ (by push_cast; ring)]

/-! ### Gluing the rotated sectors -/

/-- Five closed rotated sectors cover the sector `|arg z| ≤ π - δ`. -/
theorem RotatedExpansions.sector_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) :
    DLMF.Core.sector (π - δ) ≤ RotatedExpansions.filter 0 (π / 2 - δ / 4) ⊔
      RotatedExpansions.filter (-(π / 2)) (π / 2 - δ / 4) ⊔ RotatedExpansions.filter (π / 2)
          (π / 2 - δ / 4) ⊔
      RotatedExpansions.filter (-(π - δ / 4)) (π / 2 - δ / 4) ⊔
      RotatedExpansions.filter (π - δ / 4) (π / 2 - δ / 4) := by
  simp only [RotatedExpansions.filter, DLMF.Core.sector, ← inf_sup_left, sup_principal]
  refine inf_le_inf_left _ (principal_mono.mpr ?_)
  rintro z ⟨hz, harg⟩
  have ha := abs_le.mp harg
  simp only [mem_union, mem_ofPred_eq]
  set φ := 3 / 2 * arg z with hφ
  have hφ1 : -(3 / 2 * (π - δ)) ≤ φ := by rw [hφ]; linarith
  have hφ2 : φ ≤ 3 / 2 * (π - δ) := by rw [hφ]; linarith
  rcases le_or_gt φ (π / 2 - δ / 4) with h1 | h1
  · rcases le_or_gt (-(π / 2 - δ / 4)) φ with h2 | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, abs_le.mpr ⟨by linarith, by linarith⟩⟩)))
    · rcases le_or_gt (-(π - δ / 4)) φ with h3 | h3
      · exact Or.inl (Or.inl (Or.inr ⟨hz, abs_le.mpr ⟨by linarith, by linarith⟩⟩))
      · exact Or.inr ⟨hz, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rcases le_or_gt φ (π - δ / 4) with h3 | h3
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, abs_le.mpr ⟨by linarith, by linarith⟩⟩)))
    · exact Or.inl (Or.inr ⟨hz, abs_le.mpr ⟨by linarith, by linarith⟩⟩)

/-- Expansions valid on every closed rotated sector glue to `|arg z| ≤ π - δ`. -/
theorem RotatedExpansions.glue {φ : ℕ → ℂ → ℂ} {c : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ θ : ℝ, |θ| < π → ∀ γ : ℝ, 0 ≤ γ → γ < π / 2 →
      HasAsymptoticExpansion (RotatedExpansions.filter θ γ) φ c f)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) :
    HasAsymptoticExpansion (DLMF.Core.sector (π - δ)) φ c f := by
  have hπ := Real.pi_pos
  have hγ0 : 0 ≤ π / 2 - δ / 4 := by linarith
  have hγ : π / 2 - δ / 4 < π / 2 := by linarith
  refine (((((h 0 (by simpa using hπ) _ hγ0 hγ).sup
    (h (-(π / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) _ hγ0 hγ)).sup
    (h (π / 2) (by rw [abs_of_pos (by linarith)]; linarith) _ hγ0 hγ)).sup
    (h (-(π - δ / 4)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) _ hγ0 hγ)).sup
    (h (π - δ / 4) (by rw [abs_of_pos (by linarith)]; linarith) _ hγ0 hγ)).mono
    (RotatedExpansions.sector_le hδ hδ')

/-- **Poincaré expansion of the normalized `Ai`** in `|arg z| ≤ π - δ` (DLMF 9.7.5). -/
theorem RotatedExpansions.airyAi_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) :
    HasAsymptoticExpansion (DLMF.Core.sector (π - δ)) (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (airyExpansionCoeff .ai) (fun z => airyAi z / airyPrefactor .ai z) :=
  RotatedExpansions.glue
      (fun _ hθ _ hγ0 hγ => RotatedExpansions.airyAi_expansion_piece hθ hγ0 hγ) hδ hδ'

/-- **Poincaré expansion of the normalized `Ai'`** in `|arg z| ≤ π - δ` (DLMF 9.7.6). -/
theorem RotatedExpansions.airyAiDeriv_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) :
    HasAsymptoticExpansion (DLMF.Core.sector (π - δ)) (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (airyExpansionCoeff .aiDeriv) (fun z => airyAiDeriv z / airyPrefactor .aiDeriv z) :=
  RotatedExpansions.glue
      (fun _ hθ _ hγ0 hγ => RotatedExpansions.airyAiDeriv_expansion_piece hθ hγ0 hγ) hδ hδ'

/-! ### From normalized expansions to the Poincaré statements -/

/-- Eventually in the sector filter `DLMF.Core.sector α`, `z ≠ 0`. -/
theorem RotatedExpansions.eventually_ne_zero (α : ℝ) : ∀ᶠ z in DLMF.Core.sector α, z ≠ 0 :=
  mem_inf_of_right (mem_principal.mpr fun _ hz => hz.1)

/-- Eventually in `DLMF.Core.sector α`, `z ≠ 0` and `|arg z| ≤ α`. -/
theorem RotatedExpansions.eventually_arg (α : ℝ) :
    ∀ᶠ z in DLMF.Core.sector α, z ≠ 0 ∧ |arg z| ≤ α :=
  mem_inf_of_right (mem_principal_self _)

/-- Each Airy prefactor is nonzero at `z ≠ 0`. -/
theorem RotatedExpansions.prefactor_ne_zero (kind : AiryKind) {z : ℂ} (hz : z ≠ 0) :
    airyPrefactor kind z ≠ 0 := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  cases kind <;> simp only [airyPrefactor] <;> field_simp <;> simp [hπ, hz, exp_ne_zero]

/-- A normalized expansion gives the Poincaré `O`-statement. -/
theorem RotatedExpansions.isBigO_of_expansion {l : Filter ℂ} {f p : ℂ → ℂ} {c : ℕ → ℂ}
    (h : HasAsymptoticExpansion l (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c
      (fun z => f z / p z)) (hp : ∀ᶠ z in l, p z ≠ 0) (N : ℕ) :
    IsBigO l (fun z => f z - p z * ∑ k ∈ Finset.range N, c k / airyZetaComplex z ^ k)
      (fun z => p z / airyZetaComplex z ^ N) := by
  refine ((isBigO_refl p l).mul (h N)).congr' ?_ (Eventually.of_forall fun z => ?_)
  · filter_upwards [hp] with z hz
    simp only [smul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ hz]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, mul_comm]
  · simp only [div_eq_mul_inv]

end DLMF.Airy
end
