/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ErrorFunctions.Basic.Functions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Topology.Covering.Basic
import DLMF.IncompleteGamma.ContinuedProperties
import DLMFMathlib.Analysis.Complex.StarPrimitive
import DLMFMathlib.Analysis.Complex.PowerSeriesOperations

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Proper
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.RemovableSingularity
import DLMF.ErrorFunctions.Relations
public import DLMF.IncompleteGamma.UniformCoefficients

/-!
# Analytic coordinates for the incomplete-Gamma transition

The normalized inverse logarithmic saddle coordinate is analytic throughout the disk
`‖η‖ < 2√π`. Its Taylor series supplies the coefficients `αₙ` and the central
Maclaurin coefficients of the first uniform term, as in DLMF §8.12.
-/

public noncomputable section
open Complex
open Topology Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat ENNReal
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- The normalized analytic inverse of η on its Maclaurin disk. -/
@[expose]
def gammaUniformInverseLog  : ℂ → ℂ :=
  Classical.epsilon (fun f : ℂ → ℂ => f 0=0 ∧ deriv f 0=1 ∧ ∀ η : ℂ, ‖η‖ < 2*Real.sqrt π →
      DifferentiableAt ℂ f η ∧ |(f η).im| < 2*π ∧ gammaUniformEtaOnLog (f η)=η)

/-- Inverse λ-series coefficients α_n. -/
@[expose]
def gammaUniformAlpha (n : ℕ) : ℂ :=
  iteratedDeriv n (fun η => exp (gammaUniformInverseLog η)) 0/(n.factorial : ℂ)

/-- Maclaurin coefficients d_{k,n}. -/
@[expose]
def gammaUniformD (k n : ℕ) : ℂ :=
  iteratedDeriv n (fun η => gammaUniformC k (gammaUniformInverseLog η)) 0/(n.factorial : ℂ)

/-- A bounded image of the saddle coordinate in the closed strip has bounded preimage. -/
theorem IncompleteGammaEtaInverse.norm_bound {w : ℂ} {M : ℝ} (hw : |w.im| ≤ 2*π)
    (hF : ‖exp w-1-w‖ ≤ M) :
    ‖w‖ ≤ M+4*π+2 := by
  have hnorm := norm_le_abs_re_add_abs_im w
  have hexp : Real.exp w.re ≤ M+1+‖w‖ := by
    rw [← norm_exp]
    calc ‖exp w‖ = ‖(exp w-1-w)+(1+w)‖ := by ring_nf
      _ ≤ ‖exp w-1-w‖+‖1+w‖ := norm_add_le _ _
      _ ≤ M+(1+‖w‖) := add_le_add hF (by simpa using norm_add_le (1:ℂ) w)
      _ = _ := by ring
  rcases le_or_gt w.re 0 with hx | hx
  · have h0 : ‖w‖ ≤ Real.exp w.re+1+M := by
      calc ‖w‖ = ‖exp w-1-(exp w-1-w)‖ := by ring_nf
        _ ≤ ‖exp w-1‖+‖exp w-1-w‖ := norm_sub_le _ _
        _ ≤ (‖exp w‖+‖(1:ℂ)‖)+M := add_le_add (norm_sub_le _ _) hF
        _ = _ := by rw [norm_exp, norm_one]
    have he : Real.exp w.re ≤ 1 := Real.exp_le_one_iff.mpr hx
    linarith [Real.pi_pos]
  · have hn : ‖w‖ ≤ w.re+2*π := by
      calc ‖w‖ ≤ |w.re|+|w.im| := hnorm
        _ ≤ w.re+2*π := by rw [abs_of_pos hx]; linarith
    have hq := Real.quadratic_le_exp_of_nonneg hx.le
    have hxB : w.re ≤ M+2*π+1 := by nlinarith [sq_nonneg (M+2*π)]
    linarith

/-- Points on the strip boundary map outside the Maclaurin disk. -/
theorem IncompleteGammaEtaInverse.boundary_norm {w : ℂ} (hw : |w.im|=2*π) :
    2*π ≤ ‖exp w-1-w‖ := by
  have hsin : Real.sin w.im = 0 := by
    rcases abs_eq (by positivity : (0:ℝ) ≤ 2*π) |>.mp hw with h | h
    · rw [h, Real.sin_two_pi]
    · rw [h, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have hi := abs_im_le_norm (exp w-1-w)
  simpa [Complex.exp_im, hsin, hw] using hi

/-- A sublevel set below the first critical image stays compactly inside the strip. -/
theorem IncompleteGammaEtaInverse.compact_sublevel {M : ℝ} (hMπ : M < 2*π) :
    IsCompact {w : ℂ | |w.im| ≤ 2*π ∧ ‖exp w-1-w‖ ≤ M} ∧
      {w : ℂ | |w.im| ≤ 2*π ∧ ‖exp w-1-w‖ ≤ M} ⊆ IncompleteGammaUniform.strip := by
  have hc : IsClosed {w : ℂ | |w.im| ≤ 2*π ∧ ‖exp w-1-w‖ ≤ M} :=
    (isClosed_le (f := fun w : ℂ => |w.im|) (g := fun _ => 2*π)
      (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun w : ℂ => ‖exp w-1-w‖) (g := fun _ => M)
        (by fun_prop) continuous_const)
  constructor
  · refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, ?_⟩
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := M+4*π+2)).subset ?_
    intro w hw
    simpa using IncompleteGammaEtaInverse.norm_bound hw.1 hw.2
  · intro w hw
    change |w.im| < 2*π
    exact lt_of_le_of_ne hw.1
        (fun he => not_le.mpr hMπ ((IncompleteGammaEtaInverse.boundary_norm he).trans hw.2))

/-- Compact subsets of the inverse disk have compact preimage in the strip. -/
theorem IncompleteGammaEtaInverse.compact_preimage {K : Set ℂ}
    (hKsub : K ⊆ Metric.ball (0:ℂ) (2*Real.sqrt π)) (hK : IsCompact K) :
    IsCompact (IncompleteGammaUniform.strip ∩ gammaUniformEtaOnLog ⁻¹' K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨η₀, hη₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hB : ‖η₀‖ < 2*Real.sqrt π := by simpa using hKsub hη₀
  let M : ℝ := ‖η₀‖^2/2
  have hM : 0 ≤ M := by positivity
  have hMπ : M < 2*π := by
    have hsq := Real.sq_sqrt Real.pi_pos.le
    have hs := Real.sqrt_nonneg π
    have hn := norm_nonneg η₀
    dsimp [M]; nlinarith
  let C : Set ℂ := {w : ℂ | |w.im| ≤ 2*π ∧ ‖exp w-1-w‖ ≤ M}
  obtain ⟨hCc, hCs⟩ := IncompleteGammaEtaInverse.compact_sublevel hMπ
  let S : Set ℂ := IncompleteGammaUniform.strip ∩ gammaUniformEtaOnLog ⁻¹' K
  have hSC : S ⊆ C := by
    intro w hw
    refine ⟨hw.1.le, ?_⟩
    rw [← IncompleteGammaUniform.gammaUniformEta_sq hw.1, norm_div, norm_pow, Complex.norm_two]
    dsimp [M]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hmax hw.2) 2) (by norm_num)
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun w hw => ?_
    have hwC : w ∈ C := hCc.isClosed.closure_subset_iff.mpr hSC hw
    have hws : w ∈ IncompleteGammaUniform.strip := hCs hwC
    refine ⟨hws, ?_⟩
    have hcont := (IncompleteGammaUniform.gammaUniformEta_analyticOnNhd w hws).continuousAt
    have hi := mem_closure_image hcont hw
    have hmap : gammaUniformEtaOnLog '' S ⊆ K := by
      rintro _ ⟨v, hv, rfl⟩
      exact hv.2
    change gammaUniformEtaOnLog w ∈ K
    simpa only [hK.isClosed.closure_eq] using closure_mono hmap hi
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hCc.isBounded.subset hSC⟩

/-- The saddle coordinate is locally a homeomorphism on its zero-free strip. -/
theorem IncompleteGammaEtaInverse.isLocalHomeomorphOn : IsLocalHomeomorphOn gammaUniformEtaOnLog
    IncompleteGammaUniform.strip := by
  refine IsLocalHomeomorphOn.mk _ _ fun w hw => ?_
  have hs := (IncompleteGammaUniform.gammaUniformEta_analyticOnNhd w hw).hasStrictDerivAt
  have hd := IncompleteGammaUniform.gammaUniformEta_deriv_ne_zero hw
  have he := hs.hasStrictFDerivAt_equiv hd
  exact ⟨he.toOpenPartialHomeomorph _, he.mem_toOpenPartialHomeomorph_source,
    fun v _ => by rw [he.toOpenPartialHomeomorph_coe]⟩

/-- The saddle coordinate is a covering over the entire Maclaurin disk, using the
Tau Ceti contributors' proper local-homeomorphism criterion. -/
theorem IncompleteGammaEtaInverse.isCoveringMapOn :
    IsCoveringMapOn (fun w : IncompleteGammaUniform.strip => gammaUniformEtaOnLog w)
      (Metric.ball (0:ℂ) (2*Real.sqrt π)) := by
  have hl : IsLocalHomeomorph (fun w : IncompleteGammaUniform.strip => gammaUniformEtaOnLog w) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
      IncompleteGammaEtaInverse.isLocalHomeomorphOn.comp
        (IncompleteGammaUniform.strip_isOpen.isOpenEmbedding_subtypeVal
          |>.isLocalHomeomorph.isLocalHomeomorphOn)
        (fun w _ => w.property)
  refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage Metric.isOpen_ball
    (hl.isLocalHomeomorphOn.mono (subset_univ _)) fun K hKs hK => ?_
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have heq : Subtype.val ''
      ((fun w : IncompleteGammaUniform.strip => gammaUniformEtaOnLog w) ⁻¹' K) =
      IncompleteGammaUniform.strip ∩ gammaUniformEtaOnLog ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.property, hv⟩
    · rintro ⟨hw, hη⟩; exact ⟨⟨w, hw⟩, hη, rfl⟩
  rw [heq]
  exact IncompleteGammaEtaInverse.compact_preimage hKs hK

/-- The local inverse continues single-valuedly over its full Maclaurin disk. -/
theorem IncompleteGammaEtaInverse.exists_global : ∃ f : ℂ → ℂ,
    f 0=0 ∧ deriv f 0=1 ∧ ∀ η : ℂ, ‖η‖ < 2*Real.sqrt π →
      DifferentiableAt ℂ f η ∧ |(f η).im| < 2*π ∧ gammaUniformEtaOnLog (f η)=η := by
  classical
  let D : Set ℂ := Metric.ball 0 (2*Real.sqrt π)
  have hR : (0:ℝ) < 2*Real.sqrt π := by positivity
  have h0 : (0:ℂ) ∈ D := by simpa [D] using hR
  have : ContractibleSpace D := (convex_ball (0:ℂ) (2*Real.sqrt π)).contractibleSpace ⟨0,h0⟩
  have : LocallyPathConnectedSpace D := Metric.isOpen_ball.locallyPathConnectedSpace
  let g : C(D,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  let d₀ : D := ⟨0,h0⟩
  let e₀ : IncompleteGammaUniform.strip := ⟨0,IncompleteGammaUniform.zero_mem_strip⟩
  have he : gammaUniformEtaOnLog e₀ = g d₀ := gammaUniformEta_normalization.2
  obtain ⟨G, ⟨hG0, hG⟩, _⟩ :=
      IncompleteGammaEtaInverse.isCoveringMapOn.existsUnique_continuousMap_lifts g he
    (fun η => η.property)
  let f : ℂ → ℂ := fun η => if hη : η ∈ D then (G ⟨η,hη⟩ : ℂ) else 0
  have hf (η : ℂ) (hη : η ∈ D) : f η = (G ⟨η,hη⟩ : ℂ) := by simp only [f, dite_eq_left hη]
  have hfc : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp G.continuous using 1
    funext η
    exact hf η η.property
  have hf0 : f 0 = 0 := by
    rw [hf 0 h0]
    exact congrArg Subtype.val hG0
  have hspec (η : ℂ) (hη : η ∈ D) :
      |(f η).im| < 2*π ∧ gammaUniformEtaOnLog (f η)=η := by
    rw [hf η hη]
    refine ⟨(G ⟨η,hη⟩).property, ?_⟩
    exact congrFun hG ⟨η,hη⟩
  have hderiv (η : ℂ) (hη : η ∈ D) :
      HasStrictDerivAt f (deriv gammaUniformEtaOnLog (f η))⁻¹ η := by
    have hws : f η ∈ IncompleteGammaUniform.strip := (hspec η hη).1
    have hs := (IncompleteGammaUniform.gammaUniformEta_analyticOnNhd (f η) hws).hasStrictDerivAt
    refine HasStrictDerivAt.of_local_left_inverse
      (hfc.continuousAt (Metric.isOpen_ball.mem_nhds hη)) hs
      (IncompleteGammaUniform.gammaUniformEta_deriv_ne_zero hws) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hη] with v hv
    exact (hspec v hv).2
  refine ⟨f,hf0,?_,?_⟩
  · rw [(hderiv 0 h0).hasDerivAt.deriv, hf0, gammaUniformEta_normalization.1.deriv, inv_one]
  · intro η hη
    have hη' : η ∈ D := by simpa [D] using hη
    exact ⟨(hderiv η hη').hasDerivAt.differentiableAt, hspec η hη'⟩

/-- DLMF 8.12.13: the inverse `w(η)` of `η = gammaUniformEtaOnLog w` near `0`: `w(0) = 0`,
`w'(0) = 1`, and for `|η| < 2√π` the function `gammaUniformInverseLog` is differentiable at `η`,
takes values in the strip `|Im w| < 2π` and satisfies `η(w(η)) = η`. -/
@[dlmf 8.12.E13]
theorem gammaUniformInverseLog_spec  :
    gammaUniformInverseLog 0=0 ∧ deriv gammaUniformInverseLog 0=1 ∧ ∀ η : ℂ, ‖η‖ < 2*Real.sqrt π →
        DifferentiableAt ℂ gammaUniformInverseLog η ∧ |(gammaUniformInverseLog η).im| < 2*π ∧
        gammaUniformEtaOnLog (gammaUniformInverseLog η)=η := by
  exact Classical.epsilon_spec IncompleteGammaEtaInverse.exists_global

/-- The canonical inverse logarithmic coordinate is analytic throughout the disk
`‖η‖ < 2√π`. -/
theorem IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog :
    AnalyticOnNhd ℂ gammaUniformInverseLog (Metric.ball 0 (2 * Real.sqrt π)) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  exact (gammaUniformInverseLog_spec.2.2 z (by simpa using hz)).1.differentiableWithinAt

/-- The series with terms `(fun n : ℕ => gammaUniformAlpha n*η^n)` converges to `(exp
(gammaUniformInverseLog η))`. -/
@[dlmf 8.12.E13]
theorem gammaUniformAlpha_hasSum {η : ℂ} (hη : ‖η‖ < 2*Real.sqrt π) :
    HasSum (fun n : ℕ => gammaUniformAlpha n*η^n) (exp (gammaUniformInverseLog η)) := by
  have hd : DifferentiableOn ℂ (fun η => exp (gammaUniformInverseLog η))
      (Metric.ball 0 (2*Real.sqrt π)) := by
    intro z hz
    have hz' : ‖z‖ < 2*Real.sqrt π := by simpa using hz
    exact ((gammaUniformInverseLog_spec.2.2 z hz').1.cexp).differentiableWithinAt
  have h := Complex.hasSum_taylorSeries_on_ball hd (by simpa using hη)
  convert h using 1
  funext n
  simp only [gammaUniformAlpha, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The exponential of the inverse saddle coordinate satisfies `f'(η)(f(η)-1)=ηf(η)`
on the full Maclaurin disk. -/
theorem deriv_exp_gammaUniformInverseLog_mul_sub_one {η : ℂ}
    (hη : ‖η‖ < 2 * Real.sqrt π) :
    deriv (fun η => exp (gammaUniformInverseLog η)) η *
      (exp (gammaUniformInverseLog η) - 1) = η * exp (gammaUniformInverseLog η) := by
  have hf := (gammaUniformInverseLog_spec.2.2 η hη).1.hasDerivAt
  have h1 := ((hf.cexp.sub_const 1).sub hf)
  have he : (fun z => exp (gammaUniformInverseLog z)-1-gammaUniformInverseLog z) =ᶠ[𝓝 η]
      fun z => z^2/2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
        (show η ∈ Metric.ball 0 (2*Real.sqrt π) by simpa using hη)] with z hz
    obtain ⟨_, hs, he⟩ := gammaUniformInverseLog_spec.2.2 z (by simpa using hz)
    simpa only [he] using (gammaUniformEta_equation hs).symm
  have h2 : HasDerivAt (fun z : ℂ => z^2/2) η η := by
    convert ((hasDerivAt_id η).fun_pow 2).div_const 2 using 1 <;> simp
  have h := h1.unique (h2.congr_of_eventuallyEq he)
  rw [hf.cexp.deriv]
  linear_combination exp (gammaUniformInverseLog η)*h

/-- The constant inverse-series coefficient is one. -/
@[simp]
theorem gammaUniformAlpha_zero : gammaUniformAlpha 0 = 1 := by
  simp [gammaUniformAlpha, gammaUniformInverseLog_spec.1]

/-- The linear inverse-series coefficient is one. -/
@[simp]
theorem gammaUniformAlpha_one : gammaUniformAlpha 1 = 1 := by
  have hd := (gammaUniformInverseLog_spec.2.2 0
    (by simp; positivity)).1.hasDerivAt.cexp
  simpa [gammaUniformAlpha, gammaUniformInverseLog_spec.1,
    gammaUniformInverseLog_spec.2.1] using hd.deriv

/-- The inverse-series coefficients satisfy the quadratic branch-point recurrence. -/
theorem gammaUniformAlpha_recurrence (n : ℕ) :
    gammaUniformAlpha (n + 2) = gammaUniformAlpha (n + 1) / (n + 3 : ℂ) - 1 / 2 *
      ∑ k ∈ Finset.range n, gammaUniformAlpha (k + 2) * gammaUniformAlpha (n + 1 - k) := by
  have ha : AnalyticAt ℂ (fun η => exp (gammaUniformInverseLog η)) 0 := by
    have hd : DifferentiableOn ℂ (fun η => exp (gammaUniformInverseLog η))
        (Metric.ball 0 (2 * Real.sqrt π)) := by
      intro z hz
      exact ((gammaUniformInverseLog_spec.2.2 z (by simpa using hz)).1.cexp).differentiableWithinAt
    exact hd.analyticOnNhd Metric.isOpen_ball 0 (by simp; positivity)
  apply Complex.taylorCoeff_recurrence_of_deriv_mul_sub_one ha (fun _ => rfl)
    gammaUniformAlpha_zero gammaUniformAlpha_one
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
      (show 0 < 2 * Real.sqrt π by positivity)] with z hz
  exact deriv_exp_gammaUniformInverseLog_mul_sub_one (by simpa using hz)

/-- The quadratic coefficient of the inverse saddle-coordinate series is `1/3`. -/
theorem gammaUniformAlpha_two : gammaUniformAlpha 2 = 1/3 := by
  have h := gammaUniformAlpha_recurrence 0
  norm_num at h
  exact h

/-- The zeroth uniform coefficient in the inverse saddle coordinate is the removable
difference quotient of the derivative of the inverse λ coordinate, minus one. -/
theorem IncompleteGammaUniform.gammaUniformC_zero_comp_eq_dslope {η : ℂ}
    (hη : ‖η‖ < 2*Real.sqrt π) :
    gammaUniformC 0 (gammaUniformInverseLog η) =
      dslope (deriv (fun η => exp (gammaUniformInverseLog η))) 0 η-1 := by
  let f : ℂ → ℂ := fun η => exp (gammaUniformInverseLog η)
  have hD1 : deriv f 0 = 1 := by
    simpa [gammaUniformAlpha, f, iteratedDeriv_one] using gammaUniformAlpha_one
  have hD2 : deriv (deriv f) 0 = 2/3 := by
    have h := gammaUniformAlpha_two
    norm_num [gammaUniformAlpha, iteratedDeriv_succ, iteratedDeriv_one] at h
    change deriv (deriv f) 0 / 2 = 1/3 at h
    linear_combination 2*h
  by_cases hη0 : η=0
  · subst η
    simp only [gammaUniformInverseLog_spec.1, gammaUniformC, ↓reduceIte, dslope_same]
    change -(1:ℂ)/3 = deriv (deriv f) 0-1
    rw [hD2]
    norm_num
  have hs := gammaUniformInverseLog_spec.2.2 η hη
  have hw0 : gammaUniformInverseLog η ≠ 0 := by
    intro hw0
    have h := hs.2.2
    rw [hw0, gammaUniformEta_normalization.2] at h
    exact hη0 h.symm
  have hE := IncompleteGammaUniform.exp_sub_one_ne_zero hs.2.1 hw0
  have hode := deriv_exp_gammaUniformInverseLog_mul_sub_one hη
  change deriv f η*(f η-1) = η*f η at hode
  rw [gammaUniformC, ite_eq_right hw0, hs.2.2]
  change 1/(f η-1)-1/η = dslope (deriv f) 0 η-1
  rw [dslope_of_ne _ hη0, slope_def_field, hD1, sub_zero]
  change f η-1 ≠ 0 at hE
  field_simp [hη0, hE]
  linear_combination -hode

/-- The zeroth uniform coefficient is holomorphic in `η` on the full Maclaurin disk. -/
theorem IncompleteGammaUniform.differentiableOn_gammaUniformC_zero_comp :
    DifferentiableOn ℂ (fun η => gammaUniformC 0 (gammaUniformInverseLog η))
      (Metric.ball 0 (2*Real.sqrt π)) := by
  have hd : DifferentiableOn ℂ (fun η => exp (gammaUniformInverseLog η))
      (Metric.ball 0 (2*Real.sqrt π)) := by
    intro z hz
    exact ((gammaUniformInverseLog_spec.2.2 z (by simpa using hz)).1.cexp).differentiableWithinAt
  have hdd : DifferentiableOn ℂ (deriv (fun η => exp (gammaUniformInverseLog η)))
      (Metric.ball 0 (2*Real.sqrt π)) := by
    intro z hz
    exact ((hd.analyticOnNhd Metric.isOpen_ball).deriv z hz).differentiableAt.differentiableWithinAt
  have h := ((differentiableOn_dslope (Metric.ball_mem_nhds (0:ℂ)
    (show 0 < 2*Real.sqrt π by positivity))).mpr hdd).sub_const 1
  exact h.congr fun η hη =>
    IncompleteGammaUniform.gammaUniformC_zero_comp_eq_dslope (by simpa using hη)

/-- The Maclaurin expansion of the zeroth uniform coefficient converges throughout
`‖η‖ < 2√π` (DLMF 8.12.11, `k = 0`). -/
theorem gammaUniformC_maclaurin_zero {η : ℂ} (hη : ‖η‖ < 2*Real.sqrt π) :
    HasSum (fun n : ℕ => gammaUniformD 0 n*η^n)
      (gammaUniformC 0 (gammaUniformInverseLog η)) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    IncompleteGammaUniform.differentiableOn_gammaUniformC_zero_comp
    (by simpa using hη)
  convert h using 1
  funext n
  simp only [gammaUniformD, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The constant Maclaurin coefficient of `c₀` is `-1/3`. -/
theorem gammaUniformD_zero_zero : gammaUniformD 0 0 = -1/3 := by
  simp [gammaUniformD, gammaUniformInverseLog_spec.1, gammaUniformC]

/-- The positive-degree Maclaurin coefficients of `c₀` are determined by the inverse λ
series (DLMF 8.12.12, first row). -/
theorem gammaUniformD_zero_succ (n : ℕ) :
    gammaUniformD 0 (n+1) = (n+3)*gammaUniformAlpha (n+3) := by
  let f : ℂ → ℂ := fun η => exp (gammaUniformInverseLog η)
  let G : ℂ → ℂ := fun η => gammaUniformC 0 (gammaUniformInverseLog η)
  have hf : AnalyticAt ℂ f 0 := by
    have hd : DifferentiableOn ℂ f (Metric.ball 0 (2*Real.sqrt π)) := by
      intro z hz
      exact ((gammaUniformInverseLog_spec.2.2 z (by simpa using hz)).1.cexp).differentiableWithinAt
    exact hd.analyticOnNhd Metric.isOpen_ball 0 (by simp; positivity)
  have hG : AnalyticAt ℂ G 0 :=
    IncompleteGammaUniform.differentiableOn_gammaUniformC_zero_comp.analyticOnNhd
      Metric.isOpen_ball 0
      (by simp; positivity)
  have hD1 : deriv f 0 = 1 := by
    simpa [gammaUniformAlpha, f, iteratedDeriv_one] using gammaUniformAlpha_one
  have he : (fun η => η*G η) =ᶠ[𝓝 (0:ℂ)] fun η => deriv f η-1-η := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ)
      (show 0 < 2*Real.sqrt π by positivity)] with η hη
    have h := sub_smul_dslope (deriv f) 0 η
    rw [sub_zero, smul_eq_mul, hD1] at h
    have hg := IncompleteGammaUniform.gammaUniformC_zero_comp_eq_dslope (by simpa using hη)
    change G η = dslope (deriv f) 0 η-1 at hg
    rw [hg]
    linear_combination h
  have h := he.iteratedDeriv_eq (n+2)
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ => z) (g := G) contDiffAt_id hG.contDiffAt,
    iteratedDeriv_fun_sub (f := fun z => deriv f z-1) (g := fun z : ℂ => z)
      (hf.deriv.sub analyticAt_const).contDiffAt contDiffAt_id,
    iteratedDeriv_fun_sub (f := deriv f) (g := fun _ : ℂ => 1)
      hf.deriv.contDiffAt contDiffAt_const] at h
  simp only [iteratedDeriv_fun_id_zero, iteratedDeriv_const] at h
  have hn1 : n+2 ≠ 1 := by omega
  have hm : n+2-1 = n+1 := by omega
  simp [hn1, mul_ite, ite_mul, Finset.sum_ite_eq', hm] at h
  rw [← iteratedDeriv_succ'] at h
  change iteratedDeriv (n+1) G 0 / ((n+1).factorial:ℂ) =
    (n+3)*(iteratedDeriv (n+3) f 0 / ((n+3).factorial:ℂ))
  have hfac : ((n+3).factorial:ℂ) =
      (n+3)*(n+2)*((n+1).factorial:ℂ) := by
    rw [show n+3=(n+1+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [← h, hfac]
  have hn2 : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have hn3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  field_simp [hn2, hn3]

/-- DLMF 8.12.14: the printed coefficients of the inverse series,
`α₃, …, α₈ = 1/36, -1/270, 1/4320, 1/17010, -139/5443200, 1/204120`. -/
@[dlmf 8.12.E14]
theorem gammaUniformAlpha_printed  :
    ∀ n < 6, gammaUniformAlpha
        (n+3)=([1/36, -1/270, 1/4320, 1/17010, -139/5443200, 1/204120] : List ℂ)[n]! := by
  have hode := @deriv_exp_gammaUniformInverseLog_mul_sub_one
  let f : ℂ → ℂ := fun η => exp (gammaUniformInverseLog η)
  have hd : DifferentiableOn ℂ f (Metric.ball 0 (2*Real.sqrt π)) := by
    intro z hz
    exact ((gammaUniformInverseLog_spec.2.2 z (by simpa using hz)).1.cexp).differentiableWithinAt
  have ha : AnalyticAt ℂ f 0 := hd.analyticOnNhd Metric.isOpen_ball 0 (by
    simpa using (show (0:ℝ) < 2*Real.sqrt π by positivity))
  have hzero : f 0 = 1 := by simp [f, gammaUniformInverseLog_spec.1]
  have hone : deriv f 0 = 1 := by
    have h := (gammaUniformInverseLog_spec.2.2 0 (by simp; positivity)).1.hasDerivAt.cexp
    simpa only [gammaUniformInverseLog_spec.1, gammaUniformInverseLog_spec.2.1,
      Complex.exp_zero, mul_one] using h.deriv
  have he : (fun z => deriv f z * (f z - 1)) =ᶠ[𝓝 0] fun z => z*f z := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ) < 2*Real.sqrt π by positivity)] with z hz
    exact hode (by simpa using hz)
  have hrec (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℂ)*iteratedDeriv (i+1) f 0 *
        (iteratedDeriv (n-i) f 0 - if n-i=0 then 1 else 0)) =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ)*(if i=1 then 1 else 0)*
        iteratedDeriv (n-i) f 0 := by
    have h := he.iteratedDeriv_eq n
    rw [iteratedDeriv_fun_mul (f := deriv f) (g := fun z => f z - 1)
      ha.deriv.contDiffAt (ha.sub analyticAt_const).contDiffAt,
      iteratedDeriv_fun_mul (f := fun z => z) (g := f) contDiffAt_id ha.contDiffAt] at h
    simpa only [← iteratedDeriv_succ', iteratedDeriv_fun_sub ha.contDiffAt contDiffAt_const,
      iteratedDeriv_const, iteratedDeriv_fun_id_zero] using h
  have h0 : iteratedDeriv 0 f 0 = 1 := hzero
  have h1 : iteratedDeriv 1 f 0 = 1 := by simpa only [iteratedDeriv_one] using hone
  have h2 : iteratedDeriv 2 f 0 = 2/3 := by
    have h := hrec 2
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1] at h
    linear_combination h/3
  have h3 : iteratedDeriv 3 f 0 = 1/6 := by
    have h := hrec 3
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2] at h
    linear_combination h/4
  have h4 : iteratedDeriv 4 f 0 = -4/45 := by
    have h := hrec 4
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3] at h
    linear_combination h/5
  have h5 : iteratedDeriv 5 f 0 = 1/36 := by
    have h := hrec 5
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4] at h
    linear_combination h/6
  have h6 : iteratedDeriv 6 f 0 = 8/189 := by
    have h := hrec 6
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5] at h
    linear_combination h/7
  have h7 : iteratedDeriv 7 f 0 = -139/1080 := by
    have h := hrec 7
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6] at h
    linear_combination h/8
  have h8 : iteratedDeriv 8 f 0 = 16/81 := by
    have h := hrec 8
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6, h7] at h
    linear_combination h/9
  dsimp only [f] at h3 h4 h5 h6 h7 h8
  intro n hn
  interval_cases n <;> norm_num [gammaUniformAlpha, h3, h4, h5, h6, h7, h8, Nat.factorial]

end DLMF.Confluent
