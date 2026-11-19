/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.UniformAsymptotics
public import DLMF.Gamma.SaddleCoefficients
import DLMFMathlib.Analysis.Analytic.GaussianTransport
import DLMFMathlib.Analysis.Complex.IteratedDeriv

/-!
# Gamma transition coordinates and analytic uniform coefficients

The signed positive-real Gamma saddle coordinate agrees with the canonical complex
logarithmic coordinate. The inverse λ coordinate has Gaussian coefficients equal
to the Stirling coefficients. Their reciprocal convolution makes every central
singularity of the uniform coefficient recurrence removable.

The coefficients are analytic on the full inverse-coordinate disk `‖η‖ < 2√π`.
Their Maclaurin series and coefficient recurrence are DLMF 8.12.11–8.12.12; the exact
first six central values are DLMF 8.12.17. The real-coordinate identities correspond
to Temme, *Special Functions* (1996), Chapter 11, equations (11.21)–(11.24),
pages 283–286.

Mathlib supplies the inverse-function theorem, differentiation under scalar
restriction and analytic Taylor series. The generic Gaussian transport API gives
the exact derivative cancellation from the reciprocal Stirling convolution.

## Main results

* `Real.gammaTransitionEta_strictMonoOn_bijOn`: the positive-ray real coordinate.
* `gammaUniformC_real_coordinate_succ`: the real-coordinate coefficient recurrence.
* `IncompleteGammaUniform.analyticAt_gammaUniformC_zero`: complex central analyticity.
* `analyticAt_gammaUniformC_real_coordinate_zero`: real central analyticity.
* `gammaUniformC_maclaurin`: convergence throughout the full Maclaurin disk.
* `gammaUniformD_recurrence`: the exact two-index coefficient recurrence.
* `gammaUniformC_at_zero_printed`: the first six exact central coefficients.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology ContDiff

namespace DLMF.Confluent

/-- The real signed saddle coordinate on the positive gamma argument ratio.
Temme (11.21)–(11.22), synopsis TEM-11-07. -/
@[expose]
def Real.gammaTransitionEta (lam : ℝ) : ℝ :=
  (if lam < 1 then -1 else 1) * _root_.Real.sqrt (2 * (lam - 1 - _root_.Real.log lam))

/-- The inverse of the increasing real gamma transition coordinate.
Temme Exercise 11.4, synopsis TEM-11-07. -/
@[expose]
def Real.gammaTransitionInverse (η : ℝ) : ℝ :=
  Classical.epsilon (fun lam : ℝ => 0 < lam ∧ Real.gammaTransitionEta lam = η)

/-- The defining signed coordinate. -/
theorem Real.gammaTransitionEta_def (lam : ℝ) :
    Real.gammaTransitionEta lam =
      (if lam < 1 then -1 else 1) * _root_.Real.sqrt
        (2 * (lam - 1 - _root_.Real.log lam)) := rfl

/-- The defining inverse choice, used only through its positive-parameter specification. -/
theorem Real.gammaTransitionInverse_def (η : ℝ) :
    Real.gammaTransitionInverse η =
      Classical.epsilon (fun lam : ℝ => 0 < lam ∧ Real.gammaTransitionEta lam = η) := rfl

/-- The signed transition coordinate is the real Gamma saddle coordinate. -/
theorem Real.gammaTransitionEta_eq_gammaSaddleCoordinate :
    Real.gammaTransitionEta = DLMF.Gamma.Real.gammaSaddleCoordinate := by
  funext t
  rw [Real.gammaTransitionEta_def, DLMF.Gamma.Real.gammaSaddleCoordinate_def]
  congr 3
  ring

/-- Both inverse choices use the same positive real saddle coordinate. -/
theorem Real.gammaTransitionInverse_eq_gammaSaddleInverse :
    Real.gammaTransitionInverse = DLMF.Gamma.Real.gammaSaddleInverse := by
  funext u
  rw [Real.gammaTransitionInverse_def, DLMF.Gamma.Real.gammaSaddleInverse_def,
    Real.gammaTransitionEta_eq_gammaSaddleCoordinate]

/-- The coordinate increases bijectively from the positive ray onto the real line.
Temme (11.21)–(11.22), Exercise 11.4, synopsis TEM-11-07. -/
theorem Real.gammaTransitionEta_strictMonoOn_bijOn :
    StrictMonoOn Real.gammaTransitionEta (Ioi 0) ∧
      BijOn Real.gammaTransitionEta (Ioi 0) univ := by
  rw [Real.gammaTransitionEta_eq_gammaSaddleCoordinate]
  exact DLMF.Gamma.Real.gammaSaddleCoordinate_strictMonoOn_bijOn

/-- The inverse has its genuine positive real coordinate value.
Temme Exercise 11.4, synopsis TEM-11-07. -/
theorem Real.gammaTransitionInverse_spec (η : ℝ) :
    0 < Real.gammaTransitionInverse η ∧
      Real.gammaTransitionEta (Real.gammaTransitionInverse η) = η := by
  exact Classical.epsilon_spec
    (Real.gammaTransitionEta_strictMonoOn_bijOn.2.surjOn (mem_univ η))

/-- The canonical logarithmic branch agrees with the signed real coordinate.
Temme (11.21)–(11.22), synopsis TEM-11-07. -/
theorem gammaUniformEtaOnLog_ofReal {lam : ℝ} (hlam : 0 < lam) :
    gammaUniformEtaOnLog (_root_.Real.log lam) = (Real.gammaTransitionEta lam : ℂ) := by
  rw [Real.gammaTransitionEta_eq_gammaSaddleCoordinate]
  simpa only [Complex.ofReal_log hlam.le] using
    (DLMF.Gamma.Real.gammaSaddleCoordinate_eq_gammaUniformEtaOnLog hlam).symm

/-- The inverse is analytic at the central transition.
Temme Exercise 11.4, synopsis TEM-11-07. -/
theorem Real.analyticAt_gammaTransitionInverse_zero :
    AnalyticAt ℝ Real.gammaTransitionInverse 0 := by
  rw [Real.gammaTransitionInverse_eq_gammaSaddleInverse]
  exact DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero

/-- The inverse central value and first derivative.
Temme Exercise 11.4, synopsis TEM-11-07. -/
theorem Real.gammaTransitionInverse_zero_hasDerivAt :
    Real.gammaTransitionInverse 0 = 1 ∧ HasDerivAt Real.gammaTransitionInverse 1 0 := by
  rw [Real.gammaTransitionInverse_eq_gammaSaddleInverse]
  exact ⟨(DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2,
    DLMF.Gamma.Real.hasDerivAt_gammaSaddleInverse_zero⟩

/-- Every uniform coefficient is holomorphic off the central point in the zero-free strip. -/
theorem IncompleteGammaUniform.analyticAt_gammaUniformC_of_ne_zero (n : ℕ) {w : ℂ}
    (hw : w ∈ IncompleteGammaUniform.strip) (hw0 : w ≠ 0) :
    AnalyticAt ℂ (gammaUniformC n) w := by
  have he : exp w - 1 ≠ 0 :=
    IncompleteGammaUniform.exp_sub_one_ne_zero hw hw0
  induction n with
  | zero =>
    have ha : AnalyticAt ℂ (fun v => 1 / (exp v - 1) - 1 / gammaUniformEtaOnLog v) w :=
      ((analyticAt_const.div (analyticAt_id.cexp.sub analyticAt_const) he).sub
      (analyticAt_const.div (IncompleteGammaUniform.gammaUniformEta_analyticOnNhd w hw)
        (IncompleteGammaUniform.gammaUniformEta_ne_zero hw hw0)))
    apply ha.congr
    filter_upwards [eventually_ne_nhds hw0] with v hv
    simp only [gammaUniformC, hv, ↓reduceIte]
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun v => deriv (gammaUniformC n) v / (exp v - 1) +
        (-1 : ℂ) ^ (n + 1) * gammaStirlingCoeff (n + 1) / (exp v - 1)) w :=
      (ih.deriv.div (analyticAt_id.cexp.sub analyticAt_const) he).add
      (analyticAt_const.div (analyticAt_id.cexp.sub analyticAt_const) he)
    apply ha.congr
    filter_upwards [eventually_ne_nhds hw0] with v hv
    simp only [gammaUniformC, hv, ↓reduceIte]

/-- The full coefficient recursion in the actual real transition variable.
Temme (11.23)–(11.24), synopsis TEM-11-07. -/
theorem gammaUniformC_real_coordinate_succ (n : ℕ) {η : ℝ} (hη : η ≠ 0) :
    gammaUniformC (n + 1) (_root_.Real.log (Real.gammaTransitionInverse η)) =
      (-1 : ℂ) ^ (n + 1) * gammaStirlingCoeff (n + 1) /
        (Real.gammaTransitionInverse η - 1) +
      deriv (fun u : ℝ => gammaUniformC n
        (_root_.Real.log (Real.gammaTransitionInverse u))) η / η := by
  have ht := Real.gammaTransitionInverse_spec η
  have ht1 : Real.gammaTransitionInverse η ≠ 1 := by
    intro he
    have hc := ht.2
    rw [he, Real.gammaTransitionEta_eq_gammaSaddleCoordinate,
      DLMF.Gamma.Real.gammaSaddleCoordinate_one] at hc
    exact hη hc.symm
  have hw0 : (_root_.Real.log (Real.gammaTransitionInverse η) : ℂ) ≠ 0 := by
    exact_mod_cast _root_.Real.log_ne_zero_of_pos_of_ne_one ht.1 ht1
  have hw : (_root_.Real.log (Real.gammaTransitionInverse η) : ℂ) ∈
      IncompleteGammaUniform.strip := by
    simpa only [IncompleteGammaUniform.strip, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero] using
      _root_.Real.two_pi_pos
  have hi : HasDerivAt Real.gammaTransitionInverse
      (η * Real.gammaTransitionInverse η / (Real.gammaTransitionInverse η - 1)) η := by
    rw [Real.gammaTransitionInverse_eq_gammaSaddleInverse]
    exact DLMF.Gamma.Real.hasDerivAt_gammaSaddleInverse_of_ne_zero hη
  have hl := (_root_.Real.hasDerivAt_log ht.1.ne').comp η hi
  have hd := (IncompleteGammaUniform.analyticAt_gammaUniformC_of_ne_zero n hw hw0)
    |>.differentiableAt.hasDerivAt.comp_ofReal
  have hc := hd.scomp η hl
  simp only [Function.comp_def] at hc
  rw [hc.deriv]
  simp only [gammaUniformC, hw0, ↓reduceIte]
  rw [← Complex.ofReal_exp, _root_.Real.exp_log ht.1]
  simp only [Complex.real_smul]
  push_cast
  have ht0 : (Real.gammaTransitionInverse η : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have ht10 : (Real.gammaTransitionInverse η : ℂ) - 1 ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr ht1
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  field_simp [ht0, ht10, hη0]
  ring

/-- The canonical inverse logarithmic coordinate is analytic throughout the disk
`‖η‖ < 2√π`. -/
theorem IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog :
    AnalyticOnNhd ℂ gammaUniformInverseLog (Metric.ball 0 (2 * Real.sqrt π)) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  exact (gammaUniformInverseLog_spec.2.2 z (by simpa using hz)).1.differentiableWithinAt

/-- The normalized inverse logarithmic coordinate is a left inverse of the
transition map in a neighborhood of the origin. -/
theorem IncompleteGammaUniform.eventuallyEq_gammaUniformInverseLog_comp_eta :
    (fun w => gammaUniformInverseLog (gammaUniformEtaOnLog w)) =ᶠ[𝓝 (0 : ℂ)] id := by
  obtain ⟨f, _, _, _, hl, _⟩ :=
    IncompleteGammaUniform.gammaUniformEta_exists_local_inverse
  have hi : ContinuousAt gammaUniformInverseLog 0 :=
    (gammaUniformInverseLog_spec.2.2 0 (by simp; positivity)).1.continuousAt
  have hi0 : Tendsto gammaUniformInverseLog (𝓝 0) (𝓝 0) := by
    simpa only [gammaUniformInverseLog_spec.1] using hi.tendsto
  have he : f =ᶠ[𝓝 (0 : ℂ)] gammaUniformInverseLog := by
    filter_upwards [hi0.eventually hl, Metric.ball_mem_nhds (0 : ℂ)
      (show 0 < 2 * Real.sqrt π by positivity)] with z hz hb
    rw [(gammaUniformInverseLog_spec.2.2 z (by simpa using hb)).2.2] at hz
    exact hz
  have hη : Tendsto gammaUniformEtaOnLog (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [gammaUniformEta_normalization.2] using
      gammaUniformEta_normalization.1.continuousAt.tendsto
  filter_upwards [he.comp_tendsto hη, hl] with w hw hwl
  exact hw.symm.trans hwl

/-- The exponential inverse logarithmic coordinate restricts near zero to the
canonical positive real Gamma saddle inverse. -/
theorem IncompleteGammaUniform.eventuallyEq_exp_gammaUniformInverseLog_ofReal :
    (fun u : ℝ => exp (gammaUniformInverseLog u)) =ᶠ[𝓝 0]
      (fun u : ℝ => (DLMF.Gamma.Real.gammaSaddleInverse u : ℂ)) := by
  let g := DLMF.Gamma.Real.gammaSaddleInverse
  have hg0 : g 0 = 1 := (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2
  have hg : ContinuousAt g 0 :=
    DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero.continuousAt
  have hw : Tendsto (fun u : ℝ => (Real.log (g u) : ℂ)) (𝓝 0) (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (by simpa only [hg0] using one_ne_zero)).comp hg)).tendsto
    simpa only [Function.comp_def, hg0, Real.log_one, Complex.ofReal_zero] using hh
  filter_upwards
      [IncompleteGammaUniform.eventuallyEq_gammaUniformInverseLog_comp_eta.comp_tendsto hw]
      with u hu
  have hgu := DLMF.Gamma.Real.gammaSaddleInverse_spec u
  have hη : gammaUniformEtaOnLog (Real.log (g u)) = (u : ℂ) := by
    rw [gammaUniformEtaOnLog_ofReal hgu.1,
      Real.gammaTransitionEta_eq_gammaSaddleCoordinate, hgu.2.1]
  dsimp only [Function.comp_def, id_eq] at hu
  rw [hη] at hu
  rw [hu, ← Complex.ofReal_exp, Real.exp_log hgu.1]

/-- Every central derivative of the complex inverse λ coordinate is the real
Gamma saddle derivative included into `ℂ`. -/
theorem IncompleteGammaUniform.iteratedDeriv_exp_gammaUniformInverseLog_zero (m : ℕ) :
    iteratedDeriv m (fun z => exp (gammaUniformInverseLog z)) 0 =
      ((iteratedDeriv m DLMF.Gamma.Real.gammaSaddleInverse 0 : ℝ) : ℂ) := by
  have hb : (0 : ℂ) ∈ Metric.ball 0 (2 * Real.sqrt π) := by simp; positivity
  have hr := Complex.iteratedDeriv_comp_ofReal_of_differentiableOn Metric.isOpen_ball
    (IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog.cexp.differentiableOn) m hb
  simp only [Complex.ofReal_zero] at hr
  rw [← hr]
  rw [IncompleteGammaUniform.eventuallyEq_exp_gammaUniformInverseLog_ofReal.iteratedDeriv_eq m]
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left
    (DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero.contDiffAt
      (n := (m : ℕ∞ω))) (show (m : ℕ∞ω) ≤ m by rfl)
  have hh := congrArg (fun p => p (fun _ => (1 : ℝ))) h
  simpa only [← iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Complex.ofRealCLM_apply, Function.comp_def] using hh

/-- The Gamma inverse admits analytic transport coefficients whose central
derivatives are the alternating Stirling coefficients. -/
theorem IncompleteGammaUniform.exists_gammaUniform_transport :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, AnalyticAt ℂ (F n) 0) ∧
      F 0 = (fun z => dslope (deriv (fun η => exp (gammaUniformInverseLog η))) 0 z - 1) ∧
      ∀ n : ℕ, (∀ z : ℂ, F (n + 1) z = dslope (deriv (F n)) 0 z +
        (-1 : ℂ) ^ (n + 1) * gammaStirlingCoeff (n + 1) * F 0 z) ∧
        deriv (F n) 0 = (-1 : ℂ) ^ n * gammaStirlingCoeff (n + 1) := by
  have hb : (0 : ℂ) ∈ Metric.ball 0 (2 * Real.sqrt π) := by simp; positivity
  apply (IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog.cexp 0 hb)
    |>.exists_gaussian_transport
    (by simpa only [gammaUniformAlpha, iteratedDeriv_one, Nat.factorial_one,
      Nat.cast_one, div_one] using gammaUniformAlpha_one) gammaStirlingCoeff
  · intro n
    rw [DLMF.Gamma.gammaStirlingCoeff_eq_gammaSaddleInverse_iteratedDeriv,
      IncompleteGammaUniform.iteratedDeriv_exp_gammaUniformInverseLog_zero]
  · intro n hn
    simpa only [ite_eq_right hn.ne'] using
      DLMF.Gamma.sum_gammaStirlingCoeff_alternating n

/-- Any normalized Gamma transport family agrees near zero with the canonical
coefficients after composition with the transition coordinate. -/
theorem IncompleteGammaUniform.eventuallyEq_gammaUniformC_transport (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, AnalyticAt ℂ (F n) 0)
    (hF0 : F 0 = (fun z => dslope (deriv (fun η => exp (gammaUniformInverseLog η))) 0 z - 1))
    (hFs : ∀ n : ℕ, (∀ z : ℂ, F (n + 1) z = dslope (deriv (F n)) 0 z +
      (-1 : ℂ) ^ (n + 1) * gammaStirlingCoeff (n + 1) * F 0 z) ∧
      deriv (F n) 0 = (-1 : ℂ) ^ n * gammaStirlingCoeff (n + 1)) :
    ∀ n : ℕ, gammaUniformC n =ᶠ[𝓝 (0 : ℂ)]
      (fun w => F n (gammaUniformEtaOnLog w)) := by
  have hη : AnalyticAt ℂ gammaUniformEtaOnLog 0 :=
    IncompleteGammaUniform.gammaUniformEta_analyticOnNhd 0
      IncompleteGammaUniform.zero_mem_strip
  have hη0 := gammaUniformEta_normalization.2
  have hηcont : Tendsto gammaUniformEtaOnLog (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [hη0] using hη.continuousAt.tendsto
  have hball : ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖gammaUniformEtaOnLog w‖ < 2 * Real.sqrt π :=
    hηcont.eventually (Metric.ball_mem_nhds (0 : ℂ)
      (show 0 < 2 * Real.sqrt π by positivity)) |>.mono
      (fun w hw => by simpa using hw)
  have hstrip : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ IncompleteGammaUniform.strip :=
    IncompleteGammaUniform.strip_isOpen.mem_nhds IncompleteGammaUniform.zero_mem_strip
  intro n
  induction n with
  | zero =>
    filter_upwards
        [IncompleteGammaUniform.eventuallyEq_gammaUniformInverseLog_comp_eta, hball] with w hw hb
    simpa only [hw, hF0, id_eq] using
      IncompleteGammaUniform.gammaUniformC_zero_comp_eq_dslope hb
  | succ n ih =>
    let a : ℂ := (-1) ^ (n + 1) * gammaStirlingCoeff (n + 1)
    have hbase : gammaUniformC 0 =ᶠ[𝓝 (0 : ℂ)]
        (fun w => F 0 (gammaUniformEtaOnLog w)) := by
      filter_upwards
        [IncompleteGammaUniform.eventuallyEq_gammaUniformInverseLog_comp_eta, hball] with w hw hb
      simpa only [hw, hF0, id_eq] using
        IncompleteGammaUniform.gammaUniformC_zero_comp_eq_dslope hb
    have hderiv : deriv (gammaUniformC n) =ᶠ[𝓝 (0 : ℂ)]
        deriv (fun w => F n (gammaUniformEtaOnLog w)) := ih.deriv
    have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 →
        deriv (gammaUniformC n) w / (exp w - 1) + a / (exp w - 1) =
          F (n + 1) (gammaUniformEtaOnLog w) := by
      filter_upwards [hderiv, hbase, hstrip,
        hηcont.eventually (hF n).eventually_analyticAt] with w hd hb hs hFn hw
      have he := IncompleteGammaUniform.exp_sub_one_ne_zero hs hw
      have hn := IncompleteGammaUniform.gammaUniformEta_ne_zero hs hw
      have hc := hFn.differentiableAt.hasDerivAt.comp w (gammaUniformEta_derivative hs hw)
      simp only [Function.comp_def] at hc
      rw [hd, hc.deriv, (hFs n).1]
      rw [dslope_of_ne _ hn, slope_def_field]
      have hz := (hFs n).2
      have ha : deriv (F n) 0 = -a := by
        dsimp only [a]
        rw [hz, pow_succ]
        ring
      have hb' : F 0 (gammaUniformEtaOnLog w) =
          1 / (exp w - 1) - 1 / gammaUniformEtaOnLog w := by
        rw [← hb]
        simp only [gammaUniformC, hw, ↓reduceIte]
      rw [ha, hb']
      dsimp only [a]
      field_simp [he, hn]
      ring
    have han : AnalyticAt ℂ (fun w => F (n + 1) (gammaUniformEtaOnLog w)) 0 := by
      exact ((hF (n + 1)).comp_of_eq hη hη0)
    have hlim : Tendsto (fun w => deriv (gammaUniformC n) w / (exp w - 1) +
        a / (exp w - 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (F (n + 1) 0)) := by
      have ht : Tendsto (fun w => F (n + 1) (gammaUniformEtaOnLog w))
          (𝓝[≠] (0 : ℂ)) (𝓝 (F (n + 1) 0)) := by
        simpa only [hη0] using
          han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply ht.congr'
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with w hw hn
      exact (hw hn).symm
    have hv : gammaUniformC (n + 1) 0 = F (n + 1) 0 := by
      simpa only [gammaUniformC, ↓reduceIte, a] using hlim.limUnder_eq
    filter_upwards [hnear] with w hw
    by_cases h0 : w = 0
    · simpa only [h0, hη0] using hv
    · simpa only [gammaUniformC, h0, ↓reduceIte, a] using hw h0

/-- Every central coefficient singularity is removable as a complex analytic germ. -/
theorem IncompleteGammaUniform.analyticAt_gammaUniformC_zero (n : ℕ) :
    AnalyticAt ℂ (gammaUniformC n) 0 := by
  obtain ⟨F, hF, hF0, hFs⟩ := IncompleteGammaUniform.exists_gammaUniform_transport
  have hη := IncompleteGammaUniform.gammaUniformEta_analyticOnNhd 0
    IncompleteGammaUniform.zero_mem_strip
  exact ((hF n).comp_of_eq hη gammaUniformEta_normalization.2).congr
    (IncompleteGammaUniform.eventuallyEq_gammaUniformC_transport F hF hF0 hFs n).symm

/-- Every apparent central coefficient singularity is removable and analytic.
Temme (11.23)–(11.24), synopsis TEM-11-07. -/
theorem analyticAt_gammaUniformC_real_coordinate_zero (n : ℕ) :
    AnalyticAt ℝ (fun η : ℝ => gammaUniformC n
      (_root_.Real.log (Real.gammaTransitionInverse η))) 0 := by
  rw [Real.gammaTransitionInverse_eq_gammaSaddleInverse]
  have hg := DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero
  have hg0 := (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2
  have hl : AnalyticAt ℝ (fun u => Real.log (DLMF.Gamma.Real.gammaSaddleInverse u)) 0 :=
    hg.log (by simpa only [hg0] using (zero_lt_one : (0 : ℝ) < 1))
  have hw := (Complex.ofRealCLM.analyticAt _).comp hl
  exact ((IncompleteGammaUniform.analyticAt_gammaUniformC_zero n).restrictScalars (𝕜 := ℝ))
    |>.comp_of_eq hw (by simp only [hg0,
    Real.log_one, Complex.ofReal_zero])

/-- Every uniform coefficient is analytic in the inverse transition variable
throughout the full Maclaurin disk. -/
theorem IncompleteGammaUniform.analyticOnNhd_gammaUniformC_comp (n : ℕ) :
    AnalyticOnNhd ℂ (fun η => gammaUniformC n (gammaUniformInverseLog η))
      (Metric.ball 0 (2 * Real.sqrt π)) := by
  intro z hz
  have hs := gammaUniformInverseLog_spec.2.2 z (by simpa using hz)
  have hc : AnalyticAt ℂ (gammaUniformC n) (gammaUniformInverseLog z) := by
    by_cases h0 : gammaUniformInverseLog z = 0
    · rw [h0]
      exact IncompleteGammaUniform.analyticAt_gammaUniformC_zero n
    · exact IncompleteGammaUniform.analyticAt_gammaUniformC_of_ne_zero n hs.2.1 h0
  exact hc.comp (IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog z hz)

/-- The series with terms `(fun n : ℕ => gammaUniformD k n*η^n)` converges to `(gammaUniformC k
(gammaUniformInverseLog η))`. -/
@[dlmf 8.12.E11]
theorem gammaUniformC_maclaurin (k : ℕ) {η : ℂ} (hη : ‖η‖ < 2*Real.sqrt π) :
    HasSum (fun n : ℕ => gammaUniformD k n*η^n) (gammaUniformC k (gammaUniformInverseLog η)) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    (IncompleteGammaUniform.analyticOnNhd_gammaUniformC_comp k).differentiableOn
    (by simpa using hη)
  convert h using 1
  funext n
  simp only [gammaUniformD, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Estimate under the stated parameter and domain assumptions: `gammaUniformD 0 0 = -1/3 ∧ (1 ≤ n
→ gammaUniformD 0 n=(n+2)*gammaUniformAlpha (n+2)) ∧ gammaUniformD (k+1) n=(-1 :
ℂ)^(k+1)*gammaStirlingCoeff (k+1)*gammaUniformD 0 n+(n+2)*gammaUniformD k (n+2)`. -/
@[dlmf 8.12.E12]
theorem gammaUniformD_recurrence (k n : ℕ) :
    gammaUniformD 0 0 = -1/3 ∧ (1 ≤ n → gammaUniformD 0 n=(n+2)*gammaUniformAlpha (n+2)) ∧
        gammaUniformD (k+1) n=(-1 : ℂ)^(k+1)*gammaStirlingCoeff (k+1)*gammaUniformD 0
        n+(n+2)*gammaUniformD k (n+2) := by
  refine ⟨gammaUniformD_zero_zero, ?_, ?_⟩
  · intro hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    convert gammaUniformD_zero_succ r using 1
    push_cast
    ring
  · obtain ⟨F, hF, hF0, hFs⟩ := IncompleteGammaUniform.exists_gammaUniform_transport
    have hi : Tendsto gammaUniformInverseLog (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa only [gammaUniformInverseLog_spec.1] using
        (gammaUniformInverseLog_spec.2.2 0 (by simp; positivity)).1.continuousAt.tendsto
    have hG (j : ℕ) : (fun η => gammaUniformC j (gammaUniformInverseLog η)) =ᶠ[𝓝 0]
        F j := by
      filter_upwards [(IncompleteGammaUniform.eventuallyEq_gammaUniformC_transport
        F hF hF0 hFs j).comp_tendsto hi,
        Metric.ball_mem_nhds (0 : ℂ) (show 0 < 2 * Real.sqrt π by positivity)]
          with z hz hb
      simpa only [Function.comp_def,
        (gammaUniformInverseLog_spec.2.2 z (by simpa using hb)).2.2] using hz
    dsimp only [gammaUniformD]
    rw [(hG (k + 1)).iteratedDeriv_eq n, (hG 0).iteratedDeriv_eq n,
      (hG k).iteratedDeriv_eq (n + 2)]
    have hrec : F (k + 1) = fun z => dslope (deriv (F k)) 0 z +
        (-1 : ℂ) ^ (k + 1) * gammaStirlingCoeff (k + 1) * F 0 z := funext (hFs k).1
    have hT := (hF k).deriv.dslope 0
    have hC : AnalyticAt ℂ (fun z => (-1 : ℂ) ^ (k + 1) * gammaStirlingCoeff (k + 1) *
        F 0 z) 0 := analyticAt_const.mul (hF 0)
    rw [hrec, iteratedDeriv_fun_add hT.contDiffAt hC.contDiffAt,
      iteratedDeriv_const_mul_field]
    have hs := (hF k).deriv.succ_smul_iteratedDeriv_dslope_same n
    rw [nsmul_eq_mul, ← iteratedDeriv_succ'] at hs
    rw [show n + 2 = n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast at hs ⊢
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn1, hn2, hfac]
    linear_combination ((n : ℂ) + 2) * hs

/-- The Stirling coefficients are the normalized odd inverse-coordinate
coefficients appearing in DLMF 8.12.12–8.12.13. -/
theorem gammaStirlingCoeff_eq_gammaUniformAlpha (n : ℕ) :
    gammaStirlingCoeff n = gammaUniformAlpha (2 * n + 1) * (2 * n + 1).factorial /
      (2 ^ n * n.factorial) := by
  rw [DLMF.Gamma.gammaStirlingCoeff_eq_gammaSaddleInverse_iteratedDeriv,
    ← IncompleteGammaUniform.iteratedDeriv_exp_gammaUniformInverseLog_zero, gammaUniformAlpha]
  have hf : ((2 * n + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
  field_simp [hf]

/-- Estimate under the stated parameter and domain assumptions: `∀ n < 6, gammaUniformC n
0=([-1/3,-1/540,25/6048,101/155520,-3184811/3695155200,-2745493/8151736320] : List ℂ)[n]!`. -/
@[dlmf 8.12.E17]
theorem gammaUniformC_at_zero_printed  :
    ∀ n < 6, gammaUniformC n
        0=([-1/3, -1/540, 25/6048, 101/155520, -3184811/3695155200, -2745493/8151736320] :
        List ℂ)[n]! := by
  have hA1 := gammaUniformAlpha_one
  have hA2 : gammaUniformAlpha 2 = 1 / 3 := by
    have h := gammaUniformAlpha_recurrence 0
    norm_num [Finset.sum_range_succ, hA1] at h
    simpa only [neg_div] using h
  have hA3 : gammaUniformAlpha 3 = 1 / 36 := by
    have h := gammaUniformAlpha_recurrence 1
    norm_num [Finset.sum_range_succ, hA1, hA2] at h
    simpa only [neg_div] using h
  have hA4 : gammaUniformAlpha 4 = -1 / 270 := by
    have h := gammaUniformAlpha_recurrence 2
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3] at h
    simpa only [neg_div] using h
  have hA5 : gammaUniformAlpha 5 = 1 / 4320 := by
    have h := gammaUniformAlpha_recurrence 3
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4] at h
    simpa only [neg_div] using h
  have hA6 : gammaUniformAlpha 6 = 1 / 17010 := by
    have h := gammaUniformAlpha_recurrence 4
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5] at h
    simpa only [neg_div] using h
  have hA7 : gammaUniformAlpha 7 = -139 / 5443200 := by
    have h := gammaUniformAlpha_recurrence 5
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5, hA6] at h
    simpa only [neg_div] using h
  have hA8 : gammaUniformAlpha 8 = 1 / 204120 := by
    have h := gammaUniformAlpha_recurrence 6
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5, hA6, hA7] at h
    simpa only [neg_div] using h
  have hA9 : gammaUniformAlpha 9 = -571 / 2351462400 := by
    have h := gammaUniformAlpha_recurrence 7
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8] at h
    simpa only [neg_div] using h
  have hA10 : gammaUniformAlpha 10 = -281 / 1515591000 := by
    have h := gammaUniformAlpha_recurrence 8
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9] at h
    simpa only [neg_div] using h
  have hA11 : gammaUniformAlpha 11 = 163879 / 2172751257600 := by
    have h := gammaUniformAlpha_recurrence 9
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10] at h
    simpa only [neg_div] using h
  have hA12 : gammaUniformAlpha 12 = -5221 / 354648294000 := by
    have h := gammaUniformAlpha_recurrence 10
    norm_num [Finset.sum_range_succ, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11] at h
    simpa only [neg_div] using h
  have hG1 : gammaStirlingCoeff 1 = 1 / 12 := by
    have h := gammaStirlingCoeff_eq_gammaUniformAlpha 1
    norm_num [hA3, Nat.factorial] at h
    simpa only [neg_div] using h
  have hG2 : gammaStirlingCoeff 2 = 1 / 288 := by
    have h := gammaStirlingCoeff_eq_gammaUniformAlpha 2
    norm_num [hA5, Nat.factorial] at h
    simpa only [neg_div] using h
  have hG3 : gammaStirlingCoeff 3 = -139 / 51840 := by
    have h := gammaStirlingCoeff_eq_gammaUniformAlpha 3
    norm_num [hA7, Nat.factorial] at h
    simpa only [neg_div] using h
  have hG4 : gammaStirlingCoeff 4 = -571 / 2488320 := by
    have h := gammaStirlingCoeff_eq_gammaUniformAlpha 4
    norm_num [hA9, Nat.factorial] at h
    simpa only [neg_div] using h
  have hG5 : gammaStirlingCoeff 5 = 163879 / 209018880 := by
    have h := gammaStirlingCoeff_eq_gammaUniformAlpha 5
    norm_num [hA11, Nat.factorial] at h
    simpa only [neg_div] using h
  have hd0 (n : ℕ) : gammaUniformD 0 n =
      if n = 0 then -1 / 3 else (n + 2) * gammaUniformAlpha (n + 2) := by
    by_cases hn : n = 0
    · simpa only [hn, ↓reduceIte] using gammaUniformD_zero_zero
    · simpa only [hn, ↓reduceIte] using (gammaUniformD_recurrence 0 n).2.1 (by omega)
  have hds (k n : ℕ) := (gammaUniformD_recurrence k n).2.2
  have hv (j : ℕ) : gammaUniformC j 0 = gammaUniformD j 0 := by
    simp only [gammaUniformD, gammaUniformInverseLog_spec.1, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
  intro n hn
  interval_cases n <;> rw [hv] <;>
    norm_num [hds, hd0, hG1, hG2, hG3, hG4, hG5,
      hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12]

end DLMF.Confluent
