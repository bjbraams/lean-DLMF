/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaAsymptotics
public import DLMF.IncompleteGamma.BetaRealTransition
public import DLMFMathlib.Analysis.Analytic.QuadraticInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMFMathlib.Algebra.BigOperators.BinomialTransform

/-!
# The beta-to-gamma saddle contour and complete coefficient algorithm

Temme, *Special Functions* (1996), Chapter 11, equations (11.47)–(11.58),
pages 295–297. The inverse branch is fixed at the saddle and continued along the
explicit Hankel deformation. The coefficients are its actual Taylor derivatives;
the exact finite-truncation remainder retains the contour integral and its norm bound.
The local inverse specification follows from the analytic Morse-map theorem after
checking the two phase curvatures and the prescribed real power normalization.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Finset Polynomial
open scoped Topology Real

namespace DLMF.Statistical

/-- The constant matching the beta and gamma saddle phases, Temme (11.48), TEM-11-15. -/
@[expose]
def Real.betaGammaPhaseConstant (μ : ℝ) : ℝ :=
  (1 + μ) * _root_.Real.log (1 + μ) - μ

/-- The principal beta saddle phase, Temme (11.47), synopsis TEM-11-15. -/
@[expose]
def betaGammaBetaPhase (μ : ℝ) (t : ℂ) : ℂ := -log t - μ * log (1 - t)

/-- The principal gamma saddle phase, Temme (11.47), synopsis TEM-11-15. -/
@[expose]
def betaGammaGammaPhase (μ : ℝ) (s : ℂ) : ℂ := s - μ * log s

/-- The branch of the inverse phase map whose real derivative is negative at the saddle.
Temme (11.47)–(11.49), synopsis TEM-11-15. -/
@[expose]
def betaGammaLocalInverse (μ : ℝ) : ℂ → ℂ :=
  analyticSaddleMap (betaGammaBetaPhase μ) (betaGammaGammaPhase μ)
    μ (1 / (1 + μ)) (-((1 + μ) ^ (-(3 / 2 : ℝ)) : ℝ))

/-- The upward Hankel deformation through `μ`, with the removable value at zero
provided by `sinc 0 = 1`. Temme (11.50)–(11.51), synopsis TEM-11-15. -/
@[expose]
def betaGammaHankelPoint (μ θ : ℝ) : ℂ :=
  (μ / _root_.Real.sinc θ : ℝ) * exp (I * θ)

/-- A continuation of the normalized inverse germ along the specified Hankel contour
and positive axis. The principal phase equation and the germ fix its branch.
Temme (11.47)–(11.51), synopsis TEM-11-15. -/
@[expose]
def IsBetaGammaContinuation (μ : ℝ) (t : ℂ → ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧
    (∀ θ ∈ Ioo (-π) π, betaGammaHankelPoint μ θ ∈ U) ∧
    (∀ s : ℝ, 0 < s → (s : ℂ) ∈ U) ∧ AnalyticOnNhd ℂ t U ∧
    (∀ s ∈ U, t s ∈ slitPlane ∧ 1 - t s ∈ slitPlane ∧
      betaGammaBetaPhase μ (t s) = betaGammaGammaPhase μ s +
        Real.betaGammaPhaseConstant μ) ∧
    t =ᶠ[𝓝 (μ : ℂ)] betaGammaLocalInverse μ

/-- The analytic continuation of the normalized saddle inverse.
Only its values and derivatives on the prescribed continuation domain are used.
Temme (11.47)–(11.51), synopsis TEM-11-15. -/
@[expose]
def betaGammaContinuation (μ : ℝ) : ℂ → ℂ :=
  Classical.epsilon (IsBetaGammaContinuation μ)

/-- The pole-subtracted amplitude of the beta-to-gamma contour, filled by its
removable limit at `s=η`. Temme (11.50)–(11.53), synopsis TEM-11-15. -/
@[expose]
def betaGammaAmplitude (μ x : ℝ) (s : ℂ) : ℂ :=
  let η := Real.betaZeta μ x
  let raw := fun z : ℂ => z * (deriv (betaGammaContinuation μ) z /
    (betaGammaContinuation μ z - x) - (z - η)⁻¹)
  if s = η then limUnder (𝓝[≠] s) raw else raw s

/-- The actual Taylor coefficient `h_n=h⁽ⁿ⁾(μ)/n!`.
Temme (11.53), synopsis TEM-11-15. -/
@[expose]
def betaGammaContourCoefficient (n : ℕ) (μ x : ℝ) : ℂ :=
  iteratedDeriv n (betaGammaAmplitude μ x) μ / n.factorial

/-- The explicit falling-factorial polynomial `Φ_n(q)`.
Temme (11.54)–(11.58), synopsis TEM-11-15; the corrected value is `Φ₂=-q`. -/
@[expose]
def betaGammaMomentCoefficient (n : ℕ) (q : ℂ) : ℂ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℂ) * (-q) ^ (n - j) *
    (descPochhammer ℂ j).eval q

/-- The pullback of `e^(ps)s^(-q-1)` times an amplitude along the actual Hankel curve.
Temme (11.50)–(11.58), synopsis TEM-11-15. -/
@[expose]
def betaGammaContourKernel (p q μ : ℝ) (h : ℂ → ℂ) (θ : ℝ) : ℂ :=
  let s := betaGammaHankelPoint μ θ
  exp (p * s) * s ^ (-(q : ℂ) - 1) * h s * deriv (betaGammaHankelPoint μ) θ

/-- The exact transformed prefactor, Temme (11.50), synopsis TEM-11-15. -/
@[expose]
def betaGammaContourPrefactor (p q x : ℝ) : ℂ :=
  (x : ℂ) ^ (p : ℂ) * (1 - x : ℂ) ^ (q : ℂ) *
    exp (p * Real.betaGammaPhaseConstant (q / p))

/-- The defining phase-matching constant. -/
theorem Real.betaGammaPhaseConstant_def (μ : ℝ) :
    Real.betaGammaPhaseConstant μ = (1 + μ) * _root_.Real.log (1 + μ) - μ := rfl

/-- The defining pair of principal saddle phases. -/
theorem betaGammaBetaPhase_def (μ : ℝ) (t : ℂ) :
    betaGammaBetaPhase μ t = -log t - μ * log (1 - t) := rfl

/-- The defining gamma phase. -/
theorem betaGammaGammaPhase_def (μ : ℝ) (s : ℂ) :
    betaGammaGammaPhase μ s = s - μ * log s := rfl

/-- The defining normalized inverse germ. -/
theorem betaGammaLocalInverse_def (μ : ℝ) :
    betaGammaLocalInverse μ = analyticSaddleMap (betaGammaBetaPhase μ)
      (betaGammaGammaPhase μ) μ (1 / (1 + μ))
        (-((1 + μ) ^ (-(3 / 2 : ℝ)) : ℝ)) := rfl

/-- The defining Hankel parametrization, including its removable central value. -/
theorem betaGammaHankelPoint_def (μ θ : ℝ) :
    betaGammaHankelPoint μ θ = (μ / _root_.Real.sinc θ : ℝ) * exp (I * θ) := rfl

/-- Introduction and elimination conditions for the normalized continuation. -/
theorem isBetaGammaContinuation_iff (μ : ℝ) (t : ℂ → ℂ) :
    IsBetaGammaContinuation μ t ↔
      ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧
        (∀ θ ∈ Ioo (-π) π, betaGammaHankelPoint μ θ ∈ U) ∧
        (∀ s : ℝ, 0 < s → (s : ℂ) ∈ U) ∧ AnalyticOnNhd ℂ t U ∧
        (∀ s ∈ U, t s ∈ slitPlane ∧ 1 - t s ∈ slitPlane ∧
          betaGammaBetaPhase μ (t s) = betaGammaGammaPhase μ s +
            Real.betaGammaPhaseConstant μ) ∧
        t =ᶠ[𝓝 (μ : ℂ)] betaGammaLocalInverse μ := Iff.rfl

/-- The defining choice of the normalized analytic continuation. -/
theorem betaGammaContinuation_def (μ : ℝ) :
    betaGammaContinuation μ = Classical.epsilon (IsBetaGammaContinuation μ) := rfl

/-- The defining pole-subtracted amplitude. -/
theorem betaGammaAmplitude_def (μ x : ℝ) (s : ℂ) :
    betaGammaAmplitude μ x s =
      let η := Real.betaZeta μ x
      let raw := fun z : ℂ => z * (deriv (betaGammaContinuation μ) z /
        (betaGammaContinuation μ z - x) - (z - η)⁻¹)
      if s = η then limUnder (𝓝[≠] s) raw else raw s := rfl

/-- The defining Taylor-derivative algorithm. -/
theorem betaGammaContourCoefficient_def (n : ℕ) (μ x : ℝ) :
    betaGammaContourCoefficient n μ x =
      iteratedDeriv n (betaGammaAmplitude μ x) μ / n.factorial := rfl

/-- The defining finite falling-factorial expression. -/
theorem betaGammaMomentCoefficient_def (n : ℕ) (q : ℂ) :
    betaGammaMomentCoefficient n q =
      ∑ j ∈ range (n + 1), (n.choose j : ℂ) * (-q) ^ (n - j) *
        (descPochhammer ℂ j).eval q := rfl

/-- The defining pullback of the Hankel integrand. -/
theorem betaGammaContourKernel_def (p q μ : ℝ) (h : ℂ → ℂ) (θ : ℝ) :
    betaGammaContourKernel p q μ h θ =
      let s := betaGammaHankelPoint μ θ
      exp (p * s) * s ^ (-(q : ℂ) - 1) * h s *
        deriv (betaGammaHankelPoint μ) θ := rfl

/-- The defining transformed prefactor. -/
theorem betaGammaContourPrefactor_def (p q x : ℝ) :
    betaGammaContourPrefactor p q x =
      (x : ℂ) ^ (p : ℂ) * (1 - x : ℂ) ^ (q : ℂ) *
        exp (p * Real.betaGammaPhaseConstant (q / p)) := rfl

/-- The beta-to-gamma entropy derivative off its two principal cuts. -/
theorem hasDerivAt_betaGammaBetaPhase {μ : ℝ} {w : ℂ}
    (hw : w ∈ slitPlane) (hw1 : 1 - w ∈ slitPlane) :
    HasDerivAt (betaGammaBetaPhase μ) (-1 / w + μ / (1 - w)) w := by
  have h := (Complex.hasDerivAt_log hw).neg.sub
    ((((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).clog hw1).const_mul (μ : ℂ))
  simp only [Pi.sub_def, Pi.neg_def, id_eq] at h
  convert h using 1
  · exact funext fun z => betaGammaBetaPhase_def μ z
  · ring

/-- The gamma comparison phase has its elementary rational derivative. -/
theorem hasDerivAt_betaGammaGammaPhase {μ : ℝ} {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (betaGammaGammaPhase μ) (1 - μ / w) w := by
  have h := (hasDerivAt_id w).sub ((Complex.hasDerivAt_log hw).const_mul (μ : ℂ))
  simp only [Pi.sub_def, id_eq] at h
  convert h using 1
  · exact funext fun z => betaGammaGammaPhase_def μ z
  · ring

/-- The entropy phase is analytic with its explicit second derivative on the two-cut domain. -/
theorem betaGammaBetaPhase_derivatives {μ : ℝ} {w : ℂ}
    (hw : w ∈ slitPlane) (hw1 : 1 - w ∈ slitPlane) :
    AnalyticAt ℂ (betaGammaBetaPhase μ) w ∧
      deriv (betaGammaBetaPhase μ) w = -1 / w + μ / (1 - w) ∧
      iteratedDeriv 2 (betaGammaBetaPhase μ) w = 1 / w ^ 2 + μ / (1 - w) ^ 2 := by
  have ha : AnalyticAt ℂ (betaGammaBetaPhase μ) w :=
    (analyticAt_id.clog hw).neg.sub (analyticAt_const.mul
      ((analyticAt_const.sub analyticAt_id).clog hw1))
  refine ⟨ha, (hasDerivAt_betaGammaBetaPhase hw hw1).deriv, ?_⟩
  have he : deriv (betaGammaBetaPhase μ) =ᶠ[𝓝 w]
      (fun z => -1 / z + μ / (1 - z)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw,
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds hw1)] with z hz hz1
    exact (hasDerivAt_betaGammaBetaPhase hz hz1).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have hd := ((hasDerivAt_const w (-1 : ℂ)).div (hasDerivAt_id w)
      (slitPlane_ne_zero hw)).add
    ((hasDerivAt_const w (μ : ℂ)).div
      ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w))
      (slitPlane_ne_zero hw1))
  simp only [Pi.add_def, Pi.div_def, Pi.sub_def, id_eq] at hd
  rw [hd.deriv]
  ring

/-- The gamma phase is analytic with its explicit second derivative on the slit plane. -/
theorem betaGammaGammaPhase_derivatives {μ : ℝ} {w : ℂ} (hw : w ∈ slitPlane) :
    AnalyticAt ℂ (betaGammaGammaPhase μ) w ∧
      deriv (betaGammaGammaPhase μ) w = 1 - μ / w ∧
      iteratedDeriv 2 (betaGammaGammaPhase μ) w = μ / w ^ 2 := by
  have ha : AnalyticAt ℂ (betaGammaGammaPhase μ) w :=
    analyticAt_id.sub (analyticAt_const.mul (analyticAt_id.clog hw))
  refine ⟨ha, (hasDerivAt_betaGammaGammaPhase hw).deriv, ?_⟩
  have he : deriv (betaGammaGammaPhase μ) =ᶠ[𝓝 w] (fun z => 1 - μ / z) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw] with z hz
    exact (hasDerivAt_betaGammaGammaPhase hz).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have hd := (hasDerivAt_const w (1 : ℂ)).sub
    ((hasDerivAt_const w (μ : ℂ)).div (hasDerivAt_id w) (slitPlane_ne_zero hw))
  simp only [Pi.sub_def, Pi.div_def, id_eq] at hd
  rw [hd.deriv]
  ring
/-- The normalized local phase map exists with its prescribed decreasing branch.
Temme (11.47)–(11.49), synopsis TEM-11-15. -/
theorem betaGammaLocalInverse_spec {μ : ℝ} (hμ : 0 < μ) :
    IsAnalyticSaddleMap (betaGammaBetaPhase μ) (betaGammaGammaPhase μ)
      μ (1 / (1 + μ)) (-((1 + μ) ^ (-(3 / 2 : ℝ)) : ℝ))
      (betaGammaLocalInverse μ) := by
  have hb : 0 < 1 + μ := by linarith
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hb0 : (1 + μ : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ht : (1 / (1 + μ) : ℂ) ∈ slitPlane := by
    have he : (1 / (1 + μ) : ℂ) = ((1 / (1 + μ) : ℝ) : ℂ) := by push_cast; rfl
    rw [he]
    exact ofReal_mem_slitPlane.mpr (one_div_pos.mpr hb)
  have ht1 : 1 - (1 / (1 + μ) : ℂ) ∈ slitPlane := by
    have he : 1 - (1 / (1 + μ) : ℂ) = ((μ / (1 + μ) : ℝ) : ℂ) := by
      push_cast
      field_simp [hμ0, hb0]
      ring
    rw [he]
    exact ofReal_mem_slitPlane.mpr (div_pos hμ hb)
  have hgp : (μ : ℂ) ∈ slitPlane := Or.inl hμ
  have hF := betaGammaBetaPhase_derivatives (μ := μ) ht ht1
  have hG := betaGammaGammaPhase_derivatives (μ := μ) hgp
  have hd : ((-((1 + μ) ^ (-(3 / 2 : ℝ)) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (Real.rpow_pos_of_pos hb _).ne'
  have hd2 : (((-((1 + μ) ^ (-(3 / 2 : ℝ)) : ℝ)) : ℂ)) ^ 2 =
      (1 + μ : ℂ) ^ (-(3 : ℤ)) := by
    rw [neg_sq, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hb.le]
    rw [show -(3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℤ) by norm_num]
    rw [Real.rpow_neg hb.le]
    norm_num only [Int.cast_ofNat, Real.rpow_ofNat]
    push_cast
    rfl
  rw [betaGammaLocalInverse_def]
  apply Complex.analyticSaddleMap_spec hF.1 hG.1
  · rw [hF.2.1]
    field_simp [hμ0, hb0]
    ring
  · rw [hG.2.1, div_self hμ0, sub_self]
  · rw [hF.2.2]
    have he : (1 : ℂ) / (1 / (1 + μ)) ^ 2 + μ / (1 - 1 / (1 + μ)) ^ 2 =
        (1 + μ) ^ 3 / μ := by field_simp [hμ0, hb0]; ring
    rw [he]
    exact div_ne_zero (pow_ne_zero _ hb0) hμ0
  · exact hd
  · rw [hF.2.2, hG.2.2, hd2]
    norm_num only [zpow_neg, zpow_ofNat]
    field_simp [hμ0, hb0]
    ring

/-- The normalized saddle germ continues along the specified Hankel deformation.
Temme (11.47)–(11.51), synopsis TEM-11-15. -/
theorem exists_isBetaGammaContinuation {μ : ℝ} (hμ : 0 < μ) :
    ∃ t : ℂ → ℂ, IsBetaGammaContinuation μ t := by
  sorry

/-- The canonical continuation has its defining branch, phase and analytic domain.
Temme (11.47)–(11.51), synopsis TEM-11-15. -/
theorem betaGammaContinuation_spec {μ : ℝ} (hμ : 0 < μ) :
    IsBetaGammaContinuation μ (betaGammaContinuation μ) := by
  exact Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)

/-- The complex continuation restricts to the canonical decreasing real inverse.
Temme (11.47)–(11.49), synopsis TEM-11-15. -/
theorem betaGammaContinuation_ofReal {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    betaGammaContinuation μ s = (Real.betaGeneralX μ s : ℂ) := by
  sorry

/-- The continued amplitude is analytic at the saddle, including the transition.
Temme (11.50)–(11.53), synopsis TEM-11-15. -/
theorem analyticAt_betaGammaAmplitude {μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) : AnalyticAt ℂ (betaGammaAmplitude μ x) μ := by
  sorry

/-- The first two moment-polynomial initial conditions.
Temme (11.54)–(11.58), synopsis TEM-11-15. -/
theorem betaGammaMomentCoefficient_initial (q : ℂ) :
    betaGammaMomentCoefficient 0 q = 1 ∧ betaGammaMomentCoefficient 1 q = 0 := by
  simp [betaGammaMomentCoefficient, sum_range_succ]

/-- The complete moment-polynomial recursion, including the corrected sign of `Φ₂`.
Temme (11.54)–(11.58), synopsis TEM-11-15. -/
theorem betaGammaMomentCoefficient_recurrence (n : ℕ) (q : ℂ) :
    betaGammaMomentCoefficient (n + 2) q = -((n : ℂ) + 1) *
      (betaGammaMomentCoefficient (n + 1) q + q * betaGammaMomentCoefficient n q) := by
  simp only [betaGammaMomentCoefficient_def]
  apply Finset.sum_range_choose_mul_neg_pow_recurrence q
    (fun j => (descPochhammer ℂ j).eval q)
  intro j
  simp only [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
  ring

/-- The second moment polynomial is `-q`, correcting the printed value `2q`.
Temme (11.58), synopsis TEM-11-15 and erratum TEM-E11. -/
@[simp] theorem betaGammaMomentCoefficient_two (q : ℂ) :
    betaGammaMomentCoefficient 2 q = -q := by
  norm_num [betaGammaMomentCoefficient, sum_range_succ, descPochhammer_succ_right]
  ring

/-- Each polynomial-weighted Hankel moment is absolutely integrable.
Temme (11.54)–(11.58), synopsis TEM-11-15. -/
theorem integrableOn_betaGammaContour_monomial {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) :
    IntegrableOn (betaGammaContourKernel p q (q / p)
      (fun s => (s - q / p) ^ n)) (Ioo (-π) π) := by
  sorry

/-- Exact evaluation of every centered Hankel moment.
Temme (11.54)–(11.58), synopsis TEM-11-15. -/
theorem integral_betaGammaContour_monomial {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) :
    (2 * π * I : ℂ)⁻¹ * (∫ θ in Ioo (-π) π,
      betaGammaContourKernel p q (q / p) (fun s => (s - q / p) ^ n) θ) =
        (p : ℂ) ^ (q : ℂ) / (Gamma (q + 1) * (p : ℂ) ^ n) *
          betaGammaMomentCoefficient n q := by
  sorry

/-- The exact finite Taylor remainder of the continued amplitude is contour-integrable.
Temme (11.50)–(11.58), synopsis TEM-11-15. -/
theorem integrableOn_betaGammaContour_taylor_remainder {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    IntegrableOn (betaGammaContourKernel p q (q / p) (fun s =>
      betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
        betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n)) (Ioo (-π) π) := by
  sorry

/-- The gamma term and exact finite Taylor-remainder contour represent the beta ratio.
Temme (11.50)–(11.58), synopsis TEM-11-15. No variable-parameter asymptotic scale is assumed. -/
theorem regularizedIncompleteBeta_eq_gamma_sub_finite_contour {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    regularizedIncompleteBeta p q x =
      DLMF.Confluent.regularizedIncompleteGammaQ q (p * Real.betaZeta (q / p) x) -
        betaGammaContourPrefactor p q x * (p : ℂ) ^ (q : ℂ) / Gamma (q + 1) *
          (∑ n ∈ range N, betaGammaContourCoefficient n (q / p) x *
            betaGammaMomentCoefficient n q / (p : ℂ) ^ n) -
        betaGammaContourPrefactor p q x / (2 * π * I) *
          ∫ θ in Ioo (-π) π, betaGammaContourKernel p q (q / p) (fun s =>
            betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
              betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n) θ := by
  sorry

/-- The finite-truncation error is bounded by the integral of the actual contour
remainder's norm, uniformly as an exact identity for every positive pair `p,q`.
Temme (11.50)–(11.58), synopsis TEM-11-15. -/
theorem norm_regularizedIncompleteBeta_sub_gamma_sum_le_contour {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ‖regularizedIncompleteBeta p q x -
      DLMF.Confluent.regularizedIncompleteGammaQ q (p * Real.betaZeta (q / p) x) +
        betaGammaContourPrefactor p q x * (p : ℂ) ^ (q : ℂ) / Gamma (q + 1) *
          (∑ n ∈ range N, betaGammaContourCoefficient n (q / p) x *
            betaGammaMomentCoefficient n q / (p : ℂ) ^ n)‖ ≤
      ‖betaGammaContourPrefactor p q x‖ / (2 * π) *
        ∫ θ in Ioo (-π) π, ‖betaGammaContourKernel p q (q / p) (fun s =>
          betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
            betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n) θ‖ := by
  sorry

end DLMF.Statistical
