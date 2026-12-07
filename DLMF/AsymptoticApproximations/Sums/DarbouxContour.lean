/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Sums.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Contour.PolarPart.SimplePole
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Contour.Residue.Quotient
import DLMF.Gamma.GlobalMagnitudeBounds
import DLMFMathlib.Analysis.Complex.GlobalLogSineBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The finite Darboux contour

The cotangent kernel on the contour in DLMF Figure 2.10.1 integrates a sum of values at the
enclosed integers (`contourIntegralC_mul_cot`). We use TauCeti's simple-pole decomposition and
holomorphic primitive theorem on the strip `-1 < ℜz < n`. The two halves of the contour admit
rotated logarithms with an explicit jump at the real axis. The complex Gamma and sine
bounds give the limits of the contour pieces for the `₀F₂(-; 1, 1; x)` example in DLMF 2.10.23.
-/

public noncomputable section

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval ComplexConjugate

namespace DLMF.AsymptoticApproximations

/-- An open strip containing the contour with exactly the enclosed integers. -/
private def darbouxStrip (n : ℕ) : Set ℂ := Complex.re ⁻¹' Ioo (-1 : ℝ) n

/-- The strip is the real-part preimage of an open interval. -/
private lemma isOpen_darbouxStrip (n : ℕ) : IsOpen (darbouxStrip n) :=
  isOpen_Ioo.preimage Complex.continuous_re

/-- The strip is convex over the real numbers. -/
private lemma convex_darbouxStrip (n : ℕ) : Convex ℝ (darbouxStrip n) :=
  (convex_Ioo (-1 : ℝ) n).linear_preimage Complex.reCLM.toLinearMap

/-- The numerator in the exponential form of the cotangent integrand. -/
private def cotNumerator (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  G z * (Complex.exp (2 * π * I * z) + 1)

/-- The denominator in the exponential form of the cotangent integrand. -/
private def cotDenominator (z : ℂ) : ℂ :=
  I * (1 - Complex.exp (2 * π * I * z))

/-- The exponential denominator vanishes at the integers. -/
private lemma cotDenominator_zero_iff (z : ℂ) :
    cotDenominator z = 0 ↔ ∃ k : ℤ, z = (k : ℂ) := by
  simp only [cotDenominator, mul_eq_zero, I_ne_zero, false_or, sub_eq_zero]
  rw [eq_comm, Complex.exp_eq_one_iff]
  have hnonzero : (2 * π * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ hnonzero (by rw [hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- The exponential denominator has derivative `2π` at each integer. -/
private lemma hasDerivAt_cotDenominator (j : ℕ) :
    HasDerivAt cotDenominator (2 * π) (j : ℂ) := by
  have he : Complex.exp (2 * π * I * (j : ℂ)) = 1 := by
    rw [mul_comm, Complex.exp_nat_mul_two_pi_mul_I]
  have he' : HasDerivAt (fun z : ℂ => Complex.exp (2 * π * I * z)) (2 * π * I) (j : ℂ) := by
    simpa only [id_eq, mul_one, he, one_mul] using
      (((hasDerivAt_id (j : ℂ)).const_mul (2 * π * I)).cexp)
  unfold cotDenominator
  convert (he'.const_sub 1).const_mul I using 1
  calc
    (2 * π : ℂ) = -(2 * π) * (I * I) := by rw [I_mul_I]; ring
    _ = _ := by ring

/-- The cotangent quotient has at most a simple pole of residue `G(j)/π` at `j`. -/
private lemma cot_pole_data {G : ℂ → ℂ} (hG : Differentiable ℂ G) (j : ℕ) :
    let F z := cotNumerator G z / cotDenominator z
    MeromorphicAt F (j : ℂ) ∧ ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F (j : ℂ) ∧
      TauCeti.Contour.residue F (j : ℂ) = G j / π := by
  dsimp only
  have he : Complex.exp (2 * π * I * (j : ℂ)) = 1 := by
    rw [mul_comm, Complex.exp_nat_mul_two_pi_mul_I]
  have hN : AnalyticAt ℂ (cotNumerator G) (j : ℂ) := by
    unfold cotNumerator
    exact (hG.analyticAt _).mul (by fun_prop)
  have hD : AnalyticAt ℂ cotDenominator (j : ℂ) := by unfold cotDenominator; fun_prop
  have hz : cotDenominator (j : ℂ) = 0 := by simp only [cotDenominator, he, sub_self, mul_zero]
  have hd : deriv cotDenominator (j : ℂ) = 2 * π := (hasDerivAt_cotDenominator j).deriv
  have hdne : deriv cotDenominator (j : ℂ) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine ⟨hN.meromorphicAt.fun_div hD.meromorphicAt, ?_, ?_⟩
  · rw [TauCeti.Contour.meromorphicOrderAt_div_of_zero_deriv_ne_zero hN.meromorphicAt hD hz hdne]
    calc
      (-1 : WithTop ℤ) = 0 - 1 := by simp
      _ ≤ _ := (LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top
        (by simp : (1 : WithTop ℤ) ≠ ⊤)).mpr hN.meromorphicOrderAt_nonneg
  · rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hN hD hz hdne, hd, cotNumerator, he]
    ring

/-- The only poles on the strip have indices from `0` to `n-1`. -/
private lemma cotDenominator_ne_zero_of_darbouxStrip {n : ℕ} {z : ℂ}
    (hz : z ∈ darbouxStrip n) (hne : ∀ j < n, z ≠ (j : ℂ)) : cotDenominator z ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := (cotDenominator_zero_iff _).1 h
  have hk : (-1 : ℝ) < k ∧ (k : ℝ) < n := by
    simpa only [darbouxStrip, mem_preimage, mem_Ioo, intCast_re] using hz
  have hk0' : (-1 : ℤ) < k := by exact_mod_cast hk.1
  have hk0 : 0 ≤ k := by omega
  have hklt : k < (n : ℤ) := by exact_mod_cast hk.2
  exact hne k.toNat (by omega) (by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0])

/-- Removing the simple poles gives an integrand with a primitive on the strip. -/
private lemma exists_cot_primitive {G : ℂ → ℂ} (hG : Differentiable ℂ G) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ P : ℂ → ℂ, ∀ z ∈ darbouxStrip n, (∀ j < n, z ≠ (j : ℂ)) →
      HasDerivAt P (G z * cot (π * z) -
        ∑ j ∈ Finset.range n, (G (j : ℂ) / π) / (z - j)) z := by
  -- Subtract the simple poles before taking the primitive on the open strip.
  let S : Finset ℂ := (Finset.range n).map ⟨fun j : ℕ => (j : ℂ), Nat.cast_injective⟩
  let F : ℂ → ℂ := fun z => cotNumerator G z / cotDenominator z
  have hS (z : ℂ) : z ∉ S ↔ ∀ (j : ℕ), j < n → z ≠ (j : ℂ) := by
    simp only [S, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      not_exists, not_and, ne_comm]
  have hF : DifferentiableOn ℂ F (darbouxStrip n \ (↑S : Set ℂ)) := by
    have hN : Differentiable ℂ (cotNumerator G) := by
      unfold cotNumerator
      fun_prop
    have hD : Differentiable ℂ cotDenominator := by unfold cotDenominator; fun_prop
    refine hN.differentiableOn.div hD.differentiableOn fun z hz => ?_
    exact cotDenominator_ne_zero_of_darbouxStrip hz.1 ((hS z).mp hz.2)
  have hmer (z : ℂ) (hz : z ∈ S) :
      MeromorphicAt F z ∧ ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨(cot_pole_data hG j).1, (cot_pole_data hG j).2.1⟩
  obtain ⟨g, hg, hgF⟩ := TauCeti.Contour.exists_simplePoleDecomposition hF
    (fun s hs => (hmer s hs).1) (fun s hs => (hmer s hs).2)
  have h0 : (0 : ℂ) ∈ darbouxStrip n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    simpa [darbouxStrip] using hn'
  obtain ⟨P, hP⟩ := TauCeti.Contour.isExactOn_of_starConvex (isOpen_darbouxStrip n)
    ((convex_darbouxStrip n).starConvex h0) hg
  refine ⟨P, fun z hz hne => ?_⟩
  have heq : F z = G z * cot (π * z) := by
    rw [Complex.cot_pi_eq_exp_ratio]
    unfold F cotNumerator cotDenominator
    ring
  have hs := hgF z ⟨hz, (hS z).mpr hne⟩
  rw [heq] at hs
  have hs' : G z * cot (π * z) = g z + ∑ j ∈ Finset.range n, (G j / π) / (z - j) := by
    simpa [S, F, Finset.sum_map, fun j : ℕ => (cot_pole_data hG j).2.2] using hs
  rw [hs', add_sub_cancel_right]
  exact hP z hz

/-- Reinsert the simple poles by a rotated logarithm on one half of the contour. -/
private def cotPrimitive (G P : ℂ → ℂ) (n : ℕ) (sign : ℝ) (z : ℂ) : ℂ :=
  P z + ∑ j ∈ Finset.range n, G j / π * log ((-(sign : ℂ) * I) * (z - j))

/-- The rotated logarithm is a primitive for the reciprocal simple factor. -/
private lemma hasDerivAt_rotated_log {sign a : ℝ} (hs : sign ≠ 0) {z : ℂ}
    (hside : 0 ≤ sign * z.im) (hz : z ≠ (a : ℂ)) :
    HasDerivAt (fun z : ℂ => log ((-(sign : ℂ) * I) * (z - a))) (z - a)⁻¹ z := by
  let c : ℂ := -(sign : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hs)) I_ne_zero
  have hca : c * (z - a) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hz)
  have hcre : (c * (z - a)).re = sign * z.im := by simp [c, Complex.mul_re]
  have hcut : c * (z - a) ∈ slitPlane := by
    refine mem_slitPlane_iff.mpr (or_iff_not_imp_left.mpr fun hre him => ?_)
    apply hca
    have hre' : (c * (z - a)).re ≤ 0 := le_of_not_gt hre
    rw [hcre] at hre'
    exact Complex.ext (by rw [Complex.zero_re, hcre]; exact le_antisymm hre' hside) him
  have hd := (((hasDerivAt_id z).sub_const (a : ℂ)).const_mul c).clog hcut
  simp only [id_eq, mul_one] at hd
  rw [div_mul_cancel_left₀ hc] at hd
  exact hd

/-- The primitive with the logarithmic terms differentiates to the cotangent integrand. -/
private lemma hasDerivAt_cotPrimitive {G P : ℂ → ℂ} {n : ℕ} {sign : ℝ} (hs : sign ≠ 0)
    {z : ℂ} (hside : 0 ≤ sign * z.im) (havoid : ∀ j < n, z ≠ (j : ℂ))
    (hP : HasDerivAt P (G z * cot (π * z) -
        ∑ j ∈ Finset.range n, (G (j : ℂ) / π) / (z - j)) z) :
    HasDerivAt (cotPrimitive G P n sign) (G z * cot (π * z)) z := by
  have hsum : HasDerivAt (fun z : ℂ => ∑ j ∈ Finset.range n,
        G j / π * log ((-(sign : ℂ) * I) * (z - j)))
      (∑ j ∈ Finset.range n, (G (j : ℂ) / π) / (z - j)) z := by
    simp only [div_eq_mul_inv]
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hj' : z ≠ ((j : ℝ) : ℂ) := by
      exact_mod_cast havoid j (Finset.mem_range.mp hj)
    simpa only [ofReal_natCast] using
      (hasDerivAt_rotated_log hs hside hj').const_mul (G (j : ℂ) * (π : ℂ)⁻¹)
  unfold cotPrimitive
  simpa only [sub_add_cancel] using hP.fun_add hsum

/-- The cotangent integrand is integrable on each compact path avoiding its poles. -/
private lemma intervalIntegrable_mul_cot {G : ℂ → ℂ} (hG : Continuous G)
    {p p' : ℝ → ℂ} (hp : Continuous p) (hp' : Continuous p')
    {a b : ℝ} (havoid : ∀ s ∈ uIcc a b, ∀ j : ℤ, p s ≠ j) :
    IntervalIntegrable (fun s => G (p s) * cot (π * p s) * p' s) volume a b := by
  have hE : Continuous (fun s => Complex.exp (2 * π * I * p s)) :=
    continuous_exp.comp (continuous_const.mul hp)
  have hcot : ContinuousOn (fun s => cot (π * p s)) (uIcc a b) := by
    simp only [Complex.cot_pi_eq_exp_ratio]
    exact (hE.add continuous_const).continuousOn.div
      (continuous_const.mul (continuous_const.sub hE)).continuousOn fun s hs h =>
        let ⟨j, hj⟩ := (cotDenominator_zero_iff (p s)).mp h
        havoid s hs j hj
  exact (((hG.comp hp).continuousOn.mul hcot).mul hp'.continuousOn).intervalIntegrable

/-- A primitive evaluates the cotangent path integral by its endpoints. -/
private lemma integral_mul_cot_eq_sub {G Φ : ℂ → ℂ} (hG : Continuous G)
    {p p' : ℝ → ℂ} (hp : ∀ s, HasDerivAt p (p' s) s) (hp' : Continuous p')
    {a b : ℝ} (havoid : ∀ s ∈ uIcc a b, ∀ j : ℤ, p s ≠ j)
    (hΦ : ∀ s ∈ uIcc a b, HasDerivAt Φ (G (p s) * cot (π * p s)) (p s)) :
    ∫ s in a..b, G (p s) * cot (π * p s) * p' s = Φ (p b) - Φ (p a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (hΦ s hs).comp s (hp s))
    (intervalIntegrable_mul_cot hG
      (continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt) hp' havoid)

/-- The rotated logarithms contribute a total increment of `2πi` per enclosed pole. -/
private lemma cotPrimitive_residue_jump (G P : ℂ → ℂ) {n : ℕ} {l r : ℝ}
    (hl : l < 0) (hr : ∀ j < n, (j : ℝ) < r) :
    cotPrimitive G P n 1 l - cotPrimitive G P n 1 r +
        (cotPrimitive G P n (-1) r - cotPrimitive G P n (-1) l) =
      2 * I * ∑ j ∈ Finset.range n, G j := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      G (j : ℂ) / π * log (-((1 : ℝ) : ℂ) * I * ((l : ℂ) - j)) -
        G (j : ℂ) / π * log (-((1 : ℝ) : ℂ) * I * ((r : ℂ) - j)) +
      (G (j : ℂ) / π * log (-((-1 : ℝ) : ℂ) * I * ((r : ℂ) - j)) -
        G (j : ℂ) / π * log (-((-1 : ℝ) : ℂ) * I * ((l : ℂ) - j))) =
      (2 * I) * G j := by
    have hl' : 0 < (j : ℝ) - l := sub_pos.mpr (lt_of_lt_of_le hl (Nat.cast_nonneg j))
    have hr' : 0 < r - (j : ℝ) := sub_pos.mpr (hr j (Finset.mem_range.mp hj))
    have e₁ : -((1 : ℝ) : ℂ) * I * ((l : ℂ) - j) = I * (((j : ℝ) - l : ℝ) : ℂ) := by
      push_cast
      ring
    have e₂ : -((1 : ℝ) : ℂ) * I * ((r : ℂ) - j) = -I * ((r - (j : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have e₃ : -((-1 : ℝ) : ℂ) * I * ((r : ℂ) - j) = I * ((r - (j : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have e₄ : -((-1 : ℝ) : ℂ) * I * ((l : ℂ) - j) = -I * (((j : ℝ) - l : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e₁, e₂, e₃, e₄, log_mul_ofReal _ hl' _ I_ne_zero,
      log_mul_ofReal _ hr' _ (neg_ne_zero.mpr I_ne_zero), log_mul_ofReal _ hr' _ I_ne_zero,
      log_mul_ofReal _ hl' _ (neg_ne_zero.mpr I_ne_zero), log_I, log_neg_I]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  unfold cotPrimitive
  rw [Finset.mul_sum]
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  linear_combination hsum

/-- The circular arc integral in terms of Mathlib’s circle parametrization. -/
private lemma arcPathIntegral_eq_circleMap (F : ℂ → ℂ) (c a b : ℝ) :
    arcPathIntegral F c a b =
      ∫ θ in a..b, F (circleMap 0 c θ) * (circleMap 0 c θ * I) := by
  rw [arcPathIntegral_def]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [circleMap_zero, mul_comm (↑θ : ℂ) I]
  ring

/-- A half-integer-radius circle avoids all integers. -/
private lemma circleMap_ne_int_of_halfIntegral (n : ℕ) {θ : ℝ} (h : 0 ≤ (n : ℝ) - 1 / 2)
    (j : ℤ) : circleMap 0 ((n : ℝ) - 1 / 2) θ ≠ j := by
  intro hj
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hj
  simp only [norm_circleMap_zero, abs_of_nonneg h, Complex.norm_intCast] at hnorm
  have h2 : ((2 * n - 1 : ℤ) : ℝ) = ((2 * |j| : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * (n : ℤ) - 1 = 2 * |j| := by exact_mod_cast h2
  omega

/-- The small circle and the right semicircle stay in the open strip. -/
private lemma circleMap_mem_darbouxStrip {n : ℕ} {c θ : ℝ} (hc : 0 ≤ c) (hcn : c < n)
    (hl : c < 1 ∨ 0 ≤ Real.cos θ) : circleMap 0 c θ ∈ darbouxStrip n := by
  have hnorm : ‖circleMap 0 c θ‖ = c := by rw [norm_circleMap_zero, abs_of_nonneg hc]
  have h := abs_re_le_norm (circleMap 0 c θ)
  rw [hnorm, abs_le] at h
  refine ⟨?_, lt_of_le_of_lt h.2 hcn⟩
  rcases hl with hsmall | hcos
  · linarith [h.1]
  · have hre : 0 ≤ (circleMap 0 c θ).re := by
      rw [circleMap_zero_re]
      exact mul_nonneg hc hcos
    linarith

/-- Adjacent circular arc integrals add when the circle avoids the poles. -/
private lemma arcPathIntegral_mul_cot_add_adjacent {G : ℂ → ℂ} (hG : Continuous G)
    {c a b d : ℝ} (havoid : ∀ θ : ℝ, ∀ j : ℤ, circleMap 0 c θ ≠ j) :
    arcPathIntegral (fun z => G z * cot (π * z)) c a b +
        arcPathIntegral (fun z => G z * cot (π * z)) c b d =
      arcPathIntegral (fun z => G z * cot (π * z)) c a d := by
  simp only [arcPathIntegral_eq_circleMap]
  have hp := continuous_circleMap 0 c
  have hp' : Continuous fun θ => circleMap 0 c θ * I := hp.mul continuous_const
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_cot hG hp hp' (fun θ _ => havoid θ))
    (intervalIntegrable_mul_cot hG hp hp' (fun θ _ => havoid θ))

/-- Evaluate a circular arc of the cotangent integral by a primitive. -/
private lemma arcPathIntegral_mul_cot_eq_sub {G Φ : ℂ → ℂ} (hG : Continuous G)
    {c a b : ℝ} (havoid : ∀ θ : ℝ, ∀ j : ℤ, circleMap 0 c θ ≠ j)
    (hΦ : ∀ θ ∈ uIcc a b,
      HasDerivAt Φ (G (circleMap 0 c θ) * cot (π * circleMap 0 c θ)) (circleMap 0 c θ)) :
    arcPathIntegral (fun z => G z * cot (π * z)) c a b =
      Φ (circleMap 0 c b) - Φ (circleMap 0 c a) := by
  rw [arcPathIntegral_eq_circleMap]
  exact integral_mul_cot_eq_sub hG (hasDerivAt_circleMap 0 c)
    ((continuous_circleMap 0 c).mul continuous_const) (fun θ _ => havoid θ) hΦ

/-- Evaluate a vertical segment avoiding zero by a primitive. -/
private lemma imagSegmentPathIntegral_mul_cot_eq_sub {G Φ : ℂ → ℂ} (hG : Continuous G)
    {a b : ℝ} (havoid : ∀ s ∈ uIcc a b, s ≠ 0)
    (hΦ : ∀ s ∈ uIcc a b, HasDerivAt Φ (G (I * (s : ℂ)) * cot (π * (I * (s : ℂ))))
      (I * (s : ℂ))) :
    imagSegmentPathIntegral (fun z => G z * cot (π * z)) a b =
      Φ (I * (b : ℂ)) - Φ (I * (a : ℂ)) := by
  rw [imagSegmentPathIntegral_def]
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => I * (s : ℂ)) I s := by
    simpa using ((hasDerivAt_id (s : ℂ)).const_mul I).comp_ofReal
  refine integral_mul_cot_eq_sub hG hd continuous_const (fun s hs j h => havoid s hs ?_) hΦ
  simpa only [I_mul_im, ofReal_re, intCast_im] using congrArg Complex.im h

/-- The imaginary axis lies in the strip for positive `n`. -/
private lemma imag_mem_darbouxStrip {n : ℕ} (hn : (1 : ℝ) ≤ n) (y : ℝ) :
    I * (y : ℂ) ∈ darbouxStrip n := by
  simp [darbouxStrip, lt_of_lt_of_le zero_lt_one hn]

/-- A nonzero point of the imaginary axis avoids all integers. -/
private lemma imag_ne_int {y : ℝ} (hy : y ≠ 0) (j : ℤ) : I * (y : ℂ) ≠ j := by
  intro h
  exact hy (by simpa only [I_mul_im, ofReal_re, intCast_im] using congrArg Complex.im h)

/-- The radius-one-half circle avoids all poles of the cotangent. -/
private lemma circleMap_half_ne_int (θ : ℝ) (j : ℤ) : circleMap 0 (1 / 2) θ ≠ j := by
  have hr : ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [hr] using circleMap_ne_int_of_halfIntegral (θ := θ) 1 (by norm_num) j

/-- The radius-one-half circle lies entirely in the strip. -/
private lemma circleMap_half_mem_darbouxStrip {n : ℕ} (hn : (1 : ℝ) ≤ n) (θ : ℝ) :
    circleMap 0 (1 / 2) θ ∈ darbouxStrip n :=
  circleMap_mem_darbouxStrip (by norm_num) (by linarith) (Or.inl (by norm_num))

/-- The right semicircle of radius `n-1/2` lies in the strip. -/
private lemma circleMap_right_mem_darbouxStrip {n : ℕ} (hn : (1 : ℝ) ≤ n)
    (θ : ℝ) (hl : -(π / 2) ≤ θ) (hu : θ ≤ π / 2) :
    circleMap 0 ((n : ℝ) - 1 / 2) θ ∈ darbouxStrip n :=
  circleMap_mem_darbouxStrip (by linarith) (by linarith)
    (Or.inr (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hl hu))

/-- The left endpoint of the radius-one-half circle. -/
private lemma circleMap_half_pi : circleMap 0 (1 / 2) π = -((1 / 2 : ℝ) : ℂ) := by
  rw [circleMap_zero, Complex.exp_pi_mul_I, mul_neg_one]

/-- The lower endpoint of the radius-one-half circle. -/
private lemma circleMap_half_three_pi_div_two :
    circleMap 0 (1 / 2) (3 * π / 2) = I * ((-(1 / 2) : ℝ) : ℂ) := by
  rw [show (3 * π / 2 : ℝ) = -π / 2 + 2 * π by ring,
    periodic_circleMap 0 (1 / 2) (-π / 2), circleMap_neg_pi_div_two]
  push_cast
  ring

/-- The upper half of the contour evaluates via its upper-side primitive. -/
private lemma contourIntegralC₁_mul_cot_eq_sub {G Φ : ℂ → ℂ} (hG : Continuous G)
    {n : ℕ} (hn : 1 ≤ n)
    (hΦ : ∀ z ∈ darbouxStrip n, (∀ j : ℤ, z ≠ j) → 0 ≤ z.im →
      HasDerivAt Φ (G z * cot (π * z)) z) :
    contourIntegralC₁ (fun z => G z * cot (π * z)) n =
      Φ (-((1 / 2 : ℝ) : ℂ)) - Φ ((n : ℝ) - 1 / 2 : ℝ) := by
  set c : ℝ := (n : ℝ) - 1 / 2 with hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hright : 0 ≤ c := by linarith
  have hlo : (1 / 2 : ℝ) ≤ c := by linarith
  have havoidR (θ : ℝ) (j : ℤ) : circleMap 0 c θ ≠ j :=
    circleMap_ne_int_of_halfIntegral n hright j
  have hpi := Real.pi_pos
  rw [contourIntegralC₁_def]
  have er := arcPathIntegral_mul_cot_eq_sub hG havoidR (a := 0) (b := π / 2)
    (Φ := Φ) fun θ hθ => by
      rw [uIcc_of_le (by positivity)] at hθ
      refine hΦ _ (circleMap_right_mem_darbouxStrip hn' θ (by linarith [hθ.1]) hθ.2) (havoidR θ) ?_
      rw [circleMap_zero_im]
      exact mul_nonneg hright (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2]))
  have ev := imagSegmentPathIntegral_mul_cot_eq_sub hG (a := c) (b := 1 / 2)
    (Φ := Φ) (fun y hy => by rw [uIcc_of_ge hlo] at hy; linarith [hy.1])
    fun y hy => by
      rw [uIcc_of_ge hlo] at hy
      refine hΦ _ (imag_mem_darbouxStrip hn' y) (imag_ne_int (by linarith [hy.1])) ?_
      simpa only [I_mul_im, ofReal_re] using (show 0 ≤ y by linarith [hy.1])
  have el := arcPathIntegral_mul_cot_eq_sub hG circleMap_half_ne_int (a := π / 2) (b := π)
    (Φ := Φ) fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      refine hΦ _ (circleMap_half_mem_darbouxStrip hn' θ) (circleMap_half_ne_int θ) ?_
      rw [circleMap_zero_im]
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hθ.1]) hθ.2)
  rw [er, ev, el, circleMap_pi_div_two, circleMap_pi_div_two]
  have e₁ : circleMap 0 c 0 = (c : ℂ) := by simp [circleMap_zero]
  rw [e₁, circleMap_half_pi, zero_add, zero_add, mul_comm (↑c : ℂ) I,
    mul_comm (↑(1 / 2 : ℝ) : ℂ) I]
  ring

/-- The lower half of the contour evaluates via its lower-side primitive. -/
private lemma contourIntegralC₂_mul_cot_eq_sub {G Φ : ℂ → ℂ} (hG : Continuous G)
    {n : ℕ} (hn : 1 ≤ n)
    (hΦ : ∀ z ∈ darbouxStrip n, (∀ j : ℤ, z ≠ j) → z.im ≤ 0 →
      HasDerivAt Φ (G z * cot (π * z)) z) :
    contourIntegralC₂ (fun z => G z * cot (π * z)) n =
      Φ ((n : ℝ) - 1 / 2 : ℝ) - Φ (-((1 / 2 : ℝ) : ℂ)) := by
  set c : ℝ := (n : ℝ) - 1 / 2 with hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hright : 0 ≤ c := by linarith
  have hlo : (1 / 2 : ℝ) ≤ c := by linarith
  have havoidR (θ : ℝ) (j : ℤ) : circleMap 0 c θ ≠ j :=
    circleMap_ne_int_of_halfIntegral n hright j
  have hpi := Real.pi_pos
  rw [contourIntegralC₂_def]
  have el := arcPathIntegral_mul_cot_eq_sub hG circleMap_half_ne_int (a := π) (b := 3 * π / 2)
    (Φ := Φ) fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      refine hΦ _ (circleMap_half_mem_darbouxStrip hn' θ) (circleMap_half_ne_int θ) ?_
      rw [circleMap_zero_im]
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - π)
        (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at hsin
  have ev := imagSegmentPathIntegral_mul_cot_eq_sub hG (a := -(1 / 2)) (b := -c)
    (Φ := Φ)
    (fun y hy => by rw [uIcc_of_ge (by linarith)] at hy; linarith [hy.2])
    fun y hy => by
      rw [uIcc_of_ge (by linarith)] at hy
      refine hΦ _ (imag_mem_darbouxStrip hn' y) (imag_ne_int (by linarith [hy.2])) ?_
      simpa only [I_mul_im, ofReal_re] using (show y ≤ 0 by linarith [hy.2])
  have er := arcPathIntegral_mul_cot_eq_sub hG havoidR (a := -(π / 2)) (b := 0)
    (Φ := Φ) fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      refine hΦ _ (circleMap_right_mem_darbouxStrip hn' θ hθ.1 (by linarith [hθ.2])) (havoidR θ) ?_
      rw [circleMap_zero_im]
      exact mul_nonpos_of_nonneg_of_nonpos hright (Real.sin_nonpos_of_nonpos_of_neg_pi_le
        hθ.2 (by linarith [hθ.1]))
  have e₃ : circleMap 0 c 0 = (c : ℂ) := by simp [circleMap_zero]
  rw [el, ev, er, circleMap_half_pi, circleMap_half_three_pi_div_two, e₃,
    show -(π / 2 : ℝ) = -π / 2 by ring, circleMap_neg_pi_div_two, zero_sub]
  simp only [ofReal_neg, mul_neg, mul_comm (↑c : ℂ) I]
  ring


/-- For an entire function, its integral against the cotangent kernel around the contour of
DLMF Figure 2.10.1 is `2i` times the sum of its values at the enclosed integers. -/
theorem contourIntegralC_mul_cot {G : ℂ → ℂ} (hG : Differentiable ℂ G) {n : ℕ} (hn : 1 ≤ n) :
    contourIntegralC (fun z => G z * cot (π * z)) n = 2 * I * ∑ j ∈ Finset.range n, G j := by
  obtain ⟨P, hP⟩ := exists_cot_primitive hG n hn
  have hPrim {sign : ℝ} (hs : sign ≠ 0) {z : ℂ} (hS : z ∈ darbouxStrip n)
      (hZ : ∀ j : ℤ, z ≠ j) (hside : 0 ≤ sign * z.im) :
      HasDerivAt (cotPrimitive G P n sign) (G z * cot (π * z)) z := by
    have hz (j : ℕ) (_hj : j < n) : z ≠ (j : ℂ) := by simpa using hZ (j : ℤ)
    exact hasDerivAt_cotPrimitive hs hside hz (hP z hS hz)
  have hUpper := contourIntegralC₁_mul_cot_eq_sub hG.continuous hn
    (fun _ hz hZ hIm => hPrim one_ne_zero hz hZ (by simpa only [one_mul] using hIm))
  have hLower := contourIntegralC₂_mul_cot_eq_sub hG.continuous hn
    (fun _ hz hZ hIm => hPrim (neg_ne_zero.mpr one_ne_zero) hz hZ
      (by simpa only [neg_one_mul, neg_nonneg] using hIm))
  set F : ℂ → ℂ := fun z => G z * cot (π * z) with hF
  set c : ℝ := (n : ℝ) - 1 / 2 with hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have havoidR (θ : ℝ) (j : ℤ) : circleMap 0 c θ ≠ j :=
    circleMap_ne_int_of_halfIntegral n (by linarith) j
  have hsplit : contourIntegralC F n = contourIntegralC₁ F n + contourIntegralC₂ F n := by
    rw [contourIntegralC_def, contourIntegralC₁_def, contourIntegralC₂_def]
    have e₁ := arcPathIntegral_mul_cot_add_adjacent hG.continuous havoidR
      (a := -(π / 2)) (b := 0) (d := π / 2)
    have e₂ := arcPathIntegral_mul_cot_add_adjacent hG.continuous circleMap_half_ne_int
      (a := π / 2) (b := π) (d := 3 * π / 2)
    rw [← e₁, ← e₂]
    ring
  have hr (j : ℕ) (hj : j < n) : (j : ℝ) < c := by
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith
  rw [hsplit, hUpper, hLower]
  simpa only [ofReal_neg] using cotPrimitive_residue_jump G P (l := -(1 / 2)) (by norm_num) hr


/-! ### Limits for the hypergeometric example -/

/-- The factor compensating the vertical Gamma growth leaves polynomial decay uniformly in
the closed upper right quadrant. The shifted Gamma bound is Kristensson, Appendix A,
Corollary A.2, p. 172. -/
private lemma exists_norm_hypergeometric0F2OneOneIntegrand_mul_exp_le {x : ℝ} (hx : 0 < x) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ t : ℂ, 0 ≤ t.re → 0 ≤ t.im → R ≤ ‖t‖ →
      ‖hypergeometric0F2OneOneIntegrand x t‖ * Real.exp (-(2 * π * t.im)) ≤
        C * ‖t‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨c, _, hc, _, hStirling⟩ :=
    DLMF.Gamma.exists_norm_Gamma_add_stirling_global_bounds 1 (ε := 1 / 2) (by norm_num)
  refine ⟨max 1 (Real.exp (1 + Real.log x / 3)), (c ^ 3)⁻¹,
    le_max_left _ _, inv_pos.mpr (pow_pos hc 3), fun t hre him ht => ?_⟩
  have ht1 : 1 ≤ ‖t‖ := le_trans (le_max_left _ _) ht
  have hr : 0 < ‖t‖ := by linarith
  have hlarge : 1 + Real.log x / 3 ≤ Real.log ‖t‖ :=
    (Real.le_log_iff_exp_le hr).mpr (le_trans (le_max_right _ _) ht)
  have harg : t.arg ≤ π / 2 := arg_le_pi_div_two_iff.mpr (Or.inl hre)
  have hpole (n : ℕ) : (1 / 2 : ℝ) < ‖t + 1 + n‖ := by
    have h := le_trans (le_abs_self (t + 1 + n).re) (abs_re_le_norm (t + 1 + n))
    simp only [add_re, one_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let A := -(t.re + 1 / 2) * Real.log ‖t‖ + t.im * t.arg + t.re
  have hs : c ≤ ‖Complex.Gamma (t + 1)‖ * Real.exp A := by
    simpa only [one_re, add_sub_assoc, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using
      (hStirling t (by linarith) hpole).1
  have hΓ : 0 < ‖Complex.Gamma (t + 1)‖ := by
    contrapose! hc
    rw [le_antisymm hc (norm_nonneg _), zero_mul] at hs
    exact hs
  have hi : ‖Complex.Gamma (t + 1)‖⁻¹ ≤ Real.exp A / c :=
    (le_div_iff₀' hc).2 (calc
      c * ‖Complex.Gamma (t + 1)‖⁻¹ ≤
          (‖Complex.Gamma (t + 1)‖ * Real.exp A) * ‖Complex.Gamma (t + 1)‖⁻¹ :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = Real.exp A := by field_simp [hΓ.ne'])
  rw [hypergeometric0F2OneOneIntegrand, norm_div, norm_pow, norm_cpow_eq_rpow_re_of_pos hx,
    Real.rpow_def_of_pos hx, div_eq_mul_inv, ← inv_pow ‖Complex.Gamma (t + 1)‖ 3,
    Real.rpow_def_of_pos hr]
  calc
    _ ≤ Real.exp (Real.log x * t.re) * (Real.exp A / c) ^ 3 * Real.exp (-(2 * π * t.im)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 3) (by positivity))
        (by positivity)
    _ = (c ^ 3)⁻¹ * Real.exp
          (Real.log ‖t‖ * (-(3 / 2 : ℝ)) +
            t.re * (Real.log x + 3 - 3 * Real.log ‖t‖) + t.im * (3 * t.arg - 2 * π)) := by
      simp only [div_eq_mul_inv, mul_pow, ← inv_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
      calc
        _ = (c ^ 3)⁻¹ * (Real.exp (Real.log x * t.re) * Real.exp (3 * A) *
            Real.exp (-(2 * π * t.im))) := by ring
        _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          rw [inv_pow]
          apply congrArg (fun y : ℝ => (c ^ 3)⁻¹ * y)
          apply congrArg Real.exp
          dsimp [A]
          ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hr' := mul_nonpos_of_nonneg_of_nonpos hre (show Real.log x + 3 - 3 * Real.log ‖t‖ ≤ 0 by
        linarith)
      have hi' := mul_nonpos_of_nonneg_of_nonpos him (show 3 * t.arg - 2 * π ≤ 0 by
        linarith [Real.pi_pos])
      linarith

/-- The nonoscillating part of the denominator admits a uniform lower bound away from integer
points, by the complex sine bound of Kristensson, Appendix A, Lemma A.1, pp. 166–168. -/
private lemma exists_darboux_denominator_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, 0 ≤ z.im → (∀ j : ℤ, 1 / 4 < ‖z - j‖) →
      d ≤ ‖Complex.exp (-(2 * π * I * z)) - 1‖ * Real.exp (-(2 * π * z.im)) := by
  obtain ⟨c, _, hc, _, hS⟩ := Complex.exists_norm_sin_pi_mul_bounds_of_dist_int' (ε := 1 / 4)
    (by norm_num)
  refine ⟨2 * c, by positivity, fun z him hz => ?_⟩
  let w : ℂ := -(π * z) * I
  have he : Complex.exp (-(2 * π * I * z)) - 1 =
      (-2 * I) * Complex.exp w * Complex.sin (π * z) := by
    calc
      _ = Complex.exp w * (Complex.exp w - Complex.exp (-w)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        congr 2
        dsimp [w]
        ring
      _ = _ := by
        rw [Complex.sin, show (π * z * I : ℂ) = -w by simp [w] ]
        have hI : (-2 * I) * I / 2 = 1 := by rw [mul_assoc, I_mul_I]; ring
        linear_combination -Complex.exp w * (Complex.exp w - Complex.exp (-w)) * hI
  have hw : w.re = π * z.im := by simp [w, Complex.mul_re, Complex.mul_im]
  have hnorm : ‖(-2 * I : ℂ)‖ = 2 := by norm_num [norm_mul]
  rw [he, norm_mul, norm_mul, hnorm, norm_exp, hw]
  have hs := (hS z hz).1
  rw [abs_of_nonneg him] at hs
  calc
    2 * c = 2 * (c * Real.exp (π * z.im)) * Real.exp (-(π * z.im)) := by
      rw [mul_assoc (2 : ℝ), mul_assoc c, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    _ ≤ 2 * ‖Complex.sin (π * z)‖ * Real.exp (-(π * z.im)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
    _ = _ := by
      rw [show -(π * z.im) = π * z.im + -(2 * π * z.im) by ring, Real.exp_add]
      ring

/-- Distances from a half-integer-radius circle to integers are at least one half. -/
private lemma quarter_lt_norm_sub_intCast_of_halfIntegral {n : ℕ} {z : ℂ}
    (hz : ‖z‖ = n - 1 / 2) (j : ℤ) : (1 / 4 : ℝ) < ‖z - j‖ := by
  have h := abs_norm_sub_norm_le z (j : ℂ)
  rw [hz, Complex.norm_intCast, ← Int.cast_abs] at h
  rcases lt_or_ge |j| (n : ℤ) with hj | hj
  · have hj' : ((|j| : ℤ) : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr hj
    have := (le_abs_self ((n : ℝ) - 1 / 2 - (|j| : ℤ))).trans h
    linarith
  · have hj' : (n : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast hj
    have := (neg_le_abs ((n : ℝ) - 1 / 2 - (|j| : ℤ))).trans h
    linarith

/-- Distances from an imaginary point of height at least one half to integers exceed one quarter. -/
private lemma quarter_lt_norm_imag_sub_intCast {y : ℝ} (hy : 1 / 2 ≤ y) (j : ℤ) :
    (1 / 4 : ℝ) < ‖I * (y : ℂ) - (j : ℂ)‖ := by
  have h := (le_abs_self (I * (y : ℂ) - (j : ℂ)).im).trans
    (abs_im_le_norm (I * (y : ℂ) - (j : ℂ)))
  simp only [sub_im, I_mul_im, ofReal_re, intCast_im, sub_zero] at h
  linarith

/-- The Gamma bound and the lower bound for the denominator give a uniform decay estimate. -/
private lemma norm_hypergeometric0F2_correction_le {x C d : ℝ} {z : ℂ} (hd : 0 < d)
    (hG : ‖hypergeometric0F2OneOneIntegrand x z‖ * Real.exp (-(2 * π * z.im)) ≤
      C * ‖z‖ ^ (-(3 / 2 : ℝ)))
    (hD : d ≤ ‖Complex.exp (-(2 * π * I * z)) - 1‖ * Real.exp (-(2 * π * z.im))) :
    ‖hypergeometric0F2OneOneIntegrand x z / (Complex.exp (-(2 * π * I * z)) - 1)‖ ≤
      (C / d) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  rw [norm_div, ← mul_div_mul_right _ _ (Real.exp_pos (-(2 * π * z.im))).ne']
  calc
    _ ≤ (‖hypergeometric0F2OneOneIntegrand x z‖ * Real.exp (-(2 * π * z.im))) / d :=
      div_le_div_of_nonneg_left (by positivity) hd hD
    _ ≤ _ := by
      convert div_le_div_of_nonneg_right hG hd.le using 1
      ring

/-- For positive (x), the integrand in the Mellin-type representation is entire. -/
theorem differentiable_hypergeometric0F2OneOneIntegrand {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (hypergeometric0F2OneOneIntegrand x) := by
  have hΓ : Differentiable ℂ fun z : ℂ => (Complex.Gamma (z + 1))⁻¹ := by
    simpa only [Function.comp_def, one_div, id] using
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
  have hPow : Differentiable ℂ fun z : ℂ => (x : ℂ) ^ z := fun z =>
    differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have he : hypergeometric0F2OneOneIntegrand x =
      fun z => (x : ℂ) ^ z * (Complex.Gamma (z + 1))⁻¹ ^ 3 := by
    funext z
    simp only [hypergeometric0F2OneOneIntegrand, div_eq_mul_inv, inv_pow]
  rw [he]
  exact hPow.mul (hΓ.pow 3)

/-- The upper-half-plane correction kernel in DLMF 2.10.22. -/
private def darbouxCorrection (x : ℝ) (z : ℂ) : ℂ :=
  hypergeometric0F2OneOneIntegrand x z / (Complex.exp (-(2 * π * I * z)) - 1)

/-- The real integral in DLMF 2.10.23 is absolutely convergent. -/
theorem integrableOn_hypergeometric0F2OneOneIntegrand {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => hypergeometric0F2OneOneIntegrand x t) (Ioi (-(1 / 2) : ℝ)) := by
  obtain ⟨R, C, hR, hC, hbound⟩ := exists_norm_hypergeometric0F2OneOneIntegrand_mul_exp_le hx
  have hcont : Continuous fun t : ℝ => hypergeometric0F2OneOneIntegrand x t :=
    (differentiable_hypergeometric0F2OneOneIntegrand hx).continuous.comp continuous_ofReal
  have htail : IntegrableOn (fun t : ℝ => hypergeometric0F2OneOneIntegrand x t) (Ioi R) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1)
      (by linarith : 0 < R)).const_mul C).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := by linarith [ht.out]
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht']
    simpa only [ofReal_re, ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one, hn] using
      hbound (t : ℂ) (by simpa using ht') (by simp) (hn.symm ▸ ht.out.le)
  rw [← Ioc_union_Ioi_eq_Ioi (show -(1 / 2 : ℝ) ≤ R by linarith)]
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.union htail

/-- The correction integrand on the positive imaginary ray is continuous above height one half. -/
private lemma continuousOn_darbouxCorrection_imag {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => darbouxCorrection x (I * (t : ℂ)) * I) (Ici (1 / 2)) := by
  have hmap : Continuous fun t : ℝ => I * (t : ℂ) := continuous_const.mul continuous_ofReal
  unfold darbouxCorrection
  refine (((differentiable_hypergeometric0F2OneOneIntegrand hx).continuous.comp
    hmap).continuousOn.div (by fun_prop) ?_).mul continuous_const.continuousOn
  intro t ht hzero
  have ht' : 0 < t := by linarith [ht.out]
  have hn : ‖Complex.exp (-(2 * π * I * (I * (t : ℂ))))‖ = Real.exp (2 * π * t) := by
    rw [norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [sub_eq_zero.mp hzero, norm_one] at hn
  exact (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * π * t)).ne' hn.symm

/-- The integral of the correction kernel on the upward imaginary ray converges absolutely. -/
private lemma integrableOn_darbouxCorrection_imag {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ => darbouxCorrection x (I * (y : ℂ)) * I) (Ioi (1 / 2)) := by
  obtain ⟨R, C, hR, hC, hbound⟩ := exists_norm_hypergeometric0F2OneOneIntegrand_mul_exp_le hx
  obtain ⟨d, hd, hD⟩ := exists_darboux_denominator_lower
  have hcont := continuousOn_darbouxCorrection_imag hx
  have htail : IntegrableOn (fun y : ℝ => darbouxCorrection x (I * (y : ℂ)) * I) (Ioi R) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1)
      (by linarith : 0 < R)).const_mul (C / d)).mono' ?_ ?_
    · exact (hcont.mono (Ioi_subset_Ici_iff.mpr (by linarith))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 ≤ y := by linarith [hy.out]
      have hY : ‖I * (y : ℂ)‖ = y := by
        rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy0]
      have him : 0 ≤ (I * (y : ℂ)).im := by simpa only [I_mul_im, ofReal_re] using hy0
      have h := norm_hypergeometric0F2_correction_le (z := I * (y : ℂ)) hd
        (hbound _ (by simp) him (hY.symm ▸ hy.out.le))
        (hD _ him (quarter_lt_norm_imag_sub_intCast (by linarith [hy.out])))
      simpa only [darbouxCorrection, norm_mul, norm_I, mul_one, hY] using h
  have hset : Icc (1 / 2 : ℝ) R ⊆ Ici (1 / 2) := fun _ h => h.1
  rw [← Ioc_union_Ioi_eq_Ioi (show (1 / 2 : ℝ) ≤ R by linarith)]
  exact (hcont.mono hset).integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.union htail

/-- The radii of the expanding contour tend to infinity. -/
private lemma tendsto_darboux_radius :
    Tendsto (fun n : ℕ => (n : ℝ) - 1 / 2) atTop atTop := by
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_natCast_atTop_atTop

/-- The integral of the correction kernel on the expanding quarter-circle tends to zero. -/
private lemma tendsto_arcPathIntegral_darbouxCorrection {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => arcPathIntegral (darbouxCorrection x) (n - 1 / 2) 0 (π / 2))
      atTop (𝓝 0) := by
  obtain ⟨R, C, hR, hC, hbound⟩ := exists_norm_hypergeometric0F2OneOneIntegrand_mul_exp_le hx
  obtain ⟨d, hd, hD⟩ := exists_darboux_denominator_lower
  let K := C / d
  have hnorm : ∀ᶠ n : ℕ in atTop,
      ‖arcPathIntegral (darbouxCorrection x) (n - 1 / 2) 0 (π / 2)‖ ≤
        (π / 2 * K) * (((n : ℝ) - 1 / 2) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [tendsto_darboux_radius.eventually (eventually_ge_atTop R),
      eventually_ge_atTop (1 : ℕ)] with n hn h₁
    set r : ℝ := (n : ℝ) - 1 / 2 with hr
    have hrpos : 0 < r := by linarith
    have hπ := Real.pi_pos
    rw [arcPathIntegral_def]
    calc
      _ ≤ (K * r ^ (-(3 / 2 : ℝ)) * r) * |π / 2 - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro θ hθ
        rw [uIoc_of_le (by positivity)] at hθ
        have hθ' : θ ∈ Icc (0 : ℝ) (π / 2) := Ioc_subset_Icc_self hθ
        let z := circleMap 0 r θ
        have hz : z = r * Complex.exp (I * θ) := by
          dsimp only [z]
          rw [circleMap_zero, mul_comm (↑θ : ℂ) I]
        have hzn : ‖z‖ = r := by simp only [z, norm_circleMap_zero, abs_of_pos hrpos]
        have hzre : 0 ≤ z.re := by
          rw [circleMap_zero_re]
          exact mul_nonneg hrpos.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
            (by linarith [hθ'.1]) hθ'.2)
        have hzim : 0 ≤ z.im := by
          rw [circleMap_zero_im]
          exact mul_nonneg hrpos.le (Real.sin_nonneg_of_nonneg_of_le_pi
            hθ'.1 (by linarith [hθ'.2]))
        have hdZ := hD z hzim (quarter_lt_norm_sub_intCast_of_halfIntegral (hzn.trans hr))
        have hF := norm_hypergeometric0F2_correction_le hd
          (hbound z hzre hzim (hzn.symm ▸ hn)) hdZ
        rw [← hz, mul_assoc I, ← hz, norm_mul, norm_mul, norm_I, one_mul, hzn]
        exact mul_le_mul_of_nonneg_right (by simpa only [darbouxCorrection, hzn] using hF)
          hrpos.le
      _ = _ := by
        rw [sub_zero, abs_of_pos (by positivity : 0 < (π / 2 : ℝ))]
        have hp : r ^ (-(3 / 2 : ℝ)) * r = r ^ (-(1 / 2 : ℝ)) := by
          calc
            _ = r ^ (-(3 / 2 : ℝ)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hrpos]; congr 1; norm_num
        linear_combination K * (π / 2) * hp
  have hPow := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp
    tendsto_darboux_radius
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hnorm
      (by simpa only [Function.comp_apply, mul_zero] using hPow.const_mul (π / 2 * K)))

/-- The limiting value of the upper contour integral, oriented from the positive real endpoint
to the fixed point `-1/2`. -/
theorem tendsto_contourIntegralC₁_hypergeometric0F2OneOneIntegrand {x : ℝ} (hx : 0 < x) :
    let F : ℂ → ℂ := fun z => hypergeometric0F2OneOneIntegrand x z /
      (Complex.exp (-(2 * π * I * z)) - 1)
    Tendsto (fun n : ℕ => contourIntegralC₁ F n) atTop
      (𝓝 (-(arcPathIntegral F (1 / 2) π (π / 2) +
        ∫ y in Ioi (1 / 2 : ℝ), F (I * y) * I))) := by
  change Tendsto (fun n : ℕ => contourIntegralC₁ (darbouxCorrection x) n) atTop
    (𝓝 (-(arcPathIntegral (darbouxCorrection x) (1 / 2) π (π / 2) +
      ∫ y in Ioi (1 / 2 : ℝ), darbouxCorrection x (I * y) * I)))
  have ht := intervalIntegral_tendsto_integral_Ioi _ (integrableOn_darbouxCorrection_imag hx)
    tendsto_darboux_radius
  have hlim := ((tendsto_arcPathIntegral_darbouxCorrection hx).sub ht).add
    (tendsto_const_nhds (x := -(arcPathIntegral (darbouxCorrection x) (1 / 2) π (π / 2))))
  simp only [zero_sub, ← neg_add_rev] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [contourIntegralC₁_def, imagSegmentPathIntegral_def]
  have hleft : arcPathIntegral (darbouxCorrection x) (1 / 2) (π / 2) π =
      -arcPathIntegral (darbouxCorrection x) (1 / 2) π (π / 2) := by
    simp only [arcPathIntegral_def, intervalIntegral.integral_symm (a := π)]
  rw [hleft, intervalIntegral.integral_symm (a := ((n : ℝ) - 1 / 2)), sub_eq_add_neg, neg_neg]

/-- Complex conjugation commutes with the oriented real interval integral. -/
private lemma intervalIntegral_conj_eq (f : ℝ → ℂ) (a b : ℝ) :
    (∫ t in a..b, conj (f t)) = conj (∫ t in a..b, f t) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- Reflection reverses the orientation of a circular arc when its endpoints are exchanged. -/
private lemma arcPathIntegral_neg_conj {F G : ℂ → ℂ}
    (hFG : ∀ z, G (conj z) = conj (F z)) (r a b : ℝ) :
    arcPathIntegral G r (-b) (-a) = -conj (arcPathIntegral F r a b) := by
  rw [arcPathIntegral_def, arcPathIntegral_def, ← intervalIntegral.integral_comp_neg,
    ← intervalIntegral_conj_eq, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hZ : (r : ℂ) * Complex.exp (I * ((-θ : ℝ) : ℂ)) =
      conj ((r : ℂ) * Complex.exp (I * θ)) := by
    simp only [ofReal_neg, map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg, neg_mul]
  rw [hZ, hFG, map_mul, map_mul, map_mul, conj_I, conj_ofReal]
  simp only [ofReal_neg, mul_neg, neg_mul, ← exp_conj, map_mul, conj_I, conj_ofReal]
  ring

/-- Reflection across the real axis reverses an oriented segment of the imaginary axis. -/
private lemma imagSegmentPathIntegral_neg_conj {F G : ℂ → ℂ}
    (hFG : ∀ z, G (conj z) = conj (F z)) (a b : ℝ) :
    imagSegmentPathIntegral G (-b) (-a) = -conj (imagSegmentPathIntegral F a b) := by
  rw [imagSegmentPathIntegral_def, imagSegmentPathIntegral_def,
    ← intervalIntegral.integral_comp_neg, ← intervalIntegral_conj_eq,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hZ : I * ((-y : ℝ) : ℂ) = conj (I * (y : ℂ)) := by
    simp only [ofReal_neg, mul_neg, map_mul, conj_I, conj_ofReal, neg_mul]
  rw [hZ, hFG, map_mul, conj_I, mul_neg, neg_neg]

/-- Translating the angular endpoints by a full period leaves a circular arc integral unchanged. -/
private lemma arcPathIntegral_add_two_pi (F : ℂ → ℂ) (r a b : ℝ) :
    arcPathIntegral F r (a + 2 * π) (b + 2 * π) = arcPathIntegral F r a b := by
  rw [arcPathIntegral_def, arcPathIntegral_def, ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hZ : Complex.exp (I * ((θ + 2 * π : ℝ) : ℂ)) = Complex.exp (I * θ) := by
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm I (2 * π), exp_two_pi_mul_I, mul_one]
  rw [hZ]

/-- The oriented lower contour integral is minus the conjugate of the upper contour integral
when the lower integrand is the reflected upper integrand. -/
private lemma contourIntegralC₂_neg_conj {F G : ℂ → ℂ} (hFG : ∀ z, G (conj z) = conj (F z))
    (n : ℕ) : contourIntegralC₂ G n = -conj (contourIntegralC₁ F n) := by
  have eh : arcPathIntegral G (1 / 2) π (3 * π / 2) =
      arcPathIntegral G (1 / 2) (-π) (-(π / 2)) := by
    simpa only [show (-π : ℝ) + 2 * π = π by ring,
      show -(π / 2 : ℝ) + 2 * π = 3 * π / 2 by ring] using
      arcPathIntegral_add_two_pi G (1 / 2) (-π) (-(π / 2))
  rw [contourIntegralC₂_def, contourIntegralC₁_def, eh,
    arcPathIntegral_neg_conj hFG (1 / 2) (π / 2) π,
    imagSegmentPathIntegral_neg_conj hFG (n - 1 / 2) (1 / 2)]
  have er := arcPathIntegral_neg_conj hFG (n - 1 / 2) 0 (π / 2)
  rw [neg_zero] at er
  rw [er, map_add, map_add]
  ring

/-- Reflection identifies the two correction integrals in DLMF 2.10.22 for positive `x`. -/
theorem contourIntegralC₂_hypergeometric0F2OneOneIntegrand_eq_neg_conj {x : ℝ} (hx : 0 < x)
    (n : ℕ) :
    contourIntegralC₂ (fun z => hypergeometric0F2OneOneIntegrand x z /
        (Complex.exp (2 * π * I * z) - 1)) n =
      -conj (contourIntegralC₁ (fun z => hypergeometric0F2OneOneIntegrand x z /
        (Complex.exp (-(2 * π * I * z)) - 1)) n) := by
  refine contourIntegralC₂_neg_conj (F := darbouxCorrection x) ?_ n
  intro z
  have hPow : (x : ℂ) ^ conj z = conj ((x : ℂ) ^ z) := by
    have harg : ((x : ℂ)).arg ≠ π := by
      simpa only [arg_ofReal_of_nonneg hx.le] using Real.pi_ne_zero.symm
    simpa only [conj_ofReal, conj_conj] using conj_cpow (x : ℂ) (conj z) harg
  have hΓ : Complex.Gamma (conj z + 1) = conj (Complex.Gamma (z + 1)) := by
    rw [← Complex.Gamma_conj, map_add, map_one]
  have hE : Complex.exp (2 * π * I * conj z) = conj (Complex.exp (-(2 * π * I * z))) := by
    rw [← exp_conj]
    simp only [map_neg, map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg, neg_mul, neg_neg]
  simp only [darbouxCorrection, hypergeometric0F2OneOneIntegrand, hPow, hΓ, hE, map_div₀, map_pow,
    map_sub, map_one]

end DLMF.AsymptoticApproximations
