module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.EigenvalueLimit
import all DLMF.Lame.AsMathieu.SpectrumBridge
import all DLMF.Lame.AsMathieu.Reflection
import all DLMF.Lame.AsMathieu.BasicSolution
import all DLMF.Lame.AsMathieu.EllipticData
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the normalization under reflection

The normalization integral `I` of the reflected basic solution varies continuously with the
modulus and spectral parameter. Where `I ≠ 0` the factor `√(π/(4I))` yields a continuous
normalized value, so convergence of eigenvalues gives pointwise convergence of the normalized
modes.
-/

noncomputable section

open Set Filter MeasureTheory DLMF.Elliptic
open scoped Real Topology

namespace DLMF.Lame

open DLMF.EllipticIntegrals.Real

/-- The integral fixing the amplitude of the reflected basic solution. -/
private def limitNormalizationIntegral (θ : ℝ) (oddRight : Bool) (k a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..limitEllipticK k, Real.jacobiDnOfParameter x (limitEllipticParameter k) *
    limitBasicSolution θ oddRight k a (limitInverseCoordinate k x) ^ 2

/-- The solution in the inverse coordinate varies continuously with parameters and position. -/
private theorem continuous_limitReflectedBasicSolution (θ : ℝ) (oddRight : Bool) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      limitBasicSolution θ oddRight p.1.1 p.1.2 (limitInverseCoordinate p.1.1 p.2)) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => limitInverseCoordinate p.1.1 p.2) :=
    continuous_uncurry_limitInverseCoordinate.comp (continuous_fst.fst.prodMk continuous_snd)
  simpa only [Function.comp_def] using
    (continuous_limitBasicSolution θ oddRight).comp (continuous_fst.prodMk hc)

/-- The normalization integral depends continuously on the modulus and spectral parameter. -/
private theorem continuous_limitNormalizationIntegral (θ : ℝ) (oddRight : Bool) :
    Continuous (fun p : ℝ × ℝ => limitNormalizationIntegral θ oddRight p.1 p.2) := by
  let f (p : ℝ × ℝ) (x : ℝ) : ℝ :=
    Real.jacobiDnOfParameter x (limitEllipticParameter p.1) *
      limitBasicSolution θ oddRight p.1 p.2 (limitInverseCoordinate p.1 x) ^ 2
  have hD : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      Real.jacobiDnOfParameter p.2 (limitEllipticParameter p.1.1)) :=
    continuous_uncurry_limitEllipticDn.comp (continuous_fst.fst.prodMk continuous_snd)
  have hc : Continuous (Function.uncurry f) :=
    hD.mul ((continuous_limitReflectedBasicSolution θ oddRight).pow 2)
  have H := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hc
  have hK : Continuous (fun p : ℝ × ℝ => (p, limitEllipticK p.1)) :=
    continuous_id.prodMk (continuous_limitEllipticK.comp continuous_fst)
  simpa only [Function.comp_def, limitNormalizationIntegral, f] using H.comp hK

/-- The reflected mode scaled by the positive square root of `π/(4I)` for normalization integral
`I`. -/
private def limitNormalizedValue (θ : ℝ) (oddRight : Bool) (k a x : ℝ) : ℝ :=
  Real.sqrt (π / (4 * limitNormalizationIntegral θ oddRight k a)) *
    limitBasicSolution θ oddRight k a (limitInverseCoordinate k x)

/-- Where the normalization integral is nonzero the normalized value is continuous in the
parameters. -/
private theorem continuousAt_limitNormalizedValue (θ : ℝ) (oddRight : Bool) (k a x : ℝ)
    (hI : limitNormalizationIntegral θ oddRight k a ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => limitNormalizedValue θ oddRight p.1 p.2 x) (k, a) := by
  have H : ContinuousAt (fun p : ℝ × ℝ => limitNormalizationIntegral θ oddRight p.1 p.2)
      (k, a) := (continuous_limitNormalizationIntegral θ oddRight).continuousAt
  have H' := (continuous_const (y := Real.pi)).continuousAt.div (H.const_mul 4)
    (mul_ne_zero (by norm_num) hI)
  have H'' := Real.continuous_sqrt.continuousAt.comp H'
  have hB := ((continuous_limitReflectedBasicSolution θ oddRight).comp
    (continuous_id.prodMk (continuous_const (y := x)))).continuousAt (x := (k, a))
  convert H''.mul hB using 1
  funext p
  rfl

/-- The positive amplitude satisfying the integral normalization is the positive square root. -/
private theorem positive_eq_sqrt_normalization {I c : ℝ} (hc : 0 < c) (h : c ^ 2 * I = π / 4) :
    c = Real.sqrt (π / (4 * I)) := by
  have hI : 0 < I := by
    have H := h.symm ▸ (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
    exact pos_of_mul_pos_right H (sq_nonneg c)
  have he : c ^ 2 = π / (4 * I) := (eq_div_iff (mul_pos (by norm_num) hI).ne').mpr
    (by linear_combination 4 * h)
  rw [← he, Real.sqrt_sq hc.le]

/-- Under the scaling relation the Lamé eigenfunction equals the normalized reflected solution. -/
private theorem lameEigenfunction_eq_limitNormalizedValue {θ ν k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hk : k ^ 2 ≤ 1 / 2)
    (hνk : k ^ 2 * (ν * (ν + 1)) = 4 * θ) (oddLeft oddRight : Bool) (j : ℕ) (x : ℝ) :
    Real.lameEigenfunction ν k oddLeft oddRight j x = limitNormalizedValue θ oddRight k
      (limitEigenvalueTransform θ k (Real.lameEigenvalue ν k oddLeft oddRight j)) x := by
  let w := Real.lameEigenfunction ν k oddLeft oddRight j
  let h := Real.lameEigenvalue ν k oddLeft oddRight j
  let a := limitEigenvalueTransform θ k h
  let y (t : ℝ) := w (limitCoordinate k t)
  let c := if oddRight then deriv y 0 else y 0
  have hK : limitEllipticK k = completeEllipticKOfParameter (k ^ 2) := by
    rw [limitEllipticK, limitEllipticParameter_eq hk]
  obtain ⟨⟨hw, hBC, -⟩, hNorm, hsign⟩ :=
    Real.isNormalizedLameEigenfunction_lameEigenfunction (ν := ν) hk0 hk1 oddLeft oddRight j
  rw [isLameSolution_iff_isSturmLiouvilleSolution] at hw
  have hBC' : ODE.SatisfiesSeparatedBC (limitEllipticK k) oddLeft oddRight w := by
    rw [hK]
    exact hBC
  have hy : ODE.IsSturmLiouvilleSolution (lameMathieuPotential θ k) a y :=
    reflected_lameSolution hk hνk hw
  have hYBC := (reflectedBC_iff hw k oddLeft oddRight).mpr hBC'
  have he : y = fun t => c * limitBasicSolution θ oddRight k a t :=
    ODE.isSturmLiouvilleSolution_eq_mul_basicSolution
      (continuous_lameMathieuPotential θ k) hy hYBC.1
  have hc : 0 < c := by
    dsimp only [c]
    cases oddRight
    · simpa only [y, limitCoordinate_zero, hK, Bool.false_eq_true, ↓reduceIte] using hsign
    · simp only [↓reduceIte] at hsign ⊢
      change 0 < deriv (fun u => w (limitCoordinate k u)) 0
      rw [(hasDerivAt_sturm_comp_limitCoordinate hw k 0).deriv, limitCoordinate_zero, hK]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (limitEllipticScale_pos k)) hsign
  have hw' : w = fun x => c * limitBasicSolution θ oddRight k a (limitInverseCoordinate k x) := by
    funext x
    have H := congrFun he (limitInverseCoordinate k x)
    simpa only [y, limitCoordinate_inverse] using H
  have hI : c ^ 2 * limitNormalizationIntegral θ oddRight k a = π / 4 := by
    rw [limitNormalizationIntegral, ← intervalIntegral.integral_const_mul, hK,
      limitEllipticParameter_eq hk, ← hNorm]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    change _ = Real.jacobiDnOfParameter x (k ^ 2) * w x ^ 2
    rw [congrFun hw' x]
    ring
  change w x = limitNormalizedValue θ oddRight k a x
  rw [congrFun hw' x, positive_eq_sqrt_normalization hc hI]
  rfl

/-- Convergence of transformed eigenvalues gives pointwise convergence of the normalized
eigenfunctions. -/
private theorem tendsto_lameEigenfunction_of_eigenvalue_limit {θ a : ℝ} {ν k : ℕ → ℝ}
    (hk : Tendsto k atTop (𝓝[>] 0)) (hνk : ∀ j, k j ^ 2 * (ν j * (ν j + 1)) = 4 * θ)
    (oddLeft oddRight : Bool) (p : ℕ) (x : ℝ)
    (ha : Tendsto (fun j => limitEigenvalueTransform θ (k j)
      (Real.lameEigenvalue (ν j) (k j) oddLeft oddRight p)) atTop (𝓝 a))
    (hI : limitNormalizationIntegral θ oddRight 0 a ≠ 0) :
    Tendsto (fun j => Real.lameEigenfunction (ν j) (k j) oddLeft oddRight p x) atTop
      (𝓝 (limitNormalizedValue θ oddRight 0 a x)) := by
  have hP := (hk.mono_right nhdsWithin_le_nhds).prodMk_nhds ha
  have H := (continuousAt_limitNormalizedValue θ oddRight 0 a x hI).tendsto.comp hP
  refine H.congr' ?_
  filter_upwards [eventually_lame_modulus_small hk] with j hj
  exact (lameEigenfunction_eq_limitNormalizedValue hj.1 hj.2.1 hj.2.2 (hνk j) _ _ _ _).symm

end DLMF.Lame
