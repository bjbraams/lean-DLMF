/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.Elementary.Basic.InverseTrigonometric
public import DLMF.Elementary.LogarithmContinuedFraction
public import DLMF.IncompleteGamma.BoundsFractions
public import DLMF.Legendre.Series
public import DLMFMathlib.Analysis.Complex.RealSegmentComplement
public import TauCeti.Analysis.Normed.Group.LocallyBounded
import DLMF.Elementary.OddContinuedFraction
import DLMF.IncompleteGamma.FractionTools
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import DLMF.Legendre.IntegralRepresentations.HalfAngle
import DLMFMathlib.Analysis.ContinuedFraction.JacobiValueRegion
import DLMFMathlib.Analysis.SpecificLimits.Pincherle
import TauCeti.Analysis.Complex.Conformal.Vitali
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE

/-!
# The scaled tangent and the exponential arccot continued fractions (DLMF 4.25.2, 4.25.5)

For real `|a| < 1` the fraction is a Jacobi fraction, bounded off the segment `[-1, 1]` in the
variable `x = i/tan z`; on `x > 1` it converges by Pincherle's criterion to the ratio of the
minimal Legendre solutions `𝑸^a_{k-1}(x)`, whose closed forms come from DLMF 15.4.7 and 15.4.9,
and Vitali's theorem extends the convergence off the segment. For complex `a`, the tails far
out satisfy a parabola condition uniformly on a disc in `a`; Vitali's theorem in `a` from the
real parameters in `(1/2, 1)`, the identity theorem and the determinant formula give the value.
When `a² = m²` the fraction terminates and the tail after the vanishing element closes it.

DLMF 4.25.5 is DLMF 4.25.2 at the parameter `ia` and `tan θ = 1/z`, read projectively: its
continuants are a Möbius image `(N, D) ↦ 2aN/(iaD - aN)` of those of 4.25.2 (`f5_continuants`),
and the projective limit `(sin(iaθ) : cos(iaθ))` of 4.25.2 (`proj_of_ne`, `proj_int`) maps to
`exp(2aθ) - 1` (`phi_target`), including where `cosh(aθ) = 0` and 4.25.2 itself diverges.
-/

public noncomputable section

open Complex Filter Set DLMF.Hypergeometric DLMF
open scoped Real Topology

namespace DLMF.Elementary.TanScaledFraction

/-- For `0 < ζ < 1` real, the backward Legendre solutions at `ν = 0` in closed form. -/
theorem backwardQ_closed (μ : ℂ) {x : ℝ} (hx : 1 < x) :
    ∃ K : ℂ, K ≠ 0 ∧
      DLMF.Legendre.ContinuedFraction.backwardQ 0 μ x 0 =
        K * Complex.cosh (μ * LogarithmContinuedFraction.logarithm x) ∧
      μ * DLMF.Legendre.ContinuedFraction.backwardQ 0 μ x 1 =
        K * Complex.sinh (μ * LogarithmContinuedFraction.logarithm x) := by
  set s := Real.sqrt (x ^ 2 - 1)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  set ζ : ℝ := x - s with hζ
  have hsx : s < x := by nlinarith
  have hζ0 : 0 < ζ := by linarith
  have hζ1 : ζ < 1 := by nlinarith
  have hJ : DLMF.Legendre.FourierHypergeometric.invJoukowski (x : ℂ) = (ζ : ℂ) :=
    DLMF.Legendre.ExteriorIntegral.invJoukowski_real hx
  have hz1 : ‖(ζ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hζ0.le]; exact hζ1
  have e0 := DLMF.Legendre.ContinuedFraction.backwardQ_eq 0 μ hx 0
  have e1 := DLMF.Legendre.ContinuedFraction.backwardQ_eq 0 μ hx 1
  rw [hJ] at e0 e1
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, add_zero, cpow_zero, cpow_one,
    mul_one] at e0 e1
  have hc0 : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hc1 : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [regularizedGaussHGFun_symm, ← ordinaryHypergeometric_div_Gamma_eq hc0,
    even_binomial μ hz1] at e0
  rw [show μ + 1 = μ + 1 / 2 + 1 / 2 by ring, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    ← ordinaryHypergeometric_div_Gamma_eq hc1] at e1
  have hodd := odd_binomial (μ + 1 / 2) hz1
  have hG : Gamma (3 / 2 : ℂ) = Gamma (1 / 2) / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)]; ring
  have hG0 : Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  set l1 := Real.log (1 + ζ) with hl1
  set l2 := Real.log (1 - ζ) with hl2
  have hP : (1 + (ζ : ℂ)) ^ (-2 * μ) = exp (-2 * μ * l1) := by
    rw [show (1 + (ζ : ℂ)) = ((1 + ζ : ℝ) : ℂ) by push_cast; ring,
      cpow_def_of_ne_zero (by exact_mod_cast (by linarith : (1 + ζ : ℝ) ≠ 0)),
      ← ofReal_log (by linarith)]
    congr 1; rw [hl1]; ring
  have hM : (1 - (ζ : ℂ)) ^ (-2 * μ) = exp (-2 * μ * l2) := by
    rw [show (1 - (ζ : ℂ)) = ((1 - ζ : ℝ) : ℂ) by push_cast; ring,
      cpow_def_of_ne_zero (by exact_mod_cast (by linarith : (1 - ζ : ℝ) ≠ 0)),
      ← ofReal_log (by linarith)]
    congr 1; rw [hl2]; ring
  have hL : LogarithmContinuedFraction.logarithm (x : ℂ) = ((l1 - l2 : ℝ) : ℂ) := by
    rw [LogarithmContinuedFraction.logarithm]
    have hx1 : (x : ℝ) - 1 ≠ 0 := by linarith
    have h1z : (1 - ζ : ℝ) ≠ 0 := by linarith
    have hinv : ζ⁻¹ = x + s := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_one_div, div_eq_iff (by linarith)]; linarith
    have hxe : x = (ζ + ζ⁻¹) / 2 := by rw [hinv, hζ]; ring
    have hr' : (x + 1) / (x - 1) = ((1 + ζ) / (1 - ζ)) ^ 2 := by
      rw [div_pow, div_eq_div_iff hx1 (pow_ne_zero 2 h1z), hxe]
      field_simp
      ring
    have hr : ((x : ℂ) + 1) / ((x : ℂ) - 1) = (((1 + ζ) / (1 - ζ)) ^ 2 : ℝ) := by
      rw [← hr']; push_cast; ring
    rw [hr, ← ofReal_log (by positivity), Real.log_pow, Real.log_div (by linarith) (by linarith)]
    push_cast; ring
  have h1z2 : (1 - (ζ : ℂ) ^ 2) ≠ 0 := by
    rw [show (1 - (ζ : ℂ) ^ 2) = ((1 - ζ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by nlinarith : (1 - ζ ^ 2 : ℝ) ≠ 0)
  refine ⟨Real.sqrt π * (1 - (ζ : ℂ) ^ 2) ^ μ * exp (-μ * (l1 + l2)) / Gamma (1 / 2), ?_, ?_, ?_⟩
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (exp_ne_zero _)) hG0
    · exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
    · rw [cpow_def_of_ne_zero h1z2]; exact exp_ne_zero _
  · rw [e0, hP, hM, hL, Complex.cosh]
    have h1 : exp (-2 * μ * l1) = exp (-μ * (l1 + l2)) * exp (-(μ * ((l1 - l2 : ℝ) : ℂ))) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have h2 : exp (-2 * μ * l2) = exp (-μ * (l1 + l2)) * exp (μ * ((l1 - l2 : ℝ) : ℂ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [h1, h2]
    field_simp
    ring
  · rw [show (1 : ℂ) - 2 * (μ + 1 / 2) = -2 * μ by ring,
      show (2 : ℂ) - 4 * (μ + 1 / 2) = -4 * μ by ring, hP, hM] at hodd
    rw [e1, hG, hL, Complex.sinh]
    have h1 : exp (-2 * μ * l1) = exp (-μ * (l1 + l2)) * exp (-(μ * ((l1 - l2 : ℝ) : ℂ))) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have h2 : exp (-2 * μ * l2) = exp (-μ * (l1 + l2)) * exp (μ * ((l1 - l2 : ℝ) : ℂ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [h1, h2] at hodd
    generalize ₂F₁ (μ + 1 / 2) (μ + 1 / 2 + 1 / 2) (3 / 2) ((ζ : ℂ) ^ 2) = F at hodd ⊢
    generalize exp (-μ * ((l1 : ℂ) + l2)) = E at hodd ⊢
    generalize exp (μ * ((l1 - l2 : ℝ) : ℂ)) = A at hodd ⊢
    generalize exp (-(μ * ((l1 - l2 : ℝ) : ℂ))) = B at hodd ⊢
    generalize (1 - (ζ : ℂ) ^ 2) ^ μ = C at hodd ⊢
    field_simp
    linear_combination (-C) * hodd


/-- The Legendre-type numerators `1, -(1-μ²), -(4-μ²), …`. -/
def numer (μ : ℂ) (k : ℕ) : ℂ := if k = 0 then 1 else -((k : ℂ) ^ 2 - μ ^ 2)

/-- The denominators `(2k+1) z`. -/
def denom (z : ℂ) (k : ℕ) : ℂ := (2 * k + 1) * z

/-- The target `tanh(μ L(z))/μ` with `L(z) = ½ log((z+1)/(z-1))`. -/
def target (μ z : ℂ) : ℂ :=
  Complex.tanh (μ * LogarithmContinuedFraction.logarithm z) / μ

/-- On the real axis `x > 1` the fraction converges to `tanh(μ L(x))/μ`. -/
theorem tendsto_ofReal (μ : ℂ) (hμ : μ ≠ 0) (hk : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ 2 ≠ μ ^ 2)
    {x : ℝ} (hx : 1 < x)
    (hc : Complex.cosh (μ * LogarithmContinuedFraction.logarithm x) ≠ 0) :
    Tendsto (GenContFract.ofFun 0 (numer μ) (denom x)).convs atTop (𝓝 (target μ x)) := by
  set w := DLMF.Legendre.ContinuedFraction.backwardQ 0 μ x
  have hxs : (x : ℂ) - 1 ∈ slitPlane := Or.inl (by simp; linarith)
  have hnum (k : ℕ) : DLMF.Legendre.legendreQCFNum 0 μ (k + 1) = numer μ (k + 1) := by
    simp only [DLMF.Legendre.legendreQCFNum, numer, Nat.add_one_ne_zero, ↓reduceIte]
    push_cast; ring
  have hrec (k : ℕ) : w k = denom x k * w (k + 1) + numer μ (k + 1) * w (k + 2) := by
    have h := DLMF.Legendre.ContinuedFraction.backwardQ_recurrence 0 μ hx k
    rw [hnum] at h
    simpa [w, denom, DLMF.Legendre.legendreQCFDen] using h
  obtain ⟨K, hK, hw0, hw1⟩ := backwardQ_closed μ hx
  have hw0' : w 0 ≠ 0 := by rw [show w 0 = _ from hw0]; exact mul_ne_zero hK hc
  have ha : ∀ k, numer μ k ≠ 0 := by
    intro k
    by_cases hk0 : k = 0
    · simp [numer, hk0]
    · simp only [numer, hk0, ↓reduceIte, neg_ne_zero]
      exact sub_ne_zero.mpr (hk k (by omega))
  obtain ⟨hlim, hne⟩ := DLMF.Legendre.ContinuedFraction.backwardQ_ratio 0 μ hx
  have hlim' : Tendsto (fun k => -(w k / (numer μ (k + 1) * w (k + 2)))) atTop
      (𝓝 ((DLMF.Legendre.FourierHypergeometric.invJoukowski x ^ 2)⁻¹)) := by
    simp_rw [hnum] at hlim
    exact hlim
  have hρ : 1 < ‖(DLMF.Legendre.FourierHypergeometric.invJoukowski x ^ 2)⁻¹‖ := by
    rw [norm_inv, norm_pow]
    have hζ0 := DLMF.Legendre.FourierHypergeometric.invJoukowski_ne_zero hxs
    have hζ1 := DLMF.Legendre.FourierHypergeometric.norm_invJoukowski_lt_one hxs
    rw [one_lt_inv₀ (by positivity)]
    nlinarith [norm_pos_iff.mpr hζ0]
  have h := GenContFract.tendsto_ofFun_convs_of_tendsto_ratio (h := 0) hrec hw0' ha hne hρ hlim'
  convert h using 2
  rw [zero_add, show numer μ 0 = 1 by simp [numer], one_mul, target, Complex.tanh_eq_sinh_div_cosh]
  rw [eq_div_iff hw0', show w 0 = _ from hw0]
  have hw1' : w 1 = K * Complex.sinh (μ * LogarithmContinuedFraction.logarithm x) / μ := by
    rw [eq_div_iff hμ, mul_comm]; exact hw1
  rw [hw1']
  field_simp


/-- `cosh(a L(z)) ≠ 0` off the unit segment for real `|a| < 1`. -/
theorem cosh_ne_zero {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ realSegmentComplement (-1) 1) :
    Complex.cosh (a * LogarithmContinuedFraction.logarithm z) ≠ 0 := by
  have hs := add_one_div_sub_one_mem_slitPlane hz
  have harg : |Complex.arg ((z + 1) / (z - 1))| < π := by
    rw [abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hs)⟩
  intro h0
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have him := congrArg Complex.re hk
  simp only [LogarithmContinuedFraction.logarithm] at him
  rw [show (a : ℂ) * (1 / 2 * Complex.log ((z + 1) / (z - 1))) * I =
    ((a / 2 : ℝ) : ℂ) * Complex.log ((z + 1) / (z - 1)) * I by push_cast; ring] at him
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, log_re, log_im, I_re, I_im, zero_mul,
    mul_zero, mul_one, sub_zero, zero_sub] at him
  have hk1 : |((2 * k + 1 : ℤ) : ℝ)| ≥ 1 := by
    have : (2 * k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have e : a / 2 * Complex.arg ((z + 1) / (z - 1)) = -(((2 * k + 1 : ℤ) : ℝ) * π / 2) := by
    have h2 : ((2 * (k : ℂ) + 1) * (π : ℂ) / 2).re = ((2 * k + 1 : ℤ) : ℝ) * π / 2 := by
      rw [show (2 * (k : ℂ) + 1) * (π : ℂ) / 2 = ((((2 * k + 1 : ℤ) : ℝ) * π / 2 : ℝ) : ℂ) by
        push_cast; ring, ofReal_re]
    rw [h2, add_zero] at him
    linarith
  have h1 : |a / 2 * Complex.arg ((z + 1) / (z - 1))| < π / 2 := by
    rw [abs_mul, abs_div, abs_two]
    have := abs_nonneg (Complex.arg ((z + 1) / (z - 1)))
    calc |a| / 2 * |Complex.arg ((z + 1) / (z - 1))|
        ≤ 1 / 2 * |Complex.arg ((z + 1) / (z - 1))| := by gcongr
      _ < 1 / 2 * π := by linarith
      _ = π / 2 := by ring
  rw [e, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos Real.pi_pos] at h1
  nlinarith [Real.pi_pos]


/-- The convergents for real `|a| < 1`: pole-free and bounded off the unit segment. -/
theorem convergent_bound {a : ℝ} (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ realSegmentComplement (-1) 1) (n : ℕ) :
    (GenContFract.ofFun 0 (numer a) (denom z)).dens n ≠ 0 ∧
      ‖(GenContFract.ofFun 0 (numer a) (denom z)).convs n‖ ≤ 1 / max (|z.re| - 1) |z.im| := by
  have ha2 : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
  have hsq (k : ℕ) : Real.sqrt ((k : ℝ) ^ 2 - a ^ 2) ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h := GenContFract.ofFun_jacobi_bound (a := numer a) (b := denom z)
    (c := fun k => Real.sqrt ((k : ℝ) ^ 2 - a ^ 2)) (d := fun k => 2 * (k : ℝ) + 1)
    (max_abs_re_sub_one_abs_im_pos hz) (fun k => Real.sqrt_nonneg _) (fun k => by positivity)
    (fun k => by
      have h1 := hsq k
      have h2 := hsq (k + 1)
      push_cast at h2 ⊢
      linarith)
    (fun k hk => by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [numer, show k ≠ 0 by omega, ↓reduceIte]
      rw [← ofReal_pow (Real.sqrt _), Real.sq_sqrt (by nlinarith)]
      push_cast; ring)
    (fun k => by simp only [denom]; push_cast; rfl) n
  simpa [numer] using h

/-- The convergents are holomorphic off the unit segment. -/
theorem differentiableOn_convergent {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun z => (GenContFract.ofFun 0 (numer a) (denom z)).convs n)
      (realSegmentComplement (-1) 1) := by
  apply GenContFract.ofFun_convs_differentiableOn (differentiableOn_const (0 : ℂ))
    (fun k => differentiableOn_const (numer a k)) (fun k => ?_) n
    (fun z hz => (convergent_bound ha hz n).1)
  exact (differentiableOn_const (2 * (k : ℂ) + 1)).mul differentiableOn_id

/-- The target is holomorphic off the unit segment for real `|a| < 1`. -/
theorem differentiableOn_target {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (target a) (realSegmentComplement (-1) 1) := by
  intro z hz
  have hL := LogarithmContinuedFraction.differentiableOn_logarithm z hz
  have hLa : DifferentiableAt ℂ LogarithmContinuedFraction.logarithm z :=
    hL.differentiableAt ((isOpen_realSegmentComplement _ _).mem_nhds hz)
  have hu : DifferentiableAt ℂ (fun z => (a : ℂ) * LogarithmContinuedFraction.logarithm z) z :=
    hLa.const_mul _
  have hc := cosh_ne_zero ha hz
  have : DifferentiableAt ℂ (target a) z := by
    unfold target
    simp_rw [Complex.tanh_eq_sinh_div_cosh]
    exact ((hu.csinh).div (hu.ccosh) hc).div_const _
  exact this.differentiableWithinAt

/-- The convergents are locally bounded off the unit segment. -/
theorem isLocallyBoundedOn_convergent {a : ℝ} (ha : |a| < 1) :
    TauCeti.IsLocallyBoundedOn (fun n z => (GenContFract.ofFun 0 (numer a) (denom z)).convs n)
      (realSegmentComplement (-1) 1) := by
  have hβ : ContinuousOn (fun z : ℂ => 1 / max (|z.re| - 1) |z.im|)
      (realSegmentComplement (-1) 1) :=
    continuousOn_const.div
      (((continuous_re.abs.sub continuous_const).max continuous_im.abs).continuousOn)
      (fun z hz => (max_abs_re_sub_one_abs_im_pos hz).ne')
  refine TauCeti.isLocallyBoundedOn_def.mpr fun K hKΩ hK => ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hβ.mono hKΩ)
  exact ⟨C, fun n z hz => (convergent_bound ha (hKΩ hz) n).2.trans
    ((Real.le_norm_self _).trans (hC z hz))⟩

/-- For real `0 < |a| < 1` the fraction converges to `tanh(a L(z))/a` off the unit segment. -/
theorem tendsto_real {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0) {z : ℂ}
    (hz : z ∈ realSegmentComplement (-1) 1) :
    Tendsto (GenContFract.ofFun 0 (numer a) (denom z)).convs atTop (𝓝 (target a z)) := by
  let Ω := realSegmentComplement (-1) 1
  have hΩ : IsOpen Ω := isOpen_realSegmentComplement _ _
  have hpre : IsPreconnected Ω := isPreconnected_realSegmentComplement _ _
  let A : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ioi 1
  have hAΩ : A ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    exact Or.inr (Or.inr (by simpa using ht))
  have htend : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
      simp only [add_zero] at h
      simpa [Function.comp_def] using (continuous_ofReal.tendsto 2).comp h
    · simp only [mem_compl_iff, mem_singleton_iff]
      have hn : (2 : ℝ) + 1 / ((n : ℝ) + 1) ≠ 2 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact_mod_cast hn
  have hmem : ∀ n : ℕ, (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ A := by
    intro n
    refine ⟨(2 : ℝ) + 1 / ((n : ℝ) + 1), ?_, rfl⟩
    change 1 < (2 : ℝ) + 1 / ((n : ℝ) + 1)
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hacc : AccPt (2 : ℂ) (𝓟 A) :=
    accPt_iff_frequently_nhdsNE.mpr (htend.frequently (Frequently.of_forall hmem))
  have htwo : (2 : ℂ) ∈ Ω := Or.inr (Or.inr (by norm_num))
  have ha2 : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
  have hk : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ 2 ≠ (a : ℂ) ^ 2 := by
    intro k hk h
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : ((k : ℝ) ^ 2 : ℝ) = a ^ 2 := by exact_mod_cast h
    nlinarith
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  obtain ⟨g, hg, hgA, hconv⟩ := TauCeti.vitali_of_tendsto hΩ hpre
    (differentiableOn_convergent ha) (isLocallyBoundedOn_convergent ha) hAΩ htwo hacc
    (g := target a) (by
      rintro _ ⟨t, ht, rfl⟩
      exact tendsto_ofReal a ha0' hk ht (cosh_ne_zero ha (Or.inr (Or.inr (by simpa using ht)))))
  have hEq : EqOn g (target a) Ω :=
    (hg.analyticOnNhd hΩ).eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_target ha).analyticOnNhd hΩ) hpre htwo
      (htend.frequently (Frequently.of_forall fun n => hgA (hmem n)))
  rw [← hEq hz]
  exact hconv.tendsto_at hz


/-- The elements of DLMF 4.25.2 after the equivalence transformation to unit denominators. -/
def elem (a t : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2 / ((2 * k - 1) * (2 * k + 1))

/-- The DLMF 4.25.2 fraction has the convergents of the unit-denominator form. -/
theorem convs_elem_eq (a t : ℂ) (n : ℕ) :
    (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).convs n =
      (GenContFract.ofFun 0 (fun k => if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2)
        (fun k => 2 * k + 1)).convs n := by
  have hr : ∀ k : ℕ, (1 / (2 * (k : ℂ) + 1)) ≠ 0 := fun k => by
    refine one_div_ne_zero ?_
    exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  rw [← GenContFract.ofFun_convs_equiv (fun k : ℕ => 1 / (2 * (k : ℂ) + 1)) hr n
    (a := fun k => if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2)
    (b := fun k => 2 * k + 1)]
  congr 2
  · funext k
    rcases k with _ | k
    · simp [elem]
    · simp only [elem, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
      have h3 : (2 * ((k + 1 : ℕ) : ℂ) - 1) = 2 * (k : ℂ) + 1 := by push_cast; ring
      rw [h3]
      field_simp
  · funext k
    have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    field_simp

/-- The DLMF 4.25.2 fraction is `i a` times the Legendre-type fraction at `x = i/t`. -/
theorem convs_eq_numer (a : ℂ) {t : ℂ} (ht : t ≠ 0) (n : ℕ) :
    (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).convs n =
      I * a * (GenContFract.ofFun 0 (numer a) (denom (I / t))).convs n := by
  rw [convs_elem_eq]
  have hc : (-I * t) ≠ 0 := mul_ne_zero (by simp) ht
  rw [← GenContFract.ofFun_convs_equiv (fun _ : ℕ => -I * t) (fun _ => hc) n
    (a := numer a) (b := denom (I / t)), ← GenContFract.ofFun_convs_mul_first_num]
  congr 2
  · funext k
    rcases k with _ | k
    · simp only [↓reduceIte, numer]; ring_nf; rw [I_sq]; ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, numer]
      ring_nf; rw [I_sq]; ring
  · funext k
    simp only [denom]
    field_simp
    ring_nf; rw [I_sq]; ring


/-- `i/t` lies off the unit segment for `t ≠ 0` in the arctangent cut plane. -/
theorem I_div_mem {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) :
    I / t ∈ realSegmentComplement (-1) 1 := by
  have hn : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht0
  have hre : (I / t).re = t.im / Complex.normSq t := by simp [Complex.div_re]
  have him : (I / t).im = t.re / Complex.normSq t := by simp [Complex.div_im]
  rcases ht with h | h
  · left; rw [him]; exact div_ne_zero h hn.ne'
  · by_cases hr : t.re = 0
    · right
      have hns : Complex.normSq t = t.im ^ 2 := by rw [Complex.normSq_apply, hr]; ring
      have hi0 : t.im ≠ 0 := by
        intro h0; apply ht0; exact Complex.ext hr h0
      rw [hre, hns]
      have hpos : 0 < |t.im| := abs_pos.mpr hi0
      rcases lt_or_gt_of_ne hi0 with hneg | hpos'
      · left
        rw [div_lt_iff₀ (by positivity)]
        have : -t.im < 1 := by rw [abs_of_neg hneg] at h; exact h
        nlinarith
      · right
        rw [lt_div_iff₀ (by positivity)]
        have : t.im < 1 := by rw [abs_of_pos hpos'] at h; exact h
        nlinarith
    · left; rw [him]; exact div_ne_zero hr hn.ne'

/-- `L(i/t) = -i arctan t` on the arctangent cut plane. -/
theorem logarithm_I_div {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) :
    LogarithmContinuedFraction.logarithm (I / t) = -I * Complex.arctan t := by
  have hs := Trigonometric.arctan_quotient_slit ht
  have h1 : 1 - t * I ≠ 0 := by
    intro h0; rw [h0, div_zero] at hs; exact Complex.slitPlane_ne_zero hs rfl
  have h2 : I / t - 1 ≠ 0 := by
    intro h0
    have : I = t := by field_simp at h0; linear_combination h0
    rw [← this] at ht
    simp [mem_arctanCutPlane] at ht
  have he : (I / t + 1) / (I / t - 1) = ((1 + t * I) / (1 - t * I))⁻¹ := by
    have h3 : 1 + t * I ≠ 0 := by
      intro h0
      have : t = I := by linear_combination (-I) * h0 + t * I_sq
      rw [this] at ht
      simp [mem_arctanCutPlane] at ht
    rw [inv_div, div_eq_div_iff h2 h3]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [LogarithmContinuedFraction.logarithm, he,
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hs), Complex.arctan]
  ring_nf; rw [I_sq]; ring


/-- DLMF 4.25.2 in unit-denominator form for real `0 < |a| < 1`. -/
theorem tendsto_elem_real {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0) {t : ℂ} (ht0 : t ≠ 0)
    (ht : t ∈ arctanCutPlane) :
    Tendsto (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).convs atTop
      (𝓝 (Complex.tan (a * Complex.arctan t))) := by
  have h := (tendsto_real ha ha0 (I_div_mem ht0 ht)).const_mul (I * a)
  simp_rw [← convs_eq_numer (a : ℂ) ht0] at h
  convert h using 2
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  rw [target, logarithm_I_div ht0 ht,
    show (a : ℂ) * (-I * Complex.arctan t) = (-(a * Complex.arctan t)) * I by ring,
    Complex.tanh_mul_I, Complex.tan_neg]
  field_simp
  ring_nf
  rw [I_sq]; ring


open DLMF.Confluent.LegendreFractionComplex in
/-- A parabola with a margin around `u = t²/4` for `t` in the arctangent cut plane. -/
theorem exists_omega {t : ℂ} (ht : t ∈ arctanCutPlane) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ 0 < ω.re ∧ ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re < ω.re ^ 2 / 2 := by
  set u := t ^ 2 / 4
  by_cases hs : u ∈ slitPlane
  · have hs' : (starRingEnd ℂ) u ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simpa using hs
    refine ⟨rot ((starRingEnd ℂ) u), norm_rot hs', re_rot_pos hs', ?_⟩
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hs
    have hc0 : (starRingEnd ℂ) u ≠ 0 := by simpa using hu0
    have h := rot_sq_mul_div hs' ((starRingEnd ℂ) u * u)
    rw [mul_div_cancel_left₀ _ hc0, Complex.norm_conj] at h
    rw [h]
    have hre : (((starRingEnd ℂ) u * u) / (‖u‖ : ℂ)).re = ‖u‖ := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu0
      rw [show ((‖u‖ ^ 2 : ℝ) : ℂ) / (‖u‖ : ℂ) = ((‖u‖ : ℝ) : ℂ) by
        push_cast; field_simp, ofReal_re]
    rw [hre, sub_self]
    have := re_rot_pos hs'
    positivity
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    obtain ⟨hre, him⟩ := hs
    have hu' : u = t ^ 2 / 4 := rfl
    have hure : u.re = (t.re ^ 2 - t.im ^ 2) / 4 := by
      rw [hu']; simp [sq]
    have huim : u.im = t.re * t.im / 2 := by
      rw [hu']; simp [sq]; ring
    have htre : t.re = 0 := by
      by_contra h0
      have : t.im = 0 := by
        rw [huim] at him
        rcases mul_eq_zero.mp (by linarith : t.re * t.im = 0) with h | h
        · exact absurd h h0
        · exact h
      rw [hure, this] at hre
      have : t.re ^ 2 ≤ 0 := by linarith
      exact h0 (by nlinarith [sq_nonneg t.re])
    have hti : |t.im| < 1 := by
      rcases ht with h | h
      · exact absurd htre h
      · exact h
    have hnu : ‖u‖ = -u.re := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, him]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hre]
    simp only [one_pow, one_mul, one_re]
    rw [hnu, hure, htre]
    have : t.im ^ 2 < 1 := by nlinarith [abs_nonneg t.im, sq_abs t.im]
    nlinarith

open DLMF.Confluent.LegendreFractionComplex in
/-- Perturbation of the parabola quantity. -/
theorem parabola_perturb {ω u ρ : ℂ} (hω : ‖ω‖ = 1) :
    ‖ρ * u‖ - (ω ^ 2 * (ρ * u)).re ≤ (‖u‖ - (ω ^ 2 * u).re) + 2 * ‖u‖ * ‖ρ - 1‖ := by
  have h1 : ‖ρ * u‖ ≤ ‖u‖ + ‖u‖ * ‖ρ - 1‖ := by
    calc ‖ρ * u‖ = ‖u + (ρ - 1) * u‖ := by ring_nf
      _ ≤ ‖u‖ + ‖(ρ - 1) * u‖ := norm_add_le _ _
      _ = ‖u‖ + ‖u‖ * ‖ρ - 1‖ := by rw [norm_mul]; ring
  have h2 : (ω ^ 2 * u).re - ‖u‖ * ‖ρ - 1‖ ≤ (ω ^ 2 * (ρ * u)).re := by
    have e : ω ^ 2 * (ρ * u) = ω ^ 2 * u + ω ^ 2 * ((ρ - 1) * u) := by ring
    rw [e, add_re]
    have : -‖u‖ * ‖ρ - 1‖ ≤ (ω ^ 2 * ((ρ - 1) * u)).re := by
      have h := Complex.abs_re_le_norm (ω ^ 2 * ((ρ - 1) * u))
      rw [norm_mul, norm_pow, hω, one_pow, one_mul, norm_mul] at h
      have := (abs_le.mp h).1
      linarith
    linarith
  linarith

/-- The elements beyond the first are `ρ_k(a) · t²/4`. -/
theorem elem_eq_mul {a t : ℂ} {k : ℕ} (hk : 1 ≤ k) :
    elem a t k = (4 * ((k : ℂ) ^ 2 - a ^ 2) / ((2 * k - 1) * (2 * k + 1))) * (t ^ 2 / 4) := by
  simp only [elem, show k ≠ 0 by omega, ↓reduceIte]
  ring

/-- `‖ρ_k(a) - 1‖ ≤ (1 + 4‖a‖²)/k`. -/
theorem norm_rho_sub_one_le {a : ℂ} {k : ℕ} (hk : 1 ≤ k) :
    ‖4 * ((k : ℂ) ^ 2 - a ^ 2) / ((2 * k - 1) * (2 * k + 1)) - 1‖ ≤ (1 + 4 * ‖a‖ ^ 2) / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : ((2 * (k : ℂ) - 1) * (2 * k + 1)) = (((2 * k - 1) * (2 * k + 1) : ℝ) : ℂ) := by
    push_cast; ring
  have hDpos : (0 : ℝ) < (2 * k - 1) * (2 * k + 1) := by nlinarith
  have e : 4 * ((k : ℂ) ^ 2 - a ^ 2) / ((2 * k - 1) * (2 * k + 1)) - 1 =
      (1 - 4 * a ^ 2) / (((2 * k - 1) * (2 * k + 1) : ℝ) : ℂ) := by
    rw [← hD]
    have : ((2 * (k : ℂ) - 1) * (2 * k + 1)) ≠ 0 := by rw [hD]; exact_mod_cast hDpos.ne'
    rw [div_sub_one this]
    congr 1
    ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
  have hnum : ‖1 - 4 * a ^ 2‖ ≤ 1 + 4 * ‖a‖ ^ 2 := by
    calc ‖1 - 4 * a ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖4 * a ^ 2‖ := norm_sub_le _ _
      _ = 1 + 4 * ‖a‖ ^ 2 := by simp [norm_pow]
  rw [div_le_div_iff₀ hDpos (by linarith)]
  calc ‖1 - 4 * a ^ 2‖ * k ≤ (1 + 4 * ‖a‖ ^ 2) * k := by gcongr
    _ ≤ (1 + 4 * ‖a‖ ^ 2) * ((2 * k - 1) * (2 * k + 1)) := by gcongr; nlinarith


open DLMF.Confluent.LegendreFractionComplex

/-- Far out, the elements satisfy the parabola condition uniformly for `‖a‖ < R`. -/
theorem parabola_elem_big {t ω : ℂ} (hω : ‖ω‖ = 1) {R : ℝ} {a : ℂ} (ha : ‖a‖ < R) {k : ℕ}
    (hk : 1 ≤ k)
    (hJ : (‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re) + 2 * ‖t ^ 2 / 4‖ * ((1 + 4 * R ^ 2) / k) ≤
      ω.re ^ 2 / 2) :
    Parabola ω (elem a t k) := by
  unfold Parabola
  rw [elem_eq_mul hk]
  refine (parabola_perturb hω).trans (le_trans ?_ hJ)
  have h1 := norm_rho_sub_one_le (a := a) hk
  have h2 : (1 + 4 * ‖a‖ ^ 2) / k ≤ (1 + 4 * R ^ 2) / k := by
    gcongr
  have := norm_nonneg (t ^ 2 / 4)
  nlinarith

/-- For real `1/2 ≤ a < 1` every element `k ≥ 1` satisfies the parabola condition. -/
theorem parabola_elem_real {t ω : ℂ} (hω : ‖ω‖ = 1)
    (hu : ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re ≤ ω.re ^ 2 / 2) {a : ℝ} (h1 : 1 / 2 ≤ a)
    (h2 : a < 1) {k : ℕ} (hk : 1 ≤ k) : Parabola ω (elem a t k) := by
  unfold Parabola
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ρ : ℝ := 4 * ((k : ℝ) ^ 2 - a ^ 2) / ((2 * k - 1) * (2 * k + 1)) with hρ
  have hDpos : (0 : ℝ) < (2 * k - 1) * (2 * k + 1) := by nlinarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by nlinarith) hDpos.le
  have hρ1 : ρ ≤ 1 := by rw [div_le_one hDpos]; nlinarith
  have he : elem a t k = (ρ : ℂ) * (t ^ 2 / 4) := by
    rw [elem_eq_mul hk, hρ]; push_cast; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
    show ω ^ 2 * ((ρ : ℂ) * (t ^ 2 / 4)) = (ρ : ℂ) * (ω ^ 2 * (t ^ 2 / 4)) by ring, re_ofReal_mul]
  have hb : 0 ≤ ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re := by
    have h := Complex.re_le_norm (ω ^ 2 * (t ^ 2 / 4))
    rw [norm_mul, norm_pow, hω, one_pow, one_mul] at h
    linarith
  nlinarith [hb]

/-- No element vanishes off `a ∈ {0, ±1, ±2, …}` and `t = 0`. -/
theorem elem_ne_zero {a t : ℂ} (ht0 : t ≠ 0) (ha0 : a ≠ 0)
    (hk : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ 2 ≠ a ^ 2) (k : ℕ) : elem a t k ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [elem, ha0, ht0]
  · simp only [elem, show k ≠ 0 by omega, ↓reduceIte]
    have hD : ((2 * (k : ℂ) - 1) * (2 * k + 1)) ≠ 0 := by
      have : (0 : ℝ) < (2 * k - 1) * (2 * k + 1) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      rw [show ((2 * (k : ℂ) - 1) * (2 * k + 1)) = (((2 * k - 1) * (2 * k + 1) : ℝ) : ℂ) by
        push_cast; ring]
      exact_mod_cast this.ne'
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hk k hk1)) (pow_ne_zero 2 ht0)) hD

/-- Each element is an entire function of `a`. -/
theorem differentiable_elem (t : ℂ) (k : ℕ) : Differentiable ℂ (fun a => elem a t k) := by
  unfold elem
  split_ifs <;> fun_prop

/-- Points of `(1/2, 1) ⊂ ℝ` accumulate at `3/4` in `ℂ`. -/
theorem frequently_ofReal_Ioo' :
    ∃ᶠ w in 𝓝[≠] (3 / 4 : ℂ), w ∈ (fun x : ℝ => (x : ℂ)) '' Ioo (1 / 2) 1 := by
  have e : ((3 / 4 : ℝ) : ℂ) = 3 / 4 := by push_cast; ring
  rw [← e]
  have h : ∀ᶠ x in 𝓝[≠] (3 / 4 : ℝ), x ∈ Ioo (1 / 2 : ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  exact (Complex.tendsto_ofReal_nhdsNE _).frequently (h.frequently.mono fun x hx => ⟨x, hx, rfl⟩)

/-- Real parameters in `(1/2, 1)` satisfy the hypotheses of the real theorem. -/
theorem real_hyp {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    |x| < 1 ∧ x ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ 2 ≠ (x : ℂ) ^ 2 := by
  refine ⟨by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2], by linarith [hx.1], ?_⟩
  intro k hk h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : ((k : ℝ) ^ 2 : ℝ) = x ^ 2 := by exact_mod_cast h
  nlinarith [hx.1, hx.2]

/-- **Vitali's theorem for the tails.** -/
theorem exists_tail_limit {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) {ω : ℂ}
    (hω : ‖ω‖ = 1) (hc : 0 < ω.re)
    (hu : ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re < ω.re ^ 2 / 2) {R : ℝ} (hR : 1 ≤ R) {J : ℕ}
    (hJ : (‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re) +
      2 * ‖t ^ 2 / 4‖ * ((1 + 4 * R ^ 2) / (J + 1)) ≤ ω.re ^ 2 / 2) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (Metric.ball 0 R) ∧ ∀ a ∈ Metric.ball (0 : ℂ) R,
      Tendsto (GenContFract.ofFun 0 (fun k => elem a t (k + (J + 1))) (fun _ => 1)).convs atTop
        (𝓝 (q a)) := by
  set F : ℕ → ℂ → ℂ := fun n a =>
    (GenContFract.ofFun 0 (fun k => elem a t (k + (J + 1))) (fun _ => 1)).convs n
  have hpar : ∀ a ∈ Metric.ball (0 : ℂ) R, ∀ k, Parabola ω (elem a t (k + (J + 1))) := by
    intro a ha k
    refine parabola_elem_big hω (by simpa using ha) (by omega) (le_trans ?_ hJ)
    have h1 : (1 + 4 * R ^ 2) / ((k + (J + 1) : ℕ) : ℝ) ≤ (1 + 4 * R ^ 2) / (J + 1) := by
      gcongr
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have := norm_nonneg (t ^ 2 / 4)
    nlinarith
  have hF : ∀ n, DifferentiableOn ℂ (F n) (Metric.ball 0 R) := fun n =>
    GenContFract.ofFun_convs_differentiableOn (h := fun _ => 0)
      (a := fun k a => elem a t (k + (J + 1)))
      (b := fun _ _ => 1) (differentiableOn_const 0)
      (fun k => (differentiable_elem t _).differentiableOn) (fun _ => differentiableOn_const 1) n
      (fun a ha => (ofFun_parabola_bound hω hc (fun k _ => hpar a ha k) n).1)
  have hb : TauCeti.IsLocallyBoundedOn F (Metric.ball 0 R) :=
    DLMF.Confluent.IncompleteGammaFractions.isLocallyBoundedOn
      (β := fun a => 2 * ‖elem a t (0 + (J + 1))‖ / ω.re)
      (((differentiable_elem t _).continuous.norm.const_smul (2 : ℝ)).div_const _).continuousOn
      (fun n a ha => (ofFun_parabola_bound hω hc (fun k _ => hpar a ha k) n).2.1)
  set A : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ioo (1 / 2) 1
  have hAΩ : A ⊆ Metric.ball 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have h0 : (3 / 4 : ℂ) ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]; norm_num; linarith
  have hacc : AccPt (3 / 4 : ℂ) (𝓟 A) :=
    accPt_iff_frequently_nhdsNE.mpr frequently_ofReal_Ioo'
  obtain ⟨q, hq, -, hconv⟩ := TauCeti.vitali_of_tendsto Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hF hb hAΩ h0 hacc
    (g := fun a => limUnder atTop (fun n => F n a)) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx0, hxk⟩ := real_hyp hx
      obtain ⟨u, hu'⟩ := exists_tendsto_tail hω hc
        (fun k hk => parabola_elem_real hω hu.le hx.1.le hx.2 hk)
        (elem_ne_zero ht0 (by exact_mod_cast hx0) hxk) (tendsto_elem_real hx1 hx0 ht0 ht) (J + 1)
      exact tendsto_nhds_limUnder ⟨u, hu'⟩)
  exact ⟨q, hq, fun a ha => hconv.tendsto_at ha⟩


/-- `cos(a arctan t) ≠ 0` for real `|a| < 1`. -/
theorem cos_ne_zero_real {a : ℝ} (ha : |a| < 1) {t : ℂ} (ht0 : t ≠ 0)
    (ht : t ∈ arctanCutPlane) : Complex.cos (a * Complex.arctan t) ≠ 0 := by
  have h := cosh_ne_zero ha (I_div_mem ht0 ht)
  rwa [logarithm_I_div ht0 ht,
    show (a : ℂ) * (-I * Complex.arctan t) = -((a * Complex.arctan t) * I) by ring,
    Complex.cosh_neg, Complex.cosh_mul_I] at h

/-- An index beyond which the parabola condition holds uniformly for `‖a‖ < R`. -/
theorem exists_index {t ω : ℂ} (hu : ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re < ω.re ^ 2 / 2)
    (R : ℝ) : ∃ J : ℕ, (‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re) +
      2 * ‖t ^ 2 / 4‖ * ((1 + 4 * R ^ 2) / (J + 1)) ≤ ω.re ^ 2 / 2 := by
  set ε := ω.re ^ 2 / 2 - (‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re) with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * ‖t ^ 2 / 4‖ * (1 + 4 * R ^ 2) / ε)
  refine ⟨J, ?_⟩
  have hJ1 : (0 : ℝ) < J + 1 := by positivity
  have : 2 * ‖t ^ 2 / 4‖ * ((1 + 4 * R ^ 2) / (J + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hJ1]
    rw [div_lt_iff₀ hε0] at hJ
    nlinarith
  linarith

/-- **The limit relation on the parameter disc.** -/
theorem relation {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) {ω : ℂ}
    (hω : ‖ω‖ = 1) (hc : 0 < ω.re)
    (hu : ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re < ω.re ^ 2 / 2) {R : ℝ} (hR : 1 ≤ R) {J : ℕ}
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Metric.ball 0 R))
    (hT : ∀ a ∈ Metric.ball (0 : ℂ) R,
      Tendsto (GenContFract.ofFun 0 (fun k => elem a t (k + (J + 1))) (fun _ => 1)).convs atTop
        (𝓝 (q a))) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) R) :
    Complex.cos (a * Complex.arctan t) *
        ((GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums (J + 1) +
          (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums J * q a) =
      Complex.sin (a * Complex.arctan t) *
        ((GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens (J + 1) +
          (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens J * q a) := by
  have hcont := GenContFract.ofFun_continuants_differentiableOn (Ω := Metric.ball (0 : ℂ) R)
    (h := fun _ => 0) (a := fun k a => elem a t k) (b := fun _ _ => 1) (differentiableOn_const 0)
    (fun k => (differentiable_elem t k).differentiableOn) (fun _ => differentiableOn_const 1)
  have hd := fun n => (hcont n).1
  have hn := fun n => (hcont n).2
  set θ := Complex.arctan t
  set G : ℂ → ℂ := fun a => Complex.cos (a * θ) *
      ((GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums (J + 1) +
        (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums J * q a) -
      Complex.sin (a * θ) * ((GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens (J + 1) +
        (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens J * q a) with hGdef
  have hcos : Differentiable ℂ (fun a : ℂ => Complex.cos (a * θ)) := by fun_prop
  have hsin : Differentiable ℂ (fun a : ℂ => Complex.sin (a * θ)) := by fun_prop
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 R) :=
    (hcos.differentiableOn.mul ((hn (J + 1)).add ((hn J).mul hq))).sub
      (hsin.differentiableOn.mul ((hd (J + 1)).add ((hd J).mul hq)))
  obtain ⟨_, hu'⟩ : True ∧ ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re ≤ ω.re ^ 2 / 2 :=
    ⟨trivial, hu.le⟩
  have hreal : ∀ w ∈ (fun x : ℝ => (x : ℂ)) '' Ioo (1 / 2) 1, G w = 0 := by
    rintro _ ⟨x, hxI, rfl⟩
    obtain ⟨hx1, hx0, -⟩ := real_hyp hxI
    have hxB : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hxI.1, hxI.2]
    have h := nums_add_eq_mul_of_tail_compose (a := elem x t) (b := fun _ => 1) (J := J)
      (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc
        (fun k hk => parabola_elem_real hω hu' hxI.1.le hxI.2 (k := k + (J + 1)) (by omega)) m).1)
      (hT _ hxB) (tendsto_elem_real hx1 hx0 ht0 ht)
      (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc
        (fun k hk => parabola_elem_real hω hu' hxI.1.le hxI.2 hk) m).1)
    have hc0 := cos_ne_zero_real hx1 ht0 ht
    simp only [hGdef]
    rw [h, Complex.tan_eq_sin_div_cos]
    field_simp
    ring
  have hG0 := (hGd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (by rw [Metric.mem_ball, dist_zero_right]; norm_num; linarith : (3 / 4 : ℂ) ∈ _)
    (frequently_ofReal_Ioo'.mono hreal)
  have := hG0 ha
  simp only [hGdef, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

/-- DLMF 4.25.2 in unit-denominator form off `a ∈ {0, ±1, ±2, …}`. -/
theorem tendsto_of_ne {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) {a : ℂ} (ha0 : a ≠ 0)
    (hk : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ 2 ≠ a ^ 2)
    (hcos : Complex.cos (a * Complex.arctan t) ≠ 0) :
    Tendsto (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).convs atTop
      (𝓝 (Complex.tan (a * Complex.arctan t))) := by
  obtain ⟨ω, hω, hc, hu⟩ := exists_omega ht
  set R : ℝ := ‖a‖ + 1
  have hR : 1 ≤ R := by linarith [norm_nonneg a]
  obtain ⟨J, hJ⟩ := exists_index hu R
  obtain ⟨q, hq, hT⟩ := exists_tail_limit ht0 ht hω hc hu hR hJ
  have haB : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hrel0 := relation ht0 ht hω hc hu hR hq hT haB
  set g := GenContFract.ofFun 0 (elem a t) (fun _ => 1)
  have hrel : g.nums (J + 1) + g.nums J * q a =
      Complex.tan (a * Complex.arctan t) * (g.dens (J + 1) + g.dens J * q a) := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp
    linear_combination hrel0
  have hD := dens_add_ne_zero (fun k _ => elem_ne_zero ht0 ha0 hk k) hrel
  have hpar : ∀ k, Parabola ω (elem a t (k + (J + 1))) := by
    intro k
    refine parabola_elem_big hω (by simpa using haB) (by omega) (le_trans ?_ hJ)
    have h1 : (1 + 4 * R ^ 2) / ((k + (J + 1) : ℕ) : ℝ) ≤ (1 + 4 * R ^ 2) / (J + 1) := by
      gcongr
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have := norm_nonneg (t ^ 2 / 4)
    nlinarith
  have h := tendsto_convs_of_tail_compose (a := elem a t) (b := fun _ => 1) (J := J)
    (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc (fun k _ => hpar k) m).1)
    (hT a haB) hD
  rwa [hrel, mul_div_cancel_right₀ _ hD] at h


/-- At `a² = m²` the elements beyond index `m` are `ρ · t²/4` with real `0 < ρ < 1`. -/
theorem elem_int_eq {a t : ℂ} {m : ℕ} (hm : 1 ≤ m) (ham : a ^ 2 = (m : ℂ) ^ 2) {k : ℕ}
    (hk : m < k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ elem a t k = (ρ : ℂ) * (t ^ 2 / 4) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hDpos : (0 : ℝ) < (2 * k - 1) * (2 * k + 1) := by nlinarith
  refine ⟨4 * ((k : ℝ) ^ 2 - m ^ 2) / ((2 * k - 1) * (2 * k + 1)),
    div_pos (by nlinarith) hDpos, by rw [div_le_one hDpos]; nlinarith, ?_⟩
  rw [elem_eq_mul (by omega), ham]
  push_cast; ring

/-- At `a² = m²` the elements beyond index `m` satisfy the parabola condition. -/
theorem parabola_elem_int {a t ω : ℂ} (hω : ‖ω‖ = 1)
    (hu : ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re ≤ ω.re ^ 2 / 2) {m : ℕ} (hm : 1 ≤ m)
    (ham : a ^ 2 = (m : ℂ) ^ 2) {k : ℕ} (hk : m < k) : Parabola ω (elem a t k) := by
  obtain ⟨ρ, hρ0, hρ1, he⟩ := elem_int_eq (t := t) hm ham hk
  unfold Parabola
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
    show ω ^ 2 * ((ρ : ℂ) * (t ^ 2 / 4)) = (ρ : ℂ) * (ω ^ 2 * (t ^ 2 / 4)) by ring, re_ofReal_mul]
  have hb : 0 ≤ ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re := by
    have h := Complex.re_le_norm (ω ^ 2 * (t ^ 2 / 4))
    rw [norm_mul, norm_pow, hω, one_pow, one_mul] at h
    linarith
  nlinarith [hb]

/-- At `a² = m²`, the fraction after the vanishing element, closed by a tail limit `τ`,
has a nonvanishing denominator. -/
theorem tail_dens_add_ne_zero {a t ω : ℂ} (ht0 : t ≠ 0) (hω : ‖ω‖ = 1) (hc : 0 < ω.re)
    (hu : ‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re ≤ ω.re ^ 2 / 2) {j : ℕ}
    (ham : a ^ 2 = ((j + 1 : ℕ) : ℂ) ^ 2) (r : ℕ) {τ : ℂ}
    (hT : Tendsto (GenContFract.ofFun 0 (fun k => elem a t (k + (j + 1 + r + 1)))
      (fun _ => 1)).convs atTop (𝓝 τ)) :
    (GenContFract.ofFun 0 (fun k => elem a t (k + (j + 1))) (fun _ => 1)).dens (r + 1) +
      (GenContFract.ofFun 0 (fun k => elem a t (k + (j + 1))) (fun _ => 1)).dens r * τ ≠ 0 := by
  set Wa : ℕ → ℂ := fun k => if k = 0 then t ^ 2 / 4 else elem a t (k + (j + 1)) with hWa
  have hu0 : t ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 ht0) (by norm_num)
  have hWpar : ∀ k, Parabola ω (Wa k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [hWa, Parabola] using hu
    · simp only [hWa, show k ≠ 0 by omega, ↓reduceIte]
      exact parabola_elem_int hω hu (by omega) ham (by omega)
  have hWne : ∀ k, Wa k ≠ 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [hWa] using hu0
    · simp only [hWa, show k ≠ 0 by omega, ↓reduceIte]
      obtain ⟨ρ, hρ0, -, he⟩ := elem_int_eq (t := t) (by omega) ham (k := k + (j + 1)) (by omega)
      rw [he]; exact mul_ne_zero (by exact_mod_cast hρ0.ne') hu0
  have hWdens : ∀ n, (GenContFract.ofFun 0 Wa (fun _ => (1 : ℂ))).dens n =
      (GenContFract.ofFun 0 (fun k => elem a t (k + (j + 1))) (fun _ => 1)).dens n :=
    ofFun_dens_congr (fun k hk => by simp [hWa, show k ≠ 0 by omega])
  have hWtail : (fun k => Wa (k + (r + 1))) = fun k => elem a t (k + (j + 1 + r + 1)) := by
    funext k
    simp only [hWa, show k + (r + 1) ≠ 0 by omega, ↓reduceIte]
    congr 1
    omega
  have hTW : Tendsto (GenContFract.ofFun 0 (fun k => Wa (k + (r + 1))) (fun _ => (1 : ℂ))).convs
      atTop (𝓝 τ) := by
    rw [hWtail]; exact hT
  obtain ⟨w, hw⟩ := exists_tendsto_of_tail hω hc hWpar (r + 1) ⟨τ, hTW⟩
  have hWrel := nums_add_eq_mul_of_tail_compose (a := Wa) (b := fun _ => 1) (J := r)
    (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc
      (fun k _ => hWpar (k + (r + 1))) m).1) hTW hw
    (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc (fun k _ => hWpar k) m).1)
  have := dens_add_ne_zero (fun k _ => hWne k) hWrel
  rwa [hWdens, hWdens] at this

/-- At `a² = (j+1)²` the terminating convergent equals `tan(a arctan t)`. -/
theorem convs_int_eq {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) {a : ℂ} {j : ℕ}
    (ham : a ^ 2 = ((j + 1 : ℕ) : ℂ) ^ 2)
    (hcos : Complex.cos (a * Complex.arctan t) ≠ 0) :
    (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).convs (j + 1) =
      Complex.tan (a * Complex.arctan t) := by
  obtain ⟨ω, hω, hc, hu⟩ := exists_omega ht
  set R : ℝ := ‖a‖ + 1
  have hR : 1 ≤ R := by linarith [norm_nonneg a]
  obtain ⟨J0, hJ0⟩ := exists_index hu R
  set J := J0 + j + 1
  have hJ : (‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re) +
      2 * ‖t ^ 2 / 4‖ * ((1 + 4 * R ^ 2) / (J + 1)) ≤ ω.re ^ 2 / 2 := by
    refine le_trans ?_ hJ0
    have h1 : (1 + 4 * R ^ 2) / ((J : ℝ) + 1) ≤ (1 + 4 * R ^ 2) / (J0 + 1) := by
      gcongr
      simp only [J]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have := norm_nonneg (t ^ 2 / 4)
    nlinarith
  obtain ⟨q, hq, hT⟩ := exists_tail_limit ht0 ht hω hc hu hR hJ
  have haB : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hrel := relation ht0 ht hω hc hu hR hq hT haB
  obtain ⟨r, hr⟩ : ∃ r, J = j + 1 + r := ⟨J0, by simp only [J]; ring⟩
  rw [hr] at hrel hT
  set g := GenContFract.ofFun 0 (elem a t) (fun _ => (1 : ℂ))
  set T' := GenContFract.ofFun 0 (fun k => elem a t (k + (j + 1))) (fun _ => (1 : ℂ)) with hT'
  have hzero : elem a t (j + 1) = 0 := by
    simp only [elem, Nat.add_one_ne_zero, ↓reduceIte, ham, sub_self, zero_mul, zero_div]
  have hT'n : ∀ n, T'.nums n = 0 := ofFun_nums_eq_zero (by simpa using hzero)
  have hcomp : ∀ n, g.nums (j + 1 + n) = g.nums (j + 1) * T'.dens n ∧
      g.dens (j + 1 + n) = g.dens (j + 1) * T'.dens n := by
    intro n
    obtain ⟨c1, c2⟩ := GenContFract.ofFun_continuants_compose 0 (elem a t) (fun _ => (1 : ℂ)) j n
    change g.nums (j + 1 + n) = g.nums (j + 1) * T'.dens n + g.nums j * T'.nums n at c1
    change g.dens (j + 1 + n) = g.dens (j + 1) * T'.dens n + g.dens j * T'.nums n at c2
    rw [hT'n, mul_zero, add_zero] at c1 c2
    exact ⟨c1, c2⟩
  have hE0 := tail_dens_add_ne_zero ht0 hω hc hu.le ham r (hT a haB)
  obtain ⟨h1, h1'⟩ := hcomp (r + 1)
  obtain ⟨h0, h0'⟩ := hcomp r
  rw [← add_assoc] at h1 h1'
  rw [h1, h0, h1', h0'] at hrel
  have hnum : g.nums (j + 1) = Complex.tan (a * Complex.arctan t) * g.dens (j + 1) := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp
    exact mul_right_cancel₀ hE0 (by linear_combination hrel)
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at ham
    have : ((j + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : j + 1 ≠ 0))
    exact this (by rw [← ham]; ring)
  have hne : ∀ k ≤ j, elem a t k ≠ 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [elem, ha0, ht0]
    · simp only [elem, show k ≠ 0 by omega, ↓reduceIte]
      have hD : ((2 * (k : ℂ) - 1) * (2 * k + 1)) ≠ 0 := by
        have : (0 : ℝ) < (2 * k - 1) * (2 * k + 1) := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        rw [show ((2 * (k : ℂ) - 1) * (2 * k + 1)) = (((2 * k - 1) * (2 * k + 1) : ℝ) : ℂ) by
          push_cast; ring]
        exact_mod_cast this.ne'
      refine div_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 ht0)) hD
      rw [ham, sub_ne_zero]
      intro h
      have h2 : (k : ℝ) ^ 2 = ((j : ℝ) + 1) ^ 2 := by
        push_cast at h; exact_mod_cast h
      have hk' : (k : ℝ) < j + 1 := by exact_mod_cast (by omega : k < j + 1)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
  have hd0 : g.dens (j + 1) ≠ 0 := by
    simpa using dens_add_ne_zero (J := j) (τ := 0) hne (by simpa using hnum)
  change g.nums (j + 1) / g.dens (j + 1) = _
  rw [hnum, mul_div_cancel_right₀ _ hd0]


/-- `tan z` lies in the arctangent cut plane on the strip `|Re z| < π/2`. -/
theorem tan_mem {z : ℂ} (hz : |z.re| < π / 2) : Complex.tan z ∈ arctanCutPlane := by
  have hz1 := (abs_lt.mp hz).1
  have hz2 := (abs_lt.mp hz).2
  have hz0 : z ≠ π / 2 := by
    intro h; rw [h] at hz2; simp at hz2
  have hc := Complex.cos_ne_zero_of_arctan_bounds hz0 hz1 hz2.le
  set t := Complex.tan z with htdef
  have hr : (1 + t * I) / (1 - t * I) = exp (2 * z * I) := by
    have h1 : 1 + t * I = exp (z * I) / Complex.cos z := by
      rw [htdef, Complex.tan_eq_sin_div_cos, Complex.exp_mul_I]; field_simp
    have h2 : 1 - t * I = exp (-z * I) / Complex.cos z := by
      rw [htdef, Complex.tan_eq_sin_div_cos, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg]; field_simp; ring
    rw [h1, h2, div_div_div_cancel_right₀ hc, ← Complex.exp_sub]
    congr 1; ring
  have hs : (1 + t * I) / (1 - t * I) ∈ slitPlane := by
    rw [hr, Complex.exp_mem_slitPlane]
    have him : (2 * z * I).im = 2 * z.re := by simp
    rw [him, (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩]
    linarith
  by_contra h
  rw [mem_arctanCutPlane, not_or, not_not, not_lt] at h
  obtain ⟨hre, him⟩ := h
  set y := t.im
  have ht : t = I * y := by
    apply Complex.ext <;> simp [hre, y]
  rw [ht] at hs
  have e : (1 + I * (y : ℂ) * I) / (1 - I * y * I) = (((1 - y) / (1 + y) : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring_nf
  rw [e, Complex.mem_slitPlane_iff, ofReal_re, ofReal_im] at hs
  rcases hs with hs | hs
  · rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at him
      have : (1 - y) / (1 + y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    · rw [abs_of_neg hy] at him
      have : (1 - y) / (1 + y) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  · exact hs rfl


/-- DLMF 4.25.2. -/
theorem tan_scaled_continued_fraction' (a : ℂ) {z : ℂ} (hz : |z.re| < π / 2)
    (ha : Complex.cos (a * z) ≠ 0) :
    DLMF.Core.HasContinuedFraction
      (fun k => if k = 0 then a * Complex.tan z else ((k : ℂ) ^ 2 - a ^ 2) * (Complex.tan z) ^ 2)
      (fun k => 2 * k + 1) (Complex.tan (a * z)) := by
  have hz1 := (abs_lt.mp hz).1
  have hz2 := (abs_lt.mp hz).2
  have hz0 : z ≠ π / 2 := by
    intro h; rw [h] at hz2; simp at hz2
  have hθ : Complex.arctan (Complex.tan z) = z := Complex.arctan_tan hz0 hz1 hz2.le
  have ht := tan_mem hz
  set t := Complex.tan z
  by_cases ht0 : t = 0
  · -- `tan z = 0` forces `z = 0`
    have hc := Complex.cos_ne_zero_of_arctan_bounds hz0 hz1 hz2.le
    have hs : Complex.sin z = 0 := by
      have : Complex.sin z / Complex.cos z = 0 := by rw [← Complex.tan_eq_sin_div_cos]; exact ht0
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · exact absurd h hc
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
    have hzre : z.re = k * π := by
      have hre := congrArg Complex.re hk
      simp at hre
      linarith
    have hk0 : k = 0 := by
      rw [hzre, abs_mul, abs_of_pos Real.pi_pos] at hz
      have : |(k : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
      have : |k| < 1 := by
        have h' : (|k| : ℝ) < 1 := by linarith
        exact_mod_cast h'
      exact Int.abs_lt_one_iff.mp this
    have hz' : z = 0 := by
      have := hk.symm; rw [hk0] at this; exact (by simpa using this : (0 : ℂ) = z).symm
    rw [hz', mul_zero, Complex.tan_zero]
    exact hasContinuedFraction_of_forall_eq_zero fun k => by
      by_cases hk : k = 0 <;> simp [hk, ht0]
  by_cases hk : ∃ k : ℕ, 1 ≤ k ∧ (k : ℂ) ^ 2 = a ^ 2
  · obtain ⟨m, hm1, hm⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    unfold DLMF.Core.HasContinuedFraction
    have hcos : Complex.cos (a * Complex.arctan t) ≠ 0 := by rw [hθ]; exact ha
    have hval := convs_int_eq ht0 ht hm.symm hcos
    rw [hθ, convs_elem_eq] at hval
    rw [← hval]
    refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun N hN => ?_
    refine continuedFractionTail_eq_of_eq_zero (by omega) (fun k hk1 hk2 => ?_) ?_ hN
    · simp only [show k ≠ 0 by omega, ↓reduceIte]
      refine mul_ne_zero ?_ (pow_ne_zero 2 ht0)
      rw [← hm, sub_ne_zero]
      intro h
      have h2 : (k : ℝ) ^ 2 = ((j : ℝ) + 1) ^ 2 := by
        push_cast at h; exact_mod_cast h
      have hk' : (k : ℝ) < j + 1 := by exact_mod_cast hk2
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, ← hm, sub_self, zero_mul]
  push Not at hk
  have hnz : ∀ k : ℕ, 1 ≤ k →
      (if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2) ≠ 0 := by
    intro k hk1
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    exact mul_ne_zero (sub_ne_zero.mpr (hk k hk1)) (pow_ne_zero 2 ht0)
  rw [DLMF.Confluent.IncompleteGammaFractions.hasContinuedFraction_iff hnz]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, Complex.tan_zero]
    have h0 : ∀ n, (GenContFract.ofFun 0 (fun k => if k = 0 then (0 : ℂ) else
        ((k : ℂ) ^ 2 - 0 ^ 2) * t ^ 2) (fun k => 2 * (k : ℂ) + 1)).convs n = 0 := by
      intro n
      change (GenContFract.ofFun 0 _ _).nums n / _ = 0
      rw [ofFun_nums_eq_zero (by simp), zero_div]
    exact tendsto_const_nhds.congr fun n => (h0 n).symm
  have hcos : Complex.cos (a * Complex.arctan t) ≠ 0 := by rw [hθ]; exact ha
  have h := tendsto_of_ne ht0 ht ha0 hk hcos
  rw [hθ] at h
  exact h.congr fun n => convs_elem_eq a t n

/-- **Projective limit.** Off `a ∈ {0, ±1, …}`, far out the continuants of the fraction are
common multiples of a pair tending to a nonzero `(α, β)` with `cos(aθ) α = sin(aθ) β`. -/
theorem proj_of_ne {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) {a : ℂ} (ha0 : a ≠ 0)
    (hk : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ 2 ≠ a ^ 2) :
    ∃ (J : ℕ) (α β : ℂ) (u v w : ℕ → ℂ), (α = 0 → β ≠ 0) ∧
      Complex.cos (a * Complex.arctan t) * α = Complex.sin (a * Complex.arctan t) * β ∧
      Tendsto u atTop (𝓝 α) ∧ Tendsto v atTop (𝓝 β) ∧ (∀ n, w n ≠ 0) ∧
      ∀ n, (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums (J + 1 + n) = w n * u n ∧
        (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens (J + 1 + n) = w n * v n := by
  obtain ⟨ω, hω, hc, hu⟩ := exists_omega ht
  set R : ℝ := ‖a‖ + 1
  have hR : 1 ≤ R := by linarith [norm_nonneg a]
  obtain ⟨J, hJ⟩ := exists_index hu R
  obtain ⟨q, hq, hT⟩ := exists_tail_limit ht0 ht hω hc hu hR hJ
  have haB : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hrel := relation ht0 ht hω hc hu hR hq hT haB
  set g := GenContFract.ofFun 0 (elem a t) (fun _ => 1)
  set T := GenContFract.ofFun 0 (fun k => elem a t (k + (J + 1))) (fun _ => (1 : ℂ))
  have hpar : ∀ k, Parabola ω (elem a t (k + (J + 1))) := by
    intro k
    refine parabola_elem_big hω (by simpa using haB) (by omega) (le_trans ?_ hJ)
    have h1 : (1 + 4 * R ^ 2) / ((k + (J + 1) : ℕ) : ℝ) ≤ (1 + 4 * R ^ 2) / (J + 1) := by
      gcongr
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have := norm_nonneg (t ^ 2 / 4)
    nlinarith
  have hTd : ∀ n, T.dens n ≠ 0 := fun n =>
    (ofFun_parabola_bound hω hc (fun k _ => hpar k) n).1
  refine ⟨J, g.nums (J + 1) + g.nums J * q a, g.dens (J + 1) + g.dens J * q a,
    fun n => g.nums (J + 1) + g.nums J * T.convs n, fun n => g.dens (J + 1) + g.dens J * T.convs n,
    T.dens, ?_, hrel, ?_, ?_, hTd, fun n => ?_⟩
  · intro h0
    exact dens_add_ne_zero (fun k _ => elem_ne_zero ht0 ha0 hk k) (v := 0) (by rw [h0, zero_mul])
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hT a haB))
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hT a haB))
  · obtain ⟨c1, c2⟩ := GenContFract.ofFun_continuants_compose 0 (elem a t) (fun _ => (1 : ℂ)) J n
    have key : ∀ x y d m : ℂ, d ≠ 0 → x * d + y * m = d * (x + y * (m / d)) := by
      intro x y d m hd; field_simp
    exact ⟨c1.trans (key _ _ _ _ (hTd n)), c2.trans (key _ _ _ _ (hTd n))⟩

/-- **Terminating case, projectively.** For `a² = (j + 1)²` the continuants at `j + 1` satisfy
`cos(aθ) A = sin(aθ) B` and do not both vanish. -/
theorem proj_int {t : ℂ} (ht0 : t ≠ 0) (ht : t ∈ arctanCutPlane) {a : ℂ} {j : ℕ}
    (ham : a ^ 2 = ((j + 1 : ℕ) : ℂ) ^ 2) :
    Complex.cos (a * Complex.arctan t) *
        (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums (j + 1) =
      Complex.sin (a * Complex.arctan t) *
        (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens (j + 1) ∧
    ((GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums (j + 1) = 0 →
      (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens (j + 1) ≠ 0) := by
  obtain ⟨ω, hω, hc, hu⟩ := exists_omega ht
  set R : ℝ := ‖a‖ + 1
  have hR : 1 ≤ R := by linarith [norm_nonneg a]
  obtain ⟨J0, hJ0⟩ := exists_index hu R
  set J := J0 + j + 1
  have hJ : (‖t ^ 2 / 4‖ - (ω ^ 2 * (t ^ 2 / 4)).re) +
      2 * ‖t ^ 2 / 4‖ * ((1 + 4 * R ^ 2) / (J + 1)) ≤ ω.re ^ 2 / 2 := by
    refine le_trans ?_ hJ0
    have h1 : (1 + 4 * R ^ 2) / ((J : ℝ) + 1) ≤ (1 + 4 * R ^ 2) / (J0 + 1) := by
      gcongr
      simp only [J]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have := norm_nonneg (t ^ 2 / 4)
    nlinarith
  obtain ⟨q, hq, hT⟩ := exists_tail_limit ht0 ht hω hc hu hR hJ
  have haB : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hrel := relation ht0 ht hω hc hu hR hq hT haB
  obtain ⟨r, hr⟩ : ∃ r, J = j + 1 + r := ⟨J0, by simp only [J]; ring⟩
  rw [hr] at hrel hT
  set g := GenContFract.ofFun 0 (elem a t) (fun _ => (1 : ℂ))
  set T' := GenContFract.ofFun 0 (fun k => elem a t (k + (j + 1))) (fun _ => (1 : ℂ)) with hT'
  have hzero : elem a t (j + 1) = 0 := by
    simp only [elem, Nat.add_one_ne_zero, ↓reduceIte, ham, sub_self, zero_mul, zero_div]
  have hT'n : ∀ n, T'.nums n = 0 := ofFun_nums_eq_zero (by simpa using hzero)
  have hcomp : ∀ n, g.nums (j + 1 + n) = g.nums (j + 1) * T'.dens n ∧
      g.dens (j + 1 + n) = g.dens (j + 1) * T'.dens n := by
    intro n
    obtain ⟨c1, c2⟩ := GenContFract.ofFun_continuants_compose 0 (elem a t) (fun _ => (1 : ℂ)) j n
    change g.nums (j + 1 + n) = g.nums (j + 1) * T'.dens n + g.nums j * T'.nums n at c1
    change g.dens (j + 1 + n) = g.dens (j + 1) * T'.dens n + g.dens j * T'.nums n at c2
    rw [hT'n, mul_zero, add_zero] at c1 c2
    exact ⟨c1, c2⟩
  have hE0 := tail_dens_add_ne_zero ht0 hω hc hu.le ham r (hT a haB)
  obtain ⟨h1, h1'⟩ := hcomp (r + 1)
  obtain ⟨h0, h0'⟩ := hcomp r
  rw [← add_assoc] at h1 h1'
  rw [h1, h0, h1', h0'] at hrel
  have hcs : Complex.cos (a * Complex.arctan t) * g.nums (j + 1) =
      Complex.sin (a * Complex.arctan t) * g.dens (j + 1) :=
    mul_right_cancel₀ hE0 (by linear_combination hrel)
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at ham
    have : ((j + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : j + 1 ≠ 0))
    exact this (by rw [← ham]; ring)
  have hne : ∀ k ≤ j, elem a t k ≠ 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [elem, ha0, ht0]
    · simp only [elem, show k ≠ 0 by omega, ↓reduceIte]
      have hD : ((2 * (k : ℂ) - 1) * (2 * k + 1)) ≠ 0 := by
        have : (0 : ℝ) < (2 * k - 1) * (2 * k + 1) := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        rw [show ((2 * (k : ℂ) - 1) * (2 * k + 1)) = (((2 * k - 1) * (2 * k + 1) : ℝ) : ℂ) by
          push_cast; ring]
        exact_mod_cast this.ne'
      refine div_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 ht0)) hD
      rw [ham, sub_ne_zero]
      intro h
      have h2 : (k : ℝ) ^ 2 = ((j : ℝ) + 1) ^ 2 := by
        push_cast at h; exact_mod_cast h
      have hk' : (k : ℝ) < j + 1 := by exact_mod_cast (by omega : k < j + 1)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
  refine ⟨hcs, fun h0 => ?_⟩
  simpa using dens_add_ne_zero (J := j) (τ := 0) (v := 0) hne (by simpa using h0)


/-- The unit-denominator continuants are a common nonzero multiple of the native ones. -/
theorem elem_continuants (a t : ℂ) (n : ℕ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).nums n = κ *
        (GenContFract.ofFun 0 (fun k => if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2)
          (fun k => 2 * k + 1)).nums n ∧
      (GenContFract.ofFun 0 (elem a t) (fun _ => 1)).dens n = κ *
        (GenContFract.ofFun 0 (fun k => if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2)
          (fun k => 2 * k + 1)).dens n := by
  have hr : ∀ k : ℕ, (1 / (2 * (k : ℂ) + 1)) ≠ 0 := fun k => by
    refine one_div_ne_zero ?_
    exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  obtain ⟨hd, hn⟩ := GenContFract.ofFun_continuants_equiv (h := (0 : ℂ))
    (fun k : ℕ => 1 / (2 * (k : ℂ) + 1)) n
    (a := fun k => if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2)
    (b := fun k => 2 * k + 1)
  have he : (fun k : ℕ => (if k = 0 then 1 / (2 * ((0 : ℕ) : ℂ) + 1) else
      1 / (2 * ((k - 1 : ℕ) : ℂ) + 1) * (1 / (2 * (k : ℂ) + 1))) *
      (if k = 0 then a * t else ((k : ℂ) ^ 2 - a ^ 2) * t ^ 2)) = elem a t := by
    funext k
    rcases k with _ | k
    · simp [elem]
    · simp only [elem, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h3 : (2 * ((k + 1 : ℕ) : ℂ) - 1) = 2 * (k : ℂ) + 1 := by push_cast; ring
      rw [h3]
      have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
      have h2 : (2 * ((k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by omega : 2 * (k + 1) + 1 ≠ 0)
      field_simp
  have hb : (fun k : ℕ => 1 / (2 * (k : ℂ) + 1) * (2 * k + 1)) = fun _ => 1 := by
    funext k
    have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    field_simp
  rw [he, hb] at hd hn
  exact ⟨_, Finset.prod_ne_zero_iff.mpr fun k _ => hr k, hn, hd⟩

/-- The Möbius map `(N, D) ↦ 2aN/(iaD - aN)` taking DLMF 4.25.2 at `ia` to DLMF 4.25.5. -/
noncomputable def phi (a N D : ℂ) : ℂ := 2 * a * N / (I * a * D - a * N)

/-- `phi` is homogeneous of degree zero. -/
theorem phi_mul (a : ℂ) {κ : ℂ} (hκ : κ ≠ 0) (N D : ℂ) : phi a (κ * N) (κ * D) = phi a N D := by
  unfold phi
  rw [show 2 * a * (κ * N) = κ * (2 * a * N) by ring,
    show I * a * (κ * D) - a * (κ * N) = κ * (I * a * D - a * N) by ring, mul_div_mul_left _ _ hκ]

/-- The value of `phi` on the projective point `(sin(iaθ) : cos(iaθ))`. -/
theorem phi_target {a θ α β : ℂ} (ha0 : a ≠ 0) (hαβ : α = 0 → β ≠ 0)
    (hrel : Complex.cos (I * a * θ) * α = Complex.sin (I * a * θ) * β) :
    phi a α β = exp (2 * a * θ) - 1 ∧ I * a * β - a * α ≠ 0 := by
  have hc : Complex.cos (I * a * θ) = Complex.cosh (a * θ) := by
    rw [show I * a * θ = (a * θ) * I by ring, Complex.cos_mul_I]
  have hs : Complex.sin (I * a * θ) = Complex.sinh (a * θ) * I := by
    rw [show I * a * θ = (a * θ) * I by ring, Complex.sin_mul_I]
  rw [hc, hs] at hrel
  set x := a * θ with hx
  have hm : exp x * exp (-x) = 1 := by rw [← Complex.exp_add]; simp
  have h2x : exp (2 * a * θ) = exp x * exp x := by
    rw [show 2 * a * θ = x + x by rw [hx]; ring, Complex.exp_add]
  have hcs : Complex.cosh x - Complex.sinh x = exp (-x) := by
    rw [Complex.cosh, Complex.sinh]; ring
  have key : Complex.cosh x * (I * a * β - a * α) = I * a * β * exp (-x) := by
    rw [← hcs]; linear_combination (-a) * hrel
  have hden : I * a * β - a * α ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    have hβ : β = 0 := by
      have := key.symm
      simpa [ha0, Complex.exp_ne_zero, I_ne_zero] using this
    have h1 : a * (α - I * β) = 0 := by linear_combination -h0
    have hα : α = I * β := by
      have := (mul_eq_zero.mp h1).resolve_left ha0
      linear_combination this
    exact hαβ (by rw [hα, hβ, mul_zero]) hβ
  refine ⟨?_, hden⟩
  unfold phi
  rw [h2x]
  by_cases hch : Complex.cosh x = 0
  · have hsh : Complex.sinh x ≠ 0 := by
      intro h0
      have := Complex.cosh_sq_sub_sinh_sq x
      rw [hch, h0] at this; norm_num at this
    have hβ : β = 0 := by
      rw [hch, zero_mul] at hrel
      have := hrel.symm
      simpa [hsh, I_ne_zero] using this
    have hα : α ≠ 0 := fun h => hαβ h hβ
    have he : exp x * exp x = -1 := by
      rw [Complex.cosh] at hch
      linear_combination (2 * exp x) * hch - hm
    rw [he, hβ, mul_zero, zero_sub, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero ha0 hα))]
    ring
  · rw [div_eq_iff hden]
    apply mul_left_cancel₀ hch
    rw [Complex.sinh] at hrel
    linear_combination (2 * a) * hrel - (exp x * exp x - 1) * key - I * a * β * exp x * hm


/-- The continuants of DLMF 4.25.5 in terms of those of DLMF 4.25.2 at `ia` and `t = 1/z`. -/
theorem f5_continuants (a : ℂ) {z : ℂ} (hz0 : z ≠ 0) (n : ℕ) :
    I * a * (GenContFract.ofFun 0 (fun k => if k = 0 then 2 * a else a ^ 2 + (k : ℂ) ^ 2)
        (fun k => if k = 0 then z - a else (2 * k + 1) * z)).nums n =
      z ^ n * (2 * a * (GenContFract.ofFun 0 (fun k => if k = 0 then I * a * z⁻¹
        else ((k : ℂ) ^ 2 - (I * a) ^ 2) * z⁻¹ ^ 2) (fun k => 2 * k + 1)).nums n) ∧
    I * a * (GenContFract.ofFun 0 (fun k => if k = 0 then 2 * a else a ^ 2 + (k : ℂ) ^ 2)
        (fun k => if k = 0 then z - a else (2 * k + 1) * z)).dens n =
      z ^ n * (I * a * (GenContFract.ofFun 0 (fun k => if k = 0 then I * a * z⁻¹
        else ((k : ℂ) ^ 2 - (I * a) ^ 2) * z⁻¹ ^ 2) (fun k => 2 * k + 1)).dens n -
        a * (GenContFract.ofFun 0 (fun k => if k = 0 then I * a * z⁻¹
        else ((k : ℂ) ^ 2 - (I * a) ^ 2) * z⁻¹ ^ 2) (fun k => 2 * k + 1)).nums n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [GenContFract.ofFun_nums_zero, GenContFract.ofFun_nums_zero,
        GenContFract.ofFun_dens_zero, GenContFract.ofFun_dens_zero]
      simp
    · rw [zero_add, GenContFract.ofFun_nums_one, GenContFract.ofFun_nums_one,
        GenContFract.ofFun_dens_one, GenContFract.ofFun_dens_one]
      simp only [↓reduceIte, mul_zero, zero_add, pow_one, Nat.cast_zero]
      constructor
      · field_simp
      · field_simp
    · obtain ⟨h1n, h1d⟩ := ih (n + 1) (by omega)
      obtain ⟨h0n, h0d⟩ := ih n (by omega)
      rw [show n + 1 + 1 = n + 2 from rfl, GenContFract.ofFun_nums_add_two,
        GenContFract.ofFun_nums_add_two, GenContFract.ofFun_dens_add_two,
        GenContFract.ofFun_dens_add_two]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      set G := GenContFract.ofFun 0 (fun k => if k = 0 then I * a * z⁻¹
        else ((k : ℂ) ^ 2 - (I * a) ^ 2) * z⁻¹ ^ 2) (fun k => 2 * (k : ℂ) + 1)
      have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      have hI : (I * a) ^ 2 = -a ^ 2 := by rw [mul_pow, I_sq]; ring
      rw [hI]
      constructor
      · linear_combination ((2 * ((n + 1 : ℕ) : ℂ) + 1) * z) * h1n +
          (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) * h0n -
          (2 * a * (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) * G.nums n * z ^ n * (z * z⁻¹ + 1)) * hw
      · linear_combination ((2 * ((n + 1 : ℕ) : ℂ) + 1) * z) * h1d +
          (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) * h0d -
          ((a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) * (I * a * G.dens n - a * G.nums n) * z ^ n *
            (z * z⁻¹ + 1)) * hw


/-- The convergents of DLMF 4.25.5 are `phi` of the unit-denominator continuants of DLMF 4.25.2
at `ia` and `t = 1/z`. -/
theorem convs_five_eq {a z : ℂ} (ha0 : a ≠ 0) (hz0 : z ≠ 0) (n : ℕ) :
    (GenContFract.ofFun 0 (fun k => if k = 0 then 2 * a else a ^ 2 + (k : ℂ) ^ 2)
        (fun k => if k = 0 then z - a else (2 * k + 1) * z)).convs n =
      phi a ((GenContFract.ofFun 0 (elem (I * a) z⁻¹) (fun _ => 1)).nums n)
        ((GenContFract.ofFun 0 (elem (I * a) z⁻¹) (fun _ => 1)).dens n) := by
  obtain ⟨hn, hd⟩ := f5_continuants a hz0 n
  obtain ⟨κ, hκ, hen, hed⟩ := elem_continuants (I * a) z⁻¹ n
  rw [hen, hed, phi_mul _ hκ]
  have hIa : I * a ≠ 0 := mul_ne_zero I_ne_zero ha0
  change _ / _ = _
  rw [← mul_div_mul_left _ _ hIa, hn, hd, mul_div_mul_left _ _ (pow_ne_zero n hz0)]
  rfl

/-- DLMF 4.25.5, with the statement of `DLMF.Elementary.exp_arccot_continued_fraction`. -/
theorem exp_arccot_continued_fraction' (a : ℂ) {z : ℂ} (hz : z ∈ arccotCutPlane) :
    DLMF.Core.HasContinuedFraction (fun k => if k = 0 then 2 * a else a ^ 2 + (k : ℂ) ^ 2)
      (fun k => if k = 0 then z - a else (2 * k + 1) * z)
      (Complex.exp (2 * a * arccotPrincipal z) - 1) := by
  have hz0 : z ≠ 0 := hz.1
  have ht : z⁻¹ ∈ arctanCutPlane := hz.2
  have ht0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  rw [arccotPrincipal_def]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [mul_zero, zero_mul, Complex.exp_zero, sub_self]
    have hnz : ∀ k : ℕ, 1 ≤ k → (if k = 0 then (0 : ℂ) else 0 ^ 2 + (k : ℂ) ^ 2) ≠ 0 := by
      intro k hk1
      simp only [show k ≠ 0 by omega, ↓reduceIte]
      have : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      simpa using this
    rw [DLMF.Confluent.IncompleteGammaFractions.hasContinuedFraction_iff hnz]
    refine tendsto_const_nhds.congr fun n => ?_
    change (0 : ℂ) = (GenContFract.ofFun 0 _ _).nums n / _
    rw [ofFun_nums_eq_zero (by simp), zero_div]
  have hIa : I * a ≠ 0 := mul_ne_zero I_ne_zero ha0
  have hsq : ∀ k : ℕ, a ^ 2 + (k : ℂ) ^ 2 = (k : ℂ) ^ 2 - (I * a) ^ 2 := fun k => by
    rw [mul_pow, I_sq]; ring
  by_cases hk : ∃ k : ℕ, 1 ≤ k ∧ (k : ℂ) ^ 2 = (I * a) ^ 2
  · obtain ⟨m, hm1, hm⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hrel, hne⟩ := proj_int ht0 ht hm.symm
    obtain ⟨hval, -⟩ := phi_target ha0 hne hrel
    unfold DLMF.Core.HasContinuedFraction
    rw [← hval, ← convs_five_eq ha0 hz0]
    refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun N hN => ?_
    refine continuedFractionTail_eq_of_eq_zero (by omega) (fun k hk1 hk2 => ?_) ?_ hN
    · simp only [show k ≠ 0 by omega, ↓reduceIte, hsq]
      rw [← hm, sub_ne_zero]
      intro h
      have h2 : (k : ℝ) ^ 2 = ((j : ℝ) + 1) ^ 2 := by
        push_cast at h; exact_mod_cast h
      have hk' : (k : ℝ) < j + 1 := by exact_mod_cast hk2
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, hsq, ← hm, sub_self]
  push Not at hk
  have hnz : ∀ k : ℕ, 1 ≤ k → (if k = 0 then 2 * a else a ^ 2 + (k : ℂ) ^ 2) ≠ 0 := by
    intro k hk1
    simp only [show k ≠ 0 by omega, ↓reduceIte, hsq]
    exact sub_ne_zero.mpr (hk k hk1)
  rw [DLMF.Confluent.IncompleteGammaFractions.hasContinuedFraction_iff hnz]
  obtain ⟨J, α, β, u, v, w, hαβ, hrel, hu, hv, hw, hc⟩ := proj_of_ne ht0 ht hIa hk
  obtain ⟨hval, hden⟩ := phi_target ha0 hαβ hrel
  rw [← hval]
  have hlim : Tendsto (fun n => phi a (u n) (v n)) atTop (𝓝 (phi a α β)) := by
    unfold phi
    exact (tendsto_const_nhds.mul hu).div
      ((tendsto_const_nhds.mul hv).sub (tendsto_const_nhds.mul hu)) hden
  refine (tendsto_add_atTop_iff_nat (J + 1)).mp (hlim.congr fun n => ?_)
  rw [add_comm n, convs_five_eq ha0 hz0, (hc n).1, (hc n).2, phi_mul _ (hw n)]

end DLMF.Elementary.TanScaledFraction

end
