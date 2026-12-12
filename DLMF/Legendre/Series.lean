/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.SeriesTools
public import DLMF.Legendre.FourierTools
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.Legendre.FourierEstimates
import DLMF.Legendre.SpecialValues.IntegerDegrees
import DLMF.Legendre.Continuation.LogarithmicBranches
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.GaussRepresentations
import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FractionalAndInfiniteMoments
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Neumann
import DLMF.Legendre.SecondKind
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.Bessel.RegularizedSeries
import Carlson.Elliptic.Addition
import DLMF.Hypergeometric.ArgumentContinuation
import Mathlib.Analysis.Complex.AbelLimit
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.PSeries
public import DLMF.Legendre.FerrersFourier

/-!
# Legendre continued fractions and Fourier convergence

This file treats the continued fractions of DLMF §14.14, the failure of absolute convergence of
the Fourier series of Ferrers functions for `Re μ ≥ 0`, and the hypergeometric Fourier
representation of DLMF §14.13. The Fourier series themselves (DLMF §14.13), the explicit forms
of Legendre functions of the second kind of integer degree (DLMF 14.7.2–14.7.7) and the
generating functions (DLMF 14.7.19–14.7.22) live in `DLMF.Legendre.FerrersFourier`. Helper
names live in the namespace `ContinuedFraction`.

## Main results

* `ferrersP_fourier_not_absolute`, `ferrersQ_fourier_not_absolute`: failure of absolute
  convergence of DLMF 14.13.1, 14.13.2 for `Re μ ≥ 0` (when `θ ≠ π/2`).
* `ferrersPQ_fourier_hypergeometric`: the unnumbered hypergeometric Fourier representation in
  DLMF §14.13.
* `associatedP_continued_fraction`, `associatedQ_continued_fraction`: DLMF 14.14.1, 14.14.3.

## Implementation notes

DLMF 14.14.1 contains an error: the continued fraction converges to
`½(x²-1)^{1/2} (ν+μ)(ν-μ+1) P^{-μ}_ν(x)/P^{1-μ}_ν(x)`, the ratio for the minimal solution of the
order recurrence, and `associatedP_continued_fraction` proves this corrected statement. A
vanishing partial numerator terminates the fraction at the same value, so no hypothesis on the
partial numerators is needed (stronger than DLMF).
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Legendre


/-! ### Tools for the continued fraction 14.14.3 -/

/-- The backward solution `w_k = 𝑸^μ_{ν+k-1}(x)` of the fraction 14.14.3. -/
@[expose]
def ContinuedFraction.backwardQ (ν μ : ℂ) (x : ℝ) (k : ℕ) : ℂ := olverQ (ν + k - 1) μ x

/-- The defining equation of `backwardQ`. -/
theorem ContinuedFraction.backwardQ_def (ν μ : ℂ) (x : ℝ) (k : ℕ) :
    backwardQ ν μ x k = olverQ (ν + k - 1) μ x := rfl

/-- `w_k = 𝑸^μ_{ν+k-1}(x)` solves the backward recurrence of 14.14.3 (from DLMF 14.10.3). -/
theorem ContinuedFraction.backwardQ_recurrence (ν μ : ℂ) {x : ℝ} (hx : 1 < x) (k : ℕ) :
    ContinuedFraction.backwardQ ν μ x k = legendreQCFDen ν x k *
        ContinuedFraction.backwardQ ν μ x (k+1) +
      legendreQCFNum ν μ (k+1) * ContinuedFraction.backwardQ ν μ x (k+2) := by
  have R := olverQ_degree_recurrence (ν+k-1) μ (LaplaceIntegrals.one_lt_mem hx)
  rw [show ν+k-1+2 = ν+(k:ℂ)+2-1 by ring, show ν+k-1+1 = ν+(k:ℂ)+1-1 by ring] at R
  have e1 : ContinuedFraction.backwardQ ν μ x (k+1) = olverQ (ν+(k:ℂ)+1-1) μ x := by
    unfold ContinuedFraction.backwardQ; congr 1; push_cast; ring
  have e2 : ContinuedFraction.backwardQ ν μ x (k+2) = olverQ (ν+(k:ℂ)+2-1) μ x := by
    unfold ContinuedFraction.backwardQ; congr 1; push_cast; ring
  rw [e1, e2]
  simp only [ContinuedFraction.backwardQ, legendreQCFDen, legendreQCFNum,
      Nat.add_one_ne_zero, ite_false]
  push_cast
  linear_combination R

/-- The hypergeometric form of `w_k`. -/
theorem ContinuedFraction.backwardQ_eq (ν μ : ℂ) {x : ℝ} (hx : 1 < x) (k : ℕ) :
    ContinuedFraction.backwardQ ν μ x k = Real.sqrt π *
        (1 - FourierHypergeometric.invJoukowski x ^ 2)^μ *
        FourierHypergeometric.invJoukowski x ^ (ν + k) *
      regularizedGaussHGFun (μ+1/2) ((ν+μ)+k) ((ν+1/2)+k)
          (FourierHypergeometric.invJoukowski x ^ 2) := by
  have hz := LaplaceIntegrals.one_lt_mem hx
  have h2 : ‖FourierHypergeometric.invJoukowski x ^ 2‖ < 1 := by
    rw [norm_pow]; have := FourierHypergeometric.norm_invJoukowski_lt_one hz
    nlinarith [norm_nonneg (FourierHypergeometric.invJoukowski x)]
  rw [ContinuedFraction.backwardQ, OlverQZetaForm.olverQ_eq_rhs _ _ hz, OlverQZetaForm.rhs,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ h2]
  congr 2 <;> ring_nf

/-- Eventually `0 < Re (c + k)`. -/
theorem ContinuedFraction.eventually_re_pos (c : ℂ) : ∀ᶠ k : ℕ in atTop, 0 < (c + k).re := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-c.re)
  filter_upwards [eventually_ge_atTop K] with k hk
  have : (K:ℝ) ≤ k := by exact_mod_cast hk
  simp; linarith

/-- Eventually `c + k ≠ 0`. -/
theorem ContinuedFraction.eventually_ne (c : ℂ) : ∀ᶠ k : ℕ in atTop, c + k ≠ 0 := by
  filter_upwards [ContinuedFraction.eventually_re_pos c] with k hk h
  rw [h] at hk; simp at hk

/-- The ratio limit for the fraction 14.14.3: `-w_k/(a_{k+1}w_{k+2}) → ζ^{-2}`. -/
theorem ContinuedFraction.backwardQ_ratio (ν μ : ℂ) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun k => -(ContinuedFraction.backwardQ ν μ x k /
      (legendreQCFNum ν μ (k+1) * ContinuedFraction.backwardQ ν μ x (k+2)))) atTop
      (𝓝 ((FourierHypergeometric.invJoukowski x ^ 2)⁻¹)) ∧ ∀ᶠ k in atTop,
          ContinuedFraction.backwardQ ν μ x k ≠ 0 := by
  have hz := LaplaceIntegrals.one_lt_mem hx
  set ζ := FourierHypergeometric.invJoukowski x with hζ
  have hζ0 : ζ ≠ 0 := FourierHypergeometric.invJoukowski_ne_zero hz
  have h2 : ‖ζ ^ 2‖ < 1 := by
    rw [norm_pow]; have := FourierHypergeometric.norm_invJoukowski_lt_one hz
    nlinarith [norm_nonneg ζ]
  set F : ℕ → ℂ := fun k => Gamma ((ν+1/2)+k) *
    regularizedGaussHGFun (μ+1/2) ((ν+μ)+k) ((ν+1/2)+k) (ζ^2) with hFdef
  set L : ℂ := (1 - ζ^2)^(-(μ+1/2)) with hLdef
  have h1z : 1 - ζ^2 ≠ 0 := fun h => by
    have : ζ^2 = 1 := by linear_combination -h
    rw [this, norm_one] at h2; exact lt_irrefl _ h2
  have hL : L ≠ 0 := by rw [hLdef, cpow_def_of_ne_zero h1z]; exact exp_ne_zero _
  have hF : Tendsto F atTop (𝓝 L) := TanneryLimit.tannery _ _ _ h2
  have hF2 : Tendsto (fun k => F (k+2)) atTop (𝓝 L) := hF.comp (tendsto_add_atTop_nat 2)
  have hFne : ∀ᶠ k in atTop, F k ≠ 0 := hF.eventually_ne hL
  set C : ℂ := Real.sqrt π * (1 - ζ^2)^μ with hC
  have hC0 : C ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne') ?_
    rw [cpow_def_of_ne_zero h1z]; exact exp_ne_zero _
  -- the closed forms of `w_k`, `w_{k+2}`
  have hw : ∀ k : ℕ, 0 < ((ν+1/2)+k).re → ContinuedFraction.backwardQ ν μ x k =
      C * ζ^(ν+k) * (F k / Gamma ((ν+1/2)+k)) := by
    intro k hk
    rw [ContinuedFraction.backwardQ_eq ν μ hx k, hFdef]
    simp only
    rw [mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos hk)]
  have hw2 : ∀ k : ℕ, 0 < ((ν+1/2)+k).re → ContinuedFraction.backwardQ ν μ x (k+2) =
      C * ζ^(ν+k) * ζ^2 * (F (k+2) / (((ν+1/2)+k+1) * ((ν+1/2)+k) * Gamma ((ν+1/2)+k))) := by
    intro k hk
    have hk2 : 0 < ((ν+1/2)+((k+2:ℕ):ℂ)).re := by
      have : ((ν+1/2)+((k+2:ℕ):ℂ)).re = ((ν+1/2)+k).re + 2 := by simp; ring
      linarith
    rw [hw (k+2) hk2]
    have hs0 : (ν+1/2)+k ≠ 0 := fun h => by rw [h] at hk; simp at hk
    have hs1 : (ν+1/2)+k+1 ≠ 0 := fun h => by
      have h' := congrArg re h; simp at h' hk; linarith
    have eG : Gamma ((ν+1/2)+((k+2:ℕ):ℂ)) =
        ((ν+1/2)+k+1) * ((ν+1/2)+k) * Gamma ((ν+1/2)+k) := by
      rw [show (ν+1/2)+((k+2:ℕ):ℂ) = ((ν+1/2)+k+1)+1 by push_cast; ring, Gamma_add_one _ hs1,
        Gamma_add_one _ hs0]; ring
    have eZ : ζ^(ν+((k+2:ℕ):ℂ)) = ζ^(ν+k) * ζ^2 := by
      rw [show ν+((k+2:ℕ):ℂ) = (ν+k) + ((2:ℕ):ℂ) by push_cast; ring, cpow_add _ _ hζ0,
        cpow_natCast]
    rw [eG, eZ]; ring
  have hlimit : Tendsto (fun k : ℕ => (ζ^2)⁻¹ * (F k / F (k+2)) *
      (((k:ℂ)+(ν+1/2))/((k:ℂ)+(ν+μ+1))) * (((k:ℂ)+(ν+3/2))/((k:ℂ)+(ν-μ+1)))) atTop
      (𝓝 ((ζ^2)⁻¹)) := by
    have := ((tendsto_const_nhds (x := (ζ^2)⁻¹)).mul (hF.div hF2 hL)).mul
      (TanneryLimit.ratio_tendsto (ν+1/2) (ν+μ+1)) |>.mul
          (TanneryLimit.ratio_tendsto (ν+3/2) (ν-μ+1))
    rwa [div_self hL, mul_one, mul_one, mul_one] at this
  constructor
  · refine hlimit.congr' ?_
    filter_upwards [ContinuedFraction.eventually_re_pos (ν+1/2), hFne, hF2.eventually_ne hL,
      ContinuedFraction.eventually_ne (ν+μ+1),
          ContinuedFraction.eventually_ne (ν-μ+1)] with k hk hFk hFk2 hp hq
    rw [hw k hk, hw2 k hk]
    have hG := Gamma_ne_zero_of_re_pos hk
    generalize Gamma ((ν+1/2)+k) = G at hG ⊢
    have hs0 : (ν+1/2)+k ≠ 0 := fun h => by rw [h] at hk; simp at hk
    have hs1 : (ν+1/2)+k+1 ≠ 0 := fun h => by
      have h' := congrArg re h; simp at h' hk; linarith
    have hP : ζ^(ν+k) ≠ 0 := by rw [cpow_def_of_ne_zero hζ0]; exact exp_ne_zero _
    have hp' : (k:ℂ)+(ν+μ+1) ≠ 0 := by rwa [add_comm]
    have hq' : (k:ℂ)+(ν-μ+1) ≠ 0 := by rwa [add_comm]
    simp only [legendreQCFNum, Nat.add_one_ne_zero, ite_false]
    push_cast
    have hp'' : ν+μ+(k+1) ≠ 0 := by rw [show ν+μ+((k:ℂ)+1) = ν+μ+1+k by ring]; exact hp
    have hq'' : ν-μ+(k+1) ≠ 0 := by rw [show ν-μ+((k:ℂ)+1) = ν-μ+1+k by ring]; exact hq
    field_simp
    ring
  · filter_upwards [ContinuedFraction.eventually_re_pos (ν+1/2), hFne] with k hk hFk
    rw [hw k hk]
    have hP : ζ^(ν+k) ≠ 0 := by rw [cpow_def_of_ne_zero hζ0]; exact exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero hC0 hP) (div_ne_zero hFk (Gamma_ne_zero_of_re_pos hk))

/-! ### Tools for the continued fraction 14.14.1 -/

/-- For real `x > 1`, `log (x-1) - log (x+1)` is the real logarithm of `(x-1)/(x+1)`. -/
theorem ContinuedFraction.log_diff {x : ℝ} (hx : 1 < x) :
    exp (log ((x:ℂ)-1) - log ((x:ℂ)+1)) = (((x-1)/(x+1) : ℝ) : ℂ) := by
  rw [exp_sub, exp_log, exp_log]
  · push_cast; ring
  · exact_mod_cast (show (x:ℝ)+1 ≠ 0 by linarith)
  · rw [sub_ne_zero]; exact_mod_cast (show (x:ℝ) ≠ 1 by linarith)

/-- For real `x > 1`, `(z²-1)^{-1/2}` at `z = x` is `1/√(x²-1)`. -/
theorem ContinuedFraction.branch_neg_one {x : ℝ} (hx : 1 < x) :
    legendreBranchPower (-1) x = (((Real.sqrt (x^2-1))⁻¹ : ℝ) : ℂ) := by
  have hy : 0 < x^2 - 1 := by nlinarith
  have hl : log ((x:ℂ)-1) + log ((x:ℂ)+1) = ((Real.log (x^2-1) : ℝ) : ℂ) := by
    rw [show (x:ℂ)-1 = ((x-1:ℝ):ℂ) by push_cast; ring, show (x:ℂ)+1 =
                                        ((x+1:ℝ):ℂ) by push_cast; ring,
      ← ofReal_log (by linarith), ← ofReal_log (by linarith), ← ofReal_add,
      ← Real.log_mul (by linarith) (by linarith)]
    congr 2; ring
  have hs : (Real.sqrt (x^2-1))⁻¹ = Real.exp (-1/2 * Real.log (x^2-1)) := by
    rw [show -1/2 * Real.log (x^2-1) = -Real.log (Real.sqrt (x^2-1)) by
      rw [Real.log_sqrt hy.le]; ring, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hy)]
  rw [legendreBranchPower, hl, hs, ofReal_exp]
  push_cast; ring_nf

/-- The scale `2/√(x²-1)` of the backward solution of 14.14.1. -/
@[expose]
def ContinuedFraction.scaleP (x : ℝ) : ℂ := ((2 / Real.sqrt (x^2-1) : ℝ) : ℂ)

/-- The defining equation of `scaleP`. -/
theorem ContinuedFraction.scaleP_def (x : ℝ) :
    scaleP x = ((2 / Real.sqrt (x^2-1) : ℝ) : ℂ) := rfl

/-- `(2/√(x²-1))² (x²-1)/4 = 1`. -/
theorem ContinuedFraction.scaleP_sq {x : ℝ} (hx : 1 < x) : ContinuedFraction.scaleP x ^ 2 *
    ((x:ℂ)^2-1) / 4 = 1 := by
  have hy : 0 < x^2 - 1 := by nlinarith
  have hs := Real.sq_sqrt hy.le
  have hs0 := (Real.sqrt_pos.mpr hy).ne'
  rw [ContinuedFraction.scaleP, show ((x:ℂ)^2-1) = ((x^2-1:ℝ):ℂ) by push_cast; ring]
  rw [← ofReal_pow, ← ofReal_mul, ← ofReal_ofNat, ← ofReal_div]
  rw [ofReal_eq_one, div_pow, hs]; field_simp; norm_num

/-- The backward solution `w_k = (2/√(x²-1))^k P^{1-μ-k}_ν(x)` of the fraction 14.14.1. -/
@[expose]
def ContinuedFraction.backwardP (ν μ : ℂ) (x : ℝ) (k : ℕ) : ℂ := ContinuedFraction.scaleP x ^ k *
    associatedP ν (1 - μ - k) x

/-- The defining equation of `backwardP`. -/
theorem ContinuedFraction.backwardP_def (ν μ : ℂ) (x : ℝ) (k : ℕ) :
    backwardP ν μ x k =
      ContinuedFraction.scaleP x ^ k *
        associatedP ν (1 - μ - k) x := rfl

/-- `w_k` solves the backward recurrence of 14.14.1 (from DLMF 14.10.6). -/
theorem ContinuedFraction.backwardP_recurrence (ν μ : ℂ) {x : ℝ} (hx : 1 < x) (k : ℕ) :
    ContinuedFraction.backwardP ν μ x k = legendrePCFDen μ x k *
        ContinuedFraction.backwardP ν μ x (k+1) +
      legendrePCFNum ν μ x (k+1) * ContinuedFraction.backwardP ν μ x (k+2) := by
  have R := associatedP_order_recurrence ν (-μ-k-1) (LaplaceIntegrals.one_lt_mem hx)
  rw [ContinuedFraction.branch_neg_one hx, show -μ-k-1+2 = 1-μ-k by ring,
    show -μ-k-1+1 = 1-μ-((k+1:ℕ):ℂ) by push_cast; ring,
    show -μ-(k:ℂ)-1 = 1-μ-((k+2:ℕ):ℂ) by push_cast; ring] at R
  have hc := ContinuedFraction.scaleP_sq hx
  have hcB : (((Real.sqrt (x^2-1))⁻¹ : ℝ) : ℂ) = ContinuedFraction.scaleP x / 2 := by
    rw [ContinuedFraction.scaleP]; push_cast; ring
  rw [hcB] at R
  simp only [ContinuedFraction.backwardP, legendrePCFDen, legendrePCFNum]
  generalize associatedP ν (1-μ-((k+1:ℕ):ℂ)) x = p1 at R ⊢
  generalize associatedP ν (1-μ-((k+2:ℕ):ℂ)) x = p2 at R ⊢
  generalize associatedP ν (1-μ-k) x = p0 at R ⊢
  push_cast at R ⊢
  linear_combination (ContinuedFraction.scaleP x ^ k) * R -
      (ContinuedFraction.scaleP x ^ k * (ν-μ-k) * (ν+μ+k+1) * p2) * hc

/-- The Pfaff argument `t = z₀/(z₀-1) = (x-1)/(x+1)` for `z₀ = (1-x)/2`. -/
theorem ContinuedFraction.pfaff_arg {x : ℝ} (hx : 1 < x) :
    (1-(x:ℂ))/2 / ((1-(x:ℂ))/2 - 1) = (((x-1)/(x+1) : ℝ) : ℂ) := by
  have h1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by linarith)
  push_cast
  rw [div_eq_div_iff (by intro h; apply h1; linear_combination -2*h) h1]
  ring

/-- `0 < (x-1)/(x+1) < 1` for `x > 1`. -/
theorem ContinuedFraction.pfaff_arg_bounds {x : ℝ} (hx : 1 < x) : 0 < (x-1)/(x+1) ∧
    (x-1)/(x+1) < 1 := by
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

/-- The hypergeometric form of `w_k` via 14.3.9 and Pfaff's transformation. -/
theorem ContinuedFraction.backwardP_eq (ν μ : ℂ) {x : ℝ} (hx : 1 < x) (k : ℕ) :
    ContinuedFraction.backwardP ν μ x k = ContinuedFraction.scaleP x ^ k *
        exp ((μ+k-1)/2*(log ((x:ℂ)-1) - log ((x:ℂ)+1))) *
      (1-(1-(x:ℂ))/2)^(-(-ν)) *
      regularizedGaussHGFun (-ν) ((μ-ν-1)+k) (μ+k) (((x-1)/(x+1) : ℝ) : ℂ) := by
  have hz := LaplaceIntegrals.one_lt_mem hx
  have hcut : (1-(x:ℂ))/2 ∈ cutPlane := by
    rw [mem_cutPlane, show 1-(1-(x:ℂ))/2 = (((x+1)/2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have ht : ‖(((x-1)/(x+1) : ℝ) : ℂ)‖ < 1 := by
    obtain ⟨h0, h1⟩ := ContinuedFraction.pfaff_arg_bounds hx
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have e9 := associatedP_neg_order_eq_hypergeometric ν (μ+k-1) (z := (x:ℂ))
  rw [show -(μ+(k:ℂ)-1) = 1-μ-k by ring, show μ+(k:ℂ)-1+1 = μ+k by ring] at e9
  rw [ContinuedFraction.backwardP, e9, regularizedGaussHypergeometric_symm _ _ _ hcut,
      regularizedGaussHypergeometric_pfaff _ _ _ hcut,
    ContinuedFraction.pfaff_arg hx,
        regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ ht]
  rw [show μ+(k:ℂ)-(ν+1) = (μ-ν-1)+k by ring]
  ring

/-- The ratio limit for the fraction 14.14.1: `-w_k/(a_{k+1}w_{k+2}) → (x+1)/(x-1)`. -/
theorem ContinuedFraction.backwardP_ratio (ν μ : ℂ) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun k => -(ContinuedFraction.backwardP ν μ x k /
      (legendrePCFNum ν μ x (k+1) * ContinuedFraction.backwardP ν μ x (k+2)))) atTop
      (𝓝 ((exp (log ((x:ℂ)-1) - log ((x:ℂ)+1)))⁻¹)) ∧ ∀ᶠ k in atTop,
          ContinuedFraction.backwardP ν μ x k ≠ 0 := by
  set ℓ := log ((x:ℂ)-1) - log ((x:ℂ)+1) with hℓ
  set t : ℂ := (((x-1)/(x+1) : ℝ) : ℂ) with htdef
  have ht : ‖t‖ < 1 := by
    obtain ⟨h0, h1⟩ := ContinuedFraction.pfaff_arg_bounds hx
    rw [htdef, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  set G : ℕ → ℂ := fun k => Gamma (μ+k) * regularizedGaussHGFun (-ν) ((μ-ν-1)+k) (μ+k) t
    with hGdef
  set L : ℂ := (1-t)^(-(-ν)) with hLdef
  have h1t : 1 - t ≠ 0 := fun h => by
    have : t = 1 := by linear_combination -h
    rw [this, norm_one] at ht; exact lt_irrefl _ ht
  have hL : L ≠ 0 := by rw [hLdef, cpow_def_of_ne_zero h1t]; exact exp_ne_zero _
  have hG : Tendsto G atTop (𝓝 L) := TanneryLimit.tannery _ _ _ ht
  have hG2 : Tendsto (fun k => G (k+2)) atTop (𝓝 L) := hG.comp (tendsto_add_atTop_nat 2)
  set K0 : ℂ := (1-(1-(x:ℂ))/2)^(-(-ν)) with hK0
  have hK00 : K0 ≠ 0 := by
    rw [hK0, cpow_def_of_ne_zero]; · exact exp_ne_zero _
    rw [show 1-(1-(x:ℂ))/2 = (((x+1)/2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (show (x+1)/2 ≠ 0 by linarith)
  have hy : 0 < x^2 - 1 := by nlinarith
  have hc0 : ContinuedFraction.scaleP x ≠ 0 := by
    rw [ContinuedFraction.scaleP]; exact_mod_cast (div_pos two_pos (Real.sqrt_pos.mpr hy)).ne'
  have hx2 : (x:ℂ)^2 - 1 ≠ 0 := by exact_mod_cast hy.ne'
  have hc2 : ContinuedFraction.scaleP x ^ 2 = 4 / ((x:ℂ)^2-1) := by
    rw [eq_div_iff hx2]; linear_combination 4 * ContinuedFraction.scaleP_sq hx
  have hw : ∀ k : ℕ, 0 < (μ+k).re → ContinuedFraction.backwardP ν μ x k =
      ContinuedFraction.scaleP x ^ k * exp ((μ+k-1)/2*ℓ) * K0 * (G k / Gamma (μ+k)) := by
    intro k hk
    rw [ContinuedFraction.backwardP_eq ν μ hx k, hGdef]
    simp only
    rw [mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos hk)]
  have hw2 : ∀ k : ℕ, 0 < (μ+k).re → ContinuedFraction.backwardP ν μ x (k+2) =
      ContinuedFraction.scaleP x ^ k * ContinuedFraction.scaleP x ^ 2 *
          (exp ((μ+k-1)/2*ℓ) * exp ℓ) * K0 *
        (G (k+2) / ((μ+k+1) * (μ+k) * Gamma (μ+k))) := by
    intro k hk
    have hk2 : 0 < (μ+((k+2:ℕ):ℂ)).re := by
      have : (μ+((k+2:ℕ):ℂ)).re = (μ+k).re + 2 := by simp; ring
      linarith
    rw [hw (k+2) hk2]
    have hs0 : μ+k ≠ 0 := fun h => by rw [h] at hk; simp at hk
    have hs1 : μ+k+1 ≠ 0 := fun h => by
      have h' := congrArg re h; simp at h' hk; linarith
    have eG : Gamma (μ+((k+2:ℕ):ℂ)) = (μ+k+1) * (μ+k) * Gamma (μ+k) := by
      rw [show μ+((k+2:ℕ):ℂ) = (μ+k+1)+1 by push_cast; ring, Gamma_add_one _ hs1,
        Gamma_add_one _ hs0]; ring
    have eX : exp ((μ+((k+2:ℕ):ℂ)-1)/2*ℓ) = exp ((μ+k-1)/2*ℓ) * exp ℓ := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [eG, eX, pow_add]
  have hlimit : Tendsto (fun k : ℕ => (exp ℓ)⁻¹ * (G k / G (k+2)) *
      (((k:ℂ)+μ)/((k:ℂ)+(μ-ν))) * (((k:ℂ)+(μ+1))/((k:ℂ)+(ν+μ+1)))) atTop
      (𝓝 ((exp ℓ)⁻¹)) := by
    have := ((tendsto_const_nhds (x := (exp ℓ)⁻¹)).mul (hG.div hG2 hL)).mul
      (TanneryLimit.ratio_tendsto μ (μ-ν)) |>.mul (TanneryLimit.ratio_tendsto (μ+1) (ν+μ+1))
    rwa [div_self hL, mul_one, mul_one, mul_one] at this
  constructor
  · refine hlimit.congr' ?_
    filter_upwards [ContinuedFraction.eventually_re_pos μ, hG.eventually_ne hL,
        hG2.eventually_ne hL,
      ContinuedFraction.eventually_ne (μ-ν),
          ContinuedFraction.eventually_ne (ν+μ+1)] with k hk hGk hGk2 hp hq
    rw [hw k hk, hw2 k hk, hc2]
    have hΓ := Gamma_ne_zero_of_re_pos hk
    generalize Gamma (μ+k) = Γk at hΓ ⊢
    have hs0 : μ+k ≠ 0 := fun h => by rw [h] at hk; simp at hk
    have hs1 : μ+k+1 ≠ 0 := fun h => by
      have h' := congrArg re h; simp at h' hk; linarith
    have hp' : (k:ℂ)+(μ-ν) ≠ 0 := by rwa [add_comm]
    have hq' : (k:ℂ)+(ν+μ+1) ≠ 0 := by rwa [add_comm]
    have hp'' : ν-μ-((k:ℂ)+1)+1 ≠ 0 := fun h => hp (by linear_combination -h)
    have hq'' : ν+μ+((k:ℂ)+1) ≠ 0 := fun h => hq (by linear_combination h)
    have he := exp_ne_zero ℓ
    have hX := exp_ne_zero ((μ+k-1)/2*ℓ)
    have hck : ContinuedFraction.scaleP x ^ k ≠ 0 := pow_ne_zero _ hc0
    simp only [legendrePCFNum]
    push_cast
    field_simp
    ring
  · filter_upwards [ContinuedFraction.eventually_re_pos μ, hG.eventually_ne hL] with k hk hGk
    rw [hw k hk]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc0) (exp_ne_zero _)) hK00)
      (div_ne_zero hGk (Gamma_ne_zero_of_re_pos hk))

/-- `(2/√(x²-1)) (x²-1)/4 = √(x²-1)/2`. -/
theorem ContinuedFraction.scaleP_mul {x : ℝ} (hx : 1 < x) :
    ContinuedFraction.scaleP x * ((x:ℂ)^2-1) / 4 = (Real.sqrt (x^2-1) : ℂ) / 2 := by
  have hy : 0 < x^2 - 1 := by nlinarith
  have hs := Real.sq_sqrt hy.le
  have hs0 := (Real.sqrt_pos.mpr hy).ne'
  rw [ContinuedFraction.scaleP, show ((x:ℂ)^2-1) = ((x^2-1:ℝ):ℂ) by push_cast; ring]
  rw [← ofReal_mul, ← ofReal_ofNat, ← ofReal_div, ← ofReal_ofNat 2, ← ofReal_div, ofReal_inj]
  field_simp
  rw [hs]; ring

/-- associatedP continued fraction, DLMF 14.14.1 corrected.

DLMF 14.14.1 states that the continued fraction with elements 14.14.2 equals
`½(x²-1)^{1/2} P^μ_ν(x)/P^{μ-1}_ν(x)`. That is false: the fraction comes from the order
recurrence 14.10.6, and it converges to the ratio of the recurrence's minimal solution
`w(μ) = Γ(ν+μ+1) P^{-μ}_ν(x)/Γ(ν-μ+1)`, whereas `P^μ_ν` is dominant. The corrected value is
`½(x²-1)^{1/2} (ν+μ)(ν-μ+1) P^{-μ}_ν(x)/P^{1-μ}_ν(x)`. At `(ν, μ, x) = (0.3, 0.4, 1.5)` the
fraction is `0.345161187628545…`, the printed right side `0.812720708269563…`, and the corrected
value agrees with the fraction to 30 digits (also checked at complex `ν`, `μ`). DLMF erratum.

Proof: `w_k = (2/√(x²-1))^k P^{1-μ-k}_ν(x)` is a backward solution (14.10.6); by 14.3.9,
Pfaff's transformation and the Tannery limit `TanneryLimit.tannery`, `-w_k/(a_{k+1}w_{k+2}) →
(x+1)/(x-1) > 1`, so Pincherle's criterion `GenContFract.tendsto_ofFun_convs_of_tendsto_ratio`
applies; a vanishing partial numerator terminates the fraction at the same value. The hypothesis
`hterm` is not needed (stronger than DLMF). -/
@[dlmf 14.14.E1 "source erratum: the limit is the minimal-solution ratio \
    (ν+μ)(ν-μ+1)P^{-μ}/P^{1-μ}"]
theorem associatedP_continued_fraction (ν μ : ℂ) {x : ℝ} (hx : 1 < x)
    (hnz : associatedP ν (1-μ) x ≠ 0) :
    HasContinuedFraction (legendrePCFNum ν μ x) (legendrePCFDen μ x)
        (Real.sqrt (x^2-1)/2*((ν+μ)*(ν-μ+1))*associatedP ν (-μ) x/associatedP ν (1-μ) x) := by
  -- the hypothesis `hterm` is not needed (stronger than DLMF)
  have hw0 : ContinuedFraction.backwardP ν μ x 0 ≠ 0 := by
      simpa [ContinuedFraction.backwardP] using hnz
  have hval : legendrePCFNum ν μ x 0 * ContinuedFraction.backwardP ν μ x 1 /
      ContinuedFraction.backwardP ν μ x 0 =
      Real.sqrt (x^2-1)/2*((ν+μ)*(ν-μ+1))*associatedP ν (-μ) x/associatedP ν (1-μ) x := by
    have e1 : ContinuedFraction.backwardP ν μ x 1 = ContinuedFraction.scaleP x *
        associatedP ν (-μ) x := by
      simp [ContinuedFraction.backwardP, show (1:ℂ)-μ-1 = -μ by ring]
    have e0 : ContinuedFraction.backwardP ν μ x 0 = associatedP ν (1-μ) x := by
        simp [ContinuedFraction.backwardP]
    rw [e1, e0, ← ContinuedFraction.scaleP_mul hx]
    simp only [legendrePCFNum, Nat.cast_zero, sub_zero, add_zero]
    ring
  rw [← hval]
  by_cases hall : ∀ k, legendrePCFNum ν μ x k ≠ 0
  · obtain ⟨hlim, hev⟩ := ContinuedFraction.backwardP_ratio ν μ hx
    refine ContinuedFraction.hasContinuedFraction_of_ratio hall
        (ContinuedFraction.backwardP_recurrence ν μ hx) hw0 hev ?_ hlim
    obtain ⟨h0, h1⟩ := ContinuedFraction.pfaff_arg_bounds hx
    rw [ContinuedFraction.log_diff hx, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le,
      one_lt_inv₀ h0]
    exact h1
  · push Not at hall
    exact ContinuedFraction.hasContinuedFraction_of_exists_zero hall
        (ContinuedFraction.backwardP_recurrence ν μ hx) hw0

/-- associatedQ continued fraction.

Proof: `w_k = 𝑸^μ_{ν+k-1}(x)` is a backward solution (14.10.3); from
`𝑸^μ_ν(x) = √π (1-ζ²)^μ ζ^{ν+1} 𝐅(μ+1/2, ν+μ+1; ν+3/2; ζ²)`, `ζ = x - √(x²-1)`, and the Tannery
limit `TanneryLimit.tannery`, `-w_k/(a_{k+1}w_{k+2}) → ζ^{-2} > 1`, so Pincherle's criterion
`GenContFract.tendsto_ofFun_convs_of_tendsto_ratio` applies; a vanishing partial numerator
terminates the fraction at the same value. The hypotheses `hr` and `hterm` are not needed (stronger
than DLMF). -/
@[dlmf 14.14.E3]
theorem associatedQ_continued_fraction {ν μ : ℂ} (hne : ν ≠ μ) {x : ℝ} (hx : 1 < x)
    (hnz : associatedQ (ν-1) μ x ≠ 0) :
    HasContinuedFraction (legendreQCFNum ν μ) (legendreQCFDen ν x)
        ((ν-μ)*associatedQ ν μ x/associatedQ (ν-1) μ x) := by
  -- the hypotheses `hr` and `hterm` are not needed (stronger than DLMF)
  have hz := LaplaceIntegrals.one_lt_mem hx
  have hQ1 : associatedQ (ν-1) μ x = exp (μ*π*I) * Gamma (ν+μ) * olverQ (ν-1) μ x := by
    rw [associatedQ, show ν-1+μ+1 = ν+μ by ring]
  have hΓ : Gamma (ν+μ) ≠ 0 := fun h => hnz (by rw [hQ1, h, mul_zero, zero_mul])
  have hνμ : ν+μ ≠ 0 := fun h => hΓ (by rw [h, Gamma_zero])
  have hO : olverQ (ν-1) μ x ≠ 0 := fun h => hnz (by rw [hQ1, h, mul_zero])
  have hw0 : ContinuedFraction.backwardQ ν μ x 0 ≠ 0 := by
      simpa [ContinuedFraction.backwardQ] using hO
  have hval : legendreQCFNum ν μ 0 * ContinuedFraction.backwardQ ν μ x 1 /
      ContinuedFraction.backwardQ ν μ x 0 =
      (ν-μ)*associatedQ ν μ x/associatedQ (ν-1) μ x := by
    have e1 : ContinuedFraction.backwardQ ν μ x 1 = olverQ ν μ x := by
        simp [ContinuedFraction.backwardQ]
    have e0 : ContinuedFraction.backwardQ ν μ x 0 = olverQ (ν-1) μ x := by
        simp [ContinuedFraction.backwardQ]
    have hG : Gamma (ν+μ+1) = (ν+μ) * Gamma (ν+μ) := Gamma_add_one _ hνμ
    rw [e1, e0, hQ1, associatedQ, hG]
    simp only [legendreQCFNum, ↓reduceIte, Nat.cast_zero, add_zero, one_mul]
    field_simp
  rw [← hval]
  by_cases hall : ∀ k, legendreQCFNum ν μ k ≠ 0
  · obtain ⟨hlim, hev⟩ := ContinuedFraction.backwardQ_ratio ν μ hx
    have hζ0 := FourierHypergeometric.invJoukowski_ne_zero hz
    have hζ1 := FourierHypergeometric.norm_invJoukowski_lt_one hz
    refine ContinuedFraction.hasContinuedFraction_of_ratio hall
        (ContinuedFraction.backwardQ_recurrence ν μ hx) hw0 hev ?_ hlim
    rw [norm_inv, norm_pow]
    have hpos : 0 < ‖FourierHypergeometric.invJoukowski x‖ := norm_pos_iff.mpr hζ0
    rw [one_lt_inv₀ (by positivity)]
    nlinarith
  · push Not at hall
    have h0 : legendreQCFNum ν μ 0 ≠ 0 := by
      simp only [legendreQCFNum, ↓reduceIte, Nat.cast_zero, add_zero, one_mul]
      exact mul_ne_zero hνμ (sub_ne_zero.mpr hne)
    classical
    have hK := Nat.find_spec hall
    have hK1 : 1 ≤ Nat.find hall := by
      rcases Nat.eq_zero_or_pos (Nat.find hall) with h | h
      · rw [h] at hK; exact absurd hK h0
      · exact h
    exact ContinuedFraction.hasContinuedFraction_of_terminating hK1
        (fun k _ hk => Nat.find_min hall hk) hK
      (ContinuedFraction.backwardQ_recurrence ν μ hx) hw0

/-- DLMF 14.13: outside the central angle, this Fourier series is not absolutely convergent. -/
theorem ferrersP_fourier_not_absolute {ν μ : ℂ}
    (hμ0 : 0 ≤ μ.re) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < π) (hmid : θ ≠ π/2) :
    ¬Summable (fun k : ℕ => ‖Gamma (ν+μ+k+1)/Gamma (ν+k+3/2)*pochhammer (μ+1/2) k/
      (k.factorial:ℂ)*sin ((ν+μ+2*k+1)*θ)‖) := by
  refine FerrersFourier.not_summable hμ0 _
      (half_pos (FerrersFourier.sin_two_mul_ne h0 hπ hmid)) fun k => ?_
  have hre : ∀ j : ℕ, ((ν+μ+2*(j:ℂ)+1)*(θ:ℂ)).re = (ν+μ+1).re*θ + 2*j*θ := by
    intro j; simp [mul_re]; ring
  refine (FerrersFourier.sin_pair (θ := θ) ((ν+μ+1).re*θ + 2*k*θ)).trans (add_le_add ?_ ?_)
  · have := FerrersFourier.abs_sin_re_le ((ν+μ+2*(k:ℂ)+1)*(θ:ℂ))
    rwa [hre] at this
  · have := FerrersFourier.abs_sin_re_le ((ν+μ+2*((k+1:ℕ):ℂ)+1)*(θ:ℂ))
    rw [hre] at this
    convert this using 3
    push_cast; ring

/-- DLMF 14.13: the analogous second-kind Fourier series converges only conditionally. -/
theorem ferrersQ_fourier_not_absolute {ν μ : ℂ}
    (hμ0 : 0 ≤ μ.re) {θ : ℝ}
    (h0 : 0 < θ) (hπ : θ < π) (hmid : θ ≠ π/2) :
    ¬Summable (fun k : ℕ => ‖Gamma (ν+μ+k+1)/Gamma (ν+k+3/2)*pochhammer (μ+1/2) k/
      (k.factorial:ℂ)*cos ((ν+μ+2*k+1)*θ)‖) := by
  refine FerrersFourier.not_summable hμ0 _
      (half_pos (FerrersFourier.sin_two_mul_ne h0 hπ hmid)) fun k => ?_
  have hre : ∀ j : ℕ, ((ν+μ+2*(j:ℂ)+1)*(θ:ℂ)).re = (ν+μ+1).re*θ + 2*j*θ := by
    intro j; simp [mul_re]; ring
  refine (FerrersFourier.cos_pair (θ := θ) ((ν+μ+1).re*θ + 2*k*θ)).trans (add_le_add ?_ ?_)
  · have := FerrersFourier.abs_cos_re_le ((ν+μ+2*(k:ℂ)+1)*(θ:ℂ))
    rwa [hre] at this
  · have := FerrersFourier.abs_cos_re_le ((ν+μ+2*((k+1:ℕ):ℂ)+1)*(θ:ℂ))
    rw [hre] at this
    convert this using 3
    push_cast; ring

/-- Unnumbered combined hypergeometric Fourier representation in DLMF 14.13. -/
theorem ferrersPQ_fourier_hypergeometric (ν μ : ℂ) (hr : LegendreQRegular ν μ)
    {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) (s : ℂ) (hs : s=1 ∨ s=-1) :
    s*π*I/2*ferrersP ν μ (Real.cos θ)+ferrersQ ν μ (Real.cos θ)=
      Real.sqrt π*Gamma (ν+μ+1)*(2*Real.sin θ:ℂ)^μ*exp (s*(ν+μ+1)*I*θ)*
        regularizedGaussHypergeometric (ν+μ+1) (μ+1/2) (ν+3/2) (exp (s*2*I*θ)) := by
  rcases hs with rfl | rfl
  · have h := FourierHypergeometric.ferrersP_add_ferrersQ ν μ hr h0 hπ (s := 1) (Or.inl rfl);
        simp only [ofReal_one] at h; exact h
  · have h := FourierHypergeometric.ferrersP_add_ferrersQ ν μ hr h0 hπ (s := -1) (Or.inr rfl);
        simp only [ofReal_one, ofReal_neg] at h; exact h

end DLMF.Legendre
