/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Whittaker
public import DLMF.Bessel.Basic.Definitions
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Hypergeometric.BarnesIntegral
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.VerticalBounds
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Confluent.Regularized
import Carlson.RPolynomial.GeneratingIdentities
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Confluent.IntegralRepresentations.Barnes
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Barnes integrals and Whittaker integral representations

This file proves the exponential Barnes integral for Tricomi's function (DLMF 13.4.18) and the
integral representations of Whittaker's functions (DLMF §13.16). The other vertical
Mellin–Barnes integrals of §13.4(iii) live in `DLMF.Confluent.IntegralRepresentations.Barnes`.

## Main results

* `kummerU_barnes_exp`: the exponential Barnes integral for `U` (DLMF 13.4.18).
* `whittakerM_euler`, `whittakerM_parameter_integral`: DLMF 13.16.1 and 13.16.2.
* `whittakerM_integral_besselJ`, `whittakerM_integral_besselI`: Bessel-kernel integrals for
  `M_{κ,μ}` (DLMF 13.16.3, 13.16.4).
* `whittakerW_laplace`: the Laplace integral for `W_{κ,μ}` (DLMF 13.16.5).
* `whittakerW_integral_besselK`: a Bessel-`K` integral for `W_{κ,μ}` (DLMF 13.16.8).
* `whittakerW_barnes`, `whittakerW_barnes_exp`: Barnes integrals for `W_{κ,μ}`
  (DLMF 13.16.11, 13.16.12).

## Implementation notes

Barnes integrals are taken along vertical lines `σ + it`, with the factor `i` from `dt`
included. The exponential Barnes integrals 13.4.18 and 13.16.12 insert the Cahen–Mellin
integral for `e^{-x(1+τ)}` into Tricomi's Laplace integral and evaluate Euler's second Beta
integral in `τ`. Tricomi's contiguous relation in `a`, matched by the reciprocal Gamma
recurrence, then removes the restriction `Re a > 0`.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public section

open Complex Filter MeasureTheory intervalIntegral

open scoped Real Topology ENNReal

open DLMF.Hypergeometric

open DLMF.Bessel

noncomputable section

namespace DLMF.Confluent

open Set MeasureTheory DLMF.Gamma in
/-- The Mellin–Barnes integral (DLMF 13.4.18), for `x > 0` and a contour `Re t = σ > 0` with
`Re(b-1) + σ > 0`: `U(a,b,x) = (x^{1-b} e^x/(2πi)) ∫ Γ(b-1+t)Γ(t)/Γ(a+t) x^{-t} dt`. -/
@[dlmf 13.4.E18]
theorem kummerU_barnes_exp {a b : ℂ} {x σ : ℝ}
    (hx : 0 < x) (hb : 0 < (b - 1).re + σ) (hσ : 0 < σ) :
    kummerU a b x =
      (x : ℂ) ^ (1 - b) * exp x / (2 * π * I) *
        ∫ t : ℝ, Gamma (b - 1 + σ + I * t) * Gamma (σ + I * t) /
          Gamma (a + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hshift : ∀ N : ℕ, ∀ a b : ℂ, 0 < a.re + N → 0 < (b - 1).re + σ →
      kummerU a b x = (x : ℂ) ^ (1 - b) * exp x / (2 * π * I) *
        ∫ t : ℝ, Gamma (b - 1 + σ + I * t) * Gamma (σ + I * t) /
          Gamma (a + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I := by
    intro N
    induction N with
    | zero => intro a b ha hb; exact kummerU_barnes_exp_of_re_pos hx (by simpa using ha) hb hσ
    | succ N ih =>
      intro a b ha hb
      have hb1 : 0 < (b + 1 - 1).re + σ := by simp at hb ⊢; linarith
      have h1 := ih (a + 1) (b + 1) (by simp at ha ⊢; linarith) hb1
      have h2 := ih (a + 1) b (by simp at ha ⊢; linarith) hb
      have hU := kummerU_contiguous_shift_a (a + 1) b x hx0
      rw [add_sub_cancel_right] at hU
      have hi1 := integrable_kummerU_barnes_exp_integrand (a := a + 1) hx hb1 hσ
      have hi2 := integrable_kummerU_barnes_exp_integrand (a := a + 1) hx hb hσ
      have hpt : ∀ t : ℝ, Gamma (b - 1 + σ + I * t) * Gamma (σ + I * t) /
          Gamma (a + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I =
          Gamma (b + 1 - 1 + σ + I * t) * Gamma (σ + I * t) /
            Gamma (a + 1 + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I +
          (a + 1 - b) * (Gamma (b - 1 + σ + I * t) * Gamma (σ + I * t) /
            Gamma (a + 1 + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I) := by
        intro t
        have hw : b - 1 + σ + I * t ≠ 0 := fun h => by
          have := congrArg re h; simp at this hb; linarith
        rw [show b + 1 - 1 + σ + I * t = (b - 1 + σ + I * t) + 1 by ring,
          Complex.Gamma_add_one _ hw, show a + 1 + σ + I * t = (a + σ + I * t) + 1 by ring,
          div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a + σ + I * t)]
        ring
      rw [integral_congr_ae (ae_of_all _ hpt), integral_add hi1 (hi2.const_mul _),
        MeasureTheory.integral_const_mul]
      have hUa : kummerU a b x = x * kummerU (a + 1) (b + 1) x + (a + 1 - b) *
          kummerU (a + 1) b x := by
        linear_combination hU
      have hxp : (x : ℂ) ^ (1 - b) = x * (x : ℂ) ^ (1 - (b + 1)) := by
        rw [show 1 - b = 1 + (1 - (b + 1)) by ring, cpow_add _ _ hx0, cpow_one]
      rw [hUa, h1, h2, hxp]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
  exact hshift N a b (by linarith) hb

/-- Euler's integral for Whittaker's `M` (DLMF 13.16.1), for `Re(μ + 1/2) > |Re κ|`:
`M_{κ,μ}(z) = (Γ(1+2μ) z^{μ+1/2} 2^{-2μ}/(Γ(1/2+μ-κ)Γ(1/2+μ+κ)))
∫_{-1}^{1} e^{zt/2} (1+t)^{μ-1/2-κ} (1-t)^{μ-1/2+κ} dt`. -/
@[dlmf 13.16.E1]
theorem whittakerM_euler {κ μ z : ℂ}
    (hμ : 0 < μ.re + 1 / 2 - |κ.re|) :
    whittakerM κ μ z =
      Gamma (1 + 2 * μ) * z ^ (μ + 1 / 2) * (2 : ℂ) ^ (-(2 * μ)) /
          (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 + μ + κ)) *
        ∫ t : ℝ in (-1 : ℝ)..1,
          exp (z * t / 2) * (1 + (t : ℂ)) ^ (μ - 1 / 2 - κ) *
            (1 - (t : ℂ)) ^ (μ - 1 / 2 + κ) := by
  let a := 1 / 2 + μ - κ
  let d := 1 / 2 + μ + κ
  have ha : 0 < a.re := by
    dsimp [a]
    norm_num
    linarith [le_abs_self κ.re]
  have hd : 0 < d.re := by
    dsimp [d]
    norm_num
    linarith [neg_abs_le κ.re]
  have hba : 1 + 2 * μ - a = d := by dsimp [a, d]; ring
  let F : ℝ → ℂ := fun t => exp (z * t) * (t : ℂ) ^ (a - 1) *
    (1 - (t : ℂ)) ^ (d - 1)
  have hsub : (∫ t : ℝ in (0 : ℝ)..1, F t) = (1 / 2 : ℂ) *
      ∫ t : ℝ in (-1 : ℝ)..1, F ((1 / 2 : ℝ) * t + 1 / 2) := by
    have he := intervalIntegral.integral_comp_mul_add (f := F) (a := (-1 : ℝ))
      (b := 1) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    norm_num only [smul_eq_mul] at he
    rw [he]
    simp [Complex.real_smul]
  have hi : exp (-z / 2) * (∫ t : ℝ in (0 : ℝ)..1, F t) =
      (2 : ℂ) ^ (-(2 * μ)) * ∫ t : ℝ in (-1 : ℝ)..1,
        exp (z * t / 2) * (1 + (t : ℂ)) ^ (μ - 1 / 2 - κ) *
          (1 - (t : ℂ)) ^ (μ - 1 / 2 + κ) := by
    rw [hsub, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only [F]
    have hp : 0 ≤ 1 + t := by linarith [ht.1]
    have hm : 0 ≤ 1 - t := by linarith [ht.2]
    have he : exp (-z / 2) * exp (z * ((1 / 2 : ℝ) * t + 1 / 2)) = exp (z * t / 2) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    have htcast : (((1 / 2 : ℝ) * t + 1 / 2 : ℝ) : ℂ) = (1 + (t : ℂ)) / 2 := by
      push_cast; ring
    have htcast' : 1 - (((1 / 2 : ℝ) * t + 1 / 2 : ℝ) : ℂ) = (1 - (t : ℂ)) / 2 := by
      rw [htcast]; ring
    have hp' : ((1 + (t : ℂ)) / 2) ^ (a - 1) =
        (1 + (t : ℂ)) ^ (a - 1) / (2 : ℂ) ^ (a - 1) := by
      convert div_cpow_ofReal_nonneg (a := 1 + t) (b := 2) hp (by norm_num) (a - 1) using 1 <;>
          push_cast <;> rfl
    have hm' : ((1 - (t : ℂ)) / 2) ^ (d - 1) =
        (1 - (t : ℂ)) ^ (d - 1) / (2 : ℂ) ^ (d - 1) := by
      convert div_cpow_ofReal_nonneg (a := 1 - t) (b := 2) hm (by norm_num) (d - 1) using 1 <;>
          push_cast <;> rfl
    rw [htcast', htcast, hp', hm']
    have htwo : (1 / 2 : ℂ) / ((2 : ℂ) ^ (a - 1) * (2 : ℂ) ^ (d - 1)) =
        (2 : ℂ) ^ (-(2 * μ)) := by
      rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      have hab : (a - 1) + (d - 1) = 2 * μ - 1 := by dsimp [a, d]; ring
      rw [hab, one_div, ← cpow_neg_one, ← cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 1
      ring
    have ha' : a - 1 = μ - 1 / 2 - κ := by dsimp [a]; ring
    have hd' : d - 1 = μ - 1 / 2 + κ := by dsimp [d]; ring
    calc
      _ = (exp (-z / 2) * exp (z * ((1 + (t : ℂ)) / 2))) *
          ((1 / 2 : ℂ) / ((2 : ℂ) ^ (a - 1) * (2 : ℂ) ^ (d - 1))) *
          (1 + (t : ℂ)) ^ (a - 1) * (1 - (t : ℂ)) ^ (d - 1) := by ring
      _ = _ := by
        rw [← htcast]
        push_cast
        norm_num only [ofReal_div, ofReal_one, ofReal_ofNat] at he
        rw [he, htwo, ha', hd']
        ring
  have hb : 0 < (1 + 2 * μ).re := by
    have hab : a + d = 1 + 2 * μ := by dsimp [a, d]; ring
    rw [← hab, add_re]
    exact add_pos ha hd
  rw [whittakerM, show μ - κ + 1 / 2 = a by dsimp [a]; ring,
    kummerM_eq_mul_regularizedHGFun (Complex.ne_neg_natCast_of_re_pos hb),
    regularized_euler_integral ha (by rw [hba]; exact hd), hba]
  change exp (-z / 2) * z ^ (μ + 1 / 2) *
    (Gamma (1 + 2 * μ) * (1 / (Gamma a * Gamma d) * ∫ t : ℝ in (0 : ℝ)..1, F t)) = _
  calc
    _ = Gamma (1 + 2 * μ) * z ^ (μ + 1 / 2) / (Gamma a * Gamma d) *
        (exp (-z / 2) * ∫ t : ℝ in (0 : ℝ)..1, F t) := by ring
    _ = _ := by rw [hi]; dsimp [a, d]; ring

/-- The integral (DLMF 13.16.2) expressing `M_{κ,μ}(z)` through `M_{κ-λ,μ-λ}(zt)` on `(0,1)`,
for `0 < Re λ < Re μ + 1/2` and `z` in the slit plane, with the prefactor
`Γ(1+2μ) z^λ/(Γ(1+2μ-2λ)Γ(2λ))`. -/
@[dlmf 13.16.E2]
theorem whittakerM_parameter_integral {κ μ lam z : ℂ}
    (hμ : lam.re < μ.re + 1 / 2) (hlam : 0 < lam.re) (hz : z ∈ slitPlane) :
    whittakerM κ μ z =
      Gamma (1 + 2 * μ) * z ^ lam / (Gamma (1 + 2 * μ - 2 * lam) * Gamma (2 * lam)) *
        ∫ t : ℝ in (0 : ℝ)..1,
          whittakerM (κ - lam) (μ - lam) (z * t) * exp (z * (t - 1) / 2) *
            (t : ℂ) ^ (μ - lam - 1 / 2) * (1 - (t : ℂ)) ^ (2 * lam - 1) := by
  let a := μ - κ + 1 / 2
  let b := 1 + 2 * μ
  let c := 1 + 2 * μ - 2 * lam
  let r := μ - lam + 1 / 2
  have hc : 0 < c.re := by dsimp [c]; simp only [mul_re]; norm_num; linarith
  have hb : 0 < b.re := by dsimp [b]; simp only [mul_re]; norm_num; linarith
  have hbc : b - c = 2 * lam := by dsimp [b, c]; ring
  have hl : 0 < (2 * lam).re := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hlam
  have hM := regularized_parameter_integral (a := a) (b := b) (c := c) (z := z) hc
    (by rw [hbc]; exact hl)
  rw [hbc] at hM
  have hi : (∫ t : ℝ in (0 : ℝ)..1,
      whittakerM (κ - lam) (μ - lam) (z * t) * exp (z * (t - 1) / 2) *
        (t : ℂ) ^ (μ - lam - 1 / 2) * (1 - (t : ℂ)) ^ (2 * lam - 1)) =
      (exp (-z / 2) * z ^ r * Gamma c) *
        ∫ t : ℝ in (0 : ℝ)..1, regularizedHGFun {a} {c} (z * t) *
          (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (2 * lam - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hp : (z * t) ^ r = z ^ r * (t : ℂ) ^ r := by
      rw [cpow_def_of_ne_zero (mul_ne_zero (slitPlane_ne_zero hz) ht0),
        log_mul_ofReal t ht.1 z (slitPlane_ne_zero hz), add_mul, exp_add,
        cpow_def_of_ne_zero (slitPlane_ne_zero hz), cpow_def_of_ne_zero ht0,
        ofReal_log ht.1.le]
      ring
    rw [whittakerM, show μ - lam - (κ - lam) + 1 / 2 = a by dsimp [a]; ring,
      show 1 + 2 * (μ - lam) = c by dsimp [c]; ring,
      kummerM_eq_mul_regularizedHGFun (Complex.ne_neg_natCast_of_re_pos hc)]
    change exp (-(z * t) / 2) * (z * t) ^ r *
        (Gamma c * regularizedHGFun {a} {c} (z * t)) * exp (z * (t - 1) / 2) *
        (t : ℂ) ^ (μ - lam - 1 / 2) * (1 - (t : ℂ)) ^ (2 * lam - 1) = _
    rw [hp]
    have he : exp (-(z * t) / 2) * exp (z * (t - 1) / 2) = exp (-z / 2) := by
      rw [← exp_add]; congr 1; ring
    have hpow : (t : ℂ) ^ r * (t : ℂ) ^ (μ - lam - 1 / 2) = (t : ℂ) ^ (c - 1) := by
      rw [← cpow_add _ _ ht0]
      congr 1
      dsimp [r, c]
      ring
    calc
      _ = (exp (-(z * t) / 2) * exp (z * (t - 1) / 2)) * z ^ r * Gamma c *
          regularizedHGFun {a} {c} (z * t) *
          ((t : ℂ) ^ r * (t : ℂ) ^ (μ - lam - 1 / 2)) *
          (1 - (t : ℂ)) ^ (2 * lam - 1) := by ring
      _ = _ := by rw [he, hpow]; ring
  rw [hi, whittakerM, kummerM_eq_mul_regularizedHGFun (Complex.ne_neg_natCast_of_re_pos hb)]
  change exp (-z / 2) * z ^ (μ + 1 / 2) * (Gamma b * regularizedHGFun {a} {b} z) = _
  rw [hM]
  have hp : z ^ lam * z ^ r = z ^ (μ + 1 / 2) := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hz)]
    congr 1
    dsimp [r]
    ring
  dsimp only [b, c] at *
  have hp' : z ^ lam * z ^ r = z ^ ((2 * μ + 1) / 2) := by
    rw [hp]
    congr 1
    ring
  field_simp [Gamma_ne_zero_of_re_pos hc, Gamma_ne_zero_of_re_pos hl]
  linear_combination -Gamma (1 + 2 * μ) *
    (∫ t : ℝ in (0 : ℝ)..1, regularizedHGFun {a} {1 + 2 * μ - 2 * lam} (z * t) *
      (t : ℂ) ^ (1 + 2 * μ - 2 * lam - 1) * (1 - (t : ℂ)) ^ (2 * lam - 1)) * hp'

/-- The Bessel-`J` integral for Whittaker's `M` (DLMF 13.16.3), for `Re(κ + μ) + 1/2 > 0`,
`1 + 2μ ∉ -ℕ` and `z` in the slit plane: `M_{κ,μ}(z)/Γ(1+2μ)
= (√z e^{z/2}/Γ(1/2+μ+κ)) ∫₀^∞ e^{-t} t^{κ-1/2} J_{2μ}(2√(zt)) dt`. -/
@[dlmf 13.16.E3]
theorem whittakerM_integral_besselJ {κ μ z : ℂ} (hκ : 0 < (κ + μ).re + 1 / 2)
    (hz : z ∈ slitPlane) (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) :
    whittakerM κ μ z / Gamma (1 + 2 * μ) =
      z ^ (1 / 2 : ℂ) * exp (z / 2) / Gamma (1 / 2 + μ + κ) *
        ∫ t : ℝ in Set.Ioi 0,
          exp (-(t : ℂ)) * (t : ℂ) ^ (κ - 1 / 2) *
            besselJ (2 * μ) (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set A := 1 / 2 + μ + κ
  have hA : 0 < A.re := by simp only [A, add_re] at hκ ⊢; norm_num at hκ ⊢; linarith
  have hG : Gamma A ≠ 0 := Gamma_ne_zero_of_re_pos hA
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      exp (-(t : ℂ)) * (t : ℂ) ^ (κ - 1 / 2) *
          besselJ (2 * μ) (2 * (z * t) ^ (1 / 2 : ℂ)) =
        z ^ μ * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (A - 1) *
          regularizedHGFun ∅ {1 + 2 * μ} (-z * t)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [besselJ_two_sqrt hz0 ht, show 2 * μ + 1 = 1 + 2 * μ by ring,
      show 2 * μ / 2 = μ by ring, ofReal_exp, ofReal_neg]
    have hp : (t : ℂ) ^ (κ - 1 / 2) * (t : ℂ) ^ μ = (t : ℂ) ^ (A - 1) := by
      rw [← cpow_add _ _ ht0]; simp only [A]; ring_nf
    linear_combination (exp (-(t : ℂ)) * z ^ μ *
      regularizedHGFun ∅ {1 + 2 * μ} (-z * t)) * hp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_exp_cpow_regularized0F1 hA, whittakerM, kummerM_kummer_transform hμ,
    kummerM_eq_mul_regularizedHGFun hμ, show 1 + 2 * μ - (μ - κ + 1 / 2) = A by
      simp only [A]; ring]
  have hzz : z ^ (μ + 1 / 2) = z ^ (1 / 2 : ℂ) * z ^ μ := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have hex : exp (-z / 2) * exp z = exp (z / 2) := by
    rw [← Complex.exp_add]; ring_nf
  have hΓ : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero hμ
  rw [hzz, ← hex]
  field_simp

/-- The Bessel-`I` integral for Whittaker's `M` (DLMF 13.16.4), for `Re(κ - μ) < 1/2`,
`1 + 2μ ∉ -ℕ` and `z` in the slit plane: `M_{κ,μ}(z)/Γ(1+2μ)
= (√z e^{-z/2}/Γ(1/2+μ-κ)) ∫₀^∞ e^{-t} t^{-κ-1/2} I_{2μ}(2√(zt)) dt`. -/
@[dlmf 13.16.E4]
theorem whittakerM_integral_besselI {κ μ z : ℂ} (hκ : (κ - μ).re - 1 / 2 < 0)
    (hz : z ∈ slitPlane) (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) :
    whittakerM κ μ z / Gamma (1 + 2 * μ) =
      z ^ (1 / 2 : ℂ) * exp (-z / 2) / Gamma (1 / 2 + μ - κ) *
        ∫ t : ℝ in Set.Ioi 0,
          exp (-(t : ℂ)) * (t : ℂ) ^ (-κ - 1 / 2) *
            besselI (2 * μ) (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set A := 1 / 2 + μ - κ
  have hA : 0 < A.re := by
    simp only [A, add_re, sub_re] at hκ ⊢; norm_num at hκ ⊢; linarith
  have hG : Gamma A ≠ 0 := Gamma_ne_zero_of_re_pos hA
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      exp (-(t : ℂ)) * (t : ℂ) ^ (-κ - 1 / 2) *
          besselI (2 * μ) (2 * (z * t) ^ (1 / 2 : ℂ)) =
        z ^ μ * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (A - 1) *
          regularizedHGFun ∅ {1 + 2 * μ} (z * t)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [besselI_two_sqrt hz0 ht, show 2 * μ + 1 = 1 + 2 * μ by ring,
      show 2 * μ / 2 = μ by ring, ofReal_exp, ofReal_neg]
    have hp : (t : ℂ) ^ (-κ - 1 / 2) * (t : ℂ) ^ μ = (t : ℂ) ^ (A - 1) := by
      rw [← cpow_add _ _ ht0]; simp only [A]; ring_nf
    linear_combination (exp (-(t : ℂ)) * z ^ μ *
      regularizedHGFun ∅ {1 + 2 * μ} (z * t)) * hp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_exp_cpow_regularized0F1 hA, whittakerM, kummerM_eq_mul_regularizedHGFun hμ,
    show μ - κ + 1 / 2 = A by simp only [A]; ring]
  have hzz : z ^ (μ + 1 / 2) = z ^ (1 / 2 : ℂ) * z ^ μ := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have hΓ : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero hμ
  rw [hzz]
  field_simp

/-- The Laplace-type integral for Whittaker's `W` (DLMF 13.16.5), for `Re κ < Re μ + 1/2` and
`Re z > 0`: `W_{κ,μ}(z) = (z^{μ+1/2} 2^{-2μ}/Γ(1/2+μ-κ))
∫₁^∞ e^{-zt/2} (t-1)^{μ-1/2-κ} (t+1)^{μ-1/2+κ} dt`. -/
@[dlmf 13.16.E5]
theorem whittakerW_laplace {κ μ z : ℂ} (hμ : κ.re < μ.re + 1 / 2)
    (hz : 0 < z.re) :
    whittakerW κ μ z =
      z ^ (μ + 1 / 2) * (2 : ℂ) ^ (-(2 * μ)) / Gamma (1 / 2 + μ - κ) *
        ∫ t : ℝ in Set.Ioi 1,
          exp (-z * t / 2) * ((t : ℂ) - 1) ^ (μ - 1 / 2 - κ) *
            ((t : ℂ) + 1) ^ (μ - 1 / 2 + κ) := by
  let p : ℂ := μ - 1 / 2 - κ
  let q : ℂ := μ - 1 / 2 + κ
  let F (t : ℝ) := exp (-z * t / 2) * ((t : ℂ) - 1) ^ p * ((t : ℂ) + 1) ^ q
  have ha : 0 < (1 / 2 + μ - κ).re := by simp; linarith
  have hderiv (u : ℝ) (_hu : u ∈ Set.Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun u : ℝ => 1 + 2 * u) 2 (Set.Ioi 0) u := by
    convert ((hasDerivAt_id u).const_mul 2).const_add 1 |>.hasDerivWithinAt using 1
    · rfl
    · ring
  have hinj : Set.InjOn (fun u : ℝ => 1 + 2 * u) (Set.Ioi 0) := by
    intro u _ v _ h
    linarith
  have himage : (fun u : ℝ => 1 + 2 * u) '' Set.Ioi 0 = Set.Ioi 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change 0 < u at hu
      change 1 < 1 + 2 * u
      linarith
    · intro ht
      change 1 < t at ht
      exact ⟨(t - 1) / 2, by change 0 < (t - 1) / 2; linarith, by ring⟩
  have hs := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F
  rw [himage] at hs
  have hpoint (u : ℝ) (hu : 0 < u) : |(2 : ℝ)| • F (1 + 2 * u) =
      ((2 : ℂ) ^ (2 * μ) * exp (-z / 2)) *
        (exp (-z * u) * (u : ℂ) ^ p * (1 + (u : ℂ)) ^ q) := by
    have hpow : (2 : ℂ) ^ p * (2 : ℂ) ^ q * 2 = (2 : ℂ) ^ (2 * μ) := by
      calc
        _ = (2 : ℂ) ^ (p + q + 1) := by
          rw [cpow_add (p + q) 1 (by norm_num : (2 : ℂ) ≠ 0), cpow_one,
            cpow_add p q (by norm_num : (2 : ℂ) ≠ 0)]
        _ = _ := by congr 1; dsimp [p, q]; ring
    dsimp only [F]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul]
    push_cast
    rw [show -z * (1 + 2 * (u : ℂ)) / 2 = -z / 2 + -z * u by ring,
      show (1 + 2 * (u : ℂ)) - 1 = 2 * u by ring,
      show (1 + 2 * (u : ℂ)) + 1 = 2 * (1 + u) by ring,
      Complex.exp_add,
      Carlson.mul_cpow_of_re_pos (u := 2) (v := (u : ℂ)) (by norm_num) (by simpa using hu) p,
      Carlson.mul_cpow_of_re_pos (u := 2) (v := 1 + (u : ℂ)) (by norm_num) (by simp; linarith) q]
    linear_combination (exp (-z / 2) * exp (-z * u) * (u : ℂ) ^ p *
      (1 + (u : ℂ)) ^ q) * hpow
  have hI : (∫ t : ℝ in Set.Ioi 1, F t) = ((2 : ℂ) ^ (2 * μ) * exp (-z / 2)) *
      ∫ u : ℝ in Set.Ioi 0, exp (-z * u) * (u : ℂ) ^ p * (1 + (u : ℂ)) ^ q := by
    rw [hs, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => hpoint u hu)
  have h2 : (2 : ℂ) ^ (2 * μ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  rw [whittakerW, kummerU_laplace ha hz,
    show (1 / 2 + μ - κ) - 1 = p by dsimp [p]; ring,
    show (1 + 2 * μ) - (1 / 2 + μ - κ) - 1 = q by dsimp [q]; ring,
    show (1 / 2 : ℂ) + μ = μ + 1 / 2 by ring]
  change exp (-z / 2) * z ^ (μ + 1 / 2) * (1 / Gamma (μ + 1 / 2 - κ) * _) =
    z ^ (μ + 1 / 2) * (2 : ℂ) ^ (-(2 * μ)) / Gamma (μ + 1 / 2 - κ) *
      ∫ t : ℝ in Set.Ioi 1, F t
  rw [hI, cpow_neg]
  have hcancel (A B D E I : ℂ) (hD : D ≠ 0) :
      E * B * (1 / A * I) = B * D⁻¹ / A * ((D * E) * I) := by
    simp only [div_eq_mul_inv, one_mul]
    linear_combination -(E * B * A⁻¹ * I) * (inv_mul_cancel₀ hD)
  exact hcancel _ _ _ _ _ h2

/-- A Bessel-K integral for Whittaker W. Both parameter bounds are necessary for the
ordinary integral: at `κ = 0`, `μ = 1/2` the omitted second bound would give a zero
Gamma prefactor although `W` is nonzero. The totalized values also differ at `z = 0`. -/
@[dlmf 13.16.E8]
theorem whittakerW_integral_besselK {κ μ z : ℂ} (hκ : 0 < (μ - κ).re + 1 / 2)
    (hκ' : 0 < (-μ - κ).re + 1 / 2)
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    whittakerW κ μ z =
      2 * z ^ (1 / 2 : ℂ) * exp (-z / 2) /
          (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ)) *
        ∫ t : ℝ in Set.Ioi 0,
          exp (-(t : ℂ)) * (t : ℂ) ^ (-κ - 1 / 2) *
            besselK (2 * μ) (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have hzs : z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr fun him => hz0 (Complex.ext ?_ ?_) <;> simp [← h, him]
  have hU := kummerU_eq_integral_besselK (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ) hzs
    (by simp at hκ' ⊢; linarith) (by simp at hκ ⊢; linarith)
  rw [show (1 - (1 + 2 * μ)) / 2 = -μ by ring,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring,
    show 1 / 2 + μ - κ - (1 + 2 * μ) / 2 - 1 / 2 = -κ - 1 / 2 by ring,
    show (1 : ℂ) + 2 * μ - 1 = 2 * μ by ring] at hU
  rw [whittakerW, hU]
  have hp : z ^ (1 / 2 + μ) * z ^ (-μ) = z ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hz0]; ring_nf
  rw [← hp]
  ring

/-- The Mellin–Barnes integral for `W_{κ,μ}(x)` (DLMF 13.16.11), for `x > 0` and a contour
`Re t = σ` with `Re(1/2 ± μ) + σ > 0` and `Re κ + σ < 0`, with the prefactor `e^{-x/2}/(2πi)`
and integrand `Γ(1/2+μ+t)Γ(1/2-μ+t)Γ(-κ-t)/(Γ(1/2+μ-κ)Γ(1/2-μ-κ)) x^{-t}`. -/
@[dlmf 13.16.E11]
theorem whittakerW_barnes {κ μ : ℂ} {x σ : ℝ} (hx : 0 < x)
    (hμ : 0 < (1 / 2 + μ).re + σ) (hμ' : 0 < (1 / 2 - μ).re + σ)
    (hκ : κ.re + σ < 0) :
    whittakerW κ μ x =
      exp (-(x : ℂ) / 2) / (2 * π * I) *
        ∫ t : ℝ, Gamma (1 / 2 + μ + σ + I * t) * Gamma (1 / 2 - μ + σ + I * t) *
          Gamma (-κ - (σ + I * t)) /
          (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ)) *
          (x : ℂ) ^ (-(σ + I * t)) * I := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hU := kummerU_barnes (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ) (σ := σ + κ.re) hx
    (by simp only [sub_re, add_re] at hμ ⊢; linarith)
    (by simp only [sub_re, add_re, mul_re] at hμ' ⊢; norm_num at hμ' ⊢; linarith)
    (by linarith)
  set F : ℝ → ℂ := fun t => Gamma (1 / 2 + μ - κ + ((σ + κ.re : ℝ) : ℂ) + I * t) *
    Gamma (1 + (1 / 2 + μ - κ) - (1 + 2 * μ) + ((σ + κ.re : ℝ) : ℂ) + I * t) *
    Gamma (-(((σ + κ.re : ℝ) : ℂ) + I * t)) /
    (Gamma (1 / 2 + μ - κ) * Gamma (1 + (1 / 2 + μ - κ) - (1 + 2 * μ))) *
    (x : ℂ) ^ (-(((σ + κ.re : ℝ) : ℂ) + I * t)) * I with hF
  have htr := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume) F κ.im
  rw [← htr] at hU
  have hpt : ∀ t : ℝ, F (t + κ.im) = (x : ℂ) ^ (-κ) *
      (Gamma (1 / 2 + μ + σ + I * t) * Gamma (1 / 2 - μ + σ + I * t) *
        Gamma (-κ - (σ + I * t)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ)) *
        (x : ℂ) ^ (-(σ + I * t)) * I) := by
    intro t
    have e : ((σ + κ.re : ℝ) : ℂ) + I * ((t + κ.im : ℝ) : ℂ) = σ + I * t + κ := by
      apply Complex.ext <;> simp
    simp only [hF]
    rw [show 1 / 2 + μ - κ + ((σ + κ.re : ℝ) : ℂ) + I * ((t + κ.im : ℝ) : ℂ) =
        1 / 2 + μ - κ + (((σ + κ.re : ℝ) : ℂ) + I * ((t + κ.im : ℝ) : ℂ)) by ring,
      show 1 + (1 / 2 + μ - κ) - (1 + 2 * μ) + ((σ + κ.re : ℝ) : ℂ) + I * ((t + κ.im : ℝ) : ℂ) =
        1 + (1 / 2 + μ - κ) - (1 + 2 * μ) + (((σ + κ.re : ℝ) : ℂ) + I * ((t + κ.im : ℝ) : ℂ)) by
        ring, e,
      show 1 / 2 + μ - κ + (σ + I * t + κ) = 1 / 2 + μ + σ + I * t by ring,
      show 1 + (1 / 2 + μ - κ) - (1 + 2 * μ) + (σ + I * t + κ) = 1 / 2 - μ + σ + I * t by ring,
      show 1 + (1 / 2 + μ - κ) - (1 + 2 * μ) = 1 / 2 - μ - κ by ring,
      show -((σ : ℂ) + I * t + κ) = -κ - (σ + I * t) by ring,
      show -κ - ((σ : ℂ) + I * t) = -κ + -(σ + I * t) by ring, cpow_add _ _ hx0]
    rw [show -κ + -((σ : ℂ) + I * t) = -κ - (σ + I * t) by ring]
    ring
  simp only [hpt] at hU
  rw [MeasureTheory.integral_const_mul] at hU
  rw [whittakerW, hU]
  have hxx : (x : ℂ) ^ (1 / 2 + μ) * (x : ℂ) ^ (-(1 / 2 + μ - κ)) * (x : ℂ) ^ (-κ) = 1 := by
    rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]; ring_nf; exact cpow_zero _
  generalize (∫ t : ℝ, Gamma (1 / 2 + μ + σ + I * t) * Gamma (1 / 2 - μ + σ + I * t) *
    Gamma (-κ - (σ + I * t)) / (Gamma (1 / 2 + μ - κ) * Gamma (1 / 2 - μ - κ)) *
    (x : ℂ) ^ (-(σ + I * t)) * I) = J
  linear_combination (exp (-(x : ℂ) / 2) / (2 * π * I) * J) * hxx

/-- The Mellin–Barnes integral (DLMF 13.16.12), for `x > 0` and a contour `Re t = σ` with
`Re(1/2 ± μ) + σ > 0`: `W_{κ,μ}(x) = (e^{x/2}/(2πi)) ∫ Γ(1/2+μ+t)Γ(1/2-μ+t)/Γ(1-κ+t) x^{-t} dt`. -/
@[dlmf 13.16.E12]
theorem whittakerW_barnes_exp {κ μ : ℂ} {x σ : ℝ} (hx : 0 < x)
    (hμ : 0 < (1 / 2 + μ).re + σ) (hμ' : 0 < (1 / 2 - μ).re + σ) :
    whittakerW κ μ x =
      exp ((x : ℂ) / 2) / (2 * π * I) *
        ∫ t : ℝ, Gamma (1 / 2 + μ + σ + I * t) * Gamma (1 / 2 - μ + σ + I * t) /
          Gamma (1 - κ + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  set σ₁ : ℝ := σ + (1 / 2 - μ).re with hσ₁
  set τ₁ : ℝ := (1 / 2 - μ).im with hτ₁
  have hU := kummerU_barnes_exp (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ) (σ := σ₁) hx
    (by simp only [hσ₁, sub_re, add_re, mul_re] at hμ ⊢; norm_num at hμ ⊢; linarith)
    (by simp only [hσ₁] at hμ' ⊢; linarith)
  set F : ℝ → ℂ := fun t => Gamma (1 + 2 * μ - 1 + σ₁ + I * t) * Gamma (σ₁ + I * t) /
    Gamma (1 / 2 + μ - κ + σ₁ + I * t) * (x : ℂ) ^ (-(σ₁ + I * t)) * I with hF
  have htr := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume) F τ₁
  rw [← htr] at hU
  have hpt : ∀ t : ℝ, F (t + τ₁) = (x : ℂ) ^ (-(1 / 2 - μ)) *
      (Gamma (1 / 2 + μ + σ + I * t) * Gamma (1 / 2 - μ + σ + I * t) /
        Gamma (1 - κ + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I) := by
    intro t
    have e : (σ₁ : ℂ) + I * ((t + τ₁ : ℝ) : ℂ) = σ + I * t + (1 / 2 - μ) := by
      apply Complex.ext <;> simp [hσ₁, hτ₁]
    simp only [hF]
    rw [show 1 + 2 * μ - 1 + (σ₁ : ℂ) + I * ((t + τ₁ : ℝ) : ℂ) =
        1 + 2 * μ - 1 + ((σ₁ : ℂ) + I * ((t + τ₁ : ℝ) : ℂ)) by ring,
      show 1 / 2 + μ - κ + (σ₁ : ℂ) + I * ((t + τ₁ : ℝ) : ℂ) =
        1 / 2 + μ - κ + ((σ₁ : ℂ) + I * ((t + τ₁ : ℝ) : ℂ)) by ring, e,
      show 1 + 2 * μ - 1 + (σ + I * t + (1 / 2 - μ)) = 1 / 2 + μ + σ + I * t by ring,
      show (σ : ℂ) + I * t + (1 / 2 - μ) = 1 / 2 - μ + σ + I * t by ring,
      show 1 / 2 + μ - κ + (1 / 2 - μ + σ + I * t) = 1 - κ + σ + I * t by ring,
      show -(1 / 2 - μ + σ + I * t) = -(1 / 2 - μ) + -((σ : ℂ) + I * t) by ring,
      cpow_add _ _ hx0]
    ring
  simp only [hpt] at hU
  rw [MeasureTheory.integral_const_mul] at hU
  rw [whittakerW, hU]
  have hxx : (x : ℂ) ^ (1 / 2 + μ) * (x : ℂ) ^ (1 - (1 + 2 * μ)) *
      (x : ℂ) ^ (-(1 / 2 - μ)) = 1 := by
    rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]; ring_nf; exact cpow_zero _
  have hee : exp (-(x : ℂ) / 2) * exp (x : ℂ) = exp ((x : ℂ) / 2) := by
    rw [← exp_add]; ring_nf
  generalize (∫ t : ℝ, Gamma (1 / 2 + μ + σ + I * t) * Gamma (1 / 2 - μ + σ + I * t) /
    Gamma (1 - κ + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I) = J
  rw [← hee]
  linear_combination (exp (-(x : ℂ) / 2) * exp (x : ℂ) / (2 * π * I) * J) * hxx

end DLMF.Confluent

end
end
