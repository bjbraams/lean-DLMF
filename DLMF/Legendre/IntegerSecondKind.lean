/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Legendre.Neumann
public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.Integer
import DLMF.Legendre.Series
import DLMFMathlib.Analysis.Integral.PrincipalValue
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Legendre.Basic.Properties

/-!
# Integer-degree second-kind Legendre functions and their polynomial part

Temme, *Special Functions* (1996), Chapter 8, equations (8.24)–(8.33),
pages 200–202. The explicit polynomial identities have no branch restriction;
Neumann's integral uses the maximal ordinary integer-degree domain, the complement
of the real interval `[-1,1]`. On the interval its symmetric principal value is Ferrers Q.
The polynomial convolution reuses the proved DLMF 14.7.4 identity. Differentiable subtraction
gives real-axis divided-difference integrability; Mathlib’s almost-everywhere integral congruence
extends its polynomial recurrence across the removable point. The generic principal-value
subtraction theorem identifies the Ferrers boundary value. Integer parity extends
Neumann's slit-plane representation to the full complement of the orthogonality interval.
-/

public noncomputable section

open Complex Filter Set Finset
open scoped Real Topology

namespace DLMF.Legendre

/-- The convolution expression for Temme's `W_{n-1}`, using the canonical polynomial part.
Temme (8.25)–(8.28). -/
theorem legendreQPoly_eval_eq_convolution (n : ℕ) (z : ℂ) :
    (legendreQPoly n).eval z = ∑ k ∈ Icc 1 n,
      DLMF.OrthogonalPolynomials.legendrePolynomialP (k - 1) z *
        DLMF.OrthogonalPolynomials.legendrePolynomialP (n - k) z / (k : ℂ) := by
  rw [legendreQPoly_convolution]
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  · intro j _ k _ he
    omega
  · intro k hk
    have hk := Finset.mem_Icc.mp hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have hc : (n : ℂ) - j - 1 = ((n - (j + 1) : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring_nf
    rw [hc, GeneratingSeries.legendreP_nat_eq_legendrePolynomialP,
      GeneratingSeries.legendreP_nat_eq_legendrePolynomialP, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]

/-- The expansion of the polynomial part in lower Legendre polynomials.
Temme (8.29)–(8.32). -/
theorem legendreQPoly_eval_eq_legendre_sum (n : ℕ) (z : ℂ) :
    (legendreQPoly n).eval z = ∑ k ∈ range n,
      ((2 * k + 1 : ℕ) : ℂ) * (1 - (-1 : ℂ) ^ (n + k)) /
        (((n - k : ℕ) : ℂ) * ((n + k + 1 : ℕ) : ℂ)) *
          DLMF.OrthogonalPolynomials.legendrePolynomialP k z := by
  sorry

/-- Neumann's kernel is integrable throughout the complement of the closed real interval.
Temme (8.33). -/
theorem intervalIntegrable_neumann_kernel (n : ℕ) {z : ℂ}
    (hz : z ∉ ofReal '' Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ =>
      DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (z - t))
        MeasureTheory.volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
  have hne : z - (t : ℂ) ≠ 0 := by
    intro he
    exact hz ⟨t, ht', (sub_eq_zero.mp he).symm⟩
  exact ((differentiable_legendrePolynomialP n).continuous.continuousAt.comp
    continuous_ofReal.continuousAt).continuousWithinAt.div
      (continuousWithinAt_const.sub continuous_ofReal.continuousWithinAt) hne

/-- Integer-degree second-kind Legendre functions have parity `(-1)^(n+1)`. The
identity also respects the totalized value at zero and every complex argument. -/
theorem legendreQ_nat_neg (n : ℕ) (z : ℂ) :
    legendreQ n (-z) = (-1 : ℂ) ^ (n + 1) * legendreQ n z := by
  have hpow (w : ℂ) : w ^ (-((n : ℂ) + 1)) = (w ^ (n + 1))⁻¹ := by
    rw [Complex.cpow_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
  have hs : ((-1 : ℂ) ^ (n + 1))⁻¹ = (-1 : ℂ) ^ (n + 1) := by
    simp only [← inv_pow, inv_neg, inv_one]
  unfold legendreQ
  rw [hpow (-z), hpow z, neg_sq, neg_pow, mul_inv_rev, hs]
  ring

/-- Neumann's representation on the full natural integer-degree domain.
Temme (8.33). -/
theorem legendreQ_nat_eq_neumann_integral (n : ℕ) {z : ℂ}
    (hz : z ∉ ofReal '' Icc (-1 : ℝ) 1) :
    legendreQ n z = (1 / 2 : ℂ) *
      ∫ t in (-1 : ℝ)..1,
        DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (z - t) := by
  by_cases hs : z - 1 ∈ slitPlane
  · exact legendreQ_nat_eq_integral n hs
  have hs' : -z - 1 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hs ⊢
    simp only [sub_re, sub_im, one_re, one_im, sub_zero] at hs
    push Not at hs
    left
    have hzlt : z.re < -1 := by
      by_contra hn
      have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hs.2]
      exact hz ⟨z.re, ⟨by linarith, by linarith [hs.1]⟩, he⟩
    simp only [sub_re, neg_re, one_re]
    linarith
  have hparity (t : ℝ) :
      DLMF.OrthogonalPolynomials.legendrePolynomialP n (-(t : ℂ)) =
        (-1 : ℂ) ^ n * DLMF.OrthogonalPolynomials.legendrePolynomialP n t := by
    simpa only [DLMF.OrthogonalPolynomials.legendrePolynomialP] using
      DLMF.OrthogonalPolynomials.jacobi_reflection (by norm_num) (by norm_num) n (t : ℂ)
  have hreflect :
      (∫ t in (-1 : ℝ)..1,
        DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (-z - t)) =
      (-1 : ℂ) ^ (n + 1) * ∫ t in (-1 : ℝ)..1,
        DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (z - t) := by
    have he := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t : ℝ => DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (-z - t))
    simp only [neg_neg] at he
    rw [← he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [ofReal_neg, hparity, pow_succ]
    have hd : -z - -(t : ℂ) = -(z - t) := by ring
    rw [hd, div_neg]
    ring
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (-1 : ℂ) ≠ 0))
  calc
    (-1 : ℂ) ^ (n + 1) * legendreQ n z = legendreQ n (-z) := (legendreQ_nat_neg n z).symm
    _ = 1 / 2 * ∫ t in (-1 : ℝ)..1,
      DLMF.OrthogonalPolynomials.legendrePolynomialP n t / (-z - t) :=
        legendreQ_nat_eq_integral n hs'
    _ = _ := by rw [hreflect]; ring

section NeumannPrincipalValue

open MeasureTheory Polynomial DLMF.OrthogonalPolynomials

/-- The Legendre divided difference is interval integrable with its totalized value zero
at the removable point. -/
theorem intervalIntegrable_legendrePolynomialP_sub_div (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t)) volume (-1) 1 := by
  have hf : IntegrableOn (fun t : ℝ => legendrePolynomialP n t) (Icc (-1) 1) :=
    ContinuousOn.integrableOn_Icc
      (((differentiable_legendrePolynomialP n).continuous.comp continuous_ofReal).continuousOn)
  have hd : DifferentiableAt ℝ (fun t : ℝ => legendrePolynomialP n t) x :=
    ((differentiable_legendrePolynomialP n).restrictScalars ℝ).differentiableAt.comp x
      Complex.differentiable_ofReal.differentiableAt
  have hi := pv_integrableOn_sub_of_differentiableAt hf hd
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
  apply hi.congr
  exact ae_of_all _ fun t => by
    dsimp only
    rw [← sub_div, show (t : ℂ) - x = -((x : ℂ) - t) by ring, div_neg]
    ring
/-- The polynomial part equals the divided-difference integral at every real argument.
Its value at the single removable point does not affect the integral. -/
theorem legendreQPoly_eval_ofReal_eq_integral (n : ℕ) (x : ℝ) :
    (legendreQPoly n).eval (x : ℂ) = (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
      (legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t) := by
  have hne : ∀ᵐ t : ℝ, (x : ℂ) - t ≠ 0 := by
    have hae : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
    filter_upwards [hae] with t ht
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.symm)
  have hI (k : ℕ) := intervalIntegrable_legendrePolynomialP_sub_div k x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [legendreQPoly, legendrePolynomialP_zero]
    | 1, _ =>
      have heq : (∫ t in (-1 : ℝ)..1,
          (legendrePolynomialP 1 x - legendrePolynomialP 1 t) / ((x : ℂ) - t)) =
          ∫ _ in (-1 : ℝ)..1, (1 : ℂ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hne] with t ht _
        simp only [legendrePolynomialP_one]
        exact div_self ht
      rw [legendreQPoly, eval_one, heq]
      norm_num
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hLc : Continuous fun t : ℝ => legendrePolynomialP (n + 1) (t : ℂ) :=
        (differentiable_legendrePolynomialP _).continuous.comp continuous_ofReal
      have hrec : ∀ᵐ t : ℝ,
          (legendrePolynomialP (n + 2) x - legendrePolynomialP (n + 2) t) / ((x : ℂ) - t) =
            ((2 * n + 3) * ((x : ℂ) * ((legendrePolynomialP (n + 1) x -
                legendrePolynomialP (n + 1) t) / ((x : ℂ) - t)) +
              legendrePolynomialP (n + 1) t) - (n + 1)
                  * ((legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t))) /
              (n + 2) := by
        filter_upwards [hne] with t ht
        have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
        have rx := legendrePolynomialP_recurrence n (x : ℂ)
        have rt := legendrePolynomialP_recurrence n (t : ℂ)
        field_simp
        linear_combination rx - rt
      rw [intervalIntegral.integral_congr_ae (hrec.mono fun _ ht _ => ht),
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub ((((hI (n + 1)).const_mul x).add
          (hLc.intervalIntegrable _ _)).const_mul _) ((hI n).const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hI (n + 1)).const_mul x)
          (hLc.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_legendrePolynomialP_succ]
      simp only [legendreQPoly, eval_mul, eval_sub, eval_C, eval_X]
      rw [h1, h0]
      have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      field_simp
      ring

/-- The symmetric principal value of Neumann's integral is Ferrers Q on the cut.
Temme (8.33) and its cut interpretation. -/
theorem tendsto_neumann_principalValue_ferrersQ (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => (1 / 2 : ℂ) *
      ((∫ t in (-1 : ℝ)..(x - ε),
          DLMF.OrthogonalPolynomials.legendrePolynomialP n t / ((x : ℂ) - t)) +
        ∫ t in (x + ε)..(1 : ℝ),
          DLMF.OrthogonalPolynomials.legendrePolynomialP n t / ((x : ℂ) - t)))
      (𝓝[>] 0) (𝓝 (ferrersQ n 0 x)) := by
  have hf : IntegrableOn (fun t : ℝ => legendrePolynomialP n t) (Icc (-1) 1) :=
    ContinuousOn.integrableOn_Icc
      (((differentiable_legendrePolynomialP n).continuous.comp continuous_ofReal).continuousOn)
  have hd : DifferentiableAt ℝ (fun t : ℝ => legendrePolynomialP n t) x :=
    ((differentiable_legendrePolynomialP n).restrictScalars ℝ).differentiableAt.comp x
      Complex.differentiable_ofReal.differentiableAt
  have h := (pv_tendsto_div_sub hx.1 hx.2 hf hd).const_mul (-1 / 2 : ℂ)
  simp only [sub_neg_eq_add] at h
  have hregular : (∫ t in (-1 : ℝ)..1,
      (legendrePolynomialP n t - legendrePolynomialP n x) / ((t : ℂ) - x)) =
      2 * (legendreQPoly n).eval (x : ℂ) := by
    have heq : (fun t : ℝ =>
        (legendrePolynomialP n t - legendrePolynomialP n x) / ((t : ℂ) - x)) =
        fun t : ℝ => (legendrePolynomialP n x - legendrePolynomialP n t) / ((x : ℂ) - t) := by
      funext t
      rw [show legendrePolynomialP n t - legendrePolynomialP n x =
        -(legendrePolynomialP n x - legendrePolynomialP n t) by ring,
        show (t : ℂ) - x = -((x : ℂ) - t) by ring, neg_div_neg_eq]
    rw [heq]
    linear_combination -2 * legendreQPoly_eval_ofReal_eq_integral n x
  have hlog : log ((1 + x) / (1 - x) : ℂ) = -(Real.log ((1 - x) / (x + 1)) : ℂ) := by
    have hreal : (1 + x) / (1 - x) = ((1 - x) / (x + 1))⁻¹ := by field_simp; ring
    calc
      _ = (Real.log ((1 + x) / (1 - x)) : ℂ) := by
        simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_one] using
          (Complex.ofReal_log (show 0 ≤ (1 + x) / (1 - x) from
            (div_pos (by linarith [hx.1]) (by linarith [hx.2])).le)).symm
      _ = _ := by rw [hreal, Real.log_inv, Complex.ofReal_neg]
  have hvalue : (-1 / 2 : ℂ) * ((∫ t in (-1 : ℝ)..1,
      (legendrePolynomialP n t - legendrePolynomialP n x) / ((t : ℂ) - x)) +
      legendrePolynomialP n x * Real.log ((1 - x) / (x + 1))) = ferrersQ n 0 x := by
    rw [hregular, ferrersQ_nat_logarithm n hx, ferrersP_zero _ hx.1,
      GeneratingSeries.legendreP_nat_eq_legendrePolynomialP, hlog]
    ring
  rw [hvalue] at h
  apply h.congr'
  have hneg (u v : ℝ) : (∫ t in u..v, legendrePolynomialP n t / ((x : ℂ) - t)) =
      -(∫ t in u..v, legendrePolynomialP n t / ((t : ℂ) - x)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show (x : ℂ) - t = -((t : ℂ) - x) by ring, div_neg]
  filter_upwards [] with ε
  rw [hneg, hneg]
  ring

end NeumannPrincipalValue

end DLMF.Legendre
