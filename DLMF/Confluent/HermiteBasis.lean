/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.KummerM
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMFMathlib.Analysis.ODE.FundamentalPair
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# A Kummer basis for Hermite's differential equation

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 6, Exercise 6.9,
equation (6.27), gives the even and odd confluent hypergeometric solutions for every
real order. Integer Hermite polynomials alone do not cover this parameter range.
-/

public noncomputable section

open Complex DLMF.Hypergeometric

namespace DLMF.Confluent.Real

/-- Unique coordinates in the even and odd Kummer basis characterize all real `C²`
solutions of Hermite's equation. Duverney Exercise 6.9, equation (6.27). -/
theorem hermite_equation_iff_existsUnique_kummer_coordinates (ν : ℝ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) :
    (∀ x : ℝ, iteratedDeriv 2 y x - 2 * x * deriv y x + 2 * ν * y x = 0) ↔
      ∃! c : ℝ × ℝ, ∀ x : ℝ,
        y x = c.1 * (DLMF.Confluent.kummerM (-(ν : ℂ) / 2) (1 / 2)
          ((x : ℂ) ^ 2)).re + c.2 * x *
          (DLMF.Confluent.kummerM ((1 - (ν : ℂ)) / 2) (3 / 2)
            ((x : ℂ) ^ 2)).re := by
  let M := kummerM (-(ν : ℂ) / 2) (1 / 2)
  let N := kummerM ((1 - (ν : ℂ)) / 2) (3 / 2)
  have hM (z : ℂ) : AnalyticAt ℂ M z :=
    analyticOnNhd_kummerM (Complex.ne_neg_natCast_of_re_pos (by norm_num)) z (Set.mem_univ z)
  have hN (z : ℂ) : AnalyticAt ℂ N z :=
    analyticOnNhd_kummerM (Complex.ne_neg_natCast_of_re_pos (by norm_num)) z (Set.mem_univ z)
  have hcompose {u : ℂ → ℂ} (z : ℂ) (hu : DifferentiableAt ℂ u (z ^ 2)) :
      HasDerivAt (fun t => u (t ^ 2)) (2 * z * deriv u (z ^ 2)) z := by
    have h := hu.hasDerivAt.comp_of_eq z (hasDerivAt_pow 2 z) rfl
    exact h.congr_deriv (by norm_num; ring)
  let F (z : ℂ) := M (z ^ 2)
  let F' (z : ℂ) := 2 * z * deriv M (z ^ 2)
  let G (z : ℂ) := z * N (z ^ 2)
  let G' (z : ℂ) := N (z ^ 2) + 2 * z ^ 2 * deriv N (z ^ 2)
  have hF (z : ℂ) : HasDerivAt F (F' z) z ∧
      HasDerivAt F' (2 * z * F' z + (-2 * (ν : ℂ)) * F z) z := by
    refine ⟨hcompose z (hM (z ^ 2)).differentiableAt, ?_⟩
    have hd := ((hasDerivAt_id z).const_mul 2).mul
      (hcompose z (hM (z ^ 2)).deriv.differentiableAt)
    refine hd.congr_deriv ?_
    have hode := kummerM_ode (a := -(ν : ℂ) / 2) (z := z ^ 2)
      (Complex.ne_neg_natCast_of_re_pos (show 0 < ((1 / 2 : ℂ)).re by norm_num))
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hode
    dsimp only [F, F', M, id]
    linear_combination 4 * hode
  have hG (z : ℂ) : HasDerivAt G (G' z) z ∧
      HasDerivAt G' (2 * z * G' z + (-2 * (ν : ℂ)) * G z) z := by
    constructor
    · have hd := (hasDerivAt_id z).mul (hcompose z (hN (z ^ 2)).differentiableAt)
      exact hd.congr_deriv (by dsimp only [G', id]; ring)
    · have hd := (hcompose z (hN (z ^ 2)).differentiableAt).add
        (((hasDerivAt_pow 2 z).const_mul 2).mul
          (hcompose z (hN (z ^ 2)).deriv.differentiableAt))
      refine hd.congr_deriv ?_
      have hode := kummerM_ode (a := (1 - (ν : ℂ)) / 2) (z := z ^ 2)
        (Complex.ne_neg_natCast_of_re_pos (show 0 < ((3 / 2 : ℂ)).re by norm_num))
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hode
      dsimp only [G, G', N]
      norm_num
      linear_combination (4 * z) * hode
  let f (x : ℝ) := (F x).re
  let f' (x : ℝ) := (F' x).re
  let g (x : ℝ) := (G x).re
  let g' (x : ℝ) := (G' x).re
  have hrestrict {u u' : ℂ → ℂ}
      (hu : ∀ z, HasDerivAt u (u' z) z ∧
        HasDerivAt u' (2 * z * u' z + (-2 * (ν : ℂ)) * u z) z) (x : ℝ) :
      HasDerivAt (fun t : ℝ => (u t).re) ((u' x).re) x ∧
        HasDerivAt (fun t : ℝ => (u' t).re) (2 * x * (u' x).re + (-2 * ν) * (u x).re) x := by
    refine ⟨(hu x).1.real_of_complex, ?_⟩
    simpa only [add_re, ← ofReal_neg, ← ofReal_ofNat, ← ofReal_mul, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero] using
      (hu x).2.real_of_complex
  have hW : f 0 * g' 0 - g 0 * f' 0 ≠ 0 := by
    simp [f, f', g, g', F, F', G, G', M, N, kummerM_zero]
  have h := ODE.linear_ode_iff_existsUnique_linearCombination_of_wronskian_ne_zero
    (p := fun x => 2 * x) (q := fun _ => -2 * ν) (by fun_prop) continuous_const hy
    (hrestrict hF) (hrestrict hG) hW
  have hform (a b c : ℝ) : a - b + c = 0 ↔ a = b + -c := by constructor <;> intro hh <;> linarith
  simp only [hform]
  convert h using 3
  · ring
  · simp only [F, G, M, N, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_assoc]

end DLMF.Confluent.Real
