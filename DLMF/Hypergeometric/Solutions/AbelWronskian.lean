/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Abel's Wronskian form for arbitrary Gauss solutions

Andrews, Askey and Roy, *Special Functions*, Lemma 3.2.6, p. 135
(synopsis AAR-3.2.3–3.2.11). The branch domain is connected and excludes both
principal logarithmic cuts. No condition on exponent differences is needed.
The quotient of the Wronskian by its explicit power factor has zero derivative.
Mathlib's constancy theorem on open preconnected sets determines the quotient.
-/

public section

open Complex

namespace DLMF.Hypergeometric

/-- The Wronskian of any two Gauss solutions is a constant multiple of the explicit
power factor. Andrews–Askey–Roy, *Special Functions*, Lemma 3.2.6, p. 135
(synopsis AAR-3.2.3–3.2.11). Both functions may be dependent, giving constant zero. -/
theorem exists_solutionWronskian_eq_cpow (a b c : ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hbranch : ∀ z ∈ U, z ∈ slitPlane ∧ 1 - z ∈ slitPlane)
    (f g : ℂ → ℂ) (hf : ContDiffOn ℂ 2 f U) (hg : ContDiffOn ℂ 2 g U)
    (hfeq : ∀ z ∈ U, gaussOperator a b c f z = 0)
    (hgeq : ∀ z ∈ U, gaussOperator a b c g z = 0) :
    ∃ C : ℂ, ∀ z ∈ U,
      ODE.wronskian f g z = C * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  let W := ODE.wronskian f g
  let M (z : ℂ) := z ^ (-c) * (1 - z) ^ (c - a - b - 1)
  have hM (z : ℂ) (hz : z ∈ U) : M z ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hbranch z hz).1)))
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hbranch z hz).2)))
  have hconst (z : ℂ) (hz : z ∈ U) : HasDerivAt (fun w => W w / M w) 0 z := by
    let p : ℂ := (c - (a + b + 1) * z) / (z * (1 - z))
    have hz0 := slitPlane_ne_zero (hbranch z hz).1
    have hz1 := slitPlane_ne_zero (hbranch z hz).2
    have hf' := ((hf.differentiableOn (by norm_num)) z hz).differentiableAt (hU.mem_nhds hz)
    have hg' := ((hg.differentiableOn (by norm_num)) z hz).differentiableAt (hU.mem_nhds hz)
    have hf'' := (((hf.deriv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      (by norm_num)) z hz).differentiableAt (hU.mem_nhds hz)
    have hg'' := (((hg.deriv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      (by norm_num)) z hz).differentiableAt (hU.mem_nhds hz)
    have hW : HasDerivAt W (-p * W z) z := by
      apply (ODE.hasDerivAt_wronskian hf'.hasDerivAt hg'.hasDerivAt
        hf''.hasDerivAt hg''.hasDerivAt).congr_deriv
      have hF := hfeq z hz
      have hG := hgeq z hz
      simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero] at hF hG
      dsimp only [p, W, ODE.wronskian]
      field_simp [hz0, hz1]
      linear_combination f z * hG - g z * hF
    have hdM : HasDerivAt M (-p * M z) z := by
      apply (((hasDerivAt_id z).cpow_const (c := -c) (hbranch z hz).1).mul
        (((hasDerivAt_id z).const_sub 1).cpow_const (c := c - a - b - 1)
          (hbranch z hz).2)).congr_deriv
      simp only [id_eq, mul_one]
      rw [cpow_sub (-c) 1 hz0, cpow_sub (c - a - b - 1) 1 hz1, cpow_one, cpow_one]
      dsimp only [p, M]
      field_simp [hz0, hz1]
      ring
    exact ((hW.div hdM (hM z hz)).congr_deriv (by ring))
  obtain ⟨C, hC⟩ := hU.exists_is_const_of_deriv_eq_zero hconnected
    (fun z hz => (hconst z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hconst z hz).deriv)
  exact ⟨C, fun z hz => by simpa only [M, mul_assoc] using
    (div_eq_iff (hM z hz)).mp (hC z hz)⟩

end DLMF.Hypergeometric
