/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.Gamma.Asymptotics.ShiftedStirling
import DLMF.Legendre.StieltjesSeries

/-!
# The leading compact-uniform Legendre Darboux formula

Olver, *Asymptotics and Special Functions*, Chapter 4, §8,
pp. 127–130. The leading amplitude uses n rather than
an unexpanded Gamma quotient.
-/

public noncomputable section

open Complex Filter Asymptotics Set
open DLMF.Hypergeometric DLMF.OrthogonalPolynomials
open scoped Topology

namespace DLMF.Legendre

/-- The leading Legendre asymptotic has an absolute O(n^(-3/2)) error uniformly away from
both angular endpoints. Olver, Chapter 4, §8. -/
theorem legendrePolynomialP_darboux_leading_uniform {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
      ∀ θ ∈ Set.Icc δ (Real.pi - δ),
        ‖legendrePolynomialP n (Real.cos θ) -
          ((Real.sqrt (2 / (Real.pi * n * Real.sin θ)) *
            Real.cos (((n : ℝ) + 1 / 2) * θ - Real.pi / 4) : ℝ) : ℂ)‖ ≤
          C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hGammaLeading :
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
        |Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 3 / 2) -
          (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hg := DLMF.Gamma.Gamma_ratio_expansion 1 (3 / 2) 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one,
      DLMF.Gamma.stirlingRatioG_zero, mul_one] at hg
    have hg' : (fun t : ℝ => Gamma ((t : ℂ) + 1) / Gamma ((t : ℂ) + 3 / 2) -
        (t : ℂ) ^ (-(1 / 2 : ℂ))) =O[atTop] fun t : ℝ => (t : ℂ) ^ (-(3 / 2 : ℂ)) := by
      convert hg using 1 <;> norm_num
    obtain ⟨C, hC, hb⟩ := hg'.exists_pos
    have hb' := hb.comp_tendsto (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ))
      atTop atTop)
    obtain ⟨A, hA⟩ := eventually_atTop.mp hb'.bound
    refine ⟨C, hC, max A 1, le_max_right _ _, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right A 1).trans hn))
    have h := hA n ((le_max_left A 1).trans hn)
    have hGa : Gamma ((n : ℂ) + 1) = (Real.Gamma ((n : ℝ) + 1) : ℂ) := by
      rw [← Gamma_ofReal]; congr 1; push_cast; rfl
    have hGb : Gamma ((n : ℂ) + 3 / 2) = (Real.Gamma ((n : ℝ) + 3 / 2) : ℂ) := by
      rw [← Gamma_ofReal]; congr 1; push_cast; rfl
    have hhalf : ((n : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) =
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [ofReal_cpow hn0.le]
      norm_num
    have hthree : ((n : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) =
        (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [ofReal_cpow hn0.le]
      norm_num
    simp only [Function.comp_apply] at h
    rw [hhalf, hthree] at h
    simp only [ofReal_natCast, hGa, hGb, ← ofReal_div, ← ofReal_sub, norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at h
    exact h
  let S := Set.Icc δ (Real.pi - δ)
  let amp (θ : ℝ) := Real.sqrt (2 / (Real.pi * Real.sin θ))
  have hθ (θ : ℝ) (hθS : θ ∈ S) : 0 < θ ∧ θ < Real.pi :=
    ⟨hδ.trans_le hθS.1, lt_of_le_of_lt hθS.2 (by linarith)⟩
  have hamp : ContinuousOn amp S := by
    intro θ hθS
    have hs : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (hθ θ hθS).1 (hθ θ hθS).2).ne'
    exact (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul Real.continuous_sin.continuousAt)
        (mul_ne_zero Real.pi_ne_zero hs))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hamp
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB (Real.pi / 2) ⟨hδπ.le, by linarith⟩)
  obtain ⟨C, hC, A, hA, hStieltjes⟩ := legendrePolynomialP_stieltjes_uniform hδ hδπ 1
  obtain ⟨R, hR, A', hA', hGamma⟩ := hGammaLeading
  refine ⟨C + (B + 1) * R, add_pos hC (mul_pos (by linarith) hR),
    max A A', hA.trans (le_max_left _ _), fun n hn θ hθS => ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
    (hA'.trans ((le_max_right A A').trans hn)))
  have hS := hStieltjes n ((le_max_left A A').trans hn) θ hθS
  norm_num only [Finset.range_one, Finset.sum_singleton, Nat.cast_one] at hS
  have hT : legendreStieltjesTerm n θ 0 =
      ((amp θ * (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 3 / 2)) *
        Real.cos (((n : ℝ) + 1 / 2) * θ - Real.pi / 4) : ℝ) : ℂ) := by
    simp only [legendreStieltjesTerm, pochhammer_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, Nat.cast_zero, mul_one, div_one, add_zero, zero_add]
    dsimp [amp]
    push_cast
    ring_nf
  have hAmp : Real.sqrt (2 / (Real.pi * n * Real.sin θ)) =
      amp θ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (Real.pi * (n : ℝ) * Real.sin θ) =
      (2 / (Real.pi * Real.sin θ)) / n by ring]
    rw [Real.sqrt_div' _ hn0.le, Real.sqrt_eq_rpow (n : ℝ), Real.rpow_neg hn0.le, div_eq_mul_inv]
  let χ : ℝ := ((n : ℝ) + 1 / 2) * θ - Real.pi / 4
  have hdiff : ‖legendreStieltjesTerm n θ 0 -
      ((Real.sqrt (2 / (Real.pi * n * Real.sin θ)) * Real.cos χ : ℝ) : ℂ)‖ ≤
      (B + 1) * R * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hT, hAmp, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have he : amp θ * (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 3 / 2)) *
        Real.cos χ - amp θ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos χ =
        amp θ * (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 3 / 2) -
          (n : ℝ) ^ (-(1 / 2 : ℝ))) * Real.cos χ := by ring
    rw [he, abs_mul, abs_mul]
    calc
      _ ≤ B * (R * (n : ℝ) ^ (-(3 / 2 : ℝ))) * 1 :=
        mul_le_mul (mul_le_mul (hB θ hθS) (hGamma n ((le_max_right A A').trans hn))
          (abs_nonneg _) hB0) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ ≤ (B + 1) * R * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        nlinarith [Real.rpow_pos_of_pos hn0 (-(3 / 2 : ℝ))]
  calc
    _ ≤ ‖legendrePolynomialP n (Real.cos θ) - legendreStieltjesTerm n θ 0‖ +
        ‖legendreStieltjesTerm n θ 0 -
          ((Real.sqrt (2 / (Real.pi * n * Real.sin θ)) * Real.cos χ : ℝ) : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
        (B + 1) * R * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      exact add_le_add hS hdiff
    _ = _ := by ring

end DLMF.Legendre
