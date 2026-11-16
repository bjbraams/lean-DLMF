/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# Gamma characterization by an asymptotic ratio

Andrews, Askey and Roy, *Special Functions*, Theorem 1.9.4, p. 36.
The limit is identified using Mathlib's `Real.GammaSeq_tendsto_Gamma`.
-/

public section

open Filter

namespace DLMF.Gamma.Real

/-- The gamma functional equation and its normalized translation asymptotic characterize
Euler's gamma function without a convexity assumption. Andrews–Askey–Roy,
*Special Functions*, Theorem 1.9.4, p. 36 (synopsis AAR-1.9.3–1.9.4). -/
theorem eq_Gamma_of_tendsto_ratio {f : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < x → 0 < f x) (hone : f 1 = 1)
    (hrec : ∀ x : ℝ, 0 < x → f (x + 1) = x * f x)
    (hratio : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ => f (x + n) / ((n : ℝ) ^ x * f n)) atTop (nhds 1)) :
    ∀ x : ℝ, 0 < x → f x = Real.Gamma x := by
  have hnat (n : ℕ) : f ((n : ℝ) + 1) = n.factorial := by
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [Nat.cast_succ, hrec _ (by positivity), ih, Nat.factorial_succ]
      push_cast
      ring
  have hshift (x : ℝ) (hx : 0 < x) (n : ℕ) :
      f (x + n) = f x * ∏ j ∈ Finset.range n, (x + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hrec _ (by positivity), ih,
        Finset.prod_range_succ]
      ring
  intro x hx
  have hlim := (hratio (x + 1) (by positivity)).mul (Real.GammaSeq_tendsto_Gamma x)
  rw [one_mul] at hlim
  have he : (fun n : ℕ =>
      f (x + 1 + n) / ((n : ℝ) ^ (x + 1) * f n) * Real.GammaSeq x n) =ᶠ[atTop]
        fun _ => f x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hfn : f n ≠ 0 := (hpos n hnpos).ne'
    have hpn : (n : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos hnpos x).ne'
    have hfact : (n : ℝ) * f n = n.factorial := (hrec n hnpos).symm.trans (hnat n)
    have hprod : (∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _hj
      positivity
    have harg : x + 1 + (n : ℝ) = x + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.GammaSeq, harg, hshift x hx (n + 1),
      Real.rpow_add hnpos, Real.rpow_one, ← hfact]
    field_simp [hpn, hfn, hprod]
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he)

end DLMF.Gamma.Real
