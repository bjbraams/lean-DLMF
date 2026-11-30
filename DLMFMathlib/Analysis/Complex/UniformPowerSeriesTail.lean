/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Uniform power-series tails inside the radius of convergence

Olver, *Asymptotics and Special Functions*, Chapter 1, Theorem 3.1, p. 7. If `∑ zⁿ aₙ`
converges for `‖z‖ < r` and `0 ≤ ρ < σ < r`, then `‖aₙ‖ ≤ M / σⁿ`, and every tail is bounded
on the closed disc `‖z‖ ≤ ρ` by an explicit geometric remainder.

## Main results

* `Complex.exists_coeff_bound_and_norm_tsum_tail_le`.
-/

public section

namespace Complex

/-- An intermediate-radius coefficient bound `‖aₙ‖ ≤ M / σⁿ` controls every tail uniformly on
the smaller disc: `‖∑_{n ≥ N} zⁿ aₙ‖ ≤ M / (σ^N (1 - ρ/σ)) ‖z‖^N` for `‖z‖ ≤ ρ`.
Olver, Chapter 1, Theorem 3.1, p. 7. Banach-valued coefficients are allowed and the smaller
radius may be zero. -/
theorem exists_coeff_bound_and_norm_tsum_tail_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : ℕ → E) {r ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσr : σ < r)
    (hs : ∀ z : ℂ, ‖z‖ < r → Summable (fun n : ℕ => z ^ n • a n)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n : ℕ, ‖a n‖ ≤ M / σ ^ n) ∧
      ∀ N : ℕ, ∀ z : ℂ, ‖z‖ ≤ ρ →
        Summable (fun n : ℕ => z ^ (n + N) • a (n + N)) ∧
          ‖∑' n : ℕ, z ^ (n + N) • a (n + N)‖ ≤
            M / (σ ^ N * (1 - ρ / σ)) * ‖z‖ ^ N := by
  have hσ : 0 < σ := hρ.trans_lt hρσ
  have hsσ := hs σ (by rw [norm_real, Real.norm_of_nonneg hσ.le]; exact hσr)
  obtain ⟨M, hM⟩ := hsσ.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  have hbound (n : ℕ) : ‖a n‖ ≤ M / σ ^ n := by
    have h : ‖(σ : ℂ) ^ n • a n‖ ≤ M := hM ⟨n, rfl⟩
    rw [norm_smul, norm_pow, norm_real, Real.norm_of_nonneg hσ.le] at h
    rw [le_div_iff₀ (pow_pos hσ n), mul_comm]
    exact h
  refine ⟨M, hM0, hbound, fun N z hz => ?_⟩
  set q := ρ / σ
  have hq0 : 0 ≤ q := div_nonneg hρ hσ.le
  have hq1 : q < 1 := (div_lt_one hσ).mpr hρσ
  have hterm (n : ℕ) : ‖z ^ (n + N) • a (n + N)‖ ≤ M / σ ^ N * ‖z‖ ^ N * q ^ n := by
    rw [norm_smul, norm_pow, pow_add]
    calc ‖z‖ ^ n * ‖z‖ ^ N * ‖a (n + N)‖ ≤ ρ ^ n * ‖z‖ ^ N * (M / σ ^ (n + N)) := by
          gcongr
          exact hbound _
      _ = M / σ ^ N * ‖z‖ ^ N * q ^ n := by
          rw [div_pow, pow_add]; field_simp
  have hgeom : Summable fun n : ℕ => M / σ ^ N * ‖z‖ ^ N * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum : Summable fun n : ℕ => z ^ (n + N) • a (n + N) :=
    Summable.of_norm_bounded hgeom hterm
  refine ⟨hsum, ?_⟩
  calc ‖∑' n : ℕ, z ^ (n + N) • a (n + N)‖
      ≤ ∑' n : ℕ, M / σ ^ N * ‖z‖ ^ N * q ^ n := tsum_of_norm_bounded hgeom.hasSum hterm
    _ = M / (σ ^ N * (1 - q)) * ‖z‖ ^ N := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        have : 0 < 1 - q := by linarith
        field_simp

end Complex
