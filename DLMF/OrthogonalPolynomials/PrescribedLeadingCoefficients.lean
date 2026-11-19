/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.MeasureConstruction
import DLMF.OrthogonalPolynomials.Basic.Normalization
import Mathlib.Tactic

/-!
# Orthogonal polynomials with prescribed leading coefficients

Olver, *Asymptotics and Special Functions*, Chapter 2, Theorem 6.1, p. 46,
synopsis O-2.12. Finite moments and infinite essential support are the intrinsic
measure hypotheses, including positive weights on nonempty intervals.
-/

public noncomputable section

open MeasureTheory Polynomial

namespace DLMF.OrthogonalPolynomials

/-- Prescribing every nonzero leading coefficient determines a unique orthogonal family.
Olver, Chapter 2, Theorem 6.1, synopsis O-2.12; Andrews–Askey–Roy, §5.2,
synopsis AAR-5.2.2–5.2.6. -/
theorem existsUnique_orthogonal_polynomials_leadingCoeff (μ : Measure ℝ)
    (hmoments : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hinfinite : ∀ s : Finset ℝ, μ (s : Set ℝ)ᶜ ≠ 0)
    (κ : ℕ → ℝ) (hκ : ∀ n, κ n ≠ 0) :
    ∃! p : ℕ → ℝ[X], IsOrthogonalPolynomials μ p ∧ ∀ n, (p n).leadingCoeff = κ n := by
  obtain ⟨r, hr, _, hlead⟩ := exists_orthonormal_polynomials μ hmoments hinfinite
  let c (n : ℕ) := κ n / (r n).leadingCoeff
  let p (n : ℕ) := c n • r n
  have hc (n : ℕ) : c n ≠ 0 := div_ne_zero (hκ n) (hlead n).ne'
  have hp : IsOrthogonalPolynomials μ p := hr.smul hc
  have hpκ (n : ℕ) : (p n).leadingCoeff = κ n := by
    dsimp only [p]
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]
    dsimp only [c]
    field_simp [(hlead n).ne']
  refine ⟨p, ⟨hp, hpκ⟩, ?_⟩
  intro q hq
  exact (hp.eq_of_leadingCoeff_eq hq.1 (fun n => (hpκ n).trans (hq.2 n).symm)).symm

end DLMF.OrthogonalPolynomials
