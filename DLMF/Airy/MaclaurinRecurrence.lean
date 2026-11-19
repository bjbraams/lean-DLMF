/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Three-step Maclaurin recurrence for the Airy function

Olver, *Asymptotics and Special Functions*, Chapter 2, §8, pp. 53–55,
synopsis O-2.19. Taylor coefficients use the actual derivatives of the canonical function.
-/

public noncomputable section

namespace DLMF.Airy

/-- The Airy equation gives the three-step Taylor recurrence, including the vanishing quadratic
coefficient. Olver, Chapter 2, §8, synopsis O-2.19. -/
theorem airyAi_maclaurin_coefficient_recurrence :
    let c : ℕ → ℂ := fun n => iteratedDeriv n airyAi 0 / (n.factorial : ℂ)
    c 2 = 0 ∧ ∀ n : ℕ, (n + 3 : ℂ) * (n + 2) * c (n + 3) = c n := by
  have hode : deriv (deriv airyAi) = fun z => z * airyAi z := by
    rw [deriv_airyAi]
    exact funext fun z => (hasDerivAt_airyAiDeriv z).deriv
  have hrec (n : ℕ) : iteratedDeriv (n + 3) airyAi 0 =
      (n + 1 : ℂ) * iteratedDeriv n airyAi 0 := by
    rw [show n + 3 = (n + 1) + 1 + 1 by omega, iteratedDeriv_succ',
      iteratedDeriv_succ', hode]
    have hprod := iteratedDeriv_fun_mul (n := n + 1) (x := (0 : ℂ))
      (f := fun z : ℂ => z) (g := airyAi) contDiffAt_id
      (differentiable_airyAi.analyticAt 0).contDiffAt
    have hmem : 1 < n + 1 + 1 := by omega
    simpa [iteratedDeriv_fun_id_zero, hmem] using hprod
  dsimp only
  constructor
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero, hode]
    simp only [zero_mul, zero_div]
  · intro n
    rw [hrec, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [show (n : ℂ) + 2 + 1 = n + 3 by ring,
      show (n : ℂ) + 1 + 1 = n + 2 by ring]
    have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have hn3 : (n + 3 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
    have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp

end DLMF.Airy
