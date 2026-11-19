/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.RankOneForcing
import Mathlib.Data.Fin.Rev

/-!
# Uniqueness of normalized homogeneous rank-one formal solutions

Olver, *Asymptotics and Special Functions*, Chapter 7, §§1–2,
pp. 229–232, synopsis O-7.01. The conjugated exponential-power operator
is evaluated by actual finite Laurent coefficient arithmetic. No value is
assigned to a divergent infinite numerical series.
-/

public noncomputable section

namespace DLMF.AsymptoticApproximations.RankOne

open RankOneForcing

/-- The conjugated exponential-power operator has the exact recursive coefficient form. -/
theorem operatorCoefficient_add_two (pc qc : ℕ → ℂ) (lam : ℂ)
    (hroot : lam ^ 2 + pc 0 * lam + qc 0 = 0) (hdistinct : pc 0 + 2 * lam ≠ 0)
    (a : ℕ → ℂ) (n : ℕ) :
    let P := fun n => pc n + if n = 0 then 2 * lam else 0
    let Q := fun n => qc n + lam * pc n + if n = 0 then lam ^ 2 else 0
    let μ := rankOneExponent pc qc lam
    operatorCoefficient P Q μ a (n + 2) =
      -((pc 0 + 2 * lam) * (n + 1)) * a (n + 1) +
        (((n + 1 : ℂ) - μ) * ((n : ℂ) - μ) * a n +
          ∑ r : Fin (n + 1), (lam * pc (r + 2) + qc (r + 2) -
            ((n : ℂ) - r - μ) * pc (r + 1)) * a (n - r)) := by
  intro P Q μ
  have hQ0 : Q 0 = 0 := by dsimp only [Q]; simp only [ite_true]; linear_combination hroot
  have hQ1 : Q 1 + μ * P 0 = 0 := by
    dsimp only [P, Q, μ, rankOneExponent]
    simp only [show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true, add_zero]
    rw [div_mul_cancel₀ _ hdistinct]
    ring
  rw [RankOneForcing.operatorCoefficient_add_two hQ0 hQ1]
  have hsum : (∑ s : Fin (n + 1),
      (Q (n + 2 - s) + (μ - (s : ℂ)) * P (n + 1 - s)) * a s) =
      ∑ r : Fin (n + 1), (lam * pc (r + 2) + qc (r + 2) -
        ((n : ℂ) - r - μ) * pc (r + 1)) * a (n - r) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro r _
    have hr : (r : ℕ) ≤ n := Nat.le_of_lt_succ r.isLt
    have hrev : ((Fin.revPerm r : Fin (n + 1)) : ℕ) = n - r := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev]
    dsimp only [P, Q]
    rw [show n + 2 - (n - r) = r + 2 by omega,
      show n + 1 - (n - r) = r + 1 by omega,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [Nat.cast_sub hr]
    ring
  rw [hsum]
  dsimp only [P]
  simp only [ite_true]
  ring

/-- The canonical recursive coefficients are precisely the unique formal solution with
constant coefficient one of the exponential-power-conjugated differential operator.
Olver, Chapter 7, §§1–2, synopsis O-7.01. -/
theorem rankOneCoeff_formal_operator_eq_and_unique (pc qc : ℕ → ℂ) (lam : ℂ)
    (hroot : lam ^ 2 + pc 0 * lam + qc 0 = 0) (hdistinct : pc 0 + 2 * lam ≠ 0) :
    let P := fun n => pc n + if n = 0 then 2 * lam else 0
    let Q := fun n => qc n + lam * pc n + if n = 0 then lam ^ 2 else 0
    let μ := rankOneExponent pc qc lam
    (∀ n, RankOneForcing.operatorCoefficient P Q μ (rankOneCoeff pc qc lam) n = 0) ∧
      (∀ a : ℕ → ℂ, a 0 = 1 →
        (∀ n, RankOneForcing.operatorCoefficient P Q μ a n = 0) → a = rankOneCoeff pc qc lam) := by
  intro P Q μ
  let T (a : ℕ → ℂ) (n : ℕ) : ℂ :=
    ((n + 1 : ℂ) - μ) * ((n : ℂ) - μ) * a n +
      ∑ r : Fin (n + 1), (lam * pc (r + 2) + qc (r + 2) -
        ((n : ℂ) - r - μ) * pc (r + 1)) * a (n - r)
  have hnz (n : ℕ) : (pc 0 + 2 * lam) * (n + 1 : ℂ) ≠ 0 :=
    mul_ne_zero hdistinct (by exact_mod_cast Nat.succ_ne_zero n)
  have hQ0 : Q 0 = 0 := by dsimp only [Q]; simp only [ite_true]; linear_combination hroot
  have hQ1 : Q 1 + μ * P 0 = 0 := by
    dsimp only [P, Q, μ, rankOneExponent]
    simp only [show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true, add_zero]
    rw [div_mul_cancel₀ _ hdistinct]
    ring
  have hop (a : ℕ → ℂ) (n : ℕ) : operatorCoefficient P Q μ a (n + 2) =
      -((pc 0 + 2 * lam) * (n + 1)) * a (n + 1) + T a n :=
    operatorCoefficient_add_two pc qc lam hroot hdistinct a n
  have hcanonical (n : ℕ) :
      (pc 0 + 2 * lam) * (n + 1) * rankOneCoeff pc qc lam (n + 1) =
        T (rankOneCoeff pc qc lam) n := by
    rw [show rankOneCoeff pc qc lam (n + 1) =
      T (rankOneCoeff pc qc lam) n / ((pc 0 + 2 * lam) * (n + 1)) by
        rw [rankOneCoeff]]
    field_simp [hnz n]
  have heq (n : ℕ) : operatorCoefficient P Q μ (rankOneCoeff pc qc lam) n = 0 := by
    rcases n with _ | _ | n
    · simp [operatorCoefficient, hQ0]
    · simp only [operatorCoefficient, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        Fin.sum_univ_zero]
      norm_num
      linear_combination hQ1 * rankOneCoeff pc qc lam 0 +
        hQ0 * rankOneCoeff pc qc lam 1
    · rw [hop]
      linear_combination -hcanonical n
  refine ⟨heq, fun a ha₀ ha => ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [rankOneCoeff] using ha₀
    | succ n =>
      have he := ha (n + 2)
      have hr := heq (n + 2)
      rw [hop] at he hr
      have hT : T a n = T (rankOneCoeff pc qc lam) n := by
        dsimp only [T]
        rw [ih n (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        rw [ih (n - r) (by omega)]
      rw [hT] at he
      apply mul_left_cancel₀ (hnz n)
      linear_combination hr - he

end DLMF.AsymptoticApproximations.RankOne
