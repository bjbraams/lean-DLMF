/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
/-!
# Residue-class splitting of infinite shifted factorials

For a complex base of norm less than one, the infinite shifted factorial splits into
any positive number of residue classes. The argument is unrestricted, so the identity
also includes zero factors. Mathlib's `Nat.divModEquiv` reindexes the convergent product,
and its fiberwise product theorem groups the residue classes.

The main theorem is `DLMF.QSeries.qPochhammerInf_eq_prod_pow_base`.
-/

public section
open Complex Filter Finset
open scoped Topology
namespace DLMF.QSeries
/-- Residue classes split the infinite shifted factorial for every argument, including
zeros of the totalized product. -/
theorem qPochhammerInf_eq_prod_pow_base {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ)
    {N : ℕ} (hN : 0 < N) :
    qPochhammerInf a q = ∏ j : Fin N, qPochhammerInf (a * q ^ (j : ℕ)) (q ^ N) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let e : Fin N × ℕ ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv N).symm
  have he (p : Fin N × ℕ) : e p = p.2 * N + p.1 := rfl
  have hpow : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hN.ne'
  have ht : Multipliable (fun p : Fin N × ℕ => 1 - a * q ^ (e p)) := by
    -- Reindexing by an equivalence preserves convergence even when a factor is zero.
    exact e.multipliable_iff.mpr (multipliable_one_sub_mul_pow (w := a) hq)
  have hf (j : Fin N) : Multipliable
      (fun n : ℕ => 1 - a * q ^ (e (j, n))) := by
    have hh := multipliable_one_sub_mul_pow (w := a * q ^ (j : ℕ)) hpow
    convert hh using 1
    funext n
    rw [he, Nat.mul_comm n N, pow_add, pow_mul]
    ring
  have hi := ht.tprod_prod' hf
  rw [e.tprod_eq (fun n : ℕ => 1 - a * q ^ n)] at hi
  rw [qPochhammerInf, hi]
  rw [tprod_fintype]
  apply prod_congr rfl
  intro j _
  rw [qPochhammerInf]
  apply tprod_congr
  intro n
  rw [he, Nat.mul_comm n N, pow_add, pow_mul]
  ring
end DLMF.QSeries
