/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.LogExp
public import DLMF.IncompleteGamma.SpecialValues
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential tails and stability of subtraction recurrences

Temme, *Special Functions* (1996), §13.1, pp. 334–335. The exact tails
and finite backward sums make absolute and relative errors explicit.
The convergence proofs reuse Mathlib's `Real.summable_pow_div_factorial` and
`NormedSpace.expSeries_div_hasSum_exp`; the Gamma interpretation uses the existing
finite-sum formula for `DLMF.Confluent.regularizedGamma`.
-/

public noncomputable section
open Filter Finset
open scoped Topology
namespace DLMF.Elementary.Real

/-- The exponential series tail after degree `n`, for a real argument.
Temme §13.1, synopsis TEM-13-01. -/
@[expose]
def exponentialTail (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ (n + k + 1) / (n + k + 1).factorial

/-- The defining absolutely convergent exponential tail, Temme §13.1,
synopsis TEM-13-01. -/
theorem exponentialTail_def (n : ℕ) (x : ℝ) :
    exponentialTail n x = ∑' k : ℕ, x ^ (n + k + 1) / (n + k + 1).factorial := rfl

/-- Exponential tails are summable at every real argument, Temme §13.1,
synopsis TEM-13-01. -/
theorem summable_exponentialTail (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => x ^ (n + k + 1) / (n + k + 1).factorial) := by
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (summable_nat_add_iff (n + 1)).mpr (_root_.Real.summable_pow_div_factorial x)

/-- The tail and finite partial sum partition the exponential, Temme §13.1,
synopsis TEM-13-01. -/
theorem exponentialTail_add_partialSum (n : ℕ) (x : ℝ) :
    exponentialTail n x + ∑ k ∈ range (n + 1), x ^ k / k.factorial = _root_.Real.exp x := by
  have hs : HasSum (fun k : ℕ => x ^ k / k.factorial) (_root_.Real.exp x) := by
    rw [_root_.Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  simpa only [exponentialTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, add_comm] using
    ((_root_.Real.summable_pow_div_factorial x).sum_add_tsum_nat_add (n + 1)).trans hs.tsum_eq

/-- Subtraction propagates the exponential tail, Temme §13.1, synopsis TEM-13-01. -/
theorem exponentialTail_succ (n : ℕ) (x : ℝ) :
    exponentialTail (n + 1) x = exponentialTail n x - x ^ (n + 1) / (n + 1).factorial := by
  have h₁ := exponentialTail_add_partialSum n x
  have h₂ := exponentialTail_add_partialSum (n + 1) x
  rw [sum_range_succ] at h₂
  linarith

/-- The homogeneous second-order stability model, Temme §13.1, synopsis TEM-13-01. -/
theorem exponentialTail_recurrence (n : ℕ) (x : ℝ) :
    (n + 2) * exponentialTail (n + 2) x - (x + n + 2) * exponentialTail (n + 1) x +
      x * exponentialTail n x = 0 := by
  have ht : (n + 2 : ℝ) * (x ^ (n + 2) / (n + 2).factorial) =
      x * (x ^ (n + 1) / (n + 1).factorial) := by
    rw [show n + 2 = (n + 1) + 1 by rfl, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  rw [exponentialTail_succ (n + 1), exponentialTail_succ n]
  linear_combination -ht

/-- Exponential tails decay to zero, Temme §13.1, synopsis TEM-13-01. -/
theorem tendsto_exponentialTail (x : ℝ) :
    Tendsto (fun n => exponentialTail n x) atTop (𝓝 0) := by
  simpa only [exponentialTail, Function.comp_def, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using
    (_root_.tendsto_sum_nat_add (fun k : ℕ => x ^ k / k.factorial)).comp
      (tendsto_add_atTop_nat 1)

/-- The incomplete-gamma interpretation of the stability model, Temme §13.1,
synopsis TEM-13-01. -/
theorem exponentialTail_eq_regularizedGamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (exponentialTail n x : ℂ) = Complex.exp x * DLMF.Confluent.regularizedGamma (n + 1) x := by
  rw [DLMF.Confluent.regularizedGamma_nat_succ_expPartialSum n
    (Complex.ofReal_ne_zero.mpr hx.ne')]
  have h := exponentialTail_add_partialSum n x
  have hc : (exponentialTail n x : ℂ) + DLMF.Elementary.expPartialSum n x = Complex.exp x := by
    rw [DLMF.Elementary.expPartialSum]
    exact_mod_cast h
  have he : Complex.exp (x : ℂ) * Complex.exp (-(x : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination hc + DLMF.Elementary.expPartialSum n x * he

/-- An initial error in subtraction remains constant in absolute size,
Temme §13.1, synopsis TEM-13-01. -/
theorem sub_exponentialTail_eq_initial_error {x ε : ℝ} (y : ℕ → ℝ)
    (hzero : y 0 = exponentialTail 0 x + ε)
    (hstep : ∀ n, y (n + 1) = y n - x ^ (n + 1) / (n + 1).factorial) :
    ∀ n, y n - exponentialTail n x = ε := by
  intro n
  induction n with
  | zero => rw [hzero]; ring
  | succ n ih => rw [hstep, exponentialTail_succ]; linarith

/-- A fixed nonzero absolute contamination has unbounded relative error,
Temme §13.1, synopsis TEM-13-01. -/
theorem tendsto_abs_error_div_exponentialTail {x ε : ℝ} (hx : 0 < x) (hε : ε ≠ 0) :
    Tendsto (fun n => |ε| / exponentialTail n x) atTop atTop := by
  have hpos : ∀ n, 0 < exponentialTail n x := by
    intro n
    exact (summable_exponentialTail n x).tsum_pos (fun k => by positivity) 0 (by positivity)
  have hz : Tendsto (fun n => exponentialTail n x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exponentialTail x,
      Eventually.of_forall fun n => hpos n⟩
  simpa only [div_eq_mul_inv, Function.comp_def] using
    (tendsto_inv_nhdsGT_zero.comp hz).const_mul_atTop (abs_pos.mpr hε)

/-- A zero terminal value propagated backwards has exactly the omitted tail as error,
Temme §13.1, synopsis TEM-13-01. -/
theorem exponentialTail_sub_backward_sum {n M : ℕ} (h : n ≤ M) (x : ℝ) :
    exponentialTail n x - ∑ k ∈ Icc (n + 1) M, x ^ k / k.factorial =
      exponentialTail M x := by
  induction M with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    simp
  | succ M ih =>
    by_cases hn : n ≤ M
    · rw [sum_Icc_succ_top (by omega), sub_add_eq_sub_sub, ih hn]
      exact (exponentialTail_succ M x).symm
    · have heq : n = M + 1 := by omega
      subst n
      simp

end DLMF.Elementary.Real
