/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Asymptotics
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import DLMF.Confluent.Basic.Tricomi
public import Mathlib.RingTheory.Binomial
import DLMF.Confluent.Continuation
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.Recurrence.Contiguous
import DLMFMathlib.Analysis.Asymptotics.Watson
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.Confluent.Asymptotics.LargeArgumentU
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Large-argument expansions of confluent hypergeometric functions (DLMF §13.7, 13.8.1)

Poincaré expansions of Tricomi's `U(a,b,z)` and of the regularized Kummer function `𝐌(a,b,z)`
as `z → ∞`. Following Temme, *Special Functions*, §§7.1–7.2, the expansions are derived from
Watson's lemma (`DLMFMathlib.Analysis.Asymptotics.Watson`) applied to the Laplace and Euler
integrals, and extended to all complex parameters by the contiguous relations. The coefficients
and the expansions of `U` live in `DLMF.Confluent.Asymptotics.LargeArgumentU`.

## Main definitions

* `largeBGenerating`, `largeBCoeff`: the generating function of DLMF 13.8.3, normalized to be
  analytic at `t = 0`, and its Taylor coefficients.

## Main results

* `hasAsymptoticExpansion_regularizedConfluent`: `𝐌(a,b,x) ~ eˣ x^{a-b}/Γ(a) ·
  ∑ (1-a)_s (b-a)_s / s! · x^{-s}` for all complex `a, b`, from the Euler integral and the
  regularized contiguous relations.
* `regularizedHGFun_poincare_real`, `kummerU_poincare`: DLMF 13.7.1 and 13.7.3 in `IsBigO` form.
* `kummerU_poincare_finite`: for real `a > 0`, `b ≤ a + 1` the remainder is bounded by the first
  omitted term (DLMF 13.7.4).
* `kummerU_poincare_remainder`: a remainder with the stated order of decay (DLMF 13.7.4).
* `kummerM_large_b`: the expansion of `M(a,b,z)` in powers of `1/b` (DLMF 13.8.1).
* `abs_binomialRemainder_le`: the binomial remainder is bounded by the first omitted term.

## Implementation notes

Poincaré expansions are stated along the positive real axis unless a sector is specified.
Tricomi remainder statements include an error bound or an asymptotic order, rather than an
arbitrary additive error. The exponentially improved expansion 13.7.10, the remainder-region
results 13.7.5–13.7.9 and 13.7.11–13.7.13, and the uniform turning-point expansions of
§§13.20–13.21 are not formalized here.
-/

public section

open Complex Filter MeasureTheory Asymptotics

open scoped Real Topology Nat

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- Exponential-power scales are ordered by the real part of the power exponent. -/
private theorem isBigO_exp_mul_cpow_at_large_norm {X : Type*} {l : Filter X}
    {z : X → ℂ} (hz : ∀ᶠ x in l, 1 ≤ ‖z x‖) {c d : ℂ} (h : c.re ≤ d.re) :
    (fun x => exp (z x) * z x ^ c) =O[l] (fun x => exp (z x) * z x ^ d) := by
  refine IsBigO.of_bound (Real.exp (Real.pi * |(c - d).im|)) ?_
  filter_upwards [hz] with x hx
  have hx₀ : z x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have h₁ : ‖z x ^ (c - d)‖ ≤ Real.exp (Real.pi * |(c - d).im|) := by
    rw [norm_cpow_of_ne_zero hx₀, div_eq_mul_inv, ← Real.exp_neg]
    have hsmall : ‖z x‖ ^ (c - d).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by simpa only [sub_re, sub_nonpos] using h)
    have harg : -(arg (z x) * (c - d).im) ≤ Real.pi * |(c - d).im| := by
      calc
        _ ≤ |arg (z x) * (c - d).im| := neg_le_abs _
        _ = _ := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact Real.exp_le_exp.2 harg)
  have h₂ : exp (z x) * z x ^ c = (z x) ^ (c - d) * (exp (z x) * z x ^ d) := by
    rw [mul_left_comm (z x ^ (c - d)), ← Complex.cpow_add _ _ hx₀, sub_add_cancel]
  rw [h₂, norm_mul]
  exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

/-- Multiplying a Kummer exponential scale by its argument increases the exponent by one. -/
private theorem mul_exp_mul_cpow_of_ne_zero {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    z * (exp z * z ^ c) = exp z * z ^ (c + 1) := by
  rw [Complex.cpow_add _ _ hz, Complex.cpow_one]
  ring

/-- Multiplication by the argument shifts the power in a Kummer exponential scale. -/
private theorem isBigO_mul_of_isBigO_exp_mul_cpow {X : Type*} {l : Filter X}
    {z : X → ℂ} (hz : ∀ᶠ x in l, 1 ≤ ‖z x‖) {f : X → ℂ} {c : ℂ}
    (h : f =O[l] fun x => exp (z x) * z x ^ c) :
    (fun x => z x * f x) =O[l] fun x => exp (z x) * z x ^ (c + 1) := by
  refine ((isBigO_refl z l).mul h).congr' EventuallyEq.rfl ?_
  filter_upwards [hz] with x hx
  have hx₀ : z x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  exact mul_exp_mul_cpow_of_ne_zero hx₀ c

/-- The downward step in `a`, from the regularized 13.3.4. -/
private theorem hasAsymptoticExpansion_regularizedConfluent_sub_one_of_eventually_one_le_norm
    {X : Type*} {l : Filter X} {z : X → ℂ} {a b : ℂ} (hz : ∀ᶠ x in l, 1 ≤ ‖z x‖)
    (h1 : HasAsymptoticExpansion l
      (fun (n : ℕ) (x : X) => exp (z x) * z x ^ (a - b - n))
      (kummerCoeff a b) (fun x : X => regularizedHGFun {a} {b} (z x)))
    (h2 : HasAsymptoticExpansion l
      (fun (n : ℕ) (x : X) => exp (z x) * z x ^ (a - (b + 1) - n))
      (kummerCoeff a (b + 1)) (fun x : X => regularizedHGFun {a} {b + 1} (z x))) :
    HasAsymptoticExpansion l
      (fun (n : ℕ) (x : X) => exp (z x) * z x ^ (a - 1 - b - n))
      (kummerCoeff (a - 1) b) (fun x : X => regularizedHGFun {a - 1} {b} (z x)) := by
  intro N
  have hA := (h1 (N + 1)).trans (isBigO_exp_mul_cpow_at_large_norm hz
    (c := a - b - ((N + 1 : ℕ) : ℂ)) (d := a - 1 - b - N) (by simp; linarith))
  have hB := (isBigO_mul_of_isBigO_exp_mul_cpow hz (h2 (N + 1))).trans
    (isBigO_exp_mul_cpow_at_large_norm hz (c := a - (b + 1) - ((N + 1 : ℕ) : ℂ) + 1)
      (d := a - 1 - b - N) (by simp; linarith))
  refine (hA.sub hB).congr' ?_ EventuallyEq.rfl
  filter_upwards [hz] with x hx
  have hx₀ : z x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hrel := regularizedConfluent_contiguous_shift_a a b (z x)
  have hmul : ∀ n : ℕ, z x * (exp (z x) * z x ^ (a - (b + 1) - n)) =
      exp (z x) * z x ^ (a - b - n) := fun n => by
    rw [mul_exp_mul_cpow_of_ne_zero hx₀]; ring_nf
  have hsh : ∀ n : ℕ, exp (z x) * z x ^ (a - b - ((n + 1 : ℕ) : ℂ)) =
      exp (z x) * z x ^ (a - 1 - b - n) := fun n => by push_cast; ring_nf
  have hsum : ∑ n ∈ Finset.range N, exp (z x) * z x ^ (a - 1 - b - n) *
      kummerCoeff (a - 1) b n =
      ∑ n ∈ Finset.range (N + 1), exp (z x) * z x ^ (a - b - n) * kummerCoeff a b n -
        z x * ∑ n ∈ Finset.range (N + 1),
          exp (z x) * z x ^ (a - (b + 1) - n) * kummerCoeff a (b + 1) n := by
    simp only [Finset.mul_sum, ← mul_assoc, hmul]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [kummerCoeff_zero, sub_self, add_zero, Nat.cast_zero, sub_zero, ← mul_sub, ← hsh,
      kummerCoeff_sub_one]
  simp only [smul_eq_mul] at hsum ⊢
  rw [hsum]
  linear_combination hrel

/-- The downward step in `b`, from the regularized 13.3.2. -/
private theorem hasAsymptoticExpansion_regularizedConfluent_b_sub_one_of_eventually_one_le_norm
    {X : Type*} {l : Filter X} {z : X → ℂ} {a b : ℂ} (hz : ∀ᶠ x in l, 1 ≤ ‖z x‖)
    (h1 : HasAsymptoticExpansion l
      (fun (n : ℕ) (x : X) => exp (z x) * z x ^ (a - b - n))
      (kummerCoeff a b) (fun x : X => regularizedHGFun {a} {b} (z x)))
    (h2 : HasAsymptoticExpansion l
      (fun (n : ℕ) (x : X) => exp (z x) * z x ^ (a - (b + 1) - n))
      (kummerCoeff a (b + 1)) (fun x : X => regularizedHGFun {a} {b + 1} (z x))) :
    HasAsymptoticExpansion l
      (fun (n : ℕ) (x : X) => exp (z x) * z x ^ (a - (b - 1) - n))
      (kummerCoeff a (b - 1)) (fun x : X => regularizedHGFun {a} {b - 1} (z x)) := by
  intro N
  have hNre : ((N : ℂ) - 1).re ≤ ((N - 1 : ℕ) : ℂ).re := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    have : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ N - 1 + 1)
    linarith
  have hA := (isBigO_mul_of_isBigO_exp_mul_cpow hz (h1 N)).trans
    (isBigO_exp_mul_cpow_at_large_norm hz (c := a - b - N + 1)
      (d := a - (b - 1) - N) (by simp; linarith))
  have hB := ((h1 (N - 1)).trans (isBigO_exp_mul_cpow_at_large_norm hz
    (c := a - b - ((N - 1 : ℕ) : ℂ)) (d := a - (b - 1) - N)
      (by simp at hNre ⊢; linarith))).const_mul_left (b - 1)
  have hC := ((isBigO_mul_of_isBigO_exp_mul_cpow hz (h2 (N - 1))).trans
    (isBigO_exp_mul_cpow_at_large_norm hz (c := a - (b + 1) - ((N - 1 : ℕ) : ℂ) + 1)
      (d := a - (b - 1) - N) (by simp at hNre ⊢; linarith))).const_mul_left (b - a)
  refine ((hA.add hB).sub hC).congr' ?_ EventuallyEq.rfl
  filter_upwards [hz] with x hx
  have hx₀ : z x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hrel := regularizedConfluent_contiguous_b a b (z x)
  have f1 : ∀ n : ℕ, z x * (exp (z x) * z x ^ (a - b - n)) =
      exp (z x) * z x ^ (a - (b - 1) - n) := fun n => by
    rw [mul_exp_mul_cpow_of_ne_zero hx₀]; ring_nf
  have f2 : ∀ n : ℕ, exp (z x) * z x ^ (a - b - n) =
      exp (z x) * z x ^ (a - (b - 1) - ((n + 1 : ℕ) : ℂ)) := fun n => by
    push_cast; ring_nf
  have f3 : ∀ n : ℕ, z x * (exp (z x) * z x ^ (a - (b + 1) - n)) =
      exp (z x) * z x ^ (a - (b - 1) - ((n + 1 : ℕ) : ℂ)) := fun n => by
    rw [mul_exp_mul_cpow_of_ne_zero hx₀]; push_cast; ring_nf
  simp only [smul_eq_mul]
  rcases N with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_tsub]
    linear_combination -hrel
  · have hterm : ∀ m ∈ Finset.range M,
        exp (z x) * z x ^ (a - (b - 1) - ((m + 1 : ℕ) : ℂ)) *
          kummerCoeff a (b - 1) (m + 1) =
        z x * (exp (z x) * z x ^ (a - b - ((m + 1 : ℕ) : ℂ)) *
          kummerCoeff a b (m + 1)) +
        (b - 1) * (exp (z x) * z x ^ (a - b - m) * kummerCoeff a b m) -
        (b - a) * (z x * (exp (z x) * z x ^ (a - (b + 1) - m) *
          kummerCoeff a (b + 1) m)) := by
      intro m _
      have e1 := f1 (m + 1)
      have e2 := f2 m
      have e3 := f3 m
      rw [kummerCoeff_b_sub_one]
      linear_combination (-kummerCoeff a b (m + 1)) * e1 - (b - 1) * kummerCoeff a b m * e2 +
        (b - a) * kummerCoeff a (b + 1) m * e3
    have hsum : ∑ n ∈ Finset.range (M + 1), exp (z x) * z x ^ (a - (b - 1) - n) *
        kummerCoeff a (b - 1) n =
        z x * ∑ n ∈ Finset.range (M + 1), exp (z x) * z x ^ (a - b - n) *
          kummerCoeff a b n +
        (b - 1) * ∑ n ∈ Finset.range M, exp (z x) * z x ^ (a - b - n) *
          kummerCoeff a b n -
        (b - a) * (z x * ∑ n ∈ Finset.range M, exp (z x) * z x ^ (a - (b + 1) - n) *
          kummerCoeff a (b + 1) n) := by
      rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, Finset.mul_sum,
        Finset.sum_range_succ' (fun n => z x * (exp (z x) * z x ^ (a - b - n) *
          kummerCoeff a b n)), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have e0 := f1 0
      simp only [kummerCoeff_zero, Nat.cast_zero] at e0 ⊢
      linear_combination (-(Gamma a)⁻¹) * e0
    simp only [Nat.add_sub_cancel]
    rw [hsum]
    linear_combination -hrel

/-- The two Kummer contiguous relations extend an expansion from the Euler-integral range
to all fixed parameters. The comparison only uses the large norm of the argument. -/
theorem hasAsymptoticExpansion_regularizedConfluent_of_eventually_one_le_norm
    {X : Type*} {l : Filter X} {z : X → ℂ} (hz : ∀ᶠ x in l, 1 ≤ ‖z x‖)
    (hbase : ∀ a b : ℂ, 0 < a.re → 0 < (b - a).re →
      HasAsymptoticExpansion l (fun (n : ℕ) x => exp (z x) * (z x) ^ (a - b - n))
        (kummerCoeff a b) (fun x => regularizedHGFun {a} {b} (z x)))
    (a b : ℂ) :
    HasAsymptoticExpansion l (fun (n : ℕ) x => exp (z x) * (z x) ^ (a - b - n))
      (kummerCoeff a b) (fun x => regularizedHGFun {a} {b} (z x)) := by
  -- first all `b` with `re (b - a)` large, by lowering `a`
  have hQ : ∀ m : ℕ, ∀ a b : ℂ, 0 < (a + m).re → (m : ℝ) < (b - a).re →
      HasAsymptoticExpansion l (fun (n : ℕ) (x : X) => exp (z x) * (z x) ^ (a - b - n))
        (kummerCoeff a b) (fun x : X => regularizedHGFun {a} {b} (z x)) := by
    intro m
    induction m with
    | zero =>
      intro a b ha hba
      exact hbase a b (by simpa using ha) (by simpa using hba)
    | succ m ih =>
      intro a b ha hba
      have ha1 : 0 < (a + 1 + m).re := by simp at ha ⊢; linarith
      have hb1 : (m : ℝ) < (b - (a + 1)).re := by simp at hba ⊢; linarith
      have hb2 : (m : ℝ) < (b + 1 - (a + 1)).re := by simp at hba ⊢; linarith
      have h1 := ih (a + 1) b ha1 hb1
      have h2 := ih (a + 1) (b + 1) ha1 hb2
      have h :=
        hasAsymptoticExpansion_regularizedConfluent_sub_one_of_eventually_one_le_norm hz h1 h2
      simp only [add_sub_cancel_right] at h
      refine h.congr_scale fun n => Eventually.of_forall fun x => ?_
      ring_nf
  obtain ⟨m, hm⟩ := exists_nat_gt (-a.re)
  -- then lower `b`
  have hR : ∀ k : ℕ, ∀ b : ℂ, (m : ℝ) < (b + k - a).re →
      HasAsymptoticExpansion l (fun (n : ℕ) (x : X) => exp (z x) * (z x) ^ (a - b - n))
        (kummerCoeff a b) (fun x : X => regularizedHGFun {a} {b} (z x)) := by
    intro k
    induction k with
    | zero =>
      intro b hb
      exact hQ m a b (by simp; linarith) (by simpa using hb)
    | succ k ih =>
      intro b hb
      have h1 := ih (b + 1) (by simp at hb ⊢; linarith)
      have h2 := ih (b + 1 + 1) (by simp at hb ⊢; linarith)
      have h :=
        hasAsymptoticExpansion_regularizedConfluent_b_sub_one_of_eventually_one_le_norm hz h1 h2
      simp only [add_sub_cancel_right] at h
      exact h
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) - (b - a).re)
  exact hR k b (by simp only [Complex.sub_re] at hk; simp; linarith)

/-- The downward step in `a`, from the regularized 13.3.4. -/
theorem hasAsymptoticExpansion_regularizedConfluent_sub_one {a b : ℂ}
    (h1 : HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - b - n))
      (kummerCoeff a b) (fun x : ℝ => regularizedHGFun {a} {b} (x : ℂ)))
    (h2 : HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - (b + 1) - n))
      (kummerCoeff a (b + 1)) (fun x : ℝ => regularizedHGFun {a} {b + 1} (x : ℂ))) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - 1 - b - n))
      (kummerCoeff (a - 1) b) (fun x : ℝ => regularizedHGFun {a - 1} {b} (x : ℂ)) :=
  hasAsymptoticExpansion_regularizedConfluent_sub_one_of_eventually_one_le_norm
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simpa only [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hx)] using hx)
    h1 h2

/-- The downward step in `b`, from the regularized 13.3.2. -/
theorem hasAsymptoticExpansion_regularizedConfluent_b_sub_one {a b : ℂ}
    (h1 : HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - b - n))
      (kummerCoeff a b) (fun x : ℝ => regularizedHGFun {a} {b} (x : ℂ)))
    (h2 : HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - (b + 1) - n))
      (kummerCoeff a (b + 1)) (fun x : ℝ => regularizedHGFun {a} {b + 1} (x : ℂ))) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - (b - 1) - n))
      (kummerCoeff a (b - 1)) (fun x : ℝ => regularizedHGFun {a} {b - 1} (x : ℂ)) :=
  hasAsymptoticExpansion_regularizedConfluent_b_sub_one_of_eventually_one_le_norm
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simpa only [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hx)] using hx)
    h1 h2

/-- **Expansion of the regularized Kummer function** (DLMF 13.7.1 on the positive axis,
Temme §7.1): `𝐌(a,b,x) ~ eˣ x^{a-b} / Γ(a) · ∑ (1-a)_s (b-a)_s / s! · x^{-s}` as `x → +∞`,
for all complex `a, b`. -/
theorem hasAsymptoticExpansion_regularizedConfluent (a b : ℂ) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) => exp (x : ℂ) * (x : ℂ) ^ (a - b - n))
      (kummerCoeff a b) (fun x : ℝ => regularizedHGFun {a} {b} (x : ℂ)) := by
  apply hasAsymptoticExpansion_regularizedConfluent_of_eventually_one_le_norm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa only [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hx)] using hx
  · intro a b ha hba
    exact hasAsymptoticExpansion_regularizedConfluent_of_re_pos ha hba

/-- The partial sums of the Kummer expansion in the form of DLMF 13.7.1. -/
theorem regularizedConfluent_sum_eq {x : ℝ} (hx : 0 < x) (a b : ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range n, (exp (x : ℂ) * (x : ℂ) ^ (a - b - s)) • kummerCoeff a b s =
      exp (x : ℂ) * (x : ℂ) ^ (a - b) / Gamma a * ∑ s ∈ Finset.range n,
        pochhammer (1 - a) s * pochhammer (b - a) s / s.factorial * (x : ℂ) ^ (-(s : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul, kummerCoeff, show a - b - s = (a - b) + -(s : ℂ) by ring,
    Complex.cpow_add _ _ hx0]
  ring

/-- The remainder of the binomial series `(1+t)^{-r} = ∑ (-1)^k (r)_k / k! t^k` after
`n` terms. -/
@[expose]
def binomialRemainder (r : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ (-r) - ∑ k ∈ Finset.range n, (-1) ^ k * (ascPochhammer ℝ k).eval r / k ! * t ^ k

/-- The Pochhammer recursion `(r)_{n+1} = r (r+1)_n` over the reals. -/
theorem ascPochhammer_eval_succ_left' (r : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval r = r * (ascPochhammer ℝ n).eval (r + 1) := by
  rw [ascPochhammer_succ_left]
  simp [Polynomial.eval_comp]

/-- The binomial remainder satisfies `d/dt R_{n+1}(r; t) = -r R_n(r+1; t)` for `t > -1`. -/
theorem hasDerivAt_binomialRemainder (r : ℝ) (n : ℕ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (binomialRemainder r (n + 1)) (-r * binomialRemainder (r + 1) n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-r)) (-r * (1 + t) ^ (-(r + 1))) t := by
    have := ((hasDerivAt_id t).const_add 1).rpow_const (p := -r) (Or.inl (by
      simp only [id]; linarith))
    simp only [id_eq] at this
    convert this using 1
    ring_nf
  have h2 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range n,
      (-1) ^ (j + 1) * (ascPochhammer ℝ (j + 1)).eval r / (j + 1)! * t ^ (j + 1))
      (∑ j ∈ Finset.range n, (-1) ^ (j + 1) * (ascPochhammer ℝ (j + 1)).eval r / (j + 1)! *
        ((j + 1 : ℕ) * t ^ j)) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (j + 1) t).const_mul _
  have h := h1.sub (h2.add_const 1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp only [binomialRemainder, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ascPochhammer_eval_succ_left', Nat.factorial_succ]
    have hf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · simp only [binomialRemainder, Pi.sub_apply]
    rw [Finset.sum_range_succ']
    simp

/-- The binomial remainder is bounded by the first omitted term, for `r ≥ 0` and `t ≥ 0`. -/
theorem abs_binomialRemainder_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |binomialRemainder r n t| ≤ (ascPochhammer ℝ n).eval r / n ! * t ^ n := by
  induction n generalizing r t with
  | zero =>
    simp only [binomialRemainder, Finset.range_zero, Finset.sum_empty, sub_zero, ascPochhammer_zero,
      Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  | succ n ih =>
    have hB : ∀ s : ℝ, HasDerivAt (fun s => (ascPochhammer ℝ (n + 1)).eval r / (n + 1)! *
        s ^ (n + 1)) ((ascPochhammer ℝ (n + 1)).eval r / (n + 1)! * ((n + 1 : ℕ) * s ^ n)) s :=
      fun s => (hasDerivAt_pow (n + 1) s).const_mul _
    have hcont : ContinuousOn (binomialRemainder r (n + 1)) (Set.Icc 0 t) := fun s hs =>
      (hasDerivAt_binomialRemainder r n (by linarith [hs.1])).continuousAt.continuousWithinAt
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) hcont
      (fun s hs => (hasDerivAt_binomialRemainder r n (by linarith [hs.1])).hasDerivWithinAt)
      (B := fun s => (ascPochhammer ℝ (n + 1)).eval r / (n + 1)! * s ^ (n + 1)) (by
        simp [binomialRemainder, Finset.sum_range_succ']) hB (fun s hs => ?_) (Set.right_mem_Icc.mpr
            ht)
    · simpa [Real.norm_eq_abs] using h
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hr]
      have := ih (r := r + 1) (by linarith) (t := s) hs.1
      rw [ascPochhammer_eval_succ_left', Nat.factorial_succ]
      have hf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      calc r * |binomialRemainder (r + 1) n s|
          ≤ r * ((ascPochhammer ℝ n).eval (r + 1) / n ! * s ^ n) :=
            mul_le_mul_of_nonneg_left this hr
        _ = _ := by push_cast; field_simp

/-- The real Pochhammer symbol `(r)_k`, cast to `ℂ`, is the complex Pochhammer symbol at `r`. -/
theorem ofReal_ascPochhammer_eval (r : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]

/-- The Poincaré expansion of `𝐌(a,b,x)` as `x → +∞` (DLMF 13.7.1): for each `n`,
`𝐌(a,b,x) = (e^x x^{a-b}/Γ(a)) ∑_{s<n} ((1-a)ₛ (b-a)ₛ/s!) x^{-s} + O(e^x x^{a-b-n})`. -/
@[dlmf 13.7.E1]
theorem regularizedHGFun_poincare_real (a b : ℂ) (n : ℕ) :
    Asymptotics.IsBigO atTop
      (fun x : ℝ => regularizedHGFun {a} {b} x -
        exp x * (x : ℂ) ^ (a - b) / Gamma a *
          ∑ s ∈ Finset.range n, pochhammer (1 - a) s * pochhammer (b - a) s / s.factorial *
            (x : ℂ) ^ (-(s : ℂ)))
      (fun x : ℝ => exp x * (x : ℂ) ^ (a - b - n)) := by
  refine (hasAsymptoticExpansion_regularizedConfluent a b n).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [regularizedConfluent_sum_eq hx]

/-- The Poincaré expansion of `U(a,b,x)` as `x → +∞` (DLMF 13.7.3): for each `n`,
`U(a,b,x) = x^{-a} ∑_{s<n} ((a)ₛ (a-b+1)ₛ/s!) (-x)^{-s} + O(x^{-a-n})`. -/
@[dlmf 13.7.E3]
theorem kummerU_poincare (a b : ℂ) (n : ℕ) :
    Asymptotics.IsBigO atTop
      (fun x : ℝ => kummerU a b x -
        (x : ℂ) ^ (-a) * ∑ s ∈ Finset.range n,
          pochhammer a s * pochhammer (a - b + 1) s / s.factorial * (-(x : ℂ)) ^ (-(s : ℂ)))
      (fun x : ℝ => (x : ℂ) ^ (-a - n)) := by
  refine (hasAsymptoticExpansion_kummerU a b n).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [kummerU_sum_eq hx]
  · exact Eventually.of_forall fun x => by ring_nf

/-- For positive real `a` and `b ≤ a + 1`, the positive-ray Tricomi
truncation error is bounded by the magnitude of the first omitted term. -/
@[dlmf 13.7.E4]
theorem kummerU_poincare_finite {a b x : ℝ} (ha : 0 < a) (hb : b ≤ a + 1)
    (hx : 0 < x) (n : ℕ) :
    ‖kummerU a b x -
      (x : ℂ) ^ (-(a : ℂ)) * ∑ s ∈ Finset.range n,
        pochhammer (a : ℂ) s * pochhammer ((a : ℂ) - b + 1) s / s.factorial *
          (-(x : ℂ)) ^ (-(s : ℂ))‖ ≤
      ‖(x : ℂ) ^ (-(a : ℂ) - n) *
        pochhammer (a : ℂ) n * pochhammer ((a : ℂ) - b + 1) n / n.factorial‖ := by
  set r : ℝ := a - b + 1 with hr
  have hr0 : 0 ≤ r := by linarith
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have ha' : ∀ k : ℕ, (a : ℂ) ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hGa : Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero ha'
  have hpr : ∀ k : ℕ, pochhammer ((a : ℂ) - b + 1) k = (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) := by
    intro k
    rw [ofReal_ascPochhammer_eval, hr]
    push_cast
    rfl
  have hpa : ∀ k : ℕ, pochhammer (a : ℂ) k = Gamma ((k : ℂ) + a) / Gamma a := fun k => by
    rw [add_comm]; exact (Gamma_add_nat_div_Gamma_eq (n := k) (a : ℂ) ha').symm
  -- the coefficients of the binomial series of `(1+t)^{-r}`
  set c : ℕ → ℂ := fun k => (((-1) ^ k * (ascPochhammer ℝ k).eval r / k ! : ℝ) : ℂ) with hc
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ ((a : ℂ) - 1) * (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) with hF
  set P : ℝ → ℂ := fun t => ∑ k ∈ Finset.range n, (t : ℂ) ^ ((k : ℂ) + a - 1) • c k with hP
  have hsk : ∀ k : ℕ, 0 < ((k : ℂ) + a).re := fun k => by simp; positivity
  have hFint : IntegrableOn (fun t => Real.exp (-x * t) • F t) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (kummerU_laplace_integrable (b := (b : ℂ)) haC
      (z := (x : ℂ)) (by simpa using hx)) (fun t _ => ?_) measurableSet_Ioi
    simp only [hF, Complex.real_smul, Complex.ofReal_exp]
    push_cast
    ring
  have hPk : ∀ k : ℕ, IntegrableOn (fun t : ℝ => Real.exp (-x * t) • ((t : ℂ) ^ ((k : ℂ) + a - 1)
      • c k)) (Set.Ioi 0) := fun k =>
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_smul_cpow_sub_one (hsk k) hx).smul_const
      (c k)) (fun t _ => by rw [smul_assoc]) measurableSet_Ioi
  have hPint : IntegrableOn (fun t => Real.exp (-x * t) • P t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum (Finset.range n) fun k _ => hPk k)
      (fun t _ => by simp only [hP, Finset.smul_sum]) measurableSet_Ioi
  -- the three integral identities
  have hU : kummerU a b x = 1 / Gamma a * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) • F t := by
    rw [kummerU_laplace haC (by simpa using hx)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hF, Complex.real_smul, Complex.ofReal_exp]
    push_cast
    ring
  have hS : (x : ℂ) ^ (-(a : ℂ)) * ∑ s ∈ Finset.range n,
      pochhammer (a : ℂ) s * pochhammer ((a : ℂ) - b + 1) s / s.factorial *
          (-(x : ℂ)) ^ (-(s : ℂ)) =
      1 / Gamma a * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) • P t := by
    rw [← kummerU_sum_eq hx]
    simp only [hP, Finset.smul_sum]
    rw [integral_finsetSum _ fun k _ => hPk k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [← smul_assoc]
    rw [integral_smul_const, integral_exp_neg_mul_smul_cpow_sub_one (hsk k) hx, tricomiCoeff,
      hpa, hpr, hc]
    simp only [smul_eq_mul]
    push_cast
    field_simp
  have hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (-x * t) • F t - Real.exp (-x * t) • P t =
      Real.exp (-x * t) • ((t : ℂ) ^ ((a : ℂ) - 1) * (binomialRemainder r n t : ℂ)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [← smul_sub]
    congr 1
    have h1 : (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) = (((1 + t) ^ (-r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith [show (0 : ℝ) < t from ht]), hr]
      push_cast
      ring_nf
    simp only [hF, hP, binomialRemainder, h1, hc, smul_eq_mul]
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (k : ℂ) + a - 1 = (k : ℂ) + (a - 1) by ring, Complex.cpow_add _ _ ht0,
      Complex.cpow_natCast]
    ring
  rw [hU, hS, ← mul_sub, ← integral_sub hFint hPint, setIntegral_congr_fun measurableSet_Ioi hdiff]
  -- the bound
  have hGpos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGa' : Gamma (a : ℂ) = (Real.Gamma a : ℂ) := Complex.Gamma_ofReal a
  set K : ℝ := (ascPochhammer ℝ n).eval r / n ! with hK
  have hK0 : 0 ≤ K := div_nonneg (DLMF.Hypergeometric.pochhammer_eval_nonneg hr0 n) (by positivity)
  have hmaj : IntegrableOn (fun t : ℝ => K * (Real.exp (-x * t) * t ^ ((a + n) - 1)))
      (Set.Ioi 0) := (integrableOn_exp_neg_mul_mul_rpow_sub_one (by positivity) hx).const_mul K
  have hInt : ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) •
      ((t : ℂ) ^ ((a : ℂ) - 1) * (binomialRemainder r n t : ℂ))‖ ≤
      K * (Real.Gamma (a + n) * x ^ (-(a + n))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_exp_neg_mul_mul_rpow_sub_one (by positivity) hx, ← integral_const_mul]
    refine setIntegral_mono_on ?_ hmaj measurableSet_Ioi fun t ht => ?_
    · exact (IntegrableOn.congr_fun (hFint.sub hPint) hdiff measurableSet_Ioi).norm
    · have ht : (0 : ℝ) < t := ht
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.abs_exp,
        norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs]
      have hb := abs_binomialRemainder_le hr0 n ht.le
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      rw [show (a + n) - 1 = (a - 1) + n by ring, Real.rpow_add ht, Real.rpow_natCast]
      have he := Real.exp_pos (-x * t)
      have hp := Real.rpow_pos_of_pos ht (a - 1)
      calc Real.exp (-x * t) * (t ^ (a - 1) * |binomialRemainder r n t|)
          ≤ Real.exp (-x * t) * (t ^ (a - 1) * (K * t ^ n)) := by gcongr
        _ = _ := by ring
  rw [norm_mul]
  calc ‖1 / Gamma (a : ℂ)‖ * ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) •
        ((t : ℂ) ^ ((a : ℂ) - 1) * (binomialRemainder r n t : ℂ))‖
      ≤ (Real.Gamma a)⁻¹ * (K * (Real.Gamma (a + n) * x ^ (-(a + n)))) := by
        rw [hGa', one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hGpos]
        exact mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = _ := by
        rw [hpr, hpa, hGa', show ((n : ℂ) + a) = ((n + a : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_ofReal, show -(a : ℂ) - n = ((-(a + n) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hx.le]
        rw [show ((x ^ (-(a + n)) : ℝ) : ℂ) * (((Real.Gamma (n + a)) : ℂ) / (Real.Gamma a : ℂ)) *
          (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) / (n.factorial : ℂ) =
          ((x ^ (-(a + n)) * (Real.Gamma (n + a) / Real.Gamma a) *
            (ascPochhammer ℝ n).eval r / n.factorial : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
            have := DLMF.Hypergeometric.pochhammer_eval_nonneg hr0 n
            have := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) + a by positivity)
            positivity), hK, add_comm (n : ℝ) a]
        field_simp

/-- The remainder form of the Poincaré expansion of `U` on the positive axis (DLMF 13.7.4): for
each `n`, `U(a,b,x) = x^{-a} ∑_{s<n} ((a)ₛ (a-b+1)ₛ/s!) (-x)^{-s} + Rₙ(x)` for `x > 0`, with
`Rₙ(x) = O(x^{-a-n})` as `x → +∞`. The exponentially improved expansion of DLMF 13.7.10 is a
different statement. -/
@[dlmf 13.7.E4]
theorem kummerU_poincare_remainder (a b : ℂ) (n : ℕ) :
    ∃ R : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → kummerU a b x =
        (x : ℂ) ^ (-a) * ∑ s ∈ Finset.range n,
          pochhammer a s * pochhammer (a - b + 1) s / s.factorial * (-(x : ℂ)) ^ (-(s : ℂ)) + R x) ∧
      Asymptotics.IsBigO atTop R (fun x : ℝ => (x : ℂ) ^ (-a - n)) :=
  ⟨_, fun _ _ => (add_sub_cancel _ _).symm, kummerU_poincare a b n⟩

/-- For fixed `a`, `z` and each `n`, `M(a,b,z) = ∑_{s<n} (a)ₛ zˢ/((b)ₛ s!) + O(b^{-n})` as
`b → +∞` through reals (DLMF 13.8.1). -/
@[dlmf 13.8.E1]
theorem kummerM_large_b (a z : ℂ) (n : ℕ) :
    Asymptotics.IsBigO atTop
      (fun b : ℝ => kummerM a b z -
        ∑ s ∈ Finset.range n, pochhammer a s / (pochhammer (b : ℂ) s * s.factorial) * z ^ s)
      (fun b : ℝ => ((b : ℂ)⁻¹) ^ n) := by
  set r := ‖z‖
  set α := ‖a‖
  set A : ℝ := α + n
  let Q : ℕ → ℝ := fun s => (ascPochhammer ℝ s).eval ((n : ℝ) + 1)
  let tt : ℕ → ℝ := fun s => (ascPochhammer ℝ s).eval A * r ^ s / (Q s * s.factorial)
  set K0 : ℝ := (ascPochhammer ℝ n).eval α * r ^ n / n.factorial
  have hQpos (s : ℕ) : 0 < Q s := ascPochhammer_pos s _ (by positivity)
  -- the comparison series is Kummer's series `M(A, n + 1, r)`
  have htt : Summable tt := by
    have hc : ∀ k : ℕ, ((((n : ℝ) + 1 : ℝ)) : ℂ) ≠ -k :=
      Complex.ne_neg_natCast_of_re_pos (by simp; positivity)
    have hs := (hasFPowerSeriesOnBall_kummerM (a := ((A : ℝ) : ℂ)) hc).hasSum_mul_pow
      (z := ((r : ℝ) : ℂ)) (by simp)
    have ht : ∀ s : ℕ, kummerMCoeff ((A : ℝ) : ℂ) (((n : ℝ) + 1 : ℝ) : ℂ) s *
        ((r : ℝ) : ℂ) ^ s = (tt s : ℂ) := by
      intro s
      simp only [tt, Q, kummerMCoeff]
      rw [pochhammer_ofReal, pochhammer_ofReal]
      push_cast
      ring
    simp only [ht] at hs
    exact (by simpa using Complex.hasSum_re hs : HasSum tt _).summable
  have hfac (s : ℕ) : ((s + n).factorial : ℝ) = n.factorial * Q s := by
    have h := Nat.factorial_mul_ascFactorial n s
    have hQ : Q s = ((n + 1).ascFactorial s : ℝ) := by
      simp only [Q]
      rw [← ascPochhammer_nat_eq_natCast_ascFactorial ℝ (n + 1) s]
      push_cast
      rfl
    rw [hQ, add_comm s n, ← h]
    push_cast
    rfl
  have hsplit (x : ℝ) (s : ℕ) : (ascPochhammer ℝ (s + n)).eval x =
      (ascPochhammer ℝ n).eval x * (ascPochhammer ℝ s).eval (x + n) := by
    rw [add_comm s n, ← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  refine Asymptotics.IsBigO.of_bound (K0 * ∑' s, tt s) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  have hb0 : 0 < b := by linarith
  have hbc : ∀ k : ℕ, ((b : ℝ) : ℂ) ≠ -k := Complex.ne_neg_natCast_of_re_pos (by simpa using hb0)
  have hS := (hasFPowerSeriesOnBall_kummerM (a := a) hbc).hasSum_mul_pow (z := z) (by simp)
  have hT := (hasSum_nat_add_iff' n).mpr hS
  have hpow : ‖((b : ℂ)⁻¹) ^ n‖ = (b ^ n)⁻¹ := by
    rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hb0.le, inv_pow]
  have hbn : 0 < b ^ n := pow_pos hb0 n
  have hterm (s : ℕ) : ‖kummerMCoeff a b (s + n) * z ^ (s + n)‖ ≤
      (b ^ n)⁻¹ * (K0 * tt s) := by
    have hnum : ‖pochhammer a (s + n)‖ ≤
        (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ s).eval A := by
      rw [← hsplit]; exact norm_pochhammer_le a (s + n)
    have hden : b ^ n * Q s ≤ ‖pochhammer ((b : ℝ) : ℂ) (s + n)‖ := by
      rw [pochhammer_ofReal, norm_real, hsplit,
        Real.norm_of_nonneg (mul_nonneg (pochhammer_eval_nonneg hb0.le n)
          (pochhammer_eval_nonneg (by positivity) s))]
      have h1 : ∀ m : ℕ, b ^ m ≤ (ascPochhammer ℝ m).eval b := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ascPochhammer_succ_eval]
          exact mul_le_mul ih (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
            hb0.le (pochhammer_eval_nonneg hb0.le m)
      have h2 : Q s ≤ (ascPochhammer ℝ s).eval (b + n) :=
        pochhammer_eval_mono (by positivity) (by linarith) s
      exact mul_le_mul (h1 n) h2 (hQpos s).le (pochhammer_eval_nonneg hb0.le n)
    have hQF : (s.factorial : ℝ) ≤ Q s := by
      rw [← ascPochhammer_eval_one]
      exact pochhammer_eval_mono zero_le_one (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) s
    have hF : (0 : ℝ) < s.factorial := by positivity
    have hN : (0 : ℝ) < n.factorial := by positivity
    have hP1 : 0 ≤ (ascPochhammer ℝ n).eval α := pochhammer_eval_nonneg (norm_nonneg a) n
    have hP2 : 0 ≤ (ascPochhammer ℝ s).eval A := pochhammer_eval_nonneg (by positivity) s
    rw [kummerMCoeff, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, hfac]
    calc ‖pochhammer a (s + n)‖ /
           (‖pochhammer ((b : ℝ) : ℂ) (s + n)‖ * (n.factorial * Q s)) * r ^ (s + n)
        ≤ (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ s).eval A /
            (b ^ n * Q s * (n.factorial * s.factorial)) * r ^ (s + n) := by
          have hden' : b ^ n * Q s * (n.factorial * s.factorial) ≤
              ‖pochhammer ((b : ℝ) : ℂ) (s + n)‖ * (n.factorial * Q s) :=
            mul_le_mul hden (mul_le_mul_of_nonneg_left hQF hN.le) (by positivity)
              (norm_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div₀ (mul_nonneg hP1 hP2) hnum
            (mul_pos (mul_pos hbn (hQpos s)) (mul_pos hN hF)) hden'
      _ = (b ^ n)⁻¹ * (K0 * tt s) := by
          simp only [K0, tt, pow_add]
          field_simp
  have hle := tsum_of_norm_bounded ((htt.hasSum.mul_left K0).mul_left (b ^ n)⁻¹) hterm
  rw [hT.tsum_eq] at hle
  rw [hpow, mul_comm]
  exact hle

/-- Analytic normalization of the generating function in 13.8.3.
The quotient `(exp t - 1)/t` has its analytic value one at zero. -/
@[expose,
  dlmf 13.8.E3]
def largeBGenerating (a z t : ℂ) : ℂ :=
  DLMF.Hypergeometric.expSubOneDiv t ^ (a - 1) * exp (t + z * (1 - exp (-t)))

/-- The `s`-th Taylor coefficient at `0` of `largeBGenerating a z`. -/
@[expose,
  dlmf 13.8.E3]
def largeBCoeff (a z : ℂ) (s : ℕ) : ℂ :=
  iteratedDeriv s (largeBGenerating a z) 0 / s.factorial

/-- The zeroth large-`b` coefficient is `1`. -/
@[simp]
theorem largeBCoeff_zero (a z : ℂ) : largeBCoeff a z 0 = 1 := by
  simp [largeBCoeff, largeBGenerating, DLMF.Hypergeometric.expSubOneDiv]

end DLMF.Confluent
end
end
