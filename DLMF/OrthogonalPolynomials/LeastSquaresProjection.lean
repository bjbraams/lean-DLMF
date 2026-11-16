/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels

/-!
# Weighted least-squares projection onto polynomial spaces

Olver, *Asymptotics and Special Functions*, Chapter 2, Exercise 6.3, p. 48,
synopsis O-2.14; Andrews, Askey and Roy, *Special Functions*, §5.7.
The exact Pythagorean identity also characterizes equality and uniqueness. Finite
orthogonal expansions and Mathlib's `L²` Hölder inequality identify the residual as
orthogonal to the polynomial subspace; positive squared norms give uniqueness.
-/

public noncomputable section

open MeasureTheory Polynomial Finset

namespace DLMF.OrthogonalPolynomials

/-- Orthogonal Fourier coefficients give the unique best polynomial approximation in weighted
`L²`. The displayed error identity implies minimality and characterizes every equality case.
Olver, Chapter 2, Exercise 6.3, synopsis O-2.14; Andrews–Askey–Roy, §5.7,
synopsis AAR-5.7.1–5.7.4. -/
theorem polynomial_projection_leastSquares {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsOrthogonalPolynomials μ p) {f : ℝ → ℝ} (hf : MemLp f 2 μ) (N : ℕ) :
    let P : ℝ[X] := ∑ j ∈ range (N + 1),
      C ((∫ x, f x * (p j).eval x ∂μ) / squaredNorm μ p j) * p j
    P.degree ≤ N ∧ ∀ Q : ℝ[X], Q.degree ≤ N →
      (∫ x, (f x - Q.eval x) ^ 2 ∂μ) = (∫ x, (f x - P.eval x) ^ 2 ∂μ) +
        (∫ x, (P.eval x - Q.eval x) ^ 2 ∂μ) ∧
      (∫ x, (f x - P.eval x) ^ 2 ∂μ) ≤ (∫ x, (f x - Q.eval x) ^ 2 ∂μ) ∧
      ((∫ x, (f x - P.eval x) ^ 2 ∂μ) = (∫ x, (f x - Q.eval x) ^ 2 ∂μ) ↔ Q = P) := by
  let c (j : ℕ) := (∫ x, f x * (p j).eval x ∂μ) / squaredNorm μ p j
  let P : ℝ[X] := ∑ j ∈ range (N + 1), C (c j) * p j
  have hnat : P.natDegree ≤ N := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    rw [hp.1]
    exact Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hdegree : P.degree ≤ N := degree_le_natDegree.trans (by exact_mod_cast hnat)
  have hP (x : ℝ) : P.eval x = ∑ j ∈ range (N + 1), c j * (p j).eval x := by
    simp only [P, eval_finsetSum, eval_mul, eval_C]
  have hzero (j : ℕ) (hj : j ≤ N) :
      (∫ x, (f x - P.eval x) * (p j).eval x ∂μ) = 0 := by
    have he : (∫ x, P.eval x * (p j).eval x ∂μ) = c j * squaredNorm μ p j := by
      simp_rw [hP, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum (range (N + 1))
        (fun k _ => (hp.integrable_mul (p k) (p j)).const_mul _)]
      simp only [integral_const_mul, integral_product hp, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' (range (N + 1)) j, ite_eq_left (mem_range.mpr (by omega))]
    simp_rw [sub_mul]
    have hi : Integrable (fun x => f x * (p j).eval x) μ :=
      hf.integrable_mul (hp.memLp_eval (p j))
    rw [integral_sub hi (hp.integrable_mul P (p j)), he]
    dsimp only [c]
    have hn : squaredNorm μ p j ≠ 0 := (hp.2.2.1 j).ne'
    rw [div_mul_cancel₀ _ hn, sub_self]
  have horth (q : ℝ[X]) (hq : q.degree ≤ N) :
      (∫ x, (f x - P.eval x) * q.eval x ∂μ) = 0 := by
    have hd : q.degree < (N + 1 : ℕ) := hq.trans_lt (by exact_mod_cast Nat.lt_succ_self N)
    have hqeval (x : ℝ) : q.eval x =
        ∑ j ∈ range (N + 1), hp.basis.repr q j * (p j).eval x := by
      have he := congrArg (fun r : ℝ[X] => r.eval x) (hp.expansion (N := N + 1) hd)
      simpa only [eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C] using he
    simp_rw [hqeval, Finset.mul_sum]
    have ht (x : ℝ) (j : ℕ) : (f x - P.eval x) * (hp.basis.repr q j * (p j).eval x) =
        hp.basis.repr q j * ((f x - P.eval x) * (p j).eval x) := by ring
    simp_rw [ht]
    have hcross (j : ℕ) : Integrable (fun x => (f x - P.eval x) * (p j).eval x) μ := by
      simpa only [Pi.mul_def, Pi.sub_def] using
        (hf.sub (hp.memLp_eval P)).integrable_mul (hp.memLp_eval (p j))
    rw [integral_finsetSum (range (N + 1)) (fun j _ => (hcross j).const_mul _)]
    simp only [integral_const_mul]
    exact Finset.sum_eq_zero fun j hj => by
      rw [hzero j (by simpa only [mem_range, Nat.lt_succ_iff] using hj), mul_zero]
  refine ⟨hdegree, ?_⟩
  intro Q hQ
  have hdR : (P - Q).degree ≤ N := (degree_sub_le _ _).trans (max_le hdegree hQ)
  have hs1 : Integrable (fun x => (f x - P.eval x) ^ 2) μ :=
    (hf.sub (hp.memLp_eval P)).integrable_sq
  have hs2 : Integrable (fun x => (P.eval x - Q.eval x) ^ 2) μ := by
    simpa only [eval_sub] using (hp.memLp_eval (P - Q)).integrable_sq
  have hs3 : Integrable (fun x => (f x - P.eval x) * (P.eval x - Q.eval x)) μ := by
    simpa only [eval_sub, Pi.mul_def, Pi.sub_def] using
      (hf.sub (hp.memLp_eval P)).integrable_mul (hp.memLp_eval (P - Q))
  have heq : (∫ x, (f x - Q.eval x) ^ 2 ∂μ) = (∫ x, (f x - P.eval x) ^ 2 ∂μ) +
      ∫ x, (P.eval x - Q.eval x) ^ 2 ∂μ := by
    have hex (x : ℝ) : (f x - Q.eval x) ^ 2 = (f x - P.eval x) ^ 2 +
        (P.eval x - Q.eval x) ^ 2 + 2 * ((f x - P.eval x) * (P.eval x - Q.eval x)) := by ring
    have hs12 : Integrable (fun x =>
        (f x - P.eval x) ^ 2 + (P.eval x - Q.eval x) ^ 2) μ := by
      simpa only [Pi.add_def] using hs1.add hs2
    simp_rw [hex]
    rw [integral_add hs12 (hs3.const_mul 2), integral_add hs1 hs2,
      integral_const_mul]
    have hz := horth (P - Q) hdR
    simp only [eval_sub] at hz
    rw [hz, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ x, (P.eval x - Q.eval x) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  refine ⟨heq, by linarith, ?_⟩
  constructor
  · intro he
    by_contra hne
    have hn : P - Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hpos := hp.integral_eval_sq_pos hn
      (hdR.trans_lt (by exact_mod_cast Nat.lt_succ_self N))
    simp only [eval_sub] at hpos
    linarith
  · intro he
    subst Q
    rfl

end DLMF.OrthogonalPolynomials
