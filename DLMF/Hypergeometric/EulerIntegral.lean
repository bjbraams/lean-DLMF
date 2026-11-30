/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.GaussCoefficients
public import Mathlib.Analysis.CStarAlgebra.Classes
import Carlson.TwoVariable.GaussHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChuVandermonde

/-!
# Euler's integral representation (AAR §2.2)

AAR Theorem 2.2.1: for `Re c > Re b > 0` and `|z| < 1`,

$$
{}_2F_1(a,b;c;z)=\frac{\Gamma(c)}{\Gamma(b)\Gamma(c-b)}
\int_0^1 t^{b-1}(1-t)^{c-b-1}(1-zt)^{-a}\,dt.
$$

## Main results

* `gauss_summation`: Gauss's summation theorem, DLMF 15.4.20; its proof is
  `Carlson.ordinaryHypergeometric_one` from lean-codes.
* `chu_vandermonde_sum`: the Chu–Vandermonde identity in Pochhammer form.
* `chu_vandermonde`: the Chu–Vandermonde sum, DLMF 15.4.24.

Both Chu–Vandermonde statements are derived from TauCeti
(`TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChuVandermonde` and
`TauCeti.RingTheory.Polynomial.Pochhammer`), whose proofs were adapted from this file.

## Implementation notes

Euler's integral itself, `ordinaryHypergeometric_eq_integral` (DLMF 15.6.1), is in
`DLMF.Hypergeometric.Basic.CutPlane`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §2.2.
-/

public section

open Complex intervalIntegral MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.Hypergeometric

section GaussSummation

open Filter Nat
open scoped Topology

/-- The value of `₂F₁(a, b; c; 1)` as the sum of the Gauss coefficients. -/
theorem ordinaryHypergeometric_one_eq_tsum (a b c : ℂ) :
    ₂F₁ a b c (1 : ℂ) = ∑' n, gaussHypergeometricCoeff a b c n := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul, one_pow, mul_one]
  congr 1
  funext n
  simp [gaussHypergeometricCoeff, pochhammer, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- For `Re z ≥ 0`, `(Re z)ₖ ≤ ‖(z)ₖ‖`. -/
theorem pochhammer_eval_re_le_norm_pochhammer {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) :
    (ascPochhammer ℝ k).eval z.re ≤ ‖pochhammer z k‖ := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, norm_mul, ascPochhammer_succ_eval]
    have hle : z.re + k ≤ ‖z + k‖ := by
      simpa using re_le_norm (z + k)
    exact mul_le_mul ih hle (by positivity) (norm_nonneg _)

/-- Gauss's summation theorem: `₂F₁(a,b;c;1) = Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))`
when `Re(c-a-b) > 0` and `c` is not a nonpositive integer. -/
@[dlmf 15.4.E20]
theorem gauss_summation {a b c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (h : 0 < (c - a - b).re) :
    ₂F₁ a b c (1 : ℂ) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) :=
  Carlson.ordinaryHypergeometric_one hc h

end GaussSummation

/-- The Pochhammer form of the Chu–Vandermonde identity:
`∑_{k=0}^{n} (-1)^k C(n, k) (b)_k (c + k)_{n-k} = (c - b)_n`. It is TauCeti's
`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer` over `ℂ`. -/
theorem chu_vandermonde_sum (n : ℕ) (b c : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * n.choose k * pochhammer b k * pochhammer (c + k) (n - k) =
          pochhammer (c - b) n :=
  TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer n b c

/-- The Chu–Vandermonde sum, DLMF 15.4.24: for `c` not a non-positive integer,
`₂F₁(-n, b; c; 1) = (c - b)_n / (c)_n`. It is TauCeti's
`TauCeti.ordinaryHypergeometric_neg_nat_one` over `ℂ`. -/
@[dlmf 15.4.E24]
theorem chu_vandermonde (n : ℕ) {b c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    ₂F₁ (-n : ℂ) b c (1 : ℂ) = pochhammer (c - b) n / pochhammer c n :=
  TauCeti.ordinaryHypergeometric_neg_nat_one n b (pochhammer_ne_zero_of_not_neg_nat hc n)

/-- The binomial theorem for rising factorials (Chu–Vandermonde). -/
theorem pochhammer_add_binomial_sum (u v : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * pochhammer u j * pochhammer v (n - j) =
        pochhammer (u + v) n := by
  have hchu := chu_vandermonde_sum n v (1 - u - n)
  have href := pochhammer_reflect (u + v) n
  rw [show 1 - (u + v) - (n : ℂ) = 1 - u - n - v by ring] at href
  rw [← hchu] at href
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [← Finset.sum_range_reflect]
  have key : pochhammer (u + v) n = (-1) ^ n * ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * (n.choose k : ℂ) * pochhammer v k * pochhammer (1 - u - n + k) (n - k) := by
    rw [href]; linear_combination (-(pochhammer (u + v) n)) * hs
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkn, Nat.sub_sub_self hkn]
  have hr := pochhammer_reflect u (n - k)
  rw [show 1 - u - ((n - k : ℕ) : ℂ) = 1 - u - n + k by push_cast [Nat.cast_sub hkn]; ring] at hr
  rw [hr]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add]
  have h2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hm2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-(((k + m).choose k : ℂ) * pochhammer u m * pochhammer v k)) * hm2 +
    (-(((k + m).choose k : ℂ) * pochhammer u m * pochhammer v k * ((-1 : ℂ) ^ m) ^ 2)) * h2

end DLMF.Hypergeometric
