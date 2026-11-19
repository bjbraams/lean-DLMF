/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.ODE.SturmZeroGaps

/-!
# Alternating forward differences of cylinder-function zeros

Andrews, Askey and Roy, *Special Functions*, Corollary 4.15.2, pp. 230–231
(synopsis AAR-4.14.1–4.16.4). Real coefficients specify a nontrivial cylinder
solution. Index zero is the first zero in the selected consecutive sequence.
-/

public noncomputable section
open Complex MeasureTheory Set
namespace DLMF.Bessel

/-- Every order of arch and zero differences for real cylinder solutions of order
`|ν|>1/2`. Andrews–Askey–Roy, Corollary 4.15.2. -/
theorem cylinder_arch_and_zero_forwardDifferences_pos {nu A B : ℝ}
    (hnu : 1 / 2 < |nu|) (hAB : A ≠ 0 ∨ B ≠ 0) {x : ℕ → ℝ}
    (hx : StrictMono x) (hxpositive : ∀ k, 0 < x k)
    (hzero : ∀ k, A * (Complex.besselJ nu (x k)).re + B * (besselY nu (x k)).re = 0)
    (hnext : ∀ k, ∀ t ∈ Ioo (x k) (x (k + 1)),
      A * (Complex.besselJ nu t).re + B * (besselY nu t).re ≠ 0)
    {lam : ℝ} (hlam : -1 < lam) :
    (∀ k, IntervalIntegrable
      (fun t => t ^ (lam / 2) * |A * (Complex.besselJ nu t).re + B * (besselY nu t).re| ^ lam)
      volume (x k) (x (k + 1))) ∧
    (∀ n k, 0 < (-1 : ℝ) ^ n * (fwdDiff (1 : ℕ))^[n]
      (fun j => ∫ t in x j..x (j + 1),
        t ^ (lam / 2) * |A * (Complex.besselJ nu t).re + B * (besselY nu t).re| ^ lam) k) ∧
    ∀ n, 1 ≤ n → ∀ k,
      0 < (-1 : ℝ) ^ (n - 1) * (fwdDiff (1 : ℕ))^[n] x k := by
  sorry

-- Nontrivial coefficients are retained in the complete consecutive-zero API.
set_option linter.unusedVariables false in
/-- Positive-zero gaps increase below the half-integer threshold and decrease above it.
Andrews–Askey–Roy, §4.15, following Corollary 4.15.2. -/
theorem cylinder_consecutive_zero_gaps_strictMono_or_strictAnti {nu A B : ℝ}
    (hAB : A ≠ 0 ∨ B ≠ 0) {x : ℕ → ℝ}
    (hx : StrictMono x) (hxpositive : ∀ k, 0 < x k)
    (hzero : ∀ k, A * (Complex.besselJ nu (x k)).re + B * (besselY nu (x k)).re = 0)
    (hnext : ∀ k, ∀ t ∈ Ioo (x k) (x (k + 1)),
      A * (Complex.besselJ nu t).re + B * (besselY nu t).re ≠ 0) :
    (|nu| < 1 / 2 → StrictMono (fun k => x (k + 1) - x k)) ∧
    (1 / 2 < |nu| → StrictAnti (fun k => x (k + 1) - x k)) := by
  let y : ℝ → ℝ := fun t => A * (besselJ nu t).re + B * (besselY nu t).re
  let y' : ℝ → ℝ := fun t => A * (deriv (besselJ nu) t).re + B * (deriv (besselY nu) t).re
  let U : ℝ → ℝ := fun t => Real.sqrt t * y t
  let D : ℝ → ℝ := besselNormalDeriv y y'
  have hy := isRealBesselSolution_cylinder_combination nu A B
  have hU (k : ℕ) : U (x k) = 0 := by
    dsimp only [U, y]
    rw [hzero k, mul_zero]
  have hUne (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (x k) (x (k + 1))) : U t ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr ((hxpositive k).trans ht.1)).ne' (hnext k t ht)
  have hfirst (k : ℕ) (t : ℝ) (ht : t ∈ Icc (x k) (x (k + 1 + 1))) :
      HasDerivAt U (D t) t := hy.hasDerivAt_normal ((hxpositive k).trans_le ht.1)
  have hsecond (k : ℕ) (t : ℝ) (ht : t ∈ Icc (x k) (x (k + 1 + 1))) :
      HasDerivAt D (-(besselNormalCoeff nu t * U t)) t := by
    simpa only [one_mul, U, D] using
      hy.hasDerivAt_normalDeriv ((hxpositive k).trans_le ht.1)
  constructor
  · intro hnu
    have hq : StrictAntiOn (besselNormalCoeff nu) (Ioi 0) := by
      have hs : 0 < 1 / 4 - nu ^ 2 := by nlinarith [sq_abs nu, abs_nonneg nu]
      intro u hu v hv huv
      have hsq : u ^ 2 < v ^ 2 := (sq_lt_sq₀ hu.le hv.le).mpr huv
      have hd := div_lt_div_of_pos_left hs (sq_pos_of_pos hu) hsq
      have he (t : ℝ) : (nu ^ 2 - 1 / 4) / t ^ 2 = -( (1 / 4 - nu ^ 2) / t ^ 2) := by
        ring
      dsimp only [besselNormalCoeff]
      rw [he u, he v, sub_neg_eq_add, sub_neg_eq_add]
      linarith [hd]
    apply strictMono_nat_of_lt_succ
    intro k
    exact ODE.sub_lt_sub_of_strictAntiOn_sturm_coefficient
      (hx (Nat.lt_succ_self k)) (hx (Nat.lt_succ_self (k + 1)))
      (hfirst k) (hsecond k) (hq.mono fun t ht => (hxpositive k).trans_le ht.1)
      (hU (k + 1)) (hU (k + 1 + 1)) (hUne k) (hUne (k + 1))
  · intro hnu
    have hq : StrictMonoOn (besselNormalCoeff nu) (Ioi 0) := by
      have hs : 0 < nu ^ 2 - 1 / 4 := by nlinarith [sq_abs nu, abs_nonneg nu]
      intro u hu v hv huv
      have hsq : u ^ 2 < v ^ 2 := (sq_lt_sq₀ hu.le hv.le).mpr huv
      have hd := div_lt_div_of_pos_left hs (sq_pos_of_pos hu) hsq
      dsimp only [besselNormalCoeff]
      exact sub_lt_sub_left hd 1
    apply strictAnti_nat_of_succ_lt
    intro k
    exact ODE.sub_lt_sub_of_strictMonoOn_sturm_coefficient
      (hx (Nat.lt_succ_self k)) (hx (Nat.lt_succ_self (k + 1)))
      (hfirst k) (hsecond k) (hq.mono fun t ht => (hxpositive k).trans_le ht.1)
      (hU k) (hU (k + 1)) (hUne k) (hUne (k + 1))

/-- All alternating differences of corresponding cylinder zeros, allowing a fixed index
shift. Andrews–Askey–Roy, Corollary 4.15.2, final assertion. -/
theorem cylinder_zero_offset_forwardDifferences_pos {nu A B C D : ℝ}
    (hnu : 1 / 2 < |nu|) (hAB : A ≠ 0 ∨ B ≠ 0) (hCD : C ≠ 0 ∨ D ≠ 0)
    {x z : ℕ → ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (hxpositive : ∀ k, 0 < x k) (hzpositive : ∀ k, 0 < z k)
    (hzero : ∀ k,
      A * (Complex.besselJ nu (x k)).re + B * (besselY nu (x k)).re = 0 ∧
      C * (Complex.besselJ nu (z k)).re + D * (besselY nu (z k)).re = 0)
    (hnext : ∀ k,
      (∀ t ∈ Ioo (x k) (x (k + 1)),
        A * (Complex.besselJ nu t).re + B * (besselY nu t).re ≠ 0) ∧
      ∀ t ∈ Ioo (z k) (z (k + 1)),
        C * (Complex.besselJ nu t).re + D * (besselY nu t).re ≠ 0)
    (horder : x 0 < z 0) :
    ∀ n k, 0 < (-1 : ℝ) ^ n * (fwdDiff (1 : ℕ))^[n] (fun j => z j - x j) k := by
  sorry

end DLMF.Bessel
