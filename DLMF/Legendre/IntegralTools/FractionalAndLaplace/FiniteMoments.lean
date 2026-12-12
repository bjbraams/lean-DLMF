/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FractionalAndInfiniteMoments
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Laplace
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Legendre.SecondKind
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Topics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite Laplace moments for Legendre integral representations

The endpoint `arcoth x`, the finite hyperbolic kernel and moments on `[-1,1]`
satisfy integration-by-parts recurrences in degree and order
(DLMF 14.12.9 and 14.12.11).

## Main results

* `LaplaceIntegrals.arcothEndpoint`.
* `LaplaceIntegrals.finiteMoment`.
* `LaplaceIntegrals.finiteMoment_degree`.
* `LaplaceIntegrals.finiteMoment_order`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core
open DLMF.OrthogonalPolynomials

namespace DLMF.Legendre

/-- The endpoint `u = ½ log((x+1)/(x-1)) = arcoth x`. -/
@[expose]
noncomputable def LaplaceIntegrals.arcothEndpoint (x : ℝ) : ℝ := 1/2*Real.log ((x+1)/(x-1))

/-- The defining equation of `arcothEndpoint`. -/
theorem LaplaceIntegrals.arcothEndpoint_def (x : ℝ) :
    arcothEndpoint x = 1/2*Real.log ((x+1)/(x-1)) := rfl

/-- `√(x²-1) e^u = x+1` at `u = arcoth x`. -/
theorem LaplaceIntegrals.sqrt_mul_exp_arcothEndpoint {x : ℝ} (hx : 1 < x) :
    Real.sqrt (x^2-1) * Real.exp (LaplaceIntegrals.arcothEndpoint x) = x+1 := by
  have hq : 0 < (x+1)/(x-1) := div_pos (by linarith) (by linarith)
  have hs := Real.sqrt_nonneg (x^2-1)
  have hss : Real.sqrt (x^2-1)^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have he : Real.exp (LaplaceIntegrals.arcothEndpoint x)^2 = (x+1)/(x-1) := by
    rw [← Real.exp_nat_mul, LaplaceIntegrals.arcothEndpoint]; push_cast
    rw [show (2:ℝ) * (1/2*Real.log ((x+1)/(x-1))) = Real.log ((x+1)/(x-1)) by ring,
      Real.exp_log hq]
  have h2 : (Real.sqrt (x^2-1) * Real.exp (LaplaceIntegrals.arcothEndpoint x))^2 = (x+1)^2 := by
    rw [mul_pow, hss, he]; field_simp; ring
  exact (sq_eq_sq₀ (by positivity) (by linarith)).1 h2

/-- `√(x²-1) cosh u = x` and `√(x²-1) sinh u = 1` at `u = arcoth x`. -/
theorem LaplaceIntegrals.sqrt_mul_cosh_sinh_arcothEndpoint {x : ℝ} (hx : 1 < x) :
    Real.sqrt (x^2-1) * Real.cosh (LaplaceIntegrals.arcothEndpoint x) = x ∧
      Real.sqrt (x^2-1) * Real.sinh (LaplaceIntegrals.arcothEndpoint x) = 1 := by
  have h1 := LaplaceIntegrals.sqrt_mul_exp_arcothEndpoint hx
  have hss : Real.sqrt (x^2-1)^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have hee : Real.exp (LaplaceIntegrals.arcothEndpoint x) *
      Real.exp (-LaplaceIntegrals.arcothEndpoint x) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.sqrt (x^2-1) * Real.exp (-LaplaceIntegrals.arcothEndpoint x) = x-1 := by
    have hx1 : x+1 ≠ 0 := by linarith
    have : (Real.sqrt (x^2-1) * Real.exp (-LaplaceIntegrals.arcothEndpoint x)) * (x+1) =
        (x-1)*(x+1) := by
      linear_combination (-(Real.sqrt (x^2-1) *
          Real.exp (-LaplaceIntegrals.arcothEndpoint x))) * h1 +
        (Real.sqrt (x^2-1))^2 * hee + hss
    exact mul_right_cancel₀ hx1 this
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor
  · linear_combination h1/2 + h2/2
  · linear_combination h1/2 - h2/2

/-- The kernel `V(t) = x - √(x²-1) cosh t` of DLMF 14.12.9. -/
@[expose]
noncomputable def LaplaceIntegrals.finiteKernel (x t : ℝ) : ℝ := x - Real.sqrt (x^2-1) * Real.cosh t

/-- The defining equation of `finiteKernel`. -/
theorem LaplaceIntegrals.finiteKernel_def (x t : ℝ) :
    finiteKernel x t = x - Real.sqrt (x^2-1) * Real.cosh t := rfl

/-- The integrand `V^n cosh(m t)`. -/
@[expose]
noncomputable def LaplaceIntegrals.finiteIntegrand (x : ℝ) (n m : ℕ) (t : ℝ) : ℝ :=
    LaplaceIntegrals.finiteKernel x t ^ n * Real.cosh (m*t)

/-- The defining equation of `finiteIntegrand`. -/
theorem LaplaceIntegrals.finiteIntegrand_def (x : ℝ) (n m : ℕ) (t : ℝ) :
    finiteIntegrand x n m t = LaplaceIntegrals.finiteKernel x t ^ n * Real.cosh (m*t) := rfl

/-- The integrals `M(n,m) = ∫_0^u V^n cosh(m t)`. -/
@[expose]
noncomputable def LaplaceIntegrals.finiteMoment (x : ℝ) (n m : ℕ) : ℝ :=
    ∫ t in (0:ℝ)..LaplaceIntegrals.arcothEndpoint x, LaplaceIntegrals.finiteIntegrand x n m t

/-- The defining equation of `finiteMoment`. -/
theorem LaplaceIntegrals.finiteMoment_def (x : ℝ) (n m : ℕ) :
    finiteMoment x n m =
      ∫ t in (0:ℝ)..LaplaceIntegrals.arcothEndpoint x, LaplaceIntegrals.finiteIntegrand x n m t :=
  rfl

/-- Continuity of `V^n cosh(m t)`. -/
theorem LaplaceIntegrals.continuous_finiteIntegrand (x : ℝ) (n m : ℕ) : Continuous
    (LaplaceIntegrals.finiteIntegrand x n m) := by
  unfold LaplaceIntegrals.finiteIntegrand LaplaceIntegrals.finiteKernel; fun_prop

/-- `V(u) = 0`. -/
theorem LaplaceIntegrals.finiteKernel_arcothEndpoint {x : ℝ} (hx : 1 < x) :
    LaplaceIntegrals.finiteKernel x (LaplaceIntegrals.arcothEndpoint x) = 0 := by
  rw [LaplaceIntegrals.finiteKernel,
      (LaplaceIntegrals.sqrt_mul_cosh_sinh_arcothEndpoint hx).1, sub_self]

/-- The degree recurrence `(n+2) M(n+2,0) = (2n+3) x M(n+1,0) - (n+1) M(n,0)`. -/
theorem LaplaceIntegrals.finiteMoment_degree {x : ℝ} (hx : 1 < x) (n : ℕ) :
    (n+2) * LaplaceIntegrals.finiteMoment x (n+2) 0 =
        (2*n+3)*x*LaplaceIntegrals.finiteMoment x (n+1) 0 - (n+1) *
        LaplaceIntegrals.finiteMoment x n 0 := by
  set s := Real.sqrt (x^2-1) with hs_def
  have hss : s^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have hd : ∀ t, HasDerivAt (fun t => s * (LaplaceIntegrals.finiteKernel x t ^ (n+1) * Real.sinh t))
      (-(n+2) * LaplaceIntegrals.finiteIntegrand x (n+2) 0 t +
          (2*n+3)*x*LaplaceIntegrals.finiteIntegrand x (n+1) 0 t - (n+1) *
          LaplaceIntegrals.finiteIntegrand x n 0 t)
      t := by
    intro t
    have hV : HasDerivAt (LaplaceIntegrals.finiteKernel x) (-(s * Real.sinh t)) t := by
      unfold LaplaceIntegrals.finiteKernel
      simpa using ((Real.hasDerivAt_cosh t).const_mul s).const_sub x
    have h := ((hV.pow (n+1)).mul (Real.hasDerivAt_sinh t)).const_mul s
    refine h.congr_deriv ?_
    have hc : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := by
      rw [Real.cosh_sq, Real.sinh_sq]; ring
    have hv : LaplaceIntegrals.finiteKernel x t = x - s * Real.cosh t := rfl
    simp only [LaplaceIntegrals.finiteIntegrand, CharP.cast_eq_zero, zero_mul, Real.cosh_zero,
        mul_one, Nat.add_sub_cancel,
      Pi.pow_apply]
    generalize LaplaceIntegrals.finiteKernel x t = v at hv ⊢
    push_cast
    linear_combination v^n*((v - (n+1)*(2*(x-v) + (v - x + s*Real.cosh t)))*hv + (n+1)*hss +
      (n+1)*s^2*hc)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0)
      (b := LaplaceIntegrals.arcothEndpoint x)
    (fun t _ => hd t) (by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((continuous_const.mul (LaplaceIntegrals.continuous_finiteIntegrand x _ _)).add
        (continuous_const.mul (LaplaceIntegrals.continuous_finiteIntegrand x _ _))).sub
        (continuous_const.mul (LaplaceIntegrals.continuous_finiteIntegrand x _ _)))
  have hc := fun k : ℕ =>
      (LaplaceIntegrals.continuous_finiteIntegrand x k 0).intervalIntegrable (μ := volume) 0
      (LaplaceIntegrals.arcothEndpoint x)
  rw [intervalIntegral.integral_sub (((hc _).const_mul _).add ((hc _).const_mul _))
    ((hc _).const_mul _), intervalIntegral.integral_add ((hc _).const_mul _) ((hc _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, LaplaceIntegrals.finiteKernel_arcothEndpoint hx] at hint
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, Real.sinh_zero, sub_zero] at hint
  simp only [LaplaceIntegrals.finiteMoment]
  linarith

/-- The order recurrence
`(n+m+2) s M(n,m+2) = 2(m+1) x M(n,m+1) + (n-m) s M(n,m)`. -/
theorem LaplaceIntegrals.finiteMoment_order {x : ℝ} (hx : 1 < x) (n m : ℕ) :
    (n+m+2) * Real.sqrt (x^2-1) * LaplaceIntegrals.finiteMoment x n (m+2) =
      2*(m+1)*x*LaplaceIntegrals.finiteMoment x n (m+1) + ((n:ℝ)-m) * Real.sqrt (x^2-1) *
          LaplaceIntegrals.finiteMoment x n m := by
  set s := Real.sqrt (x^2-1) with hs_def
  have hd : ∀ t, HasDerivAt
      (fun t => LaplaceIntegrals.finiteKernel x t ^ (n+1) * Real.sinh ((m+1)*t))
      ((1/2:ℝ) * (-(n+m+2) * s * LaplaceIntegrals.finiteIntegrand x n (m+2) t +
          2*(m+1)*x*LaplaceIntegrals.finiteIntegrand x n (m+1) t +
        ((n:ℝ)-m) * s * LaplaceIntegrals.finiteIntegrand x n m t)) t := by
    intro t
    have hV : HasDerivAt (LaplaceIntegrals.finiteKernel x) (-(s * Real.sinh t)) t := by
      unfold LaplaceIntegrals.finiteKernel
      simpa using ((Real.hasDerivAt_cosh t).const_mul s).const_sub x
    have h3 : HasDerivAt (fun t : ℝ => Real.sinh ((m+1)*t))
        (((m:ℝ)+1) * Real.cosh ((m+1)*t)) t := by
      have := (Real.hasDerivAt_sinh ((m+1)*t)).comp t ((hasDerivAt_id t).const_mul ((m:ℝ)+1))
      simpa [mul_comm, Function.comp_def] using this
    have h := (hV.pow (n+1)).mul h3
    refine h.congr_deriv ?_
    have hv : LaplaceIntegrals.finiteKernel x t = x - s * Real.cosh t := rfl
    have e1 : Real.cosh (((m+2:ℕ):ℝ)*t) = Real.cosh ((m+1)*t) * Real.cosh t +
        Real.sinh ((m+1)*t) * Real.sinh t := by
      rw [← Real.cosh_add]; push_cast; ring_nf
    have e2 : Real.cosh (((m:ℕ):ℝ)*t) = Real.cosh ((m+1)*t) * Real.cosh t -
        Real.sinh ((m+1)*t) * Real.sinh t := by
      rw [← Real.cosh_sub]; ring_nf
    simp only [LaplaceIntegrals.finiteIntegrand, e1, e2, Nat.add_sub_cancel, Pi.pow_apply]
    generalize LaplaceIntegrals.finiteKernel x t = v at hv ⊢
    push_cast
    linear_combination v^n*(m+1)*Real.cosh ((m+1)*t)*hv
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0)
      (b := LaplaceIntegrals.arcothEndpoint x)
    (fun t _ => hd t) (by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul
          (((continuous_const.mul (LaplaceIntegrals.continuous_finiteIntegrand x _ _)).add
        (continuous_const.mul (LaplaceIntegrals.continuous_finiteIntegrand x _ _))).add
        (continuous_const.mul (LaplaceIntegrals.continuous_finiteIntegrand x _ _))))
  have hc := fun k : ℕ =>
      (LaplaceIntegrals.continuous_finiteIntegrand x n k).intervalIntegrable (μ := volume) 0
      (LaplaceIntegrals.arcothEndpoint x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (((hc _).const_mul _).add ((hc _).const_mul _)) ((hc _).const_mul _),
    intervalIntegral.integral_add ((hc _).const_mul _) ((hc _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, LaplaceIntegrals.finiteKernel_arcothEndpoint hx] at hint
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, Real.sinh_zero, sub_zero] at hint
  simp only [LaplaceIntegrals.finiteMoment]
  linarith

/-- `M(0,0) = u` and `M(1,0) = x u - 1`. -/
theorem LaplaceIntegrals.finiteMoment_base {x : ℝ} (hx : 1 < x) :
    LaplaceIntegrals.finiteMoment x 0 0 = LaplaceIntegrals.arcothEndpoint x ∧
        LaplaceIntegrals.finiteMoment x 1 0 = x * LaplaceIntegrals.arcothEndpoint x - 1 := by
  constructor
  · simp [LaplaceIntegrals.finiteMoment, LaplaceIntegrals.finiteIntegrand]
  · have hd : ∀ t, HasDerivAt (fun t => x*t - Real.sqrt (x^2-1) * Real.sinh t)
        (LaplaceIntegrals.finiteIntegrand x 1 0 t) t :=
      fun t => by
        have := ((hasDerivAt_id t).const_mul x).sub ((Real.hasDerivAt_sinh t).const_mul
          (Real.sqrt (x^2-1)))
        exact this.congr_deriv
            (by simp [LaplaceIntegrals.finiteIntegrand, LaplaceIntegrals.finiteKernel])
    rw [LaplaceIntegrals.finiteMoment,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((LaplaceIntegrals.continuous_finiteIntegrand x 1 0).intervalIntegrable _ _),
          (LaplaceIntegrals.sqrt_mul_cosh_sinh_arcothEndpoint hx).2]
    simp

/-- `s M(n,1) = x M(n,0) - M(n+1,0)`. -/
theorem LaplaceIntegrals.finiteMoment_one (x : ℝ) (n : ℕ) :
    Real.sqrt (x^2-1) * LaplaceIntegrals.finiteMoment x n 1 = x *
        LaplaceIntegrals.finiteMoment x n 0 - LaplaceIntegrals.finiteMoment x (n+1) 0 := by
  have hc := fun k : ℕ =>
      (LaplaceIntegrals.continuous_finiteIntegrand x k 0).intervalIntegrable (μ := volume) 0
      (LaplaceIntegrals.arcothEndpoint x)
  simp only [LaplaceIntegrals.finiteMoment]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hc _).const_mul _) (hc _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [LaplaceIntegrals.finiteIntegrand, LaplaceIntegrals.finiteKernel, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_mul, Real.cosh_zero]
  ring

/-- The Legendre recurrence `(k+2) Q_{k+2} = (2k+3) x Q_{k+1} - (k+1) Q_k` on the principal sheet.
-/
theorem LaplaceIntegrals.legendreQ_nat_recurrence (k : ℕ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ((k:ℂ)+2) * legendreQ ((k+2:ℕ):ℂ) z =
      (2*k+3)*z*legendreQ ((k+1:ℕ):ℂ) z - ((k:ℂ)+1) * legendreQ k z := by
  have hrec := olverQ_degree_recurrence (k:ℂ) 0 hz
  rw [show (k:ℂ)+2 = ((k+1+1:ℕ):ℂ) by push_cast; ring,
    show (k:ℂ)+1 = ((k+1:ℕ):ℂ) by push_cast; ring, olverQ_nat_zero_order _,
    olverQ_nat_zero_order _, olverQ_nat_zero_order _] at hrec
  have hf : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  simp only [Nat.factorial_succ] at hrec
  push_cast at hrec ⊢
  have hk2 : (k:ℂ)+2 ≠ 0 := by norm_cast
  have hk1 : (k:ℂ)+1 ≠ 0 := by norm_cast
  field_simp at hrec
  rw [show (k:ℂ)+1+1 = k+2 by ring] at hrec
  have e : ((k:ℂ)+0+2)*((k:ℂ)-0+2)*legendreQ ((k:ℂ)+2) z/((k:ℂ)+2) =
      ((k:ℂ)+2)*legendreQ ((k:ℂ)+2) z := by field_simp; ring
  linear_combination hrec - e

/-- `Q_n(x) = M(n,0)` for `x > 1`. -/
theorem LaplaceIntegrals.legendreQ_finiteMoment {x : ℝ} (hx : 1 < x) (n : ℕ) : legendreQ n x =
    LaplaceIntegrals.finiteMoment x n 0 := by
  have hx1 : (x:ℂ)-1 ∈ slitPlane := LaplaceIntegrals.one_lt_mem hx
  have key : ∀ n : ℕ, legendreQ n x = LaplaceIntegrals.finiteMoment x n 0 ∧ legendreQ (n+1:ℕ) x =
      LaplaceIntegrals.finiteMoment x (n+1) 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : legendreQ (0:ℕ) x = LaplaceIntegrals.finiteMoment x 0 0 := by
        rw [(LaplaceIntegrals.finiteMoment_base hx).1, Nat.cast_zero, legendreQ_zero hx1,
            LaplaceIntegrals.arcothEndpoint, ofReal_mul,
          ofReal_log (div_pos (by linarith) (by linarith)).le]
        push_cast; ring
      refine ⟨h0, ?_⟩
      have hQ0 : legendreQ 0 x = LaplaceIntegrals.arcothEndpoint x := by
        rw [← (LaplaceIntegrals.finiteMoment_base hx).1, ← h0, Nat.cast_zero]
      rw [zero_add, (LaplaceIntegrals.finiteMoment_base hx).2, legendreQ_nat _ hx1]
      have := legendreP_nat 1 (one_add_mem_slitPlane_of_sub_one hx1)
      simp only [Nat.cast_one] at this ⊢
      rw [this, hQ0]
      simp [legendreQPoly, DLMF.OrthogonalPolynomials.legendrePolynomialP_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := LaplaceIntegrals.legendreQ_nat_recurrence k hx1
      have hM := LaplaceIntegrals.finiteMoment_degree hx k
      have hk2 : (k:ℂ)+2 ≠ 0 := by norm_cast
      rw [ih.1, ih.2] at h
      apply mul_left_cancel₀ hk2
      rw [show k+1+1 = k+2 by ring, h]
      apply_fun ((↑) : ℝ → ℂ) at hM
      push_cast at hM
      linear_combination -hM
  exact (key n).1

/-- The integrals `A(n,p) = ∫_{-1}^1 (1-t²)^n/(x-t)^p`. -/
@[expose]
noncomputable def LaplaceIntegrals.intervalMoment (x : ℝ) (n p : ℕ) : ℝ := ∫ t in (-1:ℝ)..1,
    (1-t^2)^n / (x-t)^p

/-- The defining equation of `intervalMoment`. -/
theorem LaplaceIntegrals.intervalMoment_def (x : ℝ) (n p : ℕ) :
    intervalMoment x n p =
      ∫ t in (-1:ℝ)..1,
        (1-t^2)^n / (x-t)^p := rfl

/-- Continuity of the integrand of `LaplaceIntegrals.intervalMoment` on `[-1,1]`. -/
theorem LaplaceIntegrals.continuousOn_intervalMoment {x : ℝ} (hx : 1 < x) (n p : ℕ) :
    ContinuousOn (fun t : ℝ => (1-t^2)^n / (x-t)^p) (uIcc (-1) 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  exact pow_ne_zero _ (by linarith [ht.2])

/-- Interval integrability of the integrand of `LaplaceIntegrals.intervalMoment`. -/
theorem LaplaceIntegrals.intervalIntegrable_intervalMoment {x : ℝ} (hx : 1 < x) (n p : ℕ) :
    IntervalIntegrable (fun t : ℝ => (1-t^2)^n / (x-t)^p) volume (-1) 1 :=
  (LaplaceIntegrals.continuousOn_intervalMoment hx n p).intervalIntegrable

/-- The algebraic relation `A(n+1,p+2) = (1-x²) A(n,p+2) + 2x A(n,p+1) - A(n,p)`. -/
theorem LaplaceIntegrals.intervalMoment_algebraic {x : ℝ} (hx : 1 < x) (n p : ℕ) :
    LaplaceIntegrals.intervalMoment x (n+1) (p+2) = (1-x^2) *
        LaplaceIntegrals.intervalMoment x n (p+2) + 2*x *
        LaplaceIntegrals.intervalMoment x n (p+1) -
      LaplaceIntegrals.intervalMoment x n p := by
  have hi := LaplaceIntegrals.intervalIntegrable_intervalMoment hx
  simp only [LaplaceIntegrals.intervalMoment]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _),
    ← intervalIntegral.integral_sub (((hi _ _).const_mul _).add ((hi _ _).const_mul _)) (hi _ _)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  have hw : x - t ≠ 0 := by linarith [ht.2]
  field_simp
  ring

/-- Integration by parts: `2(n+1)(x A(n,p+1) - A(n,p)) = (p+1) A(n+1,p+2)`. -/
theorem LaplaceIntegrals.intervalMoment_byParts {x : ℝ} (hx : 1 < x) (n p : ℕ) :
    2*(n+1)*(x * LaplaceIntegrals.intervalMoment x n (p+1) - LaplaceIntegrals.intervalMoment x n p)
        = (p+1) * LaplaceIntegrals.intervalMoment x (n+1) (p+2) := by
  have hi := LaplaceIntegrals.intervalIntegrable_intervalMoment hx
  have hd : ∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun t : ℝ => (1-t^2)^(n+1) / (x-t)^(p+1))
      ((p+1) * ((1-t^2)^(n+1) / (x-t)^(p+2)) -
        2*(n+1)*(x * ((1-t^2)^n / (x-t)^(p+1)) - (1-t^2)^n / (x-t)^p)) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have hw : x - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun t : ℝ => (1-t^2)^(n+1)) ((n+1:ℕ) * (1-t^2)^n * (-(2*t))) t := by
      have := ((hasDerivAt_pow 2 t).const_sub 1).pow (n+1)
      exact this.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t : ℝ => (x-t)^(p+1)) ((p+1:ℕ) * (x-t)^p * (-1)) t := by
      have := ((hasDerivAt_id t).const_sub x).pow (p+1)
      exact this.congr_deriv (by simp)
    refine (h1.div h2 (pow_ne_zero _ hw)).congr_deriv ?_
    field_simp
    push_cast
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    refine ((((hi _ _).const_mul _)).sub ((((hi _ _).const_mul _).sub (hi _ _)).const_mul _)))
  rw [intervalIntegral.integral_sub ((hi _ _).const_mul _)
    ((((hi _ _).const_mul _).sub (hi _ _)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((hi _ _).const_mul _) (hi _ _),
    intervalIntegral.integral_const_mul] at hint
  norm_num at hint
  simp only [LaplaceIntegrals.intervalMoment]
  linarith

/-- The order relation
`(p+1)(1-x²) A(n,p+2) + 2(p-n) x A(n,p+1) + (2n+1-p) A(n,p) = 0`. -/
theorem LaplaceIntegrals.intervalMoment_order {x : ℝ} (hx : 1 < x) (n p : ℕ) :
    (p+1)*(1-x^2)*LaplaceIntegrals.intervalMoment x n (p+2) +
        2*((p:ℝ)-n)*x*LaplaceIntegrals.intervalMoment x n (p+1) +
      (2*n+1-(p:ℝ))*LaplaceIntegrals.intervalMoment x n p = 0 := by
  linear_combination (-((p:ℝ)+1))*LaplaceIntegrals.intervalMoment_algebraic hx n p -
      LaplaceIntegrals.intervalMoment_byParts hx n p

/-- `A(n+1,n+2) = 2x A(n,n+1) - 2(x²-1) A(n,n+2)`. -/
theorem LaplaceIntegrals.intervalMoment_diagonal {x : ℝ} (hx : 1 < x) (n : ℕ) :
    LaplaceIntegrals.intervalMoment x (n+1) (n+2) = 2*x*LaplaceIntegrals.intervalMoment x n (n+1) -
        2*(x^2-1)*LaplaceIntegrals.intervalMoment x n (n+2) := by
  have h1 := LaplaceIntegrals.intervalMoment_algebraic hx n n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 := mul_left_cancel₀ hn
      (by linear_combination LaplaceIntegrals.intervalMoment_byParts hx n n :
    ((n:ℝ)+1) * (2*(x*LaplaceIntegrals.intervalMoment x n (n+1) -
        LaplaceIntegrals.intervalMoment x n n)) = ((n:ℝ)+1) *
        LaplaceIntegrals.intervalMoment x (n+1) (n+2))
  linear_combination 2*h1 + h2

/-- The degree recurrence `(n+2) A(n+2,n+3) = 2(2n+3) x A(n+1,n+2) - 4(n+1) A(n,n+1)`. -/
theorem LaplaceIntegrals.intervalMoment_degree {x : ℝ} (hx : 1 < x) (n : ℕ) :
    (n+2)*LaplaceIntegrals.intervalMoment x (n+2) (n+3) =
        2*(2*n+3)*x*LaplaceIntegrals.intervalMoment x (n+1) (n+2) -
      4*(n+1)*LaplaceIntegrals.intervalMoment x n (n+1) := by
  have B0 := LaplaceIntegrals.intervalMoment_diagonal hx n
  have B1 := LaplaceIntegrals.intervalMoment_diagonal hx (n+1)
  have R := LaplaceIntegrals.intervalMoment_algebraic hx n (n+1)
  have O := LaplaceIntegrals.intervalMoment_order hx n (n+1)
  simp only [show n+1+1 = n+2 by ring, show n+1+2 = n+3 by ring] at B1 R O
  push_cast at B1 R O ⊢
  linear_combination ((n:ℝ)+2)*B1 - 2*(x^2-1)*((n:ℝ)+2)*R - 2*(x^2-1)*O - 2*((n:ℝ)+1)*x*B0

/-- `A(0,1) = log((x+1)/(x-1))` and `A(0,2) = 2/(x²-1)`. -/
theorem LaplaceIntegrals.intervalMoment_base {x : ℝ} (hx : 1 < x) :
    LaplaceIntegrals.intervalMoment x 0 1 = Real.log ((x+1)/(x-1)) ∧
        LaplaceIntegrals.intervalMoment x 0 2 = 2/(x^2-1) := by
  have hi := LaplaceIntegrals.intervalIntegrable_intervalMoment hx
  constructor
  · have hd : ∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun t => -Real.log (x-t)) ((1-t^2)^0/(x-t)^1) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hw : x - t ≠ 0 := by linarith [ht.2]
      have := (((hasDerivAt_id t).const_sub x).log hw).neg
      exact this.congr_deriv (by simp [neg_div])
    rw [LaplaceIntegrals.intervalMoment, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi 0 1),
      Real.log_div (by linarith) (by linarith)]
    ring_nf
  · have hd : ∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun t => 1/(x-t)) ((1-t^2)^0/(x-t)^2) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hw : x - t ≠ 0 := by linarith [ht.2]
      have := (((hasDerivAt_id t).const_sub x)).inv hw
      exact (this.congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp)
    rw [LaplaceIntegrals.intervalMoment, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi 0 2)]
    have h1 : x - 1 ≠ 0 := by linarith
    have h2 : x + 1 ≠ 0 := by linarith
    have h3 : x^2 - 1 ≠ 0 := by nlinarith
    have h4 : 1 + x ≠ 0 := by linarith
    norm_num
    field_simp
    ring

/-- `Q_n(x) = A(n,n+1)/2^{n+1}` for `x > 1`. -/
theorem LaplaceIntegrals.legendreQ_intervalMoment {x : ℝ} (hx : 1 < x) (n : ℕ) :
    legendreQ n x = LaplaceIntegrals.intervalMoment x n (n+1) / 2^(n+1) := by
  have hx1 : (x:ℂ)-1 ∈ slitPlane := LaplaceIntegrals.one_lt_mem hx
  have key : ∀ n : ℕ, legendreQ n x = LaplaceIntegrals.intervalMoment x n (n+1) / 2^(n+1) ∧
      legendreQ (n+1:ℕ) x = LaplaceIntegrals.intervalMoment x (n+1) (n+1+1) / 2^(n+1+1) := by
    intro n
    induction n with
    | zero =>
      have hQ0 : legendreQ 0 x = Real.log ((x+1)/(x-1)) / 2 := by
        rw [legendreQ_zero hx1, ofReal_log (div_pos (by linarith) (by linarith)).le]
        push_cast; ring
      refine ⟨by rw [Nat.cast_zero, hQ0, (LaplaceIntegrals.intervalMoment_base hx).1];
                 push_cast; ring, ?_⟩
      rw [zero_add, legendreQ_nat _ hx1]
      have := legendreP_nat 1 (one_add_mem_slitPlane_of_sub_one hx1)
      simp only [Nat.cast_one] at this ⊢
      rw [this, hQ0, LaplaceIntegrals.intervalMoment_diagonal hx 0,
          (LaplaceIntegrals.intervalMoment_base hx).1, (LaplaceIntegrals.intervalMoment_base hx).2]
      have h3 : (x:ℂ)^2 - 1 ≠ 0 := by
        rw [show (x:ℂ)^2-1 = ((x^2-1:ℝ):ℂ) by push_cast; ring]
        exact ofReal_ne_zero.2 (by nlinarith)
      simp [legendreQPoly, DLMF.OrthogonalPolynomials.legendrePolynomialP_one]
      field_simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := LaplaceIntegrals.legendreQ_nat_recurrence k hx1
      have hA := LaplaceIntegrals.intervalMoment_degree hx k
      have hk2 : (k:ℂ)+2 ≠ 0 := by norm_cast
      rw [ih.1, ih.2] at h
      apply mul_left_cancel₀ hk2
      rw [show k+1+1 = k+2 by ring, h]
      apply_fun ((↑) : ℝ → ℂ) at hA
      push_cast at hA ⊢
      rw [show k+1+1 = k+2 by ring, show k+2+1 = k+3 by ring]
      linear_combination -hA / (2:ℂ)^(k+3)
  exact (key n).1

/-- The real Laplace kernel `w(θ) = x + √(x²-1) cos θ`. -/
@[expose]
noncomputable def LaplaceIntegrals.laplaceKernel (x θ : ℝ) : ℝ := x + Real.sqrt (x^2-1) * Real.cos θ

/-- The defining equation of `laplaceKernel`. -/
theorem LaplaceIntegrals.laplaceKernel_def (x θ : ℝ) :
    laplaceKernel x θ = x + Real.sqrt (x^2-1) * Real.cos θ := rfl

/-- The moments `K(p,q) = ∫_0^π w^p sin^{2q}θ`. -/
@[expose]
noncomputable def LaplaceIntegrals.sineMoment (x : ℝ) (p q : ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..π, LaplaceIntegrals.laplaceKernel x θ ^ p * Real.sin θ ^ (2*q)

/-- The defining equation of `sineMoment`. -/
theorem LaplaceIntegrals.sineMoment_def (x : ℝ) (p q : ℕ) :
    sineMoment x p q = ∫ θ in (0:ℝ)..π, LaplaceIntegrals.laplaceKernel x θ ^ p * Real.sin θ ^ (2*q)
      :=
  rfl

/-- Continuity of the integrand of `LaplaceIntegrals.sineMoment`. -/
theorem LaplaceIntegrals.continuous_sineMoment (x : ℝ) (p q : ℕ) :
    Continuous fun θ => LaplaceIntegrals.laplaceKernel x θ ^ p * Real.sin θ ^ (2*q) := by
  unfold LaplaceIntegrals.laplaceKernel; fun_prop

/-- Derivative of the real Laplace kernel. -/
theorem LaplaceIntegrals.hasDerivAt_laplaceKernel (x θ : ℝ) :
    HasDerivAt (LaplaceIntegrals.laplaceKernel x) (-(Real.sqrt (x^2-1) * Real.sin θ)) θ := by
  unfold LaplaceIntegrals.laplaceKernel
  simpa using ((Real.hasDerivAt_cos θ).const_mul (Real.sqrt (x^2-1))).const_add x

/-- Integration by parts:
`(r+2q+3) K(r+1,q+1) = (r+1) x K(r,q+1) + (2q+1) K(r+1,q)`. -/
theorem LaplaceIntegrals.sineMoment_byParts_succ (x : ℝ) (r q : ℕ) :
    (r+2*q+3) * LaplaceIntegrals.sineMoment x (r+1) (q+1) =
        (r+1)*x*LaplaceIntegrals.sineMoment x r (q+1) +
      (2*q+1) * LaplaceIntegrals.sineMoment x (r+1) q := by
  have hd : ∀ θ, HasDerivAt
      (fun θ => LaplaceIntegrals.laplaceKernel x θ ^ (r+1) * (Real.sin θ ^ (2*q+1) * Real.cos θ))
      (-(r+2*q+3) * (LaplaceIntegrals.laplaceKernel x θ ^ (r+1) * Real.sin θ ^ (2*(q+1))) +
        (r+1)*x*(LaplaceIntegrals.laplaceKernel x θ ^ r * Real.sin θ ^ (2*(q+1))) +
        (2*q+1) * (LaplaceIntegrals.laplaceKernel x θ ^ (r+1) * Real.sin θ ^ (2*q))) θ := by
    intro θ
    have h1 := (LaplaceIntegrals.hasDerivAt_laplaceKernel x θ).pow (r+1)
    have h2 := ((Real.hasDerivAt_sin θ).pow (2*q+1)).mul (Real.hasDerivAt_cos θ)
    refine (h1.mul h2).congr_deriv ?_
    have hv : LaplaceIntegrals.laplaceKernel x θ = x + Real.sqrt (x^2-1) * Real.cos θ := rfl
    have hsc := Real.sin_sq_add_cos_sq θ
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.add_sub_cancel]
    generalize LaplaceIntegrals.laplaceKernel x θ = v at hv ⊢
    push_cast
    linear_combination ((r:ℝ)+1)*v^r*Real.sin θ^(2*q+2)*hv +
      (2*(q:ℝ)+1)*v^(r+1)*Real.sin θ^(2*q)*hsc
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun θ _ => hd θ) (by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((continuous_const.mul (LaplaceIntegrals.continuous_sineMoment x _ _)).add
        (continuous_const.mul (LaplaceIntegrals.continuous_sineMoment x _ _))).add
        (continuous_const.mul (LaplaceIntegrals.continuous_sineMoment x _ _)))
  have hc := fun p k : ℕ =>
      (LaplaceIntegrals.continuous_sineMoment x p k).intervalIntegrable (μ := volume) 0 π
  rw [intervalIntegral.integral_add (((hc _ _).const_mul _).add ((hc _ _).const_mul _))
    ((hc _ _).const_mul _), intervalIntegral.integral_add ((hc _ _).const_mul _)
    ((hc _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  simp only [Real.sin_pi, Real.sin_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_mul, mul_zero, sub_zero] at hint
  simp only [LaplaceIntegrals.sineMoment]
  linarith

/-- Integration by parts:
`(p+1) s² K(p,q+1) = (2q+1) (K(p+2,q) - x K(p+1,q))`, `s = √(x²-1)`. -/
theorem LaplaceIntegrals.sineMoment_byParts (x : ℝ) (p q : ℕ) :
    ((p:ℝ)+1) * Real.sqrt (x^2-1)^2 * LaplaceIntegrals.sineMoment x p (q+1) =
      (2*q+1) * (LaplaceIntegrals.sineMoment x (p+2) q - x *
          LaplaceIntegrals.sineMoment x (p+1) q) := by
  have hd : ∀ θ, HasDerivAt
      (fun θ => Real.sqrt (x^2-1) *
          (LaplaceIntegrals.laplaceKernel x θ ^ (p+1) * Real.sin θ ^ (2*q+1)))
      (-(((p:ℝ)+1) * Real.sqrt (x^2-1)^2) *
          (LaplaceIntegrals.laplaceKernel x θ ^ p * Real.sin θ ^ (2*(q+1))) +
        (2*q+1) * (LaplaceIntegrals.laplaceKernel x θ ^ (p+2) * Real.sin θ ^ (2*q)) -
        (2*q+1) * x * (LaplaceIntegrals.laplaceKernel x θ ^ (p+1) * Real.sin θ ^ (2*q))) θ := by
    intro θ
    have h1 := (LaplaceIntegrals.hasDerivAt_laplaceKernel x θ).pow (p+1)
    have h2 := (Real.hasDerivAt_sin θ).pow (2*q+1)
    refine ((h1.mul h2).const_mul (Real.sqrt (x^2-1))).congr_deriv ?_
    have hv : LaplaceIntegrals.laplaceKernel x θ = x + Real.sqrt (x^2-1) * Real.cos θ := rfl
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    generalize LaplaceIntegrals.laplaceKernel x θ = v at hv ⊢
    push_cast
    linear_combination (-(2*(q:ℝ)+1))*v^(p+1)*Real.sin θ^(2*q)*hv
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun θ _ => hd θ) (by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((continuous_const.mul (LaplaceIntegrals.continuous_sineMoment x _ _)).add
        (continuous_const.mul (LaplaceIntegrals.continuous_sineMoment x _ _))).sub
        (continuous_const.mul (LaplaceIntegrals.continuous_sineMoment x _ _)))
  have hc := fun p k : ℕ =>
      (LaplaceIntegrals.continuous_sineMoment x p k).intervalIntegrable (μ := volume) 0 π
  rw [intervalIntegral.integral_sub (((hc _ _).const_mul _).add ((hc _ _).const_mul _))
    ((hc _ _).const_mul _), intervalIntegral.integral_add ((hc _ _).const_mul _)
    ((hc _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  simp only [Real.sin_pi, Real.sin_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, mul_zero, sub_zero] at hint
  simp only [LaplaceIntegrals.sineMoment]
  linarith

/-- `K(r+2,0) - x K(r+1,0) = (r+1) s² K(r,1)`. -/
theorem LaplaceIntegrals.sineMoment_one (x : ℝ) (r : ℕ) :
    LaplaceIntegrals.sineMoment x (r+2) 0 - x * LaplaceIntegrals.sineMoment x (r+1) 0 = (r+1) *
        Real.sqrt (x^2-1)^2 *
        LaplaceIntegrals.sineMoment x r 1 := by
  have := LaplaceIntegrals.sineMoment_byParts x r 0
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul] at this
  linarith

/-- The constant `2^m m! (2m+p)! / ((2m)! p! π)` of DLMF 14.12.8 with `n = m+p`. -/
@[expose]
noncomputable def LaplaceIntegrals.sineMomentConst (m p : ℕ) : ℂ :=
  2^m*(m.factorial:ℂ)*(2*m+p).factorial/(((2*m).factorial:ℂ)*p.factorial*π)

/-- The defining equation of `sineMomentConst`. -/
theorem LaplaceIntegrals.sineMomentConst_def (m p : ℕ) :
    sineMomentConst m p = 2^m*(m.factorial:ℂ)*(2*m+p).factorial/(((2*m).factorial:ℂ)*p.factorial*π)
      :=
  rfl

/-- Ratio of consecutive constants `LaplaceIntegrals.sineMomentConst`. -/
theorem LaplaceIntegrals.sineMomentConst_succ (m p : ℕ) :
    LaplaceIntegrals.sineMomentConst (m+1) (p+1) * (2*m+1) =
        LaplaceIntegrals.sineMomentConst m (p+2) * (2*m+p+3) * (p+2) := by
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [LaplaceIntegrals.sineMomentConst]
  rw [show 2*(m+1)+(p+1) = 2*m+p+2+1 by ring, show 2*(m+1) = 2*m+1+1 by ring,
    show 2*m+(p+2) = 2*m+p+2 by ring, show p+2 = p+1+1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have n1 : (2*(m:ℂ)+1) ≠ 0 := by norm_cast
  have n2 : (2*(m:ℂ)+1+1) ≠ 0 := by norm_cast
  have n3 : (2*(m:ℂ)+1+1+1) ≠ 0 := by norm_cast
  have n4 : (2*(m:ℂ)+1+1+1+1) ≠ 0 := by norm_cast
  have n5 : ((p:ℂ)+1) ≠ 0 := by norm_cast
  have n6 : ((p:ℂ)+1+1) ≠ 0 := by norm_cast
  have n7 : ((m:ℂ)+1) ≠ 0 := by norm_cast
  have n8 : ((m:ℂ)+1+1) ≠ 0 := by norm_cast
  have f1 : ((2*m).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : (p.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f3 : ((m.factorial:ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (by apply_rules [mul_ne_zero]) (by apply_rules [mul_ne_zero])]
  ring

/-- Ratio of consecutive constants `LaplaceIntegrals.sineMomentConst`. -/
theorem LaplaceIntegrals.sineMomentConst_succ' (m p : ℕ) :
    LaplaceIntegrals.sineMomentConst (m+2) p * (2*m+3) =
        LaplaceIntegrals.sineMomentConst (m+1) (p+1) * (2*m+p+4) * (p+1) := by
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [LaplaceIntegrals.sineMomentConst]
  rw [show 2*(m+2)+p = 2*m+p+3+1 by ring, show 2*(m+1)+(p+1) = 2*m+p+3 by ring,
    show 2*(m+2) = 2*m+1+1+1+1 by ring, show 2*(m+1) = 2*m+1+1 by ring, show m+2 = m+1+1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have n1 : (2*(m:ℂ)+1) ≠ 0 := by norm_cast
  have n2 : (2*(m:ℂ)+1+1) ≠ 0 := by norm_cast
  have n3 : (2*(m:ℂ)+1+1+1) ≠ 0 := by norm_cast
  have n4 : (2*(m:ℂ)+1+1+1+1) ≠ 0 := by norm_cast
  have n5 : ((p:ℂ)+1) ≠ 0 := by norm_cast
  have n6 : ((p:ℂ)+1+1) ≠ 0 := by norm_cast
  have n7 : ((m:ℂ)+1) ≠ 0 := by norm_cast
  have n8 : ((m:ℂ)+1+1) ≠ 0 := by norm_cast
  have f1 : ((2*m).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : (p.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f3 : ((m.factorial:ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (by apply_rules [mul_ne_zero] <;> norm_cast)
    (by apply_rules [mul_ne_zero])]
  ring

/-- DLMF 14.12.8 in the form `P^m_{m+p}(x) = c s^m K(p,m)`. -/
theorem LaplaceIntegrals.associatedP_sineMoment {x : ℝ} (hx : 1 < x) (m p : ℕ) :
    associatedP ((m+p:ℕ):ℂ) m x = LaplaceIntegrals.sineMomentConst m p * (Real.sqrt (x^2-1):ℂ)^m *
        LaplaceIntegrals.sineMoment x p m := by
  have hx1 : ((x:ℂ)-1) ∈ slitPlane := LaplaceIntegrals.one_lt_mem hx
  set s := Real.sqrt (x^2-1) with hs_def
  have hs : (s:ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hb1 : legendreBranchPower 1 x = s := by
    rw [OrthogonalityIntegrals.legendreBranchPower_real _ hx, show (x:ℂ)^2-1 = ((x^2-1:ℝ):ℂ) by
        push_cast; ring,
      hs_def, Real.sqrt_eq_rpow, ofReal_cpow (by nlinarith)]
    push_cast; ring_nf
  have hbm : legendreBranchPower (-1) x * s = 1 := by
    rw [← hb1, legendreBranchPower_mul, neg_add_cancel]; simp [legendreBranchPower]
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h0 : ∀ k : ℕ, associatedP (k:ℂ) 0 x = LaplaceIntegrals.sineMoment x k 0 / π := fun k => by
    rw [associatedP_zero_order _ hx1, legendreP_laplace _ hx.le, LaplaceIntegrals.sineMoment,
      ← intervalIntegral.integral_ofReal]
    simp only [mul_zero, pow_zero, mul_one]
    rw [one_div_mul_eq_div]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [LaplaceIntegrals.laplaceKernel]
    rw [cpow_natCast, ofReal_pow]
  have hc0 : ∀ p : ℕ, LaplaceIntegrals.sineMomentConst 0 p = 1/π := fun p => by
    have := Nat.factorial_ne_zero p
    simp [LaplaceIntegrals.sineMomentConst]; field_simp
  have key : ∀ m : ℕ, (∀ p : ℕ, associatedP ((m+p:ℕ):ℂ) m x =
      LaplaceIntegrals.sineMomentConst m p * (s:ℂ)^m * LaplaceIntegrals.sineMoment x p m) ∧
          (∀ p : ℕ, associatedP ((m+1+p:ℕ):ℂ) (m+1:ℕ) x =
      LaplaceIntegrals.sineMomentConst (m+1) p * (s:ℂ)^(m+1) *
          LaplaceIntegrals.sineMoment x p (m+1)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun p => by rw [Nat.cast_zero, zero_add, h0, hc0]; simp; ring, fun p => ?_⟩
      have h7 := associatedP_order_degree_recurrence ((p+1:ℕ):ℂ) 0 hx1
      have hK := LaplaceIntegrals.sineMoment_one x p
      rw [hb1, zero_add, show ((p+1:ℕ):ℂ)+1 = ((p+2:ℕ):ℂ) by push_cast; ring, h0, h0] at h7
      apply mul_left_cancel₀ hs
      apply_fun ((↑) : ℝ → ℂ) at hK
      have hc1 : LaplaceIntegrals.sineMomentConst 1 p = ((p:ℂ)+1)*((p:ℂ)+2)/π := by
        simp only [LaplaceIntegrals.sineMomentConst]
        rw [show 2*1+p = p+1+1 by ring]
        simp only [Nat.factorial_succ]
        push_cast
        have := Nat.factorial_ne_zero p
        field_simp
        ring
      rw [show 0+1+p = p+1 by ring, hc1]
      have hss : (s:ℂ)^2 = (x:ℂ)^2-1 := by
        rw [← ofReal_pow, hs_def, Real.sq_sqrt (by nlinarith)]; push_cast; ring
      push_cast at hK h7 ⊢
      rw [← hs_def] at hK
      linear_combination h7 + ((p:ℂ)+2)/π * hK
    | succ k ih =>
      refine ⟨ih.2, fun p => ?_⟩
      have h6 := associatedP_order_recurrence ((k+1+1+p:ℕ):ℂ) (k:ℂ) hx1
      have e1 := ih.1 (p+2)
      have e2 := ih.2 (p+1)
      rw [show k+(p+2) = k+1+1+p by ring] at e1
      rw [show k+1+(p+1) = k+1+1+p by ring] at e2
      rw [show (k:ℂ)+1 = ((k+1:ℕ):ℂ) by push_cast; ring, e2,
        show (k:ℂ)+2 = ((k+1+1:ℕ):ℂ) by push_cast; ring, e1] at h6
      have hst := LaplaceIntegrals.sineMoment_byParts_succ x (p+1) k
      have hib := LaplaceIntegrals.sineMoment_byParts x p (k+1)
      have hr1 := LaplaceIntegrals.sineMomentConst_succ k p
      have hr2 := LaplaceIntegrals.sineMomentConst_succ' k p
      have h23 : (2*(k:ℂ)+3) ≠ 0 := by norm_cast
      apply mul_left_cancel₀ (mul_ne_zero h23 hs)
      apply_fun ((↑) : ℝ → ℂ) at hst hib
      push_cast at hst hib h6 hr1 hr2 ⊢
      rw [← hs_def] at hib
      simp only [show k+1+1 = k+2 by ring] at h6 hib hst ⊢
      linear_combination (2*(k:ℂ)+3)*(s:ℂ)*h6
        - 2*((k:ℂ)+1)*(2*k+3)*x*LaplaceIntegrals.sineMomentConst (k+1)
            (p+1)*(s:ℂ)^(k+1)*(LaplaceIntegrals.sineMoment x (p+1) (k+1):ℂ)*hbm
        - (2*(k:ℂ)+3)*(s:ℂ)^(k+1)*(LaplaceIntegrals.sineMoment x (p+2) k:ℂ)*hr1
        - (s:ℂ)^(k+3)*(LaplaceIntegrals.sineMoment x p (k+2):ℂ)*hr2
        - (2*(k:ℂ)+3)*LaplaceIntegrals.sineMomentConst (k+1) (p+1)*(s:ℂ)^(k+1)*hst
        - LaplaceIntegrals.sineMomentConst (k+1) (p+1)*(s:ℂ)^(k+1)*((p:ℂ)+2*k+4)*hib
  exact (key m).1 p

end DLMF.Legendre
