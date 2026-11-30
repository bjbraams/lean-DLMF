/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Hypergeometric.Derivatives
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Chebyshev identities and Jacobi derivatives

Contiguous and trigonometric identities of the Chebyshev polynomials of the third and fourth
kinds `V_n`, `W_n`, parameter shifts of Laguerre polynomials, and the Jacobi derivative formulas
DLMF 18.9.15 and 18.9.17.

## Main results

* `chebyshevV_cos`, `chebyshevW_cos`: the trigonometric forms DLMF 18.5.3 and 18.5.4.
* `chebyshevV_contiguous`, `chebyshevV_mul_one_add`, `chebyshevW_contiguous`: relations with
  `T_n` (DLMF 18.9.11–18.9.12).
* `chebyshevT_quadratic`, `chebyshevU_quadratic`: quadratic transformations DLMF 18.7.17–18.7.18.
* `chebyshevV_reflection`, `chebyshevW_reflection`: reflection (DLMF Table 18.6.1).
* `laguerrePolynomialL_raise_parameter`, `laguerrePolynomialL_mul_argument`: DLMF 18.9.13 and
  18.9.14.
* `jacobi_derivative`, `jacobi_lowering_derivative`: DLMF 18.9.15 and 18.9.17.

-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The sum of consecutive Chebyshev polynomials of the third kind (DLMF 18.9.11): `chebyshevV (n +
1) x + chebyshevV n x = 2 * (Chebyshev.T ℂ (n + 1)).eval x`. -/
@[dlmf 18.9.E11]
theorem chebyshevV_contiguous (n : ℕ) (x : ℂ) :
    chebyshevV (n + 1) x + chebyshevV n x = 2 * (Chebyshev.T ℂ (n + 1)).eval x := by
  have hraise := jacobi_raise_beta (α := -1 / 2) (β := -1 / 2) (by norm_num) n x
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at hraise
  unfold chebyshevV
  have hT := chebyshevT_eq_jacobi (n + 1) x
  push_cast at hT
  rw [hT, jacobiPolynomialP_one, jacobiPolynomialP_one,
    jacobiPolynomialP_one, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, pochhammer_succ,
    Nat.factorial_succ]
  have hp : pochhammer (1 / 2 : ℂ) n ≠ 0 := pochhammer_half_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hh : ((1 / 2 : ℂ) + n) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h12 : (1 + 2 * (n : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  push_cast
  field_simp
  simp only [neg_div] at hraise
  linear_combination (-2 : ℂ) * hraise

/-- The sum of consecutive Chebyshev polynomials of the first kind in terms of `V_n` (DLMF 18.9.12):
`(Chebyshev.T ℂ (n + 1)).eval x + (Chebyshev.T ℂ n).eval x = (1 + x) * chebyshevV n x`. -/
@[dlmf 18.9.E12]
theorem chebyshevV_mul_one_add (n : ℕ) (x : ℂ) :
    (Chebyshev.T ℂ (n + 1)).eval x + (Chebyshev.T ℂ n).eval x = (1 + x) * chebyshevV n x := by
  have hraise := jacobi_raise_degree_beta (α := -1 / 2) (β := -1 / 2) (by norm_num) n x
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at hraise
  unfold chebyshevV
  have hT := chebyshevT_eq_jacobi (n + 1) x
  push_cast at hT
  rw [hT, chebyshevT_eq_jacobi, jacobiPolynomialP_one,
    jacobiPolynomialP_one, jacobiPolynomialP_one,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, pochhammer_succ, Nat.factorial_succ]
  have hp : pochhammer (1 / 2 : ℂ) n ≠ 0 := pochhammer_half_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hh : ((1 / 2 : ℂ) + n) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h12 : (1 + 2 * (n : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  push_cast
  field_simp
  simp only [neg_div] at hraise
  linear_combination (-2 : ℂ) * hraise

/-- The trigonometric form of the Chebyshev polynomials of the third kind (DLMF 18.5.3): `chebyshevV
n (cos θ) * cos (θ / 2) = cos ((n + 1 / 2) * θ)`. -/
@[dlmf 18.5.E3]
theorem chebyshevV_cos (n : ℕ) (θ : ℂ) :
    chebyshevV n (cos θ) * cos (θ / 2) = cos ((n + 1 / 2) * θ) := by
  induction n with
  | zero =>
    simp only [chebyshevV, jacobiPolynomialP_zero, div_one, Nat.cast_zero, zero_add, one_mul]
    ring_nf
  | succ n ih =>
    have hV : chebyshevV (n + 1) (cos θ) =
        2 * (Chebyshev.T ℂ (n + 1)).eval (cos θ) - chebyshevV n (cos θ) := by
      linear_combination chebyshevV_contiguous n (cos θ)
    have hT : (Chebyshev.T ℂ (n + 1)).eval (cos θ) = cos (((n : ℂ) + 1) * θ) := by
      have := Polynomial.Chebyshev.T_complex_cos θ ((n + 1 : ℕ) : ℤ)
      push_cast at this ⊢
      exact this
    have hsum := Complex.cos_add_cos (((n : ℂ) + 1 + 1 / 2) * θ) (((n : ℂ) + 1 / 2) * θ)
    rw [show (((n : ℂ) + 1 + 1 / 2) * θ + ((n : ℂ) + 1 / 2) * θ) / 2 = ((n : ℂ) + 1) * θ by ring,
      show (((n : ℂ) + 1 + 1 / 2) * θ - ((n : ℂ) + 1 / 2) * θ) / 2 = θ / 2 by ring] at hsum
    push_cast
    rw [hV, hT]
    linear_combination -hsum - ih

/-- The companion of 18.9.5 raising `α`:
`(2n+α+β+3) P^{(α,β)}_{n+1} = (n+α+β+2) P^{(α+1,β)}_{n+1} - (n+β+1) P^{(α+1,β)}_n`. -/
theorem jacobi_raise_alpha {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (2 * n + α + β + 3) * jacobiPolynomialP α β (n + 1) x =
      (n + α + β + 2) * jacobiPolynomialP (α + 1) β (n + 1) x - (n + β + 1)
          * jacobiPolynomialP (α + 1) β n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (2 * n + α + β + 3) * jacobiPolynomialP α β (n + 1) x) =
      fun x => (n + α + β + 2) * jacobiPolynomialP (α + 1) β (n + 1) x -
        (n + β + 1) * jacobiPolynomialP (α + 1) β n x := by
    refine eq_of_eqOn_half_shift_disk (by intro x _; fun_prop) (by intro x _; fun_prop) ?_
    intro x hx
    have hrel := DLMF.Hypergeometric.contiguous_c_pair (a := -((n : ℂ) + 1))
      (b := (n : ℂ) + 1 + α + β + 1) (c := α + 1) hc hx
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hP0 : jacobiPolynomialP α β (n + 1) x * ((n + 1) * n.factorial) =
        (α + 1) * pochhammer (α + 1 + 1) n *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1 + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [pochhammer_succ_left, Nat.factorial_succ]
      push_cast
      field_simp
    have hP1 : jacobiPolynomialP (α + 1) β (n + 1) x * ((n + 1) * n.factorial) =
        pochhammer (α + 1 + 1) n * (α + 1 + 1 + n) *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1 + α + β + 1 + 1) (α + 1 + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [pochhammer_succ, Nat.factorial_succ]
      push_cast
      rw [show (n : ℂ) + 1 + (α + 1) + β + 1 = (n : ℂ) + 1 + α + β + 1 + 1 by ring]
      field_simp
    have hP2 : jacobiPolynomialP (α + 1) β n x * ((n + 1) * n.factorial) =
        pochhammer (α + 1 + 1) n * (n + 1) *
          ₂F₁ (-((n : ℂ) + 1) + 1) ((n : ℂ) + 1 + α + β + 1) (α + 1 + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [show (n : ℂ) + (α + 1) + β + 1 = (n : ℂ) + 1 + α + β + 1 by ring,
        show -(n : ℂ) = -((n : ℂ) + 1) + 1 by ring]
      field_simp
    have hM : ((n : ℂ) + 1) * n.factorial ≠ 0 := mul_ne_zero hn1 hf
    apply mul_right_cancel₀ hM
    linear_combination (2 * n + α + β + 3) * hP0 - (n + α + β + 2) * hP1 + (n + β + 1) * hP2 +
      (pochhammer (α + 1 + 1) n) * hrel
  exact congrFun key x

/-- `(3/2)_n ≠ 0`. -/
theorem pochhammer_three_half_ne_zero (n : ℕ) : pochhammer (3 / 2 : ℂ) n ≠ 0 :=
  pochhammer_ne_zero_of_not_neg_nat (fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) n

/-- `W_{n+1} - W_n = 2 T_{n+1}`, the fourth-kind companion of 18.9.11. -/
theorem chebyshevW_contiguous (n : ℕ) (x : ℂ) :
    chebyshevW (n + 1) x - chebyshevW n x = 2 * (Chebyshev.T ℂ (n + 1)).eval x := by
  have hraise := jacobi_raise_alpha (α := -1 / 2) (β := -1 / 2) (by norm_num) n x
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at hraise
  unfold chebyshevW
  have hT := chebyshevT_eq_jacobi (n + 1) x
  push_cast at hT
  rw [hT, jacobiPolynomialP_one, jacobiPolynomialP_one, jacobiPolynomialP_one,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    pochhammer_succ (3 / 2 : ℂ) n, pochhammer_succ_left (1 / 2 : ℂ) n,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, Nat.factorial_succ]
  have hp : pochhammer (3 / 2 : ℂ) n ≠ 0 := pochhammer_three_half_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hh : ((3 / 2 : ℂ) + n) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h32 : (3 + 2 * (n : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  push_cast
  field_simp
  simp only [neg_div] at hraise
  linear_combination (-2 * (3 + 2 * (n : ℂ))) * hraise

/-- The trigonometric form of the Chebyshev polynomials of the fourth kind (DLMF 18.5.4):
`chebyshevW n (cos θ) * sin (θ / 2) = sin ((n + 1 / 2) * θ)`. -/
@[dlmf 18.5.E4]
theorem chebyshevW_cos (n : ℕ) (θ : ℂ) :
    chebyshevW n (cos θ) * sin (θ / 2) = sin ((n + 1 / 2) * θ) := by
  induction n with
  | zero =>
    simp only [chebyshevW, jacobiPolynomialP_zero, div_one, Nat.cast_zero, mul_zero,
        zero_add, one_mul]
    ring_nf
  | succ n ih =>
    have hW : chebyshevW (n + 1) (cos θ) =
        2 * (Chebyshev.T ℂ (n + 1)).eval (cos θ) + chebyshevW n (cos θ) := by
      linear_combination chebyshevW_contiguous n (cos θ)
    have hT : (Chebyshev.T ℂ (n + 1)).eval (cos θ) = cos (((n : ℂ) + 1) * θ) := by
      have := Polynomial.Chebyshev.T_complex_cos θ ((n + 1 : ℕ) : ℤ)
      push_cast at this ⊢
      exact this
    have hdiff := Complex.sin_sub_sin (((n : ℂ) + 1 + 1 / 2) * θ) (((n : ℂ) + 1 / 2) * θ)
    rw [show (((n : ℂ) + 1 + 1 / 2) * θ + ((n : ℂ) + 1 / 2) * θ) / 2 = ((n : ℂ) + 1) * θ by ring,
      show (((n : ℂ) + 1 + 1 / 2) * θ - ((n : ℂ) + 1 / 2) * θ) / 2 = θ / 2 by ring] at hdiff
    push_cast
    rw [hW, hT]
    linear_combination ih - hdiff

/-- Quadratic transformation from `T_{2n+1}` to the Chebyshev polynomials of the third kind (DLMF
18.7.18): `(Chebyshev.T ℂ (2 * n + 1)).eval x = x * chebyshevV n (2 * x ^ 2 - 1)`. -/
@[dlmf 18.7.E18]
theorem chebyshevT_quadratic (n : ℕ) (x : ℂ) :
    (Chebyshev.T ℂ (2 * n + 1)).eval x = x * chebyshevV n (2 * x ^ 2 - 1) := by
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective x
  have hT : (Chebyshev.T ℂ (2 * n + 1)).eval (cos θ) = cos ((2 * (n : ℂ) + 1) * θ) := by
    have := Polynomial.Chebyshev.T_complex_cos θ ((2 * n + 1 : ℕ) : ℤ)
    push_cast at this ⊢
    exact this
  have hV := chebyshevV_cos n (2 * θ)
  rw [Complex.cos_two_mul, show 2 * θ / 2 = θ by ring] at hV
  rw [hT, show (2 * (n : ℂ) + 1) * θ = ((n : ℂ) + 1 / 2) * (2 * θ) by ring, ← hV]
  ring

/-- `sin θ ≠ 0` when `cos θ ≠ ±1`. -/
theorem sin_ne_zero_of_cos_ne {θ : ℂ} (h1 : cos θ ≠ 1) (h2 : cos θ ≠ -1) : sin θ ≠ 0 := by
  intro h
  have hsc := Complex.sin_sq_add_cos_sq θ
  rw [h] at hsc
  have : (cos θ - 1) * (cos θ + 1) = 0 := by linear_combination hsc
  rcases mul_eq_zero.mp this with h3 | h3
  · exact h1 (by linear_combination h3)
  · exact h2 (by linear_combination h3)

/-- `sin (θ/2) ≠ 0` when `cos θ ≠ 1`. -/
theorem sin_half_ne_zero_of_cos_ne_one {θ : ℂ} (h1 : cos θ ≠ 1) : sin (θ / 2) ≠ 0 := by
  intro h
  apply h1
  have hsc := Complex.sin_sq_add_cos_sq (θ / 2)
  rw [h] at hsc
  rw [show θ = 2 * (θ / 2) by ring, Complex.cos_two_mul]
  linear_combination 2 * hsc

/-- Quadratic transformation from `U_{2n}` to the Chebyshev polynomials of the fourth kind (DLMF
18.7.17): `(Chebyshev.U ℂ (2 * n)).eval x = chebyshevW n (2 * x ^ 2 - 1)`. -/
@[dlmf 18.7.E17]
theorem chebyshevU_quadratic (n : ℕ) (x : ℂ) :
    (Chebyshev.U ℂ (2 * n)).eval x = chebyshevW n (2 * x ^ 2 - 1) := by
  have hne : jacobiPolynomialP (1 / 2) (-1 / 2) n 1 ≠ 0 :=
      jacobiPolynomialP_one_ne_zero (by norm_num) n
  have key : (fun x : ℂ => (Chebyshev.U ℂ (2 * n)).eval x) =
      fun x => chebyshevW n (2 * x ^ 2 - 1) := by
    refine DLMF.Hypergeometric.eq_of_analyticOnNhd_univ_of_eqOn ?_ ?_
      (isOpen_ne.inter isOpen_ne : IsOpen {x : ℂ | x ≠ 1 ∧ x ≠ -1})
      ⟨0, by norm_num, by exact (by norm_num : (0 : ℂ) ≠ -1)⟩ ?_
    · exact (Polynomial.differentiable _).differentiableOn.analyticOnNhd isOpen_univ
    · intro x _
      unfold chebyshevW
      have h1 : AnalyticAt ℂ
          (fun x : ℂ => jacobiPolynomialP (1 / 2) (-1 / 2) n (2 * x ^ 2 - 1)) x :=
        (analyticAt_jacobiPolynomialP _ _ n _).comp (f := fun x : ℂ => 2 * x ^ 2 - 1) (by fun_prop)
      exact AnalyticAt.fun_div (f := fun x : ℂ => (2 * (n : ℂ) + 1) *
        jacobiPolynomialP (1 / 2) (-1 / 2) n (2 * x ^ 2 - 1))
            (g := fun _ => jacobiPolynomialP (1 / 2) (-1 / 2) n 1)
        (x := x) (analyticAt_const.mul h1) analyticAt_const hne
    intro x hx
    obtain ⟨θ, rfl⟩ := Complex.cos_surjective x
    have hs : sin θ ≠ 0 := sin_ne_zero_of_cos_ne hx.1 hx.2
    have hU : (Chebyshev.U ℂ (2 * n)).eval (cos θ) * sin θ = sin ((2 * (n : ℂ) + 1) * θ) := by
      have := Polynomial.Chebyshev.U_complex_cos θ ((2 * n : ℕ) : ℤ)
      push_cast at this ⊢
      exact this
    have hW := chebyshevW_cos n (2 * θ)
    rw [Complex.cos_two_mul, show 2 * θ / 2 = θ by ring,
      show ((n : ℂ) + 1 / 2) * (2 * θ) = (2 * (n : ℂ) + 1) * θ by ring] at hW
    exact mul_right_cancel₀ hs (hU.trans hW.symm)
  exact congrFun key x

/-- Reflection between the Chebyshev polynomials of the third and fourth kinds (DLMF Table 18.6.1):
`chebyshevV n (-x) = (-1 : ℂ) ^ n * chebyshevW n x`. -/
@[dlmf 18.6.T1]
theorem chebyshevV_reflection (n : ℕ) (x : ℂ) :
    chebyshevV n (-x) = (-1 : ℂ) ^ n * chebyshevW n x := by
  have hneV : jacobiPolynomialP (-1 / 2) (1 / 2) n 1 ≠ 0 :=
      jacobiPolynomialP_one_ne_zero (by norm_num) n
  have hneW : jacobiPolynomialP (1 / 2) (-1 / 2) n 1 ≠ 0 :=
      jacobiPolynomialP_one_ne_zero (by norm_num) n
  have key : (fun x : ℂ => chebyshevV n (-x)) = fun x => (-1 : ℂ) ^ n * chebyshevW n x := by
    refine DLMF.Hypergeometric.eq_of_analyticOnNhd_univ_of_eqOn ?_ ?_
      (isOpen_ne : IsOpen {x : ℂ | x ≠ 1}) ⟨0, by norm_num⟩ ?_
    · intro x _
      unfold chebyshevV
      have h1 : AnalyticAt ℂ (fun x : ℂ => jacobiPolynomialP (-1 / 2) (1 / 2) n (-x)) x :=
        (analyticAt_jacobiPolynomialP _ _ n _).comp (f := fun x : ℂ => -x) (by fun_prop)
      exact AnalyticAt.fun_div (f := fun x : ℂ => jacobiPolynomialP (-1 / 2) (1 / 2) n (-x))
        (g := fun _ => jacobiPolynomialP (-1 / 2) (1 / 2) n 1) (x := x) h1 analyticAt_const hneV
    · intro x _
      unfold chebyshevW
      exact analyticAt_const.mul (AnalyticAt.fun_div (f := fun x : ℂ => (2 * (n : ℂ) + 1) *
        jacobiPolynomialP (1 / 2) (-1 / 2) n x)
            (g := fun _ => jacobiPolynomialP (1 / 2) (-1 / 2) n 1) (x := x)
        (analyticAt_const.mul (analyticAt_jacobiPolynomialP _ _ n x)) analyticAt_const hneW)
    intro x hx
    obtain ⟨θ, rfl⟩ := Complex.cos_surjective x
    have hs : sin (θ / 2) ≠ 0 := sin_half_ne_zero_of_cos_ne_one hx
    have hV := chebyshevV_cos n ((Real.pi : ℂ) - θ)
    rw [Complex.cos_pi_sub] at hV
    have h1 : cos (((Real.pi : ℂ) - θ) / 2) = sin (θ / 2) := by
      rw [show ((Real.pi : ℂ) - θ) / 2 = (Real.pi : ℂ) / 2 - θ / 2 by ring,
        Complex.cos_pi_div_two_sub]
    have hcos : cos ((n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
      rw [show (n : ℂ) * (Real.pi : ℂ) = ((n * Real.pi : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      push_cast
      ring
    have hsin : sin ((n : ℂ) * (Real.pi : ℂ)) = 0 := by
      rw [show (n : ℂ) * (Real.pi : ℂ) = ((n * Real.pi : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_nat_mul_pi]
      push_cast
      ring
    have h2 : cos (((n : ℂ) + 1 / 2) * ((Real.pi : ℂ) - θ)) =
        (-1 : ℂ) ^ n * sin (((n : ℂ) + 1 / 2) * θ) := by
      rw [show ((n : ℂ) + 1 / 2) * ((Real.pi : ℂ) - θ) =
          ((n : ℂ) * Real.pi + (Real.pi : ℂ) / 2) - ((n : ℂ) + 1 / 2) * θ by ring,
        Complex.cos_sub, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two, hcos, hsin]
      ring
    have hW := chebyshevW_cos n θ
    rw [h1, h2, ← hW, ← mul_assoc] at hV
    exact mul_right_cancel₀ hs hV
  exact congrFun key x

/-- Reflection between the Chebyshev polynomials of the fourth and third kinds (DLMF Table 18.6.1):
`chebyshevW n (-x) = (-1 : ℂ) ^ n * chebyshevV n x`. -/
@[dlmf 18.6.T1]
theorem chebyshevW_reflection (n : ℕ) (x : ℂ) :
    chebyshevW n (-x) = (-1 : ℂ) ^ n * chebyshevV n x := by
  have h := chebyshevV_reflection n (-x)
  rw [neg_neg] at h
  have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  rw [h, ← mul_assoc, hsq, one_mul]

/-- Contiguous relation raising the Laguerre parameter, for `Re α > -1` (DLMF 18.9.13):
`laguerrePolynomialL α (n + 1) x = laguerrePolynomialL (α + 1) (n + 1) x - laguerrePolynomialL
(α + 1) n x`. -/
@[dlmf 18.9.E13]
theorem laguerrePolynomialL_raise_parameter {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    laguerrePolynomialL α (n + 1) x = laguerrePolynomialL (α + 1) (n + 1) x -
        laguerrePolynomialL (α + 1) n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hb : ∀ k : ℕ, α + 1 + 1 - 1 ≠ -(k : ℂ) := by simpa using hc
  have hc1 : ∀ k : ℕ, α + 1 + 1 ≠ -(k : ℂ) := by simpa using not_neg_nat_add_nat hc 1
  have hM := DLMF.Confluent.kummerM_contiguous_a_b (a := -((n + 1 : ℕ) : ℂ)) hb (z := x)
  rw [show α + 1 + 1 - 1 = α + 1 by ring,
    show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at hM
  have hP : pochhammer (α + 1 + 1) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc1 n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [laguerrePolynomialL]
  rw [pochhammer_succ_left (α + 1) n, pochhammer_succ (α + 1 + 1) n, Nat.factorial_succ n]
  push_cast at hM ⊢
  field_simp
  linear_combination hM

/-- Contiguous relation for `x L_n^{(α + 1)}`, for `Re α > -1` (DLMF 18.9.14): `x *
laguerrePolynomialL (α + 1) n x = -(n + 1) * laguerrePolynomialL α (n + 1) x + (n + α + 1) *
laguerrePolynomialL α n x`. -/
@[dlmf 18.9.E14]
theorem laguerrePolynomialL_mul_argument {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    x * laguerrePolynomialL (α + 1) n x = -(n + 1) * laguerrePolynomialL α (n + 1) x + (n + α + 1)
        * laguerrePolynomialL α n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hc0 : α + 1 ≠ 0 := by simpa using hc 0
  have hM := DLMF.Confluent.kummerM_contiguous_shift_a (a := -(n : ℂ)) hc (z := x)
  rw [show -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) by push_cast; ring] at hM
  have hQ : pochhammer (α + 1) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hrel : (α + 1) * pochhammer (α + 1 + 1) n = pochhammer (α + 1) n * (α + 1 + n) := by
    rw [← pochhammer_succ_left, pochhammer_succ]
  have hX : pochhammer (α + 1 + 1) n = pochhammer (α + 1) n * (α + 1 + n) / (α + 1) := by
    rw [eq_div_iff hc0]; linear_combination hrel
  simp only [laguerrePolynomialL]
  rw [pochhammer_succ (α + 1) n, Nat.factorial_succ n, hX]
  push_cast at hM ⊢
  field_simp
  linear_combination (-(α + 1 + (n : ℂ))) * hM

/-- Differentiating a terminating Gauss series is valid throughout the complex plane. -/
theorem deriv_gauss_neg_nat_succ (n : ℕ) (b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) :
    deriv (₂F₁ (-((n + 1 : ℕ) : ℂ)) b c) = fun z =>
      (-((n + 1 : ℕ) : ℂ) * b / c) * ₂F₁ (-(n : ℂ)) (b + 1) (c + 1) z := by
  funext z
  have hd := (hasFPowerSeriesOnBall_gauss_neg_nat (n + 1) b c).deriv_ofScalars.hasSum_mul_pow
    (z := z) (by simp)
  have hs := ((hasFPowerSeriesOnBall_gauss_neg_nat n (b + 1) (c + 1)).hasSum_mul_pow
    (z := z) (by simp)).mul_left (-((n + 1 : ℕ) : ℂ) * b / c)
  simp_rw [gaussHypergeometricCoeff_shift hc] at hd
  rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at hd
  simp only [mul_assoc] at hd hs
  exact hd.unique hs

/-- The derivative of a Jacobi polynomial is a Jacobi polynomial with both parameters raised, for
`Re α > -1` (DLMF 18.9.15): `deriv (jacobiPolynomialP α β (n + 1)) x = (n + α + β + 2) / 2 *
jacobiPolynomialP (α + 1) (β + 1) n x`. -/
@[dlmf 18.9.E15]
theorem jacobi_derivative {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    deriv (jacobiPolynomialP α β (n + 1)) x = (n + α + β + 2) / 2 *
        jacobiPolynomialP (α + 1) (β + 1) n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hc0 : α + 1 ≠ 0 := by simpa using hc 0
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have he : jacobiPolynomialP α β (n + 1) = fun z => pochhammer (α + 1) (n + 1) /
      ((n + 1).factorial : ℂ) *
      ₂F₁ (-((n + 1 : ℕ) : ℂ)) ((n + 1 : ℕ) + α + β + 1) (α + 1) ((1 - z) / 2) := rfl
  rw [he]
  simp only [deriv_const_mul_field', deriv_half_shift, deriv_gauss_neg_nat_succ n _ hc]
  rw [jacobiPolynomialP, pochhammer_succ_left, Nat.factorial_succ]
  push_cast
  rw [show (n : ℂ) + 1 + α + β + 1 + 1 = n + (α + 1) + (β + 1) + 1 by ring]
  field_simp
  ring

/-- The derivative of a Jacobi polynomial on the disk `‖(1-x)/2‖ < 1`, from 15.5.1 and the
chain rule. -/
theorem hasDerivAt_jacobiPolynomialP {α β : ℂ} (hα : -1 < α.re) (n : ℕ) {x : ℂ}
    (hx : ‖(1 - x) / 2‖ < 1) :
    HasDerivAt (jacobiPolynomialP α β n)
      (pochhammer (α + 1) n / n.factorial * (-(n : ℂ) * ((n : ℂ) + α + β + 1) / (α + 1) *
        ₂F₁ (-(n : ℂ) + 1) ((n : ℂ) + α + β + 1 + 1) (α + 1 + 1) ((1 - x) / 2) * (-1 / 2))) x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hF := hasDerivAt_ordinaryHypergeometric (a := -(n : ℂ)) (b := (n : ℂ) + α + β + 1) hc hx
  have hin : HasDerivAt (fun x : ℂ => (1 - x) / 2) (-1 / 2) x :=
    ((hasDerivAt_id' x).const_sub 1).div_const 2
  exact (hF.comp x hin).const_mul (pochhammer (α + 1) n / n.factorial)

/-- Lowering differentiation formula for Jacobi polynomials, for `Re α > -1` (DLMF 18.9.17): `(2 * n
+ α + β + 2) * (1 - x ^ 2) * deriv (jacobiPolynomialP α β (n + 1)) x = (n + 1) * (α - β - (2 * n
+ α + β + 2) * x) * jacobiPolynomialP α β (n + 1) x + 2 * (n + α + 1) * (n + β + 1) *
jacobiPolynomialP α β n x`. -/
@[dlmf 18.9.E17]
theorem jacobi_lowering_derivative {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (2 * n + α + β + 2) * (1 - x ^ 2) * deriv (jacobiPolynomialP α β (n + 1)) x =
      (n + 1) * (α - β - (2 * n + α + β + 2) * x) * jacobiPolynomialP α β (n + 1) x +
      2 * (n + α + 1) * (n + β + 1) * jacobiPolynomialP α β n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (2 * n + α + β + 2) * (1 - x ^ 2) *
      deriv (jacobiPolynomialP α β (n + 1)) x) =
      fun x => (n + 1) * (α - β - (2 * n + α + β + 2) * x) * jacobiPolynomialP α β (n + 1) x +
        2 * (n + α + 1) * (n + β + 1) * jacobiPolynomialP α β n x := by
    refine eq_of_eqOn_half_shift_disk ?_ (by intro x _; fun_prop) ?_
    · intro x _
      have hd : AnalyticAt ℂ (deriv (jacobiPolynomialP α β (n + 1))) x :=
        (analyticOnNhd_jacobiPolynomialP α β (n + 1)).deriv x (Set.mem_univ x)
      fun_prop
    intro x hx
    have hrel := DLMF.Hypergeometric.contiguous_jacobi_lowering (a := -((n : ℂ) + 1))
      (b := (n : ℂ) + 1 + α + β + 1) (c := α + 1) hc hx
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hD : (-((n : ℂ) + 1) - 1) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hrel' := (mul_eq_zero.mp hrel).resolve_left hD
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hc0 : (α + 1) ≠ 0 := by simpa using hc 0
    have hP1 : jacobiPolynomialP α β (n + 1) x * ((n + 1) * n.factorial * (α + 1)) =
        pochhammer (α + 1) n * (α + 1 + n) * (α + 1) *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1 + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [pochhammer_succ, Nat.factorial_succ]
      push_cast
      field_simp
    have hP0 : jacobiPolynomialP α β n x * ((n + 1) * n.factorial * (α + 1)) =
        pochhammer (α + 1) n * ((n + 1) * (α + 1)) *
          ₂F₁ (-((n : ℂ) + 1) + 1) ((n : ℂ) + 1 + α + β + 1 - 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [show (n : ℂ) + 1 + α + β + 1 - 1 = (n : ℂ) + α + β + 1 by ring,
        show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring]
      field_simp
    have hDd : deriv (jacobiPolynomialP α β (n + 1)) x * ((n + 1) * n.factorial * (α + 1)) =
        pochhammer (α + 1) n * (α + 1 + n) *
            (-((n : ℂ) + 1) * ((n : ℂ) + 1 + α + β + 1)) * (-1 / 2) *
          ₂F₁ (-((n : ℂ) + 1) + 1) ((n : ℂ) + 1 + α + β + 1 + 1) (α + 1 + 1) ((1 - x) / 2) := by
      rw [(hasDerivAt_jacobiPolynomialP hα (n + 1) hx).deriv, pochhammer_succ, Nat.factorial_succ]
      push_cast
      field_simp
    have hM : ((n : ℂ) + 1) * n.factorial * (α + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hn1 hf) hc0
    apply mul_right_cancel₀ hM
    linear_combination ((2 * n + α + β + 2) * (1 - x ^ 2)) * hDd -
      ((n + 1) * (α - β - (2 * n + α + β + 2) * x)) * hP1 -
      (2 * (n + α + 1) * (n + β + 1)) * hP0 + (pochhammer (α + 1) n) * hrel'
  exact congrFun key x

end DLMF.OrthogonalPolynomials

end
end
