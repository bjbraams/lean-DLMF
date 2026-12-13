/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.SimplePoleCoefficients
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Real simple-pole coefficient dependence and convergent tails

Continuous order dependence gives local uniformity on compact order intervals.
Differentiated decay at either real infinity gives the finite coefficient limits
and weighted variations needed by the endpoint error theorem.
Source: Olver, *Asymptotics and Special Functions*, Chapter 12,
§5, pp. 447–448, together with the differentiated-tail criterion of Chapter 11 §7.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology Asymptotics ContDiff

namespace ODE

/-- The first derivative-series coefficient after removing the known Frobenius
power: `C_0=A_0`, `C_(s+1)=A_(s+1)+2*z*B_s'-2*nu*B_s`.
Olver, Chapter 12, §5, p. 448, by differentiation of (2.09). -/
def simplePoleDerivativeCoefficient (ν : ℂ) (A B : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => A 0
  | n + 1 => fun x => A (n + 1) x + 2 * x * deriv (B n) x - 2 * ν * B n x

/-- The defining two cases of the derivative-series coefficient. -/
theorem simplePoleDerivativeCoefficient_def (ν : ℂ) (A B : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :
    simplePoleDerivativeCoefficient ν A B n x = match n with
    | 0 => A 0 x
    | s + 1 => A (s + 1) x + 2 * x * deriv (B s) x - 2 * ν * B s x := by
  cases n <;> rfl

/-- The other derivative coefficient is `2*A_s'+B_s`.
Olver, Chapter 12, §5, p. 448, by differentiation of (2.09). -/
def simplePoleDerivativeCompanion (A B : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  2 * deriv (A n) x + B n x

/-- The defining derivative companion. -/
theorem simplePoleDerivativeCompanion_def (A B : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :
    simplePoleDerivativeCompanion A B n x = 2 * deriv (A n) x + B n x := rfl

/-- Multiplying a polynomial-type sum by the variable shifts its coefficients. -/
theorem mul_sum_range_eq_sum_shift (ν : ℂ) (g : ℕ → ℂ) (M : ℕ) (hg : g M = 0) :
    ν * ∑ k ∈ Finset.range (M + 1), ν ^ k * g k =
      ∑ k ∈ Finset.range (M + 1), ν ^ k * (if k = 0 then 0 else g (k - 1)) := by
  conv_rhs => rw [Finset.sum_range_succ']
  conv_lhs => rw [Finset.sum_range_succ, hg, mul_zero, add_zero, Finset.mul_sum]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A finite sum is unchanged by extending its range over vanishing terms. -/
theorem sum_range_eq_of_forall_le {f : ℕ → ℂ} {m m' : ℕ} (hm : m ≤ m')
    (hf : ∀ k, m ≤ k → f k = 0) :
    ∑ k ∈ Finset.range m', f k = ∑ k ∈ Finset.range m, f k := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hm) fun k _ hk => ?_).symm
  exact hf k (by simpa using hk)

/-- Iterated derivatives of a finite linear combination of real-analytic functions on an
open set. -/
theorem iteratedDeriv_sum_mul_eq {D : Set ℝ} (hD : IsOpen D) {f : ℕ → ℝ → ℂ}
    (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ) :
    ∀ s, ∀ x ∈ D, iteratedDeriv s (fun z => ∑ k ∈ Finset.range M, c k * f k z) x =
      ∑ k ∈ Finset.range M, c k * iteratedDeriv s (f k) x := by
  intro s
  induction s with
  | zero => intro x _; simp only [iteratedDeriv_zero]
  | succ s ih =>
    intro x hx
    have hev : iteratedDeriv s (fun z => ∑ k ∈ Finset.range M, c k * f k z) =ᶠ[𝓝 x]
        fun y => ∑ k ∈ Finset.range M, c k * iteratedDeriv s (f k) y :=
      Filter.eventually_of_mem (hD.mem_nhds hx) ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : ∀ k ∈ Finset.range M, DifferentiableAt ℝ (fun y => c k * iteratedDeriv s (f k) y) x :=
      fun k _ => by
        rw [iteratedDeriv_eq_iterate]
        exact ((((hf k).contDiffAt (hD.mem_nhds hx)).analyticAt.iterated_deriv
          s).differentiableAt).const_mul _
    rw [deriv_fun_sum hd]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_const_mul _ _, iteratedDeriv_succ]
    rw [iteratedDeriv_eq_iterate]
    exact (((hf k).contDiffAt (hD.mem_nhds hx)).analyticAt.iterated_deriv s).differentiableAt

section Construction

variable {D : Set ℝ} {ψ : ℝ → ℂ}

/-- The derivative of a real-analytic function on an open set is real analytic there. -/
private theorem contDiffOn_omega_deriv (hD : IsOpen D) {a : ℝ → ℂ}
    (ha : ContDiffOn ℝ ω a D) : ContDiffOn ℝ ω (deriv a) D :=
  ha.deriv_of_isOpen hD (by simp)

/-- A real-analytic function on an open set is differentiable at each of its points. -/
private theorem differentiableAt_of_contDiffOn_omega (hD : IsOpen D) {a : ℝ → ℂ}
    (ha : ContDiffOn ℝ ω a D) {z : ℝ} (hz : z ∈ D) : DifferentiableAt ℝ a z :=
  ((ha z hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)

/-- The weighted ray primitive of exponent `α > -1` of real-analytic data on an open
star-shaped set is real analytic there. -/
private theorem contDiffOn_omega_weightedRayPrimitive (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {H : ℝ → ℂ} {α : ℝ} (hα : -1 < α)
    (hH : ContDiffOn ℝ ω H D) :
    ContDiffOn ℝ ω (MeasureTheory.weightedRayPrimitive α H) D := by
  have ha : AnalyticOnNhd ℝ H D := fun z hz =>
    (hH.contDiffAt (hD.mem_nhds hz)).analyticAt
  exact fun z hz => (MeasureTheory.analyticOnNhd_weightedRayPrimitive_real
    hα hD hstar ha z hz).contDiffAt.contDiffWithinAt

/-- A finite linear combination of real-analytic functions is real analytic. -/
private theorem contDiffOn_sum_mul {f : ℕ → ℝ → ℂ} (hf : ∀ k, ContDiffOn ℝ ω (f k) D)
    (c : ℕ → ℂ) (M : ℕ) :
    ContDiffOn ℝ ω (fun z => ∑ k ∈ Finset.range M, c k * f k z) D :=
  ContDiffOn.sum fun k _ => contDiffOn_const.mul (hf k)

/-- The derivative of a finite linear combination of real-analytic functions. -/
private theorem deriv_sum_mul_eq (hD : IsOpen D) {f : ℕ → ℝ → ℂ}
    (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ) {x : ℝ} (hx : x ∈ D) :
    deriv (fun z => ∑ k ∈ Finset.range M, c k * f k z) x =
      ∑ k ∈ Finset.range M, c k * deriv (f k) x := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_sum_mul_eq hD hf c M 1 x hx

/-- The second derivative of a finite linear combination of real-analytic functions. -/
private theorem deriv_deriv_sum_mul_eq (hD : IsOpen D) {f : ℕ → ℝ → ℂ}
    (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ) {x : ℝ} (hx : x ∈ D) :
    deriv (deriv (fun z => ∑ k ∈ Finset.range M, c k * f k z)) x =
      ∑ k ∈ Finset.range M, c k * deriv (deriv (f k)) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    iteratedDeriv_sum_mul_eq hD hf c M 2 x hx

/-- Every derivative in `z` of a polynomial `∑ ν^k f_k(z)` with real-analytic coefficients
is jointly continuous in `(ν, z)`. -/
private theorem continuousOn_iteratedDeriv_sum_pow_mul (hD : IsOpen D) {f : ℕ → ℝ → ℂ}
    (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (M s : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      iteratedDeriv s (fun z => ∑ k ∈ Finset.range M, (p.1 : ℂ) ^ k * f k z) p.2)
      (univ ×ˢ D) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ =>
      ∑ k ∈ Finset.range M, (p.1 : ℂ) ^ k * iteratedDeriv s (f k) p.2) (univ ×ˢ D) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine ((Complex.continuous_ofReal.comp continuous_fst).pow k).continuousOn.mul ?_
    intro p hp
    have hx : p.2 ∈ D := hp.2
    have ha := ((hf k).contDiffAt (hD.mem_nhds hx)).analyticAt.iterated_deriv s
    rw [← iteratedDeriv_eq_iterate] at ha
    exact (ha.continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  refine hc.congr fun p hp => ?_
  exact iteratedDeriv_sum_mul_eq hD hf (fun k => (p.1 : ℂ) ^ k) M s p.2 hp.2

namespace SimplePoleConstruction

/-- The index shift of a coefficient family: `0` at index `0` and `a (k - 1)` at `k ≥ 1`
(multiplication of the generating polynomial by the order). -/
private def shift (a : ℕ → ℝ → ℂ) (k : ℕ) : ℝ → ℂ := if k = 0 then 0 else a (k - 1)

/-- The `ν^k` coefficient of `B_n`, obtained from the coefficients `a` of `A_n` by solving
the first recurrence with the weighted primitive of exponent `-1/2`. -/
private def coefficientB (ψ : ℝ → ℂ) (a : ℕ → ℝ → ℂ) (k : ℕ) (z : ℝ) : ℂ :=
  -deriv (a k) z + MeasureTheory.weightedRayPrimitive (-1 / 2)
    (fun w => ψ w * a k w - (1 / 2) * deriv (a k) w - deriv (shift a k) w) z

/-- The `ν^k` coefficient of `A_(n+1)`, obtained from the coefficients `a` of `A_n` by
solving the second recurrence with the weighted primitive of exponent `0`. -/
private def nextCoefficientA (ψ : ℝ → ℂ) (a : ℕ → ℝ → ℂ) (k : ℕ) (z : ℝ) : ℂ :=
  (z : ℂ) * MeasureTheory.weightedRayPrimitive 0 (fun w => ψ w * coefficientB ψ a k w -
    (w : ℂ) * deriv (deriv (coefficientB ψ a k)) w - deriv (coefficientB ψ a k) w +
      deriv (shift (coefficientB ψ a) k) w) z

/-- The `ν^k` coefficient of `A_n`, starting from `A_0 = 1`. -/
private def coefficientA (ψ : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ := fun n =>
  Nat.rec (fun k (_ : ℝ) => if k = 0 then (1 : ℂ) else 0)
    (fun _ a => nextCoefficientA ψ a) n

/-- The polynomial `A_n(ν, z) = ∑ ν^k a_k(z)`. -/
private def seriesA (ψ : ℝ → ℂ) (ν : ℝ) (n : ℕ) : ℝ → ℂ := fun z =>
  ∑ k ∈ Finset.range (2 * n + 3), (ν : ℂ) ^ k * coefficientA ψ n k z

/-- The polynomial `B_n(ν, z) = ∑ ν^k b_k(z)`. -/
private def seriesB (ψ : ℝ → ℂ) (ν : ℝ) (n : ℕ) : ℝ → ℂ := fun z =>
  ∑ k ∈ Finset.range (2 * n + 3), (ν : ℂ) ^ k * coefficientB ψ (coefficientA ψ n) k z

/-- The recursion step of the `A` coefficients. -/
private theorem coefficientA_succ (n : ℕ) :
    coefficientA ψ (n + 1) = nextCoefficientA ψ (coefficientA ψ n) := rfl

/-- The shifted family of real-analytic functions is real analytic. -/
private theorem contDiffOn_shift {a : ℕ → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ω (a k) D)
    (k : ℕ) : ContDiffOn ℝ ω (shift a k) D := by
  simp only [shift]
  split_ifs
  · exact contDiffOn_const
  · exact ha _

/-- The derivative of the shifted family is the shifted derivative. -/
private theorem deriv_shift (a : ℕ → ℝ → ℂ) (k : ℕ) (z : ℝ) :
    deriv (shift a k) z = if k = 0 then 0 else deriv (a (k - 1)) z := by
  simp only [shift]
  split_ifs
  · exact deriv_const z 0
  · rfl

/-- The shifted family vanishes at `k` if the family vanishes at `k - 1` for `k ≥ 1`. -/
private theorem shift_eq_zero (a : ℕ → ℝ → ℂ) (k : ℕ) (h : 1 ≤ k → a (k - 1) = 0) :
    shift a k = 0 := by
  simp only [shift]
  split_ifs with hk
  · rfl
  · exact h (by omega)

/-- The weighted ray primitive of the zero function vanishes. -/
private theorem weightedRayPrimitive_zero_fun (α : ℝ) :
    MeasureTheory.weightedRayPrimitive α (fun _ : ℝ => (0 : ℂ)) = 0 := by
  funext z
  simp [MeasureTheory.weightedRayPrimitive]

/-- The `B` coefficient vanishes when the `A` coefficient and its shift vanish. -/
private theorem coefficientB_eq_zero (a : ℕ → ℝ → ℂ) (k : ℕ) (h1 : a k = 0)
    (h2 : shift a k = 0) : coefficientB ψ a k = 0 := by
  funext z
  simp only [coefficientB, h1, h2, deriv_zero, Pi.zero_apply, mul_zero, sub_zero,
    weightedRayPrimitive_zero_fun, neg_zero, add_zero]

/-- The next `A` coefficient vanishes when the `B` coefficient and its shift vanish. -/
private theorem nextCoefficientA_eq_zero (a : ℕ → ℝ → ℂ) (k : ℕ)
    (h1 : coefficientB ψ a k = 0) (h2 : shift (coefficientB ψ a) k = 0) :
    nextCoefficientA ψ a k = 0 := by
  funext z
  simp only [nextCoefficientA, h1, h2, deriv_zero, Pi.zero_apply, mul_zero, sub_zero,
    weightedRayPrimitive_zero_fun, add_zero]

variable (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hψ : ContDiffOn ℝ ω ψ D)
include hD hstar hψ

/-- The `B` coefficients of real-analytic `A` coefficients are real analytic. -/
private theorem contDiffOn_coefficientB {a : ℕ → ℝ → ℂ}
    (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) : ContDiffOn ℝ ω (coefficientB ψ a k) D := by
  have hH : ContDiffOn ℝ ω (fun w => ψ w * a k w - (1 / 2) * deriv (a k) w -
      deriv (shift a k) w) D :=
    ((hψ.mul (ha k)).sub (contDiffOn_const.mul (contDiffOn_omega_deriv hD (ha k)))).sub
      (contDiffOn_omega_deriv hD (contDiffOn_shift ha k))
  exact (contDiffOn_omega_deriv hD (ha k)).neg.add
    (contDiffOn_omega_weightedRayPrimitive hD hstar (by norm_num) hH)

/-- The data integrated to form the next `A` coefficient are real analytic. -/
private theorem contDiffOn_nextCoefficientA_integrand {a : ℕ → ℝ → ℂ}
    (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) :
    ContDiffOn ℝ ω (fun w => ψ w * coefficientB ψ a k w -
      (w : ℂ) * deriv (deriv (coefficientB ψ a k)) w - deriv (coefficientB ψ a k) w +
        deriv (shift (coefficientB ψ a) k) w) D := by
  have hb := contDiffOn_coefficientB hD hstar hψ ha
  exact (((hψ.mul (hb k)).sub (Complex.ofRealCLM.contDiff.contDiffOn.mul
    (contDiffOn_omega_deriv hD (contDiffOn_omega_deriv hD (hb k))))).sub
      (contDiffOn_omega_deriv hD (hb k))).add
        (contDiffOn_omega_deriv hD (contDiffOn_shift hb k))

/-- The next `A` coefficients of real-analytic `A` coefficients are real analytic. -/
private theorem contDiffOn_nextCoefficientA {a : ℕ → ℝ → ℂ}
    (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) :
    ContDiffOn ℝ ω (nextCoefficientA ψ a k) D :=
  Complex.ofRealCLM.contDiff.contDiffOn.mul (contDiffOn_omega_weightedRayPrimitive hD hstar
    (by norm_num) (contDiffOn_nextCoefficientA_integrand hD hstar hψ ha k))

/-- The `ν^k` coefficient of the first recurrence: `B` solves it for given `A`. -/
private theorem coefficientB_equation {a : ℕ → ℝ → ℂ}
    (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) {z : ℝ} (hz : z ∈ D) :
    (z : ℂ) * deriv (deriv (a k)) z + deriv (a k) z + deriv (shift a k) z - ψ z * a k z +
      (z : ℂ) * deriv (coefficientB ψ a k) z + coefficientB ψ a k z / 2 = 0 := by
  let H := fun w => ψ w * a k w - (1 / 2) * deriv (a k) w - deriv (shift a k) w
  let I := MeasureTheory.weightedRayPrimitive (-1 / 2) H
  have hH : ContDiffOn ℝ ω H D :=
    ((hψ.mul (ha k)).sub (contDiffOn_const.mul (contDiffOn_omega_deriv hD (ha k)))).sub
      (contDiffOn_omega_deriv hD (contDiffOn_shift ha k))
  have hI := contDiffOn_omega_weightedRayPrimitive hD hstar
    (by norm_num : -1 < (-1 / 2 : ℝ)) hH
  have hBd : deriv (coefficientB ψ a k) z = -deriv (deriv (a k)) z + deriv I z :=
    ((differentiableAt_of_contDiffOn_omega hD (contDiffOn_omega_deriv hD (ha k))
      hz).hasDerivAt.neg.add (differentiableAt_of_contDiffOn_omega hD hI hz).hasDerivAt).deriv
  have he : (z : ℂ) * deriv I z + (1 / 2 : ℂ) * I z = H z := by
    by_cases hz0 : z = 0
    · subst z
      dsimp only [I]
      rw [MeasureTheory.weightedRayPrimitive_zero (by norm_num : -1 < (-1 / 2 : ℝ))]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.real_smul]
      norm_num
      ring
    · have he := MeasureTheory.weightedRayPrimitive_differential_equation
        (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hH.continuousOn hz hz0
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at he
      simp only [Complex.real_smul] at he
      push_cast at he
      exact he
  rw [hBd]
  dsimp only [coefficientB, I, H] at he ⊢
  linear_combination he

/-- The `ν^k` coefficient of the second recurrence: the next `A` solves it for given `B`. -/
private theorem nextCoefficientA_equation {a : ℕ → ℝ → ℂ}
    (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) {z : ℝ} (hz : z ∈ D) :
    deriv (nextCoefficientA ψ a k) z + (z : ℂ) * deriv (deriv (coefficientB ψ a k)) z +
      deriv (coefficientB ψ a k) z - deriv (shift (coefficientB ψ a) k) z -
        ψ z * coefficientB ψ a k z = 0 := by
  let H := fun w => ψ w * coefficientB ψ a k w -
    (w : ℂ) * deriv (deriv (coefficientB ψ a k)) w - deriv (coefficientB ψ a k) w +
      deriv (shift (coefficientB ψ a) k) w
  let I := MeasureTheory.weightedRayPrimitive 0 H
  have hH : ContDiffOn ℝ ω H D := contDiffOn_nextCoefficientA_integrand hD hstar hψ ha k
  have hI := contDiffOn_omega_weightedRayPrimitive hD hstar (by norm_num : -1 < (0 : ℝ)) hH
  have hTd : deriv (nextCoefficientA ψ a k) z = I z + (z : ℂ) * deriv I z := by
    rw [show nextCoefficientA ψ a k = fun w : ℝ => (w : ℂ) * I w from rfl]
    simpa only [Pi.mul_def, id_eq, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id z).ofReal_comp).mul
        (differentiableAt_of_contDiffOn_omega hD hI hz).hasDerivAt).deriv
  have he : (z : ℂ) * deriv I z + I z = H z := by
    by_cases hz0 : z = 0
    · subst z
      dsimp only [I]
      rw [MeasureTheory.weightedRayPrimitive_zero (by norm_num : -1 < (0 : ℝ))]
      norm_num
    · have he := MeasureTheory.weightedRayPrimitive_differential_equation
        (by norm_num : -1 < (0 : ℝ)) hD hstar hH.continuousOn hz hz0
      simpa only [zero_add, one_smul, Complex.real_smul] using he
  rw [hTd]
  dsimp only [H] at he
  linear_combination he

/-- All `A` coefficients are real analytic. -/
private theorem contDiffOn_coefficientA : ∀ n k, ContDiffOn ℝ ω (coefficientA ψ n k) D := by
  intro n
  induction n with
  | zero => intro k; exact contDiffOn_const
  | succ n ih => exact contDiffOn_nextCoefficientA hD hstar hψ ih

omit hD hstar hψ in
/-- The polynomial `A_n` has degree at most `2n` in `ν` and `B_n` degree at most `2n + 1`:
the coefficients `a_k` of `A_n` vanish for `k ≥ 2n + 1`, and `b_(k+1)` vanishes there. -/
private theorem coefficientA_eq_zero_and_coefficientB_eq_zero :
    ∀ n k, 2 * n + 1 ≤ k →
      coefficientA ψ n k = 0 ∧ coefficientB ψ (coefficientA ψ n) (k + 1) = 0 := by
  intro n
  induction n with
  | zero =>
    have h0 : ∀ k, 1 ≤ k → coefficientA ψ 0 k = 0 := fun k hk => by
      funext z
      simp [coefficientA, show k ≠ 0 by omega]
    intro k hk
    exact ⟨h0 k (by omega), coefficientB_eq_zero _ _ (h0 (k + 1) (by omega))
      (shift_eq_zero _ _ fun _ => h0 _ (by omega))⟩
  | succ n ih =>
    have hA : ∀ k, 2 * n + 3 ≤ k → coefficientA ψ (n + 1) k = 0 := fun k hk => by
      rw [coefficientA_succ]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact nextCoefficientA_eq_zero _ _ (ih k' (by omega)).2
        (shift_eq_zero _ _ fun _ => by
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          simpa using (ih k'' (by omega)).2)
    intro k hk
    exact ⟨hA k (by omega), coefficientB_eq_zero _ _ (hA (k + 1) (by omega))
      (shift_eq_zero _ _ fun _ => hA _ (by omega))⟩

/-- All `B` coefficients are real analytic. -/
private theorem contDiffOn_coefficientB_coefficientA (n : ℕ) :
    ∀ k, ContDiffOn ℝ ω (coefficientB ψ (coefficientA ψ n) k) D :=
  contDiffOn_coefficientB hD hstar hψ (contDiffOn_coefficientA hD hstar hψ n)

/-- The polynomials `A_n, B_n` satisfy the first simple-pole recurrence. -/
private theorem seriesA_first_recurrence (ν : ℝ) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    (algebraMap ℝ ℂ z) * deriv (deriv (seriesA ψ ν n)) z +
      ((ν : ℂ) + 1) * deriv (seriesA ψ ν n) z - ψ z * seriesA ψ ν n z +
        (algebraMap ℝ ℂ z) * deriv (seriesB ψ ν n) z + seriesB ψ ν n z / 2 = 0 := by
  have ha := contDiffOn_coefficientA hD hstar hψ n
  have hb := contDiffOn_coefficientB_coefficientA hD hstar hψ n
  delta seriesA seriesB
  simp only [Complex.coe_algebraMap]
  rw [deriv_deriv_sum_mul_eq hD ha (fun k => (ν : ℂ) ^ k) _ hz,
    deriv_sum_mul_eq hD ha (fun k => (ν : ℂ) ^ k) _ hz,
    deriv_sum_mul_eq hD hb (fun k => (ν : ℂ) ^ k) _ hz]
  set a := coefficientA ψ n
  have hE : ∑ k ∈ Finset.range (2 * n + 3), (ν : ℂ) ^ k *
      ((z : ℂ) * deriv (deriv (a k)) z + deriv (a k) z + deriv (shift a k) z - ψ z * a k z +
        (z : ℂ) * deriv (coefficientB ψ a k) z + coefficientB ψ a k z / 2) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [coefficientB_equation hD hstar hψ ha k hz, mul_zero]
  have hS : ∑ k ∈ Finset.range (2 * n + 3), ((ν : ℂ) * ((ν : ℂ) ^ k * deriv (a k) z) -
      (ν : ℂ) ^ k * deriv (shift a k) z) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero]
    simp only [deriv_shift]
    exact mul_sum_range_eq_sum_shift _ (fun k => deriv (a k) z) (2 * n + 2)
      (by simp only [a, (coefficientA_eq_zero_and_coefficientB_eq_zero n (2 * n + 2)
        (by omega)).1, deriv_zero, Pi.zero_apply])
  calc _ = ∑ k ∈ Finset.range (2 * n + 3), ((ν : ℂ) ^ k *
      ((z : ℂ) * deriv (deriv (a k)) z + deriv (a k) z + deriv (shift a k) z - ψ z * a k z +
        (z : ℂ) * deriv (coefficientB ψ a k) z + coefficientB ψ a k z / 2) +
      ((ν : ℂ) * ((ν : ℂ) ^ k * deriv (a k) z) - (ν : ℂ) ^ k * deriv (shift a k) z)) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [Finset.sum_add_distrib, hE, hS, add_zero]

/-- The polynomials `A_(n+1), B_n` satisfy the second simple-pole recurrence. -/
private theorem seriesA_second_recurrence (ν : ℝ) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    deriv (seriesA ψ ν (n + 1)) z + (algebraMap ℝ ℂ z) * deriv (deriv (seriesB ψ ν n)) z +
      (1 - (ν : ℂ)) * deriv (seriesB ψ ν n) z - ψ z * seriesB ψ ν n z = 0 := by
  have ha := contDiffOn_coefficientA hD hstar hψ n
  have hb := contDiffOn_coefficientB_coefficientA hD hstar hψ n
  set b := coefficientB ψ (coefficientA ψ n)
  have hbz : ∀ k, 2 * n + 2 ≤ k → b k = 0 := fun k hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact (coefficientA_eq_zero_and_coefficientB_eq_zero n k' (by omega)).2
  have hle : 2 * n + 3 ≤ 2 * (n + 1) + 3 := by omega
  delta seriesA seriesB
  simp only [Complex.coe_algebraMap]
  rw [deriv_sum_mul_eq hD (contDiffOn_coefficientA hD hstar hψ (n + 1))
      (fun k => (ν : ℂ) ^ k) _ hz, deriv_deriv_sum_mul_eq hD hb (fun k => (ν : ℂ) ^ k) _ hz,
    deriv_sum_mul_eq hD hb (fun k => (ν : ℂ) ^ k) _ hz]
  have e1 := sum_range_eq_of_forall_le hle (f := fun k => (ν : ℂ) ^ k *
    deriv (deriv (b k)) z) fun k hk => by simp [hbz k (by omega)]
  have e2 := sum_range_eq_of_forall_le hle (f := fun k => (ν : ℂ) ^ k *
    deriv (b k) z) fun k hk => by simp [hbz k (by omega)]
  have e3 := sum_range_eq_of_forall_le hle (f := fun k => (ν : ℂ) ^ k *
    b k z) fun k hk => by simp [hbz k (by omega)]
  rw [← e1, ← e2, ← e3]
  have hE : ∑ k ∈ Finset.range (2 * (n + 1) + 3), (ν : ℂ) ^ k *
      (deriv (nextCoefficientA ψ (coefficientA ψ n) k) z + (z : ℂ) * deriv (deriv (b k)) z +
        deriv (b k) z - deriv (shift b k) z - ψ z * b k z) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [nextCoefficientA_equation hD hstar hψ ha k hz, mul_zero]
  have hS : ∑ k ∈ Finset.range (2 * (n + 1) + 3), ((ν : ℂ) ^ k * deriv (shift b k) z -
      (ν : ℂ) * ((ν : ℂ) ^ k * deriv (b k) z)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero]
    simp only [deriv_shift]
    exact (mul_sum_range_eq_sum_shift _ (fun k => deriv (b k) z) (2 * n + 4)
      (by simp only [hbz (2 * n + 4) (by omega), deriv_zero, Pi.zero_apply])).symm
  calc _ = ∑ k ∈ Finset.range (2 * (n + 1) + 3), ((ν : ℂ) ^ k *
      (deriv (nextCoefficientA ψ (coefficientA ψ n) k) z + (z : ℂ) * deriv (deriv (b k)) z +
        deriv (b k) z - deriv (shift b k) z - ψ z * b k z) +
      ((ν : ℂ) ^ k * deriv (shift b k) z - (ν : ℂ) * ((ν : ℂ) ^ k * deriv (b k) z))) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [coefficientA_succ]; ring
    _ = 0 := by rw [Finset.sum_add_distrib, hE, hS, add_zero]

end SimplePoleConstruction

end Construction

open SimplePoleConstruction in
/-- For a real-analytic `ψ` (`ContDiffOn ℝ ω`), the coefficient construction is
continuous in the real order, jointly with the variable and with each variable
derivative. Its constants are fixed by
`A_0(0)=1,A_s(0)=0` for positive `s`. Olver, Chapter 12, §5.2, p. 448. -/
theorem exists_jointly_continuous_simplePole_coefficients {D : Set ℝ}
    (hD : IsOpen D) (hstar : StarConvex ℝ 0 D)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ ω ψ D) :
    ∃ A B : ℝ → ℕ → ℝ → ℂ,
      (∀ ν : ℝ, IsSimplePoleCoefficientSequence ψ ν (A ν) (B ν) D ∧
        ∀ n, A ν n 0 = if n = 0 then 1 else 0) ∧
      ∀ n s : ℕ,
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv s (A p.1 n) p.2) (univ ×ˢ D) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv s (B p.1 n) p.2) (univ ×ˢ D) := by
  have hA := contDiffOn_coefficientA hD hstar hψ
  have hB := contDiffOn_coefficientB_coefficientA hD hstar hψ
  refine ⟨seriesA ψ, seriesB ψ, fun ν => ⟨⟨hψ, fun n => contDiffOn_sum_mul (hA n) _ _,
    fun n => contDiffOn_sum_mul (hB n) _ _, fun z _ => ?_,
    fun n z hz => seriesA_first_recurrence hD hstar hψ ν n hz,
    fun n z hz => seriesA_second_recurrence hD hstar hψ ν n hz⟩, fun n => ?_⟩,
    fun n s => ⟨continuousOn_iteratedDeriv_sum_pow_mul hD (hA n) _ s,
      continuousOn_iteratedDeriv_sum_pow_mul hD (hB n) _ s⟩⟩
  · simp [seriesA, coefficientA]
  · cases n with
    | zero => simp [seriesA, coefficientA]
    | succ n => simp [seriesA, coefficientA_succ, nextCoefficientA]

/-- The differentiated tail condition yields limits of both function and
actual derivative-series coefficients, as well as finite weighted B variation.
Both real infinities are covered by the sign. Olver, Chapter 12,
§5, pp. 447–448, and Chapter 11 §7, pp. 411–412. -/
theorem exists_simplePole_coefficient_tail_limits
    {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ} {ν : ℂ}
    (hcoeff : IsSimplePoleCoefficientSequence ψ ν A B D)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hDtail : ∀ᶠ x : ℝ in comap (fun x : ℝ => σ * x) atTop, x ∈ D)
    (hdecay : ∀ s : ℕ, iteratedDeriv s ψ =O[comap (fun x : ℝ => σ * x) atTop]
      (fun x : ℝ => |x| ^ (-(s : ℝ) - 1 / 2 - δ))) (n : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ {x : ℝ | R ≤ σ * x} ⊆ D ∧
      BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
        {x : ℝ | R ≤ σ * x} ∧
      ∃ a b : ℂ,
        Tendsto (A n) (comap (fun x : ℝ => σ * x) atTop) (𝓝 a) ∧
        Tendsto (simplePoleDerivativeCoefficient ν A B n)
          (comap (fun x : ℝ => σ * x) atTop) (𝓝 a) ∧
        Tendsto (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
          (comap (fun x : ℝ => σ * x) atTop) (𝓝 b) ∧
        Tendsto (fun x : ℝ => (Real.sqrt |x| : ℂ) * simplePoleDerivativeCompanion A B n x)
          (comap (fun x : ℝ => σ * x) atTop) (𝓝 b) := by
  sorry

end ODE
