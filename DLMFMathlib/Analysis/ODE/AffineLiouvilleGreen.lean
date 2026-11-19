/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenExpansion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Liouville–Green expansions with an affine parameter term

The equation is `W''=(u^2+u*phi+psi)W`. The actual finite remainder functions
and the exact truncation residual distinguish the three source variations.
The comparison solutions have constant Wronskian `-2`, and the quantitative error
retains both the lower bound for `|u+phi/2|` and the derivative weight.
Coefficient primitives use TauCeti's `IsSimplyConnected.filledHull_subset` and
`Contour.isExactOn_of_filledHull_subset`, with arbitrary prescribed integration constants.
Source: Olver, *Asymptotics and Special Functions*, Chapter 10,
Theorem 9.1, pp. 382–386.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Real BigOperators Topology

namespace Complex

/-- The analytic coefficient recursion for an affine-parameter LG equation.
Prescribing values at one point fixes all integration constants. Olver,
Chapter 10, §9, pp. 382–383. -/
def IsAffineLiouvilleGreenCoefficientSequence (φ : ℂ → ℂ)
    (ψ A : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ φ D ∧ (∀ n, AnalyticOnNhd ℂ (ψ n) D) ∧
    (∀ n, AnalyticOnNhd ℂ (A n) D) ∧ (∀ z ∈ D, A 0 z = 1) ∧
    ∀ s z, z ∈ D → 2 * deriv (A (s + 1)) z =
      (∑ j ∈ Finset.range (s + 1), ψ j z * A (s - j) z) -
        deriv (deriv (A s)) z - φ z * deriv (A s) z -
          (deriv φ z / 2 + φ z ^ 2 / 4) * A s z

/-- The explicit analytic hypotheses and coefficient recurrence. -/
theorem isAffineLiouvilleGreenCoefficientSequence_iff (φ : ℂ → ℂ)
    (ψ A : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsAffineLiouvilleGreenCoefficientSequence φ ψ A D ↔
      AnalyticOnNhd ℂ φ D ∧ (∀ n, AnalyticOnNhd ℂ (ψ n) D) ∧
        (∀ n, AnalyticOnNhd ℂ (A n) D) ∧ (∀ z ∈ D, A 0 z = 1) ∧
        ∀ s z, z ∈ D → 2 * deriv (A (s + 1)) z =
          (∑ j ∈ Finset.range (s + 1), ψ j z * A (s - j) z) -
            deriv (deriv (A s)) z - φ z * deriv (A s) z -
              (deriv φ z / 2 + φ z ^ 2 / 4) * A s z := Iff.rfl

/-- Construct affine coefficient data from the displayed analytic recursion. -/
theorem IsAffineLiouvilleGreenCoefficientSequence.mk
    {φ : ℂ → ℂ} {ψ A : ℕ → ℂ → ℂ} {D : Set ℂ}
    (hφ : AnalyticOnNhd ℂ φ D) (hψ : ∀ n, AnalyticOnNhd ℂ (ψ n) D)
    (hA : ∀ n, AnalyticOnNhd ℂ (A n) D) (hzero : ∀ z ∈ D, A 0 z = 1)
    (hrec : ∀ s z, z ∈ D → 2 * deriv (A (s + 1)) z =
      (∑ j ∈ Finset.range (s + 1), ψ j z * A (s - j) z) -
        deriv (deriv (A s)) z - φ z * deriv (A s) z -
          (deriv φ z / 2 + φ z ^ 2 / 4) * A s z) :
    IsAffineLiouvilleGreenCoefficientSequence φ ψ A D := ⟨hφ, hψ, hA, hzero, hrec⟩

-- Retain the original public base-point membership hypothesis.
set_option linter.unusedVariables false in
/-- Every prescribed sequence of integration constants produces analytic affine
LG coefficients on a simply connected domain. Olver, Chapter 10, §9, p. 383. -/
theorem exists_affineLiouvilleGreenCoefficientSequence {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) {b : ℂ} (hb : b ∈ D)
    {φ : ℂ → ℂ} {ψ : ℕ → ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ D)
    (hψ : ∀ n, AnalyticOnNhd ℂ (ψ n) D) (initial : ℕ → ℂ) :
    ∃ A : ℕ → ℂ → ℂ, IsAffineLiouvilleGreenCoefficientSequence φ ψ A D ∧
      ∀ n, A (n + 1) b = initial n := by
  classical
  let X := {a : ℂ → ℂ // AnalyticOnNhd ℂ a D}
  let one : X := ⟨fun _ => 1, analyticOnNhd_const⟩
  have hHull := hsc.filledHull_subset hD
  have hstep (n : ℕ) (a : ℕ → X) :
      ∃ v : X, v.1 b = initial n ∧ ∀ z ∈ D,
        2 * deriv v.1 z = (∑ j ∈ Finset.range (n + 1), ψ j z * (a (n - j)).1 z) -
          deriv (deriv (a n).1) z - φ z * deriv (a n).1 z -
            (deriv φ z / 2 + φ z ^ 2 / 4) * (a n).1 z := by
    let H := fun z => ((∑ j ∈ Finset.range (n + 1), ψ j z * (a (n - j)).1 z) -
      deriv (deriv (a n).1) z - φ z * deriv (a n).1 z -
        (deriv φ z / 2 + φ z ^ 2 / 4) * (a n).1 z) / 2
    have hsum : AnalyticOnNhd ℂ
        (fun z => ∑ j ∈ Finset.range (n + 1), ψ j z * (a (n - j)).1 z) D :=
      fun z hz => Finset.analyticAt_fun_sum _ fun j _ =>
        (hψ j z hz).fun_mul ((a (n - j)).2 z hz)
    have hH : AnalyticOnNhd ℂ H D :=
      (((hsum.sub (a n).2.deriv.deriv).sub (hφ.mul (a n).2.deriv)).sub
        ((hφ.deriv.div_const.add (hφ.pow 2).div_const).mul (a n).2)).div_const
    obtain ⟨v, hvb, hvd⟩ :=
      (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
        hH.differentiableOn).with_val_at b (initial n)
    have hvdiff : DifferentiableOn ℂ v D := fun z hz =>
      (hvd z hz).differentiableAt.differentiableWithinAt
    refine ⟨⟨v, hvdiff.analyticOnNhd hD⟩, hvb, fun z hz => ?_⟩
    rw [(hvd z hz).deriv]
    dsimp only [H]
    ring
  choose T hTb hTd using hstep
  let S : ℕ → ℕ → X := Nat.rec (fun _ => one)
    (fun n a => Function.update a (n + 1) (T n a))
  have hsucc (n : ℕ) : S (n + 1) = Function.update (S n) (n + 1) (T n (S n)) := rfl
  have hsame : ∀ n j : ℕ, j ≤ n → S n j = S j j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have he : j = 0 := by omega
      subst j
      rfl
    | succ n ih =>
      intro j hj
      by_cases he : j = n + 1
      · subst j; rfl
      · rw [hsucc, Function.update_of_ne he]
        exact ih j (by omega)
  refine ⟨fun n => (S n n).1, ⟨hφ, hψ, fun n => (S n n).2, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro n z hz
    dsimp only
    rw [hsucc, Function.update_self]
    have H := hTd n (S n) z hz
    simpa only [hsame n n le_rfl, hsame n (n - _) (Nat.sub_le _ _)] using H
  · intro n
    dsimp only
    rw [hsucc, Function.update_self]
    exact hTb n (S n)

/-- The exact coefficient remainder `Psi_n=u^n*(psi-sum_(j<n)psi_j/u^j)`.
Olver, Chapter 10, Theorem 9.1, pp. 383–384. -/
def affineLiouvilleGreenRemainder (ψ : ℂ → ℂ) (coeff : ℕ → ℂ → ℂ)
    (u : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  u ^ n * (ψ z - ∑ j ∈ Finset.range n, coeff j z / u ^ j)

/-- The defining finite remainder. -/
theorem affineLiouvilleGreenRemainder_def (ψ : ℂ → ℂ) (coeff : ℕ → ℂ → ℂ)
    (u : ℂ) (n : ℕ) (z : ℂ) : affineLiouvilleGreenRemainder ψ coeff u n z =
      u ^ n * (ψ z - ∑ j ∈ Finset.range n, coeff j z / u ^ j) := rfl

/-- The order-zero remainder is the original perturbation. -/
@[simp] theorem affineLiouvilleGreenRemainder_zero (ψ : ℂ → ℂ)
    (coeff : ℕ → ℂ → ℂ) (u z : ℂ) :
    affineLiouvilleGreenRemainder ψ coeff u 0 z = ψ z := by
  simp [affineLiouvilleGreenRemainder]

/-- The finite affine LG approximation, with `F'=phi/2` supplying the exponential
prefactor `X=exp(F)`. Olver, Chapter 10, §9, pp. 382–384. -/
def affineLiouvilleGreenPartialSum (A : ℕ → ℂ → ℂ) (F : ℂ → ℂ)
    (u : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  exp (u * z + F z) * ∑ s ∈ Finset.range N, A s z / u ^ s

/-- The defining exponential finite sum. -/
theorem affineLiouvilleGreenPartialSum_def (A : ℕ → ℂ → ℂ) (F : ℂ → ℂ)
    (u : ℂ) (N : ℕ) (z : ℂ) : affineLiouvilleGreenPartialSum A F u N z =
      exp (u * z + F z) * ∑ s ∈ Finset.range N, A s z / u ^ s := rfl

/-- The zero-term affine approximation vanishes. -/
@[simp] theorem affineLiouvilleGreenPartialSum_zero (A : ℕ → ℂ → ℂ)
    (F : ℂ → ℂ) (u z : ℂ) : affineLiouvilleGreenPartialSum A F u 0 z = 0 := by
  simp [affineLiouvilleGreenPartialSum]

/-- The comparison pair `K*exp(+-S)`, where `K^2*h=1` and `S'=h`, has Wronskian
`-2` and the exact comparison coefficient `h^2-h''/(2h)+3h'^2/(4h^2)`.
Olver, Chapter 10, Theorem 9.1, pp. 383–384. -/
theorem liouvilleGreen_comparison_pair {D : Set ℂ} (hD : IsOpen D)
    {h K S : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h D) (hK : AnalyticOnNhd ℂ K D)
    (hS : AnalyticOnNhd ℂ S D) (hroot : ∀ z ∈ D, K z ^ 2 * h z = 1)
    (hprimitive : ∀ z ∈ D, deriv S z = h z) :
    let Z₁ := fun z => K z * exp (S z)
    let Z₂ := fun z => K z * exp (-S z)
    ∀ z ∈ D,
      Z₁ z * deriv Z₂ z - deriv Z₁ z * Z₂ z = -2 ∧
      deriv (deriv Z₁) z =
        (h z ^ 2 - deriv (deriv h) z / (2 * h z) +
          3 * deriv h z ^ 2 / (4 * h z ^ 2)) * Z₁ z ∧
      deriv (deriv Z₂) z =
        (h z ^ 2 - deriv (deriv h) z / (2 * h z) +
          3 * deriv h z ^ 2 / (4 * h z ^ 2)) * Z₂ z := by
  intro Z₁ Z₂
  have hhne (z : ℂ) (hz : z ∈ D) : h z ≠ 0 := by
    intro he
    simpa only [he, mul_zero, zero_ne_one] using hroot z hz
  have hKne (z : ℂ) (hz : z ∈ D) : K z ≠ 0 := by
    intro he
    simpa only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, zero_ne_one] using hroot z hz
  have hKprime (z : ℂ) (hz : z ∈ D) : deriv K z = -K z * deriv h z / (2 * h z) := by
    have heq : (fun w => K w ^ 2 * h w) =ᶠ[𝓝 z] (fun _ => (1 : ℂ)) :=
      eventually_of_mem (hD.mem_nhds hz) hroot
    have Hd := (((hK z hz).differentiableAt.hasDerivAt.pow 2).fun_mul
      (hh z hz).differentiableAt.hasDerivAt).deriv
    simp only [Pi.pow_apply] at Hd
    rw [heq.deriv_eq, deriv_const] at Hd
    have H : 2 * deriv K z * h z + K z * deriv h z = 0 := by
      apply (mul_eq_zero.mp (show K z * (2 * deriv K z * h z + K z * deriv h z) = 0 by
        linear_combination -Hd)).resolve_left (hKne z hz)
    apply (eq_div_iff (mul_ne_zero two_ne_zero (hhne z hz))).2
    linear_combination H
  have hKsecond (z : ℂ) (hz : z ∈ D) :
      deriv (deriv K) z = K z *
        (-deriv (deriv h) z / (2 * h z) + 3 * deriv h z ^ 2 / (4 * h z ^ 2)) := by
    have heq : deriv K =ᶠ[𝓝 z] (fun w => -K w * deriv h w / (2 * h w)) :=
      eventually_of_mem (hD.mem_nhds hz) hKprime
    have hd := (((hK z hz).differentiableAt.hasDerivAt.neg.fun_mul
      (hh.deriv z hz).differentiableAt.hasDerivAt).fun_div
      ((hh z hz).differentiableAt.hasDerivAt.const_mul 2)
      (mul_ne_zero two_ne_zero (hhne z hz)))
    simp only [Pi.neg_apply] at hd
    rw [heq.deriv_eq, hd.deriv, hKprime z hz]
    field_simp [hhne z hz]
    ring
  have hexp (σ : ℂ) (z : ℂ) (hz : z ∈ D) :
      deriv (fun w => exp (σ * S w)) z = exp (σ * S z) * (σ * h z) := by
    have hd := (((hS z hz).differentiableAt.hasDerivAt.const_mul σ).cexp)
    simpa only [hprimitive z hz] using hd.deriv
  have hsecond (σ : ℂ) (z : ℂ) (hz : z ∈ D) :
      deriv (deriv (fun w => K w * exp (σ * S w))) z =
        (σ ^ 2 * h z ^ 2 - deriv (deriv h) z / (2 * h z) +
          3 * deriv h z ^ 2 / (4 * h z ^ 2)) * (K z * exp (σ * S z)) := by
    let E := fun w => exp (σ * S w)
    have hEa : AnalyticOnNhd ℂ E D :=
      fun w hw => (analyticAt_const.fun_mul (hS w hw)).cexp
    have heq : deriv E =ᶠ[𝓝 z] (fun w => E w * (σ * h w)) :=
      eventually_of_mem (hD.mem_nhds hz) (hexp σ)
    have hEsecond : deriv (deriv E) z = E z * (σ ^ 2 * h z ^ 2 + σ * deriv h z) := by
      rw [heq.deriv_eq]
      have hd := ((hEa z hz).differentiableAt.hasDerivAt.fun_mul
        ((hh z hz).differentiableAt.hasDerivAt.const_mul σ))
      rw [hd.deriv, hexp σ z hz]
      dsimp only [E]
      ring
    have hjets := iteratedDeriv_fun_mul (n := 2) (hK z hz).contDiffAt (hEa z hz).contDiffAt
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ] at hjets
    rw [hjets, hKsecond z hz, hKprime z hz, hEsecond, hexp σ z hz]
    dsimp only [E]
    field_simp [hhne z hz]
    ring
  intro z hz
  have hZ₁ : deriv Z₁ z = (deriv K z + K z * h z) * exp (S z) := by
    have hd := (hK z hz).differentiableAt.hasDerivAt.fun_mul
      ((hS z hz).differentiableAt.hasDerivAt.cexp)
    rw [hd.deriv, hprimitive z hz]
    ring
  have hZ₂ : deriv Z₂ z = (deriv K z - K z * h z) * exp (-S z) := by
    have hd := (hK z hz).differentiableAt.hasDerivAt.fun_mul
      ((hS z hz).differentiableAt.hasDerivAt.neg.cexp)
    simp only [Pi.neg_apply] at hd
    rw [hd.deriv, hprimitive z hz]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ₁, hZ₂]
    dsimp only [Z₁, Z₂]
    have he : exp (S z) * exp (-S z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ = -2 * (K z ^ 2 * h z) * (exp (S z) * exp (-S z)) := by ring
      _ = -2 := by rw [hroot z hz, he]; ring
  · simpa only [one_mul, one_pow] using hsecond 1 z hz
  · simpa only [neg_one_mul, neg_one_sq, one_mul] using hsecond (-1) z hz

-- Preserve the original analyticity hypotheses on the residual and its primitive.
set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
/-- The exact residual involves both `A_N'` and the distinct primitive `T_N'`.
Olver, Chapter 10, Theorem 9.1, pp. 383–384. -/
theorem affineLiouvilleGreenPartialSum_residual {D : Set ℂ} (hD : IsOpen D)
    {φ ψ F T : ℂ → ℂ} {coeff A : ℕ → ℂ → ℂ}
    (hcoeff : IsAffineLiouvilleGreenCoefficientSequence φ coeff A D)
    (hψ : AnalyticOnNhd ℂ ψ D) (hF : AnalyticOnNhd ℂ F D) (hT : AnalyticOnNhd ℂ T D)
    (hFderiv : ∀ z ∈ D, deriv F z = φ z / 2) {u : ℂ} (hu : u ≠ 0)
    {N : ℕ} (hN : 1 ≤ N)
    (hTderiv : ∀ z ∈ D, deriv T z =
      ∑ s ∈ Finset.range N, A s z * affineLiouvilleGreenRemainder ψ coeff u (N - s) z)
    {z : ℂ} (hz : z ∈ D) :
    deriv (deriv (affineLiouvilleGreenPartialSum A F u N)) z -
      (u ^ 2 + u * φ z + ψ z) * affineLiouvilleGreenPartialSum A F u N z =
        -exp (u * z + F z) * (2 * deriv (A N) z / u ^ (N - 1) + deriv T z / u ^ N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let S := fun z => ∑ s ∈ Finset.range (m + 1), A s z / u ^ s
  let E := fun z => exp (u * z + F z)
  let P := deriv φ z / 2 + φ z ^ 2 / 4
  have hφ := hcoeff.1
  have hAa (s : ℕ) : AnalyticAt ℂ (A s) z := hcoeff.2.2.1 s z hz
  have hS : ContDiffAt ℂ 2 S z := ContDiffAt.sum fun s _ => (hAa s).contDiffAt.div_const _
  have hEa : AnalyticOnNhd ℂ E D := fun w hw =>
    ((analyticAt_const.fun_mul analyticAt_id).fun_add (hF w hw)).cexp
  have hEd (w : ℂ) (hw : w ∈ D) : HasDerivAt E (E w * (u + φ w / 2)) w := by
    have hd := (((hasDerivAt_id w).const_mul u).add
      (hF w hw).differentiableAt.hasDerivAt).cexp
    simpa only [Pi.add_apply, id_eq, mul_one, hFderiv w hw] using hd
  have hEsecond : deriv (deriv E) z = E z * ((u + φ z / 2) ^ 2 + deriv φ z / 2) := by
    have heq : deriv E =ᶠ[𝓝 z] fun w => E w * (u + φ w / 2) :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => (hEd w hw).deriv
    rw [heq.deriv_eq]
    have hd := (hEd z hz).fun_mul
      (((hφ z hz).differentiableAt.hasDerivAt.div_const 2).const_add u)
    rw [hd.deriv]
    ring
  have hSd : deriv S z = ∑ s ∈ Finset.range (m + 1), deriv (A s) z / u ^ s := by
    rw [deriv_fun_sum (fun s _ => (hAa s).differentiableAt.div_const _)]
    apply Finset.sum_congr rfl
    intro s _
    exact deriv_div_const _
  have hSdd : deriv (deriv S) z =
      ∑ s ∈ Finset.range (m + 1), deriv (deriv (A s)) z / u ^ s := by
    have hi := iteratedDeriv_fun_sum (n := 2)
      (fun s (_ : s ∈ Finset.range (m + 1)) => (hAa s).contDiffAt.div_const (u ^ s))
    simp only [iteratedDeriv_div_const, iteratedDeriv_succ, iteratedDeriv_zero] at hi
    exact hi
  let C := fun s => ∑ j ∈ Finset.range (s + 1), coeff j z * A (s - j) z
  let K := fun s => deriv (A (s + 1)) z
  have hrec (s : ℕ) : deriv (deriv (A s)) z + φ z * deriv (A s) z + P * A s z =
      C s - 2 * K s := by
    dsimp only [C, K, P]
    linear_combination hcoeff.2.2.2.2 s z hz
  have hSr : deriv (deriv S) z + φ z * deriv S z + P * S z =
      (∑ s ∈ Finset.range (m + 1), C s / u ^ s) -
        2 * ∑ s ∈ Finset.range (m + 1), K s / u ^ s := by
    rw [hSdd, hSd]
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    calc
      _ = (deriv (deriv (A s)) z + φ z * deriv (A s) z + P * A s z) / u ^ s := by ring
      _ = _ := by rw [hrec]; ring
  have ha0 : deriv (A 0) z = 0 := by
    have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hcoeff.2.2.2.1 w hw
    rw [he.deriv_eq, deriv_const]
  have hshift : 2 * u * deriv S z = 2 * ∑ s ∈ Finset.range m, K s / u ^ s := by
    rw [hSd, Finset.sum_range_succ']
    norm_num only [ha0, zero_div, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [K]
    rw [pow_succ]
    field_simp [hu]
  have hconv : (∑ s ∈ Finset.range (m + 1), C s / u ^ s) =
      ∑ s ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m + 1 - s), A s z * coeff j z / u ^ (s + j) := by
    calc
      _ = ∑ s ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (s + 1), A j z * coeff (s - j) z / u ^ (j + (s - j)) := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [C]
        rw [Finset.sum_div, ← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro j hj
        have hjs : j ≤ s := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hjs, Nat.add_sub_of_le hjs]
        ring
      _ = _ := Finset.sum_range_diag_flip (m + 1)
        (fun j k => A j z * coeff k z / u ^ (j + k))
  have hTsum : deriv T z / u ^ (m + 1) = ψ z * S z -
      ∑ s ∈ Finset.range (m + 1), C s / u ^ s := by
    rw [hTderiv z hz, hconv, Finset.sum_div]
    dsimp only [S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have hsm : s ≤ m + 1 := (Finset.mem_range.mp hs).le
    dsimp only [affineLiouvilleGreenRemainder]
    have hpow : u ^ (m + 1) = u ^ (m + 1 - s) * u ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsm]
    rw [hpow]
    field_simp [hu]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    field_simp [hu]
  have hsum : deriv (deriv S) z + 2 * u * deriv S z + φ z * deriv S z +
      (P - ψ z) * S z =
        -2 * deriv (A (m + 1)) z / u ^ m - deriv T z / u ^ (m + 1) := by
    calc
      _ = (deriv (deriv S) z + φ z * deriv S z + P * S z) +
          2 * u * deriv S z - ψ z * S z := by ring
      _ = _ := by
        rw [hSr, hshift, hTsum, Finset.sum_range_succ (fun s => K s / u ^ s)]
        dsimp only [K]
        ring
  have hsecond := iteratedDeriv_fun_mul (n := 2) (hEa z hz).contDiffAt hS
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ] at hsecond
  have hres : deriv (deriv (fun w => E w * S w)) z -
      (u ^ 2 + u * φ z + ψ z) * (E z * S z) = E z *
        (deriv (deriv S) z + 2 * u * deriv S z + φ z * deriv S z + (P - ψ z) * S z) := by
    rw [hsecond, hEsecond, (hEd z hz).deriv]
    dsimp only [P]
    ring
  rw [hsum] at hres
  have hfun : affineLiouvilleGreenPartialSum A F u (m + 1) = fun w => E w * S w := rfl
  rw [hfun]
  simpa only [E, S, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hres.trans (by ring)

/-- The finite-reference source bound, with the separate variations of `A_N`,
`T_N` and `H`, a positive pathwise lower bound `lambda` for `|u+phi/2|`, and
its exact derivative weight. Olver, Chapter 10, Theorem 9.1, pp. 384–386. -/
theorem exists_affineLiouvilleGreen_finite_reference {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) {b u : ℂ} (hb : b ∈ D) (hu : u ≠ 0)
    {φ ψ F T H : ℂ → ℂ} {coeff A : ℕ → ℂ → ℂ}
    (hcoeff : IsAffineLiouvilleGreenCoefficientSequence φ coeff A D)
    (hψ : AnalyticOnNhd ℂ ψ D) (hF : AnalyticOnNhd ℂ F D)
    (hT : AnalyticOnNhd ℂ T D) (hH : AnalyticOnNhd ℂ H D)
    (hFderiv : ∀ z ∈ D, deriv F z = φ z / 2)
    (hne : ∀ z ∈ D, u + φ z / 2 ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hTderiv : ∀ z ∈ D, deriv T z =
      ∑ s ∈ Finset.range N, A s z * affineLiouvilleGreenRemainder ψ coeff u (N - s) z)
    (hHderiv : ∀ z ∈ D, deriv H z = ψ z - φ z ^ 2 / 4 +
      deriv (deriv φ) z / (4 * u + 2 * φ z) -
        3 * deriv φ z ^ 2 / (4 * u + 2 * φ z) ^ 2) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧ ε b = 0 ∧ deriv ε b = 0 ∧
      (∀ z ∈ D,
        let W := fun t => affineLiouvilleGreenPartialSum A F u N t + ε t
        deriv (deriv W) z = (u ^ 2 + u * φ z + ψ z) * W z) ∧
      ∀ γ : ℝ → ℂ, TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = b →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        MonotoneOn (fun t => (u * γ t + F (γ t)).re) (Icc 0 1) →
        BoundedVariationOn (A N ∘ γ) (Icc 0 1) →
        BoundedVariationOn (T ∘ γ) (Icc 0 1) →
        BoundedVariationOn (H ∘ γ) (Icc 0 1) →
        ∀ lam : ℝ, 0 < lam →
          (∀ t ∈ Icc (0 : ℝ) 1, lam ≤ ‖u + φ (γ t) / 2‖) →
          let mu := Real.sqrt lam * (‖u + φ (γ 1) / 2‖ ^ (1 / 2 : ℝ) +
            ‖deriv φ (γ 1)‖ / (4 * ‖u + φ (γ 1) / 2‖ ^ (3 / 2 : ℝ)))
          let B := ‖exp (u * γ 1 + F (γ 1))‖ / lam *
            (2 * (eVariationOn (A N ∘ γ) (Icc 0 1)).toReal / ‖u‖ ^ (N - 1) +
              (eVariationOn (T ∘ γ) (Icc 0 1)).toReal / ‖u‖ ^ N) *
                Real.exp ((eVariationOn (H ∘ γ) (Icc 0 1)).toReal / lam)
          ‖ε (γ 1)‖ ≤ B ∧ ‖deriv ε (γ 1)‖ / mu ≤ B := by
  sorry

/-- The affine-parameter error theorem with a prescribed recessive boundary or
infinite initial tail. All three coefficient/control variations and the positive
lower bound for the comparison frequency are retained when a finite progressive
path is appended. Olver, Chapter 10, Theorem 9.1, pp. 384–386. -/
theorem exists_affineLiouvilleGreen_endpoint_reference {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) {u : ℂ} (hu : u ≠ 0)
    {φ ψ F T H : ℂ → ℂ} {coeff A : ℕ → ℂ → ℂ}
    (hcoeff : IsAffineLiouvilleGreenCoefficientSequence φ coeff A D)
    (hψ : AnalyticOnNhd ℂ ψ D) (hF : AnalyticOnNhd ℂ F D)
    (hT : AnalyticOnNhd ℂ T D) (hH : AnalyticOnNhd ℂ H D)
    (hFderiv : ∀ z ∈ D, deriv F z = φ z / 2)
    (hne : ∀ z ∈ D, u + φ z / 2 ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hTderiv : ∀ z ∈ D, deriv T z =
      ∑ s ∈ Finset.range N, A s z * affineLiouvilleGreenRemainder ψ coeff u (N - s) z)
    (hHderiv : ∀ z ∈ D, deriv H z = ψ z - φ z ^ 2 / 4 +
      deriv (deriv φ) z / (4 * u + 2 * φ z) -
        3 * deriv φ z ^ 2 / (4 * u + 2 * φ z) ^ 2)
    {γ₀ : ℝ → ℂ} (hγ₀ : ContinuousOn γ₀ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : ∀ t ∈ Ioc (0 : ℝ) 1, γ₀ t ∈ D)
    (hprogressive : MonotoneOn (fun t => (u * γ₀ t + F (γ₀ t)).re) (Ioc 0 1))
    (hend : Tendsto (fun t => (u * γ₀ t + F (γ₀ t)).re) (𝓝[>] 0) atBot)
    (hvariationA : BoundedVariationOn (A N ∘ γ₀) (Ioc 0 1))
    (hvariationT : BoundedVariationOn (T ∘ γ₀) (Ioc 0 1))
    (hvariationH : BoundedVariationOn (H ∘ γ₀) (Ioc 0 1))
    {tailLowerBound : ℝ} (htailLowerBound : 0 < tailLowerBound)
    (htail : ∀ t ∈ Ioc (0 : ℝ) 1, tailLowerBound ≤ ‖u + φ (γ₀ t) / 2‖) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧
      (∀ z ∈ D,
        let W := fun t => affineLiouvilleGreenPartialSum A F u N t + ε t
        deriv (deriv W) z = (u ^ 2 + u * φ z + ψ z) * W z) ∧
      Tendsto (fun t => ε (γ₀ t) / exp (u * γ₀ t + F (γ₀ t))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t =>
        let mu := Real.sqrt tailLowerBound * (‖u + φ (γ₀ t) / 2‖ ^ (1 / 2 : ℝ) +
          ‖deriv φ (γ₀ t)‖ / (4 * ‖u + φ (γ₀ t) / 2‖ ^ (3 / 2 : ℝ)))
        deriv ε (γ₀ t) / (mu * exp (u * γ₀ t + F (γ₀ t)))) (𝓝[>] 0) (𝓝 0) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ γ : ℝ → ℂ,
        TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = γ₀ s →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        MonotoneOn (fun t => (u * γ t + F (γ t)).re) (Icc 0 1) →
        BoundedVariationOn (A N ∘ γ) (Icc 0 1) →
        BoundedVariationOn (T ∘ γ) (Icc 0 1) →
        BoundedVariationOn (H ∘ γ) (Icc 0 1) →
        ∀ lam : ℝ, 0 < lam →
          (∀ t ∈ Ioc (0 : ℝ) s, lam ≤ ‖u + φ (γ₀ t) / 2‖) →
          (∀ t ∈ Icc (0 : ℝ) 1, lam ≤ ‖u + φ (γ t) / 2‖) →
          let VA := (eVariationOn (A N ∘ γ₀) (Ioc 0 s)).toReal +
            (eVariationOn (A N ∘ γ) (Icc 0 1)).toReal
          let VT := (eVariationOn (T ∘ γ₀) (Ioc 0 s)).toReal +
            (eVariationOn (T ∘ γ) (Icc 0 1)).toReal
          let VH := (eVariationOn (H ∘ γ₀) (Ioc 0 s)).toReal +
            (eVariationOn (H ∘ γ) (Icc 0 1)).toReal
          let mu := Real.sqrt lam * (‖u + φ (γ 1) / 2‖ ^ (1 / 2 : ℝ) +
            ‖deriv φ (γ 1)‖ / (4 * ‖u + φ (γ 1) / 2‖ ^ (3 / 2 : ℝ)))
          let B := ‖exp (u * γ 1 + F (γ 1))‖ / lam *
            (2 * VA / ‖u‖ ^ (N - 1) + VT / ‖u‖ ^ N) * Real.exp (VH / lam)
          ‖ε (γ 1)‖ ≤ B ∧ ‖deriv ε (γ 1)‖ / mu ≤ B := by
  sorry

end Complex
