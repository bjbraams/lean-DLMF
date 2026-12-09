/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import DLMFMathlib.Analysis.ODE.ComplexGreenEquation
import DLMFMathlib.Analysis.ODE.LinearODEContinuation
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive

/-!
# Complex Liouville–Green coefficient sequences and finite-order errors

Olver, *Asymptotics and Special Functions*, Chapter 10, §2 and Theorem 3.1,
pp. 364–367. The coefficients obey the exact analytic differential recursion.
Each finite truncation has an explicitly computed residual, and an exact nearby
solution has both function and derivative bounds on progressive paths. Finite and
prescribed infinite reference points are treated separately; the solution may
depend on the truncation order.
The normalized coefficient primitives use pinned TauCeti's
`IsSimplyConnected.filledHull_subset` and
`TauCeti.Contour.isExactOn_of_filledHull_subset`; Mathlib's Leibniz rule
and the differential recurrence give the exact finite residual. The finite-reference error
uses the progressive exponential Green kernels and the variation formula along
piecewise continuously differentiable paths.
-/

@[expose] public noncomputable section

open Set Filter Finset
open scoped Topology

namespace Complex

/-- Analytic coefficient data for `W''=(u²+psi)W`, with `A_0=1` and
`2 A_(n+1)'=psi*A_n-A_n''`. Olver, Chapter 10, §2, pp. 364–365.
The values at a reference point supply the integration constants. -/
def IsComplexLiouvilleGreenCoefficientSequence (ψ : ℂ → ℂ) (A : ℕ → ℂ → ℂ)
    (D : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ ψ D ∧ (∀ n, AnalyticOnNhd ℂ (A n) D) ∧
    (∀ z ∈ D, A 0 z = 1) ∧
    ∀ n z, z ∈ D → 2 * deriv (A (n + 1)) z = ψ z * A n z - deriv (deriv (A n)) z

/-- The analytic hypotheses and coefficient differential recursion. -/
theorem isComplexLiouvilleGreenCoefficientSequence_iff
    (ψ : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsComplexLiouvilleGreenCoefficientSequence ψ A D ↔
      AnalyticOnNhd ℂ ψ D ∧ (∀ n, AnalyticOnNhd ℂ (A n) D) ∧
        (∀ z ∈ D, A 0 z = 1) ∧
        ∀ n z, z ∈ D →
          2 * deriv (A (n + 1)) z = ψ z * A n z - deriv (deriv (A n)) z := Iff.rfl

/-- Constructor from analyticity, leading normalization and the differential recurrence. -/
theorem IsComplexLiouvilleGreenCoefficientSequence.mk
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ}
    (hψ : AnalyticOnNhd ℂ ψ D) (hA : ∀ n, AnalyticOnNhd ℂ (A n) D)
    (h₀ : ∀ z ∈ D, A 0 z = 1)
    (hrec : ∀ n z, z ∈ D →
      2 * deriv (A (n + 1)) z = ψ z * A n z - deriv (deriv (A n)) z) :
    IsComplexLiouvilleGreenCoefficientSequence ψ A D := ⟨hψ, hA, h₀, hrec⟩

/-- Each coefficient is analytic on its branch domain. -/
theorem IsComplexLiouvilleGreenCoefficientSequence.analytic_coefficient
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ}
    (h : IsComplexLiouvilleGreenCoefficientSequence ψ A D) (n : ℕ) :
    AnalyticOnNhd ℂ (A n) D := h.2.1 n

/-- Extraction of the coefficient recurrence without unfolding the predicate. -/
theorem IsComplexLiouvilleGreenCoefficientSequence.recurrence
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ}
    (h : IsComplexLiouvilleGreenCoefficientSequence ψ A D) (n : ℕ) {z : ℂ}
    (hz : z ∈ D) :
    2 * deriv (A (n + 1)) z = ψ z * A n z - deriv (deriv (A n)) z := h.2.2.2 n z hz

/-- Arbitrarily prescribed integration constants determine an analytic coefficient
sequence on a simply connected branch domain. Olver, Chapter 10, §2, p. 365. -/
theorem exists_isComplexLiouvilleGreenCoefficientSequence {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) {b : ℂ}
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ D) (c : ℕ → ℂ) (hc : c 0 = 1) :
    ∃ A : ℕ → ℂ → ℂ, IsComplexLiouvilleGreenCoefficientSequence ψ A D ∧
      ∀ n : ℕ, A n b = c n := by
  have hHull := hsc.filledHull_subset hD
  have hstep (n : ℕ) (a : {a : ℂ → ℂ // AnalyticOnNhd ℂ a D}) :
      ∃ v : {v : ℂ → ℂ // AnalyticOnNhd ℂ v D}, v.1 b = c (n + 1) ∧
        ∀ z ∈ D, 2 * deriv v.1 z = ψ z * a.1 z - deriv (deriv a.1) z := by
    let H := fun z => (ψ z * a.1 z - deriv (deriv a.1) z) / 2
    have hH : AnalyticOnNhd ℂ H D := fun z hz =>
      (((hψ z hz).mul (a.2 z hz)).sub (a.2.deriv.deriv z hz)).div_const
    -- TauCeti's exactness criterion supplies the normalized analytic primitive.
    obtain ⟨v, hvb, hvd⟩ :=
      (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
        hH.differentiableOn).with_val_at b (c (n + 1))
    have hvdiff : DifferentiableOn ℂ v D := fun z hz =>
      (hvd z hz).differentiableAt.differentiableWithinAt
    have hva : AnalyticOnNhd ℂ v D := hvdiff.analyticOnNhd hD
    refine ⟨⟨v, hva⟩, hvb, fun z hz => ?_⟩
    rw [(hvd z hz).deriv]
    dsimp only [H]
    ring
  choose T hTb hTd using hstep
  let A : ℕ → {a : ℂ → ℂ // AnalyticOnNhd ℂ a D} :=
    Nat.rec ⟨fun _ => 1, fun _ _ => analyticAt_const⟩ (fun n a => T n a)
  have hAsucc (n : ℕ) : A (n + 1) = T n (A n) := rfl
  refine ⟨fun n => (A n).1, ⟨hψ, fun n => (A n).2, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro n z hz
    dsimp only
    rw [hAsucc]
    exact hTd n (A n) z hz
  · intro n
    cases n with
    | zero => exact hc.symm
    | succ n => dsimp only; rw [hAsucc]; exact hTb n (A n)

/-- The finite exponential Liouville–Green expansion. The choice `-u` gives the
opposite sign in the exponential and alternating coefficients. Olver, Chapter 10,
(2.01), p. 364. -/
def liouvilleGreenPartialSum (A : ℕ → ℂ → ℂ) (u : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  exp (u * z) * ∑ s ∈ range n, A s z / u ^ s

/-- The defining finite coefficient sum of the Liouville–Green approximant. -/
theorem liouvilleGreenPartialSum_def (A : ℕ → ℂ → ℂ) (u : ℂ) (n : ℕ) (z : ℂ) :
    liouvilleGreenPartialSum A u n z = exp (u * z) * ∑ s ∈ range n, A s z / u ^ s := rfl

/-- The empty exponential truncation is zero. -/
@[simp] theorem liouvilleGreenPartialSum_zero (A : ℕ → ℂ → ℂ) (u z : ℂ) :
    liouvilleGreenPartialSum A u 0 z = 0 := by
  simp [liouvilleGreenPartialSum]

/-- Telescoping the coefficient recurrence leaves exactly the next coefficient
variation as the differential residual. Olver, Chapter 10, §3, p. 366. -/
theorem liouvilleGreenPartialSum_residual {D : Set ℂ} (hD : IsOpen D)
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ}
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D)
    {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ D) :
    deriv (deriv (liouvilleGreenPartialSum A u n)) z -
      (u ^ 2 + ψ z) * liouvilleGreenPartialSum A u n z =
        -2 * exp (u * z) * deriv (A n) z / u ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let S := fun z => ∑ s ∈ Finset.range (m + 1), A s z / u ^ s
  let E := fun z => exp (u * z)
  have hAa (s : ℕ) : AnalyticAt ℂ (A s) z := hA.2.1 s z hz
  have hS : ContDiffAt ℂ 2 S z := ContDiffAt.sum fun s _ => (hAa s).contDiffAt.div_const _
  have hE : ContDiffAt ℂ 2 E z := (analyticAt_const.mul analyticAt_id).cexp.contDiffAt
  have hEd (w : ℂ) : HasDerivAt E (u * E w) w := by
    exact (((hasDerivAt_id w).const_mul u).cexp).congr_deriv (by simp only [id_eq]; ring)
  have hEderiv : deriv E = fun w => u * E w := funext fun w => (hEd w).deriv
  have hEsecond : deriv (deriv E) z = u ^ 2 * E z := by
    rw [hEderiv]
    exact ((hEd z).const_mul u).deriv.trans (by ring)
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
  let K := fun s => deriv (A (s + 1)) z
  have hrec (s : ℕ) : deriv (deriv (A s)) z - ψ z * A s z = -2 * K s := by
    dsimp only [K]
    linear_combination hA.2.2.2 s z hz
  have hSr : deriv (deriv S) z - ψ z * S z =
      -2 * ∑ s ∈ Finset.range (m + 1), K s / u ^ s := by
    rw [hSdd]
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    calc
      _ = (deriv (deriv (A s)) z - ψ z * A s z) / u ^ s := by ring
      _ = _ := by rw [hrec]; ring
  have ha0 : deriv (A 0) z = 0 := by
    have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hA.2.2.1 w hw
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
  have hsum : deriv (deriv S) z + 2 * u * deriv S z - ψ z * S z =
      -2 * deriv (A (m + 1)) z / u ^ m := by
    calc
      _ = (deriv (deriv S) z - ψ z * S z) + 2 * u * deriv S z := by ring
      _ = _ := by rw [hSr, hshift, Finset.sum_range_succ]; dsimp only [K]; ring
  have hsecond := iteratedDeriv_fun_mul (n := 2) hE hS
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ] at hsecond
  have hres : deriv (deriv (fun w => E w * S w)) z -
      (u ^ 2 + ψ z) * (E z * S z) = E z *
        (deriv (deriv S) z + 2 * u * deriv S z - ψ z * S z) := by
    rw [hsecond, hEsecond, hEderiv]
    ring
  rw [hsum] at hres
  have hlast : E z * (-2 * deriv (A (m + 1)) z / u ^ m) =
      -2 * exp (u * z) * deriv (A (m + 1)) z / u ^ m := by dsimp only [E]; ring
  have hfun : liouvilleGreenPartialSum A u (m + 1) = fun w => E w * S w := rfl
  rw [hfun]
  simpa only [S, E, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hres.trans hlast

/-- The derivative of the elementary exponential comparison function. -/
private theorem hasDerivAt_liouvilleGreen_exponential (v z : ℂ) :
    HasDerivAt (fun z => exp (v * z)) (v * exp (v * z)) z := by
  simpa only [id_eq, mul_one, mul_comm (exp (v * z)) v] using
    ((hasDerivAt_id z).const_mul v).cexp

/-- The two exponential comparison functions have constant Wronskian `-2*u`. -/
private theorem liouvilleGreen_exponential_wronskian (u z : ℂ) :
    let U := fun z => exp (u * z)
    let V := fun z => exp (-u * z)
    U z * deriv V z - deriv U z * V z = -2 * u := by
  intro U V
  rw [(hasDerivAt_liouvilleGreen_exponential _ _).deriv,
    (hasDerivAt_liouvilleGreen_exponential _ _).deriv]
  calc
    _ = (-2 * u) * (U z * V z) := by dsimp only [U, V]; ring
    _ = _ := by
      dsimp only [U, V]
      have h : u * z + -u * z = 0 := by ring
      rw [← exp_add, h, exp_zero, mul_one]

/-- The sum and difference kernels are controlled by the progressive exponential ratio. -/
private theorem norm_liouvilleGreen_exponential_kernels_le {x y : ℂ} (h : x.re ≤ y.re) :
    max ‖exp x * exp (-y) - exp (-x) * exp y‖
      ‖exp x * exp (-y) + exp (-x) * exp y‖ ≤ 2 * ‖exp y‖ / ‖exp x‖ := by
  have hpos : 0 < ‖exp x‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hxy : ‖exp x‖ ≤ ‖exp y‖ := by simpa only [norm_exp] using Real.exp_le_exp.mpr h
  have hratio : ‖exp x‖ / ‖exp y‖ ≤ ‖exp y‖ / ‖exp x‖ :=
    ((div_le_one (hpos.trans_le hxy)).mpr hxy).trans ((one_le_div hpos).mpr hxy)
  apply max_le
  all_goals
    refine ((by first | exact norm_sub_le _ _ | exact norm_add_le _ _) :
      _ ≤ ‖exp x * exp (-y)‖ + ‖exp (-x) * exp y‖).trans ?_
    rw [norm_mul, norm_mul, exp_neg, exp_neg, norm_inv, norm_inv, ← div_eq_mul_inv,
      mul_comm ‖exp x‖⁻¹, ← div_eq_mul_inv]
    rw [mul_div_assoc]
    linarith

/-- For progressive endpoint pairs the exponential Green kernels have the same normalized bound
for the value and the derivative. -/
private theorem norm_liouvilleGreen_green_pair_le {u z w J : ℂ} (hu : u ≠ 0)
    (h : (u * z).re ≤ (u * w).re) :
    let U := fun z => exp (u * z)
    let V := fun z => exp (-u * z)
    ‖(U z * V w - V z * U w) / (-2 * u) * J‖ ≤
      ‖U w‖ * (‖J‖ / (‖u‖ * ‖U z‖)) ∧
    ‖(U z * deriv V w - V z * deriv U w) / (-2 * u) * J‖ ≤
      (‖u‖ * ‖U w‖) * (‖J‖ / (‖u‖ * ‖U z‖)) := by
  intro U V
  let R := ‖U w‖ / ‖U z‖
  have hU : 0 < ‖U z‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hK := norm_liouvilleGreen_exponential_kernels_le h
  have hminus : ‖U z * V w - V z * U w‖ ≤ 2 * R := by
    simpa only [U, V, R, neg_mul, mul_div_assoc] using (le_max_left _ _).trans hK
  have hplus : ‖U z * V w + V z * U w‖ ≤ 2 * R := by
    simpa only [U, V, R, neg_mul, mul_div_assoc] using (le_max_right _ _).trans hK
  have hΔ : ‖(-2 : ℂ) * u‖ = 2 * ‖u‖ := by rw [norm_mul, norm_neg, norm_ofNat]
  have hder : U z * deriv V w - V z * deriv U w = (-u) * (U z * V w + V z * U w) := by
    rw [(hasDerivAt_liouvilleGreen_exponential _ _).deriv,
      (hasDerivAt_liouvilleGreen_exponential _ _).deriv]
    dsimp only [U, V]
    ring
  constructor
  · rw [norm_mul, norm_div, hΔ]
    calc
      _ ≤ (2 * R) / (2 * ‖u‖) * ‖J‖ := by gcongr
      _ = _ := by dsimp only [R]; field_simp [hu'.ne', hU.ne']
  · rw [hder, norm_mul, norm_div, hΔ, norm_mul, norm_neg]
    calc
      _ ≤ (‖u‖ * (2 * R)) / (2 * ‖u‖) * ‖J‖ := by gcongr
      _ = _ := by dsimp only [R]; field_simp [hu'.ne', hU.ne']


/-- The leading coefficient of the logarithmic derivative recurrence recovers the potential. -/
private theorem liouvilleGreen_potential_eq {D : Set ℂ} (hD : IsOpen D)
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D)
    {z : ℂ} (hz : z ∈ D) : ψ z = 2 * deriv (A 1) z := by
  have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
    eventually_of_mem (hD.mem_nhds hz) fun w hw => hA.2.2.1 w hw
  have hn := hA.recurrence 0 hz
  have hdd : deriv (deriv (A 0)) z = 0 := by rw [he.deriv.deriv_eq]; simp
  simpa only [zero_add, hA.2.2.1 z hz, hdd, mul_one, sub_zero] using hn.symm

/-- Division by the progressive kernel weight bounds the forcing by the coefficient variation
and a scalar multiple of the normalized value error. -/
private theorem norm_liouvilleGreen_forcing_div_le {u z e a₁ aₙ v : ℂ}
    (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖(2 * a₁ * e + 2 * exp (u * z) * aₙ / u ^ (n - 1)) * v‖ /
      (‖u‖ * ‖exp (u * z)‖) ≤
    2 / ‖u‖ ^ n * ‖aₙ * v‖ + 2 / ‖u‖ * ‖a₁ * v‖ * (‖e‖ / ‖exp (u * z)‖) := by
  have hpos : 0 < ‖exp (u * z)‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hunn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpow : ‖u‖ ^ n = ‖u‖ ^ (n - 1) * ‖u‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one]
  rw [norm_mul]
  calc
    _ ≤ ((‖2 * a₁ * e‖ + ‖2 * exp (u * z) * aₙ / u ^ (n - 1)‖) * ‖v‖) /
        (‖u‖ * ‖exp (u * z)‖) := by
      gcongr
      exact norm_add_le _ _
    _ = _ := by
      simp only [norm_mul, norm_div, norm_pow, norm_ofNat, hpow]
      field_simp [hpos.ne', hunn.ne']
      ring

/-- The residual equation with zero initial jet satisfies a normalized Grönwall estimate. -/
private theorem liouvilleGreen_finite_error_normalized_bound {D : Set ℂ} (hD : IsOpen D)
    {ψ ε : ℂ → ℂ} {A : ℕ → ℂ → ℂ} (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D)
    {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hε : AnalyticOnNhd ℂ ε D)
    (hεode : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 + ψ z) * ε z +
      2 * exp (u * z) * deriv (A n) z / u ^ (n - 1))
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (him : MapsTo γ (Icc 0 1) D) (hprog : MonotoneOn (fun t => (u * γ t).re) (Icc 0 1))
    (h₀ : ε (γ 0) = 0) (h₁ : deriv ε (γ 0) = 0) :
    let P := fun t => ‖exp (u * γ t)‖
    let ρ := fun t => 2 / ‖u‖ ^ n * ‖deriv (A n) (γ t) * deriv γ t‖
    let k := fun t => 2 / ‖u‖ * ‖deriv (A 1) (γ t) * deriv γ t‖
    max (‖ε (γ 1)‖ / P 1) (‖deriv ε (γ 1)‖ / (‖u‖ * P 1)) ≤
      (∫ t in (0 : ℝ)..1, ρ t) * Real.exp (∫ t in (0 : ℝ)..1, k t) := by
  intro P ρ k
  let U := fun z => exp (u * z)
  let V := fun z => exp (-u * z)
  let F := fun z => ψ z * ε z + 2 * U z * deriv (A n) z / u ^ (n - 1)
  have hExp (v : ℂ) : AnalyticOnNhd ℂ (fun z => exp (v * z)) D :=
    (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  have hF : AnalyticOnNhd ℂ F D := (hA.1.mul hε).add
    (((analyticOnNhd_const.mul (hExp u)).mul (hA.analytic_coefficient n).deriv).div_const)
  have hdiff (v z : ℂ) : deriv (deriv (fun z => exp (v * z))) z = v ^ 2 * exp (v * z) := by
    rw [funext fun w => (hasDerivAt_liouvilleGreen_exponential v w).deriv]
    simpa only [pow_two, mul_assoc] using
      ((hasDerivAt_liouvilleGreen_exponential v z).const_mul v).deriv
  have hW (z : ℂ) (_ : z ∈ D) : U z * deriv V z - deriv U z * V z ≠ 0 := by
    rw [liouvilleGreen_exponential_wronskian]
    exact mul_ne_zero (by norm_num) hu
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have him' : MapsTo γ (uIcc 0 1) D := uIcc_of_le hle ▸ him
  have hP : ContinuousOn P (Icc 0 1) := by
    exact ((hExp u).continuousOn.comp (uIcc_of_le hle ▸ hγ.continuousOn) him).norm
  have hPpos (t : ℝ) (_ : t ∈ Set.Icc 0 1) : 0 < P t := norm_pos_iff.mpr (exp_ne_zero _)
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hi (j : ℕ) : IntervalIntegrable (fun t => ‖deriv (A j) (γ t) * deriv γ t‖)
      MeasureTheory.volume 0 1 :=
    (hγ.intervalIntegrable_deriv.continuousOn_mul
      ((hA.analytic_coefficient j).deriv.continuousOn.comp hγ.continuousOn him')).norm
  have hODE (z : ℂ) (hz : z ∈ D) : deriv (deriv ε) z = u ^ 2 * ε z + F z := by
    rw [hεode z hz]
    dsimp only [F, U]
    ring
  have hk₀ (s : ℝ) : 0 ≤ k s := by dsimp only [k]; positivity
  have H := norm_green_pair_le_mul_exp_of_pointwise_bounds (Q := fun _ => u ^ 2)
    (P₀ := P) (P₁ := fun t => ‖u‖ * P t) (ρ := ρ) (k := k) hD
    (hExp u) (hExp (-u)) hε hF (fun z _ => hdiff u z)
    (fun z _ => by simpa only [neg_sq] using hdiff (-u) z) hODE hW
    hle hγ him h₀ h₁ hP (hP.const_mul ‖u‖) hPpos (fun t ht => mul_pos hu' (hPpos t ht))
    ((hi n).const_mul (2 / ‖u‖ ^ n)) ((hi 1).const_mul (2 / ‖u‖))
    (fun _ => by dsimp only [ρ]; positivity) hk₀
  refine H fun t ht s hs => by
    have hs' := Icc_subset_Icc_right ht.2 hs
    have hp := hprog hs' ht hs.2
    have hp' : ψ (γ s) = 2 * deriv (A 1) (γ s) := liouvilleGreen_potential_eq hD hA (him hs')
    have hyd : ‖F (γ s) * deriv γ s‖ / (‖u‖ * P s) ≤
        ρ s + k s * max (‖ε (γ s)‖ / P s) (‖deriv ε (γ s)‖ / (‖u‖ * P s)) := by
      refine le_trans ?_ (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (hk₀ s)))
      dsimp only [F, P, U, ρ, k]
      rw [hp']
      exact norm_liouvilleGreen_forcing_div_le hu hn
    obtain ⟨hb₀, hb₁⟩ := norm_liouvilleGreen_green_pair_le (J := F (γ s) * deriv γ s) hu hp
    simp only [liouvilleGreen_exponential_wronskian]
    simp only [← mul_assoc] at hb₀ hb₁
    exact ⟨hb₀.trans (mul_le_mul_of_nonneg_left hyd (norm_nonneg _)),
      hb₁.trans (mul_le_mul_of_nonneg_left hyd (mul_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

/-- A zero-initial-jet solution of the residual equation obeys both finite-reference bounds. -/
private theorem liouvilleGreen_finite_error_bound {D : Set ℂ} (hD : IsOpen D)
    {ψ ε : ℂ → ℂ} {A : ℕ → ℂ → ℂ} (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D)
    {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hε : AnalyticOnNhd ℂ ε D)
    (hεode : ∀ z ∈ D, deriv (deriv ε) z = (u ^ 2 + ψ z) * ε z +
      2 * exp (u * z) * deriv (A n) z / u ^ (n - 1))
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (him : MapsTo γ (Icc 0 1) D) (hprog : MonotoneOn (fun t => (u * γ t).re) (Icc 0 1))
    (h₀ : ε (γ 0) = 0) (h₁ : deriv ε (γ 0) = 0) :
    let B := 2 * ‖exp (u * γ 1)‖ / ‖u‖ ^ n *
      (eVariationOn (A n ∘ γ) (Icc 0 1)).toReal *
      Real.exp (2 * (eVariationOn (A 1 ∘ γ) (Icc 0 1)).toReal / ‖u‖)
    ‖ε (γ 1)‖ ≤ B ∧ ‖deriv ε (γ 1)‖ / ‖u‖ ≤ B := by
  intro B
  let P := fun t => ‖exp (u * γ t)‖
  let ρ := fun t => 2 / ‖u‖ ^ n * ‖deriv (A n) (γ t) * deriv γ t‖
  let k := fun t => 2 / ‖u‖ * ‖deriv (A 1) (γ t) * deriv γ t‖
  have hbound : max (‖ε (γ 1)‖ / P 1) (‖deriv ε (γ 1)‖ / (‖u‖ * P 1)) ≤
      (∫ t in (0 : ℝ)..1, ρ t) * Real.exp (∫ t in (0 : ℝ)..1, k t) :=
    liouvilleGreen_finite_error_normalized_bound hD hA hu hn hε hεode hγ him hprog h₀ h₁
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have him' : MapsTo γ (uIcc 0 1) D := uIcc_of_le hle ▸ him
  have hρ' : (∫ t in (0 : ℝ)..1, ρ t) =
      (2 / ‖u‖ ^ n) * (eVariationOn (A n ∘ γ) (Icc 0 1)).toReal := by
    simp only [ρ, intervalIntegral.integral_const_mul,
      integral_norm_deriv_mul_path_eq_variation (hA.analytic_coefficient n) hle hγ him']
  have hk' : (∫ t in (0 : ℝ)..1, k t) =
      (2 / ‖u‖) * (eVariationOn (A 1 ∘ γ) (Icc 0 1)).toReal := by
    simp only [k, intervalIntegral.integral_const_mul,
      integral_norm_deriv_mul_path_eq_variation (hA.analytic_coefficient 1) hle hγ him']
  rw [hρ', hk', div_mul_eq_mul_div (2 : ℝ) ‖u‖] at hbound
  have hp : 0 < P 1 := norm_pos_iff.mpr (exp_ne_zero _)
  have heq : B = P 1 *
      (2 / ‖u‖ ^ n * (eVariationOn (A n ∘ γ) (Icc 0 1)).toReal *
        Real.exp (2 * (eVariationOn (A 1 ∘ γ) (Icc 0 1)).toReal / ‖u‖)) := by
    dsimp only [B, P]
    ring
  rw [heq]
  constructor
  · simpa only [mul_comm (P 1)] using
      (div_le_iff₀ hp).mp ((le_max_left _ _).trans hbound)
  · have H := (le_max_right _ _).trans hbound
    rw [← div_div] at H
    simpa only [mul_comm (P 1)] using (div_le_iff₀ hp).mp H

/-- At a finite reference point there is a solution with exactly the initial values
of the chosen truncation. Its additive error and derivative satisfy the source's
explicit bound on every progressive piecewise smooth path. Olver, Chapter 10,
Theorem 3.1, pp. 366–367. Replacing `u` by `-u` gives the other solution. -/
theorem exists_complexLiouvilleGreen_expansion_finite_reference
    {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D)
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ}
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D)
    {u b : ℂ} (hu : u ≠ 0) (hb : b ∈ D) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧ ε b = 0 ∧ deriv ε b = 0 ∧
      (∀ z ∈ D,
        let W := fun t => liouvilleGreenPartialSum A u n t + ε t
        deriv (deriv W) z = (u ^ 2 + ψ z) * W z) ∧
      ∀ γ : ℝ → ℂ, TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = b →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        MonotoneOn (fun t => (u * γ t).re) (Icc 0 1) →
        BoundedVariationOn (A 1 ∘ γ) (Icc 0 1) →
        BoundedVariationOn (A n ∘ γ) (Icc 0 1) →
        let B := 2 * ‖exp (u * γ 1)‖ / ‖u‖ ^ n *
          (eVariationOn (A n ∘ γ) (Icc 0 1)).toReal *
          Real.exp (2 * (eVariationOn (A 1 ∘ γ) (Icc 0 1)).toReal / ‖u‖)
        ‖ε (γ 1)‖ ≤ B ∧ ‖deriv ε (γ 1)‖ / ‖u‖ ≤ B := by
  let R := fun z => 2 * exp (u * z) * deriv (A n) z / u ^ (n - 1)
  have hExp : AnalyticOnNhd ℂ (fun z => exp (u * z)) D :=
    (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  have hR : AnalyticOnNhd ℂ R D :=
    ((analyticOnNhd_const.mul hExp).mul (hA.analytic_coefficient n).deriv).div_const
  have hQ : AnalyticOnNhd ℂ (fun z => u ^ 2 + ψ z) D := analyticOnNhd_const.add hA.1
  obtain ⟨ε, hε, hode, h₀, h₁⟩ :=
    ODE.exists_analytic_solution_inhomogeneous_ode hD hsc hQ hR hb 0 0
  refine ⟨ε, hε, h₀, h₁, ?_, ?_⟩
  · intro z hz W
    have hS : AnalyticAt ℂ (liouvilleGreenPartialSum A u n) z :=
      (hExp z hz).mul <| Finset.analyticAt_fun_sum _ fun s _ =>
        (hA.analytic_coefficient s z hz).div_const
    have hdd := iteratedDeriv_fun_add (n := 2) hS.contDiffAt (hε z hz).contDiffAt
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hdd
    dsimp only [W]
    rw [hdd]
    have he := hode z hz
    dsimp only [R] at he
    linear_combination liouvilleGreenPartialSum_residual hD hA hu hn hz + he
  · intro γ hγ hγ₀ him hprog _ _
    exact liouvilleGreen_finite_error_bound hD hA hu hn hε hode hγ him hprog
      (hγ₀.symm ▸ h₀) (hγ₀.symm ▸ h₁)

/-- Finite coefficient variations on a prescribed recessive initial tail permit an
infinite reference point. Both normalized errors vanish there. Finite joining paths
retain the variation on that same initial tail. Olver, Chapter 10, Theorem 3.1,
pp. 366–367. -/
theorem exists_complexLiouvilleGreen_expansion_endpoint_reference
    {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D)
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ}
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D)
    {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) {γ₀ : ℝ → ℂ}
    (hγ₀ : ContinuousOn γ₀ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ₀ s 1)
    (himage : ∀ t ∈ Ioc (0 : ℝ) 1, γ₀ t ∈ D)
    (hprogressive : MonotoneOn (fun t => (u * γ₀ t).re) (Ioc 0 1))
    (hend : Tendsto (fun t => (u * γ₀ t).re) (𝓝[>] 0) atBot)
    (hvariation₁ : BoundedVariationOn (A 1 ∘ γ₀) (Ioc 0 1))
    (hvariationN : BoundedVariationOn (A n ∘ γ₀) (Ioc 0 1)) :
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧
      (∀ z ∈ D,
        let W := fun t => liouvilleGreenPartialSum A u n t + ε t
        deriv (deriv W) z = (u ^ 2 + ψ z) * W z) ∧
      Tendsto (fun t => ε (γ₀ t) / exp (u * γ₀ t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => deriv ε (γ₀ t) / (u * exp (u * γ₀ t))) (𝓝[>] 0) (𝓝 0) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ γ : ℝ → ℂ,
        TauCeti.IsPiecewiseC1On γ 0 1 → γ 0 = γ₀ s →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        MonotoneOn (fun t => (u * γ t).re) (Icc 0 1) →
        BoundedVariationOn (A 1 ∘ γ) (Icc 0 1) →
        BoundedVariationOn (A n ∘ γ) (Icc 0 1) →
        let V₁ := (eVariationOn (A 1 ∘ γ₀) (Ioc 0 s)).toReal +
          (eVariationOn (A 1 ∘ γ) (Icc 0 1)).toReal
        let VN := (eVariationOn (A n ∘ γ₀) (Ioc 0 s)).toReal +
          (eVariationOn (A n ∘ γ) (Icc 0 1)).toReal
        let B := 2 * ‖exp (u * γ 1)‖ / ‖u‖ ^ n * VN * Real.exp (2 * V₁ / ‖u‖)
        ‖ε (γ 1)‖ ≤ B ∧ ‖deriv ε (γ 1)‖ / ‖u‖ ≤ B := by
  sorry

end Complex
