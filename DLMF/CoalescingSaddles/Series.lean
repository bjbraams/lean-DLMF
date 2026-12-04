/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.AuxiliaryData
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.Analytic.OfScalarsUnique
import DLMF.CoalescingSaddles.DifferentialEquations.HyperbolicUmbilic
import DLMF.CoalescingSaddles.DifferentialEquations.Cuspoid
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContoursAndSymmetries
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Airy.Basic.Properties
import DLMF.Airy.IntegralRepresentations.Oscillatory
import Mathlib.Analysis.Calculus.Deriv.Star
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMF.CoalescingSaddles.DifferentialEquations.UmbilicWeightedIntegrals

/-!
# Convergent series for the canonical integrals

The convergent series of DLMF §36.8: the power series of the cuspoid integrals `Ψ_K(x)` in the
parameters (36.8.1–36.8.2), and the series in `z` of the hyperbolic umbilic (36.8.3) and elliptic
umbilic (36.8.4–36.8.6) integrals with Airy-function coefficients.

## Main results

* `cuspoidSeriesCoeff_zero`, `cuspoidSeriesCoeff_succ`: the recurrence for the coefficients
  `a_n(x)` of `exp(i ∑ xₘ tᵐ) = ∑ aₙ(x) tⁿ` (DLMF 36.8.2).
* `umbilicSeries_recurrence`: the recurrence for the polynomials `c_n`, `d_n` (DLMF 36.8.6).
* `hasSum_cuspoidIntegral_even`, `hasSum_cuspoidIntegral_odd`: the power series of `Ψ_K(x)`
  for even and odd `K` (DLMF 36.8.1).
* `hasSum_hyperbolicUmbilicIntegral`: `Ψ^{(H)}` as a series in `z` (DLMF 36.8.3).
* `hasSum_ellipticUmbilicIntegral`: `Ψ^{(E)}` as a series in `z` (DLMF 36.8.4).

## Implementation notes

The series are stated with `HasSum` (all of them converge absolutely, the canonical integrals
being entire in the parameters); the moments `∫ tⁿ exp(i t^{K+2}) dt` are written with gamma
functions. DLMF starts three of the four series of 36.8.3 at `n = 2, 2, 1`; the omitted terms
vanish because `d₀ = 0` and `c₁ = 0` (`umbilicSeriesD_zero`, `umbilicSeriesC_one`), so 36.8.3 is
stated as one series from `n = 0`.

Numerical checks (mpmath, rotated-contour quadrature): 36.8.1 for `K = 1, …, 4`, 36.8.3 and
36.8.4 at sample points, agreement to 19 digits.
-/

public noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace DLMF.CoalescingSaddles

/-! ### The recurrences 36.8.2 and 36.8.6 -/

/-- `a₀(x) = 1` (DLMF 36.8.2). -/
@[dlmf 36.8.E2]
theorem cuspoidSeriesCoeff_zero (K : ℕ) (x : Fin K → ℝ) : cuspoidSeriesCoeff K x 0 = 1 := by
  rw [cuspoidSeriesCoeff]

/-- `a_{n+1}(x) = (i/(n+1)) ∑_{p=0}^{min(n,K-1)} (p+1) x_{p+1} a_{n-p}(x)` (DLMF 36.8.2). -/
@[dlmf 36.8.E2]
theorem cuspoidSeriesCoeff_succ (K : ℕ) (x : Fin K → ℝ) (n : ℕ) :
    cuspoidSeriesCoeff K x (n + 1) = I / ((n : ℂ) + 1) * ∑ p : Fin (min (n + 1) K),
      (((p : ℕ) : ℂ) + 1) * ((x ⟨p, lt_of_lt_of_le p.isLt (min_le_right _ _)⟩ : ℝ) : ℂ) *
        cuspoidSeriesCoeff K x (n - p) := by
  rw [cuspoidSeriesCoeff]

/-- The recurrence 36.8.6: `c₀ = 1`, `d₀ = 0`, `c_{n+1} = c_n' + t d_n`, `d_{n+1} = c_n + d_n'`. -/
@[dlmf 36.8.E6]
theorem umbilicSeries_recurrence :
    umbilicSeriesC 0 = 1 ∧ umbilicSeriesD 0 = 0 ∧
      (∀ n, umbilicSeriesC (n + 1) =
        Polynomial.derivative (umbilicSeriesC n) + Polynomial.X * umbilicSeriesD n) ∧
      ∀ n, umbilicSeriesD (n + 1) = umbilicSeriesC n + Polynomial.derivative (umbilicSeriesD n) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- `d₀ = 0`. -/
theorem umbilicSeriesD_zero : umbilicSeriesD 0 = 0 := rfl

/-- `c₁ = 0`. -/
theorem umbilicSeriesC_one : umbilicSeriesC 1 = 0 := by
  simp [umbilicSeriesC, umbilicSeriesCD]

/-- `d₁ = 1`. -/
theorem umbilicSeriesD_one : umbilicSeriesD 1 = 1 := by
  simp [umbilicSeriesD, umbilicSeriesCD]

/-! ### Helpers for 36.8.1: Taylor coefficients and termwise integration

The coefficients `aₙ(x)` of 36.8.2 are the Taylor coefficients of the entire function
`exp(i ∑ₘ xₘ t^{m+1})` (`cuspoidSeriesCoeff_eq_iteratedDeriv_div_factorial`, by the Leibniz rule
applied to its differential equation); Cauchy's estimate bounds them (`norm_cuspoidSeriesCoeff_le`),
so that the series may be integrated termwise along the rotated contour against `exp(i t^{K+2})`
(`hasSum_cuspoidSeriesCoeff_mul_cuspoidMoment`, dominated convergence). The moments
`∫ tⁿ exp(i t^{K+2}) dt` are gamma functions (`cuspoidMoment_zero_eq`). -/

section CanonicalIntegrals
open MeasureTheory Set Filter Function
open scoped Nat Topology

/-- The lower-order part `∑ₘ xₘ t^{m+1}` of the cuspoid potential. -/
@[expose]
def cuspoidPotentialLower (K : ℕ) (x : Fin K → ℝ) (t : ℂ) : ℂ :=
  ∑ m : Fin K, ((x m : ℝ) : ℂ) * t ^ ((m : ℕ) + 1)

/-- Defining equation of `cuspoidPotentialLower`. -/
theorem cuspoidPotentialLower_def (K : ℕ) (x : Fin K → ℝ) (t : ℂ) :
    cuspoidPotentialLower K x t =
      ∑ m : Fin K, ((x m : ℝ) : ℂ) * t ^ ((m : ℕ) + 1) :=
  rfl

/-- Its derivative `∑ₘ (m+1) xₘ tᵐ`. -/
@[expose]
def cuspoidPotentialLowerDeriv (K : ℕ) (x : Fin K → ℝ) (t : ℂ) : ℂ :=
  ∑ m : Fin K, (((m : ℕ) : ℂ) + 1) * ((x m : ℝ) : ℂ) * t ^ (m : ℕ)

/-- Defining equation of `cuspoidPotentialLowerDeriv`. -/
theorem cuspoidPotentialLowerDeriv_def (K : ℕ) (x : Fin K → ℝ) (t : ℂ) :
    cuspoidPotentialLowerDeriv K x t =
      ∑ m : Fin K, (((m : ℕ) : ℂ) + 1) * ((x m : ℝ) : ℂ) * t ^ (m : ℕ) :=
  rfl

/-- The lower-order part `∑ₘ xₘ t^{m+1}` has derivative `∑ₘ (m+1) xₘ tᵐ`. -/
private lemma hasDerivAt_cuspoidPotentialLower (K : ℕ) (x : Fin K → ℝ) (t : ℂ) :
    HasDerivAt (cuspoidPotentialLower K x) (cuspoidPotentialLowerDeriv K x t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun (m : Fin K) _ =>
    (hasDerivAt_pow ((m : ℕ) + 1) t).const_mul ((x m : ℝ) : ℂ))
  unfold cuspoidPotentialLower cuspoidPotentialLowerDeriv
  convert h using 1
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast; ring

/-- Derivative of `exp(i ∑ₘ xₘ t^{m+1})`. -/
private lemma deriv_exp_I_mul_cuspoidPotentialLower (K : ℕ) (x : Fin K → ℝ) :
    deriv (fun t => exp (I * cuspoidPotentialLower K x t)) =
      (fun t => I * cuspoidPotentialLowerDeriv K x t) * fun t =>
          exp (I * cuspoidPotentialLower K x t) := by
  funext t
  rw [(((hasDerivAt_cuspoidPotentialLower K x t).const_mul I).cexp).deriv]
  simp only [Pi.mul_apply]; ring

/-- `i ∑ₘ (m+1) xₘ tᵐ` is smooth in `t`. -/
private lemma contDiff_I_mul_cuspoidPotentialLowerDeriv (K : ℕ) (x : Fin K → ℝ) {n : ℕ∞} :
    ContDiff ℂ n fun t => I * cuspoidPotentialLowerDeriv K x t := by
  unfold cuspoidPotentialLowerDeriv; fun_prop

/-- `exp(i ∑ₘ xₘ t^{m+1})` is smooth in `t`. -/
private lemma contDiff_exp_I_mul_cuspoidPotentialLower (K : ℕ) (x : Fin K → ℝ) {n : ℕ∞} :
    ContDiff ℂ n fun t => exp (I * cuspoidPotentialLower K x t) := by
  unfold cuspoidPotentialLower; fun_prop

/-- The `i`-th derivative at `0` of `i ∑ₘ (m+1) xₘ tᵐ` is `i (i+1) x_i i!` for `i < K` and `0`
otherwise. -/
private lemma iteratedDeriv_I_mul_cuspoidPotentialLowerDeriv_zero (K : ℕ) (x : Fin K → ℝ) (i : ℕ) :
    iteratedDeriv i (fun t => I * cuspoidPotentialLowerDeriv K x t) 0 =
      if h : i < K then I * (((i : ℂ) + 1) * ((x ⟨i, h⟩ : ℝ) : ℂ) * (i ! : ℂ)) else 0 := by
  rw [iteratedDeriv_const_mul_field]
  unfold cuspoidPotentialLowerDeriv
  rw [iteratedDeriv_fun_sum (fun m _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro m _ hm
      have : i ≠ (m : ℕ) := fun e => hm (Fin.ext e.symm)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]; · simp
    intro m _
    have : i ≠ (m : ℕ) := fun e => h (e ▸ m.isLt)
    simp [this]

/-- Rewrites the recurrence sum over `Fin (min (n+1) K)` as a sum over `range (n+1)` with a guard `i
< K`. -/
private lemma sum_fin_min_eq_sum_range_dite (K n : ℕ) (F : ℕ → ℂ) (x : Fin K → ℝ) :
    ∑ p : Fin (min (n + 1) K), (((p : ℕ) : ℂ) + 1) *
        ((x ⟨p, lt_of_lt_of_le p.isLt (min_le_right _ _)⟩ : ℝ) : ℂ) * F (n - p) =
      ∑ i ∈ Finset.range (n + 1),
        if h : i < K then ((i : ℂ) + 1) * ((x ⟨i, h⟩ : ℝ) : ℂ) * F (n - i) else 0 := by
  have h1 : ∑ p : Fin (min (n + 1) K), (((p : ℕ) : ℂ) + 1) *
      ((x ⟨p, lt_of_lt_of_le p.isLt (min_le_right _ _)⟩ : ℝ) : ℂ) * F (n - p) =
      ∑ p : Fin (min (n + 1) K), (fun i : ℕ =>
        if h : i < K then ((i : ℂ) + 1) * ((x ⟨i, h⟩ : ℝ) : ℂ) * F (n - i) else 0) p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [lt_of_lt_of_le p.isLt (min_le_right _ _), dite_true]
  rw [h1, ← Finset.sum_range (fun i : ℕ =>
    if h : i < K then ((i : ℂ) + 1) * ((x ⟨i, h⟩ : ℝ) : ℂ) * F (n - i) else 0)]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _)) fun i hi hni => ?_
  simp only [Finset.mem_range] at hi hni
  have : ¬ i < K := fun h => hni (lt_min hi h)
  simp [this]

/-- The coefficients `a_n(x)` of 36.8.2 are the Taylor coefficients of `exp(i ∑ₘ xₘ t^{m+1})`. -/
private lemma cuspoidSeriesCoeff_eq_iteratedDeriv_div_factorial (K : ℕ) (x : Fin K → ℝ) (n : ℕ) :
    cuspoidSeriesCoeff K x n =
      iteratedDeriv n (fun t => exp (I * cuspoidPotentialLower K x t)) 0 / (n ! : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [cuspoidSeriesCoeff, cuspoidPotentialLower]
  · rw [cuspoidSeriesCoeff, iteratedDeriv_succ', deriv_exp_I_mul_cuspoidPotentialLower,
      iteratedDeriv_mul (contDiff_I_mul_cuspoidPotentialLowerDeriv K x).contDiffAt
        (contDiff_exp_I_mul_cuspoidPotentialLower K x).contDiffAt]
    simp only [iteratedDeriv_I_mul_cuspoidPotentialLowerDeriv_zero]
    have hterm : ∀ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℂ) *
        (if h : i < K then I * (((i : ℂ) + 1) * ((x ⟨i, h⟩ : ℝ) : ℂ) * (i ! : ℂ)) else 0) *
        iteratedDeriv (n - i) (fun t => exp (I * cuspoidPotentialLower K x t)) 0 =
        (n ! : ℂ) * I * (if h : i < K then ((i : ℂ) + 1) * ((x ⟨i, h⟩ : ℝ) : ℂ) *
          cuspoidSeriesCoeff K x (n - i) else 0) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc := ih (n - i) (by omega)
      have hf : ((n - i) ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
      have hD : iteratedDeriv (n - i) (fun t => exp (I * cuspoidPotentialLower K x t)) 0 =
          ((n - i) ! : ℂ) * cuspoidSeriesCoeff K x (n - i) := by
        rw [hc]; field_simp
      have hcf : ((n.choose i : ℕ) : ℂ) * (i ! : ℂ) * ((n - i) ! : ℂ) = (n ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      rw [hD]
      split_ifs
      · linear_combination (I * ((i : ℂ) + 1) * ((x ⟨i, by assumption⟩ : ℝ) : ℂ) *
          cuspoidSeriesCoeff K x (n - i)) * hcf
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← sum_fin_min_eq_sum_range_dite]
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ]; push_cast
    field_simp

/-- `exp(i ∑ₘ xₘ t^{m+1})` is entire. -/
private lemma differentiable_exp_I_mul_cuspoidPotentialLower (K : ℕ) (x : Fin K → ℝ) :
    Differentiable ℂ fun t => exp (I * cuspoidPotentialLower K x t) :=
  (contDiff_exp_I_mul_cuspoidPotentialLower K x (n := 1)).differentiable one_ne_zero

/-- `exp(i ∑ₘ xₘ t^{m+1}) = ∑ aₙ(x) tⁿ` for all complex `t` (DLMF 36.8.2). -/
private lemma hasSum_cuspoidSeriesCoeff_mul_pow (K : ℕ) (x : Fin K → ℝ) (t : ℂ) :
    HasSum (fun n => cuspoidSeriesCoeff K x n * t ^ n) (exp (I * cuspoidPotentialLower K x t)) := by
  have h := Complex.hasSum_taylorSeries_of_entire
      (differentiable_exp_I_mul_cuspoidPotentialLower K x) 0 t
  convert h using 1
  funext n
  rw [cuspoidSeriesCoeff_eq_iteratedDeriv_div_factorial, sub_zero, smul_eq_mul, smul_eq_mul]
  field_simp

/-- `‖∑ₘ xₘ t^{m+1}‖ ≤ ∑ₘ |xₘ| ‖t‖^{m+1}`. -/
private lemma norm_cuspoidPotentialLower_le (K : ℕ) (x : Fin K → ℝ) (t : ℂ) :
    ‖cuspoidPotentialLower K x t‖ ≤ ∑ m : Fin K, |x m| * ‖t‖ ^ ((m : ℕ) + 1) := by
  unfold cuspoidPotentialLower
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Cauchy's estimate for the coefficients `aₙ(x)`. -/
private lemma norm_cuspoidSeriesCoeff_le (K : ℕ) (x : Fin K → ℝ) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ‖cuspoidSeriesCoeff K x n‖ ≤
      Real.exp (∑ m : Fin K, |x m| * R ^ ((m : ℕ) + 1)) / R ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (differentiable_exp_I_mul_cuspoidPotentialLower K x).diffContOnCl
    (C := Real.exp (∑ m : Fin K, |x m| * R ^ ((m : ℕ) + 1))) (c := 0) (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [norm_exp]
      refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
      rw [norm_mul, norm_I, one_mul, ← hz]
      exact norm_cuspoidPotentialLower_le K x z)
  rw [cuspoidSeriesCoeff_eq_iteratedDeriv_div_factorial, norm_div, norm_natCast]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf]
  calc _ ≤ (n ! : ℝ) * Real.exp (∑ m : Fin K, |x m| * R ^ ((m : ℕ) + 1)) / R ^ n := h
    _ = _ := by ring

/-- `∑ ‖aₙ(x)‖ ρⁿ` converges, with sum at most `2 exp(∑ₘ |xₘ| (2ρ+1)^{m+1})`. -/
private lemma summable_norm_cuspoidSeriesCoeff_mul_pow (K : ℕ) (x : Fin K → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (fun n => ‖cuspoidSeriesCoeff K x n‖ * ρ ^ n) ∧
      ∑' n, ‖cuspoidSeriesCoeff K x n‖ * ρ ^ n ≤
        2 * Real.exp (∑ m : Fin K, |x m| * (2 * ρ + 1) ^ ((m : ℕ) + 1)) := by
  set M := Real.exp (∑ m : Fin K, |x m| * (2 * ρ + 1) ^ ((m : ℕ) + 1))
  have hR : 0 < 2 * ρ + 1 := by linarith
  have hb : ∀ n, ‖cuspoidSeriesCoeff K x n‖ * ρ ^ n ≤ M * (1 / 2) ^ n := by
    intro n
    have h1 := norm_cuspoidSeriesCoeff_le K x n hR
    have h2 : ρ ^ n ≤ (2 * ρ + 1) ^ n * (1 / 2) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hρ (by linarith) n
    calc ‖cuspoidSeriesCoeff K x n‖ * ρ ^ n ≤ (M / (2 * ρ + 1) ^ n) * ((2 * ρ + 1) ^ n *
          (1 / 2) ^ n) := mul_le_mul h1 h2 (pow_nonneg hρ n) (by positivity)
      _ = M * (1 / 2) ^ n := by field_simp
  have hg : Summable fun n : ℕ => M * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have hs : Summable (fun n => ‖cuspoidSeriesCoeff K x n‖ * ρ ^ n) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hb hg
  refine ⟨hs, (hs.tsum_le_tsum hb hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- `(2a + 1)^K ≤ 3^K (1 + a^K)` for `a ≥ 0`. -/
private lemma two_mul_add_one_pow_le (K : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (2 * a + 1) ^ K ≤ 3 ^ K * (1 + a ^ K) := by
  rcases le_total a 1 with h | h
  · have : (2 * a + 1) ^ K ≤ 3 ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
    have := pow_nonneg ha K
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) K]
  · have : (2 * a + 1) ^ K ≤ (3 * a) ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
    rw [mul_pow] at this
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) K]

/-- The exponent bound behind the majorant of the termwise integrated series. -/
private lemma cuspoidSeries_majorant_exponent_le (K : ℕ) (x : Fin K → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ m : Fin K, |x m| * (2 * a + 1) ^ ((m : ℕ) + 1) - a ^ (K + 2) ≤
      (∑ m, |x m|) * 3 ^ K + (∑ m, |x m|) * 3 ^ K * (1 + 2 * ((∑ m, |x m|) * 3 ^ K)) ^ K +
        1 / 2 - a ^ 2 / 2 := by
  set S := ∑ m, |x m|
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ => abs_nonneg _
  have h1 : ∑ m : Fin K, |x m| * (2 * a + 1) ^ ((m : ℕ) + 1) ≤ S * (2 * a + 1) ^ K := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact pow_le_pow_right₀ (by linarith) m.isLt
  have h2 := two_mul_add_one_pow_le K ha
  have h3 := mul_pow_le_pow_add_two_div_two_add K ha
      (mul_nonneg hS (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) K))
  have h4 := sq_sub_one_le_pow_add_two K ha
  have h5 : S * (2 * a + 1) ^ K ≤ S * 3 ^ K + S * 3 ^ K * a ^ K := by
    have := mul_le_mul_of_nonneg_left h2 hS; nlinarith
  nlinarith

/-- The majorant `2 exp(∑ₘ |xₘ| (2|r| + 1)^{m+1}) exp(-|r|^{K+2})` is integrable on `ℝ`. -/
private lemma integrable_cuspoidSeries_majorant (K : ℕ) (x : Fin K → ℝ) :
    Integrable fun r : ℝ => 2 * Real.exp (∑ m : Fin K, |x m| * (2 * |r| + 1) ^ ((m : ℕ) + 1)) *
      Real.exp (-|r| ^ (K + 2)) := by
  set S := ∑ m, |x m| with hS
  set c := S * 3 ^ K + S * 3 ^ K * (1 + 2 * (S * 3 ^ K)) ^ K + 1 / 2 with hc
  refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (2 * Real.exp c)).mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have := cuspoidSeries_majorant_exponent_le K x (abs_nonneg r)
  rw [sq_abs, ← hS] at this
  rw [hc]; linarith

/-- On the rotated contour the leading factor has modulus `‖exp(i t(r)^{K+2})‖ = exp(-|r|^{K+2})`.
-/
private lemma norm_exp_I_mul_cuspoidContour_pow (K : ℕ) (r : ℝ) :
    ‖exp (I * cuspoidContour K r ^ (K + 2))‖ = Real.exp (-|r| ^ (K + 2)) := by
  rw [norm_exp, cuspoidContour_pow, ← mul_assoc, I_mul_I]
  congr 1
  rw [neg_one_mul, neg_re, ofReal_re]

/-- Termwise integration of `exp(i ∑ xₘ t^{m+1}) = ∑ aₙ tⁿ` along the rotated contour:
`Ψ_K(x) = ∑ₙ aₙ(x) ∫ tⁿ exp(i t^{K+2}) dt`. -/
private lemma hasSum_cuspoidSeriesCoeff_mul_cuspoidMoment (K : ℕ) (x : Fin K → ℝ) :
    HasSum (fun n => cuspoidSeriesCoeff K x n * cuspoidMoment K 0 n) (cuspoidIntegral K x) := by
  have hpot0 : ∀ t, cuspoidPotential K t 0 = t ^ (K + 2) := fun t => by simp [cuspoidPotential]
  have hpot : ∀ t, cuspoidPotential K t x = t ^ (K + 2) +
      cuspoidPotentialLower K x t := fun t => rfl
  set F : ℕ → ℝ → ℂ := fun n r => cuspoidContourDir K r *
    (cuspoidSeriesCoeff K x n * cuspoidContour K r ^ n) *
      exp (I * cuspoidContour K r ^ (K + 2)) with hF
  have hint : ∀ n, ∫ r, F n r = cuspoidSeriesCoeff K x n * cuspoidMoment K 0 n := by
    intro n
    rw [cuspoidMoment, ← integral_const_mul]
    congr 1; funext r
    rw [hF, hpot0]; ring
  simp only [← hint]
  have hnorm : ∀ n r, ‖F n r‖ =
      ‖cuspoidSeriesCoeff K x n‖ * |r| ^ n * Real.exp (-|r| ^ (K + 2)) := by
    intro n r
    rw [hF, norm_mul, norm_mul, norm_mul, norm_cuspoidContourDir, norm_pow, norm_cuspoidContour,
      norm_exp_I_mul_cuspoidContour_pow, one_mul]
  unfold cuspoidIntegral
  refine hasSum_integral_of_dominated_convergence
    (fun n r => ‖cuspoidSeriesCoeff K x n‖ * |r| ^ n * Real.exp (-|r| ^ (K + 2)))
    (fun n => ?_) (fun n => ae_of_all _ fun r => (hnorm n r).le)
    (ae_of_all _ fun r =>
        ((summable_norm_cuspoidSeriesCoeff_mul_pow K x (abs_nonneg r)).1.mul_right _)) ?_
    (ae_of_all _ fun r => ?_)
  · exact ((measurable_cuspoidContourDir K).mul (measurable_const.mul
      ((measurable_cuspoidContour K).pow_const n))).mul (measurable_exp.comp
        (measurable_const.mul ((measurable_cuspoidContour K).pow_const _))) |>.aestronglyMeasurable
  · refine (integrable_cuspoidSeries_majorant K x).mono' ?_ (ae_of_all _ fun r => ?_)
    · exact (Measurable.tsum fun n => by fun_prop).aestronglyMeasurable
    · rw [tsum_mul_right, Real.norm_eq_abs, abs_of_nonneg (by
        exact mul_nonneg (tsum_nonneg fun n => by positivity) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
          (summable_norm_cuspoidSeriesCoeff_mul_pow K x (abs_nonneg r)).2
        (Real.exp_pos _).le
  · have h := ((hasSum_cuspoidSeriesCoeff_mul_pow K x (cuspoidContour K r)).mul_left
      (cuspoidContourDir K r)).mul_right (exp (I * cuspoidContour K r ^ (K + 2)))
    convert h using 1
    rw [hpot, mul_add, exp_add]; ring

/-- `∫_0^∞ rⁿ exp(-r^{K+2}) dr = Γ((n+1)/(K+2))/(K+2)`. -/
private lemma integral_Ioi_pow_mul_exp_neg_pow (K n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-r ^ (K + 2)) =
      1 / ((K : ℝ) + 2) * Real.Gamma ((n + 1) / ((K : ℝ) + 2)) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (K : ℝ) + 2) (q := (n : ℝ)) (by positivity)
    (by have := n.cast_nonneg (α := ℝ); linarith)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [Real.rpow_natCast, show ((K : ℝ) + 2) = ((K + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- The moments `∫ tⁿ exp(i t^{K+2}) dt` over the rotated contour:
`(e^{i(n+1)θ} + (-1)ⁿ d₋^{n+1}) Γ((n+1)/(K+2))/(K+2)`, with `d₋` the direction for `r < 0`. -/
private lemma cuspoidMoment_zero_eq (K n : ℕ) :
    cuspoidMoment K 0 n = (exp ((cuspoidAngle K : ℂ) * I) ^ (n + 1) +
      (-1) ^ n * cuspoidContourDir K (-1) ^ (n + 1)) *
        ((1 / ((K : ℝ) + 2) * Real.Gamma ((n + 1) / ((K : ℝ) + 2)) : ℝ) : ℂ) := by
  set G : ℂ := ((1 / ((K : ℝ) + 2) * Real.Gamma ((n + 1) / ((K : ℝ) + 2)) : ℝ) : ℂ)
  have hf : ∀ r : ℝ, cuspoidContourDir K r * cuspoidContour K r ^ n *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      cuspoidContourDir K r ^ (n + 1) * (r : ℂ) ^ n *
        ((Real.exp (-|r| ^ (K + 2)) : ℝ) : ℂ) := by
    intro r
    have hp : cuspoidPotential K (cuspoidContour K r) 0 = cuspoidContour K r ^ (K + 2) := by
      simp [cuspoidPotential]
    rw [hp, cuspoidContour_pow, ← mul_assoc, I_mul_I, ofReal_exp]
    rw [cuspoidContour]; push_cast; ring_nf
  have hint := integrable_cuspoidMomentIntegrand K 0 n
  unfold cuspoidMoment
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := 0)]
  have hI : ∫ r in Ioi (0 : ℝ), (((r ^ n * Real.exp (-r ^ (K + 2)) : ℝ)) : ℂ) = G := by
    rw [integral_complex_ofReal, integral_Ioi_pow_mul_exp_neg_pow]
  have hR : ∫ r in Ioi (0 : ℝ), cuspoidContourDir K r * cuspoidContour K r ^ n *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      exp ((cuspoidAngle K : ℂ) * I) ^ (n + 1) * G := by
    rw [← hI, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [hf, cuspoidContourDir_of_nonneg K hr.le, abs_of_pos hr]; push_cast; ring
  have hL : ∫ r in Iic (0 : ℝ), cuspoidContourDir K r * cuspoidContour K r ^ n *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      (-1) ^ n * cuspoidContourDir K (-1) ^ (n + 1) * G := by
    have := integral_comp_neg_Ioi 0 (fun r => cuspoidContourDir K r * cuspoidContour K r ^ n *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0))
    rw [neg_zero] at this
    rw [← this, ← hI, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [hf, cuspoidContourDir_of_neg (neg_neg_of_pos hr), abs_neg, abs_of_pos hr]; push_cast; ring
  rw [hL, hR]; ring

/-- `e^{i(n+1)θ} + (-1)ⁿ e^{-i(n+1)θ} = 2 iⁿ cos(nπ/2 - (n+1)θ)`. -/
private lemma exp_pow_succ_add_neg_one_pow_mul (θ : ℝ) (n : ℕ) :
    exp ((θ : ℂ) * I) ^ (n + 1) + (-1) ^ n * exp (-(θ : ℂ) * I) ^ (n + 1) =
      2 * I ^ n * (Real.cos (n * π / 2 - (n + 1) * θ) : ℂ) := by
  have e1 : exp ((θ : ℂ) * I) ^ (n + 1) = exp ((((n + 1) * θ : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul]; push_cast; ring_nf
  have e2 : exp (-(θ : ℂ) * I) ^ (n + 1) = exp (-(((n + 1) * θ : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul]; push_cast; ring_nf
  have e3 : (-1 : ℂ) ^ n = exp (((n * π : ℝ) : ℂ) * I) := by
    rw [← exp_pi_mul_I, ← exp_nat_mul]; push_cast; ring_nf
  have e4 : I ^ n = exp (((n * π / 2 : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← exp_pi_div_two_mul_I]
    rw [← exp_nat_mul]; push_cast; ring_nf
  rw [e1, e2, e3, e4, ofReal_cos, Complex.cos]
  have : 2 * exp (((n * π / 2 : ℝ) : ℂ) * I) * ((exp ((((n * π / 2 - (n + 1) * θ : ℝ)) : ℂ) * I) +
      exp (-(((n * π / 2 - (n + 1) * θ : ℝ)) : ℂ) * I)) / 2) =
      exp (((n * π / 2 : ℝ) : ℂ) * I + (((n * π / 2 - (n + 1) * θ : ℝ)) : ℂ) * I) +
      exp (((n * π / 2 : ℝ) : ℂ) * I + -(((n * π / 2 - (n + 1) * θ : ℝ)) : ℂ) * I) := by
    rw [exp_add, exp_add]; ring
  rw [this, ← exp_add, add_comm]
  congr 2 <;> push_cast <;> ring

/-! ### Helpers for 36.8.3: termwise integration of `exp(izst)`

`Ai^{(n)} = cₙ Ai + dₙ Ai'` (`hasDerivAt_airyAiIteratedDeriv`, from 36.8.6 and the Airy equation),
so that the fold moments `∫ sⁿ exp(i(s³ + xs)) ds` are Airy derivatives (`cuspoidMoment_one_eq`,
from 36.2.13 and differentiation under the integral sign); expanding `exp(izst)` in the
hyperbolic umbilic integral and integrating termwise over the product contour gives a series
of products of fold moments (`hasSum_hyperbolicUmbilicIntegral_cuspoidMoment`). -/

/-- `Ai^{(n)}(w) = cₙ(w) Ai(w) + dₙ(w) Ai'(w)` (the polynomials of 36.8.6). -/
@[expose]
def airyAiIteratedDeriv (n : ℕ) (w : ℂ) : ℂ :=
  (umbilicSeriesC n).eval w * Airy.airyAi w + (umbilicSeriesD n).eval w * Airy.airyAiDeriv w

/-- Defining equation of `airyAiIteratedDeriv`. -/
theorem airyAiIteratedDeriv_def (n : ℕ) (w : ℂ) :
    airyAiIteratedDeriv n w =
      (umbilicSeriesC n).eval w * Airy.airyAi w + (umbilicSeriesD n).eval w * Airy.airyAiDeriv w :=
  rfl

/-- `Ai^{(n)}` in the form `cₙ Ai + dₙ Ai'` has derivative `Ai^{(n+1)}`. -/
private lemma hasDerivAt_airyAiIteratedDeriv (n : ℕ) (w : ℂ) :
    HasDerivAt (airyAiIteratedDeriv n) (airyAiIteratedDeriv (n + 1) w) w := by
  unfold airyAiIteratedDeriv
  have h := (((umbilicSeriesC n).hasDerivAt w).mul (Airy.hasDerivAt_airyAi w)).add
    (((umbilicSeriesD n).hasDerivAt w).mul (Airy.hasDerivAt_airyAiDeriv w))
  convert h using 1
  obtain ⟨-, -, hc, hd⟩ := umbilicSeries_recurrence
  rw [hc, hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- Iterated derivatives of `s ↦ Ai(s/a)` for real `s`. -/
private lemma iteratedDeriv_airyAi_div (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => Airy.airyAi (((s / a : ℝ)) : ℂ)) =
      fun s : ℝ => ((a⁻¹ : ℝ) : ℂ) ^ n * airyAiIteratedDeriv n (((s / a : ℝ)) : ℂ) := by
  induction n with
  | zero =>
    funext s; simp [airyAiIteratedDeriv, umbilicSeriesC, umbilicSeriesD, umbilicSeriesCD]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h1 : HasDerivAt (fun s : ℝ => (((s / a : ℝ)) : ℂ)) ((a⁻¹ : ℝ) : ℂ) s := by
      have := ((hasDerivAt_id s).div_const a).ofReal_comp
      simpa [div_eq_mul_inv] using this
    have h2 := ((hasDerivAt_airyAiIteratedDeriv n _).comp s h1).const_mul (((a⁻¹ : ℝ) : ℂ) ^ n)
    rw [show (fun s : ℝ => ((a⁻¹ : ℝ) : ℂ) ^ n * airyAiIteratedDeriv n (((s / a : ℝ)) : ℂ)) =
      fun y => ((a⁻¹ : ℝ) : ℂ) ^ n *
          (airyAiIteratedDeriv n ∘ fun s : ℝ => (((s / a : ℝ)) : ℂ)) y from rfl,
      h2.deriv]; ring

/-- The fold moments: `∫ sⁿ exp(i(s³ + Xs)) ds = (-i)ⁿ (2π/a) a^{-n} Ai^{(n)}(X/a)`,
`a = 3^{1/3}`. -/
private lemma cuspoidMoment_one_eq (X : ℝ) (n : ℕ) :
    cuspoidMoment 1 ![X] n = (-I) ^ n * (2 * π / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
      ((((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) ^ n *
        airyAiIteratedDeriv n (((X / (3 : ℝ) ^ (1 / 3 : ℝ) : ℝ)) : ℂ) := by
  have h := iteratedDeriv_cuspoidIntegral_update 1 ![X] 0 n
  have hu : ∀ s : ℝ, update ![X] 0 s = ![s] := fun s => by
    funext m; fin_cases m; simp
  simp only [hu, cuspoidIntegral_one, iteratedDeriv_const_mul_field,
    iteratedDeriv_airyAi_div, Fin.val_zero, zero_add, mul_one, Matrix.cons_val_fin_one] at h
  have hI := neg_I_pow_mul_I_pow n
  linear_combination (-I) ^ n * h.symm + cuspoidMoment 1 ![X] n * hI.symm

/-- The fold factor `exp(i(s³ + Xs))` on the cubic V-contour. -/
@[expose]
def foldContourExp (X σ : ℝ) : ℂ := exp (I * cuspoidPotential 1 (cuspoidContour 1 σ) ![X])

/-- Defining equation of `foldContourExp`. -/
theorem foldContourExp_def (X σ : ℝ) :
    foldContourExp X σ =
      exp (I * cuspoidPotential 1 (cuspoidContour 1 σ) ![X]) :=
  rfl

/-- The fold factor on the cubic V-contour is measurable. -/
private lemma measurable_foldContourExp (X : ℝ) : Measurable (foldContourExp X) :=
  measurable_exp.comp (measurable_const.mul
    ((continuous_cuspoidPotential 1 ![X]).measurable.comp (measurable_cuspoidContour 1)))

/-- The fold factor is bounded by `exp(-|σ|³ + |X|(1 + |σ|))`. -/
private lemma norm_foldContourExp_le (X σ : ℝ) :
    ‖foldContourExp X σ‖ ≤ Real.exp (-|σ| ^ 3 + |X| * (1 + |σ|)) := by
  rw [foldContourExp, norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h := le_im_cuspoidPotential_cuspoidContour 1 ![X] σ
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, pow_one,
    show (1 : ℕ) + 2 = 3 from rfl] at h
  have : (I * cuspoidPotential 1 (cuspoidContour 1 σ) ![X]).re =
      -(cuspoidPotential 1 (cuspoidContour 1 σ) ![X]).im := by simp [mul_re]
  rw [this]; linarith

/-- On the product of V-contours the hyperbolic umbilic phase factor splits as fold factor in `x`,
fold factor in `y`, and `exp(i z s t)`. -/
private lemma exp_I_mul_hyperbolicUmbilicPotential_eq_foldContourExp (σ τ x y z : ℝ) :
    exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 σ) (cuspoidContour 1 τ) x y z) =
      foldContourExp x σ * foldContourExp y τ *
        exp (I * z * cuspoidContour 1 σ * cuspoidContour 1 τ) := by
  rw [foldContourExp, foldContourExp, ← exp_add, ← exp_add]
  congr 1
  simp only [hyperbolicUmbilicPotential, cuspoidPotential, Fin.sum_univ_one,
    Matrix.cons_val_fin_one, Fin.val_zero, zero_add, pow_one]
  ring

/-- The majorant `‖e₁(σ)‖ ‖e₂(τ)‖ exp(|z||σ||τ|)` is integrable on `ℝ²`. -/
private lemma integrable_hyperbolicUmbilic_majorant (x y z : ℝ) :
    Integrable fun p : ℝ × ℝ => ‖foldContourExp x p.1‖ * ‖foldContourExp y p.2‖ *
      Real.exp (|z| * |p.1| * |p.2|) := by
  set C := |x| + |y| + |z|
  have hC : 0 ≤ C := by positivity
  set B := (3 * C + 1) / 2 with hB
  refine ((integrable_abs_pow_mul_exp_neg_half_sq_prod 0 0).const_mul
      (Real.exp (2 * C + 2 * (B ^ 3 + B)))).mono'
    (((((measurable_foldContourExp x).comp measurable_fst).norm).mul
      (((measurable_foldContourExp y).comp measurable_snd).norm)).mul
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h1 := norm_foldContourExp_le x p.1
  have h2 := norm_foldContourExp_le y p.2
  have hσ := quadratic_add_linear_le_cube_add (abs_nonneg p.1) hC
  have hτ := quadratic_add_linear_le_cube_add (abs_nonneg p.2) hC
  rw [← hB] at hσ hτ
  have hst : 2 * (|p.1| * |p.2|) ≤ |p.1| ^ 2 + |p.2| ^ 2 := by
    nlinarith [sq_nonneg (|p.1| - |p.2|)]
  have hz : |z| * |p.1| * |p.2| ≤ C * (|p.1| ^ 2 + |p.2| ^ 2) / 2 := by
    have : |z| ≤ C := by linarith [abs_nonneg x, abs_nonneg y]
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2))
    nlinarith
  have hx : |x| * (1 + |p.1|) ≤ C * (1 + |p.1|) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg y, abs_nonneg z]) (by positivity)
  have hy : |y| * (1 + |p.2|) ≤ C * (1 + |p.2|) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x, abs_nonneg z]) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖foldContourExp x p.1‖ * ‖foldContourExp y p.2‖ * Real.exp (|z| * |p.1| * |p.2|)
      ≤ Real.exp (-|p.1| ^ 3 + |x| * (1 + |p.1|)) * Real.exp (-|p.2| ^ 3 + |y| * (1 + |p.2|)) *
          Real.exp (|z| * |p.1| * |p.2|) := by gcongr
    _ = Real.exp ((-|p.1| ^ 3 + |x| * (1 + |p.1|)) + (-|p.2| ^ 3 + |y| * (1 + |p.2|)) +
          |z| * |p.1| * |p.2|) := by simp only [← Real.exp_add]
    _ ≤ Real.exp ((2 * C + 2 * (B ^ 3 + B)) + (-(1 / 2) * p.1 ^ 2 + -(1 / 2) * p.2 ^ 2)) := by
        apply Real.exp_le_exp.mpr
        rw [← sq_abs p.1, ← sq_abs p.2]
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; simp [Real.exp_add]

/-- Termwise integration of `exp(izst) = ∑ (izst)ⁿ/n!`:
`Ψ^{(H)}(x, y, z) = ∑ₙ (iz)ⁿ/n! (∫ sⁿ e^{i(s³+xs)} ds)(∫ tⁿ e^{i(t³+yt)} dt)`. -/
private lemma hasSum_hyperbolicUmbilicIntegral_cuspoidMoment (x y z : ℝ) :
    HasSum (fun n : ℕ => (I * z) ^ n / (n ! : ℂ) *
      (cuspoidMoment 1 ![x] n * cuspoidMoment 1 ![y] n)) (hyperbolicUmbilicIntegral x y z) := by
  set F : ℕ → ℝ × ℝ → ℂ := fun n p =>
    (cuspoidContourDir 1 p.1 * cuspoidContour 1 p.1 ^ n * foldContourExp x p.1) *
      (cuspoidContourDir 1 p.2 * cuspoidContour 1 p.2 ^ n * foldContourExp y p.2) *
        ((I * z) ^ n / (n ! : ℂ)) with hF
  have hint : ∀ n, ∫ p, F n p = (I * z) ^ n / (n ! : ℂ) *
      (cuspoidMoment 1 ![x] n * cuspoidMoment 1 ![y] n) := by
    intro n
    rw [hF, integral_mul_const, Measure.volume_eq_prod,
      integral_prod_mul (fun σ => cuspoidContourDir 1 σ * cuspoidContour 1 σ ^ n *
        foldContourExp x σ) (fun τ => cuspoidContourDir 1 τ * cuspoidContour 1 τ ^ n *
        foldContourExp y τ)]
    simp only [cuspoidMoment, foldContourExp]; ring
  simp only [← hint]
  have hnorm : ∀ n p, ‖F n p‖ = ‖foldContourExp x p.1‖ * ‖foldContourExp y p.2‖ *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)) := by
    intro n p
    rw [hF]
    simp only [norm_mul, norm_div, norm_pow, norm_cuspoidContourDir, norm_cuspoidContour,
      norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    ring
  have htsum : (fun p : ℝ × ℝ => ∑' n, ‖foldContourExp x p.1‖ * ‖foldContourExp y p.2‖ *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ))) = fun p => ‖foldContourExp x p.1‖ *
        ‖foldContourExp y p.2‖ * Real.exp (|z| * |p.1| * |p.2|) := by
    funext p; rw [tsum_mul_left, (Real.hasSum_pow_div_factorial _).tsum_eq]
  have hmeas : ∀ n, Measurable (F n) := by
    intro n
    have h1 := ((measurable_cuspoidContourDir 1).mul
      ((measurable_cuspoidContour 1).pow_const n)).mul (measurable_foldContourExp x)
    have h2 := ((measurable_cuspoidContourDir 1).mul
      ((measurable_cuspoidContour 1).pow_const n)).mul (measurable_foldContourExp y)
    exact ((h1.comp measurable_fst).mul (h2.comp measurable_snd)).mul_const _
  unfold hyperbolicUmbilicIntegral
  refine hasSum_integral_of_dominated_convergence
    (fun n p => ‖foldContourExp x p.1‖ * ‖foldContourExp y p.2‖ *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)))
    (fun n => (hmeas n).aestronglyMeasurable) (fun n => ae_of_all _ fun p => (hnorm n p).le)
    (ae_of_all _ fun p => (Real.summable_pow_div_factorial _).mul_left _) ?_
    (ae_of_all _ fun p => ?_)
  · rw [htsum]; exact integrable_hyperbolicUmbilic_majorant x y z
  · have h := (Complex.hasSum_pow_div_factorial (I * z * cuspoidContour 1 p.1 * cuspoidContour 1
      p.2)).mul_left
      (cuspoidContourDir 1 p.1 * foldContourExp x p.1 *
          (cuspoidContourDir 1 p.2 * foldContourExp y p.2))
    rw [exp_I_mul_hyperbolicUmbilicPotential_eq_foldContourExp]
    convert h using 1
    · funext n; rw [hF]; simp only [mul_pow]; ring
    · ring

end CanonicalIntegrals
/-! ### Cuspoids (36.8.1) -/

/-- The power series of the cuspoid canonical integral for even `K` (DLMF 36.8.1):
`Ψ_K(x) = (2/(K+2)) ∑_{n≥0} exp(iπ(2n+1)/(2(K+2))) Γ((2n+1)/(K+2)) a_{2n}(x)`. -/
@[dlmf 36.8.E1]
theorem hasSum_cuspoidIntegral_even (K : ℕ) (hK : Even K) (x : Fin K → ℝ) :
    HasSum (fun n : ℕ => 2 / ((K : ℂ) + 2) *
        exp (I * (π * (2 * n + 1) / (2 * ((K : ℂ) + 2)))) *
        (Real.Gamma ((2 * n + 1) / ((K : ℝ) + 2)) : ℂ) * cuspoidSeriesCoeff K x (2 * n))
      (cuspoidIntegral K x) := by
  have hd : cuspoidContourDir K (-1) = exp ((cuspoidAngle K : ℂ) * I) := by
    rw [cuspoidContourDir_neg_one, ite_eq_left hK]
  have h := hasSum_cuspoidSeriesCoeff_mul_cuspoidMoment K x
  rw [← (show Function.Injective (fun n : ℕ => 2 * n) from
    fun a b h => by simpa using h).hasSum_iff] at h
  · convert h using 1
    funext n
    simp only [Function.comp_apply, cuspoidMoment_zero_eq, hd, pow_mul, neg_one_sq, one_pow,
      one_mul]
    rw [← exp_nat_mul]
    have hK2 : ((K : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (K : ℝ) + 2 ≠ 0 by positivity)
    unfold cuspoidAngle
    push_cast
    field_simp
    ring_nf
  · intro m hm
    have hodd : ¬ Even m := fun he => hm ⟨m / 2, by
      obtain ⟨k, hk⟩ := he; simp only; omega⟩
    rw [cuspoidMoment_zero_eq, hd, (Nat.not_even_iff_odd.mp hodd).neg_one_pow]
    ring

/-- The power series of the cuspoid canonical integral for odd `K` (DLMF 36.8.1):
`Ψ_K(x) = (2/(K+2)) ∑_{n≥0} iⁿ cos(π(n(K+1)-1)/(2(K+2))) Γ((n+1)/(K+2)) a_n(x)`. -/
@[dlmf 36.8.E1]
theorem hasSum_cuspoidIntegral_odd (K : ℕ) (hK : ¬ Even K) (x : Fin K → ℝ) :
    HasSum (fun n : ℕ => 2 / ((K : ℂ) + 2) * I ^ n *
        (Real.cos (π * (n * ((K : ℝ) + 1) - 1) / (2 * ((K : ℝ) + 2))) : ℂ) *
        (Real.Gamma ((n + 1) / ((K : ℝ) + 2)) : ℂ) * cuspoidSeriesCoeff K x n)
      (cuspoidIntegral K x) := by
  have hd : cuspoidContourDir K (-1) = exp (-(cuspoidAngle K : ℂ) * I) := by
    rw [cuspoidContourDir_neg_one, ite_eq_right hK]
  convert hasSum_cuspoidSeriesCoeff_mul_cuspoidMoment K x using 1
  funext n
  rw [cuspoidMoment_zero_eq, hd, exp_pow_succ_add_neg_one_pow_mul]
  have harg : (n : ℝ) * π / 2 - (n + 1) * cuspoidAngle K =
      π * (n * ((K : ℝ) + 1) - 1) / (2 * ((K : ℝ) + 2)) := by
    unfold cuspoidAngle; field_simp; ring
  rw [harg]
  have hK2 : ((K : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (K : ℝ) + 2 ≠ 0 by positivity)
  push_cast
  field_simp

/-! ### Umbilics (36.8.3–36.8.5) -/

/-- The series of the hyperbolic umbilic canonical integral in `z` (DLMF 36.8.3):
`(3^{2/3}/(4π²)) Ψ^{(H)}(3^{1/3}x) = ∑ₙ (-3^{-1/3} i z)ⁿ/n! (Ai(x)Ai(y) cₙ(x)cₙ(y)
  + Ai(x)Ai'(y) cₙ(x)dₙ(y) + Ai'(x)Ai(y) dₙ(x)cₙ(y) + Ai'(x)Ai'(y) dₙ(x)dₙ(y))`, where
`3^{1/3}x = (3^{1/3}x, 3^{1/3}y, 3^{1/3}z)`. DLMF writes four series, the second and third from
`n = 2` and the fourth from `n = 1`; the omitted terms vanish (`d₀ = c₁ = 0`). -/
@[dlmf 36.8.E3]
theorem hasSum_hyperbolicUmbilicIntegral (x y z : ℝ) :
    HasSum (fun n : ℕ => (-(((3 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * I * z) ^ n / (n.factorial : ℂ) *
        (Airy.airyAi x * Airy.airyAi y * (umbilicSeriesC n).eval (x : ℂ) *
            (umbilicSeriesC n).eval (y : ℂ) +
          Airy.airyAi x * Airy.airyAiDeriv y * (umbilicSeriesC n).eval (x : ℂ) *
            (umbilicSeriesD n).eval (y : ℂ) +
          Airy.airyAiDeriv x * Airy.airyAi y * (umbilicSeriesD n).eval (x : ℂ) *
            (umbilicSeriesC n).eval (y : ℂ) +
          Airy.airyAiDeriv x * Airy.airyAiDeriv y * (umbilicSeriesD n).eval (x : ℂ) *
            (umbilicSeriesD n).eval (y : ℂ)))
      ((((3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) / (4 * (π : ℂ) ^ 2) *
        hyperbolicUmbilicIntegral ((3 : ℝ) ^ (1 / 3 : ℝ) * x) ((3 : ℝ) ^ (1 / 3 : ℝ) * y)
          ((3 : ℝ) ^ (1 / 3 : ℝ) * z)) := by
  set a : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ) with ha_def
  have ha : 0 < a := by positivity
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have h3 : (((3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) = (a : ℂ) ^ 2 := by
    have : (3 : ℝ) ^ (2 / 3 : ℝ) = a ^ 2 := by
      rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]; push_cast; ring
  have h3' : (((3 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = (a : ℂ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← ha_def]; push_cast; ring
  have hxa : ∀ u : ℝ, a * u / a = u := fun u => by field_simp
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  convert (hasSum_hyperbolicUmbilicIntegral_cuspoidMoment (a * x) (a * y) (a * z)).mul_left
    ((((3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) / (4 * (π : ℂ) ^ 2)) using 1
  funext n
  rw [cuspoidMoment_one_eq, cuspoidMoment_one_eq, ← ha_def, hxa, hxa, h3, h3']
  have key : -(a : ℂ)⁻¹ * I * z = (-I) * (I * ((a * z : ℝ) : ℂ)) * ((a⁻¹ : ℝ) : ℂ) *
      ((a⁻¹ : ℝ) : ℂ) * (-I) := by
    have hu : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
    push_cast
    linear_combination (-(a : ℂ)⁻¹ * I * z) * I_sq + (-(a : ℂ)⁻¹ * I ^ 3 * z) * hu
  rw [key, mul_pow, mul_pow, mul_pow, mul_pow]
  simp only [airyAiIteratedDeriv]
  field_simp
  ring

/-! ### Helpers for 36.8.4: termwise integration over the elliptic umbilic cycle

On a quadrant `ρ_j × ρ_k` of the cycle defining `Ψ^{(E)}`, expanding `exp(izab)` and integrating
termwise gives products of ray moments `M_j(n, c) = ∫₀^∞ ρ_j (rρ_j)ⁿ exp(i((rρ_j)³ + c rρ_j)/2) dr`
(`hasSum_ellipticUmbilicQuadrant`). Differentiating under the integral sign,
`∂_c M_j(n, c) = (i/2) M_j(n + 1, c)`, so the Airy combinations `M₁ - M₀` and `M₀ + M₁ - 2M₂` of
36.2.20 (`ellipticUmbilicRayMoment_zero_comb`) give `Ai^{(n)}` and `Bi^{(n)}` in the form
`cₙ F + dₙ F'` of 36.8.6 (`eq_umbilicSeries_comb_of_hasDerivAt`). -/

section EllipticUmbilicSeries
open MeasureTheory Set Filter
open scoped Nat


/-- A ray integral of the elliptic umbilic integrand at `z = 0` as an Airy ray integral:
for `d = i e^{iθ}` and `β³ = 3/2`, `∫₀^∞ d exp(i((rd)³ + c rd)/2) dr = (i/β) P_θ(c/(2β))`. -/
private lemma integral_ellipticUmbilic_ray_eq_rayIntegral (θ : ℝ) {d : ℂ} (hd : d = I * exp (θ * I))
    (c : ℂ) {β : ℝ} (hβ : 0 < β)
    (hβ3 : (β : ℂ) ^ 3 = 3 / 2) :
    ∫ r in Ioi (0 : ℝ), d * exp (I * (((r : ℂ) * d) ^ 3 / 2 + c / 2 * ((r : ℂ) * d))) =
      I * (β⁻¹ : ℝ) * DLMF.Airy.rayIntegral
        (fun t => exp (t ^ 3 / 3 - c / (2 * β) * t)) θ 0 := by
  have hβ0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  set g : ℝ → ℂ := fun ρ : ℝ => exp (θ * I) *
    (fun t => exp (t ^ 3 / 3 - c / (2 * β) * t)) ((ρ : ℂ) * exp (θ * I)) with hg
  have h1 : ∀ r ∈ Ioi (0 : ℝ), d * exp (I * (((r : ℂ) * d) ^ 3 / 2 + c / 2 * ((r : ℂ) * d))) =
      I * g (β * r) := by
    intro r _
    simp only [hg, hd]
    push_cast
    set e := exp (θ * I)
    have : I * ((r * (I * e)) ^ 3 / 2 + c / 2 * (r * (I * e))) =
        ((β : ℂ) * r * e) ^ 3 / 3 - c / (2 * β) * ((β : ℂ) * r * e) := by
      have hc : c / (2 * β) * ((β : ℂ) * r * e) = c / 2 * (r * e) := by field_simp
      rw [hc]
      linear_combination ((r : ℂ) ^ 3 * e ^ 3 * (I ^ 2 - 1) / 2 + c * r * e / 2) * I_sq -
        ((r : ℂ) ^ 3 * e ^ 3 / 3) * hβ3
    rw [this]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 hβ, mul_zero, hg, DLMF.Airy.rayIntegral, Complex.real_smul]
  ring

/-- The three Airy ray integrals `P_θ(w) = ∫₀^∞ e^{iθ} exp((te^{iθ})³/3 - w t e^{iθ}) dt` at
`θ = -π/3, π/3, π` give `Ai` and `Bi` (DLMF 9.5.4, 9.5.5). -/
private lemma airyAi_airyBi_eq_rayIntegral (w : ℂ) :
    2 * π * I * DLMF.Airy.airyAi w =
        DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (π / 3) 0 -
          DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (-π / 3) 0 ∧
      2 * π * DLMF.Airy.airyBi w =
        DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (π / 3) 0 +
          DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (-π / 3) 0 -
          2 * DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) π 0 := by
  set Kf : ℂ → ℂ := fun t => exp (t ^ 3 / 3 - w * t) with hKf
  obtain ⟨G, hG⟩ := exists_hasDerivAt_primitive (f := Kf) (by rw [hKf]; fun_prop)
  have hKc : Continuous Kf := by rw [hKf]; fun_prop
  have i1 := DLMF.Airy.IntegralRepresentation.integrableOn_ray w
      (DLMF.Airy.IntegralRepresentation.exp_three_mul (-π / 3) (-1)
    (by push_cast; ring))
  have i2 := DLMF.Airy.IntegralRepresentation.integrableOn_ray w
      (DLMF.Airy.IntegralRepresentation.exp_three_mul (π / 3) 0
    (by push_cast; ring))
  have i3 := DLMF.Airy.IntegralRepresentation.integrableOn_ray w
      (DLMF.Airy.IntegralRepresentation.exp_three_mul π 1
    (by push_cast; ring))
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rw [DLMF.Airy.airyAi_contour_integral, ← hKf,
      DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hKc _ _ i1 i2]
    field_simp; ring
  · rw [DLMF.Airy.airyBi_contour_integral, ← hKf,
      DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hKc _ _ i3 i2,
      DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hKc _ _ i3 i1]
    field_simp; ring

/-- The constant `β = 12^{1/3}/2` of 36.2.20: `β > 0`, `β³ = 3/2`, `12^{1/3} = 2β` and
`(2/3)^{2/3} = β⁻²`. -/
private lemma ellipticUmbilic_beta_props {β : ℝ} (hβdef : β = (12 : ℝ) ^ (1 / 3 : ℝ) / 2) :
    0 < β ∧ (β : ℂ) ^ 3 = 3 / 2 ∧ (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) = 2 * β ∧
      (((2 / 3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) = ((β⁻¹ : ℝ) : ℂ) ^ 2 := by
  have hβ : 0 < β := by rw [hβdef]; positivity
  have h12c : ((12 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hβr : β ^ 3 = 3 / 2 := by rw [hβdef, div_pow, h12c]; norm_num
  refine ⟨hβ, by rw [← ofReal_pow, hβr]; norm_num, by rw [hβdef]; push_cast; ring, ?_⟩
  have : (2 / 3 : ℝ) ^ (2 / 3 : ℝ) = (β⁻¹) ^ 2 := by
    have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hc1 : ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 / 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_two]
    have hc2 : (β⁻¹ ^ 2) ^ 3 = 4 / 9 := by
      rw [inv_pow, inv_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hβr]; norm_num
    exact (pow_left_inj₀ hpos (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp
      (hc1.trans hc2.symm)
  rw [this]; push_cast; ring

/-- The elliptic umbilic ray directions as `ρ_j = i e^{iθ_j}` with `θ = (-π/3, π/3, π)`. -/
private lemma ellipticUmbilicRayDir_eq_I_mul_exp (j : Fin 3) :
    ellipticUmbilicRayDir j = I * exp ((((![-π / 3, π / 3, π] : Fin 3 → ℝ) j : ℝ) : ℂ) * I) := by
  have hs3 : Real.sin (π / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  rw [ellipticUmbilicRayDir_eq, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, neg_div]
    rw [hs3]; push_cast; linear_combination ((Real.sqrt 3 : ℂ) / 2) * I_sq
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_pi_div_three]
    rw [hs3]; push_cast; linear_combination (-(Real.sqrt 3 : ℂ) / 2) * I_sq
  · simp


/-- Cubic absorption: `-r³/2 + Kr + Lr² ≤ -r²/2 + B³ + B` with `B = (3(2K + 4L + 1) + 1)/2`,
for `r, K, L ≥ 0`. -/
private lemma neg_cube_half_add_le {r K L : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    -r ^ 3 / 2 + K * r + L * r ^ 2 ≤
      -(1 / 2) * r ^ 2 + (((3 * (2 * K + 4 * L + 1) + 1) / 2) ^ 3 +
        (3 * (2 * K + 4 * L + 1) + 1) / 2) := by
  have h := quadratic_add_linear_le_cube_add hr (by positivity : 0 ≤ 2 * K + 4 * L + 1)
  have hB : 0 ≤ ((3 * (2 * K + 4 * L + 1) + 1) / 2) ^ 3 + (3 * (2 * K + 4 * L + 1) + 1) / 2 := by
    positivity
  nlinarith [mul_nonneg hK (sq_nonneg r), mul_nonneg hL hr]

/-- The elliptic umbilic ray factor `exp(i((rρ_j)³ + c rρ_j)/2)` is bounded by
`exp(-r³/2 + ‖c‖r/2)` for `r ≥ 0`. -/
private lemma norm_exp_ellipticUmbilicRay_le (j : Fin 3) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
      c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)))‖ ≤ Real.exp (-r ^ 3 / 2 + ‖c‖ / 2 * r) := by
  rw [norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hsplit : I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
      c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)) =
      ((-r ^ 3 / 2 : ℝ) : ℂ) + I * (c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)) := by
    rw [mul_pow, ellipticUmbilicRayDir_pow_three]; push_cast
    linear_combination ((r : ℂ) ^ 3 / 2) * I_sq
  rw [hsplit, add_re, ofReal_re]
  have : (I * (c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j))).re ≤ ‖c‖ / 2 * r := by
    refine (re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_I, norm_mul, norm_div, norm_mul, norm_ellipticUmbilicRayDir,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_two]; ring
  linarith

/-- The ray moment `∫₀^∞ ρ_j (rρ_j)ⁿ exp(i((rρ_j)³ + c rρ_j)/2) dr` of the elliptic umbilic
integrand. -/
private def ellipticUmbilicRayMoment (j : Fin 3) (n : ℕ) (c : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), ellipticUmbilicRayDir j * ((r : ℂ) * ellipticUmbilicRayDir j) ^ n *
    exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
      c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)))

/-- `rⁿ exp(-r³/2 + Kr) ≤ e^M rⁿ e^{-r²/2}` and the right side is integrable on `(0, ∞)`. -/
private lemma integrableOn_pow_mul_exp_neg_cube (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-r ^ 3 / 2 + K * r)) (Ioi 0) := by
  set M := ((3 * (2 * K + 4 * 0 + 1) + 1) / 2) ^ 3 + (3 * (2 * K + 4 * 0 + 1) + 1) / 2 with hM
  refine (((integrable_abs_pow_mul_exp_neg_half_sq n).const_mul (Real.exp M)).integrableOn).mono'
    (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_)
  have h := neg_cube_half_add_le hr.le hK le_rfl (L := 0)
  rw [← hM] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hr]
  calc r ^ n * Real.exp (-r ^ 3 / 2 + K * r) ≤ r ^ n * Real.exp (-(1 / 2) * r ^ 2 + M) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = Real.exp M * (r ^ n * Real.exp (-(1 / 2) * r ^ 2)) := by rw [Real.exp_add]; ring


/-- The norm of the ray-moment integrand: `rⁿ ‖exp(i((rρ_j)³ + c rρ_j)/2)‖` for `r ≥ 0`. -/
private lemma norm_ellipticUmbilicRayMoment_integrand_le (j : Fin 3) (n : ℕ) (c : ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖ellipticUmbilicRayDir j * ((r : ℂ) * ellipticUmbilicRayDir j) ^ n *
      exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
        c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)))‖ ≤
      r ^ n * Real.exp (-r ^ 3 / 2 + ‖c‖ / 2 * r) := by
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_ellipticUmbilicRayDir, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, mul_one, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_ellipticUmbilicRay_le j c hr) (by positivity)

/-- The ray-moment integrand is integrable on `(0, ∞)`. -/
private lemma integrableOn_ellipticUmbilicRayMoment_integrand (j : Fin 3) (n : ℕ) (c : ℂ) :
    IntegrableOn (fun r : ℝ => ellipticUmbilicRayDir j * ((r : ℂ) * ellipticUmbilicRayDir j) ^ n *
      exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
        c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)))) (Ioi 0) :=
  (integrableOn_pow_mul_exp_neg_cube n (by positivity : 0 ≤ ‖c‖ / 2)).mono'
    (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) =>
      norm_ellipticUmbilicRayMoment_integrand_le j n c hr.le)

/-- `∂_c M_j(n, c) = (i/2) M_j(n + 1, c)`: differentiation under the integral sign. -/
private lemma hasDerivAt_ellipticUmbilicRayMoment (j : Fin 3) (n : ℕ) (c₀ : ℂ) :
    HasDerivAt (ellipticUmbilicRayMoment j n) (I / 2 * ellipticUmbilicRayMoment j (n + 1) c₀)
      c₀ := by
  set ρ := ellipticUmbilicRayDir j
  have hint := fun c => integrableOn_ellipticUmbilicRayMoment_integrand j n c
  have hint' := integrableOn_ellipticUmbilicRayMoment_integrand j (n + 1) c₀
  have hb := integrableOn_pow_mul_exp_neg_cube (n + 1) (by positivity : 0 ≤ (‖c₀‖ + 1) / 2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun c r => ρ * ((r : ℂ) * ρ) ^ n *
      exp (I * (((r : ℂ) * ρ) ^ 3 / 2 + c / 2 * ((r : ℂ) * ρ))))
    (F' := fun c r => I / 2 * (ρ * ((r : ℂ) * ρ) ^ (n + 1) *
      exp (I * (((r : ℂ) * ρ) ^ 3 / 2 + c / 2 * ((r : ℂ) * ρ)))))
    (x₀ := c₀) (bound := fun r => 1 / 2 * (r ^ (n + 1) * Real.exp (-r ^ 3 / 2 +
      (‖c₀‖ + 1) / 2 * r))) (Metric.ball_mem_nhds c₀ one_pos)
    (Eventually.of_forall fun c => (hint c).aestronglyMeasurable)
    (hint c₀) (hint'.const_mul _).aestronglyMeasurable ?_ (hb.const_mul _) ?_
  · rw [integral_const_mul] at h
    exact h.2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) c hc => ?_
    rw [norm_mul, norm_div, norm_I, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ((norm_ellipticUmbilicRayMoment_integrand_le j (n + 1) c
      hr.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
      (by norm_num)
    have : ‖c‖ ≤ ‖c₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' c c₀
      rw [Metric.mem_ball, dist_eq_norm] at hc
      linarith
    nlinarith
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r _ c _ => ?_
    have he := ((((hasDerivAt_id' c).div_const 2).mul_const ((r : ℂ) * ρ)).const_add
      (((r : ℂ) * ρ) ^ 3 / 2)).const_mul I |>.cexp
    convert he.const_mul (ρ * ((r : ℂ) * ρ) ^ n) using 1
    ring


/-- For a solution `F` of the Airy equation (`F'' = wF`), the function `cₙ F + dₙ F'` (the
polynomials of 36.8.6) has derivative `c_{n+1} F + d_{n+1} F'`. -/
private lemma hasDerivAt_umbilicSeries_comb {F F' : ℂ → ℂ} (hF : ∀ w, HasDerivAt F (F' w) w)
    (hF' : ∀ w, HasDerivAt F' (w * F w) w) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun w => (umbilicSeriesC n).eval w * F w + (umbilicSeriesD n).eval w * F' w)
      ((umbilicSeriesC (n + 1)).eval w * F w + (umbilicSeriesD (n + 1)).eval w * F' w) w := by
  have h := (((umbilicSeriesC n).hasDerivAt w).mul (hF w)).add
    (((umbilicSeriesD n).hasDerivAt w).mul (hF' w))
  convert h using 1
  obtain ⟨-, -, hc, hd⟩ := umbilicSeries_recurrence
  rw [hc, hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- The `n = 0` ray moments in terms of Airy functions: with `β = 12^{1/3}/2`,
`M₁(0, c) - M₀(0, c) = -(2π/β) Ai(c/(2β))` and
`M₀(0, c) + M₁(0, c) - 2M₂(0, c) = (2πi/β) Bi(c/(2β))`. -/
private lemma ellipticUmbilicRayMoment_zero_comb (c : ℂ) {β : ℝ}
    (hβdef : β = (12 : ℝ) ^ (1 / 3 : ℝ) / 2) :
    ellipticUmbilicRayMoment 1 0 c - ellipticUmbilicRayMoment 0 0 c =
        -(2 * π * ((β⁻¹ : ℝ) : ℂ)) * DLMF.Airy.airyAi (c / (2 * β)) ∧
      ellipticUmbilicRayMoment 0 0 c + ellipticUmbilicRayMoment 1 0 c -
          2 * ellipticUmbilicRayMoment 2 0 c =
        2 * π * I * ((β⁻¹ : ℝ) : ℂ) * DLMF.Airy.airyBi (c / (2 * β)) := by
  obtain ⟨hβ, hβ3, -, -⟩ := ellipticUmbilic_beta_props hβdef
  have hm : ∀ j, ellipticUmbilicRayMoment j 0 c = I * (β⁻¹ : ℝ) * DLMF.Airy.rayIntegral
      (fun t => exp (t ^ 3 / 3 - c / (2 * β) * t)) ((![-π / 3, π / 3, π] : Fin 3 → ℝ) j) 0 := by
    intro j
    rw [← integral_ellipticUmbilic_ray_eq_rayIntegral _ (ellipticUmbilicRayDir_eq_I_mul_exp j) c
      hβ hβ3, ellipticUmbilicRayMoment]
    simp only [pow_zero, mul_one]
  obtain ⟨hA, hB⟩ := airyAi_airyBi_eq_rayIntegral (c / (2 * β))
  simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · linear_combination (I * (β⁻¹ : ℝ)) * hA.symm + (2 * π * (β⁻¹ : ℝ) *
      DLMF.Airy.airyAi (c / (2 * β))) * I_sq
  · linear_combination (I * (β⁻¹ : ℝ)) * hB.symm


/-- A family `Gₙ` with `G_n' = (i/2) G_{n+1}` and `G₀(c) = κ F(ac)`, `F` a solution of the Airy
equation, is `Gₙ(c) = κ (-2ia)ⁿ (cₙ F + dₙ F')(ac)`. -/
private lemma eq_umbilicSeries_comb_of_hasDerivAt {G : ℕ → ℂ → ℂ} {F F' : ℂ → ℂ}
    (hF : ∀ w, HasDerivAt F (F' w) w) (hF' : ∀ w, HasDerivAt F' (w * F w) w) (κ a : ℂ)
    (hG : ∀ n c, HasDerivAt (G n) (I / 2 * G (n + 1) c) c) (h0 : ∀ c, G 0 c = κ * F (a * c))
    (n : ℕ) (c : ℂ) :
    G n c = κ * (-2 * I * a) ^ n * ((umbilicSeriesC n).eval (a * c) * F (a * c) +
      (umbilicSeriesD n).eval (a * c) * F' (a * c)) := by
  induction n generalizing c with
  | zero =>
    obtain ⟨hc, hd, -, -⟩ := umbilicSeries_recurrence
    simp [hc, hd, h0]
  | succ n ih =>
    have hfun : G n = fun c => κ * (-2 * I * a) ^ n * ((umbilicSeriesC n).eval (a * c) *
        F (a * c) + (umbilicSeriesD n).eval (a * c) * F' (a * c)) := funext ih
    have h2 : HasDerivAt (G n) (κ * (-2 * I * a) ^ n *
        (((umbilicSeriesC (n + 1)).eval (a * c) * F (a * c) +
          (umbilicSeriesD (n + 1)).eval (a * c) * F' (a * c)) * (a * 1))) c := by
      rw [hfun]
      exact ((hasDerivAt_umbilicSeries_comb hF hF' n (a * c)).comp c
        ((hasDerivAt_id' c).const_mul a)).const_mul (κ * (-2 * I * a) ^ n)
    have h := (hG n c).unique h2
    linear_combination (-2 * I) * h + (G (n + 1) c) * I_sq


/-- The elliptic umbilic ray factor `ρ_j exp(i((rρ_j)³ + c rρ_j)/2)`. -/
private lemma continuous_ellipticUmbilicRay (j : Fin 3) (n : ℕ) (c : ℂ) :
    Continuous fun r : ℝ => ellipticUmbilicRayDir j * ((r : ℂ) * ellipticUmbilicRayDir j) ^ n *
      exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
        c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j))) := by
  fun_prop

/-- The majorant `‖e_j(r)‖ ‖e_k(q)‖ exp(|z| r q)` of the termwise-integrated quadrant series is
integrable on the open positive quadrant. -/
private lemma integrableOn_ellipticUmbilicQuadrant_majorant (j k : Fin 3) (c c' : ℂ) (z : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ =>
      ‖exp (I * (((p.1 : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
        c / 2 * ((p.1 : ℂ) * ellipticUmbilicRayDir j)))‖ *
      ‖exp (I * (((p.2 : ℂ) * ellipticUmbilicRayDir k) ^ 3 / 2 +
        c' / 2 * ((p.2 : ℂ) * ellipticUmbilicRayDir k)))‖ *
      Real.exp (|z| * |p.1| * |p.2|)) (Ioi 0 ×ˢ Ioi 0) := by
  set e : ℝ → ℂ := fun r => exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
    c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j)))
  set e' : ℝ → ℂ := fun q => exp (I * (((q : ℂ) * ellipticUmbilicRayDir k) ^ 3 / 2 +
    c' / 2 * ((q : ℂ) * ellipticUmbilicRayDir k)))
  set M := ((3 * (2 * (‖c‖ / 2) + 4 * (|z| / 2) + 1) + 1) / 2) ^ 3 +
    (3 * (2 * (‖c‖ / 2) + 4 * (|z| / 2) + 1) + 1) / 2 with hM
  set M' := ((3 * (2 * (‖c'‖ / 2) + 4 * (|z| / 2) + 1) + 1) / 2) ^ 3 +
    (3 * (2 * (‖c'‖ / 2) + 4 * (|z| / 2) + 1) + 1) / 2 with hM'
  refine (((integrable_abs_pow_mul_exp_neg_half_sq_prod 0 0).const_mul
    (Real.exp (M + M'))).integrableOn).mono' (by fun_prop)
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => ?_)
  have hr : 0 ≤ p.1 := le_of_lt hp.1
  have hq : 0 ≤ p.2 := le_of_lt hp.2
  have h1 := norm_exp_ellipticUmbilicRay_le j c hr
  have h2 := norm_exp_ellipticUmbilicRay_le k c' hq
  have h3 := neg_cube_half_add_le hr (by positivity : 0 ≤ ‖c‖ / 2)
    (by positivity : 0 ≤ |z| / 2)
  have h4 := neg_cube_half_add_le hq (by positivity : 0 ≤ ‖c'‖ / 2)
    (by positivity : 0 ≤ |z| / 2)
  rw [← hM] at h3
  rw [← hM'] at h4
  have hzq : |z| * |p.1| * |p.2| ≤ |z| / 2 * p.1 ^ 2 + |z| / 2 * p.2 ^ 2 := by
    rw [abs_of_nonneg hr, abs_of_nonneg hq]
    nlinarith [mul_nonneg (abs_nonneg z) (sq_nonneg (p.1 - p.2))]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, pow_zero, one_mul, one_mul]
  calc ‖e p.1‖ * ‖e' p.2‖ * Real.exp (|z| * |p.1| * |p.2|)
      ≤ Real.exp (-p.1 ^ 3 / 2 + ‖c‖ / 2 * p.1) * Real.exp (-p.2 ^ 3 / 2 + ‖c'‖ / 2 * p.2) *
        Real.exp (|z| / 2 * p.1 ^ 2 + |z| / 2 * p.2 ^ 2) := by
        gcongr
    _ ≤ Real.exp ((-(1 / 2) * p.1 ^ 2 + M) + (-(1 / 2) * p.2 ^ 2 + M')) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Termwise integration of `exp(izab) = ∑ (izab)ⁿ/n!` over a quadrant `ρ_j × ρ_k`:
`∫∫ exp(iΦ^{(E)}) = ∑ₙ (iz)ⁿ/n! M_j(n, x - iy) M_k(n, x + iy)`. -/
private lemma hasSum_ellipticUmbilicQuadrant (x y z : ℝ) (j k : Fin 3) :
    HasSum (fun n : ℕ => (I * z) ^ n / (n ! : ℂ) *
      (ellipticUmbilicRayMoment j n ((x : ℂ) - I * y) *
        ellipticUmbilicRayMoment k n ((x : ℂ) + I * y)))
      (ellipticUmbilicQuadrant 1 x y z j k) := by
  unfold ellipticUmbilicQuadrant
  set c : ℂ := (x : ℂ) - I * y
  set c' : ℂ := (x : ℂ) + I * y
  set ρ := ellipticUmbilicRayDir j
  set σ := ellipticUmbilicRayDir k
  set e : ℝ → ℂ := fun r => exp (I * (((r : ℂ) * ρ) ^ 3 / 2 + c / 2 * ((r : ℂ) * ρ))) with he
  set e' : ℝ → ℂ := fun q => exp (I * (((q : ℂ) * σ) ^ 3 / 2 + c' / 2 * ((q : ℂ) * σ)))
    with he'
  set F : ℕ → ℝ × ℝ → ℂ := fun n p => (ρ * ((p.1 : ℂ) * ρ) ^ n * e p.1) *
    (σ * ((p.2 : ℂ) * σ) ^ n * e' p.2) * ((I * z) ^ n / (n ! : ℂ)) with hF
  have hint : ∀ n, ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F n p = (I * z) ^ n / (n ! : ℂ) *
      (ellipticUmbilicRayMoment j n c * ellipticUmbilicRayMoment k n c') := by
    intro n
    rw [hF, integral_mul_const, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun r : ℝ => ρ * ((r : ℂ) * ρ) ^ n * e r)
        (fun q : ℝ => σ * ((q : ℂ) * σ) ^ n * e' q)]
    simp only [ellipticUmbilicRayMoment, he, he']
    ring
  simp only [← hint]
  have hnorm : ∀ n p, ‖F n p‖ = ‖e p.1‖ * ‖e' p.2‖ * ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)) := by
    intro n p
    rw [hF]
    simp only [norm_mul, norm_div, norm_pow, norm_ellipticUmbilicRayDir, ρ, σ,
      norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    ring
  have htsum : (fun p : ℝ × ℝ => ∑' n, ‖e p.1‖ * ‖e' p.2‖ *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ))) = fun p => ‖e p.1‖ * ‖e' p.2‖ *
        Real.exp (|z| * |p.1| * |p.2|) := by
    funext p; rw [tsum_mul_left, (Real.hasSum_pow_div_factorial _).tsum_eq]
  have hcont : ∀ n, Continuous (F n) := fun n => by
    rw [hF]
    exact (((continuous_ellipticUmbilicRay j n c).comp continuous_fst).mul
      ((continuous_ellipticUmbilicRay k n c').comp continuous_snd)).mul continuous_const
  refine hasSum_integral_of_dominated_convergence
    (fun n p => ‖e p.1‖ * ‖e' p.2‖ * ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)))
    (fun n => (hcont n).aestronglyMeasurable) (fun n => ae_of_all _ fun p => (hnorm n p).le)
    (ae_of_all _ fun p => (Real.summable_pow_div_factorial _).mul_left _) ?_
    (ae_of_all _ fun p => ?_)
  · rw [htsum]
    exact integrableOn_ellipticUmbilicQuadrant_majorant j k c c' z
  · have h := (Complex.hasSum_pow_div_factorial
      (I * z * ((p.1 : ℂ) * ρ) * ((p.2 : ℂ) * σ))).mul_left (ρ * e p.1 * (σ * e' p.2))
    convert h using 1
    · funext n; rw [hF]; simp only [mul_pow]; ring
    · rw [ellipticUmbilicPotentialAB_eq, show ρ * e p.1 * (σ * e' p.2) *
          exp (I * z * ((p.1 : ℂ) * ρ) * ((p.2 : ℂ) * σ)) =
          ρ * σ * (e p.1 * e' p.2 * exp (I * z * ((p.1 : ℂ) * ρ) * ((p.2 : ℂ) * σ))) by ring,
        he, he', ← exp_add, ← exp_add]
      congr 2
      push_cast
      ring


/-- The polynomials `cₙ`, `dₙ` of 36.8.6 have real coefficients. -/
private lemma map_conj_umbilicSeries (n : ℕ) :
    (umbilicSeriesC n).map (starRingEnd ℂ) = umbilicSeriesC n ∧
      (umbilicSeriesD n).map (starRingEnd ℂ) = umbilicSeriesD n := by
  obtain ⟨hc0, hd0, hc, hd⟩ := umbilicSeries_recurrence
  induction n with
  | zero => rw [hc0, hd0]; simp
  | succ n ih =>
    rw [hc, hd]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      ← Polynomial.derivative_map, ih.1, ih.2, and_self]

/-- `conj (p(w)) = p(conj w)` for `p = cₙ, dₙ`. -/
private lemma conj_eval_umbilicSeries (n : ℕ) (w : ℂ) :
    conj ((umbilicSeriesC n).eval w) = (umbilicSeriesC n).eval (conj w) ∧
      conj ((umbilicSeriesD n).eval w) = (umbilicSeriesD n).eval (conj w) := by
  constructor
  · conv_rhs => rw [← (map_conj_umbilicSeries n).1]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  · conv_rhs => rw [← (map_conj_umbilicSeries n).2]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- `Bi'` commutes with complex conjugation. -/
private lemma airyBiDeriv_conj' (z : ℂ) :
    Airy.airyBiDeriv (conj z) = conj (Airy.airyBiDeriv z) := by
  have hd : HasDerivAt Airy.airyBi (conj (Airy.airyBiDeriv z)) (conj z) := by
    simpa only [Function.comp_def, Airy.airyBi_conj, starRingEnd_self_apply]
      using (Airy.hasDerivAt_airyBi z).conj_conj
  exact (Airy.hasDerivAt_airyBi (conj z)).unique hd

/-- The `n = 0` closed forms propagated to all `n`: with `a = (2β)⁻¹`,
`M₁(n, w) - M₀(n, w) = -(2π/β)(-2ia)ⁿ Ai^{(n)}(aw)` and
`M₀(n, w) + M₁(n, w) - 2M₂(n, w) = (2πi/β)(-2ia)ⁿ Bi^{(n)}(aw)`, the derivatives in the form
`cₙ F + dₙ F'` of 36.8.6. -/
private lemma ellipticUmbilicRayMoment_airy {β : ℝ} (hβdef : β = (12 : ℝ) ^ (1 / 3 : ℝ) / 2)
    (n : ℕ) (w : ℂ) :
    ellipticUmbilicRayMoment 1 n w - ellipticUmbilicRayMoment 0 n w =
        -(2 * π * ((β⁻¹ : ℝ) : ℂ)) * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n *
          ((umbilicSeriesC n).eval (((2 : ℂ) * β)⁻¹ * w) * Airy.airyAi (((2 : ℂ) * β)⁻¹ * w) +
            (umbilicSeriesD n).eval (((2 : ℂ) * β)⁻¹ * w) *
              Airy.airyAiDeriv (((2 : ℂ) * β)⁻¹ * w)) ∧
      ellipticUmbilicRayMoment 0 n w + ellipticUmbilicRayMoment 1 n w -
          2 * ellipticUmbilicRayMoment 2 n w =
        2 * π * I * ((β⁻¹ : ℝ) : ℂ) * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n *
          ((umbilicSeriesC n).eval (((2 : ℂ) * β)⁻¹ * w) * Airy.airyBi (((2 : ℂ) * β)⁻¹ * w) +
            (umbilicSeriesD n).eval (((2 : ℂ) * β)⁻¹ * w) *
              Airy.airyBiDeriv (((2 : ℂ) * β)⁻¹ * w)) := by
  constructor
  · refine eq_umbilicSeries_comb_of_hasDerivAt
      (G := fun n w => ellipticUmbilicRayMoment 1 n w - ellipticUmbilicRayMoment 0 n w)
      Airy.hasDerivAt_airyAi Airy.hasDerivAt_airyAiDeriv _ _ (fun n w => ?_) (fun w => ?_) n w
    · convert (hasDerivAt_ellipticUmbilicRayMoment 1 n w).sub
        (hasDerivAt_ellipticUmbilicRayMoment 0 n w) using 1
      ring
    · rw [(ellipticUmbilicRayMoment_zero_comb w hβdef).1, div_eq_inv_mul]
  · refine eq_umbilicSeries_comb_of_hasDerivAt
      (G := fun n w => ellipticUmbilicRayMoment 0 n w + ellipticUmbilicRayMoment 1 n w -
        2 * ellipticUmbilicRayMoment 2 n w)
      Airy.hasDerivAt_airyBi Airy.hasDerivAt_airyBiDeriv _ _ (fun n w => ?_) (fun w => ?_) n w
    · convert ((hasDerivAt_ellipticUmbilicRayMoment 0 n w).add
        (hasDerivAt_ellipticUmbilicRayMoment 1 n w)).sub
        ((hasDerivAt_ellipticUmbilicRayMoment 2 n w).const_mul 2) using 1
      ring
    · rw [(ellipticUmbilicRayMoment_zero_comb w hβdef).2, div_eq_inv_mul]

/-- The bilinear form of the elliptic umbilic cycle:
`∑ ε_{jk} f_j g_k = ((f₁ - f₀)(g₀ + g₁ - 2g₂) + (f₀ + f₁ - 2f₂)(g₁ - g₀))/2`. -/
private lemma ellipticUmbilicCycle_sum_mul (f g : Fin 3 → ℂ) :
    ∑ j : Fin 3, ∑ k : Fin 3, (ellipticUmbilicCycle j k : ℂ) * (f j * g k) =
      ((f 1 - f 0) * (g 0 + g 1 - 2 * g 2) + (f 0 + f 1 - 2 * f 2) * (g 1 - g 0)) / 2 := by
  have e00 : ellipticUmbilicCycle 0 0 = -1 := rfl
  have e01 : ellipticUmbilicCycle 0 1 = 0 := rfl
  have e02 : ellipticUmbilicCycle 0 2 = 1 := rfl
  have e10 : ellipticUmbilicCycle 1 0 = 0 := rfl
  have e11 : ellipticUmbilicCycle 1 1 = 1 := rfl
  have e12 : ellipticUmbilicCycle 1 2 = -1 := rfl
  have e20 : ellipticUmbilicCycle 2 0 = 1 := rfl
  have e21 : ellipticUmbilicCycle 2 1 = -1 := rfl
  have e22 : ellipticUmbilicCycle 2 2 = 0 := rfl
  simp only [Fin.sum_univ_three, e00, e01, e02, e10, e11, e12, e20, e21, e22]
  push_cast
  ring

/-- The `n`-th term of 36.8.4 from the Airy forms of the ray moments: for `conj u = v`,
`2π²β⁻²((-iβ⁻²z)ⁿ/n!) Re fₙ(u, ū)` equals `(i/2)((iz)ⁿ/n!)(A_v B_u + B_v A_u)/2` with
`A_w = -(2π/β)Qₙ Ai^{(n)}(w)`, `B_w = (2πi/β)Qₙ Bi^{(n)}(w)`, `Qₙ = (-i/β)ⁿ`. -/
private lemma ellipticUmbilicSeries_term_eq (n : ℕ) {β : ℝ} (hβ : 0 < β) (z : ℝ) {u v : ℂ}
    (huv : conj u = v) :
    2 * (π : ℂ) ^ 2 * ((β⁻¹ : ℝ) : ℂ) ^ 2 * ((-I * ((β⁻¹ : ℝ) : ℂ) ^ 2 * z) ^ n /
        (n.factorial : ℂ)) * (((ellipticUmbilicSeriesF n u (conj u)).re : ℝ) : ℂ) =
      I / 2 * ((I * z) ^ n / (n.factorial : ℂ)) *
        ((-(2 * π * ((β⁻¹ : ℝ) : ℂ)) * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n *
          ((umbilicSeriesC n).eval v * Airy.airyAi v + (umbilicSeriesD n).eval v *
            Airy.airyAiDeriv v) *
          (2 * π * I * ((β⁻¹ : ℝ) : ℂ) * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n *
          ((umbilicSeriesC n).eval u * Airy.airyBi u + (umbilicSeriesD n).eval u *
            Airy.airyBiDeriv u)) +
          2 * π * I * ((β⁻¹ : ℝ) : ℂ) * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n *
          ((umbilicSeriesC n).eval v * Airy.airyBi v + (umbilicSeriesD n).eval v *
            Airy.airyBiDeriv v) *
          (-(2 * π * ((β⁻¹ : ℝ) : ℂ)) * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n *
          ((umbilicSeriesC n).eval u * Airy.airyAi u + (umbilicSeriesD n).eval u *
            Airy.airyAiDeriv u))) / 2) := by
  have hvu : conj v = u := by rw [← huv, conj_conj]
  have hre : ∀ X : ℂ, ((X.re : ℝ) : ℂ) = (X + conj X) / 2 := by
    intro X; rw [add_conj]; push_cast; ring
  have hcC : ∀ w, conj ((umbilicSeriesC n).eval w) = (umbilicSeriesC n).eval (conj w) :=
    fun w => (conj_eval_umbilicSeries n w).1
  have hdC : ∀ w, conj ((umbilicSeriesD n).eval w) = (umbilicSeriesD n).eval (conj w) :=
    fun w => (conj_eval_umbilicSeries n w).2
  have hAC : ∀ w, conj (Airy.airyAi w) = Airy.airyAi (conj w) := fun w => (Airy.airyAi_conj w).symm
  have hAd : ∀ w, conj (Airy.airyAiDeriv w) = Airy.airyAiDeriv (conj w) :=
    fun w => (Airy.airyAiDeriv_conj w).symm
  have hBC : ∀ w, conj (Airy.airyBi w) = Airy.airyBi (conj w) := fun w => (Airy.airyBi_conj w).symm
  have hBdC : ∀ w, conj (Airy.airyBiDeriv w) = Airy.airyBiDeriv (conj w) :=
    fun w => (airyBiDeriv_conj' w).symm
  rw [hre]
  unfold ellipticUmbilicSeriesF
  simp only [map_add, map_mul, hcC, hdC, hAC, hBC, hAd, hBdC, huv, hvu]
  have hP : (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n * (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n * (I * z) ^ n =
      (-I * ((β⁻¹ : ℝ) : ℂ) ^ 2 * z) ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    have hβ0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
    push_cast
    field_simp
    linear_combination (z : ℂ) * I_sq
  generalize (umbilicSeriesC n).eval u = cu at *
  generalize (umbilicSeriesC n).eval v = cv at *
  generalize (umbilicSeriesD n).eval u = du at *
  generalize (umbilicSeriesD n).eval v = dv at *
  generalize (-2 * I * ((2 : ℂ) * β)⁻¹) ^ n = Q at *
  generalize (I * (z : ℂ)) ^ n = Z at *
  generalize (-I * ((β⁻¹ : ℝ) : ℂ) ^ 2 * z) ^ n = X at *
  set S := (cu * Airy.airyAi u + du * Airy.airyAiDeriv u) * (cv * Airy.airyBi v +
    dv * Airy.airyBiDeriv v) + (cv * Airy.airyAi v + dv * Airy.airyAiDeriv v) *
    (cu * Airy.airyBi u + du * Airy.airyBiDeriv u)
  linear_combination (-(π ^ 2 * ((β⁻¹ : ℝ) : ℂ) ^ 2 * S / (n.factorial : ℂ))) * hP +
    (π ^ 2 * ((β⁻¹ : ℝ) : ℂ) ^ 2 * S * Q * Q * Z / (n.factorial : ℂ)) * I_sq

end EllipticUmbilicSeries

/-- The series of the elliptic umbilic canonical integral in `z` (DLMF 36.8.4):
`Ψ^{(E)}(x) = 2π²(2/3)^{2/3} ∑ₙ (-i(2/3)^{2/3}z)ⁿ/n! Re fₙ(ζ, ζ̄)`, `ζ = (x + iy)/12^{1/3}`, with
`fₙ` from 36.8.5 (`ellipticUmbilicSeriesF`). -/
@[dlmf 36.8.E4]
theorem hasSum_ellipticUmbilicIntegral (x y z : ℝ) :
    HasSum (fun n : ℕ => 2 * (π : ℂ) ^ 2 * (((2 / 3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        ((-I * (((2 / 3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * z) ^ n / (n.factorial : ℂ)) *
        (((ellipticUmbilicSeriesF n ((x + I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))
          (conj ((x + I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)))).re : ℝ) : ℂ))
      (ellipticUmbilicIntegral x y z) := by
  set β : ℝ := (12 : ℝ) ^ (1 / 3 : ℝ) / 2 with hβdef
  obtain ⟨hβ, -, h2β, hβ2⟩ := ellipticUmbilic_beta_props hβdef
  set a : ℂ := ((2 : ℂ) * β)⁻¹ with ha
  set c : ℂ := (x : ℂ) - I * y with hc
  set c' : ℂ := (x : ℂ) + I * y with hc'
  have hS : HasSum (fun n : ℕ => I / 2 * ∑ j : Fin 3, ∑ k : Fin 3,
      (ellipticUmbilicCycle j k : ℂ) * ((I * z) ^ n / (n.factorial : ℂ) *
        (ellipticUmbilicRayMoment j n c * ellipticUmbilicRayMoment k n c')))
      (ellipticUmbilicIntegral x y z) := by
    unfold ellipticUmbilicIntegral
    exact (hasSum_sum fun j _ => hasSum_sum fun k _ =>
      (hasSum_ellipticUmbilicQuadrant x y z j k).mul_left _).mul_left _
  convert hS using 1
  funext n
  have hcyc := ellipticUmbilicCycle_sum_mul (fun j => ellipticUmbilicRayMoment j n c)
    (fun k => ellipticUmbilicRayMoment k n c')
  simp only [mul_left_comm _ ((I * (z : ℂ)) ^ n / (n.factorial : ℂ)), ← Finset.mul_sum] at hcyc ⊢
  obtain ⟨hA1, hB1⟩ := ellipticUmbilicRayMoment_airy hβdef n c
  obtain ⟨hA2, hB2⟩ := ellipticUmbilicRayMoment_airy hβdef n c'
  rw [hcyc, hA1, hB1, hA2, hB2]
  have hz1 : ((x : ℂ) + I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) = a * c' := by
    rw [h2β, ha, hc', div_eq_inv_mul]
  have hconj : conj (a * c') = a * c := by
    rw [ha, hc, hc']
    simp only [map_mul, map_inv₀, map_add, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [hz1, hβ2]
  linear_combination ellipticUmbilicSeries_term_eq n hβ z hconj

end DLMF.CoalescingSaddles
