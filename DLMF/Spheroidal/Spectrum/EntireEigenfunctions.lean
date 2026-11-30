/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Convex.Contractible
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
public import DLMF.Spheroidal.Spectrum.FrobeniusSeries

/-!
# Entire spheroidal eigenfunctions from series

For `m ∈ ℕ` and real `γ²`, `λ`, consider the equation of the entire factor `g` of
`(1 - z²)^{m/2} g(z)` (DLMF §30.3(i)):

`(1 - z²) g'' - 2(m+1) z g' + (λ - m(m+1) + γ²(1 - z²)) g = 0`.

This file shows that an entire solution exists when `Y(0) Y'(0) = 0`, where `Y` is the
Frobenius solution at `z = 1`. The Frobenius solution and the converse direction (entire
solutions force `Y(0) Y'(0) = 0`) live in `DLMF.Spheroidal.Spectrum.FrobeniusSeries`.

## Main results

* `exists_le_mul_pow
_of_superexp_recurrence`: geometric decay forces superexponential decay
  for the three-term recurrence.
* `exists_entire_factorSolution`: an entire solution exists when `Y(0) Y'(0) = 0`.

## Implementation notes

The Frobenius solution `Y(z) = ∑ f_k (z - 1)^k` (exponent `0`) satisfies the recurrence
`2(k+1)(k+m+1) f_{k+1} = (c - k(k+2m+1)) f_k - 2γ² f_{k-1} - γ² f_{k-2}`, `c = λ - m(m+1)`,
and converges for `|z - 1| < 5/3`, by majorants uniform for `|c| ≤ K`. The Wronskian
`(1-z²)^{m+1}(g Y' - g' Y)` is constant on the disc and vanishes at `z = 1`; applied to `g(z)`
and `g(-z)` it gives `Y(0) Y'(0) = 0`. Conversely, if `Y(0) = 0` (`Y'(0) = 0`), `Y` and
`∓Y(-z)` agree on the lens between the discs about `±1` and glue to a solution on `|z| ≤ 6/5`;
its Taylor coefficients at `0` satisfy a three-term recurrence and decay geometrically, hence
superexponentially, so the solution is entire. The power-series helpers come from
`DLMF.Hypergeometric.Basic.RealPochhammer`.
-/

public noncomputable section

open Complex Set Filter FormalMultilinearSeries

open scoped Topology ENNReal ContDiff

namespace DLMF.Spheroidal

/-! ### Superexponential decay from a backward recurrence -/

/-- Iterating a backward recurrence improves a geometric bound by `θ = Aσ² + B/σ²`. -/
private lemma le_geometric_of_backward_recurrence_iterate {a : ℕ → ℝ} {A B D σ : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hσ : 0 < σ) {J : ℕ}
    (hJ : 2 ≤ J) (hrec : ∀ k ≥ J, a k ≤ A * a (k + 2) + B * a (k - 2))
    (hD : ∀ j, a j ≤ D * σ ^ j) :
    ∀ n k, J + 2 * n ≤ k → a k ≤ D * (A * σ ^ 2 + B / σ ^ 2) ^ n * σ ^ k := by
  intro n
  induction n with
  | zero => intro k _; simpa using hD k
  | succ n ih =>
    intro k hk
    have h1 := ih (k + 2) (by omega)
    have h2 := ih (k - 2) (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h3 := hrec (j + 2) (by omega)
    simp only [Nat.add_sub_cancel] at h2 h3
    have hσ2 : σ ^ 2 ≠ 0 := by positivity
    calc a (j + 2) ≤ A * a (j + 2 + 2) + B * a j := h3
      _ ≤ A * (D * (A * σ ^ 2 + B / σ ^ 2) ^ n * σ ^ (j + 2 + 2)) +
          B * (D * (A * σ ^ 2 + B / σ ^ 2) ^ n * σ ^ j) := by gcongr
      _ = D * (A * σ ^ 2 + B / σ ^ 2) ^ (n + 1) * σ ^ (j + 2) := by
          have e : B / σ ^ 2 * σ ^ (j + 2) = B * σ ^ j := by
            rw [pow_add]; field_simp
          rw [pow_succ]
          linear_combination (-(D * (A * σ ^ 2 + B / σ ^ 2) ^ n)) * e

/-- One improvement step of a geometric bound, from `σ` to `σ √((1+σ²)/2)`. -/
private lemma exists_le_geometric_improved {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {σ D : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hD : ∀ n, a n ≤ D * σ ^ n)
    (hrec : ∀ ε > 0, ∀ η > 0, ∃ J, 2 ≤ J ∧ ∀ k ≥ J, a k ≤ (1 + ε) * a (k + 2) + η * a (k - 2)) :
    ∃ D', ∀ n, a n ≤ D' * (σ * Real.sqrt ((1 + σ ^ 2) / 2)) ^ n := by
  have hs2 : 0 < 1 - σ ^ 2 := by nlinarith
  obtain ⟨J, hJ, hJr⟩ := hrec ((1 - σ ^ 2) / (4 * σ ^ 2)) (by positivity)
    (σ ^ 2 * (1 - σ ^ 2) / 4) (by positivity)
  set q := (1 + σ ^ 2) / 2
  have hθ : (1 + (1 - σ ^ 2) / (4 * σ ^ 2)) * σ ^ 2 + σ ^ 2 * (1 - σ ^ 2) / 4 / σ ^ 2 = q := by
    simp only [q]; field_simp; ring
  have hL := le_geometric_of_backward_recurrence_iterate (by positivity)
      (by positivity) hσ0 hJ hJr hD
  rw [hθ] at hL
  set t := Real.sqrt q
  have hq0 : 0 < q := by positivity
  have ht0 : 0 < t := Real.sqrt_pos.2 hq0
  have ht1 : t ≤ 1 := Real.sqrt_le_one.2 (by simp only [q]; nlinarith)
  have htq : t ^ 2 = q := Real.sq_sqrt hq0.le
  have hD0 : 0 ≤ D := by simpa using (ha 0).trans (hD 0)
  refine ⟨D / t ^ (J + 1), fun k => ?_⟩
  rw [mul_pow, show D / t ^ (J + 1) * (σ ^ k * t ^ k) = D * σ ^ k * (t ^ k / t ^ (J + 1)) by ring]
  by_cases hk : k < J
  · have : t ^ (J + 1) ≤ t ^ k := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have h1 : 1 ≤ t ^ k / t ^ (J + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc a k ≤ D * σ ^ k := hD k
      _ = D * σ ^ k * 1 := by ring
      _ ≤ _ := by gcongr
  · set n := (k - J) / 2
    have h := hL n k (by omega)
    have h2 : t ^ (2 * n) * t ^ (J + 1) ≤ t ^ k := by
      rw [← pow_add]; exact pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have h3 : q ^ n ≤ t ^ k / t ^ (J + 1) := by
      rw [le_div_iff₀ (by positivity), ← htq, ← pow_mul]; exact h2
    calc a k ≤ D * q ^ n * σ ^ k := h
      _ = D * σ ^ k * q ^ n := by ring
      _ ≤ _ := by gcongr

/-- **Superexponential decay.** A nonnegative sequence with a geometric bound of ratio `σ < 1`
satisfying `a_k ≤ (1+ε) a_{k+2} + η a_{k-2}` eventually, for all `ε, η > 0`, is bounded by
`C τⁿ` for every `τ > 0`. -/
lemma exists_le_mul_pow_of_superexp_recurrence {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {σ₀ D₀ : ℝ} (hσ0 : 0 < σ₀)
    (hσ1 : σ₀ < 1) (hD : ∀ n, a n ≤ D₀ * σ₀ ^ n)
    (hrec : ∀ ε > 0, ∀ η > 0, ∃ J, 2 ≤ J ∧ ∀ k ≥ J, a k ≤ (1 + ε) * a (k + 2) + η * a (k - 2)) :
    ∀ τ > 0, ∃ C, ∀ n, a n ≤ C * τ ^ n := by
  set q₀ := (1 + σ₀ ^ 2) / 2
  have hq₀ : q₀ < 1 := by simp only [q₀]; nlinarith
  have hq₀' : 0 ≤ q₀ := by positivity
  have key : ∀ N : ℕ, ∃ σ D : ℝ, 0 < σ ∧ σ ≤ σ₀ ∧ σ ^ 2 ≤ σ₀ ^ 2 * q₀ ^ N ∧
      ∀ n, a n ≤ D * σ ^ n := by
    intro N
    induction N with
    | zero => exact ⟨σ₀, D₀, hσ0, le_rfl, by simp, hD⟩
    | succ N ih =>
      obtain ⟨σ, D, h0, h1, h2, h3⟩ := ih
      obtain ⟨D', hD'⟩ := exists_le_geometric_improved ha h0 (h1.trans_lt hσ1) h3 hrec
      have hq : 0 ≤ (1 + σ ^ 2) / 2 := by positivity
      have hqle : (1 + σ ^ 2) / 2 ≤ q₀ := by
        simp only [q₀]; nlinarith
      have hs1 : Real.sqrt ((1 + σ ^ 2) / 2) ≤ 1 :=
        Real.sqrt_le_one.2 (hqle.trans hq₀.le)
      refine ⟨σ * Real.sqrt ((1 + σ ^ 2) / 2), D', ?_, ?_, ?_, hD'⟩
      · exact mul_pos h0 (Real.sqrt_pos.2 (by positivity))
      · nlinarith [Real.sqrt_nonneg ((1 + σ ^ 2) / 2)]
      · rw [mul_pow, Real.sq_sqrt hq, pow_succ]
        calc σ ^ 2 * ((1 + σ ^ 2) / 2) ≤ σ₀ ^ 2 * q₀ ^ N * q₀ := by gcongr
          _ = _ := by ring
  intro τ hτ
  have hlim : Tendsto (fun N => σ₀ ^ 2 * q₀ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀' hq₀).const_mul (σ₀ ^ 2)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < τ ^ 2))).exists
  obtain ⟨σ, D, h0, -, h2, h3⟩ := key N
  have hστ : σ < τ := lt_of_pow_lt_pow_left₀ 2 hτ.le (h2.trans_lt hN)
  have hD0 : 0 ≤ D := by simpa using (ha 0).trans (h3 0)
  exact ⟨D, fun n => (h3 n).trans (by gcongr)⟩

/-! ### Entire solutions from solutions on a disc of radius `> 1` -/

/-- The factor equation is preserved by equality on an open set. -/
private lemma isFactorSolution_congr {m : ℕ} {γ2 c : ℂ} {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (h : EqOn f g U) (hf : IsFactorSolution m γ2 c U f) : IsFactorSolution m γ2 c U g := by
  intro z hz
  have he : f =ᶠ[𝓝 z] g := by
    filter_upwards [hU.mem_nhds hz] with w hw using h hw
  rw [← he.deriv_eq, ← he.deriv.deriv_eq, ← h hz]
  exact hf z hz

/-- A one-variable power series is `ofScalars` of its coefficients. -/
private lemma formalMultilinearSeries_eq_ofScalars_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p = ofScalars ℂ (fun n => p.coeff n) := by
  ext n
  rw [apply_eq_prod_smul_coeff]
  simp [ofScalars, mul_comm]

/-- A solution analytic on a disc of radius `6/5` about `0` extends to an entire solution. -/
private lemma exists_entire_factorSolution_of_ball {m : ℕ} {γ2 c : ℂ} {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.closedBall 0 (6 / 5)))
    (hode : IsFactorSolution m γ2 c (Metric.ball 0 (2 / 3)) G) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ IsFactorSolution m γ2 c univ E ∧
      EqOn E G (Metric.ball 0 (6 / 5)) := by
  have hp0 := hG.hasFPowerSeriesOnBall (R := 6 / 5) (by norm_num)
  set a : ℕ → ℂ := fun n => (cauchyPowerSeries G 0 (6 / 5)).coeff n
  have hp : HasFPowerSeriesOnBall G (ofScalars ℂ a) 0 ((6 / 5 : NNReal) : ℝ≥0∞) := by
    simp only [a]; rw [← formalMultilinearSeries_eq_ofScalars_coeff]; exact hp0
  -- the coefficient recurrence
  have hE : odeSeriesCoeff 1 0 (-1) 0 (-2 * ((m : ℂ) + 1)) 0 (c + γ2) 0 (-γ2) a = 0 := by
    refine eq_zero_of_hasSum_mul_pow_eq_zero (r := 2 / 3) (by norm_num) fun z hz => ?_
    have hz' : z ∈ Metric.eball (0 : ℂ) ((6 / 5 : NNReal) : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_zero_right]
      have : ‖z‖₊ < (6 / 5 : NNReal) := by
        rw [← NNReal.coe_lt_coe]; simp only [coe_nnNorm]; push_cast; linarith
      exact_mod_cast this
    have h := hasSum_secondOrderOperator_coeff_mul_pow (a0 := 1) (a1 := 0) (a2 := -1) (b0 := 0)
      (b1 := -2 * ((m : ℂ) + 1)) (b2 := 0) (c0 := c + γ2) (c1 := 0) (c2 := -γ2) hp hz'
    convert h using 1
    have := hode z (by simpa using hz)
    linear_combination -this
  -- geometric decay
  have hrad : ((6 / 5 : NNReal) : ℝ≥0∞) ≤ (ofScalars ℂ a).radius := hp.r_le
  obtain ⟨C₀, -, hC₀⟩ := (ofScalars ℂ a).norm_mul_pow_le_of_lt_radius (r := 11 / 10)
    (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (by rw [← NNReal.coe_lt_coe]; norm_num)) hrad)
  have hD : ∀ n, ‖a n‖ ≤ C₀ * (10 / 11) ^ n := by
    intro n
    have h := hC₀ n
    rw [ofScalars_norm] at h
    have e : ((11 / 10 : NNReal) : ℝ) = 11 / 10 := by norm_num
    rw [e] at h
    calc ‖a n‖ = ‖a n‖ * (11 / 10) ^ n * (10 / 11) ^ n := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ C₀ * (10 / 11) ^ n := by gcongr
  have hrec : ∀ ε > 0, ∀ η > 0, ∃ J, 2 ≤ J ∧ ∀ k ≥ J,
      ‖a k‖ ≤ (1 + ε) * ‖a (k + 2)‖ + η * ‖a (k - 2)‖ := by
    intro ε hε η hη
    set L := ‖c + γ2‖
    set X : ℝ := (5 + (1 + ε) * L) / ε + ‖γ2‖ / η + L
    refine ⟨⌈X⌉₊ + 2, by omega, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hXk : X + 2 ≤ ((j + 2 : ℕ) : ℝ) := by
      have := Nat.le_ceil X
      have : ((⌈X⌉₊ + 2 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at this ⊢; linarith
    set K : ℝ := ((j + 2 : ℕ) : ℝ) with hK
    have hL0 : 0 ≤ L := norm_nonneg _
    have hX0 : (5 + (1 + ε) * L) / ε ≤ X := by
      have : 0 ≤ ‖γ2‖ / η := by positivity
      simp only [X]; linarith
    have hX1 : ‖γ2‖ / η + L ≤ X := by
      have : 0 ≤ (5 + (1 + ε) * L) / ε := by positivity
      simp only [X]; linarith
    have hK1 : 1 ≤ K := by
      have : 0 ≤ X := le_trans (by positivity) hX0
      linarith
    have hKK : K ≤ K ^ 2 := by nlinarith
    have hpos : 0 < K ^ 2 - L := by
      have : L ≤ X := by
        have : 0 ≤ ‖γ2‖ / η := by positivity
        linarith
      nlinarith
    have hA : (K + 1) * (K + 2) ≤ (1 + ε) * (K ^ 2 - L) := by
      have h1 : 5 + (1 + ε) * L ≤ ε * K := by
        rw [div_le_iff₀ hε] at hX0; nlinarith
      have hK0 : 0 ≤ K := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hK0,
        mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ (1 + ε) * L)]
    have hB : ‖γ2‖ ≤ η * (K ^ 2 - L) := by
      have h1 : ‖γ2‖ / η ≤ K ^ 2 - L := by linarith
      rwa [div_le_iff₀ hη, mul_comm] at h1
    -- the recurrence at index `j + 2`
    have hk := congrFun hE (j + 2)
    simp only [odeSeriesCoeff, coeffShift, Pi.zero_apply] at hk
    have hDk : ((K : ℂ) * (K - 1) + 2 * ((m : ℂ) + 1) * K - (c + γ2)) * a (j + 2) =
        ((K : ℂ) + 1) * (K + 2) * a (j + 2 + 2) - γ2 * a j := by
      simp only [hK]; push_cast at hk ⊢; linear_combination -hk
    have hnD : K ^ 2 - L ≤ ‖(K : ℂ) * (K - 1) + 2 * ((m : ℂ) + 1) * K - (c + γ2)‖ := by
      have e : (K : ℂ) * (K - 1) + 2 * ((m : ℂ) + 1) * K =
          ((K * (K - 1) + 2 * ((m : ℝ) + 1) * K : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : 0 ≤ (m : ℝ) := by positivity
      nlinarith
    have hn := congrArg norm hDk
    rw [norm_mul] at hn
    have hup : ‖((K : ℂ) + 1) * (K + 2) * a (j + 2 + 2) - γ2 * a j‖ ≤
        (K + 1) * (K + 2) * ‖a (j + 2 + 2)‖ + ‖γ2‖ * ‖a j‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      have e1 : ‖(K : ℂ) + 1‖ = K + 1 := by
        rw [show (K : ℂ) + 1 = ((K + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have e2 : ‖(K : ℂ) + 2‖ = K + 2 := by
        rw [show (K : ℂ) + 2 = ((K + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, norm_mul, norm_mul, e1, e2]
    have : (K ^ 2 - L) * ‖a (j + 2)‖ ≤
        (K ^ 2 - L) * ((1 + ε) * ‖a (j + 2 + 2)‖ + η * ‖a (j + 2 - 2)‖) := by
      simp only [Nat.add_sub_cancel]
      calc (K ^ 2 - L) * ‖a (j + 2)‖ ≤ _ * ‖a (j + 2)‖ := by gcongr
        _ ≤ _ := hn.le.trans hup
        _ ≤ (1 + ε) * (K ^ 2 - L) * ‖a (j + 2 + 2)‖ + η * (K ^ 2 - L) * ‖a j‖ := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  have hsup := exists_le_mul_pow_of_superexp_recurrence (fun n => norm_nonneg (a n)) (by norm_num)
      (by norm_num) hD hrec
  -- infinite radius
  have hinf : (ofScalars ℂ a).radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨C, hC⟩ := hsup (1 / ((r : ℝ) + 1)) (by positivity)
    refine (ofScalars ℂ a).le_radius_of_bound C fun n => ?_
    rw [ofScalars_norm]
    have hr : (0 : ℝ) ≤ r := r.2
    calc ‖a n‖ * (r : ℝ) ^ n ≤ C * (1 / ((r : ℝ) + 1)) ^ n * (r : ℝ) ^ n := by
          gcongr; exact hC n
      _ = C * ((r : ℝ) / ((r : ℝ) + 1)) ^ n := by rw [div_pow, div_pow]; ring
      _ ≤ C * 1 := by
          have hC0 : 0 ≤ C := by simpa using (norm_nonneg (a 0)).trans (hC 0)
          gcongr
          exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      _ = C := mul_one C
  set E := (ofScalars ℂ a).sum
  have hEs : HasFPowerSeriesOnBall E (ofScalars ℂ a) 0 ⊤ := by
    have := (ofScalars ℂ a).hasFPowerSeriesOnBall (by rw [hinf]; exact ENNReal.zero_lt_top)
    rwa [hinf] at this
  have hEd : Differentiable ℂ E := fun z =>
    (hEs.analyticAt_of_mem (by simp)).differentiableAt
  refine ⟨E, hEd, fun z _ => ?_, fun z hz => ?_⟩
  · have h := hasSum_secondOrderOperator_coeff_mul_pow (a0 := 1) (a1 := 0) (a2 := -1) (b0 := 0)
      (b1 := -2 * ((m : ℂ) + 1)) (b2 := 0) (c0 := c + γ2) (c1 := 0) (c2 := -γ2) hEs
      (show z ∈ Metric.eball (0 : ℂ) ⊤ by simp)
    rw [hE] at h
    simp only [Pi.zero_apply, zero_mul] at h
    have := h.unique hasSum_zero
    linear_combination this
  · have hz' : z ∈ Metric.eball (0 : ℂ) ((6 / 5 : NNReal) : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_zero_right]
      have hz2 : ‖z‖ < 6 / 5 := by simpa using hz
      have : ‖z‖₊ < (6 / 5 : NNReal) := by
        rw [← NNReal.coe_lt_coe]; simp only [coe_nnNorm]; push_cast; linarith
      exact_mod_cast this
    exact (hEs.hasSum_mul_pow (by simp)).unique (hp.hasSum_mul_pow hz')

/-- Restriction of the factor equation to a subset. -/
private lemma isFactorSolution_mono {m : ℕ} {γ2 c : ℂ} {U V : Set ℂ} {f : ℂ → ℂ} (hUV : U ⊆ V)
    (hf : IsFactorSolution m γ2 c V f) : IsFactorSolution m γ2 c U f := fun z hz => hf z (hUV hz)

/-- `‖z - 1‖² = ‖z‖² - 2 Re z + 1`. -/
private lemma norm_sub_one_sq (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  ring

/-- Points of the closed disc of radius `6/5` with `Re z ≥ 0` lie in `|z - 1| < 5/3`. -/
private lemma norm_sub_one_lt_five_thirds {z : ℂ} (hz : ‖z‖ ≤ 6 / 5) (hre : 0 ≤ z.re) : ‖z -
    1‖ < 5 / 3 := by
  have h := norm_sub_one_sq z
  by_contra hc
  push Not at hc
  have : (5 / 3 : ℝ) ^ 2 ≤ ‖z - 1‖ ^ 2 := by gcongr
  nlinarith [norm_nonneg z]

/-- Membership in the reflected disc. -/
private lemma mem_neg_preimage_ball_one_iff {z : ℂ} : z ∈
    (fun w : ℂ => -w) ⁻¹' Metric.ball 1 (5 / 3) ↔
    ‖z + 1‖ < 5 / 3 := by
  simp [dist_eq_norm]

/-- **Construction of an entire solution** when `Y(0) Y'(0) = 0`: the Frobenius solution at `1`
and its reflection at `-1` glue to a solution on a disc of radius `> 1`. -/
theorem exists_entire_factorSolution {m : ℕ} {γ2 c : ℂ}
    (h : frobeniusSolution m γ2 c 0 * deriv (frobeniusSolution m γ2 c) 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ IsFactorSolution m γ2 c univ g ∧ g ≠ 0 := by
  set Y := frobeniusSolution m γ2 c with hYdef
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℂ, s * Y 0 = Y 0 ∧ -s * deriv Y 0 = deriv Y 0 := by
    rcases mul_eq_zero.1 h with h0 | h1
    · exact ⟨-1, by rw [h0]; ring, by ring⟩
    · exact ⟨1, by ring, by rw [h1]; ring⟩
  set Yt : ℂ → ℂ := fun z => s * Y (-z)
  set Bp : Set ℂ := Metric.ball 1 (5 / 3)
  set Bm : Set ℂ := (fun w : ℂ => -w) ⁻¹' Bp
  have hBm : Bm = Metric.ball (-1) (5 / 3) := by
    ext z; rw [mem_neg_preimage_ball_one_iff]
    simp [dist_eq_norm]
  set W := Bp ∩ Bm
  have hWo : IsOpen W := Metric.isOpen_ball.inter (by rw [hBm]; exact Metric.isOpen_ball)
  have hWc : IsPreconnected W :=
    ((convex_ball _ _).inter (by rw [hBm]; exact convex_ball _ _)).isPreconnected
  have hW1 : ∀ z ∈ W, 1 - z ^ 2 ≠ 0 := by
    rintro z ⟨hz1, hz2⟩ h0
    have : z = 1 ∨ z = -1 := by
      have : (z - 1) * (z + 1) = 0 := by linear_combination -h0
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rw [hBm] at hz2
    rcases this with rfl | rfl
    · norm_num [dist_eq_norm] at hz2
    · simp only [Bp, Metric.mem_ball, dist_eq_norm] at hz1
      norm_num at hz1
  have hYa := analyticOnNhd_frobeniusSolution m γ2 c
  have hYta : AnalyticOnNhd ℂ Yt Bm := fun z hz =>
    analyticAt_const.mul ((hYa (-z) hz).comp (f := fun w : ℂ => -w) (by fun_prop))
  have hYs := frobeniusSolution_isFactorSolution m γ2 c
  have hYts : IsFactorSolution m γ2 c Bm Yt := isFactorSolution_reflect hYs s
  have h0W : (0 : ℂ) ∈ W := ⟨by simp [Bp]; norm_num, by rw [hBm]; simp; norm_num⟩
  have hdYt : deriv Yt 0 = -s * deriv Y 0 := by
    simp only [Yt]
    rw [deriv_const_mul_field']
    beta_reduce
    rw [deriv_comp_neg]; simp
  have heq : EqOn Y Yt W :=
    isFactorSolution_eqOn_of_eq_of_deriv_eq hWo hWc hW1 (fun z hz => hYa z hz.1)
        (fun z hz => hYta z hz.2)
      (isFactorSolution_mono inter_subset_left hYs)
          (isFactorSolution_mono inter_subset_right hYts) h0W
      (by simp [Yt, hs0]) (by rw [hdYt, hs1])
  set G : ℂ → ℂ := fun z => if 0 ≤ z.re then Y z else Yt z
  have hGW : EqOn G Y W := by
    intro z hz
    simp only [G]
    split_ifs
    · rfl
    · exact (heq hz).symm
  have hGd : DifferentiableOn ℂ G (Metric.closedBall 0 (6 / 5)) := by
    intro z hz
    have hz' : ‖z‖ ≤ 6 / 5 := by simpa using hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy z.re 0 with hr | hr | hr
    · have hm : -z ∈ Bp := by
        have := norm_sub_one_lt_five_thirds (z := -z) (by simpa using hz') (by simp; linarith)
        simpa [Bp, dist_eq_norm] using this
      have hev : G =ᶠ[𝓝 z] Yt := by
        filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hr)]
          with w hw
        simp only [G, ite_eq_right_iff]; exact fun h => absurd h (not_le.2 hw)
      exact (hYta z hm).differentiableAt.congr_of_eventuallyEq hev
    · have hzW : z ∈ W := by
        refine ⟨?_, ?_⟩
        · have := norm_sub_one_lt_five_thirds hz' hr.ge
          simpa [Bp, dist_eq_norm] using this
        · show -z ∈ Bp
          have := norm_sub_one_lt_five_thirds (z := -z) (by simpa using hz') (by simp; linarith)
          simpa [Bp, dist_eq_norm] using this
      have hev : G =ᶠ[𝓝 z] Y := by
        filter_upwards [hWo.mem_nhds hzW] with w hw using hGW hw
      exact (hYa z hzW.1).differentiableAt.congr_of_eventuallyEq hev
    · have hm : z ∈ Bp := by
        have := norm_sub_one_lt_five_thirds hz' hr.le
        simpa [Bp, dist_eq_norm] using this
      have hev : G =ᶠ[𝓝 z] Y := by
        filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hr)]
          with w hw
        simp only [G, ite_eq_left_iff]; exact fun h => absurd hw.le h
      exact (hYa z hm).differentiableAt.congr_of_eventuallyEq hev
  have hsub : Metric.ball (0 : ℂ) (2 / 3) ⊆ W := by
    intro z hz
    have hz' : ‖z‖ < 2 / 3 := by simpa using hz
    refine ⟨?_, ?_⟩
    · simp only [Bp, Metric.mem_ball, dist_eq_norm]
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ < 5 / 3 := by simp; linarith
    · show -z ∈ Bp
      simp only [Bp, Metric.mem_ball, dist_eq_norm]
      calc ‖-z - 1‖ ≤ ‖-z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ < 5 / 3 := by simp; linarith
  have hGs : IsFactorSolution m γ2 c (Metric.ball 0 (2 / 3)) G :=
    isFactorSolution_congr Metric.isOpen_ball (fun z hz => (hGW (hsub hz)).symm)
      (isFactorSolution_mono (hsub.trans inter_subset_left) hYs)
  obtain ⟨E, hEd, hEs, hEG⟩ := exists_entire_factorSolution_of_ball hGd hGs
  refine ⟨E, hEd, hEs, fun hE0 => ?_⟩
  have hY0 : Y =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 2 / 3)] with z hz
    have h1 := hEG (Metric.ball_subset_ball (by norm_num) hz)
    rw [hE0, hGW (hsub hz)] at h1
    simpa using h1.symm
  have := hYa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (by simp; norm_num) hY0 (Metric.mem_ball_self (by norm_num) : (1 : ℂ) ∈ Bp)
  simp [frobeniusSolution_one] at this

end DLMF.Spheroidal
end
