/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elliptic.Basic.Integrals
public import DLMF.Hypergeometric.Identities.Whipple
import DLMF.Elliptic.Basic.LegendreBridges
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMF.Hypergeometric.Basic.CutPlane

/-!
# Complete elliptic integrals (Temme §12.1, DLMF §§19.2–19.7)

With the parameter `m = k²`,
`K(m) = ∫₀^{π/2} (1 - m sin²θ)^{-1/2} dθ` and `E(m) = ∫₀^{π/2} (1 - m sin²θ)^{1/2} dθ`.
The integrals are differentiated under the integral sign; one integration by parts,
`(1-m) ∫₀^{π/2} (1 - m sin²θ)^{-3/2} dθ = E(m)`, gives the derivatives (DLMF 19.4.1–19.4.2).
Legendre's relation (19.7.1) is TauCeti's `TauCeti.Real.legendre_relation`, transferred to the
parameter form through `DLMF.Elliptic.Basic.LegendreBridges`. Euler's integral
gives the hypergeometric forms (19.5.1–19.5.2).

## Main results

* `Real.hasDerivAt_completeEllipticKOfParameter`, `Real.hasDerivAt_completeEllipticEOfParameter`:
  DLMF 19.4.1–19.4.2 in the parameter `m`.
* `legendre_relation`: `E(m)K(1-m) + E(1-m)K(m) - K(m)K(1-m) = π/2`.
* `Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric`,
  `Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric`.
-/

public section

open Real Set Filter
open scoped Topology
open DLMF.Hypergeometric

noncomputable section

namespace DLMF.EllipticIntegrals

/-- Differentiation in the parameter of `∫₀^{π/2} (1 - m sin²θ)^p dθ`. -/
theorem hasDerivAt_integral_one_sub_mul_sin_sq_rpow (p : ℝ) {m₀ : ℝ} (hm : m₀ < 1) :
    HasDerivAt (fun m => ∫ θ in (0 : ℝ)..(π / 2), (1 - m * sin θ ^ 2) ^ p)
      (∫ θ in (0 : ℝ)..(π / 2), -p * sin θ ^ 2 * (1 - m₀ * sin θ ^ 2) ^ (p - 1)) m₀ := by
  set ε := (1 - m₀) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set δ := min 1 (1 - (m₀ + ε)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by rw [hε]; linarith)
  set R := 1 + (|m₀| + ε) with hR
  have hbase : ∀ m ∈ Metric.ball m₀ ε, ∀ θ : ℝ,
      δ ≤ 1 - m * sin θ ^ 2 ∧ 1 - m * sin θ ^ 2 ≤ R := by
    intro m hm θ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
    have hs := sin_sq_le_one θ
    have hs0 := sq_nonneg (sin θ)
    constructor
    · rcases le_or_gt m 0 with h | h
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    · have := one_sub_mul_sin_sq_le (m := m) θ
      have : |m| ≤ |m₀| + ε := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le m₀, le_abs_self m₀]
      linarith
  have hmem : ∀ m ∈ Metric.ball m₀ ε, m < 1 := by
    intro m hm; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; rw [hε] at hm; linarith
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := π / 2)
    (F := fun (m θ : ℝ) => (1 - m * sin θ ^ 2) ^ p)
    (F' := fun (m θ : ℝ) => -p * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (p - 1))
    (bound := fun _ => |p| * (δ ^ (p - 1) + R ^ (p - 1)))
    (Metric.ball_mem_nhds m₀ hεpos)
    (by
      filter_upwards [Metric.ball_mem_nhds m₀ hεpos] with m hm
      exact (continuous_one_sub_mul_sin_sq_rpow (hmem m hm) p).aestronglyMeasurable)
    ((continuous_one_sub_mul_sin_sq_rpow hm p).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => -p * sin θ ^ 2).mul
      (continuous_one_sub_mul_sin_sq_rpow hm (p - 1))).aestronglyMeasurable
    (Eventually.of_forall fun θ _ m hm => by
      obtain ⟨h1, h2⟩ := hbase m hm θ
      have hpos : 0 < 1 - m * sin θ ^ 2 := lt_of_lt_of_le hδpos h1
      have hpow : (1 - m * sin θ ^ 2) ^ (p - 1) ≤ δ ^ (p - 1) + R ^ (p - 1) := by
        rcases le_or_gt (p - 1) 0 with hq | hq
        · have := rpow_le_rpow_of_nonpos hδpos h1 hq
          linarith [rpow_nonneg (le_trans hδpos.le (h1.trans h2)) (p - 1)]
        · have := rpow_le_rpow hpos.le h2 hq.le
          linarith [rpow_nonneg hδpos.le (p - 1)]
      simp only [norm_mul, norm_neg, Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg (sin θ)), abs_of_pos (rpow_pos_of_pos hpos _)]
      have hs := sin_sq_le_one θ
      have hp := abs_nonneg p
      have hr := rpow_nonneg hpos.le (p - 1)
      calc |p| * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (p - 1)
          ≤ |p| * 1 * (δ ^ (p - 1) + R ^ (p - 1)) := by gcongr
        _ = |p| * (δ ^ (p - 1) + R ^ (p - 1)) := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ m hm => by
      have hpos := TauCeti.one_sub_mul_sin_sq_pos (hmem m hm) θ
      have h := ((hasDerivAt_id m).mul_const (sin θ ^ 2)).const_sub 1
      have h2 := h.rpow_const (p := p) (Or.inl hpos.ne')
      exact h2.congr_deriv (by simp only [id]; ring))
  exact key.2

/-- `x^{1/2} = x · x^{-1/2}` for `x > 0`. -/
theorem rpow_half_eq_mul {x : ℝ} (hx : 0 < x) : x ^ (1 / 2 : ℝ) = x * x ^ (-(1 / 2) : ℝ) := by
  rw [← rpow_one_add' hx.le (by norm_num)]; norm_num

/-- `x^{-3/2} = (x^{-1/2})³` for `x > 0`. -/
theorem rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = (x ^ (-(1 / 2) : ℝ)) ^ 3 := by
  rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num

/-- `(x^{-1/2})² x = 1` for `x > 0`. -/
theorem rpow_neg_half_sq_mul {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2) : ℝ)) ^ 2 * x = 1 := by
  rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num; rw [rpow_neg_one]; field_simp

/-- Integration by parts: `(1 - m) ∫₀^{π/2} (1 - m sin²θ)^{-3/2} dθ = E(m)`. -/
theorem one_sub_mul_integral_rpow_neg_three_halves {m : ℝ} (hm : m < 1) :
    (1 - m) * ∫ θ in (0 : ℝ)..(π / 2), (1 - m * sin θ ^ 2) ^ (-(3 / 2) : ℝ) =
      Real.completeEllipticEOfParameter m := by
  set G : ℝ → ℝ := fun θ => sin θ * cos θ * (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)
  set G' : ℝ → ℝ := fun θ => (cos θ * cos θ + sin θ * (-sin θ)) *
      (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) +
    sin θ * cos θ * (-(m * (2 * sin θ * cos θ)) * (-(1 / 2)) *
      (1 - m * sin θ ^ 2) ^ (-(1 / 2) - 1 : ℝ))
  have hG : ∀ θ, HasDerivAt G (G' θ) θ := by
    intro θ
    have hpos := TauCeti.one_sub_mul_sin_sq_pos hm θ
    have h1 := (hasDerivAt_sin θ).mul (hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun θ => 1 - m * sin θ ^ 2) (-(m * (2 * sin θ * cos θ))) θ := by
      have := ((hasDerivAt_sin θ).pow 2).const_mul m |>.const_sub 1
      exact this.congr_deriv (by simp)
    exact h1.mul (h2.rpow_const (Or.inl hpos.ne'))
  have hcont : Continuous G' := by
    have := continuous_one_sub_mul_sin_sq_rpow hm (-(1 / 2))
    have := continuous_one_sub_mul_sin_sq_rpow hm (-(1 / 2) - 1)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG θ)
    (hcont.intervalIntegrable 0 (π / 2))
  simp only [G, sin_pi_div_two, cos_pi_div_two, sin_zero, mul_zero, zero_mul, sub_zero]
    at hftc
  have hpt : ∀ θ, m * G' θ = (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) -
      (1 - m) * (1 - m * sin θ ^ 2) ^ (-(3 / 2) : ℝ) := by
    intro θ
    have hpos := TauCeti.one_sub_mul_sin_sq_pos hm θ
    have hr := rpow_neg_half_sq_mul hpos
    have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by rw [cos_sq']
    simp only [G']
    rw [rpow_half_eq_mul hpos, rpow_neg_three_halves_eq hpos,
      show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num, rpow_neg_three_halves_eq hpos]
    generalize (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) = r at *
    linear_combination (1 - m + m * sin θ ^ 2) * r * hr + (m * r + m ^ 2 * sin θ ^ 2 * r ^ 3) * hc
  have hint : ∫ θ in (0 : ℝ)..(π / 2), m * G' θ = 0 := by
    rw [intervalIntegral.integral_const_mul, hftc, mul_zero]
  simp_rw [hpt] at hint
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at hint
  · rw [Real.completeEllipticEOfParameter]; linarith
  · exact (continuous_one_sub_mul_sin_sq_rpow hm _).intervalIntegrable _ _
  · exact ((continuous_one_sub_mul_sin_sq_rpow hm _).const_mul _).intervalIntegrable _ _

/-- `dE/dm = (E - K)/(2m)` (DLMF 19.4.2 in the parameter `m = k²`). -/
@[dlmf 19.4.E2]
theorem Real.hasDerivAt_completeEllipticEOfParameter {m : ℝ} (hm : m < 1) (hm0 : m ≠ 0) :
    HasDerivAt Real.completeEllipticEOfParameter
        ((Real.completeEllipticEOfParameter m - Real.completeEllipticKOfParameter m) /
        (2 * m)) m := by
  have h := hasDerivAt_integral_one_sub_mul_sin_sq_rpow (1 / 2) hm
  refine h.congr_deriv ?_
  have hpt : ∀ θ, m * (-(1 / 2) * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (1 / 2 - 1 : ℝ)) =
      ((1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) - (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)) / 2 := by
    intro θ
    have hpos := TauCeti.one_sub_mul_sin_sq_pos hm θ
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, rpow_half_eq_mul hpos]
    ring
  have hint : m * ∫ θ in (0 : ℝ)..(π / 2),
      -(1 / 2) * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (1 / 2 - 1 : ℝ) =
      (Real.completeEllipticEOfParameter m - Real.completeEllipticKOfParameter m) / 2 := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((continuous_one_sub_mul_sin_sq_rpow hm _).intervalIntegrable _ _)
      ((continuous_one_sub_mul_sin_sq_rpow hm _).intervalIntegrable _ _)]
    rfl
  set I := ∫ θ in (0 : ℝ)..(π / 2), -(1 / 2) * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (1 / 2 - 1 : ℝ)
  rw [eq_div_iff (mul_ne_zero two_ne_zero hm0)]
  linarith

/-- `dK/dm = (E - (1-m)K)/(2m(1-m))` (DLMF 19.4.1 in the parameter `m = k²`). -/
@[dlmf 19.4.E1]
theorem Real.hasDerivAt_completeEllipticKOfParameter {m : ℝ} (hm : m < 1) (hm0 : m ≠ 0) :
    HasDerivAt Real.completeEllipticKOfParameter
      ((Real.completeEllipticEOfParameter m - (1 - m) * Real.completeEllipticKOfParameter m) /
          (2 * m * (1 - m))) m := by
  have h := hasDerivAt_integral_one_sub_mul_sin_sq_rpow (-(1 / 2)) hm
  refine h.congr_deriv ?_
  have hpt : ∀ θ, m * (-(-(1 / 2)) * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (-(1 / 2) - 1 : ℝ)) =
      ((1 - m * sin θ ^ 2) ^ (-(3 / 2) : ℝ) - (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)) / 2 := by
    intro θ
    have hpos := TauCeti.one_sub_mul_sin_sq_pos hm θ
    have hr := rpow_neg_half_sq_mul hpos
    rw [show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num, rpow_neg_three_halves_eq hpos]
    generalize (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) = r at *
    linear_combination (-(r / 2)) * hr
  have hint : m * ∫ θ in (0 : ℝ)..(π / 2),
      -(-(1 / 2)) * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (-(1 / 2) - 1 : ℝ) =
      (Real.completeEllipticEOfParameter m / (1 - m) -
          Real.completeEllipticKOfParameter m) / 2 := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((continuous_one_sub_mul_sin_sq_rpow hm _).intervalIntegrable _ _)
      ((continuous_one_sub_mul_sin_sq_rpow hm _).intervalIntegrable _ _),
      ← one_sub_mul_integral_rpow_neg_three_halves hm]
    have : (1 - m) ≠ 0 := by linarith
    field_simp
    rfl
  have h1m : (1 - m) ≠ 0 := by linarith
  set I := ∫ θ in (0 : ℝ)..(π / 2),
    -(-(1 / 2)) * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (-(1 / 2) - 1 : ℝ)
  have h2 : m * I * (2 * (1 - m)) = Real.completeEllipticEOfParameter m - (1 - m) *
      Real.completeEllipticKOfParameter m := by
    rw [hint]; field_simp
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hm0) h1m)]
  linarith

/-- `K(0) = π/2`. -/
theorem Real.completeEllipticKOfParameter_zero : Real.completeEllipticKOfParameter 0 = π / 2 := by
    simp [Real.completeEllipticKOfParameter]

/-- `E(0) = π/2`. -/
theorem Real.completeEllipticEOfParameter_zero : Real.completeEllipticEOfParameter 0 = π / 2 := by
    simp [Real.completeEllipticEOfParameter]

/-- `E(1) = 1` (DLMF 19.6.1). -/
@[dlmf 19.6.E1]
theorem Real.completeEllipticEOfParameter_one : Real.completeEllipticEOfParameter 1 = 1 := by
  rw [Real.completeEllipticEOfParameter]
  have h : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), (1 - 1 * sin θ ^ 2) ^ (1 / 2 : ℝ) = cos θ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    rw [one_mul, ← cos_sq', ← sqrt_eq_rpow, sqrt_sq (cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)]
  rw [intervalIntegral.integral_congr h, integral_cos]
  simp

/-- `K` is continuous on `(-∞, 1)`. -/
theorem Real.continuousAt_completeEllipticKOfParameter {m : ℝ} (hm : m < 1) : ContinuousAt
    Real.completeEllipticKOfParameter m :=
  (hasDerivAt_integral_one_sub_mul_sin_sq_rpow (-(1 / 2)) hm).continuousAt

/-- `E` is continuous. -/
theorem Real.continuous_completeEllipticEOfParameter : Continuous
    Real.completeEllipticEOfParameter := by
  unfold Real.completeEllipticEOfParameter
  have h : Continuous fun p : ℝ × ℝ => (1 - p.1 * sin p.2 ^ 2) ^ (1 / 2 : ℝ) :=
    (continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

/-- `K(1-m) ≤ (π/2) m^{-1/2}` for `0 < m ≤ 1`. -/
theorem Real.completeEllipticKOfParameter_one_sub_le {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    Real.completeEllipticKOfParameter (1 - m) ≤ π / 2 * m ^ (-(1 / 2) : ℝ) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2)
    (C := m ^ (-(1 / 2) : ℝ))
    (f := fun θ => (1 - (1 - m) * sin θ ^ 2) ^ (-(1 / 2) : ℝ)) (fun θ _ => by
      have hb : m ≤ 1 - (1 - m) * sin θ ^ 2 := by
        nlinarith [sin_sq_le_one θ, sq_nonneg (sin θ)]
      rw [Real.norm_of_nonneg (rpow_nonneg (by linarith) _)]
      exact rpow_le_rpow_of_nonpos hm hb (by norm_num))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at h
  rw [Real.completeEllipticKOfParameter]
  linarith [le_abs_self (∫ θ in (0 : ℝ)..(π / 2), (1 - (1 - m) * sin θ ^ 2) ^ (-(1 / 2) : ℝ))]

/-- `|E(m) - K(m)| ≤ π m` for `0 ≤ m ≤ 1/2`. -/
theorem Real.abs_completeEllipticEOfParameter_sub_completeEllipticKOfParameter_le {m : ℝ}
    (hm : 0 ≤ m) (hm2 : m ≤ 1 / 2) :
    |Real.completeEllipticEOfParameter m - Real.completeEllipticKOfParameter m| ≤ π * m := by
  have hm1 : m < 1 := by linarith
  rw [Real.completeEllipticEOfParameter, Real.completeEllipticKOfParameter,
      ← intervalIntegral.integral_sub
    ((continuous_one_sub_mul_sin_sq_rpow hm1 _).intervalIntegrable _ _)
    ((continuous_one_sub_mul_sin_sq_rpow hm1 _).intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2)
    (C := 2 * m) (f := fun θ => (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) -
      (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)) (fun θ _ => by
      have hpos := TauCeti.one_sub_mul_sin_sq_pos hm1 θ
      have hs := sin_sq_le_one θ
      have hs0 := sq_nonneg (sin θ)
      have hb : 1 / 2 ≤ 1 - m * sin θ ^ 2 := by nlinarith
      have hr : (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) ≤ 2 := by
        have := rpow_le_rpow_of_nonpos (by norm_num) hb (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
        have h2 : (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 := by
          rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_le_comm₀ (by positivity) two_pos,
            le_sqrt (by norm_num) (by norm_num)]
          norm_num
        linarith
      have hr0 := rpow_nonneg hpos.le (-(1 / 2) : ℝ)
      rw [rpow_half_eq_mul hpos, Real.norm_eq_abs,
        show (1 - m * sin θ ^ 2) * (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) -
          (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) =
          -(m * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      calc m * sin θ ^ 2 * (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) ≤ m * 1 * 2 := by gcongr
        _ = 2 * m := by ring)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at h
  linarith

/-- **Legendre's relation** in the parameter `m = k²`:
`E(m) K(1-m) + E(1-m) K(m) - K(m) K(1-m) = π/2` for `0 < m < 1` (DLMF 19.7.1). Derived from
TauCeti's modulus form `TauCeti.Real.legendre_relation` with `k = √m`. -/
@[dlmf 19.7.E1]
theorem legendre_relation {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Real.completeEllipticEOfParameter m * Real.completeEllipticKOfParameter (1 - m) +
      Real.completeEllipticEOfParameter (1 - m) * Real.completeEllipticKOfParameter m -
      Real.completeEllipticKOfParameter m * Real.completeEllipticKOfParameter (1 - m) = π / 2 := by
  have h := TauCeti.Real.legendre_relation (Real.sqrt_pos.mpr hm0)
    (by rw [Real.sqrt_lt' one_pos, one_pow]; exact hm1)
  rw [Real.sq_sqrt hm0.le] at h
  have h1 : (0 : ℝ) ≤ 1 - m := by linarith
  rw [Real.completeEllipticEOfParameter_eq_legendreEc_sqrt hm0.le,
    Real.completeEllipticEOfParameter_eq_legendreEc_sqrt h1,
    Real.completeEllipticKOfParameter_eq_legendreK_sqrt hm0.le,
    Real.completeEllipticKOfParameter_eq_legendreK_sqrt h1]
  exact h

open Complex in
/-- `∫₀^{π/2} (1 - m sin²θ)^{-a} dθ = (π/2) ₂F₁(a, 1/2; 1; m)` for `|m| < 1`. -/
theorem ofReal_integral_eq_ordinaryHypergeometric (a : ℝ) {m : ℝ} (hm : |m| < 1) :
    ((∫ θ in (0 : ℝ)..(π / 2), (1 - m * Real.sin θ ^ 2) ^ (-a) : ℝ) : ℂ) =
      (π / 2) * ₂F₁ (a : ℂ) (1 / 2) 1 (m : ℂ) := by
  have hm1 : m < 1 := lt_of_le_of_lt (le_abs_self m) hm
  have hhalf : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hsub : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  have hz : ‖(m : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hgamma : Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma (1 / 2) = (π : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2)
    rw [hsub, show (π : ℂ) * (1 / 2) = π / 2 by ring, Complex.sin_pi_div_two, div_one] at h
    exact h
  rw [ordinaryHypergeometric_eq_integral hhalf (by rwa [hsub]) hz, hsub, Complex.Gamma_one, hgamma]
  have hexp : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by ring
  simp only [hexp]
  rw [DLMF.Hypergeometric.integral_beta_half_weight
    (fun t : ℝ => (1 - (m : ℂ) * (t : ℂ)) ^ (-(a : ℂ))), intervalIntegral.integral_ofReal.symm]
  have hpt : ∀ θ : ℝ, (((1 - m * Real.sin θ ^ 2) ^ (-a) : ℝ) : ℂ) =
      (1 - (m : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)) ^ (-(a : ℂ)) := by
    intro θ
    rw [ofReal_cpow (TauCeti.one_sub_mul_sin_sq_pos hm1 θ).le]
    push_cast; ring_nf
  simp_rw [hpt]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- `K(m) = (π/2) ₂F₁(1/2, 1/2; 1; m)` for `|m| < 1` (DLMF 19.5.1). -/
@[dlmf 19.5.E1]
theorem Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric {m : ℝ} (hm : |m| < 1) :
    (Real.completeEllipticKOfParameter m : ℂ) = (π / 2) * ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (m : ℂ) := by
  have h := ofReal_integral_eq_ordinaryHypergeometric (1 / 2) hm
  push_cast at h
  rw [Real.completeEllipticKOfParameter]
  exact_mod_cast h

/-- `E(m) = (π/2) ₂F₁(-1/2, 1/2; 1; m)` for `|m| < 1` (DLMF 19.5.2). -/
@[dlmf 19.5.E2]
theorem Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric {m : ℝ} (hm : |m| < 1) :
    (Real.completeEllipticEOfParameter m : ℂ) = (π / 2) * ₂F₁ (-(1 / 2) : ℂ) (1 / 2) 1 (m : ℂ) := by
  have h := ofReal_integral_eq_ordinaryHypergeometric (-(1 / 2)) hm
  rw [neg_neg] at h
  push_cast at h
  rw [Real.completeEllipticEOfParameter]
  exact_mod_cast h

/-- The elliptic integral `K` agrees with the hypergeometric `compEllIntKkSeries` of
the hypergeometric chapter: `K(k²) = compEllIntKkSeries k` for `|k| < 1`. -/
theorem Real.completeEllipticKOfParameter_sq_eq_compEllIntKkSeries {k : ℝ} (hk : |k| < 1) :
    (Real.completeEllipticKOfParameter (k ^ 2) : ℂ) = DLMF.Hypergeometric.compEllIntKkSeries k := by
  have hk2 : |k ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg k) hk (by decide)
  rw [Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric hk2,
      DLMF.Hypergeometric.compEllIntKkSeries]
  push_cast; rfl

/-- `dK/dk = (E - k'² K)/(k k'²)` in the modulus `k` (DLMF 19.4.1). -/
@[dlmf 19.4.E1]
theorem Real.hasDerivAt_completeEllipticKOfParameter_sq {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ^ 2 < 1) :
    HasDerivAt (fun k => Real.completeEllipticKOfParameter (k ^ 2))
      ((Real.completeEllipticEOfParameter (k ^ 2) - (1 - k ^ 2) *
          Real.completeEllipticKOfParameter (k ^ 2)) /
        (k * (1 - k ^ 2))) k := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k := by simpa using hasDerivAt_pow 2 k
  have h := HasDerivAt.comp (h₂ := Real.completeEllipticKOfParameter) (h := fun x : ℝ => x ^ 2) k
    (Real.hasDerivAt_completeEllipticKOfParameter hk1 (pow_ne_zero 2 hk0)) hp
  refine h.congr_deriv ?_
  have : (1 : ℝ) - k ^ 2 ≠ 0 := by linarith
  field_simp

/-- `dE/dk = (E - K)/k` in the modulus `k` (DLMF 19.4.2). -/
@[dlmf 19.4.E2]
theorem Real.hasDerivAt_completeEllipticEOfParameter_sq {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ^ 2 < 1) :
    HasDerivAt (fun k => Real.completeEllipticEOfParameter (k ^ 2))
      ((Real.completeEllipticEOfParameter (k ^ 2) -
          Real.completeEllipticKOfParameter (k ^ 2)) / k) k := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k := by simpa using hasDerivAt_pow 2 k
  have h := HasDerivAt.comp (h₂ := Real.completeEllipticEOfParameter) (h := fun x : ℝ => x ^ 2) k
    (Real.hasDerivAt_completeEllipticEOfParameter hk1 (pow_ne_zero 2 hk0)) hp
  refine h.congr_deriv ?_
  field_simp

end DLMF.EllipticIntegrals

end
