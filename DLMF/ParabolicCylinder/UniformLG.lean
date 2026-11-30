/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.AsymptoticsZeros
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenExpansion
public import DLMF.ParabolicCylinder.Uniform.ExpansionData
import DLMF.ParabolicCylinder.Basic.WeberEquation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DLMF.ParabolicCylinder.UniformLGTools

/-!
# Olver's uniform expansion of `U(-½μ², μt√2)` for `t > 1` (DLMF 12.10.3)

With `a = -½μ²` and `z = μ t √2`, Weber's equation becomes `d²w/dt² = μ⁴ (t²-1) w`. We apply the
Liouville–Green expansion with error bounds (`LiouvilleGreen.exists_solution_expansion_exp`,
Olver, *Asymptotics and Special Functions*, Ch. 10, Thm. 3.1) with `u = μ²`,
`A = (t²-1)^{-1/4}`, `g = 0` and the coefficients `(-1)^s A_s(t)`, `A_s = u_s(t)/(t²-1)^{3s/2}`
(DLMF 12.10.8). The polynomial recursions DLMF 12.10.11–12.10.12 are exactly the Liouville–Green
recursion `A² A_s'' + 2AA'A_s' + AA''A_s = 2A_{s+1}'` (`CylinderLiouvilleGreen.recursion`). The
constructed solution is identified with `U` as the recessive solution at `+∞`: a Wronskian argument
(`CylinderLiouvilleGreen.eq_mul_of_tendsto`) together with the large-`t` limit
`U/(A e^{-μ²ξ}) → h(μ)` (`CylinderLiouvilleGreen.tendsto_U_div`, from DLMF 12.9.1). The normalizer
is `g = h/Φ(μ²)`, where `Φ` realizes the formal series `∑ c_s u^{-s}`, `c_s = lim_{t→∞} A_s(t)`
(`CylinderLiouvilleGreen.exists_asymptotic`, a Borel-type lemma). These tools, the amplitude and
coefficient definitions and the recursion live in `DLMF.ParabolicCylinder.UniformLGTools`.

## Main results

* `CylinderLiouvilleGreen.core`: the uniform estimate for each truncation order.
* `pcf_negative_parameter_uniform_U`: DLMF 12.10.3 with the normalizer
  `g(μ) ∼ h(μ)/∑ c_s μ^{-2s}`.

DLMF 12.10.14 (`IsCylinderGNormalizer`) additionally requires the identity
`(∑ c_s u^{-s})·(1 + ½∑ γ_s (u/2)^{-s}) ∼ 1`, which is not proved here.

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent
open Polynomial

/-- `A A'' = (3t²+2)/4 · (t²-1)^{-5/2}`. -/
theorem CylinderLiouvilleGreen.amplitude_mul_amplitudeDeriv2 {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv2 t =
        (C (3/4:ℝ) * X^2 + C (1/2:ℝ)).eval t * (t^2-1) ^ (-(5/2):ℝ) := by
  have hy : 0 < t^2-1 := by nlinarith
  unfold CylinderLiouvilleGreen.amplitude CylinderLiouvilleGreen.amplitudeDeriv2
  rw [show (t^2-1) ^ (-1/4:ℝ) * ((3*t^2+2)/4 * (t^2-1) ^ (-9/4:ℝ)) =
    (3*t^2+2)/4 * ((t^2-1) ^ (-1/4:ℝ) * (t^2-1) ^ (-9/4:ℝ)) by ring,
    CylinderLiouvilleGreen.rpow_mul hy (c := -(5/2)) (by norm_num)]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- The error-control integrand `|A A''|` is integrable at infinity. -/
theorem CylinderLiouvilleGreen.integrableOn_V {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun t => |CylinderLiouvilleGreen.amplitude t *
                              CylinderLiouvilleGreen.amplitudeDeriv2 t - (fun _ => (0:ℝ)) t *
                              CylinderLiouvilleGreen.amplitude t ^ 2|) (Ioi c) := by
  have := CylinderLiouvilleGreen.integrableOn_poly_rpow (C (3/4:ℝ) * X^2 + C (1/2:ℝ)) (d := 2)
      (by compute_degree)
    (e := 5/2) (by norm_num) (by norm_num) hc
  refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have : 1 < t := hc.trans ht
  simp only [zero_mul, sub_zero, CylinderLiouvilleGreen.amplitude_mul_amplitudeDeriv2 this]

/-- Tail bound for the error-control integral. -/
theorem CylinderLiouvilleGreen.tail_V {c : ℝ} (hc : 1 < c) : ∃ K, 0 ≤ K ∧ ∀ x, c ≤ x →
    ∫ t in Ioi x, |CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv2 t -
                     (fun _ => (0:ℝ)) t * CylinderLiouvilleGreen.amplitude t ^ 2| ≤ K := by
  obtain ⟨K, hK, hb⟩ := CylinderLiouvilleGreen.tail_poly_rpow (C (3/4:ℝ) * X^2 + C (1/2:ℝ)) (d := 2)
    (by compute_degree) (e := 5/2) (by norm_num) (by norm_num) hc
  refine ⟨K, hK, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t =>
    |(C (3/4:ℝ) * X^2 + C (1/2:ℝ)).eval t * (t^2-1) ^ (-(5/2):ℝ)|) (fun t ht => by
      have : 1 < t := lt_of_lt_of_le hc (hx.trans (le_of_lt ht))
      simp only [zero_mul, sub_zero, CylinderLiouvilleGreen.amplitude_mul_amplitudeDeriv2 this])]
  refine (hb x hx).trans ?_
  have : x ^ ((2:ℕ) - 2*(5/2:ℝ) + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  nlinarith

/-- Integrability of `|A_n'|` at infinity. -/
theorem CylinderLiouvilleGreen.integrableOn_coeffDeriv (n : ℕ) {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun t => |CylinderLiouvilleGreen.coeffDeriv n t|) (Ioi c) := by
  rcases n with _ | m
  · simp [CylinderLiouvilleGreen.coeffDeriv, pcfOlverPair]
  · have := CylinderLiouvilleGreen.integrableOn_poly_rpow (pcfOlverPair (m+1)).2 (d := 3*m+2)
      (CylinderLiouvilleGreen.natDegree_olverPair_snd m) (e := (3*((m+1:ℕ):ℝ)+2)/2) (by positivity)
      (by push_cast; linarith) hc
    simpa [CylinderLiouvilleGreen.coeffDeriv] using this

/-- Tail bound for `∫_x^∞ |A_n'|`: `≤ K x^{-2}` for `x ≥ c > 1`. -/
theorem CylinderLiouvilleGreen.tail_coeffDeriv (n : ℕ) {c : ℝ} (hc : 1 < c) : ∃ K, 0 ≤
    K ∧ ∀ x, c ≤ x →
    ∫ t in Ioi x, |CylinderLiouvilleGreen.coeffDeriv n t| ≤ K * x ^ (-2:ℝ) := by
  rcases n with _ | m
  · exact ⟨0, le_rfl, fun x _ => by simp [CylinderLiouvilleGreen.coeffDeriv, pcfOlverPair]⟩
  · obtain ⟨K, hK, hb⟩ := CylinderLiouvilleGreen.tail_poly_rpow (pcfOlverPair (m+1)).2 (d := 3*m+2)
      (CylinderLiouvilleGreen.natDegree_olverPair_snd m) (e := (3*((m+1:ℕ):ℝ)+2)/2) (by positivity)
      (by push_cast; linarith) hc
    refine ⟨K, hK, fun x hx => ?_⟩
    have := hb x hx
    rw [show ((3*m+2:ℕ):ℝ) - 2*((3*((m+1:ℕ):ℝ)+2)/2) + 1 = -2 by push_cast; ring] at this
    simpa [CylinderLiouvilleGreen.coeffDeriv] using this

/-- `A_s` is bounded on `[c, ∞)`, `c > 1`. -/
theorem CylinderLiouvilleGreen.bound_coeff (s : ℕ) {c : ℝ} (hc : 1 < c) : ∃ K, 0 ≤ K ∧ ∀ t, c ≤ t →
    |CylinderLiouvilleGreen.coeff s t| ≤ K := by
  obtain ⟨K, hK, hb⟩ :=
      CylinderLiouvilleGreen.poly_rpow_bound (pcfOlverU s)
      (CylinderLiouvilleGreen.natDegree_olverU s)
    (e := 3*s/2) (by positivity) hc
  refine ⟨K, hK, fun t ht => ?_⟩
  have := hb t ht
  rw [show ((3*s:ℕ):ℝ) - 2*(3*(s:ℝ)/2) = 0 by push_cast; ring, Real.rpow_zero, mul_one] at this
  exact this

/-- `A_0 = 1`. -/
theorem CylinderLiouvilleGreen.coeff_zero_eq_one (t : ℝ) :
    CylinderLiouvilleGreen.coeff 0 t = 1 := by
  simp [CylinderLiouvilleGreen.coeff, pcfOlverU, pcfOlverPair]

/-- `c_0 = 1`. -/
theorem CylinderLiouvilleGreen.limitCoeff_zero : CylinderLiouvilleGreen.limitCoeff 0 = 1 := by
  simp [CylinderLiouvilleGreen.limitCoeff, pcfOlverU, pcfOlverPair]

/-- `|c_s| ≤ K` whenever `|A_s| ≤ K` near infinity. -/
theorem CylinderLiouvilleGreen.abs_limitCoeff_le {s : ℕ} {c K : ℝ}
    (hb : ∀ t, c ≤ t → |CylinderLiouvilleGreen.coeff s t| ≤ K) :
    |CylinderLiouvilleGreen.limitCoeff s| ≤ K :=
  le_of_tendsto (CylinderLiouvilleGreen.tendsto_coeff s).abs (eventually_atTop.2 ⟨c, hb⟩)

/-- `ξ` is monotone on `(1, ∞)`. -/
theorem CylinderLiouvilleGreen.xi_mono {x t : ℝ} (hx : 1 < x) (hxt : x ≤ t) : pcfXi x
    ≤ pcfXi t := by
  have hm : MonotoneOn pcfXi (Ioi 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.sqrt (t^2-1))
      (convex_Ioi 1) (fun t ht =>
          (CylinderLiouvilleGreen.hasDerivAt_xi ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t _ => Real.sqrt_nonneg _)
    rw [interior_Ioi] at ht
    exact (CylinderLiouvilleGreen.hasDerivAt_xi ht).hasDerivWithinAt
  exact hm hx (lt_of_lt_of_le hx hxt) hxt

/-- `U(-μ²/2, μt√2)` as a function of `t`: first derivative. -/
theorem CylinderLiouvilleGreen.hasDerivAt_U (μ t : ℝ) :
    HasDerivAt (fun t : ℝ => parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2))
      ((μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (-μ^2/2) (μ*t*Real.sqrt 2)) t := by
  have h1 : HasDerivAt (fun w : ℂ => (μ:ℂ) * w * Real.sqrt 2) ((μ:ℂ) * Real.sqrt 2) (t:ℂ) := by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul (μ:ℂ)).mul_const ((Real.sqrt 2 : ℝ) : ℂ)
  have := ((hasDerivAt_parabolicCylinderU (-(μ:ℂ)^2/2) ((μ:ℂ) * t * Real.sqrt 2)).comp (t:ℂ)
      h1).comp_ofReal
  exact this.congr_deriv (by ring)

/-- `U(-μ²/2, μt√2)` as a function of `t`: Weber's equation `w'' = μ⁴(t²-1) w`. -/
theorem CylinderLiouvilleGreen.hasDerivAt_U' (μ t : ℝ) :
    HasDerivAt (fun t : ℝ => (μ:ℂ) * Real.sqrt 2 *
        parabolicCylinderUDeriv (-μ^2/2) (μ*t*Real.sqrt 2))
      (((μ^4*(t^2-1) : ℝ) : ℂ) * parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2)) t := by
  have h1 : HasDerivAt (fun w : ℂ => (μ:ℂ) * w * Real.sqrt 2) ((μ:ℂ) * Real.sqrt 2) (t:ℂ) := by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul (μ:ℂ)).mul_const ((Real.sqrt 2 : ℝ) : ℂ)
  have := (((hasDerivAt_parabolicCylinderUDeriv (-(μ:ℂ)^2/2) ((μ:ℂ) * t * Real.sqrt 2)).comp (t:ℂ)
    h1).comp_ofReal).const_mul ((μ:ℂ) * Real.sqrt 2)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine this.congr_deriv ?_
  push_cast
  linear_combination (((μ:ℂ)^4*(t:ℂ)^2/4) * (((Real.sqrt 2 : ℝ) : ℂ)^2 + 2) - (μ:ℂ)^4/2) *
    parabolicCylinderU (-(μ:ℂ)^2/2) ((μ:ℂ) * t * Real.sqrt 2) * hs2

/-- The truncated Olver series `∑_{s<N} A_s(t)/u^s`. -/
@[expose]
def CylinderLiouvilleGreen.coeffSum (N : ℕ) (u t : ℝ) : ℝ := ∑ s ∈ Finset.range N,
    CylinderLiouvilleGreen.coeff s t / u^s
/-- Its value at `t = ∞`: `∑_{s<N} c_s/u^s`. -/
@[expose]
def CylinderLiouvilleGreen.limitCoeffSum (N : ℕ) (u : ℝ) : ℝ := ∑ s ∈ Finset.range N,
    CylinderLiouvilleGreen.limitCoeff s / u^s

/-- The Liouville–Green series with coefficients `(-1)^s A_s` is the Olver series. -/
theorem CylinderLiouvilleGreen.lgSeries_eq (N : ℕ) (u t : ℝ) :
    LiouvilleGreen.lgSeries u (fun s t => (-1)^s * CylinderLiouvilleGreen.coeff s t) N t =
        CylinderLiouvilleGreen.coeffSum N u t := by
  unfold LiouvilleGreen.lgSeries CylinderLiouvilleGreen.coeffSum
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- A truncated series with leading term `1` and bounded higher coefficients is within
`K/u` of `1`. -/
theorem CylinderLiouvilleGreen.abs_sum_sub_one_le {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℝ}
    (hf0 : f 0 = 1) {K : ℕ → ℝ}
    (hK : ∀ s, |f s| ≤ K s) {u : ℝ} (hu : 1 ≤ u) :
    |∑ s ∈ Finset.range N, f s / u^s - 1| ≤ (∑ s ∈ Finset.range N, K s) / u := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hu0 : 0 < u := by linarith
  rw [Finset.sum_range_succ', hf0, pow_zero, div_one, add_sub_cancel_right,
    Finset.sum_range_succ', add_div]
  have hK0 : 0 ≤ K 0 := (abs_nonneg _).trans (hK 0)
  have : |∑ s ∈ Finset.range M, f (s+1) / u^(s+1)| ≤ (∑ s ∈ Finset.range M, K (s+1)) / u := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_div, abs_pow, abs_of_pos hu0]
    have h1 : u ≤ u^(s+1) := by
      calc u = u^1 := (pow_one u).symm
        _ ≤ u^(s+1) := pow_le_pow_right₀ hu (by omega)
    calc |f (s+1)| / u^(s+1) ≤ K (s+1) / u^(s+1) := by gcongr; exact hK _
      _ ≤ K (s+1) / u := by
        have := (abs_nonneg _).trans (hK (s+1))
        exact div_le_div_of_nonneg_left this hu0 h1
  have : 0 ≤ K 0 / u := by positivity
  linarith

/-- The Liouville–Green solution of 12.10.3 with `N` terms of the expansion, recessive at
`+∞`: `W = A e^{-uξ} (∑_{s<N} A_s u^{-s} + ε)` solves `W'' = (u²/A⁴) W` on `(1, ∞)`, and
`|ε t| ≤ I e^{V₀/2} t^{-2} / u^N` on `[c, ∞)` from the tail bounds `I t^{-2}` and `V₀`. -/
private theorem CylinderLiouvilleGreen.exists_lg_expansion {u c I V0 : ℝ} (hu1 : 1 ≤ u)
    (hc : 1 < c) (N : ℕ) (hI0 : 0 ≤ I)
    (hI : ∀ x, c ≤ x → ∫ t in Ioi x, |CylinderLiouvilleGreen.coeffDeriv N t| ≤ I * x ^ (-2:ℝ))
    (hV : ∀ x, c ≤ x → ∫ t in Ioi x, |CylinderLiouvilleGreen.amplitude t *
      CylinderLiouvilleGreen.amplitudeDeriv2 t -
        (fun _ => (0:ℝ)) t * CylinderLiouvilleGreen.amplitude t ^ 2| ≤ V0) :
    ∃ ε w' : ℝ → ℝ, (∀ t, 1 < t →
      HasDerivAt (fun y => CylinderLiouvilleGreen.amplitude y * Real.exp (-(u * pcfXi y)) *
        (CylinderLiouvilleGreen.coeffSum N u y + ε y)) (w' t) t ∧
      HasDerivAt w' (u ^ 2 * (CylinderLiouvilleGreen.amplitude t ^ 4)⁻¹ *
        (CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) *
          (CylinderLiouvilleGreen.coeffSum N u t + ε t))) t) ∧
      ∀ t, c ≤ t → |ε t| ≤ I * Real.exp (V0 / 2) * t ^ (-2:ℝ) / u ^ N := by
  have hu0 : 0 < u := by linarith
  obtain ⟨ε, ε', w', H⟩ := LiouvilleGreen.exists_solution_expansion_exp (a := 1) hu0
    (A := CylinderLiouvilleGreen.amplitude) (A' := CylinderLiouvilleGreen.amplitudeDeriv)
        (A'' := CylinderLiouvilleGreen.amplitudeDeriv2) (ξ := pcfXi) (g := fun _ => 0)
    (fun x hx => (CylinderLiouvilleGreen.amplitude_pos hx).ne')
        (fun x hx => CylinderLiouvilleGreen.hasDerivAt_amplitude hx)
    (fun x hx => CylinderLiouvilleGreen.hasDerivAt_amplitudeDeriv hx)
        CylinderLiouvilleGreen.continuousOn_amplitudeDeriv2 continuousOn_const
    (fun x hx => by rw [CylinderLiouvilleGreen.amplitude_sq_recip hx];
                    exact CylinderLiouvilleGreen.hasDerivAt_xi hx)
    (fun c' hc' => CylinderLiouvilleGreen.integrableOn_V hc') (n := N)
    (As := fun s t => (-1)^s * CylinderLiouvilleGreen.coeff s t)
        (Ad := fun s t => (-1)^s * CylinderLiouvilleGreen.coeffDeriv s t)
    (Ad2 := fun s t => (-1)^s * CylinderLiouvilleGreen.coeffDeriv2 s t)
    (fun s _ x hx => (CylinderLiouvilleGreen.hasDerivAt_coeff s hx).const_mul _)
    (fun s _ x hx => (CylinderLiouvilleGreen.hasDerivAt_coeffDeriv s hx).const_mul _)
    (fun s _ => continuousOn_const.mul (CylinderLiouvilleGreen.continuousOn_coeffDeriv2 s))
    (fun x _ => by simp [CylinderLiouvilleGreen.coeffDeriv, pcfOlverPair])
    (fun s _ x hx => by
      have := CylinderLiouvilleGreen.recursion s hx
      simp only [zero_mul, sub_zero]
      rw [pow_succ]
      linear_combination (-1:ℝ)^s * this)
    (fun c' hc' => by simpa [abs_mul] using CylinderLiouvilleGreen.integrableOn_coeffDeriv N hc')
  simp only [CylinderLiouvilleGreen.lgSeries_eq] at H
  refine ⟨ε, w', fun t ht => ⟨(H t ht).2.1, by simpa only [add_zero] using (H t ht).2.2.1⟩,
    fun t ht => ?_⟩
  have ht1 : 1 < t := lt_of_lt_of_le hc ht
  have h4 := (H t ht1).2.2.2.1
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, zero_mul, sub_zero] at h4
  have hV' := hV t ht
  simp only [zero_mul, sub_zero, abs_mul] at hV'
  refine h4.trans ?_
  have e1 : Real.exp ((∫ x in Ioi t, |CylinderLiouvilleGreen.amplitude
      x| * |CylinderLiouvilleGreen.amplitudeDeriv2 x|) / (2*u)) ≤ Real.exp (V0/2) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ ∫ x in Ioi t, |CylinderLiouvilleGreen.amplitude
        x| * |CylinderLiouvilleGreen.amplitudeDeriv2 x| :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    nlinarith
  have e2 := hI t ht
  have hnn : 0 ≤ ∫ x in Ioi t, |CylinderLiouvilleGreen.coeffDeriv N x| :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  calc (∫ x in Ioi t, |CylinderLiouvilleGreen.coeffDeriv N x|) / u^N *
        Real.exp ((∫ x in Ioi t, |CylinderLiouvilleGreen.amplitude
            x| * |CylinderLiouvilleGreen.amplitudeDeriv2 x|) / (2*u))
      ≤ (I * t ^ (-2:ℝ)) / u^N * Real.exp (V0/2) := by
        gcongr
    _ = I * Real.exp (V0 / 2) * t ^ (-2:ℝ) / u ^ N := by ring

/-- Combination of the bounds `|s - 1| ≤ K/u` for a truncated series and
`|e| ≤ C t^{-2}/u^N` for the error term. -/
private theorem CylinderLiouvilleGreen.abs_add_sub_one_le {u K C s e t : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hu1 : 1 ≤ u) (hC : 0 ≤ C) (ht : 1 ≤ t) (hsmall : (K + C) / u ≤ 1 / 2)
    (hs : |s - 1| ≤ K / u) (he : |e| ≤ C * t ^ (-2:ℝ) / u ^ N) : |s + e - 1| ≤ 1 / 2 := by
  have hu0 : 0 < u := by linarith
  have he' : |e| ≤ C / u := by
    have h1 : t ^ (-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
    have h2 : u ≤ u ^ N := by
      calc u = u^1 := (pow_one u).symm
        _ ≤ u ^ N := pow_le_pow_right₀ hu1 hN
    refine he.trans ?_
    calc C * t ^ (-2:ℝ) / u ^ N ≤ C * 1 / u ^ N := by gcongr
      _ ≤ C / u := by rw [mul_one]; exact div_le_div_of_nonneg_left hC hu0 h2
  have : |s + e - 1| ≤ |s - 1| + |e| := by
    rw [show s + e - 1 = (s - 1) + e by ring]
    exact abs_add_le _ _
  have : K / u + C / u ≤ 1 / 2 := by rw [← add_div]; exact hsmall
  linarith

/-- `A(t) e^{-uξ(t)} f(t) → 0` at `+∞` when `|f - 1| ≤ 1/2` on `[c, ∞)`. -/
private theorem CylinderLiouvilleGreen.tendsto_mul_of_abs_sub_one_le {u c : ℝ} (hu0 : 0 < u)
    (hc : 1 < c) {f : ℝ → ℝ} (hf : ∀ t, c ≤ t → |f t - 1| ≤ 1 / 2) :
    Tendsto (fun t => CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) * f t)
      atTop (𝓝 0) := by
  have hb : Tendsto (fun t => (3/2 * Real.exp (-(u * pcfXi c))) *
      CylinderLiouvilleGreen.amplitude t) atTop (𝓝 0) := by
    simpa using CylinderLiouvilleGreen.tendsto_amplitude.const_mul
        (3/2 * Real.exp (-(u * pcfXi c)))
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_ge_atTop c] with t ht
    have ht1 : 1 < t := lt_of_lt_of_le hc ht
    have h12 := abs_le.1 (hf t ht)
    exact (mul_pos (mul_pos (CylinderLiouvilleGreen.amplitude_pos ht1) (Real.exp_pos _))
      (by linarith [h12.1])).le
  · filter_upwards [eventually_ge_atTop c] with t ht
    have ht1 : 1 < t := lt_of_lt_of_le hc ht
    have h1 : Real.exp (-(u * pcfXi t)) ≤ Real.exp (-(u * pcfXi c)) :=
      Real.exp_le_exp.2 (by nlinarith [CylinderLiouvilleGreen.xi_mono hc ht])
    have h12 := abs_le.1 (hf t ht)
    have h2 : f t ≤ 3/2 := by linarith [h12.2]
    have hA := (CylinderLiouvilleGreen.amplitude_pos ht1).le
    calc CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) * f t
        ≤ CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi c)) * (3/2) := by
          gcongr
          linarith [h12.1]
      _ = 3/2 * Real.exp (-(u * pcfXi c)) * CylinderLiouvilleGreen.amplitude t := by ring

/-- A function bounded by `C t^{-2}/u^N` on `[c, ∞)` tends to `0` at `+∞`. -/
private theorem CylinderLiouvilleGreen.tendsto_of_abs_le_rpow {c C u : ℝ} {N : ℕ}
    {ε : ℝ → ℝ} (h : ∀ t, c ≤ t → |ε t| ≤ C * t ^ (-2:ℝ) / u^N) : Tendsto ε atTop (𝓝 0) := by
  have hb : Tendsto (fun t : ℝ => C * t ^ (-2:ℝ) / u^N) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).const_mul C).div_const
      (u^N)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop c] with t ht
  rw [Real.norm_eq_abs]; exact h t ht

/-- Algebra of the identification `U = κ L (s + e)` with `κ S = h`. -/
private theorem CylinderLiouvilleGreen.mul_div_sub_eq {U κ L S h s e : ℂ}
    (hU : U = κ * (L * (s + e))) (hκS : κ * S = h) (hh : h ≠ 0) (hL : L ≠ 0) (hS : S ≠ 0) :
    U * S / (h * L) - s = e := by
  subst hU hκS
  have hκ : κ ≠ 0 := by rintro rfl; simp at hh
  field_simp
  ring

/-- Identification of `U(-μ²/2, μt√2)` with the Liouville–Green solution
`W = A e^{-uξ}(∑_{s<N} A_s u^{-s} + ε)`, `u = μ²`, by recessive uniqueness: `U = κ W` on
`(c, ∞)` with `κ ∑_{s<N} A_s(∞) u^{-s} = h(μ)`. -/
private theorem CylinderLiouvilleGreen.exists_U_eq_mul {μ u c : ℝ} (hμ0 : 0 < μ)
    (hu : u = μ ^ 2) (hc : 1 < c) {N : ℕ} {ε w' : ℝ → ℝ}
    (H : ∀ t, 1 < t →
      HasDerivAt (fun y => CylinderLiouvilleGreen.amplitude y * Real.exp (-(u * pcfXi y)) *
        (CylinderLiouvilleGreen.coeffSum N u y + ε y)) (w' t) t ∧
      HasDerivAt w' (u ^ 2 * (CylinderLiouvilleGreen.amplitude t ^ 4)⁻¹ *
        (CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) *
          (CylinderLiouvilleGreen.coeffSum N u t + ε t))) t)
    (hsum : ∀ t, c ≤ t → |CylinderLiouvilleGreen.coeffSum N u t + ε t - 1| ≤ 1/2)
    (hεl : Tendsto ε atTop (𝓝 0)) (hS0 : CylinderLiouvilleGreen.limitCoeffSum N u ≠ 0) :
    ∃ κ : ℂ, (∀ t, c < t → parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) =
      κ * ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) *
        (CylinderLiouvilleGreen.coeffSum N u t + ε t) : ℝ) : ℂ)) ∧
      κ * CylinderLiouvilleGreen.limitCoeffSum N u = pcfH μ := by
  have hu0 : 0 < u := by rw [hu]; positivity
  have hpos : ∀ t, c ≤ t → 1/2 ≤ CylinderLiouvilleGreen.coeffSum N u t + ε t := fun t ht => by
    have := abs_le.1 (hsum t ht); linarith [this.1]
  set W : ℝ → ℝ := fun t => CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) *
      (CylinderLiouvilleGreen.coeffSum N u t + ε t)
    with hWdef
  set q : ℝ → ℝ := fun t => u^2 * (CylinderLiouvilleGreen.amplitude t ^ 4)⁻¹ with hq
  have hAe : ∀ t, 1 < t → 0 < CylinderLiouvilleGreen.amplitude t *
      Real.exp (-(u * pcfXi t)) := fun t ht =>
    mul_pos (CylinderLiouvilleGreen.amplitude_pos ht) (Real.exp_pos _)
  -- `W → 0`
  have hWl : Tendsto W atTop (𝓝 0) := CylinderLiouvilleGreen.tendsto_mul_of_abs_sub_one_le
    (f := fun t => CylinderLiouvilleGreen.coeffSum N u t + ε t) hu0 hc hsum
  -- `ε → 0` and the limit of the series
  have hserl : Tendsto (fun t => CylinderLiouvilleGreen.coeffSum N u t) atTop
      (𝓝 (CylinderLiouvilleGreen.limitCoeffSum N u)) :=
    tendsto_finsetSum _ fun s _ => (CylinderLiouvilleGreen.tendsto_coeff s).div_const _
  have hsl : Tendsto (fun t => ((CylinderLiouvilleGreen.coeffSum N u t + ε t : ℝ) : ℂ)) atTop
      (𝓝 (CylinderLiouvilleGreen.limitCoeffSum N u : ℂ)) := by
    have := (hserl.add hεl); rw [add_zero] at this
    exact (Complex.continuous_ofReal.tendsto _).comp this
  have hUl := CylinderLiouvilleGreen.tendsto_U_div hμ0
  have hS0' : (CylinderLiouvilleGreen.limitCoeffSum N u : ℂ) ≠ 0 := by exact_mod_cast hS0
  have hl : Tendsto (fun t : ℝ => parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) / (W t : ℂ)) atTop
      (𝓝 (pcfH μ / CylinderLiouvilleGreen.limitCoeffSum N u)) := by
    refine (hUl.div hsl hS0').congr' ?_
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp only [Pi.div_apply, hWdef, hu]
    push_cast
    rw [div_div]
  -- identification with `U`
  obtain ⟨κ, hκ⟩ := CylinderLiouvilleGreen.eq_mul_of_tendsto (b := c) (q := q)
    (U := fun t => parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2))
    (U' := fun t => (μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (-μ^2/2) (μ*t*Real.sqrt 2))
        (W := W) (W' := w')
    (fun t _ => CylinderLiouvilleGreen.hasDerivAt_U μ t)
    (fun t ht => by
      have h1 : 1 < t := lt_trans hc ht
      have := CylinderLiouvilleGreen.hasDerivAt_U' μ t
      refine this.congr_deriv ?_
      congr 2
      simp only [hq, CylinderLiouvilleGreen.amplitude_pow_four_recip h1, hu]; ring)
    (fun t ht => (H t (lt_trans hc ht)).1)
    (fun t ht => (H t (lt_trans hc ht)).2)
    (fun t ht => (mul_pos (hAe t (lt_trans hc ht)) (by linarith [hpos t ht.le])).ne') hWl hl
  -- the constant
  have hκS : κ * CylinderLiouvilleGreen.limitCoeffSum N u = pcfH μ := by
    refine tendsto_nhds_unique ((hsl.const_mul κ).congr' ?_) hUl
    filter_upwards [eventually_gt_atTop c] with t ht
    have ht1 : 1 < t := lt_trans hc ht
    have hne : ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (hAe t ht1).ne'
    rw [hκ t ht]
    have hA0 : (CylinderLiouvilleGreen.amplitude t : ℂ) ≠ 0 := by
        exact_mod_cast (CylinderLiouvilleGreen.amplitude_pos ht1).ne'
    simp only [hWdef, hu]
    push_cast
    field_simp
  exact ⟨κ, hκ, hκS⟩

/-- **Core estimate for DLMF 12.10.3.** For `t ≥ 1+δ` and `μ` large,
`U(-μ²/2, μt√2) S_N(μ²)/(h(μ) A(t) e^{-μ²ξ(t)}) = ∑_{s<N} A_s(t) μ^{-2s} + O(μ^{-2N})`. -/
theorem CylinderLiouvilleGreen.core {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) : ∃ C μ₀ : ℝ,
    1 ≤ μ₀ ∧ 0 ≤ C ∧
    ∀ μ, μ₀ ≤ μ → |CylinderLiouvilleGreen.limitCoeffSum N (μ^2) - 1| ≤ 1/2 ∧ ∀ t, 1 + δ ≤ t →
      ‖parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) *
          (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) /
        (pcfH μ * ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ)) -
          (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ)‖ ≤ C /
              (μ^2)^N ∧ |CylinderLiouvilleGreen.coeffSum N (μ^2) t| ≤ 3/2 := by
  set c : ℝ := 1 + δ/2 with hcdef
  have hc : 1 < c := by linarith
  choose KA hKA0 hKA using fun s => CylinderLiouvilleGreen.bound_coeff s hc
  set KS := ∑ s ∈ Finset.range N, KA s
  have hKS : 0 ≤ KS := Finset.sum_nonneg fun s _ => hKA0 s
  obtain ⟨I, hI0, hI⟩ := CylinderLiouvilleGreen.tail_coeffDeriv N hc
  obtain ⟨V0, -, hV⟩ := CylinderLiouvilleGreen.tail_V hc
  set Cε := I * Real.exp (V0/2)
  have hCε : 0 ≤ Cε := by positivity
  refine ⟨Cε, max 1 (2*(KS+Cε)+1), le_max_left _ _, hCε, fun μ hμ => ?_⟩
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμ0 : 0 < μ := by linarith
  set u := μ^2 with hu
  have hu1 : 1 ≤ u := by nlinarith
  have hu0 : 0 < u := by linarith
  have huK : 2*(KS+Cε) ≤ u := by nlinarith [le_max_right 1 (2*(KS+Cε)+1)]
  have hsmall : (KS + Cε)/u ≤ 1/2 := by rw [div_le_iff₀ hu0]; linarith
  -- bounds on the series and on `S`
  have hser : ∀ t, c ≤ t → |CylinderLiouvilleGreen.coeffSum N u t - 1| ≤ KS/u := fun t ht =>
    CylinderLiouvilleGreen.abs_sum_sub_one_le hN (CylinderLiouvilleGreen.coeff_zero_eq_one t)
        (fun s => hKA s t ht) hu1
  have hS : |CylinderLiouvilleGreen.limitCoeffSum N u - 1| ≤ KS/u :=
    CylinderLiouvilleGreen.abs_sum_sub_one_le hN CylinderLiouvilleGreen.limitCoeff_zero
        (fun s => CylinderLiouvilleGreen.abs_limitCoeff_le (hKA s)) hu1
  have hKSu : KS/u ≤ 1/2 := le_trans (div_le_div_of_nonneg_right (by linarith) hu0.le) hsmall
  refine ⟨hS.trans hKSu, ?_⟩
  -- the Liouville–Green solution and the error bound on `[c, ∞)`
  obtain ⟨ε, w', H, hεb⟩ := CylinderLiouvilleGreen.exists_lg_expansion hu1 hc N hI0 hI hV
  have hεb : ∀ t, c ≤ t → |ε t| ≤ Cε * t ^ (-2:ℝ) / u^N := hεb
  have hsum : ∀ t, c ≤ t → |CylinderLiouvilleGreen.coeffSum N u t + ε t - 1| ≤ 1/2 :=
    fun t ht => CylinderLiouvilleGreen.abs_add_sub_one_le hN hu1 hCε (by linarith) hsmall
      (hser t ht) (hεb t ht)
  have hS0 : CylinderLiouvilleGreen.limitCoeffSum N u ≠ 0 := by
    have := abs_le.1 (hS.trans hKSu); intro h; rw [h] at this; linarith [this.1]
  have hS0' : (CylinderLiouvilleGreen.limitCoeffSum N u : ℂ) ≠ 0 := by exact_mod_cast hS0
  obtain ⟨κ, hκ, hκS⟩ := CylinderLiouvilleGreen.exists_U_eq_mul hμ0 hu hc H hsum
    (CylinderLiouvilleGreen.tendsto_of_abs_le_rpow hεb) hS0
  have hh0 : pcfH μ ≠ 0 := by rw [CylinderLiouvilleGreen.pcfH_eq hμ0];
                              exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
  intro t ht
  have htc : c < t := by linarith
  have ht1 : 1 < t := lt_trans hc htc
  have hne : ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (CylinderLiouvilleGreen.amplitude_pos ht1) (Real.exp_pos _)).ne'
  refine ⟨?_, ?_⟩
  · have heq : parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) *
        (CylinderLiouvilleGreen.limitCoeffSum N u : ℂ) /
        (pcfH μ * ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(u * pcfXi t)) : ℝ) : ℂ)) -
            (CylinderLiouvilleGreen.coeffSum N u t : ℂ) =
        (ε t : ℂ) := by
      refine CylinderLiouvilleGreen.mul_div_sub_eq ?_ hκS hh0 hne hS0'
      rw [hκ t htc]
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    refine (hεb t (by linarith)).trans ?_
    have h1 : t ^ (-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have : Cε * t ^ (-2:ℝ) ≤ Cε := by nlinarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ t) (-2:ℝ)]
    exact div_le_div_of_nonneg_right this (by positivity)
  · have := abs_le.1 ((hser t (by linarith)).trans hKSu)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- Eventual statements for the uniform filter. -/
theorem CylinderLiouvilleGreen.eventually_uniform {S : Set ℝ} {P : ℝ × ℝ → Prop} (μ₀ : ℝ)
    (h : ∀ μ, μ₀ ≤ μ → ∀ t ∈ S, P (μ, t)) : ∀ᶠ p in pcfUniformFilter S, P p := by
  unfold pcfUniformFilter
  rw [eventually_inf_principal]
  filter_upwards [(eventually_ge_atTop μ₀).comap Prod.fst] with p hp hpS
  exact h p.1 hp p.2 hpS

/-- The complex denominator of DLMF 12.10.3 is real. -/
theorem CylinderLiouvilleGreen.denominator_eq {μ t : ℝ} (ht : 1 < t) (G : ℂ) :
    G * cexp (-(μ:ℂ)^2 * (pcfXi t : ℂ)) / ((t:ℂ)^2-1)^(1/4:ℂ) =
      G * ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ) := by
  have hy : 0 < t^2-1 := by nlinarith
  have e1 : ((t:ℂ)^2-1)^(1/4:ℂ) = (((t^2-1) ^ (1/4:ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  have hp : 0 < (t^2-1) ^ (1/4:ℝ) := Real.rpow_pos_of_pos hy _
  rw [e1, CylinderLiouvilleGreen.amplitude, show (-1/4:ℝ) = -(1/4) by norm_num, Real.rpow_neg hy.le]
  have hp' : (((t^2-1) ^ (1/4:ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

/-- `pcfOlverA` is the real coefficient `A_s` for `t > 1`. -/
theorem CylinderLiouvilleGreen.olverA_eq (s : ℕ) {t : ℝ} (ht : 1 < t) : pcfOlverA s t =
    (CylinderLiouvilleGreen.coeff s t : ℂ) := by
  have hy : 0 < t^2-1 := by nlinarith
  have e1 : ((t:ℂ)^2-1)^(3*(s:ℂ)/2) = (((t^2-1) ^ (3*(s:ℝ)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  rw [pcfOlverA, e1, CylinderLiouvilleGreen.coeff, Real.rpow_neg hy.le]
  push_cast
  rw [div_eq_mul_inv]

/-- The series of `pcfOlverA` is the real series `CylinderLiouvilleGreen.coeffSum`. -/
theorem CylinderLiouvilleGreen.sum_olverA_eq (N : ℕ) (μ : ℝ) {t : ℝ} (ht : 1 < t) :
    ∑ s ∈ Finset.range N, pcfOlverA s t / (μ:ℂ)^(2*s) =
        (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ) := by
  rw [CylinderLiouvilleGreen.coeffSum]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [CylinderLiouvilleGreen.olverA_eq s ht, pow_mul]

/-- The complex series `∑ c_s μ^{-2s}` is real. -/
theorem CylinderLiouvilleGreen.sum_limitCoeff_eq (N : ℕ) (μ : ℝ) :
    ∑ s ∈ Finset.range N, (CylinderLiouvilleGreen.limitCoeff s : ℂ) / (μ:ℂ)^(2*s) =
        (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) := by
  rw [CylinderLiouvilleGreen.limitCoeffSum]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pow_mul]

/-- `‖μ^{-2N}‖ = (μ²)^{-N}` for `μ > 0`. -/
theorem CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    ‖(μ:ℂ)^(-(2*N:ℤ))‖ = ((μ^2)^N)⁻¹ := by
  rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ, zpow_neg,
    show (2*N:ℤ) = ((2*N:ℕ):ℤ) by push_cast; ring, zpow_natCast, pow_mul]

/-- The Borel sum of the coefficients `c_s`, composed with `u = μ²`. -/
theorem CylinderLiouvilleGreen.borel_bound {Φ : ℝ → ℝ} (hΦ : ∀ N : ℕ,
    (fun u : ℝ => Φ u - ∑ s ∈ Finset.range N, CylinderLiouvilleGreen.limitCoeff s / u^s) =O[atTop]
        (fun u : ℝ => (u^N)⁻¹))
    (N : ℕ) : ∃ B μ₁ : ℝ, 0 ≤ B ∧ 1 ≤ μ₁ ∧ ∀ μ, μ₁ ≤ μ →
      |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| ≤ B / (μ^2)^N := by
  obtain ⟨B, hB⟩ := (hΦ N).bound
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (hB.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨max B 0, max 1 u₁, le_max_right _ _, le_max_left _ _, fun μ hμ => ?_⟩
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμu : u₁ ≤ μ^2 := by nlinarith [le_max_right 1 u₁]
  obtain ⟨h1, h2⟩ := hu₁ (μ^2) hμu
  have hpos : 0 < (μ^2)^N := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hpos] at h1
  rw [CylinderLiouvilleGreen.limitCoeffSum]
  calc _ ≤ B * ((μ^2)^N)⁻¹ := h1
    _ ≤ max B 0 * ((μ^2)^N)⁻¹ := by gcongr; exact le_max_left _ _
    _ = max B 0 / (μ^2)^N := by rw [div_eq_mul_inv]

/-- **DLMF 12.10.3 with an explicit normalizer** (Olver's uniform expansion of `U` for
`t > 1`). There is a function `g` with
`U(-½μ², μt√2) ∼ g(μ) e^{-μ²ξ(t)} (t²-1)^{-1/4} ∑ A_s(t)/μ^{2s}` as `μ → ∞`, uniformly for
`t ≥ 1+δ`; moreover `g(μ)/h(μ) · ∑_{s<N} c_s μ^{-2s} = 1 + O(μ^{-2N})`, where `h` is DLMF 12.10.15
and `c_s = lim_{t→∞} A_s(t)` is the coefficient of `t^{3s}` in `u_s`. Identifying
`(∑ c_s u^{-s})^{-1}` with `1 + ½∑ γ_s (u/2)^{-s}` would give DLMF 12.10.14. Proof: the
Liouville–Green expansion with error bounds (Olver, Ch. 10, Thm. 3.1) for
`w'' = μ⁴(t²-1)w`, identified with `U` as the recessive solution at `+∞` via DLMF 12.9.1. -/
@[dlmf 12.10.E3]
theorem pcf_negative_parameter_uniform_U :
    ∃ g : ℝ → ℂ, (∀ N : ℕ, (fun μ : ℝ => g μ / pcfH μ *
        (∑ s ∈ Finset.range N, (CylinderLiouvilleGreen.limitCoeff s : ℂ) /
            (μ:ℂ)^(2*s)) - 1) =O[atTop]
        (fun μ : ℝ => (μ:ℂ)^(-(2*N:ℤ)))) ∧
      ∀ δ : ℝ, 0 < δ → HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderU (-μ^2/2)
            (μ*t*Real.sqrt 2)/(g μ*exp (-μ^2*pcfXi t)/(t^2-1:ℂ)^(1/4:ℂ)))
        (fun s t => pcfOlverA s t) (Ici (1+δ)) := by
  obtain ⟨Φ, hΦ⟩ := CylinderLiouvilleGreen.exists_asymptotic CylinderLiouvilleGreen.limitCoeff
  -- `Φ(μ²)` stays near `1`
  have hΦ1 : ∃ μ₁ : ℝ, 1 ≤ μ₁ ∧ ∀ μ, μ₁ ≤ μ → 1/2 ≤ Φ (μ^2) ∧ Φ (μ^2) ≤ 2 := by
    obtain ⟨B, μ₁, hB, hμ₁, hb⟩ := CylinderLiouvilleGreen.borel_bound hΦ 1
    refine ⟨max μ₁ (2*B+1), le_trans hμ₁ (le_max_left _ _), fun μ hμ => ?_⟩
    have hμ1 : μ₁ ≤ μ := (le_max_left _ _).trans hμ
    have h := hb μ hμ1
    have hS : CylinderLiouvilleGreen.limitCoeffSum 1 (μ^2) = 1 := by
        simp [CylinderLiouvilleGreen.limitCoeffSum, CylinderLiouvilleGreen.limitCoeff_zero]
    rw [hS, pow_one] at h
    have hμB : 2*B+1 ≤ μ := (le_max_right _ _).trans hμ
    have hμ2 : 2*B ≤ μ^2 := by nlinarith
    have : B / μ^2 ≤ 1/2 := by rw [div_le_iff₀ (by nlinarith)]; linarith
    have := abs_le.1 (h.trans this)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨μ₁, hμ₁, hΦb⟩ := hΦ1
  refine ⟨fun μ => pcfH μ / (Φ (μ^2) : ℂ), fun N => ?_, fun δ hδ => ?_⟩
  · -- the normalizer
    obtain ⟨B, μ₂, hB, hμ₂, hb⟩ := CylinderLiouvilleGreen.borel_bound hΦ N
    refine IsBigO.of_bound (2*B) ?_
    filter_upwards [eventually_ge_atTop (max μ₁ μ₂)] with μ hμ
    have hμ0 : 0 < μ := by linarith [le_max_left μ₁ μ₂]
    obtain ⟨hΦl, -⟩ := hΦb μ ((le_max_left _ _).trans hμ)
    have hh0 : pcfH μ ≠ 0 := by rw [CylinderLiouvilleGreen.pcfH_eq hμ0];
                                exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
    have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
    rw [CylinderLiouvilleGreen.sum_limitCoeff_eq,
        CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0]
    have heq : pcfH μ / (Φ (μ^2) : ℂ) / pcfH μ *
        (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) - 1 =
        (((CylinderLiouvilleGreen.limitCoeffSum N (μ^2) - Φ (μ^2)) / Φ (μ^2) : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (show (0:ℝ) < Φ (μ^2) by linarith),
      abs_sub_comm]
    have := hb μ ((le_max_right _ _).trans hμ)
    rw [div_le_iff₀ (by linarith)]
    calc |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| ≤ B / (μ^2)^N := this
      _ = 2*B * ((μ^2)^N)⁻¹ * (1/2) := by ring
      _ ≤ 2*B * ((μ^2)^N)⁻¹ * Φ (μ^2) := by gcongr
  · -- the expansion
    have key : ∀ N : ℕ, 1 ≤ N →
        (fun p : ℝ × ℝ => parabolicCylinderU (-p.1^2/2) (p.1*p.2*Real.sqrt 2) /
        (pcfH p.1 / (Φ (p.1^2) : ℂ) * exp (-p.1^2*pcfXi p.2) / (p.2^2-1:ℂ)^(1/4:ℂ)) -
        ∑ s ∈ Finset.range N, pcfOlverA s p.2 / (p.1:ℂ)^(2*s)) =O[pcfUniformFilter (Ici (1+δ))]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ))) := by
      intro N hN
      obtain ⟨C, μ₀, hμ₀, hC, hcore⟩ := CylinderLiouvilleGreen.core hδ hN
      obtain ⟨B, μ₂, hB, hμ₂, hb⟩ := CylinderLiouvilleGreen.borel_bound hΦ N
      refine IsBigO.of_bound (4*C + 3*B)
          (CylinderLiouvilleGreen.eventually_uniform (max μ₀ (max μ₁ μ₂))
        fun μ hμ t ht => ?_)
      have hμ0 : 0 < μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
      have ht1 : 1 < t := by have : 1 + δ ≤ t := ht; linarith
      obtain ⟨hS, hct⟩ := hcore μ ((le_max_left _ _).trans hμ)
      obtain ⟨hX, hser⟩ := hct t ht
      obtain ⟨hΦl, hΦu⟩ := hΦb μ ((le_max_left _ _).trans ((le_max_right _ _).trans hμ))
      have hbo := hb μ ((le_max_right _ _).trans ((le_max_right _ _).trans hμ))
      have hh0 : pcfH μ ≠ 0 := by rw [CylinderLiouvilleGreen.pcfH_eq hμ0];
                                  exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
      have hSpos : 1/2 ≤ CylinderLiouvilleGreen.limitCoeffSum N (μ^2) := by
          linarith [(abs_le.1 hS).1]
      have hS0 : (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) ≠ 0 := by
          exact_mod_cast (by linarith : (0:ℝ) < _).ne'
      have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
      have hAe : ((CylinderLiouvilleGreen.amplitude t *
          Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (CylinderLiouvilleGreen.amplitude_pos ht1) (Real.exp_pos _)).ne'
      simp only
      rw [CylinderLiouvilleGreen.denominator_eq ht1, CylinderLiouvilleGreen.sum_olverA_eq N μ ht1,
          CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0]
      set X := parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) *
          (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) /
        (pcfH μ * ((CylinderLiouvilleGreen.amplitude t *
            Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ)) with hXdef
      have hF : parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) / (pcfH μ / (Φ (μ^2) : ℂ) *
          ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ)) -
              (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ) =
          (Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) *
              (X - CylinderLiouvilleGreen.coeffSum N (μ^2) t) +
          (((Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)) /
              CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℝ) : ℂ) *
              (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ) := by
        rw [hXdef]; push_cast; field_simp; ring
      rw [hF]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div,
            abs_of_pos (by linarith : (0:ℝ) < CylinderLiouvilleGreen.limitCoeffSum N (μ^2))]
      have hn1 : ‖(Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ)‖ ≤ 4 := by
        rw [show (Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) =
            ((Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (by linarith : (0:ℝ) < Φ (μ^2)), abs_of_pos (by linarith : (0:ℝ) < _),
          div_le_iff₀ (by linarith)]
        linarith
      have hp : 0 < (μ^2)^N := by positivity
      have h2 : |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| /
          CylinderLiouvilleGreen.limitCoeffSum N (μ^2)
          * |CylinderLiouvilleGreen.coeffSum N (μ^2) t| ≤
          3*B / (μ^2)^N := by
        calc |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| /
               CylinderLiouvilleGreen.limitCoeffSum N (μ^2)
               * |CylinderLiouvilleGreen.coeffSum N (μ^2) t|
            ≤ (B / (μ^2)^N) / (1/2) * (3/2) := by
              gcongr
          _ = 3*B / (μ^2)^N := by ring
      calc ‖(Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ)‖ * ‖X -
             (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ)‖ +
            |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| /
                CylinderLiouvilleGreen.limitCoeffSum N (μ^2)
                * |CylinderLiouvilleGreen.coeffSum N (μ^2) t|
          ≤ 4 * (C / (μ^2)^N) + 3*B / (μ^2)^N := by
            gcongr
      _ = (4*C + 3*B) * ((μ^2)^N)⁻¹ := by ring
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- `N = 0` follows from `N = 1`
      have h1 := key 1 le_rfl
      have hb : (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(1:ℕ):ℤ))) =O[pcfUniformFilter (Ici (1+δ))]
          (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(0:ℕ):ℤ))) := by
        refine IsBigO.of_bound 1 (CylinderLiouvilleGreen.eventually_uniform 1 fun μ hμ t _ => ?_)
        rw [CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul (by linarith),
            CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul (by linarith)]
        simp only [pow_zero, inv_one, one_mul, pow_one]
        exact inv_le_one_of_one_le₀ (by nlinarith)
      have hc : (fun _ : ℝ × ℝ => (1:ℂ)) =O[pcfUniformFilter (Ici (1+δ))]
          (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(0:ℕ):ℤ))) :=
        IsBigO.of_bound 1 (Eventually.of_forall fun p => by simp)
      refine ((h1.trans hb).add hc).congr_left fun p => ?_
      simp [pcfOlverA, pcfOlverU, pcfOlverPair]
    · exact key N hN

end DLMF.Confluent
