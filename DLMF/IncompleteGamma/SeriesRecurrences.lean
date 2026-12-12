/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.LogExpIntegrals
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.SphericalSeriesTools
import DLMF.IncompleteGamma.SpecialValues
import DLMF.IncompleteGamma.LaguerreSeries
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Bessel.NeumannSeries
import DLMF.Confluent.IncompleteGamma
import DLMF.Confluent.Continuation
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Regularized
import DLMF.ExpIntegrals.Basic.Properties
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Topology.Algebra.Polynomial
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMF.IncompleteGamma.IncrementSeries

/-!
# Series, recurrences and derivatives, DLMF §§8.7–8.8

Series expansions of the incomplete Gamma functions (DLMF §8.7), their recurrence relations
and derivatives (DLMF §8.8), and the upper function on the logarithmic plane at nonpositive
integral parameters. The alternating and increment series DLMF 8.7.1–8.7.3 live in
`DLMF.IncompleteGamma.IncrementSeries`.

## Main results

* `lowerIncompleteGamma_besselI_series`, `tricomiIncompleteGamma_sphericalI_series`,
  `upperIncompleteGamma_laguerre_series`: the Bessel, spherical Bessel and Laguerre series
  DLMF 8.7.4–8.7.6.
* `incompleteGamma_threeTerm`: the three-term recurrence DLMF 8.8.3.
* `lowerIncompleteGamma_shift_up`, `lowerIncompleteGamma_shift_down`,
  `upperIncompleteGamma_shift_up`, `upperIncompleteGamma_shift_down`: the shift formulas DLMF
  8.8.7–8.8.10.
* `tricomiIncompleteGamma_deriv_parameter_zero`: the parameter derivative DLMF 8.8.14.
* `lowerIncompleteGamma_iteratedDeriv_scaled_power`,
  `upperIncompleteGamma_iteratedDeriv_scaled_power`,
  `lowerIncompleteGamma_iteratedDeriv_scaled_exp`, `tricomiIncompleteGamma_iteratedDeriv_scaled`,
  `upperIncompleteGamma_iteratedDeriv_scaled_exp`: the derivative formulas DLMF 8.8.15–8.8.19.
* `upperIncompleteGammaOnLog_zero`, `upperIncompleteGammaOnLog_neg_nat_monodromy`,
  `upperIncompleteGammaOnLog_eq_upperIncompleteGamma`, `hasDerivAt_upperIncompleteGammaOnLog`: the
  upper function on the logarithmic plane.

## Implementation notes

In DLMF 8.7.2 the whole segment from `x` to `x + y` must lie in the cut plane; with only
`x + y` in the cut plane the identity fails. The series DLMF 8.7.5 is proved for every `a`,
including the poles of `Γ(a)`, by continuity in `a`.
-/

public noncomputable section
open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- DLMF 8.7.5 for every `a`: the generic case by the Euler operator, the poles of `Γ(a)`
by continuity in `a`. -/
theorem IncompleteGammaSphericalSeries.hasSum_series (a z : ℂ) :
    HasSum (fun n : ℕ =>
        exp (-z/2)*pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1)*Bessel.sphericalI n (z/2))
        (tricomiIncompleteGamma a z) := by
  have hgen : ∀ a : ℂ, (∀ n : ℕ, a ≠ -n) →
      HasSum (fun n : ℕ =>
          exp (-z/2)*pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1)*Bessel.sphericalI n (z/2))
      (tricomiIncompleteGamma a z) := by
    intro a ha
    have h := IncompleteGammaSphericalSeries.hasSum_generic ha (z/2)
    rw [show 2*(z/2) = z by ring] at h
    refine h.congr_fun fun n => ?_
    rw [neg_div]; ring
  by_cases ha : ∀ n : ℕ, a ≠ -n
  · exact hgen a ha
  simp only [not_forall, not_not] at ha
  obtain ⟨m, rfl⟩ := ha
  set a₀ : ℂ := -(m:ℂ) with ha₀
  set s := Metric.closedBall a₀ (1/2) with hs
  set T : ℂ → ℕ → ℂ := fun a n =>
      exp (-z/2)*pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1)*Bessel.sphericalI n (z/2)
    with hT
  obtain ⟨K, hK⟩ := IncompleteGammaSphericalSeries.coeff_bound a₀
  have hr6 : ∀ᶠ k in atTop, ‖((2:ℂ)^(k+1)*(2*((k+1:ℕ):ℂ)+1))‖ ≤ 6 * ‖((2:ℂ)^k*(2*(k:ℂ)+1))‖ := by
    refine Eventually.of_forall fun k => ?_
    rw [show ((2:ℂ)^(k+1)*(2*((k+1:ℕ):ℂ)+1)) = (((2:ℝ)^(k+1)*(2*k+3) : ℝ) : ℂ) by push_cast; ring,
      show ((2:ℂ)^k*(2*(k:ℂ)+1)) = (((2:ℝ)^k*(2*k+1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), pow_succ]
    nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k, (k.cast_nonneg : (0:ℝ) ≤ k)]
  obtain ⟨u, hu, hle⟩ :=
      Bessel.SphericalSeries.bound_coeff_mul_sphericalI (fun k => (2:ℂ)^k*(2*(k:ℂ)+1)) hr6 0
    (‖z/2‖+1)
  have hbound : ∀ n, ∀ a ∈ s, ‖T a n‖ ≤ ‖exp (-z/2)‖ * K * u n := by
    intro n a ha
    have h1 := hK n a ha
    have h2 : ‖(2:ℂ)^n*(2*(n:ℂ)+1) * Bessel.sphericalI n (z/2)‖ ≤ u n := by
      simpa using hle n (z/2) (by linarith)
    have hK0 : 0 ≤ K := by
      have := (norm_nonneg _).trans (hK 0 a ha); simpa using this
    simp only [hT]
    rw [show exp (-z/2)*pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1)*Bessel.sphericalI n (z/2) =
      exp (-z/2) * (pochhammer (1-a) n/Gamma (n+a+1)) * ((2*n+1)*Bessel.sphericalI n (z/2)) by ring,
      norm_mul, norm_mul]
    have h3 : ‖((2:ℂ)*n+1)*Bessel.sphericalI n (z/2)‖ * 2^n ≤ u n := by
      have h22 : ‖(2:ℂ)‖ = 2 := by simp
      rw [norm_mul, norm_mul, norm_pow, h22] at h2
      rw [norm_mul]; linarith
    calc ‖exp (-z/2)‖ * ‖pochhammer (1-a) n/Gamma (n+a+1)‖ * ‖((2:ℂ)*n+1)*Bessel.sphericalI n (z/2)‖
        ≤ ‖exp (-z/2)‖ * (K * 2^n) * ‖((2:ℂ)*n+1)*Bessel.sphericalI n (z/2)‖ := by gcongr
      _ = ‖exp (-z/2)‖ * K * (‖((2:ℂ)*n+1)*Bessel.sphericalI n (z/2)‖ * 2^n) := by ring
      _ ≤ ‖exp (-z/2)‖ * K * u n := by gcongr
  have hsum : Summable fun n => ‖exp (-z/2)‖ * K * u n := hu.mul_left _
  have hTc : ∀ n, ContinuousOn (fun a => T a n) s := by
    intro n
    have hp : Continuous fun a : ℂ => pochhammer (1-a) n :=
      (ascPochhammer ℂ n).continuous.comp (continuous_const.sub continuous_id)
    have hg : Continuous fun a : ℂ => (Gamma (n+a+1))⁻¹ :=
      differentiable_one_div_Gamma.continuous.comp (by fun_prop)
    simp only [hT, div_eq_mul_inv]
    exact ((((continuous_const.mul hp).mul hg).mul continuous_const).mul
      continuous_const).continuousOn
  have hΦ : ContinuousOn (fun a => ∑' n, T a n) s := continuousOn_tsum hTc hsum hbound
  have hmem : s ∈ 𝓝 a₀ := Metric.closedBall_mem_nhds a₀ (by norm_num)
  have hΦa : ContinuousAt (fun a => ∑' n, T a n) a₀ := hΦ.continuousAt hmem
  have hSa : ContinuousAt (fun a => tricomiIncompleteGamma a z) a₀ :=
    (differentiable_tricomiIncompleteGamma_uncurry.continuous.comp
        (by fun_prop : Continuous fun a : ℂ => (a, z))).continuousAt
  have heq : ∀ᶠ a in 𝓝[≠] a₀, ∑' n, T a n = tricomiIncompleteGamma a z := by
    have hb : Metric.ball a₀ (1/2) ∈ 𝓝 a₀ := Metric.ball_mem_nhds a₀ (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with a hne hball
    refine (hgen a fun k hk => hne ?_).tsum_eq
    rw [Metric.mem_ball, dist_eq_norm, hk, ha₀] at hball
    have hkm : k = m := by
      by_contra hkm
      have : (1:ℝ) ≤ ‖(-(k:ℂ)) - -(m:ℂ)‖ := by
        rw [show (-(k:ℂ)) - -(m:ℂ) = (((m:ℤ) - k : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]
        have : ((m:ℤ) - k) ≠ 0 := by omega
        exact_mod_cast Int.one_le_abs this
      linarith
    rw [hk, hkm, Set.mem_singleton_iff]
  have hlim1 := hΦa.tendsto.mono_left (nhdsWithin_le_nhds (s := {a₀}ᶜ))
  have hlim2 := (hSa.tendsto.mono_left (nhdsWithin_le_nhds (s := {a₀}ᶜ))).congr'
      (heq.mono fun a h => h.symm)
  have hval : ∑' n, T a₀ n = tricomiIncompleteGamma a₀ z := tendsto_nhds_unique hlim1 hlim2
  have hsT : Summable (fun n => T a₀ n) :=
    Summable.of_norm_bounded hsum (fun n => hbound n a₀ (Metric.mem_closedBall_self (by norm_num)))
  rw [← hval]
  exact hsT.hasSum

/-- The series with terms
`(fun n : ℕ => Gamma a*(x : ℂ)^(a/2)*exp (-x : ℂ)*Elementary.expPartialSum n (-1)*(x : ℂ)^((n :
ℂ)/2)*DLMF.Bessel.besselI (n+a) (2*Real.sqrt x))` converges to `(lowerIncompleteGamma a x)`. -/
@[dlmf 8.7.E4]
theorem lowerIncompleteGamma_besselI_series {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
        Gamma a*(x : ℂ)^(a/2)*exp (-x : ℂ)*Elementary.expPartialSum n
        (-1)*(x : ℂ)^((n : ℂ)/2)*DLMF.Bessel.besselI (n+a) (2*Real.sqrt x))
        (lowerIncompleteGamma a x) := by
  set r : ℂ := ((Real.sqrt x : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by simp only [hr]; exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have hz : (2*r) ≠ 0 := mul_ne_zero two_ne_zero hr0
  have hz2 : 2*r/2 = r := by field_simp
  have hnr : ‖r‖ = Real.sqrt x := by
    simp only [hr, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  have hr2 : ∀ k : ℕ, r^(2*k) = (x:ℂ)^k := by
    intro k; rw [pow_mul]; simp only [hr]; rw [← ofReal_pow, Real.sq_sqrt hx.le]
  -- summability of the Neumann coefficients
  set C : ℝ := ∑' i : ℕ, (1:ℝ)^i/(i)! with hC
  have he : ∀ k : ℕ, ‖Elementary.expPartialSum k (-1)‖ ≤ C := by
    intro k
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.range (k+1), ‖(-1:ℂ)^i/(i.factorial : ℂ)‖ = (1:ℝ)^i/(i)! := by
      intro i _; simp
    rw [Finset.sum_congr rfl this]
    exact Summable.sum_le_tsum _ (fun i _ => by positivity) (Real.summable_pow_div_factorial 1)
  have hsum : Summable fun k : ℕ => ‖Elementary.expPartialSum k (-1)‖ * ‖2*r/2‖^(2*k) *
      (2^k/(k)!) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial (2*x)).mul_left C)
    rw [hz2, hnr, pow_mul, Real.sq_sqrt hx.le, mul_pow]
    have := he k
    calc ‖Elementary.expPartialSum k (-1)‖ * x^k * (2^k/(k)!) ≤ C * x^k * (2^k/(k)!) := by gcongr
      _ = C * (2^k*x^k/(k)!) := by ring
  have hN := DLMF.Bessel.hasSum_besselI_neumann hz a (fun k => Elementary.expPartialSum k (-1))
    (fun k => k) (fun k => k) (fun k => by ring) hsum
  rw [hz2] at hN
  have hcoef : ∀ j : ℕ,
      DLMF.Bessel.neumannCoeff a 1 (fun k => Elementary.expPartialSum k (-1)) (fun k => k) j
      = 1/Gamma (a+j+1) := by
    intro j
    simp only [DLMF.Bessel.neumannCoeff, one_pow, mul_one, DLMF.Bessel.regularizedHGFunCoeff_empty]
    have : ∀ p ∈ Finset.antidiagonal j, Elementary.expPartialSum p.1 (-1) *
        (1/((p.2)! * Gamma (a + p.1 + 1 + p.2)))
        = (1/Gamma (a+j+1)) * (Elementary.expPartialSum p.1 (-1)/((p.2)! : ℂ)) := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      rw [show a + (p.1:ℂ) + 1 + p.2 = a + j + 1 by rw [← hp]; push_cast; ring]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, serRec_sum_antidiagonal_expPartialSum, mul_one]
  have hS := tricomiIncompleteGamma_eq_tsum a x
  have hlow : lowerIncompleteGamma a x = Gamma a * (x:ℂ)^a * tricomiIncompleteGamma a x := by
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [tricomiIncompleteGamma_eq ha hx0]
    have hΓ := Gamma_ne_zero ha
    have : (x:ℂ)^a * (x:ℂ)^(-a) = 1 := by
      rw [cpow_neg, mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hx0))]
    field_simp
    linear_combination (-lowerIncompleteGamma a x) * this
  have hval : lowerIncompleteGamma a x = Gamma a*(x : ℂ)^(a/2)*exp (-x : ℂ) *
      (r^a * ∑' j, DLMF.Bessel.neumannCoeff a 1 (fun k => Elementary.expPartialSum k (-1))
          (fun k => k) j * r^(2*j)) := by
    rw [hlow, hS]
    simp only [hcoef, hr2]
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have : r^a * (x:ℂ)^(a/2) = (x:ℂ)^a := by
      rw [hr, serRec_sqrt_cpow hx, ← cpow_add _ _ hx0]; ring_nf
    rw [show Gamma a*(x : ℂ)^(a/2)*exp (-x : ℂ) * (r^a * ∑' j : ℕ, 1/Gamma (a+j+1) * (x:ℂ)^j) =
      Gamma a * (r^a * (x:ℂ)^(a/2)) * (exp (-x : ℂ) * ∑' j : ℕ, 1/Gamma (a+j+1) * (x:ℂ)^j) by ring,
      this]
    congr 2
    exact tsum_congr fun j => by ring
  rw [hval]
  refine (hN.mul_left _).congr_fun fun n => ?_
  have hxn : (x : ℂ)^((n : ℂ)/2) = r^n := by
    rw [hr, ← cpow_natCast, serRec_sqrt_cpow hx]
  rw [hxn, show ((n:ℂ) + a) = a + (n:ℕ) by ring]
  ring

/-- The series with terms
`(fun n : ℕ => exp (-z/2)*pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1)*Bessel.sphericalI n (z/2))`
converges to `(tricomiIncompleteGamma a z)`. -/
@[dlmf 8.7.E5]
theorem tricomiIncompleteGamma_sphericalI_series (a z : ℂ) :
    HasSum (fun n : ℕ =>
        exp (-z/2)*pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1)*Bessel.sphericalI n (z/2))
        (tricomiIncompleteGamma a z) := by
  exact IncompleteGammaSphericalSeries.hasSum_series a z

/-- The Laguerre expansion of the upper incomplete Gamma function, DLMF 8.7.6, for
`Re a < 1/2` and positive real `x`. The Laguerre polynomials use their polynomial
continuation in the parameter, including negative integers. -/
@[dlmf 8.7.E6]
theorem upperIncompleteGamma_laguerre_series {a : ℂ} (ha : a.re < 1/2) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
        (x : ℂ)^a*exp (-x : ℂ)*DLMF.OrthogonalPolynomials.laguerreExtended a n x/(n+1))
        (upperIncompleteGamma a x) := by
  exact IncompleteGammaLaguerre.hasSum_laguerre_of_summable a hx
    (IncompleteGammaLaguerre.summable_laguerre_div_succ ha hx)

/-- Formula under the stated hypotheses:
`∀ f ∈ ({lowerIncompleteGamma,upperIncompleteGamma} : Set (ℂ → ℂ → ℂ)), f (a+2) z-(a+1+z)*f (a+1)
z+a*z*f a z=0`. -/
@[dlmf 8.8.E3]
theorem incompleteGamma_threeTerm {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    ∀ f ∈ ({lowerIncompleteGamma, upperIncompleteGamma} : Set (ℂ → ℂ → ℂ)),
        f (a+2) z-(a+1+z)*f (a+1) z+a*z*f a z=0 := by
  intro f hf
  rcases hf with rfl | rfl
  · have h0 := lowerIncompleteGamma_add_one ha hz
    have h1 := lowerIncompleteGamma_add_one (add_one_ne_neg_nat ha) hz
    rw [show a+1+1=a+2 by ring, cpow_add _ _ hz, cpow_one] at h1
    linear_combination h1 - z*h0
  · have h0 := upperIncompleteGamma_add_one a hz
    have h1 := upperIncompleteGamma_add_one (a+1) hz
    rw [show a+1+1=a+2 by ring, cpow_add _ _ hz, cpow_one] at h1
    linear_combination h1 - z*h0

/-- Formula under the stated hypotheses:
`lowerIncompleteGamma (a+n) z=pochhammer a n*lowerIncompleteGamma a z - z^a*exp (-z)*(∑ k ∈
Finset.range n, Gamma (a+n)/Gamma (a+k+1)*z^k)`. -/
@[dlmf 8.8.E7]
theorem lowerIncompleteGamma_shift_up (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) {z : ℂ} (hz : z ≠ 0) :
    lowerIncompleteGamma (a+n) z=pochhammer a n*lowerIncompleteGamma a z -
        z^a*exp (-z)*(∑ k ∈ Finset.range n, Gamma (a+n)/Gamma (a+k+1)*z^k) := by
  have han := not_neg_nat_add_nat ha n
  have hGa := Gamma_ne_zero ha
  have hGan := Gamma_ne_zero han
  have hs := regularizedGamma_shift_up n a hz
  rw [regularizedGamma_eq han, regularizedGamma_eq ha] at hs
  have hg := Gamma_add_nat_div_Gamma_eq (n := n) a ha
  rw [← pochhammer] at hg
  rw [← hg]
  have hsum : ∑ k ∈ Finset.range n, Gamma (a+n)/Gamma (a+k+1)*z^k =
      Gamma (a+n)*∑ k ∈ Finset.range n, z^k/Gamma (a+k+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hsum]
  calc
    lowerIncompleteGamma (a+n) z = Gamma (a+n)*(lowerIncompleteGamma a z/Gamma a-
        z^a*exp (-z)*∑ k ∈ Finset.range n, z^k/Gamma (a+k+1)) := by
      rw [← hs]
      field_simp
    _ = _ := by ring

/-- Reversing the finite upward-shift correction gives the downward-shift indexing. -/
theorem incompleteGamma_shift_sum_reverse (n : ℕ) (a : ℂ) {z : ℂ} (hz : z≠0) :
    z^(a-n)*(∑ k ∈ Finset.range n, Gamma a/Gamma (a-n+k+1)*z^k)=
      z^(a-1)*(∑ k ∈ Finset.range n, Gamma a/Gamma (a-k)*z^(-(k:ℤ))) := by
  rw [Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun k => z^(a-n)*(Gamma a/Gamma (a-n+k+1)*z^k)) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k<n := Finset.mem_range.mp hk
  have hcast : ((n-1-k:ℕ):ℂ)=(n:ℂ)-1-k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  rw [show a-n+(n-1-k:ℕ)+1=a-k by rw [hcast]; ring]
  have he : z^(a-n)*z^(n-1-k)=z^(a-1)*z^(-(k:ℤ)) := by
    rw [← cpow_natCast, ← cpow_intCast, ← cpow_add _ _ hz, ← cpow_add _ _ hz, hcast]
    congr 1
    push_cast
    ring
  linear_combination (Gamma a/Gamma (a-k))*he

/-- Formula under the stated hypotheses:
`lowerIncompleteGamma a z=Gamma a/Gamma (a-n)*lowerIncompleteGamma (a-n) z - z^(a-1)*exp (-z)*(∑ k ∈
Finset.range n, Gamma a/Gamma (a-k)*z^(-(k : ℤ)))`. -/
@[dlmf 8.8.E8]
theorem lowerIncompleteGamma_shift_down (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a-n ≠ -k)
    {z : ℂ} (hz : z ≠ 0) :
    lowerIncompleteGamma a z=Gamma a/Gamma (a-n)*lowerIncompleteGamma (a-n) z -
        z^(a-1)*exp (-z)*(∑ k ∈ Finset.range n, Gamma a/Gamma (a-k)*z^(-(k : ℤ))) := by
  have hs := lowerIncompleteGamma_shift_up n ha hz
  have hg := Gamma_add_nat_div_Gamma_eq (n:=n) (a-n) ha
  rw [show a-(n:ℂ)+n=a by ring] at hs hg
  rw [← pochhammer] at hg
  rw [← hg] at hs
  have he := incompleteGamma_shift_sum_reverse n a hz
  linear_combination hs-exp (-z)*he

/-- Formula under the stated hypotheses:
`upperIncompleteGamma (a+n) z=pochhammer a n*upperIncompleteGamma a z + z^a*exp (-z)*(∑ k ∈
Finset.range n, Gamma (a+n)/Gamma (a+k+1)*z^k)`. -/
@[dlmf 8.8.E9]
theorem upperIncompleteGamma_shift_up (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) {z : ℂ} (hz : z ≠ 0) :
    upperIncompleteGamma (a+n) z=pochhammer a n*upperIncompleteGamma a z +
        z^a*exp (-z)*(∑ k ∈ Finset.range n, Gamma (a+n)/Gamma (a+k+1)*z^k) := by
  have h0 := lowerIncompleteGamma_add_upperIncompleteGamma ha hz
  have hn := lowerIncompleteGamma_add_upperIncompleteGamma (not_neg_nat_add_nat ha n) hz
  have hs := lowerIncompleteGamma_shift_up n ha hz
  have hg := Gamma_add_nat_div_Gamma_eq (n := n) a ha
  rw [← pochhammer, div_eq_iff (Gamma_ne_zero ha)] at hg
  linear_combination hn-hs-pochhammer a n*h0+hg

/-- Formula under the stated hypotheses:
`upperIncompleteGamma a z=Gamma a/Gamma (a-n)*upperIncompleteGamma (a-n) z + z^(a-1)*exp (-z)*(∑ k ∈
Finset.range n, Gamma a/Gamma (a-k)*z^(-(k : ℤ)))`. -/
@[dlmf 8.8.E10]
theorem upperIncompleteGamma_shift_down (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a-n ≠ -k)
    {z : ℂ} (hz : z ≠ 0) :
    upperIncompleteGamma a z=Gamma a/Gamma (a-n)*upperIncompleteGamma (a-n) z +
        z^(a-1)*exp (-z)*(∑ k ∈ Finset.range n, Gamma a/Gamma (a-k)*z^(-(k : ℤ))) := by
  have hs := upperIncompleteGamma_shift_up n ha hz
  have hg := Gamma_add_nat_div_Gamma_eq (n:=n) (a-n) ha
  rw [show a-(n:ℂ)+n=a by ring] at hs hg
  rw [← pochhammer] at hg
  rw [← hg] at hs
  have he := incompleteGamma_shift_sum_reverse n a hz
  linear_combination hs+exp (-z)*he

/-- Identity under the stated parameter and domain assumptions:
`deriv (fun a => tricomiIncompleteGamma a z) 0 = -expIntegralE 1 z-log z`. -/
@[dlmf 8.8.E14]
theorem tricomiIncompleteGamma_deriv_parameter_zero {z : ℂ} (hz : z ≠ 0) :
    deriv (fun a => tricomiIncompleteGamma a z) 0 = -expIntegralE 1 z-log z := by
  have he : (fun a : ℂ => tricomiIncompleteGamma a z)=
      (fun a => regularizedHGFun {a} {a+1} (-z)) := by
    funext a
    rw [regularizedConfluent_kummer_transform a (a+1) (-z)]
    simp only [show a+1-a=1 by ring, neg_neg, tricomiIncompleteGamma]
  rw [he, (hasDerivAt_regularizedConfluent_Ein z).deriv, expIntegralE_one_eq_expIntegralEin_sub_log
      hz]
  ring

/-- Identity under the stated parameter and domain assumptions: `iteratedDeriv n (fun t =>
t^(-a)*lowerIncompleteGamma a t) z=(-1 : ℂ)^n*z^(-a-n)*lowerIncompleteGamma (a+n) z`. -/
@[dlmf 8.8.E15]
theorem lowerIncompleteGamma_iteratedDeriv_scaled_power (n : ℕ) {a : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun t => t^(-a)*lowerIncompleteGamma a t)
        z=(-1 : ℂ)^n*z^(-a-n)*lowerIncompleteGamma (a+n) z := by
  have hz0 := slitPlane_ne_zero hz
  have ha0 : a≠0 := by simpa using ha 0
  have ha1 := add_one_ne_neg_nat ha
  have han0 : a+(n:ℂ)≠0 := by intro h; exact ha n (by linear_combination h)
  have he : (fun t => t^(-a)*lowerIncompleteGamma a t)=ᶠ[𝓝 z]
      (fun t => (1/a)*kummerM a (a+1) (-t)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
    rw [lowerIncompleteGamma]
    have hp : t^(-a)*t^a=1 := by rw [← cpow_add _ _ (slitPlane_ne_zero ht)]; simp
    linear_combination kummerM a (a+1) (-t)/a*hp
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_neg, iteratedDeriv_kummerM n ha1, lowerIncompleteGamma]
  simp only [smul_eq_mul]
  rw [show a+1+(n:ℂ)=a+n+1 by ring]
  have hp : z^(-a-n)*z^(a+n)=1 := by rw [← cpow_add _ _ hz0]; ring_nf; simp
  have hpoch : a*pochhammer (a+1) n=(a+n)*pochhammer a n := by
    rw [← pochhammer_succ_left, pochhammer_succ]
    ring
  have hpc := pochhammer_ne_zero_of_not_neg_nat ha1 n
  rw [show (-1:ℂ)^n*z^(-a-n)*(z^(a+n)/(a+n)*kummerM (a+n) (a+n+1) (-z))=
      (-1:ℂ)^n/(a+n)*kummerM (a+n) (a+n+1) (-z) by
    linear_combination (-1:ℂ)^n/(a+n)*kummerM (a+n) (a+n+1) (-z)*hp]
  field_simp [ha0,han0,hpc]
  linear_combination -kummerM (a+n) (a+n+1) (-z)*hpoch

/-- Identity under the stated parameter and domain assumptions: `iteratedDeriv n (fun t =>
t^(-a)*upperIncompleteGamma a t) z=(-1 : ℂ)^n*z^(-a-n)*upperIncompleteGamma (a+n) z`. -/
@[dlmf 8.8.E16]
theorem upperIncompleteGamma_iteratedDeriv_scaled_power (n : ℕ) {a : ℂ} {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun t => t^(-a)*upperIncompleteGamma a t)
        z=(-1 : ℂ)^n*z^(-a-n)*upperIncompleteGamma (a+n) z := by
  have he : (fun t => t^(-a)*upperIncompleteGamma a t)=ᶠ[𝓝 z]
      (fun t => exp (-t)*kummerU 1 (1+a) t) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
    have ht0 := slitPlane_ne_zero ht
    rw [upperIncompleteGamma_eq_cpow_mul_kummerU _ ht0, add_comm a 1]
    have hp : t^(-a)*t^a=1 := by rw [← cpow_add _ _ ht0]; simp
    linear_combination exp (-t)*kummerU 1 (1+a) t*hp
  rw [he.iteratedDeriv_eq n, iteratedDeriv_exp_neg_kummerU _ _ _ hz,
    upperIncompleteGamma_eq_cpow_mul_kummerU _ (slitPlane_ne_zero hz)]
  have hp : z^(-a-n)*z^(a+n)=1 := by rw [← cpow_add _ _ (slitPlane_ne_zero hz)]; ring_nf; simp
  rw [show a+(n:ℂ)+1=1+a+n by ring]
  linear_combination -(-1:ℂ)^n*exp (-z)*kummerU 1 (1+a+n) z*hp

/-- Exponentially weighted upper-Gamma differentiation holds at every parameter. -/
theorem hasDerivAt_exp_mul_upperIncompleteGamma (a : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    HasDerivAt (fun t => exp t*upperIncompleteGamma a t)
      ((a-1)*exp z*upperIncompleteGamma (a-1) z) z := by
  have hd := (Complex.hasDerivAt_exp z).mul (hasDerivAt_upperIncompleteGamma_complex a hz)
  refine hd.congr_deriv ?_
  have hr := upperIncompleteGamma_add_one (a-1) (slitPlane_ne_zero hz)
  rw [sub_add_cancel] at hr
  have he : exp z*exp (-z)=1 := by rw [← Complex.exp_add]; simp
  linear_combination exp z*hr

/-- Exponentially weighted lower-Gamma differentiation away from the shifted poles. -/
theorem hasDerivAt_exp_mul_lowerIncompleteGamma (a : ℂ)
    (ha : ∀ k : ℕ, a-1≠-k) {z : ℂ} (hz : z∈slitPlane) :
    HasDerivAt (fun t => exp t*lowerIncompleteGamma a t)
      ((a-1)*exp z*lowerIncompleteGamma (a-1) z) z := by
  have ha0 : ∀ k : ℕ, a≠-k := by simpa using add_one_ne_neg_nat ha
  have hd := (Complex.hasDerivAt_exp z).mul (hasDerivAt_incompleteGamma ha0 hz).1
  refine hd.congr_deriv ?_
  have hr := lowerIncompleteGamma_add_one ha (slitPlane_ne_zero hz)
  rw [sub_add_cancel] at hr
  have he : exp z*exp (-z)=1 := by rw [← Complex.exp_add]; simp
  linear_combination exp z*hr

/-- Identity under the stated parameter and domain assumptions: `iteratedDeriv n (fun t => exp
t*lowerIncompleteGamma a t) z=(-1 : ℂ)^n*pochhammer (1-a) n*exp z*lowerIncompleteGamma (a-n) z`. -/
@[dlmf 8.8.E17]
theorem lowerIncompleteGamma_iteratedDeriv_scaled_exp (n : ℕ) {a : ℂ}
    (ha : ∀ k : ℕ, a-n ≠ -k) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun t => exp t*lowerIncompleteGamma a t) z=(-1 : ℂ)^n*pochhammer (1-a) n*exp
        z*lowerIncompleteGamma (a-n) z := by
  induction n generalizing a with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have ha1 : ∀ k : ℕ, a-1≠-k := by
      intro k hk
      apply ha (k+n)
      push_cast
      linear_combination hk
    have has : ∀ k : ℕ, (a-1)-n≠-k := by
      intro k hk
      apply ha k
      push_cast
      linear_combination hk
    have he : deriv (fun t => exp t*lowerIncompleteGamma a t)=ᶠ[𝓝 z]
        (fun t => (a-1)*(exp t*lowerIncompleteGamma (a-1) t)) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
      simpa only [mul_assoc] using (hasDerivAt_exp_mul_lowerIncompleteGamma a ha1 ht).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ih has,
      pochhammer_succ_left, pow_succ]
    rw [show (1:ℂ)-(a-1)=1-a+1 by ring,
      show a-1-(n:ℂ)=a-(n+1:ℕ) by push_cast; ring]
    ring

/-- Identity under the stated parameter and domain assumptions: `iteratedDeriv n (fun t => exp
t*upperIncompleteGamma a t) z=(-1 : ℂ)^n*pochhammer (1-a) n*exp z*upperIncompleteGamma (a-n) z`. -/
@[dlmf 8.8.E19]
theorem upperIncompleteGamma_iteratedDeriv_scaled_exp (n : ℕ) {a : ℂ}
    (ha : ∀ k : ℕ, a-n ≠ -k) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun t => exp t*upperIncompleteGamma a t) z=(-1 : ℂ)^n*pochhammer (1-a) n*exp
        z*upperIncompleteGamma (a-n) z := by
  induction n generalizing a with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have ha1 : ∀ k : ℕ, a-1≠-k := by
      intro k hk
      apply ha (k+n)
      push_cast
      linear_combination hk
    have has : ∀ k : ℕ, (a-1)-n≠-k := by
      intro k hk
      apply ha k
      push_cast
      linear_combination hk
    have he : deriv (fun t => exp t*upperIncompleteGamma a t)=ᶠ[𝓝 z]
        (fun t => (a-1)*(exp t*upperIncompleteGamma (a-1) t)) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
      simpa only [mul_assoc] using (hasDerivAt_exp_mul_upperIncompleteGamma a ht).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ih has,
      pochhammer_succ_left, pow_succ]
    rw [show (1:ℂ)-(a-1)=1-a+1 by ring,
      show a-1-(n:ℂ)=a-(n+1:ℕ) by push_cast; ring]
    ring

/-- A weighted regularized Kummer derivative, valid at every denominator parameter. -/
theorem hasDerivAt_cpow_mul_regularized_one (a : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    HasDerivAt (fun t => t^a*regularizedHGFun {1} {a+1} t)
      (z^(a-1)*regularizedHGFun {1} {a} z) z := by
  have hm := (differentiableAt_regularizedConfluent 1 (a+1) z).hasDerivAt
  rw [deriv_regularizedConfluent] at hm
  have hd := ((hasDerivAt_id z).cpow_const (c:=a) hz).mul hm
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)).congr_deriv ?_
  have hc := regularizedConfluent_contiguous_mixed_b_pred 1 (a+1) z
  simp only [add_sub_cancel_right, show (1:ℂ)+1=2 by norm_num, one_mul] at hc
  have hp : z^a=z*z^(a-1) := by
    calc
      z^a=z^((1:ℂ)+(a-1)) := by congr 1; ring
      _ = _ := by rw [cpow_add _ _ (slitPlane_ne_zero hz), cpow_one]
  simp only [id_eq, mul_one, show (1:ℂ)+1=2 by norm_num]
  rw [hp]
  linear_combination z^(a-1)*hc

/-- Iterating the all-parameter weighted regularized derivative. -/
theorem iteratedDeriv_cpow_mul_regularized_one (n : ℕ) (a : ℂ) {z : ℂ} (hz : z∈slitPlane) :
    iteratedDeriv n (fun t => t^a*regularizedHGFun {1} {a+1} t) z=
      z^(a-n)*regularizedHGFun {1} {a-n+1} z := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have he : deriv (fun t => t^a*regularizedHGFun {1} {a+1} t)=ᶠ[𝓝 z]
        (fun t => t^(a-1)*regularizedHGFun {1} {a} t) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
      exact (hasDerivAt_cpow_mul_regularized_one a ht).deriv
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq n]
    have hf : (fun t : ℂ => t^(a-1)*regularizedHGFun {1} {a} t)=
        (fun t : ℂ => t^(a-1)*regularizedHGFun {1} {(a-1)+1} t) := by simp
    rw [hf,ih (a-1)]
    congr 1 <;> push_cast <;> ring

/-- Identity under the stated parameter and domain assumptions: `iteratedDeriv n (fun t => t^a*exp
t*tricomiIncompleteGamma a t) z=z^(a-n)*exp z*tricomiIncompleteGamma (a-n) z`. -/
@[dlmf 8.8.E18]
theorem tricomiIncompleteGamma_iteratedDeriv_scaled (n : ℕ) (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun t => t^a*exp t*tricomiIncompleteGamma a t) z=z^(a-n)*exp
        z*tricomiIncompleteGamma (a-n) z := by
  have he (a t : ℂ) : t^a*exp t*tricomiIncompleteGamma a t=t^a*regularizedHGFun {1} {a+1} t := by
    rw [tricomiIncompleteGamma]
    have hE : exp t*exp (-t)=1 := by rw [← Complex.exp_add]; simp
    linear_combination t^a*regularizedHGFun {1} {a+1} t*hE
  simp_rw [he]
  exact iteratedDeriv_cpow_mul_regularized_one n a hz

/-- At parameter zero the logarithmic-plane upper Gamma function is `Ein(e^w)-w-γ`. -/
theorem upperIncompleteGammaOnLog_zero (w : ℂ) :
    upperIncompleteGammaOnLog 0 w=expIntegralEin (exp w)-w-Real.eulerMascheroniConstant := by
  have hz : exp w ≠ 0 := Complex.exp_ne_zero w
  have hd (u : ℂ) : HasDerivAt (fun v => -(expIntegralEin (exp v)-v)) (exp (0*u-exp u)) u := by
    have h := ((hasDerivAt_expIntegralEin (Complex.exp_ne_zero u)).comp u
      (Complex.hasDerivAt_exp u)).sub (hasDerivAt_id u)
    refine h.neg.congr_deriv ?_
    have he : exp u ≠ 0 := Complex.exp_ne_zero u
    simp only [zero_mul, zero_sub]
    field_simp
    ring
  have hi := segmentIntegral_eq_sub hd (log (exp w)) w
  rw [upperIncompleteGammaOnLog, hi, upperIncompleteGamma_zero_E1,
      expIntegralE_one_eq_expIntegralEin_sub_log hz,
    Complex.exp_log hz]
  ring

/-- A full turn of the logarithmic variable does not change `exp`. -/
theorem exp_add_two_pi_int_mul_I (w : ℂ) (m : ℤ) : exp (w+2*π*m*I)=exp w := by
  rw [Complex.exp_add, show (2:ℂ)*π*m*I=m*(2*π*I) by ring, exp_int_mul_two_pi_mul_I, mul_one]

/-- At nonpositive integral parameters the logarithmic-plane upper Gamma function changes by an
additive constant under a full turn. -/
theorem upperIncompleteGammaOnLog_neg_nat_monodromy (k : ℕ) (w : ℂ) (m : ℤ) :
    upperIncompleteGammaOnLog (-k) (w+2*π*m*I)=upperIncompleteGammaOnLog (-k)
        w-2*π*m*I*(-1 : ℂ)^k/k.factorial := by
  induction k with
  | zero =>
    simp only [CharP.cast_eq_zero, neg_zero, upperIncompleteGammaOnLog_zero,
        exp_add_two_pi_int_mul_I,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  | succ k ih =>
    have hk : (-((k+1:ℕ):ℂ)) ≠ 0 := by push_cast;
                                       exact neg_ne_zero.mpr (by exact_mod_cast k.succ_ne_zero)
    have hr (v : ℂ) := upperIncompleteGammaOnLog_add_one (-((k+1:ℕ):ℂ)) v
    rw [show -((k+1:ℕ):ℂ)+1=-(k:ℂ) by push_cast; ring] at hr
    have he : exp (-((k+1:ℕ):ℂ)*(w+2*π*m*I))=exp (-((k+1:ℕ):ℂ)*w) := by
      have := exp_add_two_pi_int_mul_I (-((k+1:ℕ):ℂ)*w) (-((k+1:ℕ):ℤ)*m)
      rw [← this]; congr 1; push_cast; ring
    have h1 := hr (w+2*π*m*I)
    have h0 := hr w
    rw [ih, exp_add_two_pi_int_mul_I, show -((k+1:ℕ):ℂ)*(w+2*π*m*I)-exp w
      =-((k+1:ℕ):ℂ)*(w+2*π*m*I)+(-exp w) by ring, Complex.exp_add, he] at h1
    rw [show -((k+1:ℕ):ℂ)*w-exp w=-((k+1:ℕ):ℂ)*w+(-exp w) by ring, Complex.exp_add] at h0
    have hf : ((k+1).factorial : ℂ)=(k+1)*k.factorial := by push_cast [Nat.factorial_succ]; ring
    rw [hf]
    have hk' : (k:ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hinv : ((k:ℂ)+1)⁻¹*((k:ℂ)+1)=1 := inv_mul_cancel₀ hk'
    push_cast at h1 h0 ⊢
    rw [pow_succ, div_eq_mul_inv, mul_inv]
    linear_combination ((k:ℂ)+1)⁻¹*(h1-h0)-(upperIncompleteGammaOnLog (-(k+1))
        (w+2*π*m*I)-upperIncompleteGammaOnLog (-(k+1)) w)*hinv

/-- On the principal strip the logarithmic-plane upper Gamma function is the principal one. -/
theorem upperIncompleteGammaOnLog_eq_upperIncompleteGamma (a : ℂ) {w : ℂ} (h1 : -π < w.im)
    (h2 : w.im ≤ π) :
    upperIncompleteGammaOnLog a w=upperIncompleteGamma a (exp w) := by
  rw [upperIncompleteGammaOnLog, Complex.log_exp h1 h2]
  simp [segmentIntegral]

/-- The logarithmic-plane upper Gamma function has derivative `-exp (a w - e^w)` at every
parameter. -/
theorem hasDerivAt_upperIncompleteGammaOnLog (a w : ℂ) :
    HasDerivAt (upperIncompleteGammaOnLog a) (-exp (a*w-exp w)) w := by
  by_cases ha : ∀ n : ℕ, a ≠ -n
  · have h := (hasDerivAt_lowerIncompleteGammaOnLog ha w).const_sub (Gamma a)
    exact h.congr_of_eventuallyEq
        (Eventually.of_forall fun v => upperIncompleteGammaOnLog_eq_Gamma_sub ha v)
  push Not at ha
  obtain ⟨n, rfl⟩ := ha
  induction n generalizing w with
  | zero =>
    have h := (((hasDerivAt_expIntegralEin (Complex.exp_ne_zero w)).comp w
      (Complex.hasDerivAt_exp w)).sub (hasDerivAt_id w)).sub_const (Real.eulerMascheroniConstant:ℂ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp [upperIncompleteGammaOnLog_zero]
    · have he : exp w ≠ 0 := Complex.exp_ne_zero w
      simp only [CharP.cast_eq_zero, neg_zero, zero_mul, zero_sub]
      field_simp
      ring
  | succ n ih =>
    have hk : (-((n+1:ℕ):ℂ)) ≠ 0 := by
      push_cast; exact neg_ne_zero.mpr (by exact_mod_cast n.succ_ne_zero)
    set a : ℂ := -((n+1:ℕ):ℂ) with ha
    have hr (v : ℂ) : upperIncompleteGammaOnLog a v =
        (upperIncompleteGammaOnLog (-(n:ℂ)) v - exp (a*v-exp v))/a := by
      have := upperIncompleteGammaOnLog_add_one a v
      rw [show a+1 = -(n:ℂ) by rw [ha]; push_cast; ring] at this
      rw [this]; field_simp; ring
    have he : HasDerivAt (fun v => exp (a*v-exp v)) (exp (a*w-exp w)*(a-exp w)) w := by
      have := (((hasDerivAt_id w).const_mul a).sub (Complex.hasDerivAt_exp w)).cexp
      simpa using this
    have h := ((ih w).sub he).div_const a
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => hr v)).congr_deriv ?_
    rw [show -(n:ℂ) = a+1 by rw [ha]; push_cast; ring,
      show (a+1)*w-exp w = (a*w-exp w)+w by ring, Complex.exp_add (a*w-exp w)]
    field_simp
    ring

end DLMF.Confluent
