/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaEndpointData
public import DLMF.IncompleteGamma.BetaTransitionCoordinates
public import DLMF.IncompleteGamma.BetaSymmetricCoordinates
public import DLMF.IncompleteGamma.BetaSaddleAnalytic
public import DLMF.IncompleteGamma.BetaUniformExpansion
public import DLMF.IncompleteGamma.UniformAsymptotics
public import DLMF.Statistical.Basic.IncompleteBeta
import DLMF.IncompleteGamma.Asymptotics.FixedRatioRealEndpoints
import DLMF.IncompleteGamma.BetaEndpointBounds
import DLMF.IncompleteGamma.Beta
import DLMF.ErrorFunctions.AsymptoticStrictBounds
import DLMF.ErrorFunctions.Basic.Properties
import DLMF.IncompleteGamma.BetaEndpointLimits
import DLMF.IncompleteGamma.BetaCentralLaplace
import DLMF.IncompleteGamma.BetaGeneralCoefficientAnalyticity

/-!
# Incomplete Beta asymptotic expansions and inverse (DLMF §8.18)

## Main definitions

* `betaEndpointAuxiliaryF`, `Real.betaXi`, `Real.betaGeneratingCoeff`: the endpoint auxiliary
  functions, the
  endpoint variable and the generating coefficients, DLMF 8.18.2–8.18.7.
* `Real.betaCenter`, `Real.betaEta`, `betaSymmetricC`: the transition variable and coefficients
  of the symmetric case, DLMF 8.18.8–8.18.12.
* `Real.betaZeta`, `betaGeneralH`: the transition variable and coefficients of the general case,
  DLMF 8.18.15–8.18.17.
* `Real.incBetaInverse`: the inverse of the normalized incomplete Beta function, DLMF 8.18.18.

## Main results

* `incompleteBeta_large_a_fixed_x`, `incompleteBeta_large_a_integer_b_exact`: the fixed-argument
  expansion, DLMF 8.18.1.
* `betaEndpointAuxiliaryF_recurrence`, `betaEndpointAuxiliaryF_initial`,
  `Real.betaGenerating_hasSum`: DLMF 8.18.4–8.18.6.
* `incompleteBeta_large_a_uniform`: the uniform endpoint expansion, DLMF 8.18.3.
* `incompleteBeta_symmetric_uniform_expansion`: the symmetric uniform expansion, DLMF 8.18.9.
* `incompleteBeta_general_uniform_expansion`: the general uniform expansion, DLMF 8.18.14.
* `Real.incBetaInverse_spec`: DLMF 8.18.18.

## Implementation notes

Results already in Mathlib are referenced, not reproved. The fixed-argument expansion uses
finite diagonal shifts and a binomial-series majorant independent of the large positive
parameter.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Statistical

open DLMF.Confluent IncompleteBetaUniform

/-- The endpoint expansion of the incomplete Beta function, DLMF 8.18.3, has remainder
`O(a^(-N) F₀)` as `a → ∞`, uniformly for `0 < x ≤ 1`, for fixed `b > 0` and positive
truncation order `N`. -/
@[dlmf 8.18.E3]
theorem incompleteBeta_large_a_uniform {b : ℝ} (hb : 0 < b) (N : ℕ) (hN : 1 ≤ N) :
    IsBigO (comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1})
        (fun p => Gamma p.1/Gamma (p.1+b)*regularizedIncompleteBeta p.1 b p.2-∑ k ∈ Finset.range N,
        Real.betaGeneratingCoeff b (Real.betaXi p.2) k*betaEndpointAuxiliaryF k p.1 b (Real.betaXi
            p.2))
        (fun p => (p.1 : ℂ)^(-(N : ℤ))*betaEndpointAuxiliaryF 0 p.1 b (Real.betaXi p.2)) := by
  exact DLMF.Confluent.incompleteBeta_large_a_uniform_of_pos_order hb hN

/-- For positive u the scaled complementary error function tends to 1/u. -/
private theorem tendsto_betaEndpoint_erfc {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) * Real.exp (t * u ^ 2 / 2) *
      (TauCeti.Real.erfc (u * Real.sqrt (t / 2)) / 2)) atTop (𝓝 u⁻¹) := by
  let G (v : ℝ) := Real.sqrt π * v * Real.exp (v ^ 2) * TauCeti.Real.erfc v
  have hG : Tendsto G atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hi : Tendsto (fun v : ℝ => (1 / 2 : ℝ) * (v ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).inv_tendsto_atTop.const_mul
        (1 / 2 : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hi
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    have he := DLMF.Confluent.Real.erfc_asymptotic_remainder_strict hv 1
    change 0 < _ ∧ _ < _ at he
    norm_num [Finset.sum_range_one, ascPochhammer_one, G] at he
    have hsign : G v - 1 ≤ 0 := by
      dsimp [G]
      linarith [he.1]
    rw [Real.norm_eq_abs, abs_of_nonpos hsign, ← div_eq_mul_inv]
    exact (by simpa [G] using he.2 : -(G v - 1) < (1 / 2 : ℝ) / v ^ 2).le
  have hv : Tendsto (fun t : ℝ => u * Real.sqrt (t / 2)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num))).const_mul_atTop hu
  have h := (hG.comp hv).const_mul u⁻¹
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, G]
  have hsq : (u * Real.sqrt (t / 2)) ^ 2 = t * u ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcoeff : Real.sqrt (2 * π * t) = 2 * Real.sqrt π * Real.sqrt (t / 2) := by
    rw [mul_assoc, mul_comm π t, ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * t),
      show 2 * t = 4 * (t / 2) by ring, Real.sqrt_mul zero_le_four]
    rw [show Real.sqrt 4 = 2 by
      have hh := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
      norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num] at hh
      exact hh]
    ring
  rw [hsq, hcoeff]
  field_simp [hu.ne']


/-- The scaled endpoint difference converges to the first correction for the beta tail. -/
private theorem tendsto_betaEndpoint_difference {s x η : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hx : 0 < x) (hx₁ : x < 1) (hη : η ≠ 0) (hEta : Real.betaEta s x = η) :
    Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) * Real.exp (t * η ^ 2 / 2) *
      (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x -
        TauCeti.Real.erfc (-η * Real.sqrt (t / 2)) / 2))
      atTop (𝓝 (1 / η - Real.sqrt (s * (1 - s)) / (x - s))) := by
  obtain ⟨he, hsign⟩ := Real.betaEta_equation hs hs₁ hx hx₁
  rw [hEta] at he hsign
  have hxne : x ≠ s := by
    intro hx_eq
    subst x
    simp [Real.betaEta, hs.ne', (sub_pos.mpr hs₁).ne'] at hEta
    exact hη hEta.symm
  have hL : betaEndpointEntropy s x = -η ^ 2 / 2 := he.symm
  rcases lt_or_gt_of_ne hxne with hxs | hsx
  · have hηneg : η < 0 := (div_pos_iff.mp (hsign hxne)).resolve_left
      (fun hh => (sub_neg.mpr hxs).not_gt hh.2) |>.1
    have hc := tendsto_betaEndpoint_erfc (neg_pos.mpr hηneg)
    have h := (tendsto_betaEndpoint_normalized hs₁ hx hxs).sub hc
    have hr : Real.sqrt (s * (1 - s)) / (s - x) - (-η)⁻¹ =
        1 / η - Real.sqrt (s * (1 - s)) / (x - s) := by
      rw [inv_neg, show s - x = -(x - s) by ring, div_neg]
      ring
    rw [hr] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      simp only [hL, neg_sq, mul_sub, show -t * (-η ^ 2 / 2) = t * η ^ 2 / 2 by ring]
  · have hηpos : 0 < η := (div_pos_iff.mp (hsign hxne)).resolve_right
      (fun hh => (sub_pos.mpr hsx).not_gt hh.2) |>.1
    have hc := tendsto_betaEndpoint_erfc hηpos
    have h := hc.sub (tendsto_betaEndpoint_normalized (s := 1 - s) (x := 1 - x)
      (by linarith) (by linarith) (by linarith))
    have hr : η⁻¹ - Real.sqrt ((1 - s) * (1 - (1 - s))) / (1 - s - (1 - x)) =
        1 / η - Real.sqrt (s * (1 - s)) / (x - s) := by
      rw [sub_sub_cancel, mul_comm (1 - s), show 1 - s - (1 - x) = x - s by ring, one_div]
    rw [hr] at h
    have hL' : betaEndpointEntropy (1 - s) (1 - x) = betaEndpointEntropy s x := by
      simp only [betaEndpointEntropy, sub_sub_cancel]
      ring
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs' : 0 < t * (1 - s) := by positivity
    have hs0 : 0 < t * s := by positivity
    have hsym := TauCeti.regularizedIncompleteBeta_symm hs0 hs' x
    simp only [sub_sub_cancel, hL', hL,
      show -η * Real.sqrt (t / 2) = -(η * Real.sqrt (t / 2)) by ring, TauCeti.Real.erfc_neg]
    rw [hsym, show -t * (-η ^ 2 / 2) = t * η ^ 2 / 2 by ring]
    ring

/-- The incomplete beta on positive real shapes agrees with the real CDF. -/
private theorem regularizedIncompleteBeta_of_positive_real {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    regularizedIncompleteBeta (a : ℂ) (b : ℂ) (x : ℂ) =
      (TauCeti.regularizedIncompleteBeta a b x : ℂ) := by
  rw [regularizedIncompleteBeta_ofReal (by simpa only [ofReal_re] using ha)
    (by simpa only [ofReal_re] using hb) hx, Real.regularizedIncompleteBeta_ofReal ha hb hx]

/-- Identity under the stated parameter and domain assumptions: `betaSymmetricC 0 x₀
η=(1/η-Real.sqrt (x₀*(1-x₀))/(Real.betaEtaInverse x₀ η-x₀) : ℝ)`. -/
@[dlmf 8.18.E11]
theorem betaSymmetricC_first {x₀ η : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) (hη : η ≠ 0) :
    betaSymmetricC 0 x₀ η=(1/η-Real.sqrt (x₀*(1-x₀))/(Real.betaEtaInverse x₀ η-x₀) : ℝ) := by
  let x := Real.betaEtaInverse x₀ η
  obtain ⟨hx, hx₁, hEta⟩ := Real.betaEtaInverse_spec hx₀ hx₀1 η
  have h := tendsto_betaEndpoint_difference hx₀ hx₀1 hx hx₁ hη hEta
  have hc := continuous_ofReal.continuousAt.tendsto.comp h
  rw [betaSymmetricC, pow_zero, one_mul, asymptoticCoeff_zero]
  apply Tendsto.limUnder_eq
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change _ = (Real.sqrt (2 * π * t) : ℂ) * (Real.exp (t * η ^ 2 / 2) : ℂ) *
    (regularizedIncompleteBeta (t * x₀) (t * (1 - x₀)) x -
      DLMF.Confluent.erfc (-η * Real.sqrt (t / 2)) / 2)
  have ht₀ : 0 < t * x₀ := by positivity
  have ht₁ : 0 < t * (1 - x₀) := by positivity
  have hI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.le, hx₁.le⟩
  have hb₀ : (0 : ℝ) < ((t : ℂ) * x₀).re := by
    simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using ht₀
  have hb₁ : (0 : ℝ) < ((t : ℂ) * (1 - x₀)).re := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re] using ht₁
  have hab₀ : (t : ℂ) * x₀ = ((t * x₀ : ℝ) : ℂ) := (ofReal_mul _ _).symm
  have hab₁ : (t : ℂ) * (1 - x₀) = ((t * (1 - x₀) : ℝ) : ℂ) := by push_cast; rfl
  have hu : -(η : ℂ) * (Real.sqrt (t / 2) : ℂ) =
      ((-η * Real.sqrt (t / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [DLMF.Statistical.regularizedIncompleteBeta_ofReal hb₀ hb₁ hI, hab₀, hab₁,
    Real.regularizedIncompleteBeta_ofReal ht₀ ht₁ hI, hu, erfc_ofReal]
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Identity under the stated parameter and domain assumptions: `betaSymmetricC 0 x₀
0=((1-2*x₀)/(3*Real.sqrt (x₀*(1-x₀))) : ℝ)`. -/
@[dlmf 8.18.E12]
theorem betaSymmetricC_at_zero {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) :
    betaSymmetricC 0 x₀ 0=((1-2*x₀)/(3*Real.sqrt (x₀*(1-x₀))) : ℝ) := by
  obtain ⟨hx, hx₁, hη⟩ := Real.betaEtaInverse_spec hx₀ hx₀1 0
  have hEq : Real.betaEtaInverse x₀ 0 = x₀ := by
    by_contra hne
    have h := (Real.betaEta_equation hx₀ hx₀1 hx hx₁).2 hne
    rw [hη, zero_div] at h
    exact (lt_irrefl 0) h
  have h := continuous_ofReal.continuousAt.tendsto.comp (tendsto_betaCentral_normalized hx₀ hx₀1)
  rw [betaSymmetricC, pow_zero, one_mul, asymptoticCoeff_zero]
  apply Tendsto.limUnder_eq
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hI : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.le, hx₀1.le⟩
  have he : DLMF.Confluent.erfc 0 = 1 := by
    simpa only [ofReal_zero, TauCeti.Real.erfc_zero, ofReal_one] using erfc_ofReal (0 : ℝ)
  simp only [Function.comp_apply, hEq, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_div, Real.exp_zero, ofReal_one, mul_one]
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul,
    regularizedIncompleteBeta_of_positive_real (mul_pos ht hx₀) (mul_pos ht (sub_pos.mpr hx₀1)) hI]
  push_cast
  simp only [neg_zero, zero_mul, he]

/-- The general coefficients h_k(ζ,μ) extracted from the exact normalized remainder. -/
@[expose]
def betaGeneralH (k : ℕ) (ζ μ : ℝ) : ℂ :=
  asymptoticCoeff (fun a : ℝ => let x := Real.betaGeneralX μ ζ; let x₀ := 1/(1+μ);
      -gammaScaled (a*μ)*Real.sqrt (2*π*a*μ)*Real.exp
      (-a*Real.log (x/x₀)-a*μ*Real.log ((1-x)/(1-x₀)))*(regularizedIncompleteBeta a (a*μ)
      x-regularizedIncompleteGammaQ (a*μ) (a*ζ))) k

/-- The exponentially rescaled beta endpoint and its signed complement have the same formula. -/
private theorem tendsto_betaEndpoint_normalized_signed {s x : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hx : 0 < x) (hx₁ : x < 1) (hxs : x ≠ s) :
    Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) * Real.exp (-t * betaEndpointEntropy s x) *
      (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x -
        if s < x then 1 else 0))
      atTop (𝓝 (Real.sqrt (s * (1 - s)) / (s - x))) := by
  rcases lt_or_gt_of_ne hxs with hleft | hright
  · simpa only [ite_eq_right hleft.not_gt, sub_zero] using
      tendsto_betaEndpoint_normalized hs₁ hx hleft
  have h := (tendsto_betaEndpoint_normalized (s := 1 - s) (x := 1 - x)
    (by linarith) (by linarith) (by linarith)).neg
  have he : betaEndpointEntropy (1 - s) (1 - x) = betaEndpointEntropy s x := by
    simp only [betaEndpointEntropy, sub_sub_cancel]
    ring
  have hc : -(Real.sqrt ((1 - s) * (1 - (1 - s))) / (1 - s - (1 - x))) =
      Real.sqrt (s * (1 - s)) / (s - x) := by
    rw [sub_sub_cancel, mul_comm (1 - s), show 1 - s - (1 - x) = -(s - x) by ring,
      div_neg, neg_neg]
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ha : 0 < t * s := mul_pos ht hs
  have hb : 0 < t * (1 - s) := mul_pos ht (sub_pos.mpr hs₁)
  simp only [sub_sub_cancel, he, ite_eq_left hright]
  rw [TauCeti.regularizedIncompleteBeta_symm ha hb x]
  ring

/-- The common Stirling and exponential normalization of the two matched tails. -/
private def betaGeneralScale (μ x a : ℝ) : ℂ :=
  let m := 1 / (1 + μ)
  gammaScaled (a * μ) * (Real.sqrt (2 * π * a * μ) : ℂ) *
    (Real.exp (-a * Real.log (x / m) - a * μ * Real.log ((1 - x) / (1 - m))) : ℂ)

/-- The factor from rescaling the total shape reduces to the leading endpoint prefactor. -/
private theorem betaGeneral_sqrt_prefactor {μ : ℝ} (hμ : 0 < μ) :
    let C := 1 + μ
    let m := 1 / C
    Real.sqrt (μ / C) * Real.sqrt (m * (1 - m)) = μ * C ^ (-(3 / 2) : ℝ) := by
  let C := 1 + μ
  let m := 1 / C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hm' : 1 - m = μ / C := by dsimp only [m, C]; field_simp; ring
  dsimp only
  rw [← show C = 1 + μ from rfl, ← show m = 1 / C from rfl,
    ← Real.sqrt_mul (by positivity : 0 ≤ μ / C), hm',
    show μ / C * (m * (μ / C)) = (μ / C) ^ 2 * m by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ μ / C)]
  rw [Real.sqrt_eq_rpow, show m = C⁻¹ from one_div C, ← Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv,
    mul_assoc, ← Real.rpow_neg_one C, ← Real.rpow_add hC]
  norm_num

/-- The square-root scaling when the total shape is `(1+μ)a`. -/
private theorem betaGeneral_sqrt_scale {μ a : ℝ} (hμ : 0 < μ) :
    Real.sqrt (2 * π * a * μ) =
      Real.sqrt (μ / (1 + μ)) * Real.sqrt (2 * π * (a * (1 + μ))) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ μ / (1 + μ))]
  congr 1
  field_simp

/-- The signed beta endpoint limit after changing the total shape to `(1+μ)a`. -/
private theorem tendsto_betaGeneral_endpoint {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x)
    (hx₁ : x < 1) (hxs : x ≠ 1 / (1 + μ)) :
    let m := 1 / (1 + μ)
    Tendsto (fun a : ℝ => betaGeneralScale μ x a *
      (regularizedIncompleteBeta a (a * μ) x - if m < x then 1 else 0))
      atTop (𝓝 ((μ * (1 + μ) ^ (-(3 / 2) : ℝ) / (m - x) : ℝ) : ℂ)) := by
  let C := 1 + μ
  let m := 1 / C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hm : 0 < m := one_div_pos.mpr hC
  have hm₁ : m < 1 := by dsimp only [m, C]; rw [div_lt_one (by linarith)]; linarith
  have hm' : 1 - m = μ / C := by dsimp only [m, C]; field_simp; ring
  have hcoef : Real.sqrt (μ / C) * Real.sqrt (m * (1 - m)) =
      μ * C ^ (-(3 / 2) : ℝ) := betaGeneral_sqrt_prefactor hμ
  have hr := ((tendsto_betaEndpoint_normalized_signed hm hm₁ hx hx₁ hxs).comp
    (tendsto_id.atTop_mul_const hC)).const_mul (Real.sqrt (μ / C))
  rw [← mul_div_assoc, hcoef] at hr
  have hc := continuous_ofReal.continuousAt.tendsto.comp hr
  have hG := IncompleteGammaUniform.tendsto_gammaScaled_real.comp
    (tendsto_id.atTop_mul_const hμ)
  have hh := hG.mul hc
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hass : (a * C) * m = a := by dsimp only [m]; field_simp
  have hbss : (a * C) * (1 - m) = a * μ := by rw [hm']; field_simp
  have hroot : Real.sqrt (2 * π * a * μ) =
      Real.sqrt (μ / C) * Real.sqrt (2 * π * (a * C)) := betaGeneral_sqrt_scale hμ
  have hphase : -a * Real.log (x / m) - a * μ * Real.log ((1 - x) / (1 - m)) =
      -(a * C) * betaEndpointEntropy m x := by
    unfold betaEndpointEntropy
    linear_combination Real.log (x / m) * hass + Real.log ((1 - x) / (1 - m)) * hbss
  have hbc : (a : ℂ) * μ = ((a * μ : ℝ) : ℂ) := (ofReal_mul a μ).symm
  have hB := DLMF.Statistical.regularizedIncompleteBeta_ofReal
    (a := (a : ℂ)) (b := ((a * μ : ℝ) : ℂ)) (by simpa only [ofReal_re] using ha)
    (by simpa only [ofReal_re] using mul_pos ha hμ) ⟨hx.le, hx₁.le⟩
  simp only [Function.comp_apply, id_eq, hass, hbss, betaGeneralScale]
  rw [← show m = 1 / (1 + μ) from rfl, hroot, hphase, hbc, hB,
    Real.regularizedIncompleteBeta_ofReal ha (mul_pos ha hμ) ⟨hx.le, hx₁.le⟩]
  by_cases hside : m < x
  · simp only [ite_eq_left hside]
    push_cast
    ring
  · simp only [ite_eq_right hside, sub_zero]
    push_cast
    ring

/-- The two logarithmic rates agree at matched beta-to-gamma coordinates. -/
private theorem betaGeneral_rate_eq {μ ζ x : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ)
    (hx : 0 < x) (hx₁ : x < 1)
    (hp : μ * Real.log ζ - ζ = Real.log x + μ * Real.log (1 - x) +
      (1 + μ) * Real.log (1 + μ) - μ) :
    let m := 1 / (1 + μ);
    -Real.log (x / m) - μ * Real.log ((1 - x) / (1 - m)) =
      μ * (ζ / μ - 1 - Real.log (ζ / μ)) := by
  let m := 1 / (1 + μ)
  have hC : 0 < 1 + μ := by positivity
  have hm : 0 < m := one_div_pos.mpr hC
  have hm' : 1 - m = μ / (1 + μ) := by dsimp only [m]; field_simp; ring
  have hlog : Real.log m = -Real.log (1 + μ) := by
    dsimp only [m]
    rw [one_div, Real.log_inv]
  have hlog' : Real.log (1 - m) = Real.log μ - Real.log (1 + μ) := by
    rw [hm', Real.log_div hμ.ne' hC.ne']
  have hmul : μ * (ζ / μ) = ζ := by field_simp
  have hmn : 1 - m ≠ 0 := by rw [hm']; positivity
  dsimp only
  rw [← show m = 1 / (1 + μ) from rfl, Real.log_div hx.ne' hm.ne',
    Real.log_div (sub_pos.mpr hx₁).ne' hmn, hlog, hlog',
    Real.log_div hζ.ne' hμ.ne']
  simp only [mul_sub, hmul]
  linear_combination hp

/-- The signed upper Gamma endpoint at a fixed off-saddle argument-to-shape ratio. -/
private theorem tendsto_betaGeneral_gammaEndpoint {μ ζ x : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ)
    (hζμ : ζ ≠ μ) (hx : 0 < x) (hx₁ : x < 1)
    (hp : μ * Real.log ζ - ζ = Real.log x + μ * Real.log (1 - x) +
      (1 + μ) * Real.log (1 + μ) - μ)
    (hs : 0 < (ζ - μ) / (1 / (1 + μ) - x)) :
    Tendsto (fun a : ℝ => betaGeneralScale μ x a *
      (regularizedIncompleteGammaQ (a * μ) (a * ζ) - if 1 / (1 + μ) < x then 1 else 0))
      atTop (𝓝 ((μ / (ζ - μ) : ℝ) : ℂ)) := by
  let m := 1 / (1 + μ)
  let lam : ℝ := ζ / μ
  have hlam : 0 < lam := div_pos hζ hμ
  have hμa := (tendsto_id.atTop_mul_const hμ)
  have hside : ζ < μ ↔ m < x := by
    dsimp only [m]
    rcases div_pos_iff.mp hs with hh | hh <;> constructor <;> intro H <;>
      linarith [hh.1, hh.2]
  have hlim : ((lam : ℂ) - 1)⁻¹ = ((μ / (ζ - μ) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_inj]
    dsimp only [lam]
    field_simp [hμ.ne', sub_ne_zero.mpr hζμ]
  have hrate := betaGeneral_rate_eq hμ hζ hx hx₁ hp
  have hB (a : ℝ) : betaGeneralScale μ x a = gammaScaled ((a * μ : ℝ) : ℂ) *
      (Real.sqrt (2 * π * (a * μ)) : ℂ) *
        (Real.exp ((a * μ) * (lam - 1 - Real.log lam)) : ℂ) := by
    have hr : -a * Real.log (x / m) - a * μ * Real.log ((1 - x) / (1 - m)) =
        (a * μ) * (lam - 1 - Real.log lam) := by
      linear_combination a * hrate
    dsimp only [m] at hr
    simp only [betaGeneralScale, ← ofReal_mul, mul_assoc (2 * π) a μ, hr]
  have hz (a : ℝ) : (a : ℂ) * ζ = ((a * μ * lam : ℝ) : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    dsimp only [lam]
    field_simp
  rcases lt_or_gt_of_ne hζμ with hlt | hgt
  · have hlam₁ : lam < 1 := (div_lt_one hμ).mpr hlt
    have H := ((IncompleteGammaUniform.tendsto_normalizedGamma_lower hlam hlam₁).comp hμa).neg
    rw [← inv_neg, neg_sub, hlim] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _
    have he : 1 / (1 + μ) < x := hside.mp hlt
    simp only [Function.comp_apply, id_eq, ite_eq_left he, regularizedIncompleteGammaQ_def]
    rw [← hB, ← hz]
    simp only [ofReal_mul]
    ring
  · have hlam₁ : 1 < lam := (one_lt_div hμ).mpr hgt
    have H := (IncompleteGammaUniform.tendsto_normalizedGamma_upper hlam₁).comp hμa
    rw [hlim] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _
    have he : ¬1 / (1 + μ) < x := fun H => hgt.not_gt (hside.mpr H)
    simp only [Function.comp_apply, id_eq, ite_eq_right he, sub_zero]
    rw [← hB, ← hz]
    simp only [ofReal_mul]

/-- Identity under the stated parameter and domain assumptions: `betaGeneralH 0 ζ
μ=(μ*(1/(ζ-μ)-(1+μ)^(-3/2 : ℝ)/(1/(1+μ)-Real.betaGeneralX μ ζ)) : ℝ)`. -/
@[dlmf 8.18.E16]
theorem betaGeneralH_first {μ ζ : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hζμ : ζ ≠ μ) :
    betaGeneralH 0 ζ μ=(μ*(1/(ζ-μ)-(1+μ)^(-3/2 : ℝ)/(1/(1+μ)-Real.betaGeneralX μ ζ)) : ℝ) := by
  let m := 1 / (1 + μ)
  let x := Real.betaGeneralX μ ζ
  obtain ⟨hx, hx₁, hp, hs⟩ := Real.betaGeneralX_spec hμ hζ hζμ
  have hxs : x ≠ m := by
    intro H
    have he : m - x = 0 := sub_eq_zero.mpr H.symm
    rw [show Real.betaGeneralX μ ζ = x from rfl, ← show m = 1 / (1 + μ) from rfl,
      he, div_zero] at hs
    exact (lt_irrefl 0) hs
  have hB := tendsto_betaGeneral_endpoint hμ hx hx₁ hxs
  have hG := tendsto_betaGeneral_gammaEndpoint hμ hζ hζμ hx hx₁ hp hs
  have h := hG.sub hB
  rw [← ofReal_sub, show μ / (ζ - μ) - μ * (1 + μ) ^ (-(3 / 2) : ℝ) / (m - x) =
    μ * (1 / (ζ - μ) - (1 + μ) ^ (-3 / 2 : ℝ) / (m - x)) by rw [neg_div]; ring] at h
  rw [betaGeneralH, asymptoticCoeff_zero]
  apply Tendsto.limUnder_eq
  refine h.congr' (Eventually.of_forall fun a => ?_)
  simp only [betaGeneralScale]
  ring

/-- Rescaling by the total shape gives the central beta correction in the general expansion. -/
private theorem tendsto_betaGeneral_central {μ : ℝ} (hμ : 0 < μ) :
    let m := 1 / (1 + μ)
    Tendsto (fun a : ℝ => (Real.sqrt (2 * π * a * μ) : ℂ) *
      (regularizedIncompleteBeta a (a * μ) m - 1 / 2)) atTop
      (𝓝 (((μ - 1) / (3 * Real.sqrt (1 + μ)) : ℝ) : ℂ)) := by
  let C := 1 + μ
  let m := 1 / C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hm : 0 < m := one_div_pos.mpr hC
  have hm₁ : m < 1 := (div_lt_one hC).mpr (by dsimp only [C]; linarith)
  have hm' : 1 - m = μ / C := by dsimp only [m, C]; field_simp; ring
  have hroot : Real.sqrt m = (Real.sqrt C)⁻¹ := by
    simp only [m, one_div, Real.sqrt_inv]
  have hcoef : Real.sqrt (μ / C) * ((1 - 2 * m) / (3 * Real.sqrt (m * (1 - m)))) =
      (μ - 1) / (3 * Real.sqrt C) := by
    rw [← hm', Real.sqrt_mul hm.le, hroot]
    have hp := Real.sqrt_pos.mpr (sub_pos.mpr hm₁)
    have hq := Real.sqrt_pos.mpr hC
    calc
      _ = ((1 - 2 * m) * (Real.sqrt C) ^ 2) / (3 * Real.sqrt C) := by
        field_simp [hp.ne', hq.ne']
      _ = _ := by
        rw [Real.sq_sqrt hC.le]
        congr 1
        dsimp only [m, C]
        field_simp
        ring
  have hr := ((tendsto_betaCentral_normalized hm hm₁).comp
    (tendsto_id.atTop_mul_const hC)).const_mul (Real.sqrt (μ / C))
  rw [hcoef] at hr
  have hc := continuous_ofReal.continuousAt.tendsto.comp hr
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hass : (a * C) * m = a := by dsimp only [m]; field_simp
  have hbss : (a * C) * (1 - m) = a * μ := by rw [hm']; field_simp
  have hB := regularizedIncompleteBeta_of_positive_real ha (mul_pos ha hμ)
    (show m ∈ Icc (0 : ℝ) 1 from ⟨hm.le, hm₁.le⟩)
  change ((Real.sqrt (μ / C) * (Real.sqrt (2 * π * (a * C)) *
    (TauCeti.regularizedIncompleteBeta ((a * C) * m) ((a * C) * (1 - m)) m - 1 / 2)) : ℝ) : ℂ) = _
  rw [hass, hbss, ← mul_assoc, ← betaGeneral_sqrt_scale hμ]
  push_cast
  rw [← ofReal_mul a μ, show (1 / (1 + (μ : ℂ))) = (m : ℂ) by simp only [m, C, ofReal_div,
    ofReal_one, ofReal_add], hB]

/-- Identity under the stated parameter and domain assumptions: `betaGeneralH 0 μ
μ=(((1-μ)/Real.sqrt (1+μ)-1)/3 : ℝ)`. -/
@[dlmf 8.18.E17]
theorem betaGeneralH_at_transition {μ : ℝ} (hμ : 0 < μ) :
    betaGeneralH 0 μ μ=(((1-μ)/Real.sqrt (1+μ)-1)/3 : ℝ) := by
  let m := 1 / (1 + μ)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm₁ : m < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hB := tendsto_betaGeneral_central hμ
  have hμlim := tendsto_id.atTop_mul_const hμ
  have hQ : Tendsto (fun a : ℝ => (Real.sqrt (2 * π * a * μ) : ℂ) *
      (regularizedIncompleteGammaQ (a * μ) (a * μ) - 1 / 2)) atTop (𝓝 (-1 / 3)) := by
    refine (IncompleteGammaUniform.tendsto_normalizedGamma_diagonal.comp hμlim).congr ?_
    intro a
    simp only [Function.comp_apply, id_eq, ← ofReal_mul, mul_assoc]
  have hS : Tendsto (fun a : ℝ => gammaScaled (a * μ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, ofReal_mul] using
      IncompleteGammaUniform.tendsto_gammaScaled_real.comp hμlim
  have h := hS.mul (hQ.sub hB)
  rw [one_mul, show (-1 / 3 : ℂ) - (((μ - 1) / (3 * Real.sqrt (1 + μ)) : ℝ) : ℂ) =
    ((((1 - μ) / Real.sqrt (1 + μ) - 1) / 3 : ℝ) : ℂ) by push_cast; ring] at h
  rw [betaGeneralH, asymptoticCoeff_zero]
  apply Tendsto.limUnder_eq
  refine h.congr ?_
  intro a
  have hmEq : Real.betaGeneralX μ μ = m := by
    unfold Real.betaGeneralX
    exact ite_eq_left (show μ = μ from rfl)
  rw [hmEq, ← show m = 1 / (1 + μ) from rfl]
  dsimp only
  rw [div_self hm.ne', div_self (sub_pos.mpr hm₁).ne']
  simp only [Real.log_one, mul_zero, sub_zero, Real.exp_zero, ofReal_one, mul_one]
  ring

/-- All general-case coefficient singularities at ζ=μ are removable. -/
theorem betaGeneralH_analytic (k : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    AnalyticAt ℝ (fun ζ => betaGeneralH k ζ μ) μ := by
  exact IncompleteBetaGeneral.analyticAt_betaGeneral_asymptoticCoeff k hμ

/-- Uniform normalized remainder with the natural sqrt(1+b/a) coefficient-growth envelope. -/
@[dlmf 8.18.E14]
theorem incompleteBeta_general_uniform_expansion (N : ℕ) :
    IsBigO (comap (fun p : ℝ × ℝ × ℝ => p.1) atTop ⊓ 𝓟
        {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < 1})
        (fun p => let μ := p.2.1/p.1; let x₀ := 1/(1+μ); let ζ := Real.betaZeta μ p.2.2;
        -gammaScaled p.2.1*Real.sqrt (2*π*p.2.1)*Real.exp
        (-p.1*Real.log (p.2.2/x₀)-p.2.1*Real.log
            ((1-p.2.2)/(1-x₀)))*(regularizedIncompleteBeta p.1 p.2.1
        p.2.2-regularizedIncompleteGammaQ p.2.1 (p.1*ζ))-∑ k ∈ Finset.range N,
        betaGeneralH k ζ μ/(p.1 : ℂ)^k) (fun p => p.1^(-(N : ℤ))*Real.sqrt (1+p.2.1/p.1)) := by
  sorry

/-- Inverse of normalized incomplete Beta on [0,1]. -/
@[expose,
  dlmf 8.18.E18]
def Real.incBetaInverse (a b p : ℝ) : ℝ :=
  if p=0 then 0 else if p=1 then 1 else
      Classical.epsilon (fun x : ℝ => x ∈ Icc (0 : ℝ) 1 ∧ (regularizedIncompleteBeta a b x).re=p)

/-- For real positive parameters, `x ↦ Re I_x(a,b)` takes every value of `[0,1]` on `[0,1]`. -/
theorem IncompleteBetaUniform.exists_regularizedIncompleteBeta_eq {a b p : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ x ∈ Icc (0:ℝ) 1, (Real.regularizedIncompleteBeta a b x).re = p := by
  have ha' : 0 < (a:ℂ).re := by simpa using ha
  have hb' : 0 < (b:ℂ).re := by simpa using hb
  set f : ℝ → ℝ := fun x => (Real.regularizedIncompleteBeta a b x).re
  have hc : ContinuousOn f (Icc 0 1) := by
    have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((a:ℂ) - 1) * (1 - (t : ℂ)) ^ ((b:ℂ) - 1))
        (uIcc 0 1) := by
      have := betaIntegral_convergent ha' hb'
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at this
      simpa [uIcc_of_le zero_le_one] using this
    have := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le zero_le_one] at this
    exact Complex.continuous_re.comp_continuousOn (this.div_const _)
  have h0 : f 0 = 0 := by simp [f, Real.regularizedIncompleteBeta, Real.incompleteBeta_zero]
  have h1 : f 1 = 1 := by simp [f, Real.regularizedIncompleteBeta_one ha' hb']
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one hc
    (show p ∈ Icc (f 0) (f 1) by rw [h0, h1]; exact ⟨hp, hp1⟩)
  exact ⟨x, hx, hfx⟩

/-- Formula under the stated hypotheses: `Real.incBetaInverse a b p ∈ Icc (0 : ℝ) 1 ∧
(regularizedIncompleteBeta a b (Real.incBetaInverse a b p)).re=p`. -/
@[dlmf 8.18.E18]
theorem Real.incBetaInverse_spec {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.incBetaInverse a b p ∈ Icc (0 : ℝ) 1 ∧
        (regularizedIncompleteBeta a b (Real.incBetaInverse a b p)).re=p := by
  rcases hp.eq_or_lt with h0 | h0
  · subst h0
    simp [Real.incBetaInverse, Real.regularizedIncompleteBeta, Real.incompleteBeta_zero]
  rcases hp1.eq_or_lt with h1 | h1
  · subst h1
    simp [Real.incBetaInverse,
        Real.regularizedIncompleteBeta_one (a := (a:ℂ)) (b := (b:ℂ)) (by simpa using ha)
      (by simpa using hb)]
  have hs := Classical.epsilon_spec
      (IncompleteBetaUniform.exists_regularizedIncompleteBeta_eq ha hb hp hp1)
  simp only [Real.incBetaInverse, h0.ne', h1.ne, ite_false]
  exact hs

end DLMF.Statistical
