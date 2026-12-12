/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Uniform.AiryTurningPoint
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Airy-type expansion coefficients for parabolic cylinder functions

The coefficient limits and derivative identities of DLMF 12.10.42–12.10.46. The normalized
Olver polynomials satisfy Euler differential recurrences. Convolution with the Airy
coefficients gives sufficient vanishing at `ζ = 0` to remove the powers of `ζ` in the
denominators.
-/

public noncomputable section

open Complex Filter Set Asymptotics Polynomial
open scoped Real Topology Nat

namespace DLMF.Confluent

/-- The product-form Airy coefficient alpha used in the turning-point expansion of the cylinder
functions. -/
@[expose,
  dlmf 12.10.E43]
def parabolicCylinderAiryAlpha (m : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (2*m), (2*m+1+2*j:ℝ))/((m.factorial:ℝ)*144^m)

/-- The companion Airy coefficient beta, expressed as `-(6m+1)/(6m-1)` times alpha. -/
@[expose,
  dlmf 12.10.E43]
def parabolicCylinderAiryBeta (m : ℕ) : ℝ :=
  -(6*m+1:ℝ)/(6*m-1:ℝ)*parabolicCylinderAiryAlpha m

/-- The coefficient `Aₛ(ζ)` of the Airy-type expansions (DLMF 12.10.42), defined as the limit as `u
→ ζ`, `u ≠ ζ`, of `u^{-3s} ∑_{m=0}^{2s} βₘ amplitude(u)^{6(2s-m)} u_{2s-m}(t(u))`; this gives the
  value at
the removable singularity `ζ = 0`. Where the limit does not exist the value is a junk value;
`parabolicCylinderAiryA_limit` asserts existence. -/
@[expose,
  dlmf 12.10.E42]
def parabolicCylinderAiryA (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      (∑ m ∈ Finset.range (2*s+1),
      parabolicCylinderAiryBeta m*(parabolicCylinderPhi u)^(6*(2*s-m))*(parabolicCylinderOlverU
          (2*s-m)).eval (parabolicCylinderInverseZeta u))/u^(3*s+0))

/-- The coefficient `Bₛ(ζ)` of the Airy-type expansions (DLMF 12.10.42), defined as the limit as `u
→ ζ`, `u ≠ ζ`, of `-u^{-3s-2} ∑_{m=0}^{2s+1} αₘ amplitude(u)^{6(2s+1-m)} u_{2s+1-m}(t(u))`;
  existence of the
limit is `parabolicCylinderAiryB_limit`. -/
@[expose,
  dlmf 12.10.E42]
def parabolicCylinderAiryB (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      -(∑ m ∈ Finset.range (2*s+1+1),
      parabolicCylinderAiryAlpha m*(parabolicCylinderPhi u)^(6*(2*s+1-m))*(parabolicCylinderOlverU
          (2*s+1-m)).eval
      (parabolicCylinderInverseZeta u))/u^(3*s+2))

/-- The coefficient `Cₛ(ζ)` of the Airy-type expansions of the derivatives (DLMF 12.10.46), defined
as the limit as `u → ζ`, `u ≠ ζ`, of `-u^{-3s-1} ∑_{m=0}^{2s+1} βₘ amplitude(u)^{6(2s+1-m)}
v_{2s+1-m}(t(u))`; existence of the limit is `parabolicCylinderAiryC_limit`. -/
@[expose,
  dlmf 12.10.E46]
def parabolicCylinderAiryC (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      -(∑ m ∈ Finset.range (2*s+1+1),
      parabolicCylinderAiryBeta m*(parabolicCylinderPhi u)^(6*(2*s+1-m))*(parabolicCylinderOlverV
          (2*s+1-m)).eval
      (parabolicCylinderInverseZeta u))/u^(3*s+1))

/-- The coefficient `Dₛ(ζ)` of the Airy-type expansions of the derivatives (DLMF 12.10.46), defined
as the limit as `u → ζ`, `u ≠ ζ`, of `u^{-3s} ∑_{m=0}^{2s} αₘ amplitude(u)^{6(2s-m)}
  v_{2s-m}(t(u))`;
existence of the limit is `parabolicCylinderAiryD_limit`. -/
@[expose,
  dlmf 12.10.E46]
def parabolicCylinderAiryD (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      (∑ m ∈ Finset.range (2*s+1),
      parabolicCylinderAiryAlpha m*(parabolicCylinderPhi u)^(6*(2*s-m))*(parabolicCylinderOlverV
          (2*s-m)).eval (parabolicCylinderInverseZeta u))/u^(3*s+0))

namespace CylinderTurningPoint

/-! ### Analyticity at the turning point -/

/-- The left endpoint of the turning-point interval is negative. -/
private lemma cylinderTurningPoint_left_lt_zero :
    -(3 * π / 4) ^ (2 / 3 : ℝ) < (0 : ℝ) := by
  have : 0 < (3 * π / 4) ^ (2 / 3 : ℝ) := by positivity
  linarith

/-- The inverse turning coordinate sends zero to one. -/
private lemma inverseZeta_at_zero : parabolicCylinderInverseZeta 0 = 1 := by
  rw [← CylinderTurningPoint.inverse_zeta (show (-1 : ℝ) < 1 by norm_num)]
  simp [parabolicCylinderZeta, CylinderTurningPoint.xi_one]

/-- The inverse turning coordinate is analytic at the turning point. -/
private lemma analyticAt_inverseZeta_zero :
    AnalyticAt ℝ parabolicCylinderInverseZeta 0 ∧ HasDerivAt parabolicCylinderInverseZeta ((2 : ℝ) ^
        (-1 / 3 : ℝ)) 0 := by
  have hp : AnalyticAt ℝ (fun s : ℝ => s + 1) 1 := analyticAt_id.add analyticAt_const
  obtain ⟨g, hga, hD, hg1, _, hgr⟩ :=
    DoubleZeroSqrt.exists_analytic_inverse_airyCoord hp (by norm_num : (0 : ℝ) < 1 + 1)
  have he : g =ᶠ[𝓝 0] parabolicCylinderInverseZeta := by
    have hg := hg1 ▸ hga.continuousAt.tendsto
    filter_upwards [hgr, hg.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)),
      Ioi_mem_nhds cylinderTurningPoint_left_lt_zero] with ζ h1 h2 h3
    refine (parabolicCylinderInverseZeta_spec h3).2.2 (g ζ) h2 ?_
    rw [CylinderTurningPoint.eq_airyCoord (le_of_lt h2), h1]
  refine ⟨hga.congr he, ?_⟩
  convert hD.congr_of_eventuallyEq he.symm using 1
  norm_num

/-- The inverse coordinate has derivative equal to the squared amplitude. -/
private lemma inverseZeta_deriv_eq_phi_sq {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    deriv parabolicCylinderInverseZeta ζ = parabolicCylinderPhi ζ ^ 2 := by
  by_cases hz : ζ = 0
  · subst ζ
    rw [analyticAt_inverseZeta_zero.2.deriv, parabolicCylinderPhi, ite_eq_left rfl, ←
        Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · obtain ⟨d, hd, he, hD⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
    have hB : ζ / (parabolicCylinderInverseZeta ζ ^ 2 - 1) = (d ^ 2)⁻¹ := by
      rw [← he]
      field_simp [hd.ne', hz]
    rw [hD.deriv, parabolicCylinderPhi, ite_eq_right hz, hB, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ (d ^ 2)⁻¹), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by
        norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hd.le]

/-- The amplitude is positive throughout the turning interval. -/
private lemma parabolicCylinderPhi_pos {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) : 0 <
    parabolicCylinderPhi ζ := by
  by_cases hz : ζ = 0
  · subst ζ
    rw [parabolicCylinderPhi, ite_eq_left rfl]
    exact Real.rpow_pos_of_pos (by norm_num) _
  · obtain ⟨d, hd, he, _⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
    have hB : ζ / (parabolicCylinderInverseZeta ζ ^ 2 - 1) = (d ^ 2)⁻¹ := by
      rw [← he]
      field_simp [hd.ne', hz]
    rw [parabolicCylinderPhi, ite_eq_right hz, hB]
    positivity

/-- The amplitude is analytic at the turning point. -/
private lemma analyticAt_phi_zero : AnalyticAt ℝ parabolicCylinderPhi 0 := by
  have ht := analyticAt_inverseZeta_zero.1.deriv
  have hpos : 0 < deriv parabolicCylinderInverseZeta 0 :=
      by rw [analyticAt_inverseZeta_zero.2.deriv]; positivity
  have h := ht.dblZero_rpow_const hpos (1 / 2 : ℝ)
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds cylinderTurningPoint_left_lt_zero] with ζ hζ
  rw [inverseZeta_deriv_eq_phi_sq hζ, ← Real.sqrt_eq_rpow, Real.sqrt_sq (parabolicCylinderPhi_pos
      hζ).le]

/-- The fourth power of the amplitude cancels the quadratic turning factor. -/
private lemma phi_four_mul_quadratic_eq {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    parabolicCylinderPhi ζ ^ 4 * (parabolicCylinderInverseZeta ζ ^ 2 - 1) = ζ := by
  by_cases hz : ζ = 0
  · simp [hz, inverseZeta_at_zero]
  · obtain ⟨d, hd, he, _⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
    have hB : ζ / (parabolicCylinderInverseZeta ζ ^ 2 - 1) = (d ^ 2)⁻¹ := by
      rw [← he]
      field_simp [hd.ne', hz]
    rw [parabolicCylinderPhi, ite_eq_right hz, hB, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ (d ^ 2)⁻¹), show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
      Real.rpow_one, ← he]
    field_simp [hd.ne']

/-- The squared amplitude gives the derivative of the inverse coordinate. -/
private lemma hasDerivAt_inverseZeta_phi_sq {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    HasDerivAt parabolicCylinderInverseZeta (parabolicCylinderPhi ζ ^ 2) ζ := by
  rw [← inverseZeta_deriv_eq_phi_sq hζ]
  by_cases hz : ζ = 0
  · subst ζ
    exact analyticAt_inverseZeta_zero.1.differentiableAt.hasDerivAt
  · obtain ⟨_, _, _, h⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
    exact h.differentiableAt.hasDerivAt

/-- The amplitude is differentiable on the turning interval. -/
private lemma differentiableAt_phi {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    DifferentiableAt ℝ parabolicCylinderPhi ζ := by
  by_cases hz : ζ = 0
  · exact hz ▸ analyticAt_phi_zero.differentiableAt
  obtain ⟨d, hd, he, hD⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
  have he' : parabolicCylinderInverseZeta ζ ^ 2 - 1 ≠ 0 := by
    rw [← he]
    exact mul_ne_zero (pow_ne_zero _ hd.ne') hz
  have hB : ζ / (parabolicCylinderInverseZeta ζ ^ 2 - 1) = (d ^ 2)⁻¹ := by
    rw [← he]
    field_simp [hd.ne', hz]
  have hD' := (hasDerivAt_id ζ).div ((hD.pow 2).sub_const 1) he'
  have hB0 : 0 < ζ / (parabolicCylinderInverseZeta ζ ^ 2 - 1) := by rw [hB]; positivity
  have hamplitude := hD'.rpow_const (p := 1 / 4) (Or.inl hB0.ne')
  refine hamplitude.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with u hu
  simp [parabolicCylinderPhi, hu]

/-- Potential in the Airy normal form. -/
private def airyTurningPotential (ζ : ℝ) : ℝ :=
  parabolicCylinderAiryChi ζ ^ 2 - deriv parabolicCylinderAiryChi ζ

/-- The transformed potential is analytic at zero. -/
private lemma analyticAt_airyTurningPotential_zero : AnalyticAt ℝ airyTurningPotential 0 := by
  have ha := analyticAt_phi_zero
  have hn := (parabolicCylinderPhi_pos cylinderTurningPoint_left_lt_zero).ne'
  have hχ : AnalyticAt ℝ parabolicCylinderAiryChi 0 := ha.deriv.div ha hn
  exact (hχ.pow 2).sub hχ.deriv

/-- The logarithmic derivative of the amplitude is the Airy correction χ. -/
private lemma parabolicCylinderPhi_deriv_eq_chi_mul {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    deriv parabolicCylinderPhi ζ = parabolicCylinderAiryChi ζ * parabolicCylinderPhi ζ := by
  unfold parabolicCylinderAiryChi
  exact (div_mul_cancel₀ _ (parabolicCylinderPhi_pos hζ).ne').symm

/-- Multiplication by the squared coordinate clears the potential denominator. -/
private lemma airyTurningPotential_mul_sq {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) :
    ζ ^ 2 * airyTurningPotential ζ =
      5 / 16 - parabolicCylinderPhi ζ ^ 12 * (3 * parabolicCylinderInverseZeta ζ ^ 2 + 2) / 4 := by
  let t := parabolicCylinderInverseZeta
  let amplitude := parabolicCylinderPhi
  let χ := parabolicCylinderAiryChi
  have hD₁ := hasDerivAt_inverseZeta_phi_sq hζ
  have hD₂ : HasDerivAt amplitude (χ ζ * amplitude ζ) ζ := by
    rw [← parabolicCylinderPhi_deriv_eq_chi_mul hζ]
    exact (differentiableAt_phi hζ).hasDerivAt
  have hd := ((hD₁.mul (hD₂.pow 6)).const_mul 2).const_sub 1
  have hDen : HasDerivAt (fun u : ℝ => 4 * u) 4 ζ := by
    simpa using (hasDerivAt_id ζ).const_mul 4
  have he : χ =ᶠ[𝓝 ζ] fun u => (1 - 2 * t u * amplitude u ^ 6) / (4 * u) := by
    filter_upwards [Ioi_mem_nhds hζ, isOpen_ne.mem_nhds hz] with u hu hu0
    exact parabolicCylinderAiryChi_formula hu hu0
  have hd' := (hd.div hDen (mul_ne_zero (by norm_num) hz)).congr_of_eventuallyEq
    (f₁ := χ) (by
      filter_upwards [he] with u hu
      simpa only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, t, mul_assoc] using hu)
  have heχ := hd'.deriv
  have h1 : ζ * χ ζ = (1 - 2 * t ζ * amplitude ζ ^ 6) / 4 := by
    rw [show χ ζ = _ from parabolicCylinderAiryChi_formula hζ hz]
    dsimp only [t, amplitude]
    field_simp [hz]
  have hamplitude4 := phi_four_mul_quadratic_eq hζ
  have h2 : ζ * amplitude ζ ^ 8 = amplitude ζ ^ 12 * (t ζ ^ 2 - 1) := by
    calc
      _ = (amplitude ζ ^ 4 * (t ζ ^ 2 - 1)) * amplitude ζ ^ 8 := (congrArg (· * amplitude ζ ^ 8)
        hamplitude4).symm
      _ = _ := by ring
  have hdd : ζ ^ 2 * deriv χ ζ =
      -(ζ * amplitude ζ ^ 8) / 2 - 3 * t ζ * amplitude ζ ^ 6 * (ζ * χ ζ) - (1 - 2 * t ζ * amplitude
        ζ ^ 6) / 4 := by
    rw [heχ]
    simp only [t, amplitude, Pi.mul_apply, Pi.pow_apply]
    field_simp [hz]
    ring
  change ζ ^ 2 * (χ ζ ^ 2 - deriv χ ζ) = _
  calc
    _ = (ζ * χ ζ) ^ 2 - ζ ^ 2 * deriv χ ζ := by ring
    _ = _ := by rw [hdd, h1, h2]; dsimp only [amplitude, t]; ring

/-! ### Recurrence for the scaled Olver polynomials -/

/-- Olver polynomial evaluated at the inverse turning coordinate and weighted by Φ^(6s). -/
private def turningNumerator (s : ℕ) (ζ : ℝ) : ℝ :=
  parabolicCylinderPhi ζ ^ (6 * s) * (parabolicCylinderOlverU s).eval (parabolicCylinderInverseZeta
      ζ)

/-- Shifted Euler differential operator in the turning coordinate. -/
private def turningEuler (c : ℝ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ζ * deriv f ζ - c * f ζ

/-- Each numerator is differentiable on the turning interval. -/
private lemma differentiableAt_turningNumerator {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (n : ℕ) :
    DifferentiableAt ℝ (turningNumerator n) ζ :=
  ((differentiableAt_phi hζ).pow _).mul
    (((parabolicCylinderOlverU n).hasDerivAt _).differentiableAt.comp ζ
      (hasDerivAt_inverseZeta_phi_sq hζ).differentiableAt)

/-- The numerators are analytic at zero. -/
private lemma analyticAt_turningNumerator_zero (s : ℕ) :
    AnalyticAt ℝ (turningNumerator s) 0 :=
  (analyticAt_phi_zero.pow _).mul
    (analyticAt_inverseZeta_zero.1.aeval_polynomial (parabolicCylinderOlverU s))

/-- The leading numerator is constant one. -/
private lemma turningNumerator_zero_coeff : turningNumerator 0 = 1 := by
  funext ζ
  simp [turningNumerator, parabolicCylinderOlverU, parabolicCylinderOlverPair]

/-! ### Vanishing orders at the turning point -/

/-- Euler differentiation of a weighted polynomial in the inverse coordinate. -/
private lemma turningEuler_pow_mul_eval {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ)
    (hz : ζ ≠ 0) (k : ℕ) (P : Polynomial ℝ) :
    turningEuler (3 * k / 2) (fun u => parabolicCylinderPhi u ^ (6 * k) * P.eval
        (parabolicCylinderInverseZeta u)) ζ =
      parabolicCylinderPhi ζ ^ (6 * (k + 1)) *
        (((X ^ 2 - 1) * derivative P - C (3 * (k : ℝ)) * X * P).eval (parabolicCylinderInverseZeta
            ζ)) := by
  let t := parabolicCylinderInverseZeta
  let amplitude := parabolicCylinderPhi
  let χ := parabolicCylinderAiryChi
  have hP := (P.hasDerivAt (t ζ)).comp ζ (hasDerivAt_inverseZeta_phi_sq hζ)
  have hD₂ : HasDerivAt amplitude (χ ζ * amplitude ζ) ζ := by
    rw [← parabolicCylinderPhi_deriv_eq_chi_mul hζ]
    exact (differentiableAt_phi hζ).hasDerivAt
  have hdp : HasDerivAt (fun u => amplitude u ^ (6 * k)) ((6 * k : ℝ) * χ ζ * amplitude ζ ^ (6 * k))
    ζ := by
    refine (hD₂.fun_pow (6 * k)).congr_deriv ?_
    cases k with
    | zero => simp
    | succ k =>
      have hN : 1 ≤ 6 * (k + 1) := by omega
      calc
        _ = ((6 * (k + 1) : ℕ) : ℝ) * χ ζ * (amplitude ζ ^ (6 * (k + 1) - 1) * amplitude ζ) := by
          ring
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hN]; push_cast; ring
  change ζ * deriv (fun u => amplitude u ^ (6 * k) * P.eval (t u)) ζ - _ = _
  have h := (hdp.mul hP).congr_of_eventuallyEq
    (f₁ := fun u => amplitude u ^ (6 * k) * P.eval (t u)) (Eventually.of_forall fun _ => rfl)
  rw [h.deriv]
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C]
  have h1 : ζ * χ ζ = (1 - 2 * t ζ * amplitude ζ ^ 6) / 4 := by
    rw [show χ ζ = _ from parabolicCylinderAiryChi_formula hζ hz]
    dsimp only [t, amplitude]
    field_simp
  have hamplitude4 := phi_four_mul_quadratic_eq hζ
  have h2 : ζ * amplitude ζ ^ 2 = amplitude ζ ^ 6 * (t ζ ^ 2 - 1) := by
    calc
      _ = (amplitude ζ ^ 4 * (t ζ ^ 2 - 1)) * amplitude ζ ^ 2 := (congrArg (· * amplitude ζ ^ 2)
        hamplitude4).symm
      _ = _ := by ring
  rw [show 6 * (k + 1) = 6 * k + 6 by omega, pow_add]
  dsimp only [t, amplitude] at h1 h2 ⊢
  linear_combination (6 * k : ℝ) * parabolicCylinderPhi ζ ^ (6 * k) * P.eval
      (parabolicCylinderInverseZeta ζ) * h1 +
    parabolicCylinderPhi ζ ^ (6 * k) * (derivative P).eval (parabolicCylinderInverseZeta ζ) * h2

/-- Action of the shifted Euler operator on a numerator. -/
private lemma turningEuler_turningNumerator {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) (k : ℕ) :
    turningEuler (3 * k / 2) (turningNumerator k) ζ =
      parabolicCylinderPhi ζ ^ (6 * (k + 1)) * ((parabolicCylinderOlverPair k).2).eval
          (parabolicCylinderInverseZeta ζ) := by
  change turningEuler (3 * k / 2)
    (fun u => parabolicCylinderPhi u ^ (6 * k) * (parabolicCylinderOlverU k).eval
        (parabolicCylinderInverseZeta u)) ζ = _
  rw [turningEuler_pow_mul_eval hζ hz]
  rcases k with _ | k
  · simp [parabolicCylinderOlverPair, parabolicCylinderOlverU]
  · have h := (parabolicCylinderOlverU_spec k).1
    rw [Nat.cast_succ, h, parabolicCylinderOlverR]

/-- Successive numerators satisfy the transformed second-order recurrence. -/
private lemma turningNumerator_recurrence {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) (k : ℕ) :
    2 * turningEuler (3 * ((k + 1 : ℕ) : ℝ) / 2) (turningNumerator (k + 1)) ζ =
      turningEuler (3 * ((k + 1 : ℕ) : ℝ) / 2) (turningEuler (3 * k / 2) (turningNumerator k)) ζ +
        (5 / 16 - ζ ^ 2 * airyTurningPotential ζ) * turningNumerator k ζ := by
  let t := parabolicCylinderInverseZeta
  let amplitude := parabolicCylinderPhi
  let r := (parabolicCylinderOlverPair k).2
  have he : turningEuler (3 * k / 2) (turningNumerator k) =ᶠ[𝓝 ζ]
      fun u => amplitude u ^ (6 * (k + 1)) * r.eval (t u) := by
    filter_upwards [Ioi_mem_nhds hζ, isOpen_ne.mem_nhds hz] with u hu hu'
    exact turningEuler_turningNumerator hu hu' k
  have hh : turningEuler (3 * ((k + 1 : ℕ) : ℝ) / 2) (turningEuler (3 * k / 2) (turningNumerator k))
    ζ =
      turningEuler (3 * ((k + 1 : ℕ) : ℝ) / 2) (fun u => amplitude u ^ (6 * (k + 1)) * r.eval (t u))
        ζ := by
    change ζ * deriv (turningEuler (3 * k / 2) (turningNumerator k)) ζ -
      (3 * ((k + 1 : ℕ) : ℝ) / 2) * turningEuler (3 * k / 2) (turningNumerator k) ζ = _
    rw [he.deriv_eq, he.eq_of_nhds]
    rfl
  rw [turningEuler_turningNumerator hζ hz (k + 1), hh, airyTurningPotential_mul_sq hζ hz]
  have hPair : (parabolicCylinderOlverPair (k + 1)).2 =
      C (1 / 8 : ℝ) * (C 3 * X ^ 2 + C 2) * (parabolicCylinderOlverPair k).1 -
        C (3 / 2 * (k + 1 : ℝ)) * X * (parabolicCylinderOlverPair k).2 +
        C (1 / 2 : ℝ) * (X ^ 2 - 1) * derivative (parabolicCylinderOlverPair k).2 := rfl
  rw [turningEuler_pow_mul_eval hζ hz, hPair]
  simp only [turningNumerator, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C, r,
    parabolicCylinderOlverU, Nat.cast_add, Nat.cast_one]
  rw [show 6 * (k + 1 + 1) = 6 * k + 12 by omega, pow_add]
  ring

/-! ### Convolution with the Airy coefficients -/

/-- The leading Airy α coefficient equals one. -/
private lemma parabolicCylinderAiryAlpha_zero : parabolicCylinderAiryAlpha 0 = 1 := by
  norm_num [parabolicCylinderAiryAlpha]

/-- The leading Airy β coefficient equals one. -/
private lemma parabolicCylinderAiryBeta_zero : parabolicCylinderAiryBeta 0 = 1 := by
  norm_num [parabolicCylinderAiryBeta, parabolicCylinderAiryAlpha_zero]

/-- The shifted factor in the Airy recurrence does not vanish. -/
private lemma airySix_mul_ne {m : ℕ} (a : ℤ) (ha : ¬ a % 6 = 0) : (6 * (m : ℝ) + a) ≠ 0 := by
  exact_mod_cast (show (6 * (m : ℤ) + a) ≠ 0 by omega)

/-- Successive α coefficients are related by a rational factor. -/
private lemma parabolicCylinderAiryAlpha_succ (m : ℕ) :
    parabolicCylinderAiryAlpha (m + 1) = ((6 * (m : ℝ) + 1) * (6 * m + 5)) / (48 * (m + 1)) *
        parabolicCylinderAiryAlpha m := by
  let f := fun j : ℕ => 2 * (m : ℝ) + 1 + 2 * j
  let P := ∏ j ∈ Finset.range (2 * m), f j
  have hP : (∏ j ∈ Finset.range (2 * (m + 1)), f (j + 1)) * (2 * (m : ℝ) + 1) =
      P * (6 * m + 1) * (6 * m + 3) * (6 * m + 5) := by
    rw [← show f 0 = 2 * (m : ℝ) + 1 by simp [f], ← Finset.prod_range_succ']
    rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [P, f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hQ : (∏ j ∈ Finset.range (2 * (m + 1)), f (j + 1)) =
      3 * P * (6 * m + 1) * (6 * m + 5) := by
    apply mul_right_cancel₀ (show 2 * (m : ℝ) + 1 ≠ 0 by positivity)
    linear_combination hP
  unfold parabolicCylinderAiryAlpha
  show (∏ j ∈ Finset.range (2 * (m + 1)), (2 * ((m + 1 : ℕ) : ℝ) + 1 + 2 * j)) /
    (((m + 1).factorial : ℝ) * 144 ^ (m + 1)) = _ * (P / ((m.factorial : ℝ) * 144 ^ m))
  have hp (j : ℕ) : 2 * ((m + 1 : ℕ) : ℝ) + 1 + 2 * j = f (j + 1) := by
    push_cast
    dsimp [f]
    push_cast
    ring
  have hh : (∏ j ∈ Finset.range (2 * (m + 1)), (2 * ((m + 1 : ℕ) : ℝ) + 1 + 2 * j)) =
      ∏ j ∈ Finset.range (2 * (m + 1)), f (j + 1) := Finset.prod_congr rfl fun j _ => hp j
  rw [hh, hQ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (144 : ℝ)]
  field_simp
  ring

/-- First-order relation between successive α and β coefficients. -/
private lemma airyAlpha_sub_beta_succ (m : ℕ) :
    parabolicCylinderAiryAlpha (m + 1) - parabolicCylinderAiryBeta (m + 1) =
      (1 / 4 - 3 * (m : ℝ) / 2) * parabolicCylinderAiryBeta m := by
  have h1 : (6 * (m : ℝ) - 1) ≠ 0 := by
    simpa [sub_eq_add_neg] using airySix_mul_ne (m := m) (-1) (by decide)
  have h5 : 6 * (m : ℝ) + 5 ≠ 0 := by positivity
  simp only [parabolicCylinderAiryBeta, parabolicCylinderAiryAlpha_succ, Nat.cast_add, Nat.cast_one]
  rw [show 6 * ((m : ℝ) + 1) - 1 = 6 * m + 5 by ring]
  field_simp [h1, h5]
  ring

/-- Companion first-order relation between successive β and α coefficients. -/
private lemma airyBeta_sub_alpha_succ (m : ℕ) :
    parabolicCylinderAiryBeta (m + 1) - parabolicCylinderAiryAlpha (m + 1) =
      -(1 / 4 + 3 * (m : ℝ) / 2) * parabolicCylinderAiryAlpha m := by
  have h5 : 6 * (m : ℝ) + 5 ≠ 0 := by positivity
  simp only [parabolicCylinderAiryBeta, parabolicCylinderAiryAlpha_succ, Nat.cast_add, Nat.cast_one]
  rw [show 6 * ((m : ℝ) + 1) - 1 = 6 * m + 5 by ring]
  field_simp [h5]
  ring

/-- Weighted successor identity for the Airy α sequence. -/
private lemma airyAlpha_succ_mul_index (m : ℕ) :
    3 * ((m : ℝ) + 1) * parabolicCylinderAiryAlpha (m + 1) =
      (-((3 * (m : ℝ) / 2) ^ 2) - 3 * m / 2 + 5 / 16) * parabolicCylinderAiryBeta m := by
  have h1 : (6 * (m : ℝ) - 1) ≠ 0 := by
    simpa [sub_eq_add_neg] using airySix_mul_ne (m := m) (-1) (by decide)
  simp only [parabolicCylinderAiryBeta, parabolicCylinderAiryAlpha_succ]
  have h1' : -1 + (m : ℝ) * 6 ≠ 0 := by
    convert h1 using 1
    ring
  field_simp [h1, h1']
  ring_nf
  field_simp [h1']
  ring

/-- Weighted successor identity for the Airy β sequence. -/
private lemma airyBeta_succ_mul_index (m : ℕ) :
    3 * ((m : ℝ) + 1) * parabolicCylinderAiryBeta (m + 1) =
      (-((3 * (m : ℝ) / 2) ^ 2) - 3 * m - 7 / 16) * parabolicCylinderAiryAlpha m := by
  have h5 : 6 * (m : ℝ) + 5 ≠ 0 := by positivity
  simp only [parabolicCylinderAiryBeta, parabolicCylinderAiryAlpha_succ, Nat.cast_add, Nat.cast_one]
  rw [show 6 * ((m : ℝ) + 1) - 1 = 6 * m + 5 by ring]
  field_simp [h5]
  ring

/-- Exponent associated with a turning series index. -/
private def airyIndex (k : ℕ) : ℝ := 3 * k / 2

/-- Turning exponents add under convolution. -/
private lemma airyIndex_add (n m : ℕ) : airyIndex (n + m) = airyIndex n + airyIndex m := by
  simp only [airyIndex, Nat.cast_add]
  ring

/-- Finite convolution identity coupling adjacent indices in the Euler recurrence. -/
private lemma turningConvolutionIdentity (a b v d e : ℕ → ℝ) (q u w : ℝ)
    (h0 : a 0 = b 0) (hd0 : d 0 = 0)
    (hder : ∀ m, b m * (2 * airyIndex m + u + w - 3 / 2) + 2 * (a (m + 1) - b (m + 1)) = 0)
    (hval : ∀ m, b m * (5 / 16 - (airyIndex m + u) * (airyIndex m + w)) -
      2 * airyIndex (m + 1) * a (m + 1) = 0)
    (hrec : ∀ j, 2 * (d (j + 1) - airyIndex (j + 1) * v (j + 1)) =
      e j - (2 * airyIndex j + 3 / 2) * d j +
        (airyIndex j * (airyIndex j + 3 / 2) + 5 / 16 - q) * v j)
    (n : ℕ) :
    (∑ m ∈ Finset.range (n + 2), a m * (2 * (d (n + 1 - m) - airyIndex (n + 1) * v (n + 1 - m)))) =
      ∑ m ∈ Finset.range (n + 1), b m * (e (n - m) - (2 * airyIndex n + u + w) * d (n - m) +
        ((airyIndex n + u) * (airyIndex n + w) - q) * v (n - m)) := by
  let L := fun m => a m * (2 * (d (n + 1 - m) - airyIndex (n + 1) * v (n + 1 - m)))
  let R := fun m => b m * (e (n - m) - (2 * airyIndex n + u + w) * d (n - m) +
    ((airyIndex n + u) * (airyIndex n + w) - q) * v (n - m))
  let T := fun m => 2 * (a m - b m) * (d (n + 1 - m) - airyIndex (n + 1 - m) * v (n + 1 - m)) -
    2 * airyIndex m * a m * v (n + 1 - m)
  have hzero : T 0 = 0 := by simp [T, airyIndex, h0]
  have hend : L (n + 1) = T (n + 1) := by simp [L, T, airyIndex, hd0]; ring
  have hterm (m : ℕ) (hm : m ∈ Finset.range (n + 1)) : L m = R m + (T m - T (m + 1)) := by
    have hm' : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    let j := n - m
    have hj : n = j + m := (Nat.sub_add_cancel hm').symm
    have hI : airyIndex n = airyIndex j + airyIndex m := by nth_rw 1 [hj]; exact airyIndex_add _ _
    have hI' : airyIndex (n + 1) = airyIndex (j + 1) + airyIndex m := by
      nth_rw 1 [hj, show j + m + 1 = (j + 1) + m by omega]
      exact airyIndex_add _ _
    have hIx : airyIndex (j + 1) = airyIndex j + 3 / 2 := by rw [airyIndex_add]; norm_num
      [airyIndex]
    have hN : n + 1 - m = j + 1 := by dsimp [j]; omega
    have hN' : n + 1 - (m + 1) = j := by dsimp [j]; omega
    dsimp only [L, R, T]
    rw [hN, hN', hI, hI']
    change a m * (2 * (d (j + 1) - (airyIndex (j + 1) + airyIndex m) * v (j + 1))) = _
    have hr := hrec j
    rw [hIx] at hr ⊢
    linear_combination b m * hr + (d j - airyIndex j * v j) * hder m + v j * hval m
  have hs (N : ℕ) : ∑ m ∈ Finset.range N, (T m - T (m + 1)) = T 0 - T N := by
    induction N with
    | zero => simp
    | succ N hN => rw [Finset.sum_range_succ, hN]; ring
  change (∑ m ∈ Finset.range (n + 2), L m) = ∑ m ∈ Finset.range (n + 1), R m
  rw [Finset.sum_range_succ, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hs, hzero, hend]
  ring

/-- Convolution of a coefficient sequence with the turning numerators. -/
private def turningConvolution (a : ℕ → ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), a m * turningNumerator (n - m) ζ

/-- Second-order shifted Euler operator. -/
private def turningSecondEuler (a b : ℝ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ζ ^ 2 * deriv (deriv f) ζ + (1 - a - b) * ζ * deriv f ζ + a * b * f ζ

/-- The Euler operator distributes over the numerator convolution. -/
private lemma turningEuler_convolution (a : ℕ → ℝ) (n : ℕ) (c : ℝ) {ζ : ℝ}
    (h : ∀ j, DifferentiableAt ℝ (turningNumerator j) ζ) :
    turningEuler c (turningConvolution a n) ζ =
      ∑ m ∈ Finset.range (n + 1), a m * turningEuler c (turningNumerator (n - m)) ζ := by
  have hd m := (h (n - m)).const_mul (a m)
  unfold turningEuler turningConvolution
  rw [deriv_fun_sum fun m _ => hd m]
  simp only [deriv_const_mul_field', Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The second-order operator distributes over the numerator convolution. -/
private lemma turningSecondEuler_convolution (a : ℕ → ℝ) (n : ℕ) (c d : ℝ) {ζ : ℝ}
    (h : ∀ᶠ u in 𝓝 ζ, ∀ j, AnalyticAt ℝ (turningNumerator j) u) :
    turningSecondEuler c d (turningConvolution a n) ζ =
      ∑ m ∈ Finset.range (n + 1), a m * turningSecondEuler c d (turningNumerator (n - m)) ζ := by
  have he : deriv (turningConvolution a n) =ᶠ[𝓝 ζ]
      fun u => ∑ m ∈ Finset.range (n + 1), a m * deriv (turningNumerator (n - m)) u := by
    filter_upwards [h] with u hu
    unfold turningConvolution
    rw [deriv_fun_sum fun m _ => ((hu (n - m)).differentiableAt).const_mul (a m)]
    simp only [deriv_const_mul_field']
  have hd m := ((h.self_of_nhds (n - m)).deriv.differentiableAt).const_mul (a m)
  unfold turningSecondEuler
  rw [he.deriv_eq, he.eq_of_nhds, deriv_fun_sum fun m _ => hd m]
  unfold turningConvolution
  simp only [deriv_const_mul_field', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Each numerator convolution is analytic at zero. -/
private lemma analyticAt_turningConvolution_zero (a : ℕ → ℝ) (n : ℕ) :
    AnalyticAt ℝ (turningConvolution a n) 0 :=
  Finset.analyticAt_fun_sum _ fun m _ =>
    (analyticAt_const (v := a m)).mul (analyticAt_turningNumerator_zero (n - m))

/-- Two successive Euler shifts give the second-order operator. -/
private lemma turningEuler_comp_eq_second (a b : ℝ) {f : ℝ → ℝ} {ζ : ℝ}
    (hf : DifferentiableAt ℝ f ζ) (hf' : DifferentiableAt ℝ (deriv f) ζ) :
    turningEuler a (turningEuler b f) ζ = turningSecondEuler a b f ζ := by
  have hd := ((hasDerivAt_id ζ).mul hf'.hasDerivAt).sub (hf.hasDerivAt.const_mul b)
  have he := hd.congr_of_eventuallyEq (f₁ := turningEuler b f) (Eventually.of_forall fun _ => rfl)
  unfold turningSecondEuler turningEuler
  have hh : deriv (fun u => u * deriv f u - b * f u) ζ = _ := he.deriv
  rw [hh]
  simp only [id_eq]
  ring

/-- All numerators are analytic in a common neighborhood of zero. -/
private lemma eventually_analyticAt_turningNumerator :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ j, AnalyticAt ℝ (turningNumerator j) u := by
  filter_upwards [analyticAt_phi_zero.eventually_analyticAt,
    analyticAt_inverseZeta_zero.1.eventually_analyticAt] with u hu hv j
  exact (hu.pow _).mul (hv.aeval_polynomial _)

/-- Local Euler recurrence for convolutions satisfying the coefficient identities. -/
private lemma turningConvolution_recurrence {a b : ℕ → ℝ} {δ ε : ℝ}
    (h0 : a 0 = b 0)
    (hder : ∀ m, b m * (2 * airyIndex m + δ + ε - 3 / 2) + 2 * (a (m + 1) - b (m + 1)) = 0)
    (hval : ∀ m, b m * (5 / 16 - (airyIndex m + δ) * (airyIndex m + ε)) -
      2 * airyIndex (m + 1) * a (m + 1) = 0)
    (n : ℕ) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℝ),
      2 * turningEuler (airyIndex (n + 1)) (turningConvolution a (n + 1)) ζ =
        turningSecondEuler (airyIndex n + δ) (airyIndex n + ε) (turningConvolution b n) ζ -
          ζ ^ 2 * airyTurningPotential ζ * turningConvolution b n ζ := by
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds cylinderTurningPoint_left_lt_zero),
    self_mem_nhdsWithin, nhdsWithin_le_nhds eventually_analyticAt_turningNumerator,
    nhdsWithin_le_nhds analyticAt_phi_zero.eventually_analyticAt,
    nhdsWithin_le_nhds analyticAt_inverseZeta_zero.1.eventually_analyticAt] with ζ hζ hz hA
      hamplitude ht
  let v := fun j => turningNumerator j ζ
  let d := fun j => ζ * deriv (turningNumerator j) ζ
  let e := fun j => ζ ^ 2 * deriv (deriv (turningNumerator j)) ζ + ζ * deriv (turningNumerator j) ζ
  let q := ζ ^ 2 * airyTurningPotential ζ
  have hRec j : 2 * (d (j + 1) - airyIndex (j + 1) * v (j + 1)) =
      e j - (2 * airyIndex j + 3 / 2) * d j +
        (airyIndex j * (airyIndex j + 3 / 2) + 5 / 16 - q) * v j := by
    have hh := turningNumerator_recurrence hζ hz j
    rw [turningEuler_comp_eq_second _ _ (hA j).differentiableAt (hA j).deriv.differentiableAt] at hh
    simp only [d, v, e, airyIndex, q, turningEuler, turningSecondEuler, Nat.cast_add, Nat.cast_one]
      at hh ⊢
    convert hh using 1
    ring
  have hh := turningConvolutionIdentity a b v d e q δ ε h0 (by simp [d,
    turningNumerator_zero_coeff])
    hder hval hRec n
  have h' : ∀ᶠ u in 𝓝 ζ, ∀ j, AnalyticAt ℝ (turningNumerator j) u := by
    filter_upwards [hamplitude.eventually_analyticAt, ht.eventually_analyticAt] with u hu hv j
    exact (hu.pow _).mul (hv.aeval_polynomial _)
  rw [turningEuler_convolution _ _ _ (fun j => (hA j).differentiableAt),
    turningSecondEuler_convolution _ _ _ _ h', Finset.mul_sum]
  unfold turningConvolution
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ m ∈ Finset.range (n + 2), a m * (2 * (d (n + 1 - m) - airyIndex (n + 1) * v (n + 1 - m)))
      := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [turningEuler, d, v]
      ring
    _ = _ := by
      rw [hh]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [turningSecondEuler, d, e, v, q]
      ring

/-- Local recurrence for the Airy α convolution. -/
private lemma turningConvolution_alpha_recurrence (n : ℕ) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℝ),
      2 * turningEuler (airyIndex (n + 1)) (turningConvolution parabolicCylinderAiryAlpha (n + 1)) ζ
          =
        turningSecondEuler (airyIndex n) (airyIndex n + 1) (turningConvolution
            parabolicCylinderAiryBeta n) ζ -
          ζ ^ 2 * airyTurningPotential ζ * turningConvolution parabolicCylinderAiryBeta n ζ := by
  simpa only [add_zero] using turningConvolution_recurrence (δ := 0) (ε := 1)
    (parabolicCylinderAiryAlpha_zero.trans parabolicCylinderAiryBeta_zero.symm)
    (fun m => by unfold airyIndex; rw [airyAlpha_sub_beta_succ]; ring)
    (fun m => by
      unfold airyIndex
      push_cast
      linear_combination -(airyAlpha_succ_mul_index m)) n

/-- Local recurrence for the Airy β convolution. -/
private lemma turningConvolution_beta_recurrence (n : ℕ) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℝ),
      2 * turningEuler (airyIndex (n + 1)) (turningConvolution parabolicCylinderAiryBeta (n + 1)) ζ
          =
        turningSecondEuler (airyIndex n + 1 / 2) (airyIndex n + 3 / 2) (turningConvolution
          parabolicCylinderAiryAlpha n) ζ -
          ζ ^ 2 * airyTurningPotential ζ * turningConvolution parabolicCylinderAiryAlpha n ζ := by
  exact turningConvolution_recurrence (δ := 1 / 2) (ε := 3 / 2)
    (parabolicCylinderAiryBeta_zero.trans parabolicCylinderAiryAlpha_zero.symm)
    (fun m => by unfold airyIndex; rw [airyBeta_sub_alpha_succ]; ring)
    (fun m => by
      unfold airyIndex
      push_cast
      linear_combination -(airyBeta_succ_mul_index m)) n

/-- Multiplying by a power shifts the Euler weight. -/
private lemma turningEuler_pow_mul (a : ℝ) (k : ℕ) {g : ℝ → ℝ} {ζ : ℝ}
    (hg : DifferentiableAt ℝ g ζ) :
    turningEuler a (fun u => u ^ k * g u) ζ =
      ζ ^ k * (((k : ℝ) - a) * g ζ + ζ * deriv g ζ) := by
  have hd : HasDerivAt (fun u => u ^ k * g u)
      ((k : ℝ) * ζ ^ (k - 1) * g ζ + ζ ^ k * deriv g ζ) ζ :=
    ((hasDerivAt_pow k ζ).mul hg.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  unfold turningEuler
  rw [hd.deriv]
  cases k with
  | zero => simp; ring
  | succ k =>
    rw [Nat.succ_sub_one]
    simp only [Nat.cast_succ, pow_succ]
    ring

/-- Euler differentiation preserves analyticity at zero. -/
private lemma analyticAt_turningEuler_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (a : ℝ) :
    AnalyticAt ℝ (turningEuler a f) 0 :=
  (analyticAt_id.mul hf.deriv).sub (analyticAt_const.mul hf)

/-- Locally equal functions have equal Euler derivatives. -/
private lemma turningEuler_congr {f g : ℝ → ℝ} {ζ : ℝ} (he : f =ᶠ[𝓝 ζ] g) (a : ℝ) :
    turningEuler a f ζ = turningEuler a g ζ := by
  simp only [turningEuler, he.deriv_eq, he.eq_of_nhds]

/-- Equality of germs is preserved by Euler differentiation. -/
private lemma turningEuler_eventually_congr {f g : ℝ → ℝ} {ζ : ℝ} (he : f =ᶠ[𝓝 ζ] g) (a : ℝ) :
    turningEuler a f =ᶠ[𝓝 ζ] turningEuler a g := by
  filter_upwards [he.eventuallyEq_nhds] with x hx using turningEuler_congr hx a

/-- The second-order potential correction preserves the required vanishing order. -/
private lemma analyticOrderAt_secondEuler_sub_potential {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {k : ℕ}
    (hk : k ≤ analyticOrderAt f 0) :
    (↑(k + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun ζ => turningSecondEuler k ((k : ℝ) + 1) f ζ - ζ ^ 2 * airyTurningPotential ζ * f ζ) 0 :=
        by
  let L := fun ζ => turningSecondEuler k ((k : ℝ) + 1) f ζ - ζ ^ 2 * airyTurningPotential ζ * f ζ
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hf).mp hk
  have he' : f =ᶠ[𝓝 0] fun ζ => ζ ^ k * g ζ := by
    filter_upwards [he] with ζ hζ
    simpa only [sub_zero, smul_eq_mul] using hζ
  have hL : AnalyticAt ℝ L 0 := by
    unfold L turningSecondEuler
    have hψ := analyticAt_airyTurningPotential_zero
    fun_prop (discharger := assumption)
  have he₁ : turningEuler k f =ᶠ[𝓝 0] fun ζ => ζ ^ (k + 1) * deriv g ζ := by
    filter_upwards [turningEuler_eventually_congr he' k, hg.eventually_analyticAt] with ζ hζ hζ'
    rw [hζ, turningEuler_pow_mul k k hζ'.differentiableAt, sub_self, zero_mul, zero_add, pow_succ]
    ring
  have he₂ : turningEuler ((k : ℝ) + 1) (turningEuler k f) =ᶠ[𝓝 0]
      fun ζ => ζ ^ (k + 2) * deriv (deriv g) ζ := by
    filter_upwards [turningEuler_eventually_congr he₁ ((k : ℝ) + 1), hg.deriv.eventually_analyticAt]
      with ζ hζ hζ'
    rw [hζ, turningEuler_pow_mul ((k : ℝ) + 1) (k + 1) hζ'.differentiableAt,
      Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_add, pow_succ]
    ring
  have he₃ : L =ᶠ[𝓝 0] fun ζ => ζ ^ (k + 2) * (deriv (deriv g) ζ - airyTurningPotential ζ * g ζ) :=
    by
    filter_upwards [he', he₂, hf.eventually_analyticAt] with ζ hζ hζ' hA
    unfold L
    have h := turningEuler_comp_eq_second ((k : ℝ) + 1) k hA.differentiableAt
      hA.deriv.differentiableAt
    have hh : turningSecondEuler ((k : ℝ) + 1) k f ζ = turningSecondEuler k ((k : ℝ) + 1) f ζ := by
      unfold turningSecondEuler
      ring
    rw [hh] at h
    rw [← h, hζ', hζ, pow_add]
    ring
  exact (natCast_le_analyticOrderAt hL).mpr
    ⟨_, hg.deriv.deriv.sub (analyticAt_airyTurningPotential_zero.mul hg), by simpa only [sub_zero,
      smul_eq_mul]⟩

/-- A vanishing bound on the shifted Euler derivative transfers to the function. -/
private lemma analyticOrderAt_le_of_turningEuler_ge {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} {a : ℝ} (ha : ∀ j : ℕ, j < k → (j : ℝ) ≠ a)
    (hord : (k : ℕ∞) ≤ analyticOrderAt (fun ζ => 2 * turningEuler a f ζ) 0) :
    (k : ℕ∞) ≤ analyticOrderAt f 0 := by
  by_contra! h
  have hFin : analyticOrderAt f 0 ≠ ⊤ := ne_of_lt (h.trans_le le_top)
  let n := analyticOrderNatAt f 0
  have hn : (n : ℕ∞) = analyticOrderAt f 0 := Nat.cast_analyticOrderNatAt hFin
  obtain ⟨g, hg, hg0, he⟩ := ((hf.analyticOrderAt_eq_natCast).mp hn.symm)
  have he' : f =ᶠ[𝓝 0] fun ζ => ζ ^ n * g ζ := by
    filter_upwards [he] with ζ hζ
    simpa only [sub_zero, smul_eq_mul] using hζ
  have hg1 : ∀ᶠ ζ in 𝓝 0,
      2 * turningEuler a f ζ = ζ ^ n * (2 * (((n : ℝ) - a) * g ζ + ζ * deriv g ζ)) := by
    filter_upwards [turningEuler_eventually_congr he' a, hg.eventually_analyticAt] with ζ hζ hζ'
    rw [hζ, turningEuler_pow_mul a n hζ'.differentiableAt]
    ring
  have hg2 : AnalyticAt ℝ (fun ζ => 2 * (((n : ℝ) - a) * g ζ + ζ * deriv g ζ)) 0 := by
    fun_prop (discharger := assumption)
  have hlt' : (n : ℕ∞) < k := by rwa [hn]
  have hlt : n < k := by exact_mod_cast hlt'
  have hgN : 2 * (((n : ℝ) - a) * g 0 + (0 : ℝ) * deriv g 0) ≠ 0 := by
    simp only [zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (sub_ne_zero.mpr (ha n hlt)) hg0)
  have hL : AnalyticAt ℝ (fun ζ => 2 * turningEuler a f ζ) 0 := analyticAt_const.mul
    (analyticAt_turningEuler_zero hf a)
  have hEq : analyticOrderAt (fun ζ => 2 * turningEuler a f ζ) 0 = (n : ℕ∞) :=
    (hL.analyticOrderAt_eq_natCast).mpr
      ⟨_, hg2, hgN, by
        filter_upwards [hg1] with ζ hζ
        simpa only [sub_zero, smul_eq_mul] using hζ⟩
  rw [hEq] at hord
  exact (not_le_of_gt hlt) (by exact_mod_cast hord)

/-- Inductive step for the order of vanishing of the turning convolutions. -/
private lemma turningConvolution_ge_order_step {F G : ℝ → ℝ}
    (hF : AnalyticAt ℝ F 0) (hG : AnalyticAt ℝ G 0) {k l : ℕ} {a : ℝ}
    (hk : k ≤ analyticOrderAt G 0) (hl : l ≤ k + 2) (ha : ∀ j : ℕ, j < l → (j : ℝ) ≠ a)
    (h : ∀ᶠ ζ in 𝓝[≠] (0 : ℝ),
      2 * turningEuler a F ζ = turningSecondEuler k ((k : ℝ) + 1) G ζ -
        ζ ^ 2 * airyTurningPotential ζ * G ζ) :
    l ≤ analyticOrderAt F 0 := by
  have hL : AnalyticAt ℝ (fun ζ => 2 * turningEuler a F ζ) 0 := analyticAt_const.mul
    (analyticAt_turningEuler_zero hF a)
  have hR : AnalyticAt ℝ (fun ζ => turningSecondEuler k ((k : ℝ) + 1) G ζ -
      ζ ^ 2 * airyTurningPotential ζ * G ζ) 0 := by
    unfold turningSecondEuler
    have hψ := analyticAt_airyTurningPotential_zero
    fun_prop (discharger := assumption)
  have he := (hL.frequently_eq_iff_eventually_eq hR).mp h.frequently
  refine analyticOrderAt_le_of_turningEuler_ge hF ha ?_
  rw [analyticOrderAt_congr he]
  exact (show (l : ℕ∞) ≤ (↑(k + 2 : ℕ) : ℕ∞) from by exact_mod_cast hl).trans
    (analyticOrderAt_secondEuler_sub_potential hG hk)

/-- Simultaneous vanishing bounds for the α and β convolutions. -/
private lemma turningConvolution_joint_order (s : ℕ) :
    (↑(3 * s : ℕ) : ℕ∞) ≤ analyticOrderAt (turningConvolution parabolicCylinderAiryBeta (2 * s)) 0 ∧
      (↑(3 * s + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt (turningConvolution parabolicCylinderAiryAlpha (2 *
          s + 1)) 0 :=
        by
  have hAB (s : ℕ) (h : (↑(3 * s : ℕ) : ℕ∞) ≤ analyticOrderAt (turningConvolution
      parabolicCylinderAiryBeta (2 *
    s)) 0) :
      (↑(3 * s + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt (turningConvolution parabolicCylinderAiryAlpha (2 *
          s + 1)) 0 :=
        by
    apply turningConvolution_ge_order_step (analyticAt_turningConvolution_zero _ _)
      (analyticAt_turningConvolution_zero _ _) h le_rfl (a := airyIndex (2 * s + 1))
    · intro j _ hj
      simp only [airyIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hj
      have hh : (2 * (j : ℝ)) = 6 * s + 3 := by linarith
      have hn : 2 * j = 6 * s + 3 := by exact_mod_cast hh
      omega
    · have hI : airyIndex (2 * s) = (↑(3 * s : ℕ) : ℝ) := by
        simp only [airyIndex, Nat.cast_mul, Nat.cast_ofNat]
        ring
      simpa only [hI] using turningConvolution_alpha_recurrence (2 * s)
  induction s with
  | zero => exact ⟨by simp, hAB 0 (by simp)⟩
  | succ s ih =>
    have h : (↑(3 * (s + 1) : ℕ) : ℕ∞) ≤ analyticOrderAt (turningConvolution
        parabolicCylinderAiryBeta (2 * (s +
      1))) 0 := by
      apply turningConvolution_ge_order_step (analyticAt_turningConvolution_zero _ _)
        (analyticAt_turningConvolution_zero _ _) ih.2 (by omega) (a := airyIndex (2 * (s + 1)))
      · intro j hj hEq
        have hx : (j : ℝ) < 3 * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hj
        simp only [airyIndex, Nat.cast_mul, Nat.cast_ofNat] at hEq
        linarith
      · have hI₁ : airyIndex (2 * s + 1) + 1 / 2 = (↑(3 * s + 2 : ℕ) : ℝ) := by
          simp only [airyIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring
        have hI₂ : airyIndex (2 * s + 1) + 3 / 2 = (↑(3 * s + 2 : ℕ) : ℝ) + 1 := by
          linarith
        have hn : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
        simpa only [hI₁, hI₂, hn] using turningConvolution_beta_recurrence (2 * s + 1)
    exact ⟨h, hAB (s + 1) h⟩

/-! ### Regularization of the coefficient quotients -/

/-- Quotient by a coordinate power with its removable value at zero. -/
private def turningRegularizedQuotient (f : ℝ → ℝ) (k : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u => f u / u ^ k)

/-- Away from zero the regularized quotient is ordinary division. -/
private lemma turningRegularizedQuotient_eq_of_ne_zero {f : ℝ → ℝ} {ζ : ℝ} (hf : ContinuousAt f ζ)
    (hz : ζ ≠ 0) (k : ℕ) : turningRegularizedQuotient f k ζ = f ζ / ζ ^ k :=
  ((hf.div (continuousAt_id.pow k) (pow_ne_zero _ hz)).tendsto.mono_left
    nhdsWithin_le_nhds).limUnder_eq

/-- A numerator vanishing to sufficient order yields an analytic quotient germ. -/
private lemma turningRegularizedQuotient_nhds_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {k : ℕ}
    (hk : k ≤ analyticOrderAt f 0) :
    ∃ g, AnalyticAt ℝ g 0 ∧ turningRegularizedQuotient f k =ᶠ[𝓝 0] g ∧
      (fun ζ => f ζ / ζ ^ k) =ᶠ[𝓝[≠] 0] g ∧ f =ᶠ[𝓝 0] (fun ζ => ζ ^ k * g ζ) := by
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hf).mp hk
  have he' : f =ᶠ[𝓝 0] fun ζ => ζ ^ k * g ζ := by
    filter_upwards [he] with ζ hζ
    simpa only [sub_zero, smul_eq_mul] using hζ
  have hlim (ζ : ℝ) (he : f =ᶠ[𝓝 ζ] fun u => u ^ k * g u) :
      (fun u => f u / u ^ k) =ᶠ[𝓝[≠] ζ] g := by
    by_cases hz : ζ = 0
    · subst ζ
      filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with u hu hu0
      rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0)]
    · filter_upwards [nhdsWithin_le_nhds he,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with u hu hu0
      rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0)]
  refine ⟨g, hg, ?_, hlim 0 he', he'⟩
  filter_upwards [he'.eventuallyEq_nhds, hg.eventually_analyticAt] with ζ heζ haζ
  exact ((haζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hlim ζ
    heζ).symm).limUnder_eq

/-- The punctured quotient tends to its regularized value. -/
private lemma tendsto_turningRegularizedQuotient {f : ℝ → ℝ} {ζ : ℝ} {k : ℕ}
    (hf : AnalyticAt ℝ f 0) (hk : k ≤ analyticOrderAt f 0) (hζ : ContinuousAt f ζ) :
    Tendsto (fun u => f u / u ^ k) (𝓝[≠] ζ) (𝓝 (turningRegularizedQuotient f k ζ)) := by
  by_cases hz : ζ = 0
  · subst ζ
    obtain ⟨g, hg, he, he', _⟩ := turningRegularizedQuotient_nhds_zero hf hk
    rw [he.eq_of_nhds]
    exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm
  · rw [turningRegularizedQuotient_eq_of_ne_zero hζ hz]
    exact (hζ.div (continuousAt_id.pow _) (pow_ne_zero _ hz)).tendsto.mono_left nhdsWithin_le_nhds

/-- Multiplication by the removed power recovers the numerator. -/
private lemma turningRegularizedQuotient_mul_pow {f : ℝ → ℝ} {ζ : ℝ} {k : ℕ}
    (hf : AnalyticAt ℝ f 0) (hk : k ≤ analyticOrderAt f 0) (hζ : ContinuousAt f ζ) :
    ζ ^ k * turningRegularizedQuotient f k ζ = f ζ := by
  by_cases hz : ζ = 0
  · subst ζ
    obtain ⟨g, _, he, _, hh⟩ := turningRegularizedQuotient_nhds_zero hf hk
    exact (congrArg (fun w : ℝ => (0 : ℝ) ^ k * w) he.eq_of_nhds).trans hh.eq_of_nhds.symm
  · rw [turningRegularizedQuotient_eq_of_ne_zero hζ hz, mul_div_cancel₀ _ (pow_ne_zero _ hz)]

/-- Finite turning convolutions are differentiable. -/
private lemma differentiableAt_turningConvolution (a : ℕ → ℝ) (n : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) : DifferentiableAt ℝ (turningConvolution a n) ζ := by
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.const_mul ?_ _
  exact ((differentiableAt_phi hζ).pow _).mul
    (((parabolicCylinderOlverU (n - j)).hasDerivAt _).differentiableAt.comp ζ
      (hasDerivAt_inverseZeta_phi_sq hζ).differentiableAt)

/-- Negation preserves a lower bound on vanishing order. -/
private lemma analyticOrderAt_neg_ge {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {k : ℕ}
    (hk : k ≤ analyticOrderAt f 0) : k ≤ analyticOrderAt (fun ζ => -f ζ) 0 := by
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hf).mp hk
  refine (natCast_le_analyticOrderAt hf.neg).mpr ⟨fun ζ => -g ζ, hg.neg, ?_⟩
  filter_upwards [he] with ζ hζ
  change -f ζ = _
  rw [hζ, smul_neg]

/-- The regularized even β convolution gives the Airy A coefficient. -/
private lemma turningRegularizedQuotient_eq_A (s : ℕ) :
    turningRegularizedQuotient (turningConvolution parabolicCylinderAiryBeta (2 * s)) (3 * s) =
        parabolicCylinderAiryA s := by
  funext ζ
  simp only [turningRegularizedQuotient, turningConvolution, turningNumerator,
      parabolicCylinderAiryA, add_zero,
    mul_assoc]

/-- The regularized negative odd α convolution gives the Airy B coefficient. -/
private lemma turningRegularizedQuotient_eq_B (s : ℕ) :
    turningRegularizedQuotient (fun ζ => -turningConvolution parabolicCylinderAiryAlpha (2 * s + 1)
        ζ) (3 * s + 2)
      =
      parabolicCylinderAiryB s := by
  funext ζ
  simp only [turningRegularizedQuotient, turningConvolution, turningNumerator,
      parabolicCylinderAiryB, mul_assoc]


/-- The regularized quotient is analytic at zero under the order bound. -/
private lemma analyticAt_turningRegularizedQuotient_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {k : ℕ}
    (hk : k ≤ analyticOrderAt f 0) : AnalyticAt ℝ (turningRegularizedQuotient f k) 0 := by
  obtain ⟨_, hg, he, _, _⟩ := turningRegularizedQuotient_nhds_zero hf hk
  exact hg.congr he.symm

/-- Removing the vanishing power gives a differentiable quotient. -/
private lemma differentiableAt_turningRegularizedQuotient {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} (hk : k ≤ analyticOrderAt f 0)
    (hD : ∀ ζ : ℝ, -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ → DifferentiableAt ℝ f ζ)
    {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    DifferentiableAt ℝ (turningRegularizedQuotient f k) ζ := by
  by_cases hz : ζ = 0
  · exact hz ▸ (analyticAt_turningRegularizedQuotient_zero hf hk).differentiableAt
  refine ((hD ζ hζ).div (differentiableAt_id.pow k) (pow_ne_zero _ hz)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hζ, isOpen_ne.mem_nhds hz] with u hu hu0
  exact turningRegularizedQuotient_eq_of_ne_zero (hD u hu).continuousAt hu0 k

/-- Factor the even β convolution through the Airy A coefficient. -/
private lemma turningConvolution_beta_factor (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    turningConvolution parabolicCylinderAiryBeta (2 * s) ζ = ζ ^ (3 * s) * parabolicCylinderAiryA s
        ζ := by
  rw [← turningRegularizedQuotient_eq_A]
  exact (turningRegularizedQuotient_mul_pow (analyticAt_turningConvolution_zero _ _)
    (turningConvolution_joint_order s).1 (differentiableAt_turningConvolution _ _
      hζ).continuousAt).symm

/-- Factor the odd α convolution through the Airy B coefficient. -/
private lemma turningConvolution_alpha_factor (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    turningConvolution parabolicCylinderAiryAlpha (2 * s + 1) ζ = -(ζ ^ (3 * s + 2) *
        parabolicCylinderAiryB s ζ) := by
  rw [← turningRegularizedQuotient_eq_B]
  have ha := analyticAt_turningConvolution_zero parabolicCylinderAiryAlpha (2 * s + 1)
  have he : ζ ^ (3 * s + 2) *
      turningRegularizedQuotient (fun u => -turningConvolution parabolicCylinderAiryAlpha (2 * s +
          1) u) (3 * s +
        2) ζ =
        -turningConvolution parabolicCylinderAiryAlpha (2 * s + 1) ζ :=
    turningRegularizedQuotient_mul_pow ha.neg (analyticOrderAt_neg_ge ha
      (turningConvolution_joint_order s).2)
      (differentiableAt_turningConvolution _ _ hζ).continuousAt.neg
  rw [he, neg_neg]

/-- The Airy A coefficients are analytic at zero. -/
private lemma analyticAt_parabolicCylinderAiryA_zero (s : ℕ) : AnalyticAt ℝ (parabolicCylinderAiryA
    s) 0 := by
  rw [← turningRegularizedQuotient_eq_A]
  exact analyticAt_turningRegularizedQuotient_zero (analyticAt_turningConvolution_zero _ _)
    (turningConvolution_joint_order s).1

/-- The Airy B coefficients are analytic at zero. -/
private lemma analyticAt_parabolicCylinderAiryB_zero (s : ℕ) : AnalyticAt ℝ (parabolicCylinderAiryB
    s) 0 := by
  rw [← turningRegularizedQuotient_eq_B]
  have ha := analyticAt_turningConvolution_zero parabolicCylinderAiryAlpha (2 * s + 1)
  exact analyticAt_turningRegularizedQuotient_zero ha.neg
    (analyticOrderAt_neg_ge ha (turningConvolution_joint_order s).2)

/-- The Airy A coefficients are differentiable on the turning interval. -/
private lemma differentiableAt_parabolicCylinderAiryA (s : ℕ) {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 :
    ℝ) < ζ) :
    DifferentiableAt ℝ (parabolicCylinderAiryA s) ζ := by
  rw [← turningRegularizedQuotient_eq_A]
  exact differentiableAt_turningRegularizedQuotient (analyticAt_turningConvolution_zero _ _)
    (turningConvolution_joint_order s).1 (fun _ hu => differentiableAt_turningConvolution _ _ hu) hζ

/-- The Airy B coefficients are differentiable on the turning interval. -/
private lemma differentiableAt_parabolicCylinderAiryB (s : ℕ) {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 :
    ℝ) < ζ) :
    DifferentiableAt ℝ (parabolicCylinderAiryB s) ζ := by
  rw [← turningRegularizedQuotient_eq_B]
  have ha := analyticAt_turningConvolution_zero parabolicCylinderAiryAlpha (2 * s + 1)
  exact differentiableAt_turningRegularizedQuotient ha.neg
    (analyticOrderAt_neg_ge ha (turningConvolution_joint_order s).2)
    (fun _ hu => (differentiableAt_turningConvolution _ _ hu).neg) hζ

/-! ### Coefficients of the derivatives -/

/-- Numerator of a differentiated turning expansion. -/
private def turningDerivativeNumerator (s : ℕ) (ζ : ℝ) : ℝ :=
  parabolicCylinderPhi ζ ^ (6 * s) * (parabolicCylinderOlverV s).eval (parabolicCylinderInverseZeta
      ζ)

/-- The leading derivative numerator equals one. -/
private lemma turningDerivativeNumerator_zero (ζ : ℝ) : turningDerivativeNumerator 0 ζ = 1 := by
  simp [turningDerivativeNumerator, parabolicCylinderOlverV]

/-- Successor formula for the differentiated numerators. -/
private lemma turningDerivativeNumerator_succ {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) (s : ℕ) :
    turningDerivativeNumerator (s + 1) ζ = turningNumerator (s + 1) ζ -
      turningEuler (airyIndex s + 1 / 4) (turningNumerator s) ζ -
        ζ * parabolicCylinderAiryChi ζ * turningNumerator s ζ := by
  have h := turningEuler_turningNumerator hζ hz s
  have he : turningEuler (airyIndex s + 1 / 4) (turningNumerator s) ζ =
      turningEuler (airyIndex s) (turningNumerator s) ζ - turningNumerator s ζ / 4 := by
    unfold turningEuler
    ring
  have hχ : ζ * parabolicCylinderAiryChi ζ = (1 - 2 * parabolicCylinderInverseZeta ζ *
      parabolicCylinderPhi ζ ^ 6) / 4 := by
    rw [parabolicCylinderAiryChi_formula hζ hz]
    field_simp
  rw [he, airyIndex, h, hχ]
  simp only [turningDerivativeNumerator, turningNumerator, parabolicCylinderOlverV,
      Nat.add_one_ne_zero,
    ↓reduceIte, Nat.add_sub_cancel, eval_sub, eval_add, eval_mul, eval_C, eval_X]
  rw [show 6 * (s + 1) = 6 * s + 6 by omega, pow_add]
  ring

/-- Convolution with the differentiated numerators. -/
private def turningDerivativeConvolution (a : ℕ → ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a j * turningDerivativeNumerator (n - j) ζ

/-- The derivative convolution is determined by the original convolution and its Euler derivative.
-/
private lemma turningDerivativeConvolution_relation {a b : ℕ → ℝ} {δ : ℝ} (h0 : a 0 = b 0)
    (hDiff : ∀ j, a (j + 1) - b (j + 1) = (airyIndex j + δ - 1 / 4) * a j)
    (n : ℕ) {ζ : ℝ} (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) :
    turningDerivativeConvolution a (n + 1) ζ = turningConvolution b (n + 1) ζ -
      turningEuler (airyIndex n + δ) (turningConvolution a n) ζ -
      ζ * parabolicCylinderAiryChi ζ * turningConvolution a n ζ := by
  let p := fun s => turningNumerator s ζ
  let q := fun s => turningDerivativeNumerator s ζ
  let c := airyIndex n + δ
  have hshift :
      turningConvolution a (n + 1) ζ - turningConvolution b (n + 1) ζ =
        ∑ j ∈ Finset.range (n + 1), (a (j + 1) - b (j + 1)) * p (n - j) := by
    unfold turningConvolution
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1), h0,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + 1 - (j + 1) = n - j by omega]
    simp only [p, sub_mul]
  have hd :
      turningDerivativeConvolution a (n + 1) ζ - turningConvolution a (n + 1) ζ =
        ∑ j ∈ Finset.range (n + 1), a j * (q (n + 1 - j) - p (n + 1 - j)) := by
    unfold turningDerivativeConvolution turningConvolution
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), Nat.sub_self,
      turningDerivativeNumerator_zero, turningNumerator_zero_coeff]
    change (∑ j ∈ Finset.range (n + 1), a j * q (n + 1 - j)) + a (n + 1) * 1 -
      ((∑ j ∈ Finset.range (n + 1), a j * p (n + 1 - j)) + a (n + 1) * 1) = _
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [p, q, mul_sub]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      a j * (q (n + 1 - j) - p (n + 1 - j)) + (a (j + 1) - b (j + 1)) * p (n - j) =
        -(a j * turningEuler c (turningNumerator (n - j)) ζ) - ζ * parabolicCylinderAiryChi ζ * (a j
            * p (n - j))
          := by
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hI : airyIndex n = airyIndex (n - j) + airyIndex j := by
      nth_rw 1 [← Nat.sub_add_cancel hj']
      exact airyIndex_add _ _
    have hN : n + 1 - j = n - j + 1 := by omega
    rw [hN]
    have hq : q (n - j + 1) = p (n - j + 1) -
        turningEuler (airyIndex (n - j) + 1 / 4) (turningNumerator (n - j)) ζ -
        ζ * parabolicCylinderAiryChi ζ * p (n - j) := turningDerivativeNumerator_succ hζ hz _
    rw [hDiff, hq]
    unfold turningEuler
    dsimp only [c, p]
    rw [hI]
    ring
  rw [show airyIndex n + δ = c from rfl, turningEuler_convolution _ _ _
    (fun j => differentiableAt_turningNumerator hζ j)]
  have he : turningDerivativeConvolution a (n + 1) ζ - turningConvolution b (n + 1) ζ =
      -(∑ j ∈ Finset.range (n + 1), a j * turningEuler c (turningNumerator (n - j)) ζ) -
        ζ * parabolicCylinderAiryChi ζ * turningConvolution a n ζ := by
    unfold turningConvolution at *
    calc
      _ = ∑ j ∈ Finset.range (n + 1), (a j * (q (n + 1 - j) - p (n + 1 - j)) +
          (a (j + 1) - b (j + 1)) * p (n - j)) := by
        rw [Finset.sum_add_distrib]
        linear_combination hd + hshift
      _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl hterm
  linear_combination he

/-- Euler differentiation of the even β convolution. -/
private lemma turningEuler_convolution_beta (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    turningEuler (3 * s) (turningConvolution parabolicCylinderAiryBeta (2 * s)) ζ =
      ζ ^ (3 * s + 1) * deriv (parabolicCylinderAiryA s) ζ := by
  have he : turningConvolution parabolicCylinderAiryBeta (2 * s) =ᶠ[𝓝 ζ] fun u => u ^ (3 * s) *
      parabolicCylinderAiryA s u := by
    filter_upwards [Ioi_mem_nhds hζ] with u hu
    exact turningConvolution_beta_factor s hu
  have hD := differentiableAt_parabolicCylinderAiryA s hζ
  have hI : ((3 * s : ℕ) : ℝ) = 3 * s := by push_cast; ring
  rw [turningEuler_congr he, ← hI, turningEuler_pow_mul _ _ hD, sub_self, zero_mul, zero_add,
    pow_succ]
  ring

/-- Euler differentiation of the odd α convolution. -/
private lemma turningEuler_convolution_alpha (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    turningEuler (3 * s + 2) (turningConvolution parabolicCylinderAiryAlpha (2 * s + 1)) ζ =
      -(ζ ^ (3 * s + 3) * deriv (parabolicCylinderAiryB s) ζ) := by
  have he : turningConvolution parabolicCylinderAiryAlpha (2 * s + 1) =ᶠ[𝓝 ζ] fun u =>
      u ^ (3 * s + 2) * (-parabolicCylinderAiryB s u) := by
    filter_upwards [Ioi_mem_nhds hζ] with u hu
    rw [turningConvolution_alpha_factor s hu, mul_neg]
  have hD : DifferentiableAt ℝ (fun u => -parabolicCylinderAiryB s u) ζ :=
    (differentiableAt_parabolicCylinderAiryB s hζ).neg
  have hI : ((3 * s + 2 : ℕ) : ℝ) = 3 * s + 2 := by push_cast; ring
  rw [turningEuler_congr he, ← hI, turningEuler_pow_mul _ _ hD, sub_self, zero_mul, zero_add]
  have hB : HasDerivAt (fun u => -parabolicCylinderAiryB s u) (-deriv (parabolicCylinderAiryB s) ζ)
      ζ :=
    ((differentiableAt_parabolicCylinderAiryB s hζ).hasDerivAt.neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  rw [hB.deriv]
  change _ = -(ζ ^ ((3 * s + 2) + 1) * deriv (parabolicCylinderAiryB s) ζ)
  rw [pow_succ]
  ring

/-- Factor the odd β derivative convolution through the Airy C coefficient. -/
private lemma turningDerivativeConvolution_beta_factor (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) :
    -turningDerivativeConvolution parabolicCylinderAiryBeta (2 * s + 1) ζ =
      ζ ^ (3 * s + 1) * (parabolicCylinderAiryChi ζ * parabolicCylinderAiryA s ζ + deriv
          (parabolicCylinderAiryA s) ζ + ζ * parabolicCylinderAiryB s ζ) :=
        by
  have h := turningDerivativeConvolution_relation (δ := 0)
    (parabolicCylinderAiryBeta_zero.trans parabolicCylinderAiryAlpha_zero.symm)
    (fun j => by
      unfold airyIndex
      linear_combination -(airyAlpha_sub_beta_succ j)) (2 * s) hζ hz
  have hI : airyIndex (2 * s) + 0 = 3 * (s : ℝ) := by simp [airyIndex]; ring
  rw [h, hI, turningConvolution_alpha_factor s hζ, turningEuler_convolution_beta s hζ,
    turningConvolution_beta_factor s hζ, pow_succ (n := 3 * s + 1), pow_succ (n := 3 * s)]
  ring

/-- Factor the even α derivative convolution through the Airy D coefficient. -/
private lemma turningDerivativeConvolution_alpha_factor (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hz : ζ ≠ 0) :
    turningDerivativeConvolution parabolicCylinderAiryAlpha (2 * (s + 1)) ζ =
      ζ ^ (3 * (s + 1)) *
        (parabolicCylinderAiryA (s + 1) ζ + parabolicCylinderAiryChi ζ * parabolicCylinderAiryB s ζ
            + deriv (parabolicCylinderAiryB s) ζ) := by
  have h := turningDerivativeConvolution_relation (δ := 1 / 2)
    (parabolicCylinderAiryAlpha_zero.trans parabolicCylinderAiryBeta_zero.symm)
    (fun j => by
      unfold airyIndex
      linear_combination -(airyBeta_sub_alpha_succ j)) (2 * s + 1) hζ hz
  have hI : airyIndex (2 * s + 1) + 1 / 2 = 3 * (s : ℝ) + 2 := by simp [airyIndex]; ring
  have hn : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
  rw [hI, hn] at h
  rw [h, turningConvolution_beta_factor (s + 1) hζ, turningEuler_convolution_alpha s hζ,
    turningConvolution_alpha_factor s hζ, show 3 * (s + 1) = 3 * s + 3 by omega,
    pow_succ (n := 3 * s + 2)]
  ring

/-- Derivative convolutions are continuous on the turning interval. -/
private lemma continuousAt_turningDerivativeConvolution (a : ℕ → ℝ) (n : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    ContinuousAt (turningDerivativeConvolution a n) ζ := by
  have hd : DifferentiableAt ℝ (turningDerivativeConvolution a n) ζ := by
    refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.const_mul ?_ _
    exact ((differentiableAt_phi hζ).pow _).mul
      (((parabolicCylinderOlverV (n - j)).hasDerivAt _).differentiableAt.comp ζ
        (hasDerivAt_inverseZeta_phi_sq hζ).differentiableAt)
  exact hd.continuousAt

/-- A continuous factor after cancellation gives the punctured coefficient limit. -/
private lemma tendsto_rawCoefficient_of_factor {F H : ℝ → ℝ} {k : ℕ} {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) (hF : ContinuousAt F ζ)
    (hH : ContinuousAt H 0)
    (he : ∀ u : ℝ, -(3 * π / 4) ^ (2 / 3 : ℝ) < u → u ≠ 0 → F u = u ^ k * H u) :
    Tendsto (fun u => F u / u ^ k) (𝓝[≠] ζ) (𝓝 (H ζ)) := by
  by_cases hz : ζ = 0
  · subst ζ
    refine (hH.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hζ), self_mem_nhdsWithin] with u hu hu0
    rw [he u hu hu0, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0)]
  · have h : ContinuousAt (fun u => F u / u ^ k) ζ := hF.div (continuousAt_id.pow k) (pow_ne_zero _
    hz)
    have h' : F ζ / ζ ^ k = H ζ := by rw [he ζ hζ hz, mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
    rw [← h']
    exact h.tendsto.mono_left nhdsWithin_le_nhds

/-- The normalized odd derivative convolution tends to C. -/
private lemma tendsto_turningDerivativeConvolution_C (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    Tendsto (fun u => -turningDerivativeConvolution parabolicCylinderAiryBeta (2 * s + 1) u / u ^ (3
        * s + 1))
      (𝓝[≠] ζ) (𝓝 (parabolicCylinderAiryChi ζ * parabolicCylinderAiryA s ζ + deriv
          (parabolicCylinderAiryA s) ζ + ζ * parabolicCylinderAiryB s ζ)) := by
  refine tendsto_rawCoefficient_of_factor hζ (continuousAt_turningDerivativeConvolution _ _ hζ).neg
    ?_
    (fun u hu hu0 => turningDerivativeConvolution_beta_factor s hu hu0)
  have hχ : AnalyticAt ℝ parabolicCylinderAiryChi 0 :=
    analyticAt_phi_zero.deriv.div analyticAt_phi_zero (parabolicCylinderPhi_pos
      cylinderTurningPoint_left_lt_zero).ne'
  have hA := analyticAt_parabolicCylinderAiryA_zero s
  have hB := analyticAt_parabolicCylinderAiryB_zero s
  exact (((hχ.mul hA).add hA.deriv).add (analyticAt_id.mul hB)).continuousAt

/-- The normalized even derivative convolution tends to D. -/
private lemma tendsto_turningDerivativeConvolution_D (s : ℕ) {ζ : ℝ}
    (hζ : -(3 * π / 4) ^ (2 / 3 : ℝ) < ζ) :
    Tendsto (fun u => turningDerivativeConvolution parabolicCylinderAiryAlpha (2 * (s + 1)) u / u ^
        (3 * (s + 1)))
      (𝓝[≠] ζ) (𝓝 (parabolicCylinderAiryA (s + 1) ζ + parabolicCylinderAiryChi ζ *
          parabolicCylinderAiryB s ζ + deriv (parabolicCylinderAiryB s) ζ)) := by
  refine tendsto_rawCoefficient_of_factor hζ (continuousAt_turningDerivativeConvolution _ _ hζ) ?_
    (fun u hu hu0 => turningDerivativeConvolution_alpha_factor s hu hu0)
  have hχ : AnalyticAt ℝ parabolicCylinderAiryChi 0 :=
    analyticAt_phi_zero.deriv.div analyticAt_phi_zero (parabolicCylinderPhi_pos
      cylinderTurningPoint_left_lt_zero).ne'
  have hA := analyticAt_parabolicCylinderAiryA_zero (s + 1)
  have hB := analyticAt_parabolicCylinderAiryB_zero s
  exact ((hA.add (hχ.mul hB)).add hB.deriv).continuousAt

end CylinderTurningPoint

open CylinderTurningPoint

/-- DLMF 12.10.42: for `ζ > -(3π/4)^{2/3}`, `Aₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `u^{-3s}
∑_{m=0}^{2s} βₘ amplitude(u)^{6(2s-m)} u_{2s-m}(t(u))` (the limit exists).
-/
@[dlmf 12.10.E42]
theorem parabolicCylinderAiryA_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        (∑ m ∈ Finset.range (2*s+1),
        parabolicCylinderAiryBeta m*(parabolicCylinderPhi u)^(6*(2*s-m))*(parabolicCylinderOlverU
            (2*s-m)).eval (parabolicCylinderInverseZeta u))/u^(3*s+0))
        (𝓝[≠] ζ) (𝓝 (parabolicCylinderAiryA s ζ)) := by
  have h := tendsto_turningRegularizedQuotient (analyticAt_turningConvolution_zero
      parabolicCylinderAiryBeta (2 *
    s))
    (turningConvolution_joint_order s).1 (differentiableAt_turningConvolution _ _ hζ).continuousAt
  simpa only [turningRegularizedQuotient_eq_A, turningConvolution, turningNumerator, add_zero,
    mul_assoc] using h

/-- DLMF 12.10.42: for `ζ > -(3π/4)^{2/3}`, `Bₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `-u^{-3s-2}
∑_{m=0}^{2s+1} αₘ amplitude(u)^{6(2s+1-m)} u_{2s+1-m}(t(u))`. -/
@[dlmf 12.10.E42]
theorem parabolicCylinderAiryB_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        -(∑ m ∈ Finset.range (2*s+1+1),
        parabolicCylinderAiryAlpha m*(parabolicCylinderPhi u)^(6*(2*s+1-m))*(parabolicCylinderOlverU
            (2*s+1-m)).eval
        (parabolicCylinderInverseZeta u))/u^(3*s+2)) (𝓝[≠] ζ) (𝓝 (parabolicCylinderAiryB s ζ)) := by
  have ha := analyticAt_turningConvolution_zero parabolicCylinderAiryAlpha (2 * s + 1)
  have hc := (differentiableAt_turningConvolution parabolicCylinderAiryAlpha (2 * s + 1)
      hζ).continuousAt
  have h : Tendsto (fun u => -turningConvolution parabolicCylinderAiryAlpha (2 * s + 1) u / u ^ (3 *
      s + 2))
      (𝓝[≠] ζ) (𝓝 (turningRegularizedQuotient (fun u => -turningConvolution
          parabolicCylinderAiryAlpha (2 * s + 1)
        u)
        (3 * s + 2) ζ)) := tendsto_turningRegularizedQuotient ha.neg
    (analyticOrderAt_neg_ge ha (turningConvolution_joint_order s).2) hc.neg
  rw [turningRegularizedQuotient_eq_B] at h
  simpa only [turningConvolution, turningNumerator, mul_assoc] using h

/-- DLMF 12.10.46: for `ζ > -(3π/4)^{2/3}`, `Cₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `-u^{-3s-1}
∑_{m=0}^{2s+1} βₘ amplitude(u)^{6(2s+1-m)} v_{2s+1-m}(t(u))`. -/
@[dlmf 12.10.E46]
theorem parabolicCylinderAiryC_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        -(∑ m ∈ Finset.range (2*s+1+1),
        parabolicCylinderAiryBeta m*(parabolicCylinderPhi u)^(6*(2*s+1-m))*(parabolicCylinderOlverV
            (2*s+1-m)).eval
        (parabolicCylinderInverseZeta u))/u^(3*s+1)) (𝓝[≠] ζ) (𝓝 (parabolicCylinderAiryC s ζ)) := by
  have h := tendsto_turningDerivativeConvolution_C s hζ
  have he : parabolicCylinderAiryC s ζ = parabolicCylinderAiryChi ζ * parabolicCylinderAiryA s ζ +
      deriv (parabolicCylinderAiryA s) ζ + ζ * parabolicCylinderAiryB s ζ :=
    by
    simpa only [parabolicCylinderAiryC, turningDerivativeConvolution, turningDerivativeNumerator,
        mul_assoc] using
      h.limUnder_eq
  simpa only [he, turningDerivativeConvolution, turningDerivativeNumerator, mul_assoc] using h

/-- DLMF 12.10.46: for `ζ > -(3π/4)^{2/3}`, `Dₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `u^{-3s}
∑_{m=0}^{2s} αₘ amplitude(u)^{6(2s-m)} v_{2s-m}(t(u))`. -/
@[dlmf 12.10.E46]
theorem parabolicCylinderAiryD_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        (∑ m ∈ Finset.range (2*s+1),
        parabolicCylinderAiryAlpha m*(parabolicCylinderPhi u)^(6*(2*s-m))*(parabolicCylinderOlverV
            (2*s-m)).eval
        (parabolicCylinderInverseZeta u))/u^(3*s+0)) (𝓝[≠] ζ) (𝓝 (parabolicCylinderAiryD s ζ)) := by
  cases s with
  | zero =>
    have he (u : ℝ) : (∑ m ∈ Finset.range (2 * 0 + 1),
        parabolicCylinderAiryAlpha m * parabolicCylinderPhi u ^ (6 * (2 * 0 - m)) *
            (parabolicCylinderOlverV (2 * 0 - m)).eval (parabolicCylinderInverseZeta
          u)) /
          u ^ (3 * 0 + 0) = 1 := by simp [parabolicCylinderAiryAlpha_zero, parabolicCylinderOlverV]
    have ht : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] ζ) (𝓝 1) := tendsto_const_nhds
    simpa only [he, parabolicCylinderAiryD, ht.limUnder_eq] using ht
  | succ s =>
    have h := tendsto_turningDerivativeConvolution_D s hζ
    have he : parabolicCylinderAiryD (s + 1) ζ = parabolicCylinderAiryA (s + 1) ζ +
        parabolicCylinderAiryChi ζ * parabolicCylinderAiryB s ζ + deriv
      (parabolicCylinderAiryB s) ζ := by
      simpa only [parabolicCylinderAiryD, turningDerivativeConvolution, turningDerivativeNumerator,
          add_zero,
        mul_assoc]
        using h.limUnder_eq
    simpa only [he, turningDerivativeConvolution, turningDerivativeNumerator, add_zero, mul_assoc]
      using h

/-- DLMF 12.10.44: `Cₛ(ζ) = χ(ζ) Aₛ(ζ) + Aₛ'(ζ) + ζ Bₛ(ζ)` and `D_{s+1}(ζ) = A_{s+1}(ζ) + χ(ζ) Bₛ(ζ)
+ Bₛ'(ζ)`, for `ζ > -(3π/4)^{2/3}`. -/
@[dlmf 12.10.E44]
theorem parabolicCylinderAiryCD_derivative (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    parabolicCylinderAiryC s ζ=parabolicCylinderAiryChi ζ*parabolicCylinderAiryA s ζ+deriv
        (parabolicCylinderAiryA s) ζ+ζ*parabolicCylinderAiryB s ζ ∧
        parabolicCylinderAiryD (s+1) ζ=parabolicCylinderAiryA (s+1) ζ+parabolicCylinderAiryChi
            ζ*parabolicCylinderAiryB s ζ+deriv (parabolicCylinderAiryB s) ζ := by
  have hC := (tendsto_turningDerivativeConvolution_C s hζ).limUnder_eq
  have hD := (tendsto_turningDerivativeConvolution_D s hζ).limUnder_eq
  exact ⟨by simpa only [parabolicCylinderAiryC, turningDerivativeConvolution,
    turningDerivativeNumerator,
    mul_assoc] using hC,
    by simpa only [parabolicCylinderAiryD, turningDerivativeConvolution, turningDerivativeNumerator,
        add_zero,
      mul_assoc] using hD⟩

end DLMF.Confluent

end
