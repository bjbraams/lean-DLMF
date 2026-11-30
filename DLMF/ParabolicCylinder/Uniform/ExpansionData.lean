/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Uniform.PhasesAndPolynomials
public import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
public import DLMF.ParabolicCylinder.Basic.Functions
import DLMFMathlib.Analysis.Calculus.InverseSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DLMF.ParabolicCylinder.Uniform.OlverCoefficients

/-!
# Airy-type expansion data for parabolic cylinder functions

This file contains the Airy-type data of the uniform large-parameter expansions of
DLMF §12.10: the amplitude, the expansion of the inverse turning-point coordinate, and the
Airy-type coefficients. The Olver coefficient functions, the uniform expansion predicates and
normalizers, the Temme polynomials and the turning-point coordinate live in
`DLMF.ParabolicCylinder.Uniform.OlverCoefficients`.

## Main definitions

* `pcfPhi`: the amplitude (DLMF 12.10.40).
* `pcfAiryAlpha`, `pcfAiryBeta`, `pcfAiryA`, `pcfAiryB`, `pcfAiryC`, `pcfAiryD`, `pcfAiryChi`:
  the coefficients of the Airy-type expansions (DLMF 12.10.42–12.10.46).

## Main results

* `CylinderTurningPoint.inverse_strictMonoOn`: the inverse coordinate is strictly increasing.
* `pcfInverseZeta_taylor`: the expansion of the inverse coordinate (DLMF 12.10.41).
* `pcfAiryA_limit`, `pcfAiryB_limit`, `pcfAiryC_limit`, `pcfAiryD_limit`: the removable
  limits at the turning point (DLMF 12.10.42, 12.10.46).
* `pcfAiryChi_formula`: DLMF 12.10.45.

## Implementation notes

The coefficients `pcfAiryA`–`pcfAiryD`
 are continued to the turning point by their removable
limits.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

open Polynomial

/-- `pcfInverseZeta` is strictly increasing. -/
theorem CylinderTurningPoint.inverse_strictMonoOn : StrictMonoOn pcfInverseZeta
    (Ioi (-(3*π/4)^(2/3:ℝ))) := by
  intro a ha b hb hab
  have sa := pcfInverseZeta_spec ha
  have sb := pcfInverseZeta_spec hb
  by_contra h
  have := CylinderTurningPoint.zeta_strictMonoOn.monotoneOn sb.1.le sa.1.le (not_lt.1 h)
  rw [sa.2.1, sb.2.1] at this
  linarith

/-- Derivative of the inverse coordinate away from `ζ = 0`. -/
theorem CylinderTurningPoint.hasDerivAt_inverse {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) (hz : ζ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d^2 * ζ = pcfInverseZeta ζ ^ 2 - 1 ∧
      HasDerivAt pcfInverseZeta d⁻¹ ζ := by
  have hs := pcfInverseZeta_spec hζ
  have h1 : pcfInverseZeta ζ ≠ 1 := by
    intro h; rw [h] at hs; apply hz; rw [← hs.2.1]; simp [pcfZeta, CylinderTurningPoint.xi_one]
  obtain ⟨d, hd, hdz, hder⟩ := CylinderTurningPoint.hasDerivAt_zeta hs.1 h1
  rw [hs.2.1] at hdz
  refine ⟨d, hd, hdz, ?_⟩
  have hcont : ContinuousAt pcfInverseZeta ζ := by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds
        CylinderTurningPoint.inverse_strictMonoOn.monotoneOn
      (Ioi_mem_nhds hζ) (mem_of_superset (Ioi_mem_nhds hs.1) fun t ht => ?_)
    refine ⟨pcfZeta t, ?_, CylinderTurningPoint.inverse_zeta ht⟩
    show -(3*π/4)^(2/3:ℝ) < pcfZeta t
    have ht' : (-1:ℝ) < t := ht
    rw [← CylinderTurningPoint.zeta_neg_one];
        exact CylinderTurningPoint.zeta_strictMonoOn (le_refl (-1:ℝ)) ht'.le ht'
  refine hder.of_local_left_inverse hcont hd.ne' ?_
  filter_upwards [Ioi_mem_nhds hζ] with y hy
  exact (pcfInverseZeta_spec hy).2.1

/-- The fourth-root amplitude in the cylinder Airy expansion, with its removable value `2^(-1/6)`
at the turning point. -/
@[expose,
  dlmf 12.10.E40]
def pcfPhi (ζ : ℝ) : ℝ :=
  if ζ=0 then 2^(-1/6:ℝ) else (ζ/((pcfInverseZeta ζ)^2-1))^(1/4:ℝ)

/-- The turning-point coordinate is analytic at the turning point. -/
theorem pcfZeta_analytic_at_one  :
    AnalyticAt ℝ pcfZeta 1 := by
  have h := DoubleZeroSqrt.analyticAt_airyCoord (p := fun s : ℝ => s + 1) (x₀ := 1)
    (analyticAt_id.add analyticAt_const) (by norm_num)
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 1 by norm_num)] with t ht
  exact (CylinderTurningPoint.eq_airyCoord (le_of_lt ht)).symm

/-- Degree-4 Taylor polynomial of `√(2+y)/√2`. -/
@[expose]
noncomputable def CylinderZetaTaylor.sqrtTaylor (y : ℝ) : ℝ := 1 + y/4 - y^2/32 +
    y^3/128 - 5*y^4/2048

/-- Truncated expansion `√(2+y) = √2 T(y) + O(y⁵)`, via `T² - (2+y) = O(y⁵)`. -/
theorem CylinderZetaTaylor.sqrt :
    (fun y : ℝ => Real.sqrt (2+y) - Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor y) =O[𝓝 0]
    (fun y => y^5) := by
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine Asymptotics.IsBigO.sub_of_pow_sub (n := 2) two_ne_zero h2.ne' ?_ ?_ ?_
  · have := ((continuous_const.add continuous_id).sqrt (f := fun y : ℝ => 2 + y)).tendsto 0
    simpa using this
  · have : Continuous fun y => Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor y := by
        unfold CylinderZetaTaylor.sqrtTaylor; fun_prop
    simpa [CylinderZetaTaylor.sqrtTaylor] using this.tendsto 0
  · refine Asymptotics.isBigO_pow_of_eventuallyEq_pow_mul 5
      (q := fun y : ℝ => -25*y^3/2097152 + 5*y^2/65536 - 7*y/16384 + 7/2048) ?_ ?_
    · exact ((by fun_prop : Continuous fun y : ℝ =>
        -25*y^3/2097152 + 5*y^2/65536 - 7*y/16384 + 7/2048).tendsto 0).isBigO_one ℝ
    · filter_upwards [Ioi_mem_nhds (show (-2:ℝ) < 0 by norm_num)] with y hy
      have hy : (-2:ℝ) < y := hy
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num),
          CylinderZetaTaylor.sqrtTaylor]
      ring

/-- `∫₀¹ τ^{1/2} τ^k dτ = 1/(k+3/2)`. -/
theorem CylinderZetaTaylor.integral_pow (k : ℕ) :
    ∫ τ in (0:ℝ)..1, τ^(1/2:ℝ) * τ^k = 1/(k+3/2) := by
  have h : ∫ τ in (0:ℝ)..1, τ^(1/2:ℝ) * τ^k = ∫ τ in (0:ℝ)..1, τ^((1/2:ℝ) + k) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := by
      rw [uIcc_of_le zero_le_one] at hτ; exact hτ.1
    rw [Real.rpow_add' hτ0 (by positivity), Real.rpow_natCast]
  rw [h, integral_rpow (Or.inl (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]))]
  rw [Real.one_rpow, Real.zero_rpow (by positivity)]
  field_simp
  ring

/-- The Airy average of `p(s) = s+1` at `1+u`. -/
@[expose]
noncomputable def CylinderZetaTaylor.airyAverage (u : ℝ) : ℝ :=
    DoubleZeroSqrt.airyAvg (fun s => s + 1) 1 (1 + u)

/-- Degree-4 Taylor polynomial of `K/√2`. -/
@[expose]
noncomputable def CylinderZetaTaylor.airyAverageTaylor (u : ℝ) : ℝ := 2/3 + u/10 - u^2/112 +
    u^3/576 - 5*u^4/11264

/-- `K(1+u) = ∫₀¹ τ^{1/2} √(2+uτ) dτ`. -/
theorem CylinderZetaTaylor.airyAverage_eq (u : ℝ) :
    CylinderZetaTaylor.airyAverage u = ∫ τ in (0:ℝ)..1, τ^(1/2:ℝ) * Real.sqrt (2 + u*τ) := by
  unfold CylinderZetaTaylor.airyAverage DoubleZeroSqrt.airyAvg
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only
  congr 2; ring

/-- Termwise integration of the truncated square root. -/
theorem CylinderZetaTaylor.airyAverageTaylor_eq (u : ℝ) :
    ∫ τ in (0:ℝ)..1, τ^(1/2:ℝ) * (Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor (u*τ)) = Real.sqrt 2 *
        CylinderZetaTaylor.airyAverageTaylor u := by
  have e : ∀ τ : ℝ, τ^(1/2:ℝ) * (Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor (u*τ)) =
      ∑ k ∈ Finset.range 5, (Real.sqrt 2 * ([1, 1/4, -1/32, 1/128, -5/2048] : List ℝ).getD k 0
        * u^k) * (τ^(1/2:ℝ) * τ^k) := by
    intro τ
    simp [Finset.sum_range_succ, CylinderZetaTaylor.sqrtTaylor]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, CylinderZetaTaylor.integral_pow]
    simp [Finset.sum_range_succ, CylinderZetaTaylor.airyAverageTaylor]
    ring
  · intro k _
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).mul (continuous_pow k))

/-- `K(1+u) = √2 Kp(u) + O(u⁵)`. -/
theorem CylinderZetaTaylor.airyAverage_expansion :
    (fun u => CylinderZetaTaylor.airyAverage u - Real.sqrt 2 *
        CylinderZetaTaylor.airyAverageTaylor u) =O[𝓝 0] (fun u => u^5) := by
  obtain ⟨C, hC0, hC⟩ := CylinderZetaTaylor.sqrt.exists_pos
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hC.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with u hu
  have hu : |u| < δ := by simpa using hu
  have hint : IntervalIntegrable (fun τ : ℝ => τ^(1/2:ℝ) * Real.sqrt (2 + u*τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable
      (fun τ : ℝ => τ^(1/2:ℝ) * (Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor (u*τ)))
      volume 0 1 :=
    Continuous.intervalIntegrable (by unfold CylinderZetaTaylor.sqrtTaylor; fun_prop) _ _
  rw [CylinderZetaTaylor.airyAverage_eq, ← CylinderZetaTaylor.airyAverageTaylor_eq,
      ← intervalIntegral.integral_sub hint hint2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := C * ‖u^5‖)
    (f := fun τ : ℝ => τ^(1/2:ℝ) * Real.sqrt (2 + u*τ) - τ^(1/2:ℝ) *
        (Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor (u*τ)))
    (fun τ hτ => by
      rw [uIoc_of_le zero_le_one] at hτ
      have h1 : |u*τ| < δ := by
        rw [abs_mul, abs_of_pos hτ.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg u) hτ.2) hu
      have h2 := hb (y := u*τ) (by simpa using h1)
      rw [← mul_sub, norm_mul]
      have h3 : ‖τ^(1/2:ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
        exact Real.rpow_le_one hτ.1.le hτ.2 (by norm_num)
      have h4 : ‖(u*τ)^5‖ ≤ ‖u^5‖ := by
        rw [mul_pow, norm_mul]
        have : ‖τ^5‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.1.le 5)]
          exact pow_le_one₀ hτ.1.le hτ.2
        nlinarith [norm_nonneg (u^5)]
      calc ‖τ^(1/2:ℝ)‖ * ‖Real.sqrt (2 + u*τ) - Real.sqrt 2 * CylinderZetaTaylor.sqrtTaylor (u*τ)‖
          ≤ 1 * (C * ‖u^5‖) := by
            refine mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h4 hC0.le))
              (norm_nonneg _) zero_le_one
        _ = C * ‖u^5‖ := one_mul _)
  simpa using this

/-- `(2^{1/3})³ = 2`. -/
theorem CylinderZetaTaylor.c_cube : ((2:ℝ)^(1/3:ℝ))^3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Degree-4 Taylor polynomial of `((3/2)K)^{2/3}/2^{1/3}`. -/
@[expose]
noncomputable def CylinderZetaTaylor.zetaRatioTaylor (u : ℝ) : ℝ :=
  1 + u/10 - 2*u^2/175 + 37*u^3/15750 - 1849*u^4/3031875

/-- `K(1+u) → (2/3)√2` as `u → 0`. -/
theorem CylinderZetaTaylor.airyAverage_tendsto : Tendsto CylinderZetaTaylor.airyAverage (𝓝 0)
    (𝓝 ((2/3) * Real.sqrt 2)) := by
  have hp : AnalyticAt ℝ (fun s : ℝ => s + 1) 1 := analyticAt_id.add analyticAt_const
  have h := (DoubleZeroSqrt.analyticAt_airyAvg hp (by norm_num)).continuousAt
  have h2 : Tendsto (fun u : ℝ => 1 + u) (𝓝 0) (𝓝 1) := by
    simpa using (by fun_prop : Continuous fun u : ℝ => 1 + u).tendsto 0
  have := h.tendsto.comp h2
  rw [DoubleZeroSqrt.airyAvg_self] at this
  norm_num at this
  exact this

/-- `((3/2)K)^{2/3} = 2^{1/3} R(u) + O(u⁵)`, via the unitCube relation. -/
theorem CylinderZetaTaylor.Z_expansion :
    (fun u => ((3/2) * CylinderZetaTaylor.airyAverage u)^(2/3:ℝ) - (2:ℝ)^(1/3:ℝ) *
        CylinderZetaTaylor.zetaRatioTaylor u) =O[𝓝 0]
      (fun u => u^5) := by
  have hc : (0:ℝ) < (2:ℝ)^(1/3:ℝ) := by positivity
  have hK0 : ∀ u, 0 ≤ CylinderZetaTaylor.airyAverage u := fun u =>
      DoubleZeroSqrt.airyAvg_nonneg _ _ _
  refine Asymptotics.IsBigO.sub_of_pow_sub (n := 3) three_ne_zero hc.ne' ?_ ?_ ?_
  · have h1 := (CylinderZetaTaylor.airyAverage_tendsto.const_mul (3/2)).rpow_const (p := 2/3)
      (Or.inl (by positivity))
    convert h1 using 2
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) * ((2/3) * (2:ℝ)^(1/2:ℝ)) = (2:ℝ)^(1/2:ℝ) by ring,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  · have : Continuous fun u => (2:ℝ)^(1/3:ℝ) * CylinderZetaTaylor.zetaRatioTaylor u := by
        unfold CylinderZetaTaylor.zetaRatioTaylor; fun_prop
    simpa [CylinderZetaTaylor.zetaRatioTaylor] using this.tendsto 0
  · have e1 : ∀ u, (((3/2) * CylinderZetaTaylor.airyAverage u)^(2/3:ℝ))^3 = (9/4) *
        CylinderZetaTaylor.airyAverage u ^ 2 := by
      intro u
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := hK0 u; positivity),
        show (2/3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
    have hA := (CylinderZetaTaylor.airyAverage_expansion.mul
        ((CylinderZetaTaylor.airyAverage_tendsto.add
      ((by unfold CylinderZetaTaylor.airyAverageTaylor; fun_prop : Continuous fun u => Real.sqrt 2 *
             CylinderZetaTaylor.airyAverageTaylor u).tendsto
          0)).isBigO_one ℝ)).const_mul_left (9/4)
    have hB := Asymptotics.isBigO_pow_of_eventuallyEq_pow_mul (l := 𝓝 (0:ℝ)) (y := id) 5
      (f := fun u => (9/2) * CylinderZetaTaylor.airyAverageTaylor u ^ 2 - 2 *
          CylinderZetaTaylor.zetaRatioTaylor u ^ 3)
      (q := fun u : ℝ => 12642726098*u^7/27869801526123046875 - 126495637*u^6/24129698291015625 +
          441062309*u^5/9651879316406250 - 29489287*u^4/66184315312500 +
          316335933107*u^3/257034387456000000 - 188911973*u^2/57953280000000 +
          111563237*u/26078976000000 + 3059827/10348800000)
      (((by fun_prop : Continuous fun u : ℝ => 12642726098*u^7/27869801526123046875 -
              126495637*u^6/24129698291015625 + 441062309*u^5/9651879316406250 -
              29489287*u^4/66184315312500 + 316335933107*u^3/257034387456000000 -
              188911973*u^2/57953280000000 + 111563237*u/26078976000000 +
              3059827/10348800000).tendsto 0).isBigO_one ℝ)
      (Eventually.of_forall fun u => by
          simp only [CylinderZetaTaylor.airyAverageTaylor,
            CylinderZetaTaylor.zetaRatioTaylor, id]; ring)
    have hA' : _ =O[𝓝 (0:ℝ)] (fun u : ℝ => u^5) :=
        hA.trans (by simpa using isBigO_refl (fun u : ℝ => u^5) _)
    refine ((hA'.add hB).congr' (Eventually.of_forall fun u => ?_)
      (Eventually.of_forall fun u => by simp)).trans (isBigO_refl _ _)
    simp only [e1, mul_pow, CylinderZetaTaylor.c_cube]
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    linear_combination (-(9/4) * CylinderZetaTaylor.airyAverageTaylor u ^ 2) * h2

/-- `ζ(1+u) = u ((3/2)K(1+u))^{2/3}` (DLMF 12.10.39 as an Airy coordinate). -/
theorem CylinderZetaTaylor.zeta_eq {u : ℝ} (hu : -2 ≤ u) :
    pcfZeta (1 + u) = u * ((3/2) * CylinderZetaTaylor.airyAverage u)^(2/3:ℝ) := by
  rw [CylinderTurningPoint.eq_airyCoord (by linarith), DoubleZeroSqrt.airyCoord,
      CylinderZetaTaylor.airyAverage]
  ring_nf

/-- Forward expansion `ζ(1+u) = 2^{1/3} u R(u) + O(u⁶)`. -/
theorem CylinderZetaTaylor.zeta_expansion :
    (fun u => pcfZeta (1 + u) - (2:ℝ)^(1/3:ℝ) * (u * CylinderZetaTaylor.zetaRatioTaylor u)) =O[𝓝 0]
        (fun u => u^6) := by
  have h := (isBigO_refl (fun u : ℝ => u) (𝓝 0)).mul CylinderZetaTaylor.Z_expansion
  refine h.congr' ?_ (Eventually.of_forall fun u => by ring)
  filter_upwards [Ioi_mem_nhds (show (-2:ℝ) < 0 by norm_num)] with u hu
  rw [CylinderZetaTaylor.zeta_eq (le_of_lt hu)]; ring

/-- The printed inverse polynomial in `w = 2^{-1/3} ζ` minus `1`. -/
@[expose]
noncomputable def CylinderZetaTaylor.inverseTaylor (w : ℝ) : ℝ :=
  w-w^2/10+11*w^3/350-823*w^4/63000+150653*w^5/24255000

/-- The residual of the inversion, `(v R(v) - w)/w⁶`. -/
@[expose]
noncomputable def CylinderZetaTaylor.inversionResidual (w : ℝ) : ℝ :=
  w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(w*(
    783876931167548774559650287/13221689470271539282265625000000000000000
    - 143491386769361756420091123557*w/25451752230272713118361328125000000000000000)
    - 47119937620258209964619261/120197177002468538929687500000000000000)
    + 82288713654128684005237699/37776255629347255092187500000000000000)
    - 30517117985044689320850841/2158643178819843148125000000000000000)
    + 3043919389270844484453637/39248057796724420875000000000000000)
    - 392955749776850760448801/1090223827686789468750000000000000)
    + 3200410982445578048767/2076616814641503750000000000000)
    - 1444810931500592024107/207661681464150375000000000000)
    + 18399562789495057631/647257188979170000000000000)
    - 16908374496178801/160530056790468750000000) + 3148285199483107/8561603028825000000000)
    - 42209311381812853/32106011358093750000000) + 7972127151497/1853160828750000000)
    - 6165851047/463290207187500) + 146438784931/3529830150000000) - 14538540377/117661005000000)
    + 41220257/122245200000) - 90737/97453125) + 20917/6930000

/-- The printed inverse polynomial inverts `w ↦ w R(w)` to order `w⁵`. -/
theorem CylinderZetaTaylor.inversion_identity (w : ℝ) :
    CylinderZetaTaylor.inverseTaylor w *
        CylinderZetaTaylor.zetaRatioTaylor (CylinderZetaTaylor.inverseTaylor w) - w = w^6 *
        CylinderZetaTaylor.inversionResidual w := by
  unfold CylinderZetaTaylor.inverseTaylor CylinderZetaTaylor.zetaRatioTaylor
      CylinderZetaTaylor.inversionResidual; ring

/-- DLMF 12.10.41: with `w = 2^{-1/3} ζ`, `t(ζ) = 1 + w - w²/10 + 11w³/350 - 823w⁴/63000 +
150653w⁵/24255000 + O(ζ⁶)` as `ζ → 0`. -/
@[dlmf 12.10.E41]
theorem pcfInverseZeta_taylor  :
    (fun ζ : ℝ => let w:=2^(-1/3:ℝ)*ζ;
        pcfInverseZeta ζ-(1+w-w^2/10+11*w^3/350-823*w^4/63000+150653*w^5/24255000)) =O[𝓝 0]
        (fun ζ : ℝ => ζ^6) := by
  set k : ℝ := (2:ℝ)^(-1/3:ℝ) with hk
  set c : ℝ := (2:ℝ)^(1/3:ℝ) with hc
  have hck : c * k = 1 := by
    rw [hc, hk, ← Real.rpow_add (by norm_num)]; norm_num
  set v : ℝ → ℝ := fun ζ => CylinderZetaTaylor.inverseTaylor (k * ζ) with hv
  have hvc : Continuous v := by simp only [hv, CylinderZetaTaylor.inverseTaylor]; fun_prop
  have hv0 : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa [hv, CylinderZetaTaylor.inverseTaylor] using hvc.tendsto 0
  have hvO : v =O[𝓝 0] (fun ζ => ζ^1) := by
    refine Asymptotics.isBigO_pow_of_eventuallyEq_pow_mul (y := id) 1
      (q := fun ζ => k * (1 - (k*ζ)/10 + 11*(k*ζ)^2/350 - 823*(k*ζ)^3/63000
        + 150653*(k*ζ)^4/24255000)) ?_ (Eventually.of_forall fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => k * (1 - (k*ζ)/10 + 11*(k*ζ)^2/350
        - 823*(k*ζ)^3/63000 + 150653*(k*ζ)^4/24255000)).tendsto 0).isBigO_one ℝ
    · simp only [hv, CylinderZetaTaylor.inverseTaylor, id]; ring
  -- `ζ(1 + v) - ζ = O(ζ⁶)`
  have hE : (fun ζ => pcfZeta (1 + v ζ) - ζ) =O[𝓝 0] (fun ζ => ζ^6) := by
    have h1 : (fun ζ => pcfZeta (1 + v ζ) - c *
        (v ζ * CylinderZetaTaylor.zetaRatioTaylor (v ζ))) =O[𝓝 0]
        (fun ζ => ζ^6) := by
      refine (CylinderZetaTaylor.zeta_expansion.comp_tendsto hv0).trans ?_
      simpa [Function.comp_def] using hvO.pow 6
    have h2 : (fun ζ => c * (v ζ * CylinderZetaTaylor.zetaRatioTaylor (v ζ)) - ζ) =O[𝓝 0]
        (fun ζ => ζ^6) := by
      refine Asymptotics.isBigO_pow_of_eventuallyEq_pow_mul (y := id) 6
          (q := fun ζ => c * k^6 * CylinderZetaTaylor.inversionResidual (k*ζ))
        (((by unfold CylinderZetaTaylor.inversionResidual; fun_prop : Continuous fun ζ : ℝ => c *
                k^6 * CylinderZetaTaylor.inversionResidual (k*ζ)).tendsto
          0).isBigO_one ℝ) (Eventually.of_forall fun ζ => ?_)
      have := CylinderZetaTaylor.inversion_identity (k * ζ)
      simp only [hv, id]
      linear_combination c * this + ζ * hck
    exact (h1.add h2).congr (fun ζ => by ring) (fun _ => rfl)
  -- the analytic inverse
  have hp : AnalyticAt ℝ (fun s : ℝ => s + 1) 1 := analyticAt_id.add analyticAt_const
  obtain ⟨g, hga, -, hg1, hgl, hgr⟩ :=
    DoubleZeroSqrt.exists_analytic_inverse_airyCoord hp (by norm_num : (0:ℝ) < 1 + 1)
  have hf0 : DoubleZeroSqrt.airyCoord (fun s : ℝ => s + 1) 1 1 = 0 := by
      simp [DoubleZeroSqrt.airyCoord]
  have hfc : ContinuousAt (DoubleZeroSqrt.airyCoord (fun s : ℝ => s + 1) 1) 1 :=
    (DoubleZeroSqrt.continuous_airyCoord (continuous_id.add continuous_const) 1).continuousAt
  have hP : Tendsto (fun ζ => 1 + v ζ) (𝓝 0) (𝓝 1) := by
    simpa using hv0.const_add 1
  have hmain := Asymptotics.isBigO_sub_comp_of_leftInverse (hf0 ▸ hga.hasStrictDerivAt) hgl hfc hP
    (h := id) (by rw [hf0]; exact tendsto_id)
  -- `g = pcfInverseZeta` near `0`
  have hgP : ∀ᶠ ζ in 𝓝 (0:ℝ), g ζ = pcfInverseZeta ζ := by
    have hgc : Tendsto g (𝓝 0) (𝓝 1) := hg1 ▸ hga.continuousAt.tendsto
    have hneg : -(3*π/4)^(2/3:ℝ) < (0:ℝ) := by
      have : 0 < (3*π/4)^(2/3:ℝ) := by positivity
      linarith
    filter_upwards [hgr, hgc.eventually (Ioi_mem_nhds (show (-1:ℝ) < 1 by norm_num)),
      Ioi_mem_nhds hneg] with ζ h1 h2 h3
    have h2' : (-1:ℝ) < g ζ := h2
    refine (pcfInverseZeta_spec h3).2.2 (g ζ) h2' ?_
    rw [CylinderTurningPoint.eq_airyCoord h2'.le, h1]
  have hfP : ∀ᶠ ζ in 𝓝 (0:ℝ), DoubleZeroSqrt.airyCoord (fun s : ℝ => s + 1) 1 (1 + v ζ) =
      pcfZeta (1 + v ζ) := by
    filter_upwards [hP.eventually (Ioi_mem_nhds (show (-1:ℝ) < 1 by norm_num))] with ζ h
    exact (CylinderTurningPoint.eq_airyCoord (le_of_lt h)).symm
  have h3 := (hmain.congr' (hgP.mono fun ζ h =>
      show 1 + v ζ - g (id ζ) = 1 + v ζ - pcfInverseZeta ζ by simp only [id, h])
    (hfP.mono fun ζ h => show DoubleZeroSqrt.airyCoord (fun s : ℝ => s + 1) 1 (1 + v ζ) - id ζ =
      pcfZeta (1 + v ζ) - ζ by simp only [id, h])).trans hE
  refine h3.neg_left.congr (fun ζ => ?_) (fun _ => rfl)
  simp only [hv, CylinderZetaTaylor.inverseTaylor, hk]
  ring

/-- The product-form Airy coefficient alpha used in the turning-point expansion of the cylinder
functions. -/
@[expose,
  dlmf 12.10.E43]
def pcfAiryAlpha (m : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (2*m), (2*m+1+2*j:ℝ))/((m.factorial:ℝ)*144^m)

/-- The companion Airy coefficient beta, expressed as `-(6m+1)/(6m-1)` times alpha. -/
@[expose,
  dlmf 12.10.E43]
def pcfAiryBeta (m : ℕ) : ℝ :=
  -(6*m+1:ℝ)/(6*m-1:ℝ)*pcfAiryAlpha m

/-- The coefficient `Aₛ(ζ)` of the Airy-type expansions (DLMF 12.10.42), defined as the limit as `u
→ ζ`, `u ≠ ζ`, of `u^{-3s} ∑_{m=0}^{2s} βₘ φ(u)^{6(2s-m)} u_{2s-m}(t(u))`; this gives the value at
the removable singularity `ζ = 0`. Where the limit does not exist the value is a junk value;
`pcfAiryA_limit` asserts existence. -/
@[expose,
  dlmf 12.10.E42]
def pcfAiryA (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      (∑ m ∈ Finset.range (2*s+1),
      pcfAiryBeta m*(pcfPhi u)^(6*(2*s-m))*(pcfOlverU (2*s-m)).eval (pcfInverseZeta u))/u^(3*s+0))

/-- DLMF 12.10.42: for `ζ > -(3π/4)^{2/3}`, `Aₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `u^{-3s}
∑_{m=0}^{2s} βₘ φ(u)^{6(2s-m)} u_{2s-m}(t(u))` (the limit exists).
-/
@[dlmf 12.10.E42]
theorem pcfAiryA_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        (∑ m ∈ Finset.range (2*s+1),
        pcfAiryBeta m*(pcfPhi u)^(6*(2*s-m))*(pcfOlverU (2*s-m)).eval (pcfInverseZeta u))/u^(3*s+0))
        (𝓝[≠] ζ) (𝓝 (pcfAiryA s ζ)) := by
  sorry

/-- The coefficient `Bₛ(ζ)` of the Airy-type expansions (DLMF 12.10.42), defined as the limit as `u
→ ζ`, `u ≠ ζ`, of `-u^{-3s-2} ∑_{m=0}^{2s+1} αₘ φ(u)^{6(2s+1-m)} u_{2s+1-m}(t(u))`; existence of the
limit is `pcfAiryB_limit`. -/
@[expose,
  dlmf 12.10.E42]
def pcfAiryB (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      -(∑ m ∈ Finset.range (2*s+1+1),
      pcfAiryAlpha m*(pcfPhi u)^(6*(2*s+1-m))*(pcfOlverU (2*s+1-m)).eval
      (pcfInverseZeta u))/u^(3*s+2))

/-- DLMF 12.10.42: for `ζ > -(3π/4)^{2/3}`, `Bₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `-u^{-3s-2}
∑_{m=0}^{2s+1} αₘ φ(u)^{6(2s+1-m)} u_{2s+1-m}(t(u))`. -/
@[dlmf 12.10.E42]
theorem pcfAiryB_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        -(∑ m ∈ Finset.range (2*s+1+1),
        pcfAiryAlpha m*(pcfPhi u)^(6*(2*s+1-m))*(pcfOlverU (2*s+1-m)).eval
        (pcfInverseZeta u))/u^(3*s+2)) (𝓝[≠] ζ) (𝓝 (pcfAiryB s ζ)) := by
  sorry

/-- The coefficient `Cₛ(ζ)` of the Airy-type expansions of the derivatives (DLMF 12.10.46), defined
as the limit as `u → ζ`, `u ≠ ζ`, of `-u^{-3s-1} ∑_{m=0}^{2s+1} βₘ φ(u)^{6(2s+1-m)}
v_{2s+1-m}(t(u))`; existence of the limit is `pcfAiryC_limit`. -/
@[expose,
  dlmf 12.10.E46]
def pcfAiryC (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      -(∑ m ∈ Finset.range (2*s+1+1),
      pcfAiryBeta m*(pcfPhi u)^(6*(2*s+1-m))*(pcfOlverV (2*s+1-m)).eval
      (pcfInverseZeta u))/u^(3*s+1))

/-- DLMF 12.10.46: for `ζ > -(3π/4)^{2/3}`, `Cₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `-u^{-3s-1}
∑_{m=0}^{2s+1} βₘ φ(u)^{6(2s+1-m)} v_{2s+1-m}(t(u))`. -/
@[dlmf 12.10.E46]
theorem pcfAiryC_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        -(∑ m ∈ Finset.range (2*s+1+1),
        pcfAiryBeta m*(pcfPhi u)^(6*(2*s+1-m))*(pcfOlverV (2*s+1-m)).eval
        (pcfInverseZeta u))/u^(3*s+1)) (𝓝[≠] ζ) (𝓝 (pcfAiryC s ζ)) := by
  sorry

/-- The coefficient `Dₛ(ζ)` of the Airy-type expansions of the derivatives (DLMF 12.10.46), defined
as the limit as `u → ζ`, `u ≠ ζ`, of `u^{-3s} ∑_{m=0}^{2s} αₘ φ(u)^{6(2s-m)} v_{2s-m}(t(u))`;
existence of the limit is `pcfAiryD_limit`. -/
@[expose,
  dlmf 12.10.E46]
def pcfAiryD (s : ℕ) (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ =>
      (∑ m ∈ Finset.range (2*s+1),
      pcfAiryAlpha m*(pcfPhi u)^(6*(2*s-m))*(pcfOlverV (2*s-m)).eval (pcfInverseZeta u))/u^(3*s+0))

/-- DLMF 12.10.46: for `ζ > -(3π/4)^{2/3}`, `Dₛ(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `u^{-3s}
∑_{m=0}^{2s} αₘ φ(u)^{6(2s-m)} v_{2s-m}(t(u))`. -/
@[dlmf 12.10.E46]
theorem pcfAiryD_limit (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ =>
        (∑ m ∈ Finset.range (2*s+1),
        pcfAiryAlpha m*(pcfPhi u)^(6*(2*s-m))*(pcfOlverV (2*s-m)).eval
        (pcfInverseZeta u))/u^(3*s+0)) (𝓝[≠] ζ) (𝓝 (pcfAiryD s ζ)) := by
  sorry

/-- The logarithmic derivative of the cylinder Airy amplitude `pcfPhi` in the zeta coordinate. -/
@[expose,
  dlmf 12.10.E45]
def pcfAiryChi (ζ : ℝ) : ℝ :=
  deriv pcfPhi ζ/pcfPhi ζ

/-- DLMF 12.10.45: for `0 ≠ ζ > -(3π/4)^{2/3}`, `χ(ζ) = (1 - 2t(ζ) φ(ζ)⁶)/(4ζ)`. -/
@[dlmf 12.10.E45]
theorem pcfAiryChi_formula {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) (hz : ζ ≠ 0) :
    pcfAiryChi ζ=(1-2*pcfInverseZeta ζ*(pcfPhi ζ)^6)/(4*ζ) := by
  obtain ⟨d, hd, hdz, hT⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
  set t := pcfInverseZeta ζ with ht
  set B : ℝ → ℝ := fun u => u / (pcfInverseZeta u ^ 2 - 1) with hB
  have ht1 : t ^ 2 - 1 ≠ 0 := by
    rw [← hdz]; exact mul_ne_zero (pow_ne_zero 2 hd.ne') hz
  have hBζ : B ζ = (d^2)⁻¹ := by
    simp only [hB, ← ht, ← hdz]; field_simp
  have hB0 : 0 < B ζ := by rw [hBζ]; positivity
  have hBd : HasDerivAt B ((1 * (t^2 - 1) - ζ * (2 * t * d⁻¹)) / (t^2 - 1)^2) ζ := by
    have h2 : HasDerivAt (fun u => pcfInverseZeta u ^ 2 - 1) (2 * t * d⁻¹) ζ := by
      simpa [ht] using (hT.pow 2).sub_const 1
    exact (hasDerivAt_id ζ).div h2 ht1
  have hφ : pcfPhi =ᶠ[𝓝 ζ] fun u => B u ^ (1/4:ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    simp [pcfPhi, hu, hB]
  have hφd := hBd.rpow_const (p := 1/4) (Or.inl hB0.ne')
  have hφζ : pcfPhi ζ = B ζ ^ (1/4:ℝ) := hφ.self_of_nhds
  rw [pcfAiryChi, hφ.deriv_eq, hφd.deriv, hφζ]
  have h6 : (B ζ ^ (1/4:ℝ)) ^ 6 = B ζ * d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, show (1/4:ℝ) * (6:ℕ) = 1 + 1/2 by norm_num,
      Real.rpow_add hB0, Real.rpow_one, ← Real.sqrt_eq_rpow, hBζ, Real.sqrt_inv,
      Real.sqrt_sq hd.le]
  have h4 : B ζ ^ (1/4 - 1 : ℝ) = B ζ ^ (1/4:ℝ) * (B ζ)⁻¹ := by
    rw [Real.rpow_sub hB0, Real.rpow_one, div_eq_mul_inv]
  rw [h6, h4, hBζ]
  have hq : 0 < ((d^2)⁻¹) ^ (1/4:ℝ) := by positivity
  rw [← hdz]
  field_simp

/-- DLMF 12.10.44: `Cₛ(ζ) = χ(ζ) Aₛ(ζ) + Aₛ'(ζ) + ζ Bₛ(ζ)` and `D_{s+1}(ζ) = A_{s+1}(ζ) + χ(ζ) Bₛ(ζ)
+ Bₛ'(ζ)`, for `ζ > -(3π/4)^{2/3}`. -/
@[dlmf 12.10.E44]
theorem pcfAiryCD_derivative (s : ℕ) {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    pcfAiryC s ζ=pcfAiryChi ζ*pcfAiryA s ζ+deriv (pcfAiryA s) ζ+ζ*pcfAiryB s ζ ∧
        pcfAiryD (s+1) ζ=pcfAiryA (s+1) ζ+pcfAiryChi ζ*pcfAiryB s ζ+deriv (pcfAiryB s) ζ := by
  sorry

end DLMF.Confluent

end
