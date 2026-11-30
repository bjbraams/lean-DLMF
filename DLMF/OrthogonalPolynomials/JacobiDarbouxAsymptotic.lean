/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.OrthogonalPolynomials.JacobiDarbouxKernel
public import DLMF.AsymptoticApproximations.Sums.Basic
import DLMF.AsymptoticApproximations.Sums.Darboux
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating
import DLMFMathlib.Analysis.Complex.BoundarySquareRoot
import DLMF.AsymptoticApproximations.Sums.LegendreDarboux
import DLMFMathlib.Analysis.Complex.LaurentPowerSeries
import DLMF.Hypergeometric.Saalschutz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Darboux's method for the Jacobi generating function

The two reciprocal square-root singularities of the Jacobi generator yield its leading
interior-angle cosine, DLMF 18.15.4–18.15.5. The generating and comparison functions have
explicit Taylor coefficients, and their difference has an integrable first derivative at
each root. The proved `DLMF.AsymptoticApproximations.darboux_smooth_singular` then gives
an `o(1/n)` coefficient remainder. The leading angular amplitude and phase follow the
principal-power normalization in `JacobiDarbouxKernel`.

The weighted real-parameter result uses the proved Gamma-ratio error estimate
`DLMF.AsymptoticApproximations.LegendreDarboux.tendsto_nat_mul_gammaRatio_error`.
The fixed-angle `o(1/n)` estimate is weaker than the full uniform `O(n^(-3/2))` remainder
of DLMF 18.15.4–18.15.5. Complex parameters with real parts greater than `-1` are allowed
in the coefficient comparison; the two boundary roots must be distinct.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology ComplexConjugate Real Nat

namespace DLMF.OrthogonalPolynomials.JacobiDarboux
open DLMF.AsymptoticApproximations

/-- The Taylor coefficients of the factored Jacobi kernel are Jacobi polynomials. -/
theorem hasSum_generatingKernel {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re)
    (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => jacobiPolynomialP a b n (Real.cos θ) * z ^ n)
      (generatingKernel (exp (I * θ)) a b z) := by
  have hR : (1 - z / exp (I * θ)) ^ (1 / 2 : ℂ) *
      (1 - exp (I * θ) * z) ^ (1 / 2 : ℂ) =
        (1 - 2 * (Real.cos θ : ℂ) * z + z ^ 2) ^ (1 / 2 : ℂ) := by
    have h := congrArg Inv.inv (LegendreDarboux.generatingFunction_eq θ hz)
    simp only [LegendreDarboux.generatingFunction, LegendreDarboux.squareRootFactor,
      ofReal_neg, mul_neg] at h
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by norm_num] at h
    simp only [cpow_neg, mul_inv_rev, inv_inv] at h
    simpa only [div_eq_mul_inv, exp_neg, mul_comm] using h
  rw [generatingKernel_def, hR]
  simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    jacobi_generating_function ha hb (Real.abs_cos_le_one θ) hz

/-- The leading singular terms at the two reciprocal roots. -/
def rootComparison (w a b z : ℂ) : ℂ :=
  localKernel w a b 0 / (1 - z / w) ^ (1 / 2 : ℂ) +
    localKernel w⁻¹ a b 0 / (1 - z / w⁻¹) ^ (1 / 2 : ℂ)

/-- The defining two-term quotient for the Jacobi comparison. -/
theorem rootComparison_def (w a b z : ℂ) : rootComparison w a b z =
    localKernel w a b 0 / (1 - z / w) ^ (1 / 2 : ℂ) +
      localKernel w⁻¹ a b 0 / (1 - z / w⁻¹) ^ (1 / 2 : ℂ) := by
  simp only [rootComparison]

/-- Exchanging the reciprocal roots leaves the two-term comparison unchanged. -/
theorem rootComparison_inv (w a b : ℂ) :
    rootComparison w⁻¹ a b = rootComparison w a b := by
  funext z
  simp only [rootComparison_def, inv_inv, add_comm]

/-- The comparison is analytic on the closed unit disk away from the reciprocal roots. -/
theorem analyticAt_rootComparison {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1)
    (hzw : z ≠ w) (hzi : z ≠ w⁻¹) (a b : ℂ) :
    AnalyticAt ℂ (rootComparison w a b) z := by
  have hCut {u : ℂ} (hnu : ‖u‖ ≤ 1) (hu : u ≠ 1) : 1 - u ∈ slitPlane := by
    have hp : 0 ≤ (1 - u).re := by
      simp only [sub_re, one_re]
      linarith [(re_le_norm u).trans hnu]
    by_cases hi : (1 - u).im = 0
    · exact Or.inl (lt_of_le_of_ne hp fun he => hu
        (sub_eq_zero.mp (Complex.ext he.symm hi)).symm)
    · exact Or.inr hi
  have hTerm {v : ℂ} (hv : ‖v‖ = 1) (hzv : z ≠ v) (A : ℂ) :
      AnalyticAt ℂ (fun u : ℂ => A / (1 - u / v) ^ (1 / 2 : ℂ)) z := by
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    have hbase : 1 - z / v ∈ slitPlane := hCut
      (by rwa [norm_div, hv, div_one]) (fun he => hzv (by
        simpa only [one_mul] using (div_eq_iff hv0).mp he))
    have hbaseAnalytic : AnalyticAt ℂ (fun u : ℂ => 1 - u / v) z := by fun_prop
    exact analyticAt_const.fun_div (hbaseAnalytic.cpow analyticAt_const hbase)
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hbase)))
  exact (hTerm hw hzw (localKernel w a b 0)).fun_add
    (hTerm (by rw [norm_inv, hw, inv_one]) hzi (localKernel w⁻¹ a b 0))

/-- The derivative after removing both leading terms is locally integrable at either root. -/
theorem isBigO_deriv_generatingKernel_sub_rootComparison {w : ℂ} (hw : ‖w‖ = 1)
    (hwi : w ≠ w⁻¹) (a b : ℂ) :
    deriv (generatingKernel w a b - rootComparison w a b)
      =O[𝓝[puncturedDisc 1] w] fun z : ℂ => ‖z - w‖ ^ (-(1 / 2 : ℝ)) := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hCut {u : ℂ} (hnu : ‖u‖ ≤ 1) (hu : u ≠ 1) : 1 - u ∈ slitPlane := by
    have hp : 0 ≤ (1 - u).re := by
      simp only [sub_re, one_re]
      linarith [(re_le_norm u).trans hnu]
    by_cases hi : (1 - u).im = 0
    · exact Or.inl (lt_of_le_of_ne hp fun he => hu
        (sub_eq_zero.mp (Complex.ext he.symm hi)).symm)
    · exact Or.inr hi
  have h₁ : 1 - w ∈ slitPlane := hCut hw.le (by
    intro he
    apply hwi
    simp only [he, inv_one])
  have h₂ : 1 + w ∈ slitPlane := by
    convert hCut (u := -w) (by simpa only [norm_neg] using hw.le) (by
      intro he
      have hw' : w = -1 := neg_eq_iff_eq_neg.mp he
      apply hwi
      simp only [hw', inv_neg, inv_one]) using 1
    ring
  have h₃ : 1 - w ^ 2 ∈ slitPlane := hCut (by rw [norm_pow, hw, one_pow]) (by
    intro he
    apply hwi
    apply mul_right_cancel₀ hw0
    rw [← pow_two, he, inv_mul_cancel₀ hw0])
  let S (z : ℂ) := localKernel w a b 0 / (1 - z / w) ^ (1 / 2 : ℂ)
  let T (z : ℂ) := localKernel w⁻¹ a b 0 / (1 - z / w⁻¹) ^ (1 / 2 : ℂ)
  have hT : AnalyticAt ℂ T w := by
    have hbase : AnalyticAt ℂ (fun z : ℂ => 1 - z / w⁻¹) w := by fun_prop
    have hc : 1 - w / w⁻¹ ∈ slitPlane := by
      simpa only [div_inv_eq_mul, ← pow_two] using h₃
    exact analyticAt_const.fun_div (hbase.cpow analyticAt_const hc)
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hc)))
  have hFilter : 𝓝[puncturedDisc 1] w ≤ 𝓝[{z : ℂ | 1 - z / w ∈ slitPlane}] w := by
    apply nhdsWithin_mono
    intro z hz
    exact one_sub_div_mem_slitPlane_of_norm_lt (z := z) hw0 (by rw [hw]; exact hz.2)
  have hLeading := (isBigO_deriv_generatingKernel_sub_leading hw0 h₁ h₂ h₃ a b).mono hFilter
  have hOne : (fun _ : ℂ => (1 : ℝ)) =O[𝓝[puncturedDisc 1] w]
      fun z => ‖z - w‖ ^ (-(1 / 2 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    have hNear : ∀ᶠ z in 𝓝 w, ‖z - w‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1)] with z hz
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz)
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hn hz
    have hzw : z ≠ w := by
      intro he
      have hz1 := hz.2
      rw [he, hw] at hz1
      exact lt_irrefl 1 hz1
    have hp : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hn' : ‖z - w‖ ≤ 1 := hn.le
    simpa only [Real.norm_eq_abs, abs_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hn' (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hOther := (hT.deriv.continuousAt.tendsto.isBigO_one ℝ).mono
    nhdsWithin_le_nhds |>.trans hOne
  refine (hLeading.sub hOther).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzw : z ≠ w := by
    intro he
    have hz1 := hz.2
    rw [he, hw] at hz1
    exact lt_irrefl 1 hz1
  have hzi : z ≠ w⁻¹ := by
    intro he
    have hz1 := hz.2
    rw [he, norm_inv, hw, inv_one] at hz1
    exact lt_irrefl 1 hz1
  have hF := (analyticAt_generatingKernel hw hz.2.le hzw hzi a b).differentiableAt
  have hbase : AnalyticAt ℂ (fun u : ℂ => 1 - u / w) z := by fun_prop
  have hc := one_sub_div_mem_slitPlane_of_norm_lt (z := z) hw0 (by rw [hw]; exact hz.2)
  have hS : AnalyticAt ℂ S z := analyticAt_const.fun_div
    (hbase.cpow analyticAt_const hc)
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hc)))
  have hTz : DifferentiableAt ℂ T z := by
    have hbase' : AnalyticAt ℂ (fun u : ℂ => 1 - u / w⁻¹) z := by fun_prop
    have hc' := one_sub_div_mem_slitPlane_of_norm_lt (z := z) (inv_ne_zero hw0)
      (by rw [norm_inv, hw, inv_one]; exact hz.2)
    exact (analyticAt_const.fun_div (hbase'.cpow analyticAt_const hc')
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hc')))).differentiableAt
  have he : generatingKernel w a b - rootComparison w a b =
      (generatingKernel w a b - S) - T := by
    funext u
    simp only [Pi.sub_apply, rootComparison_def, S, T]
    ring
  rw [he, deriv_sub (hF.sub hS.differentiableAt) hTz]
  rfl

/-- The coefficients of the comparison are the two root phases times the half-binomial factor. -/
theorem hasSum_rootComparison {w : ℂ} (hw : ‖w‖ = 1) (a b : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (DLMF.Hypergeometric.pochhammer (1 / 2) n / n.factorial *
      (localKernel w a b 0 / w ^ n + localKernel w⁻¹ a b 0 / (w⁻¹) ^ n)) * z ^ n)
      (rootComparison w a b z) := by
  have h₁ := DLMF.Hypergeometric.hasSum_one_sub_cpow_neg (1 / 2) (z := z / w)
    (by simpa only [norm_div, hw, div_one] using hz)
  have h₂ := DLMF.Hypergeometric.hasSum_one_sub_cpow_neg (1 / 2) (z := z / w⁻¹)
    (by simpa only [norm_div, norm_inv, hw, inv_one, div_one] using hz)
  have h := (h₁.mul_left (localKernel w a b 0)).add
    (h₂.mul_left (localKernel w⁻¹ a b 0))
  convert h using 1
  · funext n
    simp only [div_eq_mul_inv]
    ring
  · simp only [rootComparison_def, cpow_neg, div_eq_mul_inv]
/-- At an interior real angle the two root coefficients combine into the Darboux cosine. -/
theorem rootComparison_coeff_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (a b : ℝ) (n : ℕ) :
    let w := exp (I * θ)
    let ψ := (a + b + 1) * θ / 2 - (a + 1 / 2) * Real.pi / 2
    let W := Real.sin (θ / 2) ^ (a + 1 / 2) * Real.cos (θ / 2) ^ (b + 1 / 2)
    DLMF.Hypergeometric.pochhammer (1 / 2) n / n.factorial *
        (localKernel w a b 0 / w ^ n + localKernel w⁻¹ a b 0 / (w⁻¹) ^ n) =
      ((Real.Gamma (n + 1 / 2) / Real.sqrt Real.pi / n.factorial *
        Real.cos (n * θ + ψ) / W : ℝ) : ℂ) := by
  let w := exp (I * θ)
  let ψ := (a + b + 1) * θ / 2 - (a + 1 / 2) * Real.pi / 2
  let W := Real.sin (θ / 2) ^ (a + 1 / 2) * Real.cos (θ / 2) ^ (b + 1 / 2)
  have hw : ‖w‖ = 1 := norm_exp_I_mul_ofReal θ
  have hwi : w ≠ w⁻¹ := by
    simpa only [w, exp_neg] using LegendreDarboux.phase_ne_neg_phase hθ
  have hA : localKernel w a b 0 = exp (-(ψ : ℂ) * I) / (2 * W) := by
    have h := localKernel_zero_exp hθ.1 hθ.2 a b
    have hp : (a + b + 1) / 2 * θ - (a + 1 / 2) * Real.pi / 2 = ψ := by
      dsimp only [ψ]
      ring_nf
    rw [hp] at h
    simpa only [w, mul_comm I (θ : ℂ), W, ofReal_mul, ofReal_ofNat] using h
  have hB : localKernel w⁻¹ a b 0 = exp ((ψ : ℂ) * I) / (2 * W) := by
    rw [localKernel_inv_zero hw hwi, hA, map_div₀, ← exp_conj]
    simp only [map_neg, map_mul, conj_ofReal, conj_I, map_ofNat, neg_mul_neg]
  have hpow : w ^ n = exp (((n : ℝ) * θ : ℝ) * I) := by
    dsimp only [w]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring_nf
  have hpow' : (w⁻¹) ^ n = exp (-(((n : ℝ) * θ : ℝ) : ℂ) * I) := by
    rw [inv_pow, hpow, ← exp_neg, neg_mul]
  have he₁ : exp (-(ψ : ℂ) * I) * exp (-(((n : ℝ) * θ : ℝ) : ℂ) * I) =
      exp (-(((n : ℝ) * θ + ψ : ℝ) : ℂ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring_nf
  have he₂ : exp ((ψ : ℂ) * I) * exp ((((n : ℝ) * θ : ℝ) : ℂ) * I) =
      exp ((((n : ℝ) * θ + ψ : ℝ) : ℂ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring_nf
  have hPhases : localKernel w a b 0 / w ^ n + localKernel w⁻¹ a b 0 / (w⁻¹) ^ n =
      (Real.cos (n * θ + ψ) : ℂ) / W := by
    rw [hA, hB, hpow, hpow']
    simp only [div_eq_mul_inv, ← exp_neg, neg_mul, neg_neg]
    calc
      _ = (exp (-(ψ : ℂ) * I) * exp (-(((n : ℝ) * θ : ℝ) : ℂ) * I) +
          exp ((ψ : ℂ) * I) * exp ((((n : ℝ) * θ : ℝ) : ℂ) * I)) * (2 * (W : ℂ))⁻¹ := by
        ring_nf
      _ = (exp (-(((n : ℝ) * θ + ψ : ℝ) : ℂ) * I) +
          exp ((((n : ℝ) * θ + ψ : ℝ) : ℂ) * I)) * (2 * (W : ℂ))⁻¹ := by rw [he₁, he₂]
      _ = _ := by
        rw [add_comm, ← Complex.two_cos, ← Complex.ofReal_cos]
        rw [mul_inv_rev]
        ring_nf
  have hCoeff : DLMF.Hypergeometric.pochhammer (1 / 2) n / n.factorial =
      ((Real.Gamma (n + 1 / 2) / Real.sqrt Real.pi / n.factorial : ℝ) : ℂ) := by
    have h := DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma
      (α := (1 / 2 : ℂ)) (by norm_num) n
    have hG : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
      rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
      norm_num
    have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2
      (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [hG] at h
    have hc : Complex.Gamma (1 / 2 + n) = ((Real.Gamma (n + 1 / 2) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      ring_nf
    rw [hc] at h
    push_cast
    rw [h]
    field_simp
  dsimp only
  rw [hCoeff, hPhases]
  dsimp only [ψ, W]
  push_cast
  ring_nf
/-- Darboux's method gives an `o(1/n)` error after the two algebraic root contributions.
The Jacobi parameters may be complex with real parts greater than `-1`; the two unit roots
must be distinct. -/
theorem tendsto_nat_mul_sub_rootComparison_coeff {a b : ℂ} (ha : -1 < a.re)
    (hb : -1 < b.re) (θ : ℝ) (hθ : exp (I * θ) ≠ exp (-(I * θ))) :
    let w := exp (I * θ)
    Tendsto (fun n : ℕ => (jacobiPolynomialP a b n (Real.cos θ) -
      DLMF.Hypergeometric.pochhammer (1 / 2) n / n.factorial *
        (localKernel w a b 0 / w ^ n + localKernel w⁻¹ a b 0 / (w⁻¹) ^ n)) * (n : ℂ))
      atTop (𝓝 0) := by
  let w := exp (I * θ)
  let F := generatingKernel w a b
  let G := rootComparison w a b
  let Z : Finset ℂ := {w, w⁻¹}
  have hw : ‖w‖ = 1 := norm_exp_I_mul_ofReal θ
  have hwi : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hne : w ≠ w⁻¹ := by simpa only [w, exp_neg] using hθ
  have hZ : ∀ u ∈ Z, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hw
    · rw [Finset.mem_singleton] at hu
      simpa only [hu] using hwi
  have hroots {z : ℂ} (hz : ‖z‖ < 1) : z ≠ w ∧ z ≠ w⁻¹ := by
    constructor
    · intro he
      rw [he, hw] at hz
      exact lt_irrefl 1 hz
    · intro he
      rw [he, hwi] at hz
      exact lt_irrefl 1 hz
  have hF {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ w) (hz₂ : z ≠ w⁻¹) :
      AnalyticAt ℂ F z := analyticAt_generatingKernel hw hz hz₁ hz₂ a b
  have hG {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ w) (hz₂ : z ≠ w⁻¹) :
      AnalyticAt ℂ G z := analyticAt_rootComparison hw hz hz₁ hz₂ a b
  have hFd : DifferentiableOn ℂ F (puncturedDisc 1) := by
    intro z hz
    exact (hF hz.2.le (hroots hz.2).1 (hroots hz.2).2).differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G (puncturedDisc 1) := by
    intro z hz
    exact (hG hz.2.le (hroots hz.2).1 (hroots hz.2).2).differentiableAt.differentiableWithinAt
  have hext : ∀ k ≤ (1 : ℕ), ∃ hk : ℂ → ℂ,
      ContinuousOn hk ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ 1} \ Z) ∧
        EqOn hk (iteratedDeriv k (F - G)) (puncturedDisc 1) := by
    intro k _
    refine ⟨iteratedDeriv k (F - G), ?_, fun _ _ => rfl⟩
    intro z hz
    have hz₁ : z ≠ w := fun he => hz.2 (by simp [Z, he])
    have hz₂ : z ≠ w⁻¹ := fun he => hz.2 (by simp [Z, he])
    rw [iteratedDeriv_eq_iterate]
    exact ((hF hz.1.2 hz₁ hz₂).sub (hG hz.1.2 hz₁ hz₂)).iterated_deriv k
      |>.continuousAt.continuousWithinAt
  have hsing : ∀ u ∈ Z, iteratedDeriv 1 (F - G) =O[𝓝[puncturedDisc 1] u]
      fun z => ‖z - u‖ ^ ((1 / 2 : ℝ) - 1) := by
    intro u hu
    rw [iteratedDeriv_one]
    norm_num only [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact isBigO_deriv_generatingKernel_sub_rootComparison hw hne a b
    · rw [Finset.mem_singleton] at hu
      subst u
      have h := isBigO_deriv_generatingKernel_sub_rootComparison hwi
        (by simpa only [inv_inv] using hne.symm) a b
      have hFinv : generatingKernel w⁻¹ a b = generatingKernel w a b :=
        funext (generatingKernel_inv w a b)
      simpa only [hFinv, rootComparison_inv] using h
  have hD := darboux_smooth_singular (f := F) (g := G) (r := 1) (by norm_num)
    hFd hGd hZ hext (fun _ => (1 / 2 : ℝ)) (by intro _ _; norm_num) hsing
    (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hFc : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) (1 / 2)) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      linarith
    exact (hF hz1.le (hroots hz1).1 (hroots hz1).2).differentiableAt.differentiableWithinAt
  have hGc : DifferentiableOn ℂ G (Metric.closedBall (0 : ℂ) (1 / 2)) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      linarith
    exact (hG hz1.le (hroots hz1).1 (hroots hz1).2).differentiableAt.differentiableWithinAt
  let c : ℕ → ℂ := fun n => DLMF.Hypergeometric.pochhammer (1 / 2) n / n.factorial *
    (localKernel w a b 0 / w ^ n + localKernel w⁻¹ a b 0 / (w⁻¹) ^ n)
  have hcf : ∀ n : ℕ, DLMF.AlgebraicAnalytic.laurentCoeff F 0 (1 / 2) n =
      jacobiPolynomialP a b n (Real.cos θ) := by
    intro n
    apply Complex.circleIntegral_mul_zpow_neg_nat_eq (by norm_num) hFc
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    simpa only [zero_add] using hasSum_generatingKernel ha hb θ
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hcg : ∀ n : ℕ, DLMF.AlgebraicAnalytic.laurentCoeff G 0 (1 / 2) n = c n := by
    intro n
    apply Complex.circleIntegral_mul_zpow_neg_nat_eq (by norm_num) hGc
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    simpa only [zero_add] using hasSum_rootComparison hw a b
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hN := hD.comp ((tendsto_natCast_atTop_atTop (R := ℤ)).mono_right atTop_le_cofinite)
  simpa only [Function.comp_def, Complex.ofReal_one, hcf, hcg, one_zpow, mul_one, pow_one,
    abs_of_nonneg (Int.natCast_nonneg _), Int.cast_natCast] using hN

/-- On every fixed interior angle the weighted Jacobi Darboux remainder is `o(1/n)`.
This estimate is weaker than the full `O(n^(-3/2))` remainder in DLMF 18.15.4–18.15.5. -/
theorem tendsto_nat_mul_weighted_jacobiPolynomialP_sub_darboux {a b θ : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hθ : θ ∈ Ioo 0 Real.pi) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ‖((Real.sin (θ / 2) ^ (a + 1 / 2) * Real.cos (θ / 2) ^ (b + 1 / 2) : ℝ) : ℂ) *
          jacobiPolynomialP a b n (Real.cos θ) -
        (((n : ℝ) ^ (-(1 / 2) : ℝ) *
          Real.cos (((n : ℝ) + (a + b + 1) / 2) * θ - (a + 1 / 2) * Real.pi / 2) /
            Real.sqrt Real.pi : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  let w := exp (I * θ)
  let ψ := (a + b + 1) * θ / 2 - (a + 1 / 2) * Real.pi / 2
  let W := Real.sin (θ / 2) ^ (a + 1 / 2) * Real.cos (θ / 2) ^ (b + 1 / 2)
  have hW : W ≠ 0 := by
    have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    exact (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hc _)).ne'
  let c : ℕ → ℂ := fun n => ((Real.Gamma (n + 1 / 2) / Real.sqrt Real.pi / n.factorial *
    Real.cos (n * θ + ψ) : ℝ) : ℂ)
  let l : ℕ → ℂ := fun n => (((n : ℝ) ^ (-(1 / 2) : ℝ) *
    Real.cos (n * θ + ψ) / Real.sqrt Real.pi : ℝ) : ℂ)
  have hPhase (n : ℕ) : n * θ + ψ =
      ((n : ℝ) + (a + b + 1) / 2) * θ - (a + 1 / 2) * Real.pi / 2 := by
    dsimp only [ψ]
    ring_nf
  have hc (n : ℕ) : DLMF.Hypergeometric.pochhammer (1 / 2) n / n.factorial *
      (localKernel w a b 0 / w ^ n + localKernel w⁻¹ a b 0 / (w⁻¹) ^ n) =
        c n / (W : ℂ) := by
    simpa only [c, ψ, W, ofReal_div] using rootComparison_coeff_eq hθ a b n
  have hN := (tendsto_nat_mul_sub_rootComparison_coeff (a := (a : ℂ))
    (b := (b : ℂ)) (by simpa only [ofReal_re] using ha) (by simpa only [ofReal_re] using hb)
      θ (LegendreDarboux.phase_ne_neg_phase hθ)).const_mul (W : ℂ)
  simp only [mul_zero] at hN
  have hNc : Tendsto (fun n : ℕ => ((W : ℂ) *
      jacobiPolynomialP a b n (Real.cos θ) - c n) * (n : ℂ)) atTop (𝓝 0) := by
    have halg (P C W N : ℂ) (hW : W ≠ 0) : W * ((P - C / W) * N) =
        (W * P - C) * N := by field_simp [hW]
    refine hN.congr' (Eventually.of_forall fun n => ?_)
    rw [hc n]
    exact halg _ _ _ _ (ofReal_ne_zero.mpr hW)
  have hPc : Tendsto (fun n : ℕ => (n : ℝ) * ‖(W : ℂ) *
      jacobiPolynomialP a b n (Real.cos θ) - c n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def, norm_mul, Complex.norm_natCast, mul_comm] using
      continuous_norm.tendsto (0 : ℂ) |>.comp hNc
  have hΓ : Tendsto (fun n : ℕ => (n : ℝ) *
      |Real.Gamma (n + 1 / 2) / n.factorial - (n : ℝ) ^ (-(1 / 2) : ℝ)|) atTop (𝓝 0) := by
    have hh := LegendreDarboux.tendsto_nat_mul_gammaRatio_error
    convert hh using 1
    ext n
    have hGN : Gamma ((n : ℂ) + 1 / 2) = ((Real.Gamma (n + 1 / 2) : ℝ) : ℂ) := by
      rw [← Gamma_ofReal]
      push_cast
      ring_nf
    have hpn : (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = (n : ℂ) ^ (-(1 / 2) : ℂ) := by
      rw [ofReal_cpow (Nat.cast_nonneg n)]
      norm_num
    rw [hGN, Gamma_nat_eq_factorial, ← hpn, ← ofReal_natCast, ← ofReal_div,
      ← ofReal_sub, norm_real, Real.norm_eq_abs]
  let K : ℝ := 1 / Real.sqrt Real.pi
  have hK : 0 ≤ K := by positivity
  have hcl : Tendsto (fun n : ℕ => (n : ℝ) * ‖c n - l n‖) atTop (𝓝 0) := by
    have hb (n : ℕ) : ‖c n - l n‖ ≤ K *
        |Real.Gamma (n + 1 / 2) / n.factorial - (n : ℝ) ^ (-(1 / 2) : ℝ)| := by
      have he : c n - l n = ((K *
          (Real.Gamma (n + 1 / 2) / n.factorial - (n : ℝ) ^ (-(1 / 2) : ℝ)) *
          Real.cos (n * θ + ψ) : ℝ) : ℂ) := by
        dsimp only [c, l, K]
        push_cast
        ring_nf
      rw [he, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hlim : Tendsto (fun n : ℕ => K * ((n : ℝ) *
        |Real.Gamma (n + 1 / 2) / n.factorial - (n : ℝ) ^ (-(1 / 2) : ℝ)|))
        atTop (𝓝 0) := by simpa only [mul_zero] using hΓ.const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
    exact Eventually.of_forall fun n => by
      simpa only [mul_left_comm (n : ℝ) K] using
        mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg n)
  have ht := hPc.add hcl
  simp only [zero_add] at ht
  have hOut : Tendsto (fun n : ℕ => (n : ℝ) *
      ‖(W : ℂ) * jacobiPolynomialP a b n (Real.cos θ) - l n‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
    exact Eventually.of_forall fun n => by
      have htri := norm_sub_le_norm_sub_add_norm_sub ((W : ℂ) *
        jacobiPolynomialP a b n (Real.cos θ)) (c n) (l n)
      simpa only [mul_add] using mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n)
  simpa only [W, l, hPhase] using hOut

end DLMF.OrthogonalPolynomials.JacobiDarboux
