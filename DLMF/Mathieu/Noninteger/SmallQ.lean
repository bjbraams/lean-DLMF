/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.Properties
import all DLMF.Mathieu.Noninteger.CoefficientPaths
import DLMF.Mathieu.Noninteger.RealContinuation
import DLMF.Mathieu.Noninteger.ExpSeries
import DLMF.Mathieu.ParameterAnalyticity
import DLMF.Mathieu.Properties.Spectra
import DLMF.Mathieu.Properties.FloquetExponents
import TauCeti.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Local continuation of noninteger-order Mathieu functions

The characteristic condition has a simple root at zero coupling for each noninteger order.
Its local analytic branch determines a Floquet solution, whose Fourier coefficients acquire
the prescribed normalization through a local square root of the bilinear norm.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace DLMF.Mathieu

/-- The noninteger assumption excludes the zeros of the sine in the characteristic derivative. -/
private theorem sin_pi_mul_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    Complex.sin (π * ν) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply hν k
  apply mul_left_cancel₀ hp
  rw [hk, mul_comm (k : ℂ)]

/-- The discriminant minus the prescribed characteristic value. -/
private def localCharacteristic (ν : ℂ) (p : ℂ × ℂ) : ℂ :=
  mathieuWI p.2 p.1 π - Complex.cos (π * ν)

/-- The local Floquet characteristic is analytic in its parameters. -/
private theorem analyticAt_localCharacteristic (ν : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (localCharacteristic ν) p := by
  let E (p : ℂ × ℂ) : (ℂ × ℂ) × ℂ := ((p.2, p.1), π)
  have hE : AnalyticAt ℂ E p := (analyticAt_snd.prod analyticAt_fst).prod analyticAt_const
  exact ((analyticAt_fst.comp (analyticAt_mathieuWI_jet (E p))).comp hE).sub analyticAt_const

/-- At zero coupling the characteristic reduces to a cosine difference. -/
private theorem localCharacteristic_q_zero (ν s : ℂ) :
    localCharacteristic ν (0, s ^ 2) = Complex.cos (π * s) - Complex.cos (π * ν) := by
  rw [localCharacteristic, mathieuWI_q_zero rfl, mul_comm s]

/-- At the unperturbed eigenvalue the characteristic derivative with respect to the eigenvalue
is nonzero. -/
private theorem deriv_localCharacteristic_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    deriv (fun a => localCharacteristic ν (0, a)) (ν ^ 2) ≠ 0 := by
  let F (a : ℂ) := localCharacteristic ν (0, a)
  have ha : AnalyticAt ℂ F (ν ^ 2) :=
    (analyticAt_localCharacteristic ν (0, ν ^ 2)).comp (analyticAt_const.prod analyticAt_id)
  have h₁ := ha.differentiableAt.hasDerivAt.comp (h := fun s : ℂ => s ^ 2)
    ν (hasDerivAt_pow 2 ν)
  have h₂ : HasDerivAt (fun s : ℂ => Complex.cos (π * s) - Complex.cos (π * ν))
      (-Complex.sin (π * ν) * π) ν := by
    simpa only [id, one_mul, mul_one] using
      (((hasDerivAt_id ν).const_mul (π : ℂ)).ccos.sub_const (Complex.cos (π * ν)))
  have he : F ∘ (fun s : ℂ => s ^ 2) =
      fun s => Complex.cos (π * s) - Complex.cos (π * ν) :=
    funext fun s => localCharacteristic_q_zero ν s
  rw [he] at h₁
  intro hz
  have hu := h₁.unique h₂
  change deriv F (ν ^ 2) * _ = _ at hu
  rw [show deriv F (ν ^ 2) = 0 from hz, zero_mul] at hu
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (mul_ne_zero (neg_ne_zero.mpr (sin_pi_mul_ne_zero hν)) hp) hu.symm

/-- The simple characteristic root has a local analytic graph, isolating it uniformly
in a fixed neighborhood of the unperturbed eigenvalue. -/
private theorem exists_localMathieuRoot {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∃ (g : ℂ → ℂ) (r s : ℝ), 0 < r ∧ 0 < s ∧ g 0 = ν ^ 2 ∧
      AnalyticOnNhd ℂ g (Metric.ball 0 r) ∧
      (∀ q ∈ Metric.ball 0 r, g q ∈ Metric.ball (ν ^ 2) s ∧ IsMathieuCharExp (g q) q ν) ∧
      ∀ q ∈ Metric.ball 0 r, ∀ a ∈ Metric.ball (ν ^ 2) s, IsMathieuCharExp a q ν → a = g q := by
  have hz : localCharacteristic ν (0, ν ^ 2) = 0 := by rw [localCharacteristic_q_zero, sub_self]
  obtain ⟨g, hg, hg₀, hzero, hgraph⟩ :=
    (analyticAt_localCharacteristic ν (0, ν ^ 2)).exists_analyticAt_eventually_eq_zero_iff
      hz (deriv_localCharacteristic_ne_zero hν)
  obtain ⟨s, hs, hS⟩ := Metric.eventually_nhds_iff.mp hgraph
  have hSpectral : ∀ᶠ q in 𝓝 (0 : ℂ), g q ∈ Metric.ball (ν ^ 2) s := by
    have hc := hg.continuousAt
    rw [ContinuousAt, hg₀] at hc
    exact hc (Metric.ball_mem_nhds _ hs)
  obtain ⟨r₀, hr₀, hR⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hzero.and hSpectral))
  let r := min r₀ s
  have hr : 0 < r := lt_min hr₀ hs
  refine ⟨g, r, s, hr, hs, hg₀, ?_, ?_, ?_⟩
  · intro q hq
    exact (hR (Metric.ball_subset_ball (min_le_left _ _) hq)).1
  · intro q hq
    obtain ⟨-, hq₀, hqg⟩ := hR (Metric.ball_subset_ball (min_le_left _ _) hq)
    exact ⟨hqg, (sub_eq_zero.mp hq₀).symm⟩
  · intro q hq a ha h
    have hp : (q, a) ∈ Metric.ball ((0 : ℂ), ν ^ 2) s := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.ball_subset_ball (min_le_right _ _) hq, ha⟩
    exact ((hS hp).mp (sub_eq_zero.mpr h.symm)).symm

/-- The initial scale of the explicit Floquet solution. -/
private def localFloquetScale (ν : ℂ) : ℂ := mathieuWII (ν ^ 2) 0 π

/-- Nonintegrality excludes a vanishing local Floquet scale. -/
private theorem localFloquetScale_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    localFloquetScale ν ≠ 0 := by
  have h₀ : ν ≠ 0 := by simpa using (hν 0).symm
  rw [localFloquetScale, mathieuWII_q_zero rfl h₀, mul_comm ν]
  exact div_ne_zero (sin_pi_mul_ne_zero hν) h₀

/-- The Floquet solution divided by its uncoupled initial scale. -/
private def localFloquetSolution (ν a q z : ℂ) : ℂ :=
  (mathieuWII a q π * mathieuWI a q z +
    (Complex.exp (π * I * ν) - mathieuWI a q π) * mathieuWII a q z) / localFloquetScale ν

/-- At zero coupling this scale gives the Fourier mode without a prefactor. -/
private theorem localFloquetSolution_q_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (z : ℂ) :
    localFloquetSolution ν (ν ^ 2) 0 z = Complex.exp (I * ν * z) := by
  have h₀ : ν ≠ 0 := by simpa using (hν 0).symm
  have hsin := sin_pi_mul_ne_zero hν
  have hform : Complex.exp (π * I * ν) =
      Complex.cos (ν * π) + Complex.sin (ν * π) * I := by
    rw [show (π : ℂ) * I * ν = (ν * π) * I by ring, Complex.exp_mul_I]
  rw [localFloquetSolution, localFloquetScale, mathieuWI_q_zero rfl, mathieuWI_q_zero rfl,
    mathieuWII_q_zero rfl h₀, mathieuWII_q_zero rfl h₀, hform,
    show I * ν * z = (ν * z) * I by ring, Complex.exp_mul_I]
  have hsin' : Complex.sin (ν * π) ≠ 0 := by simpa only [mul_comm ν] using hsin
  field_simp [h₀, hsin']
  ring

/-- On the characteristic branch the scaled function has the required multiplier. -/
private theorem isFloquetSolution_localFloquetSolution {ν a q : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (h : IsMathieuCharExp a q ν) :
    IsFloquetSolution a q ν (localFloquetSolution ν a q) := by
  let w (z : ℂ) := mathieuWII a q π * mathieuWI a q z +
    (Complex.exp (π * I * ν) - mathieuWI a q π) * mathieuWII a q z
  have hw : IsFloquetSolution a q ν w :=
    isFloquetSolution_mathieuWII_pi_mul_add (exp_pi_mul_I_mul_ne_inv hν) h
  have he : localFloquetSolution ν a q = fun z => (localFloquetScale ν)⁻¹ * w z := by
    funext z
    dsimp only [localFloquetSolution, w]
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  refine ⟨hw.1.const_mul _, ?_, fun z => ?_⟩
  · intro hz
    apply hw.2.1
    funext z
    have hz' := congrFun hz z
    exact (mul_eq_zero.mp hz').resolve_left (inv_ne_zero (localFloquetScale_ne_zero hν))
  · change (localFloquetScale ν)⁻¹ * w (z + π) = _
    rw [hw.2.2 z]
    ring

/-- Joint continuity of the unnormalized Floquet solution in the two parameters and the argument. -/
private theorem continuous_localFloquetSolution (ν : ℂ) :
    Continuous (fun p : (ℂ × ℂ) × ℂ => localFloquetSolution ν p.1.2 p.1.1 p.2) := by
  let E (p : (ℂ × ℂ) × ℂ) := (p.2, p.1.2, p.1.1)
  let Eπ (p : (ℂ × ℂ) × ℂ) := ((π : ℂ), p.1.2, p.1.1)
  have hc : Continuous E := by fun_prop
  have hcπ : Continuous Eπ := by fun_prop
  have h1 := differentiable_mathieuWI_mathieuWII.1.continuous
  have h2 := differentiable_mathieuWI_mathieuWII.2.continuous
  unfold localFloquetSolution
  exact (((h2.comp hcπ).mul (h1.comp hc)).add
    ((continuous_const.sub (h1.comp hcπ)).mul (h2.comp hc))).div_const _

/-- The Floquet Fourier coefficients before normalization. -/
private def localFloquetCoeff (ν a q : ℂ) (n : ℤ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π,
    localFloquetSolution ν a q x * Complex.exp (-(I * (ν + 2 * n) * x))

/-- The local Fourier coefficients depend continuously on the parameters. -/
private theorem continuous_localFloquetCoeff (ν : ℂ) (n : ℤ) :
    Continuous (fun p : ℂ × ℂ => localFloquetCoeff ν p.2 p.1 n) := by
  unfold localFloquetCoeff
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((continuous_localFloquetSolution ν).comp
    (by fun_prop : Continuous (fun p : (ℂ × ℂ) × ℝ => (p.1, (p.2 : ℂ))))).mul (by fun_prop)

/-- On the characteristic branch the integral coefficients give the Floquet expansion. -/
private theorem localFloquetCoeff_fourier {ν a q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hc : IsMathieuCharExp a q ν) :
    Summable (fun n => ‖localFloquetCoeff ν a q n‖) ∧
      (∀ z, HasSum (fun n => localFloquetCoeff ν a q n * Complex.exp (I * (ν + 2 * n) * z))
        (localFloquetSolution ν a q z)) ∧
      ∀ n : ℤ, q * localFloquetCoeff ν a q (n + 1) -
        (a - (ν + 2 * n) ^ 2) * localFloquetCoeff ν a q n +
          q * localFloquetCoeff ν a q (n - 1) = 0 := by
  obtain ⟨c, hsum, hhas, hrec⟩ := (isFloquetSolution_localFloquetSolution hν hc).exists_fourier
  have hs : Summable (fun n => ‖c n‖) := by simpa using hsum 0
  have he : c = localFloquetCoeff ν a q := by
    funext n
    have hh := integral_tsum_exp_series_mul_exp (ν := ν) hs n
    simp only [fun x : ℝ => (hhas x).tsum_eq] at hh
    unfold localFloquetCoeff
    rw [hh]
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hp]
  subst he
  exact ⟨hs, hhas, hrec⟩

/-- The bilinear sum of the squares of the unnormalized Fourier coefficients. -/
private def localFloquetNorm (ν a q : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π, localFloquetSolution ν a q x * localFloquetSolution ν a q (-x)

/-- The quadratic Floquet normalization varies continuously. -/
private theorem continuous_localFloquetNorm (ν : ℂ) :
    Continuous (fun p : ℂ × ℂ => localFloquetNorm ν p.2 p.1) := by
  unfold localFloquetNorm
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hW := continuous_localFloquetSolution ν
  exact (hW.comp (by fun_prop : Continuous (fun p : (ℂ × ℂ) × ℝ => (p.1, (p.2 : ℂ))))).mul
    (hW.comp (by fun_prop : Continuous (fun p : (ℂ × ℂ) × ℝ => (p.1, -(p.2 : ℂ)))))

/-- The unperturbed Floquet normalization equals one. -/
private theorem localFloquetNorm_q_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    localFloquetNorm ν (ν ^ 2) 0 = 1 := by
  have h (x : ℝ) :
      localFloquetSolution ν (ν ^ 2) 0 x * localFloquetSolution ν (ν ^ 2) 0 (-(x : ℂ)) = 1 := by
    rw [localFloquetSolution_q_zero hν, localFloquetSolution_q_zero hν, ← Complex.exp_add]
    rw [show I * ν * x + I * ν * -(x : ℂ) = 0 by ring, Complex.exp_zero]
  unfold localFloquetNorm
  simp_rw [h, intervalIntegral.integral_const, sub_zero]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simpa only [Complex.real_smul, mul_one] using inv_mul_cancel₀ hp

/-- At zero coupling the central coefficient is one. -/
private theorem localFloquetCoeff_q_zero_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    localFloquetCoeff ν (ν ^ 2) 0 0 = 1 := by
  rw [← localFloquetNorm_q_zero hν]
  unfold localFloquetCoeff localFloquetNorm
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [localFloquetSolution_q_zero hν, Int.cast_zero, mul_zero, add_zero, mul_neg]

/-- The squared Fourier coefficients sum to the local normalization. -/
private theorem hasSum_localFloquetCoeff_sq {ν a q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hc : IsMathieuCharExp a q ν) :
    HasSum (fun n => localFloquetCoeff ν a q n ^ 2) (localFloquetNorm ν a q) := by
  obtain ⟨hs, hhas, -⟩ := localFloquetCoeff_fourier hν hc
  have hs2 : Summable (fun n => localFloquetCoeff ν a q n ^ 2) :=
    Summable.of_norm (by simpa only [norm_pow] using summable_sq_of_summable_norm hs)
  have hcont : Continuous (fun x : ℝ =>
      ∑' m : ℤ, localFloquetCoeff ν a q m * Complex.exp (I * (ν + 2 * m) * x)) := by
    simp only [fun x : ℝ => (hhas x).tsum_eq]
    exact (isFloquetSolution_localFloquetSolution hν hc).1.differentiable.continuous.comp
      Complex.continuous_ofReal
  have h := integral_tsum_exp_series_mul_neg hs hcont hs2.hasSum
  simp only [fun x : ℝ => (hhas x).tsum_eq, fun x : ℝ => (hhas (-(x : ℂ))).tsum_eq] at h
  unfold localFloquetNorm
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Real.pi_ne_zero), one_mul]
  exact hs2.hasSum

/-- The analytic square root centered at one fixes the sign at zero coupling. -/
private def localNormedCoeff (ν a q : ℂ) (n : ℤ) : ℂ :=
  localFloquetCoeff ν a q n / (localFloquetNorm ν a q ^ ((1 / 2 : ℂ)))

/-- The normalized central coefficient starts at one. -/
private theorem localNormedCoeff_q_zero_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    localNormedCoeff ν (ν ^ 2) 0 0 = 1 := by
  simp [localNormedCoeff, localFloquetCoeff_q_zero_zero hν, localFloquetNorm_q_zero hν]

/-- Squaring the principal half power recovers the local normalization. -/
private theorem localFloquetNorm_cpow_sq (ν a q : ℂ) :
    (localFloquetNorm ν a q ^ (1 / 2 : ℂ)) ^ 2 = localFloquetNorm ν a q := by
  rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num,
    Complex.cpow_one]

/-- The square root stays nonzero where the normalization avoids the cut. -/
private theorem localFloquetNorm_cpow_ne_zero {ν a q : ℂ} (hN : 0 < (localFloquetNorm ν a q).re) :
    localFloquetNorm ν a q ^ (1 / 2 : ℂ) ≠ 0 := by
  intro hz
  have he := localFloquetNorm_cpow_sq ν a q
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  simp only [← he, Complex.zero_re, lt_self_iff_false] at hN

/-- The normalized coefficients vary continuously at regular parameters. -/
private theorem continuousAt_localNormedCoeff {ν : ℂ} {p : ℂ × ℂ}
    (hN : 0 < (localFloquetNorm ν p.2 p.1).re) (n : ℤ) :
    ContinuousAt (fun p : ℂ × ℂ => localNormedCoeff ν p.2 p.1 n) p := by
  refine (continuous_localFloquetCoeff ν n).continuousAt.div ?_ (localFloquetNorm_cpow_ne_zero hN)
  have hF : ContinuousAt (fun y : ℂ => y ^ (1 / 2 : ℂ)) (localFloquetNorm ν p.2 p.1) :=
    continuousAt_cpow_const (Or.inl hN)
  have hc : ContinuousAt (fun p : ℂ × ℂ => localFloquetNorm ν p.2 p.1) p :=
    (continuous_localFloquetNorm ν).continuousAt
  exact ContinuousAt.comp (f := fun p : ℂ × ℂ => localFloquetNorm ν p.2 p.1) hF hc

/-- The normalized Fourier coefficients satisfy the defining recurrence and bilinear norm. -/
private theorem isMeCoeffSeq_localNormedCoeff {ν a q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hc : IsMathieuCharExp a q ν) (hN : 0 < (localFloquetNorm ν a q).re) :
    IsMeCoeffSeq ν q a (localNormedCoeff ν a q) := by
  obtain ⟨hs, -, hr⟩ := localFloquetCoeff_fourier hν hc
  have hroot := localFloquetNorm_cpow_ne_zero hN
  refine ⟨fun m => ?_, ?_, ?_⟩
  · unfold localNormedCoeff
    field_simp
    linear_combination hr m
  · unfold localNormedCoeff
    simpa only [norm_div] using hs.div_const ‖localFloquetNorm ν a q ^ (1 / 2 : ℂ)‖
  · have hNZ : localFloquetNorm ν a q ≠ 0 := by
      rw [← localFloquetNorm_cpow_sq]
      exact pow_ne_zero _ hroot
    have h := (hasSum_localFloquetCoeff_sq hν hc).div_const (localFloquetNorm ν a q)
    rw [div_self hNZ] at h
    exact h.congr_fun fun n => by
      rw [localNormedCoeff, div_pow, localFloquetNorm_cpow_sq]

/-- A coupling disc centered at zero contains the real segment to each of its points. -/
private theorem mapsTo_mathieuSegment_ball {q : ℂ} {r : ℝ} (hq : q ∈ Metric.ball 0 r) :
    MapsTo (fun t : ℝ => (t : ℂ) * q) (Icc 0 1) (Metric.ball 0 r) := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  rw [Metric.mem_ball, dist_zero_right] at hq
  have hle : t * ‖q‖ ≤ ‖q‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg q)
  exact hle.trans_lt hq

/-- The interval lies in the filter approaching each of its points from the right, except the
right endpoint. -/
private theorem mathieuIcc_mem_nhdsGT {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Icc (0 : ℝ) 1 ∈ 𝓝[>] t :=
  mem_of_superset (Ico_mem_nhdsGT ht.2) fun _ hs => ⟨ht.1.trans hs.1, hs.2.le⟩

/-- A continuous characteristic path beginning at the unperturbed eigenvalue stays on
the local root graph. -/
private theorem eqOn_mathieuCharacteristicPath {ν q : ℂ} {r s : ℝ} {g : ℂ → ℂ}
    (hq : q ∈ Metric.ball 0 r) (hg : ContinuousOn g (Metric.ball 0 r)) (hg₀ : g 0 = ν ^ 2)
    (hgB : ∀ p ∈ Metric.ball (0 : ℂ) r, g p ∈ Metric.ball (ν ^ 2) s)
    (hUnique : ∀ p ∈ Metric.ball (0 : ℂ) r, ∀ a ∈ Metric.ball (ν ^ 2) s,
      IsMathieuCharExp a p ν → a = g p)
    {Λ : ℝ → ℂ} {c : ℝ → ℤ → ℂ} (h : IsMathieuLambdaPath ν q Λ c) :
    EqOn Λ (fun t : ℝ => g ((t : ℂ) * q)) (Icc 0 1) := by
  let G (t : ℝ) := g ((t : ℂ) * q)
  have hseg := mapsTo_mathieuSegment_ball hq
  have hG : ContinuousOn G (Icc 0 1) :=
    hg.comp (Complex.continuous_ofReal.mul_const q).continuousOn hseg
  have hclosed : IsClosed ({t | Λ t = G t} ∩ Icc 0 1) := by
    have hc := (h.continuousOn_lambda.sub hG).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x := 0))
    convert hc using 1
    ext t
    simp [sub_eq_zero, and_comm]
  have h0 : Λ 0 = G 0 := by simpa only [G, ofReal_zero, zero_mul, hg₀] using h.lambda_zero
  intro t ht
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed h0 (fun x hx => ?_) ht
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx.2
  have hI := mathieuIcc_mem_nhdsGT hx.2
  have hble : 𝓝[>] x ≤ 𝓝[Icc (0 : ℝ) 1] x := nhdsWithin_le_of_mem hI
  have hWin : Metric.ball (ν ^ 2) s ∈ 𝓝 (Λ x) := by
    rw [show Λ x = G x from hx.1]
    exact Metric.isOpen_ball.mem_nhds (hgB _ (hseg hxI))
  have hnear : ∀ᶠ u in 𝓝[>] x, Λ u ∈ Metric.ball (ν ^ 2) s :=
    hble ((h.continuousOn_lambda x hxI).tendsto hWin)
  filter_upwards [hnear, hI] with y hy hyI
  have hch := (exists_isFloquetSolution_iff_charExp _ _ _).mp
    ⟨_, isFloquetSolution_tsum_of_isMeCoeffSeq (h.isMeCoeffSeq y hyI)⟩
  exact hUnique _ (hseg hyI) _ hy hch

/-- Two normalized coefficient sequences for the same noninteger characteristic data can
differ only by sign. -/
private theorem mathieuCoeff_eq_or_eq_neg {ν q a : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    {c d : ℤ → ℂ} (hc : IsMeCoeffSeq ν q a c) (hd : IsMeCoeffSeq ν q a d) :
    c = d ∨ c = -d := by
  obtain ⟨κ, hκ⟩ := IsMeCoeffSeq.exists_eq_mul hν hc hd
  have he : c = fun n => κ * d n := funext hκ
  have hκ₂ : κ * κ = 1 := by
    have h := hd.2.2.mul_left (κ ^ 2)
    rw [mul_one] at h
    rw [he] at hc
    have hh := hc.2.2.unique (h.congr_fun fun n => by ring)
    rwa [← sq, eq_comm]
  rcases mul_self_eq_one_iff.mp hκ₂ with h | h
  · left; simp [he, h]
  · right; ext n; simp [he, h]

/-- A continuous sign taking the value one at zero stays one along the segment. -/
private theorem eqOn_one_of_mathieuSign {f : ℝ → ℂ}
    (hc : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 1)
    (hf : ∀ t ∈ Icc 0 1, f t = 1 ∨ f t = -1) :
    EqOn f (fun _ => 1) (Icc 0 1) := by
  have hclosed : IsClosed ({t | f t = 1} ∩ Icc 0 1) := by
    have h := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (1 : ℂ)))
    convert h using 1
    ext t
    simp [and_comm]
  intro t ht
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed h₀ (fun x hx => ?_) ht
  have hI := mathieuIcc_mem_nhdsGT hx.2
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx.2
  have hle : 𝓝[>] x ≤ 𝓝[Icc (0 : ℝ) 1] x := nhdsWithin_le_of_mem hI
  have hb : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (f x) := by
    rw [show f x = 1 from hx.1]
    exact Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [hI, hle ((hc x hxI).tendsto hb)] with y hyI hy
  rcases hf y hyI with h | h
  · exact h
  · change f y ∈ Metric.ball (1 : ℂ) 1 at hy
    rw [h, Metric.mem_ball, dist_eq_norm, show (-1 : ℂ) - 1 = -(2 : ℂ) by ring,
      norm_neg, Complex.norm_ofNat] at hy
    norm_num at hy

/-- If the candidate path has a nonzero central coefficient, the initial sign fixes all
normalized coefficients. -/
private theorem eqOn_mathieuCoeffPath {ν q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    {Λ Λ' : ℝ → ℂ} {c d : ℝ → ℤ → ℂ}
    (hc : IsMathieuLambdaPath ν q Λ c) (hd : IsMathieuLambdaPath ν q Λ' d)
    (hΛ : EqOn Λ' Λ (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, c t 0 ≠ 0) :
    EqOn d c (Icc 0 1) := by
  let f (t : ℝ) := d t 0 / c t 0
  have hf : ContinuousOn f (Icc 0 1) :=
    (hd.continuousOn_coeff 0).div (hc.continuousOn_coeff 0) hne
  have hf₀ : f 0 = 1 := by simp [f, hc.coeff_zero, hd.coeff_zero]
  have hcase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : d t = c t ∨ d t = -c t := by
    have h := hd.isMeCoeffSeq t ht
    rw [hΛ ht] at h
    exact mathieuCoeff_eq_or_eq_neg hν h (hc.isMeCoeffSeq t ht)
  have hsign (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t = 1 ∨ f t = -1 := by
    rcases hcase t ht with he | he
    · left
      simp only [f, he, div_self (hne t ht)]
    · right
      simp only [f, he, Pi.neg_apply, neg_div, div_self (hne t ht)]
  have he := eqOn_one_of_mathieuSign hf hf₀ hsign
  intro t ht
  rcases hcase t ht with hs | hs
  · exact hs
  · have hh := he ht
    change f t = 1 at hh
    simp only [f, hs, Pi.neg_apply, neg_div, div_self (hne t ht)] at hh
    norm_num at hh

/-- After shrinking the coupling disc, the normalized Floquet coefficients are continuous,
and the central coefficient stays nonzero. -/
private theorem exists_localMathieuData {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∃ (g : ℂ → ℂ) (c : ℂ → ℤ → ℂ) (r s : ℝ), 0 < r ∧ 0 < s ∧
      g 0 = ν ^ 2 ∧ c 0 0 = 1 ∧ AnalyticOnNhd ℂ g (Metric.ball 0 r) ∧
      (∀ j, ContinuousOn (fun q => c q j) (Metric.ball 0 r)) ∧
      (∀ q ∈ Metric.ball 0 r, g q ∈ Metric.ball (ν ^ 2) s ∧
        IsMeCoeffSeq ν q (g q) (c q) ∧ c q 0 ≠ 0) ∧
      ∀ q ∈ Metric.ball 0 r, ∀ a ∈ Metric.ball (ν ^ 2) s, IsMathieuCharExp a q ν → a = g q := by
  obtain ⟨g, R, s, hR, hs, hg₀, hg, hgB, hUniq⟩ := exists_localMathieuRoot hν
  let c (q : ℂ) := localNormedCoeff ν (g q) q
  let N (q : ℂ) := localFloquetNorm ν (g q) q
  have hc₀ : c 0 0 = 1 := by simpa only [c, hg₀] using localNormedCoeff_q_zero_zero hν
  have hN₀ : N 0 = 1 := by simpa only [N, hg₀] using localFloquetNorm_q_zero hν
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hgraph : ContinuousAt (fun q : ℂ => (q, g q)) 0 :=
    continuousAt_id.prodMk ((hg 0 h0).continuousAt)
  have hNcont : ContinuousAt N 0 := ContinuousAt.comp
    (f := fun q : ℂ => (q, g q)) (continuous_localFloquetNorm ν).continuousAt hgraph
  have hre : 0 < (N 0).re := by simp [hN₀]
  have hNre : ContinuousAt (fun q : ℂ => (N q).re) 0 :=
    ContinuousAt.comp (f := N) Complex.continuous_re.continuousAt hNcont
  have hpos : ∀ᶠ q in 𝓝 (0 : ℂ), 0 < (N q).re := hNre.eventually (Ioi_mem_nhds hre)
  have hccont : ContinuousAt (fun q => c q 0) 0 := ContinuousAt.comp
    (f := fun q : ℂ => (q, g q)) (continuousAt_localNormedCoeff (p := (0, g 0)) hre 0) hgraph
  have hc₀ne : c 0 0 ≠ 0 := by rw [hc₀]; exact one_ne_zero
  have hCne : ∀ᶠ q in 𝓝 (0 : ℂ), c q 0 ≠ 0 := hccont.eventually_ne hc₀ne
  have hQ : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ Metric.ball 0 R := Metric.ball_mem_nhds _ hR
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.mp (hQ.and (hpos.and hCne))
  refine ⟨g, c, r, s, hr, hs, hg₀, hc₀, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact hg q (hgood hq).1
  · intro j q hq
    obtain ⟨hqR, hqN, -⟩ := hgood hq
    have hc := (continuousAt_localNormedCoeff (p := (q, g q)) hqN j)
    have hmap : ContinuousAt (fun z : ℂ => (z, g z)) q :=
      continuousAt_id.prodMk ((hg q hqR).continuousAt)
    exact (ContinuousAt.comp (f := fun z : ℂ => (z, g z)) hc hmap).continuousWithinAt
  · intro q hq
    obtain ⟨hqR, hqN, hqC⟩ := hgood hq
    exact ⟨(hgB q hqR).1, isMeCoeffSeq_localNormedCoeff hν (hgB q hqR).2 hqN, hqC⟩
  · exact fun q hq => hUniq q (hgood hq).1

/-- The locally constructed data are the endpoint of the unique continuation from zero. -/
private theorem exists_mathieuLambdaData_near_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∃ (g : ℂ → ℂ) (c : ℂ → ℤ → ℂ) (r : ℝ), 0 < r ∧
      g 0 = ν ^ 2 ∧ c 0 0 = 1 ∧ AnalyticOnNhd ℂ g (Metric.ball 0 r) ∧
      (∀ j, ContinuousOn (fun q => c q j) (Metric.ball 0 r)) ∧
      ∀ q ∈ Metric.ball 0 r, MathieuNormalSegment ν q ∧ mathieuLambdaData ν q = (g q, c q) := by
  obtain ⟨g, c, r, s, hr, -, hg₀, hc₀, hg, hc, hdata, hUnique⟩ := exists_localMathieuData hν
  refine ⟨g, c, r, hr, hg₀, hc₀, hg, hc, ?_⟩
  intro q hq
  let P (t : ℝ) : ℂ := (t : ℂ) * q
  let Λ := g ∘ P
  let d := c ∘ P
  have hP : Continuous P := Complex.continuous_ofReal.mul_const q
  have hseg : MapsTo P (Icc 0 1) (Metric.ball 0 r) := mapsTo_mathieuSegment_ball hq
  have hp : IsMathieuLambdaPath ν q Λ d := by
    refine ⟨hg.continuousOn.comp hP.continuousOn hseg, fun j => ?_, ?_, ?_, fun t ht => ?_⟩
    · exact (hc j).comp hP.continuousOn hseg
    · simp [Λ, P, hg₀]
    · simp [d, P, hc₀]
    · exact (hdata _ (hseg ht)).2.1
  have hex : ∃ A e, IsMathieuLambdaPath ν q A e ∧ A 1 = g q ∧ e 1 = c q :=
    ⟨Λ, d, hp, by simp [Λ, P], by simp [d, P]⟩
  have hu : ∀ p : ℂ × (ℤ → ℂ),
      (∃ (Λ' : ℝ → ℂ) (d' : ℝ → ℤ → ℂ), IsMathieuLambdaPath ν q Λ' d' ∧
        Λ' 1 = p.1 ∧ d' 1 = p.2) → p = (g q, c q) := by
    rintro ⟨-, -⟩ ⟨Λ', d', hp', rfl, rfl⟩
    have he := eqOn_mathieuCharacteristicPath hq hg.continuousOn hg₀
      (fun p hp => (hdata p hp).1) hUnique hp'
    have hC : EqOn d' d (Icc 0 1) := eqOn_mathieuCoeffPath hν hp hp' he
      (fun t ht => (hdata _ (hseg ht)).2.2)
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    exact Prod.ext (by simpa using he h1) (by simpa [d, P] using hC h1)
  exact ⟨⟨(g q, c q), hex, hu⟩, mathieuLambdaData_eq_of_unique hex hu⟩

/-- The normal continuation exists throughout a neighborhood of zero for noninteger order. -/
private theorem eventually_mathieuNormalSegment_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∀ᶠ q in 𝓝 (0 : ℂ), MathieuNormalSegment ν q := by
  obtain ⟨g, c, r, hr, -, -, -, -, h⟩ := exists_mathieuLambdaData_near_zero hν
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  exact (h q hq).1

/-- At fixed noninteger order the eigenvalue branch is analytic at zero. -/
private theorem analyticAt_mathieuLambda_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    AnalyticAt ℂ (mathieuLambda ν) 0 := by
  obtain ⟨g, c, r, hr, -, -, hg, -, h⟩ := exists_mathieuLambdaData_near_zero hν
  refine (hg 0 (Metric.mem_ball_self hr)).congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  rw [mathieuLambda_of_not_int hν, (h q hq).2]

/-- At fixed noninteger order each normalized Fourier coefficient is continuous at zero. -/
private theorem continuousAt_mathieuMeCoeff_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (j : ℤ) :
    ContinuousAt (fun q => mathieuMeCoeff ν q j) 0 := by
  obtain ⟨g, c, r, hr, -, -, -, hc, h⟩ := exists_mathieuLambdaData_near_zero hν
  have hcont := (hc j 0 (Metric.mem_ball_self hr)).continuousAt (Metric.ball_mem_nhds _ hr)
  refine hcont.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  rw [mathieuMeCoeff_of_not_int hν, (h q hq).2]

end DLMF.Mathieu
