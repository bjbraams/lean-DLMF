/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.LambertW.LogarithmicExpansions
public import DLMF.Gamma.Asymptotics.Stirling
public import DLMF.Core.Basic
import DLMF.Elementary.LambertW.GammaCoefficients
import DLMF.Gamma.SaddleCoefficients
import DLMF.Gamma.IntegralRepresentations.HankelAndGaussian
import DLMF.Gamma.SectorExpansions
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMFMathlib.Analysis.Complex.LagrangeBurmann
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RemovableSingularity
public import DLMF.Elementary.LambertW.MaclaurinSeries
public import DLMF.Elementary.LambertW.Puiseux

/-!
# Series, asymptotic expansions and integrals of Lambert W

This file presents the series for `W²`, the expansions at the branch point `-1/e`, the
large-argument and small-argument asymptotic expansions, antiderivatives and integral
representations of the Lambert W function (DLMF §4.13). The Maclaurin series and the series for
other powers of `W` live in `DLMF.Elementary.LambertW.MaclaurinSeries`. The Puiseux series live
in `DLMF.Elementary.LambertW.Puiseux`. The exact
Stirling-coefficient identity uses the real Gamma saddle inverse and Mathlib's iterated-derivative
restriction API, through `Complex.iteratedDeriv_re_comp_ofReal_of_differentiableOn`.

## Main results

* `lambertW_square_hasSum`: the series for `W²` (DLMF 4.13.5_3).
* `lambertC_hasSum`, `lambertC_real_branches`: the branch-point expansion (DLMF 4.13.6).
* `lambertC_initial`, `lambertC_recurrence`, `lambertC_stirling`: its coefficients
  (DLMF 4.13.7–4.13.9).
* `lambertW_puiseux_hasSum`, `lambertW_minus_one_puiseux_hasSum`,
  `lambertW_one_lower_puiseux_hasSum`: Puiseux series (DLMF 4.13.9_1).
* `lambertD_initial`, `lambertD_recurrence`: the Puiseux coefficients (DLMF 4.13.9_2).
* `lambertW_asymptotic`, `lambertW_asymptotic_converges`, `lambertW_asymptotic_real_converges`:
  the large-argument expansion (DLMF 4.13.10). The complex results are in
  `DLMF.Elementary.LambertW.LogarithmicExpansions`.
* `lambertW_lower_asymptotic`: the real lower branches at zero (DLMF 4.13.11).
* `lambertW_primitive`, `lambertW_div_primitive`, `sin_lambertW_primitive`: antiderivatives
  (DLMF 4.13.12–4.13.14).
* `lambertW_integral_rational`, `lambertW_integral_log`: integral representations on the
  principal slit domain (DLMF 4.13.15–4.13.16).
* `lambertW_other_norm_tendsto_zero`, `lambertW_other_logarithmic_growth`: the logarithmic
  singularity of the nonprincipal branches at zero.
-/

public section

open Complex Filter Set Finset

open scoped Topology Real

noncomputable section

namespace DLMF.Elementary

section LambertSeries
open Metric
open scoped Nat

open Metric
open scoped Nat
open Metric
open scoped Nat

/-- `powMulExpTaylorCoeff` via descending factorials. -/
private lemma powMulExpTaylorCoeff_eq_descFactorial (n j : ℕ) (c : ℂ) :
    powMulExpTaylorCoeff n j c = if j ≤ n then (n.descFactorial j : ℂ) * c ^ (n - j) else 0 := by
  simp only [powMulExpTaylorCoeff, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring_nf

end LambertSeries
/-- Squared-branch series with the negative integer power at n=1 preserved. -/
@[dlmf 4.13.E5_3]
theorem lambertW_square_hasSum {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    HasSum (fun n : ℕ => (n + 1 : ℂ) ^ ((n : ℤ) - 1) / (n + 1).factorial * (-z) ^ (n + 1))
      ((1 - (1 + lambertW 0 z) ^ 2) / 2) := by
  obtain ⟨δ, hδ, hLB⟩ := hasSum_lagrangeBurmann_lambertW_zero
      (F := fun t => (0 + (-1) * t + (-3 / 2) * t ^ 2 + (-1 / 2) * t ^ 3) *
    Complex.exp (-0 * t)) (by fun_prop)
  set c : ℕ → ℂ := fun n =>
      (0 * powMulExpTaylorCoeff n 0 (-(0 + n)) + (-1) * powMulExpTaylorCoeff n 1 (-(0 + n)) +
    (-3 / 2) * powMulExpTaylorCoeff n 2 (-(0 + n)) + (-1 / 2) * powMulExpTaylorCoeff n 3 (-(0 + n)))
        / n.factorial with hc
  have hfull : HasSum (fun n => c n * z ^ n) ((1 - (1 + lambertW 0 z) ^ 2) / 2) := by
    refine Complex.lagB_hasSum_of_differentiableOn
      (f := fun z => (1 - (1 + lambertW 0 z) ^ 2) / 2)
      (lt_min hδ (Real.exp_pos (-1))) ?_ (fun z hz => ?_) (by simpa using hz)
    · exact (((differentiableOn_lambertW_zero_ball.const_add 1).pow 2).const_sub 1).div_const 2
    · rw [Metric.mem_ball, dist_zero_right] at hz
      have h := hLB z (lt_of_lt_of_le hz (min_le_left _ _))
      have h1 := one_add_lambertW_zero_ne_zero_of_norm_lt (lt_of_lt_of_le hz (min_le_right _ _))
      have hval : (0 + (-1) * lambertW 0 z + (-3 / 2) * lambertW 0 z ^ 2 +
          (-1 / 2) * lambertW 0 z ^ 3) * Complex.exp (-0 * lambertW 0 z) / (1 + lambertW 0 z) =
            (1 - (1 + lambertW 0 z) ^ 2) / 2 := by
        simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one]
        field_simp; ring
      simp only [cubic_mul_exp_mul_exp_pow_eq, iteratedDeriv_cubic_mul_exp_zero, hval] at h
      convert h using 2 with n
      simp only [hc]; ring
  have hc0 : c 0 = 0 := by simp [hc, powMulExpTaylorCoeff]
  have hshift := (hasSum_nat_add_iff' 1).mpr hfull
  simp only [Finset.range_one, Finset.sum_singleton, hc0, zero_mul, sub_zero] at hshift
  convert hshift using 1
  funext n
  simp only [hc, powMulExpTaylorCoeff_eq_descFactorial]
  rcases n with _ | _ | k
  · simp
  · norm_num [Nat.factorial]
  · have hk : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk, zpow_natCast]
    simp only [show 1 ≤ k + 2 + 1 by omega, show 2 ≤ k + 2 + 1 by omega,
      show 3 ≤ k + 2 + 1 by omega, Nat.zero_le, ↓reduceIte,
      Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
    simp only [show k + 2 + 1 - 1 = k + 2 by omega, show k + 2 + 1 - 2 = k + 1 by omega,
      show k + 2 + 1 - 3 = k by omega]
    have e : (-(0 + ((k + 2 + 1 : ℕ) : ℂ))) = -((k : ℂ) + 3) := by push_cast; ring
    rw [e]
    simp only [neg_pow ((k : ℂ) + 3), neg_pow z]
    push_cast
    have h3 : ((k + 2 + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    ring

/-- Unfolding the defining recurrence of `lambertC` at `n + 2`. -/
private lemma lambertC_add_two (n : ℕ) : lambertC (n + 2) = lambertC (n + 1) / (n + 3 : ℝ) - 1 / 2 *
      ∑ k ∈ range n, lambertC (k + 2) * lambertC (n + 1 - k) := by
  have ha : ¬ (n + 2 = 0) := by omega
  have hb : ¬ (n + 2 = 1) := by omega
  rw [lambertC]
  simp only [ha, hb, ↓reduceDIte]
  rw [    Fin.sum_univ_eq_sum_range (fun k => lambertC (k + 2) * lambertC (n + 2 - 1 - k))
      (n + 2 - 2)]
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
  push_cast; ring_nf

/-- Exact initial branch-point coefficients. -/
@[dlmf 4.13.E7]
theorem lambertC_initial  :
    lambertC 0 = 1 ∧ lambertC 1 = 1 ∧ lambertC 2 = 1 / 3 ∧
    lambertC 3 = 1 / 36 ∧ lambertC 4 = -1 / 270 := by
  have h0 : lambertC 0 = 1 := by rw [lambertC]; simp
  have h1 : lambertC 1 = 1 := by rw [lambertC]; simp
  have h2 : lambertC 2 = 1/3 := by rw [lambertC_add_two]; simp [h1]
  have h3 : lambertC 3 = 1/36 := by rw [lambertC_add_two]; simp [h2]; norm_num
  have h4 : lambertC 4 = -1/270 := by
    rw [lambertC_add_two]; simp [h2, h3, Finset.sum_range_succ]; norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

/-- The coefficient recurrence for every order n≥2. -/
@[dlmf 4.13.E8]
theorem lambertC_recurrence {n : ℕ} (hn : 2 ≤ n) :
    lambertC n = lambertC (n - 1) / (n + 1) - 1 / 2 *
      ∑ k ∈ Finset.Icc 2 (n - 1), lambertC k * lambertC (n + 1 - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [lambertC_add_two]
  have : ∑ k ∈ Finset.Icc 2 (m + 2 - 1), lambertC k * lambertC (m + 2 + 1 - k) =
      ∑ k ∈ range m, lambertC (k + 2) * lambertC (m + 1 - k) := by
    rw [show Finset.Icc 2 (m + 2 - 1) = Finset.Ico 2 (2 + m) by ext x; simp; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [add_comm 2 x]; congr 2; omega
  rw [this, show m + 2 - 1 = m + 1 by omega]; push_cast; ring_nf

/-- The exact relation with the Gamma Stirling coefficients. -/
@[dlmf 4.13.E9]
theorem lambertC_stirling (n : ℕ) :
    (DLMF.Core.oddProduct n) * lambertC (2 * n + 1) = DLMF.Gamma.stirlingG n := by
  have hC (n : ℕ) :
      lambertC n = iteratedDeriv n DLMF.Gamma.Real.gammaSaddleInverse 0 / n.factorial := by
    let g := DLMF.Gamma.Real.gammaSaddleInverse
    let F : ℂ → ℂ := fun z => exp (DLMF.Confluent.gammaUniformInverseLog z)
    have hg0 : g 0 = 1 := (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2
    have hg : Continuous g := DLMF.Gamma.Real.continuous_gammaSaddleInverse
    have hlog : Tendsto (fun u : ℝ => Complex.log (g u)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ => Complex.log (g u)) 0 :=
        (continuousAt_clog (by rw [hg0]; norm_num [mem_slitPlane_iff])).comp
          (continuous_ofReal.continuousAt.comp hg.continuousAt)
      simpa only [hg0, Complex.ofReal_one, Complex.log_one] using hc.tendsto
    have hi : Tendsto (fun u : ℝ => DLMF.Confluent.gammaUniformInverseLog u) (𝓝 0) (𝓝 0) := by
      have hc := (DLMF.Confluent.gammaUniformInverseLog_spec.2.2 0
        (by simp; positivity)).1.continuousAt
      simpa only [DLMF.Confluent.gammaUniformInverseLog_spec.1] using!
        hc.tendsto.comp continuous_ofReal.continuousAt.tendsto
    obtain ⟨f, _, _, _, hleft, _⟩ :=
      DLMF.Confluent.IncompleteGammaUniform.gammaUniformEta_exists_local_inverse
    have hball : ∀ᶠ u : ℝ in 𝓝 0, ‖(u : ℂ)‖ < 2 * Real.sqrt Real.pi := by
      have hr : 0 < 2 * Real.sqrt Real.pi := by positivity
      have ht : Tendsto ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        continuous_ofReal.continuousAt.tendsto
      simpa only [Metric.mem_ball, dist_zero_right] using
        ht.eventually (Metric.ball_mem_nhds (0 : ℂ) hr)
    have heq : (fun u : ℝ => g u) =ᶠ[𝓝 0] (fun u => (F u).re) := by
      filter_upwards [hlog.eventually hleft, hi.eventually hleft, hball] with u hu₁ hu₂ hub
      have heta : DLMF.Confluent.gammaUniformEtaOnLog (Complex.log (g u)) = (u : ℂ) := by
        rw [← DLMF.Gamma.Real.gammaSaddleCoordinate_eq_gammaUniformEtaOnLog
          (DLMF.Gamma.Real.gammaSaddleInverse_spec u).1,
          (DLMF.Gamma.Real.gammaSaddleInverse_spec u).2.1]
      have hu : Complex.log (g u) = DLMF.Confluent.gammaUniformInverseLog u := by
        rw [heta] at hu₁
        rw [(DLMF.Confluent.gammaUniformInverseLog_spec.2.2 u hub).2.2] at hu₂
        exact hu₁.symm.trans hu₂
      have hv : (g u : ℂ) = F u := by
        dsimp only [F]
        rw [← hu, Complex.exp_log (by exact_mod_cast
          (DLMF.Gamma.Real.gammaSaddleInverse_spec u).1.ne')]
      exact congrArg Complex.re hv
    have hF : DifferentiableOn ℂ F (Metric.ball 0 (2 * Real.sqrt Real.pi)) := by
      intro z hz
      exact ((DLMF.Confluent.gammaUniformInverseLog_spec.2.2 z
        (by simpa using hz)).1.cexp).differentiableWithinAt
    have hd := heq.iteratedDeriv_eq n
    rw [Complex.iteratedDeriv_re_comp_ofReal_of_differentiableOn Metric.isOpen_ball hF n
      (by simp; positivity)] at hd
    have hC := congrArg Complex.re (ofReal_lambertC n)
    simp only [Complex.ofReal_re, DLMF.Confluent.gammaUniformAlpha, Complex.div_natCast_re] at hC
    simp only [F, g, Complex.ofReal_zero] at hd
    rw [← hd] at hC
    exact hC
  have hfac (m : ℕ) : DLMF.Core.oddProduct m * (2 ^ m * m.factorial) =
      ((2 * m + 1).factorial : ℂ) := by
    induction m with
    | zero => norm_num [DLMF.Core.oddProduct]
    | succ m ih =>
      have hp : DLMF.Core.oddProduct (m + 1) =
          DLMF.Core.oddProduct m * (2 * (m : ℂ) + 3) := by
        rw [DLMF.Core.oddProduct, Finset.prod_range_succ]
        simp only [Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      rw [hp, pow_succ, Nat.factorial_succ,
        show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [← ih]
      ring
  have h := DLMF.Gamma.gammaStirlingCoeff_eq_gammaSaddleInverse_iteratedDeriv n
  rw [DLMF.Gamma.gammaStirlingCoeff_eq_stirlingG] at h
  rw [h, hC]
  push_cast
  have hf : ((2 * n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf, hn]
  linear_combination
    ((iteratedDeriv (2 * n + 1) DLMF.Gamma.Real.gammaSaddleInverse (0 : ℝ) : ℝ) : ℂ) * hfac n

/-- Convergent analytic branch-point parametrization on the full complex t-disk. -/
@[dlmf 4.13.E6]
theorem lambertC_hasSum {t : ℂ} (ht : ‖t‖ < 2 * Real.sqrt Real.pi) :
    ∃ w : ℂ, HasSum (fun n : ℕ => (-1 : ℂ) ^ ((n : ℤ) - 1) * lambertC n * t ^ n) w ∧
      w * Complex.exp w = -Complex.exp (-1 - t ^ 2 / 2) := by
  exact ⟨-exp (DLMF.Confluent.gammaUniformInverseLog (-t)),
    hasSum_lambertC_inverse ht, lambertC_inverse_equation ht⟩

/-- The signs of the real parameter select the two real inverse branches. -/
@[dlmf 4.13.E6]
theorem lambertC_real_branches {t : ℝ} (ht : |t| < 2 * Real.sqrt Real.pi) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ ((n : ℤ) - 1) * lambertC n * (t : ℂ) ^ n)
      (if 0 ≤ t then lambertW 0 (-Real.exp (-1 - t ^ 2 / 2))
       else lambertW (-1) (-Real.exp (-1 - t ^ 2 / 2))) := by
  have h := hasSum_lambertC_inverse (t := (t : ℂ)) (by simpa using ht)
  rwa [lambertC_inverse_ofReal ht] at h

/-- An antiderivative on each analytic branch away from zero. -/
@[dlmf 4.13.E12]
theorem lambertW_primitive (k : ℤ) {z : ℂ} (hne : z ≠ 0)
    (hz : if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ => z / lambertW k z + z * lambertW k z - z) (lambertW k z) z := by
  rw [ite_mem_iff_mem_lambertBranchDomain] at hz
  have hd := hasDerivAt_lambertW hz
  have h1 := one_add_lambertW_ne_zero hz
  have hW := lambertW_ne_zero hz hne
  have := (((hasDerivAt_id z).div hd hW).add ((hasDerivAt_id z).mul hd)).sub (hasDerivAt_id z)
  convert this using 1
  · ext u; simp
  simp only [id_eq]
  clear this hd
  have heq := lambertW_mul_exp_lambertW hz
  generalize lambertW k z = w at *
  subst heq
  rw [Complex.exp_neg]
  have := Complex.exp_ne_zero w
  field_simp
  ring

/-- An antiderivative of W(z)/z. -/
@[dlmf 4.13.E13]
theorem lambertW_div_primitive (k : ℤ) {z : ℂ} (hne : z ≠ 0)
    (hz : if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ => (lambertW k z) ^ 2 / 2 + lambertW k z) (lambertW k z / z) z := by
  rw [ite_mem_iff_mem_lambertBranchDomain] at hz
  have hd := hasDerivAt_lambertW hz
  have h1 := one_add_lambertW_ne_zero hz
  have hW := lambertW_ne_zero hz hne
  have := ((hd.pow 2).div_const 2).add hd
  convert this using 1
  clear this hd
  have heq := lambertW_mul_exp_lambertW hz
  generalize lambertW k z = w at *
  subst heq
  rw [Complex.exp_neg]
  have := Complex.exp_ne_zero w
  field_simp
  ring

/-- The sine-of-W antiderivative on every branch. -/
@[dlmf 4.13.E14]
theorem sin_lambertW_primitive (k : ℤ) {z : ℂ} (hne : z ≠ 0)
    (hz : if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ => z * (1 + 1 / lambertW k z) * Complex.sin (lambertW k z) -
      z * Complex.cos (lambertW k z)) (2 * Complex.sin (lambertW k z)) z := by
  rw [ite_mem_iff_mem_lambertBranchDomain] at hz
  have hd := hasDerivAt_lambertW hz
  have h1 := one_add_lambertW_ne_zero hz
  have hW := lambertW_ne_zero hz hne
  have := (((hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℂ)).add
    ((hasDerivAt_const z (1 : ℂ)).div hd hW))).mul (hd.csin)).sub
    ((hasDerivAt_id z).mul hd.ccos)
  convert this using 1
  · ext u; simp
  simp only [id_eq, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
  clear this hd
  have heq := lambertW_mul_exp_lambertW hz
  generalize lambertW k z = w at *
  subst heq
  rw [Complex.exp_neg]
  have := Complex.exp_ne_zero w
  field_simp
  ring

/-- The slit plane lies in the principal domain. -/
private lemma slitPlane_subset_lambertPrincipalDomain : Complex.slitPlane ⊆
    lambertPrincipalDomain := by
  intro z hz
  rcases Complex.mem_slitPlane_iff.mp hz with h | h
  · left; linarith [Real.exp_pos (-1)]
  · right; exact h

/-- A nonprincipal branch differs from the principal one throughout the slit plane. -/
private lemma lambertW_ne_lambertW_zero {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    lambertW k z ≠ lambertW 0 z := by
  have hU := Complex.isOpen_slitPlane
  have hUc : IsPreconnected Complex.slitPlane := (Complex.starConvex_one_slitPlane.isPathConnected
    (by simp [Complex.mem_slitPlane_iff])).isConnected.isPreconnected
  have h0 := (lambertW_principal_analytic.mono slitPlane_subset_lambertPrincipalDomain).continuousOn
  have hk' := (lambertW_other_analytic k hk).continuousOn
  have hdom : ∀ z ∈ Complex.slitPlane, z ∈ lambertBranchDomain 0 := fun z hz => by
    simp only [lambertBranchDomain, ↓reduceIte]; exact slitPlane_subset_lambertPrincipalDomain hz
  have hdomk : ∀ z ∈ Complex.slitPlane, z ∈ lambertBranchDomain k := fun z hz => by
    simp only [lambertBranchDomain, hk, ↓reduceIte]; exact hz
  rcases eqOn_or_ne_of_mul_exp_eq hU hUc h0 hk' (fun z hz => lambertW_mul_exp_lambertW (hdom z hz))
      (fun z hz => lambertW_mul_exp_lambertW (hdomk z hz))
      (fun z hz => one_add_lambertW_ne_zero (hdom z hz)) with h | h
  · exfalso
    have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    have e := h 1 h1
    have him0 : (lambertW 0 1).im = 0 :=
      ((Classical.choice exists_lambertBranchFamily).principal_basepoint).1
    have himk : (lambertW k 1).im ≠ 0 := by
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · have := ((Classical.choice exists_lambertBranchFamily).negative_basepoint k hneg).2
        have : ((2 * k + 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ -1)
        push_cast at this
        change (lambertW k 1).im < _ at *
        nlinarith [Real.pi_pos]
      · have := ((Classical.choice exists_lambertBranchFamily).positive_basepoint k hpos).1
        have : (1 : ℝ) ≤ ((2 * k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k - 1)
        push_cast at this
        change _ < (lambertW k 1).im at *
        nlinarith [Real.pi_pos]
    exact himk (by rw [← e]; exact him0)
  · exact fun e => h z hz e.symm

/-- Nonprincipal branches have a logarithmic singularity at zero (4.13, prose). -/
theorem lambertW_other_norm_tendsto_zero (k : ℤ) (hk : k ≠ 0) :
    Tendsto (fun z : ℂ => ‖lambertW k z‖)
      (𝓝[Complex.slitPlane] 0) atTop := by
  obtain ⟨ε, hε, hinj⟩ := injOn_mul_exp_ball (w₀ := 0) (by norm_num)
  have h0 : (0 : ℂ) ∈ lambertPrincipalDomain := by left; simp [Real.exp_pos]
  have hc := (lambertW_principal_analytic 0 h0).continuousAt
  have hW0 : lambertW 0 0 = 0 := (Classical.choice exists_lambertBranchFamily).zero 0
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousAt_iff.mp hc ε hε
  rw [hW0] at hδW
  rw [tendsto_atTop]
  intro M
  set ρ := min δ (ε * Real.exp (-M))
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  filter_upwards [inter_mem_nhdsWithin Complex.slitPlane (Metric.ball_mem_nhds (0 : ℂ) hρ)]
    with z ⟨hz, hzb⟩
  rw [Metric.mem_ball, dist_zero_right] at hzb
  have hbig : ε ≤ ‖lambertW k z‖ := by
    by_contra hlt
    push Not at hlt
    apply lambertW_ne_lambertW_zero hk hz
    have hk' : z ∈ lambertBranchDomain k := by simp only [lambertBranchDomain, hk, ↓reduceIte];
                                               exact hz
    have h0' : z ∈ lambertBranchDomain 0 := by simp only [lambertBranchDomain, ↓reduceIte]; exact
                                                 slitPlane_subset_lambertPrincipalDomain hz
    refine hinj (by simpa using hlt) ?_
        ((lambertW_mul_exp_lambertW hk').trans (lambertW_mul_exp_lambertW h0').symm)
    have := hδW (x := z) (by rw [dist_zero_right]; exact lt_of_lt_of_le hzb (min_le_left _ _))
    simpa using this
  have hk' : z ∈ lambertBranchDomain k := by simp only [lambertBranchDomain, hk, ↓reduceIte]; exact
                                               hz
  have heq := congrArg norm (lambertW_mul_exp_lambertW hk')
  rw [norm_mul, Complex.norm_exp] at heq
  have hexp : Real.exp (lambertW k z).re < Real.exp (-M) := by
    have h1 : ε * Real.exp (lambertW k z).re ≤ ‖z‖ := by
      rw [← heq]; exact mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
    have h2 : ‖z‖ < ε * Real.exp (-M) := lt_of_lt_of_le hzb (min_le_right _ _)
    have := lt_of_le_of_lt h1 h2
    exact lt_of_mul_lt_mul_left this hε.le
  have hre : (lambertW k z).re < -M := Real.exp_lt_exp.mp hexp
  have := Complex.abs_re_le_norm (lambertW k z)
  rw [abs_le] at this
  linarith

/-- `t cot t < 1` on `(0, π)`. -/
private lemma mul_cos_div_sin_lt_one {t : ℝ} (h0 : 0 < t) (hπ : t < π) : t * Real.cos t / Real.sin t
    < 1 := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [div_lt_one hs]
  rcases lt_or_ge t (π / 2) with h | h
  · have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.lt_tan h0 h
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    linarith
  · have hc : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    nlinarith

/-- The polynomial-times-exponential bound `(1-x)² + π² ≤ (2+π²) e^{1-x}` for `x ≤ 1`. -/
private lemma one_sub_sq_add_pi_sq_le_mul_exp {x : ℝ} (hx : x ≤ 1) :
    (1 - x) ^ 2 + π ^ 2 ≤ (2 + π ^ 2) * Real.exp (1 - x) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 - x) (by linarith)
  have hpi : 0 ≤ π ^ 2 := by positivity
  nlinarith

/-- The rational principal-branch integrand is bounded. -/
private lemma exists_bound_lambertW_rational_integrand {z : ℂ} (hz : z ∈ lambertPrincipalDomain) :
    ∃ M : ℝ, ∀ t ∈ Ioo 0 π, ‖(((1 - t * Real.cos t / Real.sin t) ^ 2 + t ^ 2 : ℝ) : ℂ) /
        (z + t * Real.exp (-t * Real.cos t / Real.sin t) / Real.sin t)‖ ≤ M := by
  -- the uniform lower bound of the denominator
  obtain ⟨c, hc, hcD⟩ : ∃ c > 0, ∀ v : ℝ, Real.exp (-1) < v → c ≤ ‖z + v‖ := by
    by_cases him : z.im = 0
    · have hre : -Real.exp (-1) < z.re := by
        rcases hz with h | h
        · exact h
        · exact absurd him h
      refine ⟨z.re + Real.exp (-1), by linarith, fun v hv => ?_⟩
      have := Complex.re_le_norm (z + v)
      simp at this; linarith
    · refine ⟨|z.im|, abs_pos.mpr him, fun v _ => ?_⟩
      have := Complex.abs_im_le_norm (z + v)
      simpa using this
  set B := Real.exp 1 * (2 + π ^ 2)
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * B + 2 * B * ‖z‖ / c, fun t ht => ?_⟩
  obtain ⟨h0, hπ⟩ := ht
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  set x := t * Real.cos t / Real.sin t with hxdef
  have hx : x < 1 := mul_cos_div_sin_lt_one h0 hπ
  set v := t * Real.exp (-t * Real.cos t / Real.sin t) / Real.sin t with hvdef
  have hneg : -t * Real.cos t / Real.sin t = -x := by rw [hxdef]; ring
  have hts : 1 ≤ t / Real.sin t := by rw [le_div_iff₀ hs]; linarith [Real.sin_le h0.le]
  have hv : v = t / Real.sin t * Real.exp (-x) := by rw [hvdef, hneg]; ring
  have hvx : Real.exp (-x) ≤ v := by
    rw [hv]; nlinarith [Real.exp_pos (-x)]
  have hve : Real.exp (-1) < v := lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hvx
  set N := (1 - x) ^ 2 + t ^ 2
  have hN0 : 0 ≤ N := by positivity
  have hNB : N ≤ B * v := by
    have h1 := one_sub_sq_add_pi_sq_le_mul_exp hx.le
    have h2 : Real.exp (1 - x) = Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have ht2 : t ^ 2 ≤ π ^ 2 := by nlinarith
    calc N ≤ (1 - x) ^ 2 + π ^ 2 := by simp only [N]; linarith
      _ ≤ (2 + π ^ 2) * Real.exp (1 - x) := h1
      _ = B * Real.exp (-x) := by rw [h2]; ring
      _ ≤ B * v := by gcongr
  have hcast : ((t : ℂ) * ((Real.exp (-t * Real.cos t / Real.sin t) : ℝ) : ℂ) /
      ((Real.sin t : ℝ) : ℂ)) = ((v : ℝ) : ℂ) := by rw [hvdef]; push_cast; ring
  rw [hcast, norm_div, Complex.norm_real, Real.norm_of_nonneg hN0]
  have hD := hcD v hve
  have hDpos : 0 < ‖z + v‖ := lt_of_lt_of_le hc hD
  have hDv : v - ‖z‖ ≤ ‖z + v‖ := by
    have := norm_sub_norm_le (v : ℂ) (-z)
    simp only [Complex.norm_real, Real.norm_of_nonneg (by linarith [Real.exp_pos (-1)] : (0:ℝ) ≤ v),
      norm_neg, sub_neg_eq_add] at this
    rw [add_comm] at this; exact this
  rw [div_le_iff₀ hDpos]
  rcases le_or_gt (2 * ‖z‖) v with hbig | hsmall
  · -- the denominator is at least `v / 2`
    have : v / 2 ≤ ‖z + v‖ := by linarith
    have hzc : 0 ≤ 2 * B * ‖z‖ / c * ‖z + ↑v‖ := by positivity
    nlinarith
  · have : N ≤ 2 * B * ‖z‖ := by nlinarith
    have h2 : 2 * B * ‖z‖ / c * ‖z + ↑v‖ ≥ 2 * B * ‖z‖ := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hc]
      have : 0 ≤ 2 * B * ‖z‖ := by positivity
      nlinarith
    nlinarith [norm_nonneg (z + ↑v)]

/-- A bound for the principal logarithm on an annulus. -/
private lemma norm_log_le_of_mem_annulus {w : ℂ} {c C : ℝ} (hc : 0 < c) (h1 : c ≤ ‖w‖)
    (h2 : ‖w‖ ≤ C) :
    ‖Complex.log w‖ ≤ |Real.log c| + |Real.log C| + π := by
  have hw : 0 < ‖w‖ := lt_of_lt_of_le hc h1
  have hlog : |Real.log ‖w‖| ≤ |Real.log c| + |Real.log C| := by
    have a1 := Real.log_le_log hc h1
    have a2 := Real.log_le_log hw h2
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log c); have := abs_nonneg (Real.log C); linarith
    · have := le_abs_self (Real.log C); have := abs_nonneg (Real.log c); linarith
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖w‖| + |w.arg| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ |Real.log c| + |Real.log C| + π := by linarith [Complex.abs_arg_le_pi w]

/-- The logarithmic principal-branch integrand is bounded. -/
private lemma exists_bound_lambertW_log_integrand {z : ℂ} (hz : z ∈ lambertPrincipalDomain) :
    ∃ M : ℝ, ∀ t ∈ Ioo 0 π, ‖Complex.log (1 + z *
      (Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t) : ℝ))‖ ≤ M := by
  -- a lower bound for `‖1 + z u‖` with `0 < u < e`
  obtain ⟨c, hc, hcw⟩ : ∃ c > 0, ∀ u : ℝ, 0 < u → u < Real.exp 1 → c ≤ ‖1 + z * u‖ := by
    by_cases him : z.im = 0
    · have hre : -Real.exp (-1) < z.re := by
        rcases hz with h | h
        · exact h
        · exact absurd him h
      have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have hpos : 0 < 1 + z.re * Real.exp 1 := by nlinarith [Real.exp_pos 1]
      refine ⟨min 1 (1 + z.re * Real.exp 1), lt_min one_pos hpos, fun u hu hue => ?_⟩
      have := Complex.re_le_norm (1 + z * u)
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at this
      rcases le_or_gt 0 z.re with h | h
      · have : 1 ≤ 1 + z.re * u := by nlinarith
        linarith [min_le_left 1 (1 + z.re * Real.exp 1)]
      · have : 1 + z.re * Real.exp 1 ≤ 1 + z.re * u := by nlinarith
        linarith [min_le_right 1 (1 + z.re * Real.exp 1)]
    · have hz0 : z ≠ 0 := by intro h; apply him; rw [h]; simp
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      refine ⟨|z.im| / ‖z‖, div_pos (abs_pos.mpr him) hnz, fun u _ _ => ?_⟩
      rw [div_le_iff₀ hnz]
      have key : ((1 + z * u) * (starRingEnd ℂ) z).im = -z.im := by
        simp [Complex.mul_im, Complex.mul_re]; ring_nf
      have := Complex.abs_im_le_norm ((1 + z * u) * (starRingEnd ℂ) z)
      rw [key, abs_neg, norm_mul, Complex.norm_conj] at this
      exact this
  refine ⟨|Real.log c| + |Real.log (1 + ‖z‖ * Real.exp 1)| + π, fun t ht => ?_⟩
  obtain ⟨h0, hπ⟩ := ht
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hx := mul_cos_div_sin_lt_one h0 hπ
  set u := Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t)
  have hu0 : 0 < u := by positivity
  have hst : Real.sin t / t ≤ 1 := by rw [div_le_one h0]; exact Real.sin_le h0.le
  have hue : u < Real.exp 1 := by
    have := Real.exp_lt_exp.mpr hx
    calc u ≤ 1 * Real.exp (t * Real.cos t / Real.sin t) :=
          mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le
      _ < Real.exp 1 := by rw [one_mul]; exact this
  apply norm_log_le_of_mem_annulus hc (hcw u hu0 hue)
  calc ‖1 + z * u‖ ≤ ‖(1 : ℂ)‖ + ‖z * u‖ := norm_add_le _ _
    _ = 1 + ‖z‖ * u := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    _ ≤ 1 + ‖z‖ * Real.exp 1 := by gcongr

/-- The rational principal-branch integral is convergent on the stated domain. -/
@[dlmf 4.13.E15]
theorem integrable_lambertW_integral_rational {z : ℂ} (hz : z ∈ lambertPrincipalDomain) :
    IntervalIntegrable (fun t : ℝ =>
      (((1 - t * Real.cos t / Real.sin t) ^ 2 + t ^ 2 : ℝ) : ℂ) /
        (z + t * Real.exp (-t * Real.cos t / Real.sin t) / Real.sin t))
      MeasureTheory.volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  obtain ⟨M, hM⟩ := exists_bound_lambertW_rational_integrand hz
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioo_lt_top ?_ M
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hM)
  apply Measurable.aestronglyMeasurable
  fun_prop

/-- The logarithmic principal-branch integral is convergent on the stated domain. -/
@[dlmf 4.13.E16]
theorem integrable_lambertW_integral_log {z : ℂ} (hz : z ∈ lambertPrincipalDomain) :
    IntervalIntegrable (fun t : ℝ =>
      Complex.log (1 + z * (Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t) : ℝ)))
      MeasureTheory.volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  obtain ⟨M, hM⟩ := exists_bound_lambertW_log_integrand hz
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioo_lt_top ?_ M
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hM)
  apply Measurable.aestronglyMeasurable
  fun_prop

/-! ### Principal-branch integral representations -/

section PrincipalIntegralRepresentations

open MeasureTheory

/-- The weight `exp (1 - φ(t))` for Binet’s phase `φ`. -/
private def lambertIntegralWeight (t : ℝ) : ℝ :=
  Real.exp (1 - Gamma.binetPhi t)

/-- The exponential weight is positive. -/
private lemma lambertIntegralWeight_pos (t : ℝ) : 0 < lambertIntegralWeight t := Real.exp_pos _

/-- Binet’s phase is nonnegative on the integration interval. -/
private lemma lambertIntegralWeight_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    lambertIntegralWeight t ≤ Real.exp 1 :=
  Real.exp_le_exp.mpr (sub_le_self 1 ((by positivity : 0 ≤ t ^ 2 / 3).trans
    (Gamma.binetPhi_ge ht.1 ht.2)))

/-- The angular weight is measurable. -/
private lemma measurable_lambertIntegralWeight : Measurable lambertIntegralWeight :=
  (measurable_const.sub Gamma.measurable_binetPhi).exp

/-- The weight in the trigonometric coordinates of DLMF 4.13.16. -/
private lemma lambertIntegralWeight_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    lambertIntegralWeight t = Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [lambertIntegralWeight, Gamma.binetPhi, Real.cot_eq_cos_div_sin,
    show 1 - (1 - t * (Real.cos t / Real.sin t) + Real.log (t / Real.sin t)) =
      -Real.log (t / Real.sin t) + t * Real.cos t / Real.sin t by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log (div_pos ht.1 hsin), inv_div]

/-- The positive integer moments follow from Binet’s reciprocal-Gamma integral. -/
private lemma integral_lambertIntegralWeight_pow (n : ℕ) :
    (∫ t in Ioo (0 : ℝ) π, lambertIntegralWeight t ^ (n + 1)) =
      π * (n + 1 : ℝ) ^ n / n.factorial := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hB := Gamma.binetW_mul_Gamma hn
  rw [Gamma.binetW_eq hn, Gamma.binetLaplace] at hB
  have hexp : (∫ t in Ioo (0 : ℝ) π, lambertIntegralWeight t ^ (n + 1)) =
      Real.exp (n + 1) * ∫ t in Ioo (0 : ℝ) π, Real.exp (-(n + 1) * Gamma.binetPhi t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    simp only [lambertIntegralWeight, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    congr 1
    ring
  rw [show (1 - (n + 1 : ℝ)) = -(n : ℝ) by ring, Real.rpow_neg hn.le,
    Real.rpow_natCast, ← hexp, Real.Gamma_nat_eq_factorial] at hB
  have hnp : (n + 1 : ℝ) ^ n ≠ 0 := pow_ne_zero n hn.ne'
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnp, hf] at hB ⊢
  linarith

/-- The order `n + 1` term in the logarithmic kernel expanded around `z = 0`. -/
private def lambertLogIntegralTerm (z : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (-1) ^ n * (z * lambertIntegralWeight t) ^ (n + 1) / (n + 1)

/-- The integrated Taylor term is the corresponding coefficient of the Lambert series. -/
private lemma lambertLogIntegral_coefficient (z : ℂ) (n : ℕ) :
    (π : ℂ)⁻¹ * (∫ t in Ioo (0 : ℝ) π, lambertLogIntegralTerm z n t) =
      (-(n + 1) : ℂ) ^ n / (n + 1).factorial * z ^ (n + 1) := by
  have heq (t : ℝ) :
      lambertLogIntegralTerm z n t = ((-1 : ℂ) ^ n * z ^ (n + 1) / (n + 1)) *
        ((lambertIntegralWeight t ^ (n + 1) : ℝ) : ℂ) := by
    simp only [lambertLogIntegralTerm, mul_pow, Complex.ofReal_pow, div_eq_mul_inv]
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_complex_ofReal, integral_lambertIntegralWeight_pow]
  push_cast
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [show (-(n + 1) : ℂ) = -1 * (n + 1) by ring, mul_pow]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hp, hn, hf]

/-- Inside the Maclaurin disk, the logarithmic integral sums the series for `W₀`. -/
private lemma log_weight_eq_lambertW_of_norm_lt {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    (π : ℂ)⁻¹ * (∫ t in Ioo (0 : ℝ) π, Complex.log (1 + z * lambertIntegralWeight t)) =
      lambertW 0 z := by
  let r := ‖z‖ * Real.exp 1
  have hr0 : 0 ≤ r := by positivity
  have hr : r < 1 := by
    dsimp [r]
    calc ‖z‖ * Real.exp 1 < Real.exp (-1) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hz (Real.exp_pos 1)
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : ‖z * (lambertIntegralWeight t : ℂ)‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lambertIntegralWeight_pos t).le]
    exact mul_le_mul_of_nonneg_left (lambertIntegralWeight_le ht) (norm_nonneg z)
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π))
  have hser : HasSum (fun n => ∫ t in Ioo (0 : ℝ) π, lambertLogIntegralTerm z n t)
      (∫ t in Ioo (0 : ℝ) π, Complex.log (1 + z * lambertIntegralWeight t)) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (fun n _ => r ^ (n + 1))
      (fun n => ?_) (fun n => ha.mono fun t ht => ?_) ?_ ?_ (ha.mono fun t ht => ?_)
    · have hmeas : Measurable (lambertLogIntegralTerm z n) := by
        have hw := measurable_lambertIntegralWeight
        unfold lambertLogIntegralTerm
        fun_prop
      exact hmeas.aestronglyMeasurable
    · have hden : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hw : ‖z * (lambertIntegralWeight t : ℂ)‖ ^ (n + 1) ≤ r ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (hnorm t ht) _
      have hN : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
        simpa only [Nat.cast_succ] using Complex.norm_natCast (n + 1)
      dsimp only [lambertLogIntegralTerm]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hN]
      exact (div_le_self (by positivity) hden).trans hw
    · exact Eventually.of_forall fun _ => (summable_geometric_of_lt_one hr0 hr).mul_right r
        |>.congr (fun n => (pow_succ r n).symm)
    · exact integrable_const _
    · have h := (Complex.hasSum_taylorSeries_neg_log' (z := -(z * lambertIntegralWeight t)) (by
          rw [norm_neg]; exact (hnorm t ht).trans_lt hr)).neg
      simp only [neg_neg, sub_neg_eq_add] at h
      refine h.congr_fun fun n => ?_
      dsimp only [lambertLogIntegralTerm]
      rw [neg_pow (z * (lambertIntegralWeight t : ℂ)), pow_succ (-1 : ℂ) n]
      ring
  have hnormalized := (hser.mul_left ((π : ℂ)⁻¹)).congr_fun
    fun n => (lambertLogIntegral_coefficient z n).symm
  exact hnormalized.unique (lambertW_hasSum hz)

/-- The argument of the logarithmic kernel avoids the principal cut. -/
private lemma one_add_mul_mem_slitPlane_of_mem_lambertPrincipalDomain
    {z : ℂ} (hz : z ∈ lambertPrincipalDomain) {u : ℝ} (hu : u ∈ Icc 0 (Real.exp 1)) :
    1 + z * (u : ℂ) ∈ slitPlane := by
  rcases hu.1.eq_or_lt with hzero | hpos
  · simp [← hzero]
  rw [mem_slitPlane_iff]
  rcases mem_lambertPrincipalDomain.mp hz with hre | him
  · have hscale : Real.exp (-1) * u ≤ 1 := by
      calc Real.exp (-1) * u ≤ Real.exp (-1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hu.2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_lt_mul_of_pos_right hre hpos
    left
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linarith
  · right
    simp only [add_im, one_im, zero_add, mul_im, ofReal_im, mul_zero, ofReal_re]
    exact mul_ne_zero him hpos.ne'

set_option maxHeartbeats 600000 in
/-- The logarithmic integral is holomorphic on the principal domain. -/
private lemma differentiableOn_lambertLogIntegral :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioo (0 : ℝ) π,
      Complex.log (1 + z * lambertIntegralWeight t)) lambertPrincipalDomain := by
  intro z hz
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_lambertPrincipalDomain.mem_nhds hz)
  have hclosed : Metric.closedBall z (ε / 2) ⊆ lambertPrincipalDomain :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hb
  have hcompact := (isCompact_closedBall (x := z) (r := ε / 2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.exp 1))
  have hden (p : ℂ × ℝ) (hp : p ∈ Metric.closedBall z (ε / 2) ×ˢ Icc 0 (Real.exp 1)) :
      1 + p.1 * (p.2 : ℂ) ∈ slitPlane :=
    one_add_mul_mem_slitPlane_of_mem_lambertPrincipalDomain (hclosed hp.1) hp.2
  have hbase : Continuous (fun p : ℂ × ℝ => 1 + p.1 * (p.2 : ℂ)) := by fun_prop
  have hcont : ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ) / (1 + p.1 * (p.2 : ℂ)))
      (Metric.closedBall z (ε / 2) ×ˢ Icc 0 (Real.exp 1)) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn.div hbase.continuousOn
      (fun p hp => slitPlane_ne_zero (hden p hp))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hcont
  have hlog : ContinuousOn (fun p : ℂ × ℝ => Complex.log (1 + p.1 * (p.2 : ℂ)))
      (Metric.closedBall z (ε / 2) ×ˢ Icc 0 (Real.exp 1)) := by
    intro p hp
    exact (hbase.continuousAt.clog (hden p hp)).continuousWithinAt
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hlog
  let F : ℂ → ℝ → ℂ := fun w t => Complex.log (1 + w * lambertIntegralWeight t)
  let F' : ℂ → ℝ → ℂ := fun w t => lambertIntegralWeight t / (1 + w * lambertIntegralWeight t)
  have hw (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : lambertIntegralWeight t ∈ Icc 0 (Real.exp 1) :=
    ⟨(lambertIntegralWeight_pos t).le, lambertIntegralWeight_le ht⟩
  have hm (w : ℂ) : Measurable (F w) := by
    have hmeas := measurable_lambertIntegralWeight
    dsimp only [F]
    fun_prop
  have hm' : Measurable (F' z) := by
    have hmeas := measurable_lambertIntegralWeight
    dsimp only [F']
    fun_prop
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π))
  have hi : IntegrableOn (F z) (Ioo (0 : ℝ) π) :=
    IntegrableOn.of_bound measure_Ioo_lt_top (hm z).aestronglyMeasurable M
      (ha.mono fun t ht => hM (z, lambertIntegralWeight t) ⟨Metric.mem_closedBall_self
        (by positivity), hw t ht⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (bound := fun _ => C)
    (Metric.ball_mem_nhds z (half_pos hε)) (Eventually.of_forall fun w =>
      (hm w).aestronglyMeasurable) hi hm'.aestronglyMeasurable
    (ha.mono fun t ht w hw' => hC (w, lambertIntegralWeight t)
      ⟨Metric.ball_subset_closedBall hw', hw t ht⟩) (integrable_const C)
    (ha.mono fun t ht w hw' => ?_)).2.differentiableAt.differentiableWithinAt
  have hs := hden (w, lambertIntegralWeight t) ⟨Metric.ball_subset_closedBall hw', hw t ht⟩
  have hd := (Complex.hasDerivAt_log hs).comp w
    (((hasDerivAt_id w).mul_const (lambertIntegralWeight t : ℂ)).const_add 1)
  simpa only [F, F', Function.comp_def, id_eq, one_mul, div_eq_mul_inv, mul_comm] using hd

/-- The principal domain is a translate of the complex slit plane. -/
private lemma isPreconnected_lambertPrincipalDomain : IsPreconnected lambertPrincipalDomain := by
  let c : ℂ := Real.exp (-1)
  have hshift (z : ℂ) : z + c ∈ slitPlane ↔ z ∈ lambertPrincipalDomain := by
    simp only [mem_slitPlane_iff, mem_lambertPrincipalDomain, c, add_re, ofReal_re, add_im,
      ofReal_im, add_zero, ← neg_lt_iff_pos_add]
  have heq : (fun z : ℂ => z - c) '' slitPlane = lambertPrincipalDomain := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hshift _).mp (by rwa [sub_add_cancel])
    · intro hz
      exact ⟨z + c, (hshift _).mpr hz, add_sub_cancel_right z c⟩
  rw [← heq]
  have hc : IsPreconnected slitPlane := (starConvex_one_slitPlane.isPathConnected
    (by simp [mem_slitPlane_iff])).isConnected.isPreconnected
  exact hc.image _ (continuous_id.sub continuous_const).continuousOn

set_option maxHeartbeats 600000 in
/-- Logarithmic integralrepresentation on the full principal slit domain. -/
@[dlmf 4.13.E16]
theorem lambertW_integral_log {z : ℂ} (hz : z ∈ lambertPrincipalDomain) :
    lambertW 0 z = 1 / Real.pi * ∫ t in (0 : ℝ)..Real.pi,
      Complex.log (1 + z * (Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t) : ℝ)) := by
  have h₀ : (0 : ℂ) ∈ lambertPrincipalDomain := by
    left
    simpa using Real.exp_pos (-1)
  let L : ℂ → ℂ := fun w => (π : ℂ)⁻¹ *
    ∫ t in Ioo (0 : ℝ) π, Complex.log (1 + w * lambertIntegralWeight t)
  have hd : DifferentiableOn ℂ L lambertPrincipalDomain :=
    (differentiableOn_const (c := (π : ℂ)⁻¹)).mul differentiableOn_lambertLogIntegral
  have ha := hd.analyticOnNhd isOpen_lambertPrincipalDomain
  have hevent : lambertW 0 =ᶠ[𝓝 (0 : ℂ)] L := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-1))] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (log_weight_eq_lambertW_of_norm_lt hw).symm
  have h : EqOn (lambertW 0) L lambertPrincipalDomain :=
    lambertW_principal_analytic.eqOn_of_preconnected_of_eventuallyEq ha
      isPreconnected_lambertPrincipalDomain h₀ hevent
  calc
    lambertW 0 z = L z := h hz
    _ = _ := by
      dsimp only [L]
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, one_div]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [lambertIntegralWeight_eq ht]

/-- The weight is Binet’s exponential on the open angular interval. -/
private lemma ofReal_lambertIntegralWeight_eq_binetPathF {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    (lambertIntegralWeight t : ℂ) = Gamma.binetPathF (-1) 1 t := by
  rw [Gamma.binetPathF, lambertIntegralWeight, ofReal_exp, Gamma.exp_binetPathLog ht,
    Gamma.binetPathLog, Gamma.binetPhi]
  congr 1
  push_cast
  ring

/-- The numerator in the rational representation, equal to `t φ′(t)`. -/
private def lambertIntegralPhaseFactor (t : ℝ) : ℝ :=
  (1 - t * Real.cos t / Real.sin t) ^ 2 + t ^ 2

/-- Differentiate the complex embedding of the real Lambert integral weight. -/
private lemma hasDerivAt_ofReal_lambertIntegralWeight {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (fun s : ℝ => (lambertIntegralWeight s : ℂ))
      ((-lambertIntegralWeight t * lambertIntegralPhaseFactor t / t : ℝ) : ℂ) t := by
  have hd := (Gamma.hasDerivAt_binetPathF (-1) 1 ht).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ofReal_lambertIntegralWeight_eq_binetPathF hs)
  have he : (((t * Real.cot t : ℝ) : ℂ) + (t : ℂ) * I - 1) *
      (((1 / t - Real.cot t : ℝ) : ℂ) + I) = ((-lambertIntegralPhaseFactor t / t : ℝ) : ℂ) := by
    have hs := Real.sin_pos_of_mem_Ioo ht
    apply Complex.ext <;> simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, lambertIntegralPhaseFactor] <;>
      rw [Real.cot_eq_cos_div_sin] <;> field_simp [ht.1.ne', hs.ne'] <;> ring
  refine hd.congr_deriv ?_
  rw [Gamma.binetPathTerm_add_one, Gamma.binetPathTerm, ← Gamma.binetPathF,
    ← ofReal_lambertIntegralWeight_eq_binetPathF ht, Gamma.exp_binetPathLog ht,
    Gamma.binetPathLogDeriv]
  simp only [ofReal_neg, ofReal_one, one_mul, neg_one_mul, ← sub_eq_add_neg]
  calc
    _ = (lambertIntegralWeight t : ℂ) *
        ((((t * Real.cot t : ℝ) : ℂ) + (t : ℂ) * I - 1) *
          (((1 / t - Real.cot t : ℝ) : ℂ) + I)) := by ring
    _ = _ := by rw [he]; push_cast; ring

/-- The logarithmic kernel on the principal branch. -/
private def lambertIntegralLog (z : ℂ) (t : ℝ) : ℂ :=
  Complex.log (1 + z * lambertIntegralWeight t)

/-- The denominator of the rational formula before translating by `z`. -/
private def lambertIntegralDenominator (t : ℝ) : ℝ :=
  t * Real.exp (-t * Real.cos t / Real.sin t) / Real.sin t

/-- The rational kernel obtained by integrating the logarithmic formula by parts. -/
private def lambertIntegralRational (z : ℂ) (t : ℝ) : ℂ :=
  lambertIntegralPhaseFactor t / (z + lambertIntegralDenominator t)

/-- The derivative of the angular variable times the logarithmic kernel. -/
private lemma hasDerivAt_mul_lambertIntegralLog {z : ℂ} (hz : z ∈ lambertPrincipalDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * lambertIntegralLog z s)
      (lambertIntegralLog z t - z * lambertIntegralRational z t) t := by
  have hWd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) :
      lambertIntegralWeight t * lambertIntegralDenominator t = 1 := by
    have hs := (Real.sin_pos_of_mem_Ioo ht).ne'
    rw [lambertIntegralWeight_eq ht]
    dsimp only [lambertIntegralDenominator]
    rw [show -t * Real.cos t / Real.sin t = -(t * Real.cos t / Real.sin t) by ring, Real.exp_neg]
    field_simp [ht.1.ne', hs, (Real.exp_pos _).ne']
  have hs := one_add_mul_mem_slitPlane_of_mem_lambertPrincipalDomain hz
    ⟨(lambertIntegralWeight_pos t).le, lambertIntegralWeight_le ht⟩
  have hwt := hasDerivAt_ofReal_lambertIntegralWeight ht
  have hlog := ((hwt.const_mul z).const_add 1).clog_real hs
  have h := (hasDerivAt_id' t).ofReal_comp.mul hlog
  refine h.congr_deriv ?_
  have hwd : (lambertIntegralWeight t : ℂ) * lambertIntegralDenominator t = 1 := by
    exact_mod_cast hWd t ht
  have hfactor : (1 + z * lambertIntegralWeight t) * (lambertIntegralDenominator t : ℂ) =
      z + lambertIntegralDenominator t := by
    linear_combination z * hwd
  have hn := slitPlane_ne_zero hs
  have hD : (lambertIntegralDenominator t : ℂ) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hwd
    exact zero_ne_one hwd
  have hden : z + (lambertIntegralDenominator t : ℂ) ≠ 0 := hfactor ▸ mul_ne_zero hn hD
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  dsimp only [lambertIntegralRational, lambertIntegralLog]
  push_cast
  rw [hfactor.symm]
  field_simp [hn, hD, htC]
  linear_combination -z * (lambertIntegralPhaseFactor t : ℂ) * hwd

/-- Rational integral representation on the full principal slit domain. -/
@[dlmf 4.13.E15]
theorem lambertW_integral_rational {z : ℂ} (hz : z ∈ lambertPrincipalDomain) :
    lambertW 0 z = z / Real.pi * ∫ t in (0 : ℝ)..Real.pi,
      (((1 - t * Real.cos t / Real.sin t) ^ 2 + t ^ 2 : ℝ) : ℂ) /
        (z + t * Real.exp (-t * Real.cos t / Real.sin t) / Real.sin t) := by
  have hR : IntervalIntegrable (lambertIntegralRational z) volume 0 π := by
    unfold lambertIntegralRational lambertIntegralDenominator lambertIntegralPhaseFactor
    simp only [ofReal_div, ofReal_mul]
    exact integrable_lambertW_integral_rational hz
  have hLg : ∀ t ∈ Ioo (0 : ℝ) π, lambertIntegralLog z t = Complex.log (1 + z *
      (Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t) : ℝ)) := by
    intro t ht
    dsimp only [lambertIntegralLog]
    rw [lambertIntegralWeight_eq ht]
  have hg : IntervalIntegrable (lambertIntegralLog z) volume 0 π := by
    have h := integrable_lambertW_integral_log hz
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at h ⊢
    exact h.congr_fun (fun t ht => (hLg t ht).symm) measurableSet_Ioo
  have h₀w : Tendsto (fun t => (lambertIntegralWeight t : ℂ)) (𝓝[>] 0) (𝓝 (Complex.exp 1)) :=
    (Gamma.tendsto_binetPathF_zero (-1) 1).congr' (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      exact (ofReal_lambertIntegralWeight_eq_binetPathF ht).symm)
  have hπw : Tendsto (fun t => (lambertIntegralWeight t : ℂ)) (𝓝[<] π) (𝓝 0) :=
    (Gamma.tendsto_binetPathF_pi (-1) one_pos).congr' (by
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
      exact (ofReal_lambertIntegralWeight_eq_binetPathF ht).symm)
  have hg0 : Tendsto (lambertIntegralLog z) (𝓝[>] 0) (𝓝 (Complex.log (1 + z * Complex.exp 1))) := by
    have hs := one_add_mul_mem_slitPlane_of_mem_lambertPrincipalDomain hz
      ⟨(Real.exp_pos 1).le, le_rfl⟩
    rw [ofReal_exp, ofReal_one] at hs
    exact (h₀w.const_mul z |>.const_add 1).clog hs
  have hgπ : Tendsto (lambertIntegralLog z) (𝓝[<] π) (𝓝 0) := by
    unfold lambertIntegralLog
    simpa only [mul_zero, add_zero, Complex.log_one] using
      (hπw.const_mul z |>.const_add 1).clog (by simp [mem_slitPlane_iff])
  have h0 : Tendsto (fun s : ℝ => (s : ℂ) * lambertIntegralLog z s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero, zero_mul] using
      ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul hg0
  have hπ : Tendsto (fun s : ℝ => (s : ℂ) * lambertIntegralLog z s) (𝓝[<] π) (𝓝 0) := by
    simpa only [mul_zero] using
      ((continuous_ofReal.tendsto π).mono_left nhdsWithin_le_nhds).mul hgπ
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos
    (fun _ ht => hasDerivAt_mul_lambertIntegralLog hz ht)
    (hg.sub (hR.const_mul z)) h0 hπ
  rw [sub_self, intervalIntegral.integral_sub hg (hR.const_mul z),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hEq
  have h := lambertW_integral_log hz
  have hgEq : (∫ t in (0 : ℝ)..π, lambertIntegralLog z t) = ∫ t in (0 : ℝ)..π,
      Complex.log (1 + z * (Real.sin t / t * Real.exp (t * Real.cos t / Real.sin t) : ℝ)) := by
    simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hLg
  rw [h, ← hgEq, hEq]
  simp only [lambertIntegralRational, lambertIntegralDenominator, ofReal_mul,
    lambertIntegralPhaseFactor, mul_assoc, mul_left_comm ((π : ℂ)⁻¹), div_eq_mul_inv,
    ofReal_inv, one_mul]

end PrincipalIntegralRepresentations

/-- The singular growth of a nonprincipal branch at zero is logarithmic. -/
theorem lambertW_other_logarithmic_growth (k : ℤ) (hk : k ≠ 0) :
    Tendsto (fun z : ℂ => ‖lambertW k z‖ / |Real.log ‖z‖|)
      (𝓝[Complex.slitPlane] 0) (𝓝 1) := by
  set C : ℝ := Real.pi + 2 * Real.pi * |(k : ℝ)|
  have hC : 0 ≤ C := by positivity
  set l := 𝓝[Complex.slitPlane] (0 : ℂ)
  have hL : Tendsto (fun z : ℂ => |Real.log ‖z‖|) l atTop := by
    have h0 : Tendsto (fun z : ℂ => ‖z‖) l (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := (continuous_norm.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s :=
          Complex.slitPlane))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
    exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)
  -- the estimate
  have key : ∀ z ∈ Complex.slitPlane, 1 ≤ |Real.log ‖z‖| →
      abs (‖lambertW k z‖ - |Real.log ‖z‖|) ≤ 8 * Real.sqrt (|Real.log ‖z‖| + C) + Real.pi + C := by
    intro z hz hL1
    set ξ := Complex.log z + 2 * Real.pi * I * k
    have hΩ := log_add_mem_lambertOmegaDomain k hz
    have hW : lambertW k z = lambertLogMapInv ξ := by
      rw [lambertW_eq_lambertBranchValue, lambertBranchValue_of_mem_slitPlane k hz]
    obtain ⟨hS, hg⟩ := lambertLogMapInv_spec hΩ
    have him : |ξ.im| ≤ C := by
      rw [im_log_add_two_pi_mul_I_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      simp only [C]; linarith [abs_arg_le_pi z]
    have him2 : Real.pi ≤ |ξ.im| := by
      rw [im_log_add_two_pi_mul_I_mul]
      have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
      have := abs_arg_le_pi z
      have h2 : 2 * Real.pi * |(k : ℝ)| ≤ |arg z + 2 * Real.pi * k| + |arg z| := by
        have := abs_sub (arg z + 2 * Real.pi * k) (arg z)
        rwa [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          at this
      nlinarith [Real.pi_pos]
    have hW1 : 1 ≤ ‖lambertLogMapInv ξ‖ :=
      one_le_norm_of_pi_le_abs_lambertLogMap_im hS (by rw [hg]; exact him2)
    have hre : ξ.re = Real.log ‖z‖ := re_log_add_two_pi_mul_I_mul k z
    have hξ1 : |Real.log ‖z‖| ≤ ‖ξ‖ := by rw [← hre]; exact Complex.abs_re_le_norm ξ
    have hξ2 : ‖ξ‖ ≤ |Real.log ‖z‖| + C := by
      refine (Complex.norm_le_abs_re_add_abs_im ξ).trans ?_; rw [hre]; linarith
    have hd := norm_lambertLogMapInv_sub_le hΩ hW1 (by linarith)
    have hsq : Real.sqrt ‖ξ‖ ≤ Real.sqrt (|Real.log ‖z‖| + C) := Real.sqrt_le_sqrt hξ2
    rw [hW, abs_le]
    have t1 := norm_sub_norm_le (lambertLogMapInv ξ) ξ
    have t2 := norm_sub_norm_le ξ (lambertLogMapInv ξ)
    rw [norm_sub_rev] at t2
    constructor <;> nlinarith [Real.pi_pos]
  have hB : Tendsto (fun t : ℝ => (8 * Real.sqrt (t + C) + Real.pi + C) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 8 * (Real.sqrt t)⁻¹ +
        (8 * Real.sqrt C + Real.pi + C) * t⁻¹) atTop (𝓝 0) := by
      have a := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 8
      have b := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (8 * Real.sqrt C + Real.pi + C)
      simpa using a.add b
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have hs : Real.sqrt (t + C) ≤ Real.sqrt t + Real.sqrt C := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt ht.le, Real.sq_sqrt hC, Real.sqrt_nonneg t, Real.sqrt_nonneg C]
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      rw [div_le_iff₀ ht]
      have e : (8 * (Real.sqrt t)⁻¹ + (8 * Real.sqrt C + Real.pi + C) * t⁻¹) * t =
          8 * Real.sqrt t + (8 * Real.sqrt C + Real.pi + C) := by
        field_simp; linear_combination (-8) * Real.sq_sqrt ht.le
      rw [e]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hB.comp hL)
  filter_upwards [self_mem_nhdsWithin, hL.eventually (eventually_ge_atTop 1)] with z hz hL1
  have hpos : 0 < |Real.log ‖z‖| := by linarith
  simp only [Function.comp, Real.norm_eq_abs]
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (key z hz hL1) hpos.le

/-- Differential of the inverse substitution `z=w exp w` used in Lambert integrals. -/
theorem hasDerivAt_lambert_forward (w : ℂ) :
    HasDerivAt (fun w : ℂ => w * Complex.exp w) ((w + 1) * Complex.exp w) w := by
  simpa only [id_eq, Pi.mul_apply, one_mul, add_mul, add_comm] using
    (hasDerivAt_id w).fun_mul (Complex.hasDerivAt_exp w)

end DLMF.Elementary

end
end
