/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Series.Laurent
public import DLMF.Weierstrass.Series.SigmaConvergence
import DLMF.Weierstrass.Series.SigmaRecurrence
import DLMF.Weierstrass.Basic.LatticesAndSigma
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.RingTheory.PowerSeries.Convolution
import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Identification of the Weierstrass sigma power series

Specializing the two invariants identifies the formal zeta coefficients
with the Laurent expansion of the lattice zeta function. The logarithmic
derivative and the normalization `σ'(0) = 1` identify the Taylor series of
lattice sigma with the formal DLMF series. Absolute local convergence permits
termwise computation of the Taylor coefficients of the entire sum, and the
identity theorem gives equality for every argument.
-/

public noncomputable section

open Finset PowerSeries Filter Metric
open scoped Topology NNReal ENNReal

namespace DLMF.Weierstrass.SigmaPowerSeries

open PeriodPair

/-- Specialize invariant polynomials at g₂/2 and 2g₃. -/
private def evaluateInvariants (g₂ g₃ : ℂ) : Coefficient →+* ℂ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℂ) ![g₂ / 2, 2 * g₃]

/-- First invariant specialization. -/
@[simp] private theorem evaluateInvariants_x (g₂ g₃ : ℂ) :
    evaluateInvariants g₂ g₃ (MvPolynomial.X 0) = g₂ / 2 := by simp [evaluateInvariants]

/-- Second invariant specialization. -/
@[simp] private theorem evaluateInvariants_y (g₂ g₃ : ℂ) :
    evaluateInvariants g₂ g₃ (MvPolynomial.X 1) = 2 * g₃ := by simp [evaluateInvariants]

/-- Rational constants specialize by complex coercion. -/
private theorem evaluateInvariants_rat (g₂ g₃ : ℂ) (r : ℚ) :
    evaluateInvariants g₂ g₃ (algebraMap ℚ Coefficient r) = (r : ℂ) :=
  RingHom.map_rat_algebraMap _ _

/-- From index two the specialized coefficients are Laurent coefficients of ℘. -/
private theorem evaluateInvariants_ellipticPCoeff (L : PeriodPair) {n : ℕ} (hn : 2 ≤ n) :
    evaluateInvariants L.g₂ L.g₃ (ellipticPCoeff n) = laurentCoeff L n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₂ : n = 2
    · subst n
      rw [ellipticPCoeff_two, map_mul, evaluateInvariants_rat, evaluateInvariants_x,
        laurentCoeff_two]
      norm_num
      ring
    by_cases h₃ : n = 3
    · subst n
      rw [ellipticPCoeff_three, map_mul, evaluateInvariants_rat, evaluateInvariants_y,
        laurentCoeff_three]
      norm_num
      ring
    have h₄ : 4 ≤ n := by omega
    rw [ellipticPCoeff_recursion h₄, laurentCoeff_recursion L h₄, map_mul,
      evaluateInvariants_rat, map_sum]
    push_cast
    congr 1
    apply sum_congr rfl
    intro i hi
    have h := mem_Icc.mp hi
    rw [map_mul, ih i (by omega) (by omega), ih (n - i) (by omega) (by omega)]

/-- Specialize the invariants and double the series degrees. -/
private def expandedEvaluation (g₂ g₃ : ℂ) : Series →+* PowerSeries ℂ :=
  (PowerSeries.expand (R := ℂ) 2 (by decide)).toRingHom.comp
    (PowerSeries.map (evaluateInvariants g₂ g₃))

/-- Odd degrees vanish under expanded specialization. -/
private theorem coeff_expandedEvaluation (g₂ g₃ : ℂ) (f : Series) (n : ℕ) :
    coeff n (expandedEvaluation g₂ g₃ f) =
      if 2 ∣ n then evaluateInvariants g₂ g₃ (coeff (n / 2) f) else 0 := by
  change coeff n (PowerSeries.expand 2 (by decide)
    (PowerSeries.map (evaluateInvariants g₂ g₃) f)) = _
  rw [PowerSeries.coeff_expand]
  simp only [coeff_map]

/-- Even coefficients recover the specialized series. -/
private theorem coeff_expandedEvaluation_even (g₂ g₃ : ℂ) (f : Series) (n : ℕ) :
    coeff (2 * n) (expandedEvaluation g₂ g₃ f) = evaluateInvariants g₂ g₃ (coeff n f) := by
  change coeff (2 * n) (PowerSeries.expand 2 (by decide)
    (PowerSeries.map (evaluateInvariants g₂ g₃) f)) = _
  rw [coeff_expand_mul, coeff_map]

/-- Ordinary Euler operator on formal series. -/
private def ordinaryEuler (f : PowerSeries ℂ) : PowerSeries ℂ := PowerSeries.X * derivative f

/-- Euler differentiation multiplies by the degree. -/
private theorem coeff_ordinaryEuler (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (ordinaryEuler f) = n * coeff n f := by
  unfold ordinaryEuler
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]; ring

/-- Doubling degrees intertwines the Euler operators. -/
private theorem ordinaryEuler_expandedEvaluation (g₂ g₃ : ℂ) (f : Series) :
    ordinaryEuler (expandedEvaluation g₂ g₃ f) = expandedEvaluation g₂ g₃ (euler f) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simp only [coeff_ordinaryEuler, coeff_expandedEvaluation_even, coeff_euler, map_mul,
      map_ofNat, map_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  · simp only [coeff_ordinaryEuler, coeff_expandedEvaluation, hn, ↓reduceIte, mul_zero]

/-- Remove the pole by extending zζ(z) through zero. -/
private def regularZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  1 + z * (weierstrassZeta L z - 1 / z)

/-- Regularized zeta has no odd terms. -/
private theorem coeff_expandedZeta_odd (L : PeriodPair) {n : ℕ} (hn : ¬2 ∣ n) :
    coeff n (expandedEvaluation L.g₂ L.g₃ ellipticZeta) = 0 := by
  simp [coeff_expandedEvaluation, hn]

/-- Even zeta coefficients from the Laurent expansion of ℘. -/
private theorem coeff_expandedZeta_tail (L : PeriodPair) (n : ℕ) :
    coeff (2 * (n + 2)) (expandedEvaluation L.g₂ L.g₃ ellipticZeta) =
      -(laurentCoeff L (n + 2) / (2 * ((n + 2 : ℕ) : ℂ) - 1)) := by
  rw [coeff_expandedEvaluation_even, coeff_ellipticZeta, map_mul, evaluateInvariants_rat,
    evaluateInvariants_ellipticPCoeff L (by omega)]
  push_cast
  ring

/-- The formal expansion sums to regularized zeta inside the first lattice radius. -/
private theorem hasSum_expandedZeta (L : PeriodPair) {z : ℂ}
    (hz : ∀ w ∈ L.lattice, w ≠ 0 → ‖z‖ < ‖w‖) :
    HasSum (fun n : ℕ => coeff n (expandedEvaluation L.g₂ L.g₃ ellipticZeta) * z ^ n)
      (regularZeta L z) := by
  let f (n : ℕ) := coeff n (expandedEvaluation L.g₂ L.g₃ ellipticZeta) * z ^ n -
    if n = 0 then 1 else 0
  let i (n : ℕ) := 2 * (n + 2)
  have hi : Function.Injective i := by
    intro a b h
    dsimp [i] at h
    omega
  have hi0 : ∀ n : ℕ, n ∉ Set.range i → f n = 0 := by
    intro n hn
    by_cases h₂ : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h₂
      have hk : k < 2 := by
        by_contra! h
        exact hn ⟨k - 2, by dsimp [i]; omega⟩
      interval_cases k
      · change f 0 = 0
        simp only [f, coeff_expandedEvaluation, dvd_zero, ↓reduceIte, Nat.zero_div,
          coeff_ellipticZeta_zero, map_one, pow_zero, mul_one, sub_self]
      · change f 2 = 0
        have h : coeff 2 (expandedEvaluation L.g₂ L.g₃ ellipticZeta) = 0 := by
          simpa using coeff_expandedEvaluation_even L.g₂ L.g₃ ellipticZeta 1
        simp [f, h]
    · have h₀ : n ≠ 0 := fun h => h₂ (h ▸ dvd_zero 2)
      simp [f, coeff_expandedZeta_odd L h₂, h₀]
  have ht := (Function.Injective.hasSum_iff (f := f) hi hi0).mp
    (show HasSum (f ∘ i) (z * (weierstrassZeta L z - 1 / z)) by
      convert (weierstrassZeta_laurent L hz).mul_left z using 1
      funext n
      have h : i n ≠ 0 := by dsimp [i]; omega
      simp only [Function.comp_apply, f, h, ↓reduceIte, sub_zero, i, coeff_expandedZeta_tail]
      conv_lhs => rw [show 2 * (n + 2) = 2 * (n + 2) - 1 + 1 by omega, pow_succ]
      push_cast
      ring)
  change HasSum _ (1 + z * (weierstrassZeta L z - 1 / z))
  convert (hasSum_ite_eq 0 (1 : ℂ)).add ht using 1
  funext n
  dsimp only [f]
  split_ifs <;> ring

/-- Nonzero periods have a uniform positive lower norm bound. -/
private theorem exists_lattice_radius (L : PeriodPair) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ L.lattice, w ≠ 0 → r ≤ ‖w‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (L.compl_lattice_sdiff_singleton_mem_nhds (0 : ℂ))
  refine ⟨r, hr, fun w hw h₀ => le_of_not_gt fun hlt => ?_⟩
  have h := hball (mem_ball_zero_iff.mpr hlt)
  exact h ⟨hw, h₀⟩

/-- Power series of regularized zeta at zero. -/
private theorem hasFPowerSeriesAt_regularZeta (L : PeriodPair) :
    HasFPowerSeriesAt (regularZeta L) (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (expandedEvaluation L.g₂ L.g₃ ellipticZeta))) 0 := by
  obtain ⟨r, hr, hmin⟩ := exists_lattice_radius L
  let f (n : ℕ) := coeff n (expandedEvaluation L.g₂ L.g₃ ellipticZeta)
  let p := FormalMultilinearSeries.ofScalars ℂ f
  have hs {z : ℂ} (hz : ‖z‖ < r) := hasSum_expandedZeta L
    (fun w hw h₀ => hz.trans_le (hmin w hw h₀))
  refine ⟨ENNReal.ofReal r, ?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
  · change ENNReal.ofReal r ≤ p.radius
    apply ENNReal.le_of_forall_nnreal_lt
    intro q hq
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    have hqr : (q : ℝ) < r := ENNReal.coe_lt_ofReal.mp hq
    have hnorm : ‖((q : ℝ) : ℂ)‖ = (q : ℝ) := by norm_num
    have hqz : ‖((q : ℝ) : ℂ)‖ < r := by rw [hnorm]; exact hqr
    have h := summable_norm_iff.mpr (hs hqz).summable
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, hnorm] using h
  · intro z hz
    have hzr : ‖z‖ < r := by
      simpa only [Metric.eball_ofReal, mem_ball, dist_zero_right, max_eq_left hr.le] using hz
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs hzr

/-- Regularized zeta realizes the formal Taylor series. -/
private theorem taylorSeries_regularZeta (L : PeriodPair) :
    TauCeti.taylorSeries (regularZeta L) 0 = expandedEvaluation L.g₂ L.g₃ ellipticZeta := by
  apply PowerSeries.ext
  intro n
  rw [(hasFPowerSeriesAt_regularZeta L).coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

/-- Taylor coefficients via iterated derivatives. -/
private theorem coeff_taylorAtZero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff n (TauCeti.taylorSeries f 0) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

/-- Differentiating a germ at zero differentiates its Taylor series. -/
private theorem taylorSeries_derivative {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    TauCeti.taylorSeries (deriv f) 0 = derivative (TauCeti.taylorSeries f 0) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_taylorAtZero hf.deriv, coeff_derivative, coeff_taylorAtZero hf, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  field_simp

/-- The coordinate has Taylor series X. -/
private theorem taylorSeries_coordinate :
    TauCeti.taylorSeries (fun z : ℂ => z) 0 = PowerSeries.X := by
  simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (a := (0 : ℂ))

/-- Weierstrass sigma is entire. -/
private theorem analytic_weierstrassSigma (L : PeriodPair) :
    AnalyticOnNhd ℂ (weierstrassSigma L) Set.univ :=
  (differentiable_weierstrassSigma L).differentiableOn.analyticOnNhd isOpen_univ

/-- Remove the simple zero of sigma by divided differences. -/
private def regularSigma (L : PeriodPair) : ℂ → ℂ := dslope (weierstrassSigma L) 0

/-- Normalized sigma equals one at zero. -/
private theorem regularSigma_zero (L : PeriodPair) : regularSigma L 0 = 1 := by
  rw [regularSigma, dslope_same, (hasDerivAt_weierstrassSigma_zero L).deriv]

/-- Sigma vanishes at the origin. -/
private theorem weierstrassSigma_at_zero (L : PeriodPair) : weierstrassSigma L 0 = 0 :=
  (weierstrassSigma_eq_zero_iff L).mpr (zero_mem _)

/-- Away from zero the divided difference is σ(z)/z. -/
private theorem regularSigma_of_ne_zero (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) :
    regularSigma L z = weierstrassSigma L z / z := by
  rw [regularSigma, dslope_of_ne _ hz, slope_def_field, sub_zero, weierstrassSigma_at_zero,
    sub_zero]

/-- Euler equation for normalized sigma near zero. -/
private theorem regularSigma_logDerivative (L : PeriodPair) :
    (fun z => z * deriv (regularSigma L) z) =ᶠ[𝓝 0] (regularZeta L - 1) * regularSigma L := by
  obtain ⟨r, hr, hmin⟩ := exists_lattice_radius L
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  by_cases h0 : z = 0
  · simp [h0, regularZeta]
  have hnot : z ∉ L.lattice := fun hmem => by
    have hh := hmin z hmem h0
    rw [mem_ball, dist_zero_right] at hz
    exact (not_le_of_gt hz) hh
  have hd : HasDerivAt (regularSigma L)
      ((deriv (weierstrassSigma L) z * z - weierstrassSigma L z) / z ^ 2) z := by
    have hQ : regularSigma L =ᶠ[𝓝 z] fun w => weierstrassSigma L w / id w := by
      filter_upwards [eventually_ne_nhds h0] with w hw
      exact regularSigma_of_ne_zero L hw
    have hd₀ := (differentiable_weierstrassSigma L z).hasDerivAt.div (hasDerivAt_id z) h0
    have h := hd₀.congr_of_eventuallyEq hQ
    simpa only [id_eq, mul_one] using h
  rw [hd.deriv, deriv_weierstrassSigma_eq_mul L hnot]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, regularZeta]
  rw [regularSigma_of_ne_zero L h0]
  field_simp
  ring

/-- Uniqueness for the Euler equation with prescribed constant term. -/
private theorem eq_of_ordinaryEuler_eq_mul {P Q C : PowerSeries ℂ} (hC : coeff 0 C = 0)
    (hP : ordinaryEuler P = C * P) (hQ : ordinaryEuler Q = C * Q)
    (hzero : coeff 0 P = coeff 0 Q) : P = Q := by
  let f := P - Q
  have h : ordinaryEuler f = C * f := by
    dsimp only [f, ordinaryEuler] at hP hQ ⊢
    rw [map_sub, mul_sub, hP, hQ, mul_sub]
  have hF : ∀ n, coeff n f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · rw [hn]
        change coeff 0 (P - Q) = 0
        rw [map_sub, hzero, sub_self]
      have hkey := congrArg (coeff n) h
      rw [coeff_ordinaryEuler, coeff_mul_eq_first_of_lower_zero ih, hC, zero_mul] at hkey
      exact (mul_eq_zero.mp hkey).resolve_left (Nat.cast_ne_zero.mpr hn)
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact hF n

/-- Specialization gives the Taylor series of normalized sigma. -/
private theorem taylorSeries_regularSigma (L : PeriodPair) :
    TauCeti.taylorSeries (regularSigma L) 0 = expandedEvaluation L.g₂ L.g₃ sigmaNormalized := by
  let e := expandedEvaluation L.g₂ L.g₃
  have hZ := (hasFPowerSeriesAt_regularZeta L).analyticAt
  have hS : AnalyticAt ℂ (regularSigma L) 0 := (analytic_weierstrassSigma L 0 trivial).dslope 0
  have hId : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have h₁ : TauCeti.taylorSeries (regularZeta L - 1) 0 = e ellipticZeta - 1 := by
    rw [show regularZeta L - 1 = regularZeta L + (fun _ => -1) by
      funext z; simp [sub_eq_add_neg],
      TauCeti.taylorSeries_add hZ analyticAt_const, TauCeti.taylorSeries_const,
      taylorSeries_regularZeta]
    simp [sub_eq_add_neg, e]
  have hZ' : AnalyticAt ℂ (regularZeta L - 1) 0 := hZ.sub analyticAt_const
  apply eq_of_ordinaryEuler_eq_mul (C := e ellipticZeta - 1)
  · rw [map_sub, coeff_one]
    change coeff 0 (expandedEvaluation L.g₂ L.g₃ ellipticZeta) - 1 = 0
    simp [coeff_expandedEvaluation]
  · have hh := TauCeti.taylorSeries_congr (regularSigma_logDerivative L)
    change TauCeti.taylorSeries ((fun z : ℂ => z) * deriv (regularSigma L)) 0 = _ at hh
    rw [TauCeti.taylorSeries_mul hId hS.deriv, taylorSeries_coordinate,
      taylorSeries_derivative hS, TauCeti.taylorSeries_mul hZ' hS, h₁] at hh
    exact hh
  · rw [ordinaryEuler_expandedEvaluation, euler_sigmaNormalized]
    simp only [map_mul, map_sub, map_one]
    rfl
  · rw [TauCeti.coeff_taylorSeries, Function.iterate_zero, id_eq, regularSigma_zero]
    simp [coeff_expandedEvaluation]

/-- Restoring the simple zero recovers the Taylor series of sigma. -/
private theorem taylorSeries_weierstrassSigma (L : PeriodPair) :
    TauCeti.taylorSeries (weierstrassSigma L) 0 =
      PowerSeries.X * expandedEvaluation L.g₂ L.g₃ sigmaDoubleSeries := by
  have hfunc : weierstrassSigma L = (fun z : ℂ => z) * regularSigma L := by
    ext z
    by_cases hz : z = 0
    · simp [hz, weierstrassSigma_at_zero]
    · simp only [Pi.mul_apply, regularSigma_of_ne_zero L hz]
      field_simp
  have hId : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have hS : AnalyticAt ℂ (regularSigma L) 0 := (analytic_weierstrassSigma L 0 trivial).dslope 0
  rw [hfunc, TauCeti.taylorSeries_mul hId hS, taylorSeries_coordinate, taylorSeries_regularSigma,
    sigmaDoubleSeries_eq]

/-- Invariant specialization groups terms by weight. -/
private theorem evaluateInvariants_sigmaDoubleSeries (g₂ g₃ : ℂ) (k : ℕ) :
    evaluateInvariants g₂ g₃ (coeff k sigmaDoubleSeries) =
      ∑ p ∈ weightIndices k, (normalizedDoubleCoeff p.1 p.2 : ℂ) * (g₂ / 2) ^ p.1 *
        (2 * g₃) ^ p.2 := by
  simp only [sigmaDoubleSeries, coeff_mk, map_sum]
  apply sum_congr rfl
  intro p hp
  have he : MvPolynomial.monomial (exponents p.1 p.2) (normalizedDoubleCoeff p.1 p.2) =
      algebraMap ℚ Coefficient (normalizedDoubleCoeff p.1 p.2) *
        (MvPolynomial.X 0 : Coefficient) ^ p.1 * (MvPolynomial.X 1 : Coefficient) ^ p.2 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rfl
  rw [he, map_mul, map_mul, evaluateInvariants_rat, map_pow, map_pow, evaluateInvariants_x,
    evaluateInvariants_y]

/-- Fixing the invariants gives an entire function of z. -/
private theorem analytic_sigmaInvariantsSeries_slice (g₂ g₃ : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => sigmaInvariantsSeries (z, g₂, g₃)) Set.univ := by
  have h : Differentiable ℂ (fun z : ℂ => (z, g₂, g₃)) := by fun_prop
  exact (differentiable_sigmaInvariantsSeries.comp h).differentiableOn.analyticOnNhd isOpen_univ

/-- Summable local majorant for each invariant slice. -/
private theorem invSlice_localDominance (g₂ g₃ z : ℂ) :
    ∃ V ∈ 𝓝 z, ∃ M : ℕ × ℕ → ℝ, Summable M ∧
      ∀ p v, v ∈ V → ‖sigmaSeriesTerm p (v, g₂, g₃)‖ ≤ M p := by
  let f (z : ℂ) : ℂ × ℂ × ℂ := (z, g₂, g₃)
  obtain ⟨V, hV, M, hM, hbound⟩ := sigmaSeriesTerm_localDominance (f z)
  have hc : Continuous f := by unfold f; fun_prop
  exact ⟨f ⁻¹' V, hc.continuousAt hV, M, hM, fun p v hv => hbound p _ hv⟩

/-- Only the matching degree contributes to a derivative at zero. -/
private theorem iteratedDeriv_sigmaSeriesTerm_at_zero (g₂ g₃ : ℂ) (p : ℕ × ℕ) (d : ℕ) :
    iteratedDeriv d (fun z : ℂ => sigmaSeriesTerm p (z, g₂, g₃)) 0 / (d.factorial : ℂ) =
      if d = 2 * weight p.1 p.2 + 1 then
        (normalizedDoubleCoeff p.1 p.2 : ℂ) * (g₂ / 2) ^ p.1 * (2 * g₃) ^ p.2
      else 0 := by
  let c := (normalizedDoubleCoeff p.1 p.2 : ℂ) * (g₂ / 2) ^ p.1 * (2 * g₃) ^ p.2
  change iteratedDeriv d (fun z : ℂ => c * z ^ (2 * weight p.1 p.2 + 1)) 0 /
    (d.factorial : ℂ) = _
  rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · rw [h, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · rw [Nat.cast_zero, mul_zero, zero_div]

/-- Taylor series of the double sum with fixed invariants. -/
private theorem taylorSeries_sigmaInvariantsSeries (g₂ g₃ : ℂ) :
    TauCeti.taylorSeries (fun z : ℂ => sigmaInvariantsSeries (z, g₂, g₃)) 0 =
      PowerSeries.X * expandedEvaluation g₂ g₃ sigmaDoubleSeries := by
  apply PowerSeries.ext
  intro d
  rw [coeff_taylorAtZero (analytic_sigmaInvariantsSeries_slice g₂ g₃ 0 trivial)]
  simp only [sigmaInvariantsSeries]
  rw [Complex.iteratedDeriv_tsum_of_locally_dominated
    (f := fun p z => sigmaSeriesTerm p (z, g₂, g₃)) isOpen_univ
    (fun p => ((differentiable_sigmaSeriesTerm p).comp
      (by fun_prop : Differentiable ℂ (fun z : ℂ => (z, g₂, g₃)))).differentiableOn)
    (fun z _ => invSlice_localDominance g₂ g₃ z) d trivial, ← tsum_div_const]
  simp_rw [iteratedDeriv_sigmaSeriesTerm_at_zero]
  by_cases hd : ∃ k : ℕ, d = 2 * k + 1
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_succ_X_mul, coeff_expandedEvaluation_even, evaluateInvariants_sigmaDoubleSeries,
      tsum_eq_sum (s := weightIndices k)]
    · apply sum_congr rfl
      rintro ⟨m, n⟩ h
      rw [mem_weightIndices.mp h, ite_eq_left rfl]
    · rintro ⟨m, n⟩ h
      rw [ite_eq_right]
      intro he
      apply h
      change 2 * k + 1 = 2 * weight m n + 1 at he
      exact mem_weightIndices.mpr (by omega)
  · have hnot (p : ℕ × ℕ) : d ≠ 2 * weight p.1 p.2 + 1 := fun h =>
      hd ⟨weight p.1 p.2, h⟩
    simp_rw [ite_eq_right (hnot _)]
    rw [tsum_zero]
    cases d with
    | zero => rw [coeff_zero_X_mul]
    | succ d =>
      rw [coeff_succ_X_mul, coeff_expandedEvaluation, ite_eq_right]
      rintro ⟨k, rfl⟩
      exact hd ⟨k, rfl⟩

/-- Equal Taylor series determine equal analytic germs at zero. -/
private theorem eventuallyEq_of_taylorSeries {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : TauCeti.taylorSeries f 0 = TauCeti.taylorSeries g 0) :
    f =ᶠ[𝓝 0] g := by
  have hc (n : ℕ) :
      iteratedDeriv n f 0 / (n.factorial : ℂ) = iteratedDeriv n g 0 / (n.factorial : ℂ) := by
    rw [← coeff_taylorAtZero hf, ← coeff_taylorAtZero hg, h]
  have hF := hf.hasFPowerSeriesAt
  have he := congrArg (FormalMultilinearSeries.ofScalars ℂ) (funext hc)
  rw [he] at hF
  have hzero := hF.sub hg.hasFPowerSeriesAt
  rw [sub_self] at hzero
  filter_upwards [hzero.eventually_eq_zero] with z hz
  exact sub_eq_zero.mp hz

/-- The entire invariant series agrees with lattice sigma. -/
theorem sigmaInvariantsSeries_eq (L : PeriodPair) (z : ℂ) :
    sigmaInvariantsSeries (z, L.g₂, L.g₃) = weierstrassSigma L z := by
  have hF := analytic_sigmaInvariantsSeries_slice L.g₂ L.g₃
  have hL := analytic_weierstrassSigma L
  have hT := (taylorSeries_sigmaInvariantsSeries L.g₂ L.g₃).trans
    (taylorSeries_weierstrassSigma L).symm
  have he := eventuallyEq_of_taylorSeries (hF 0 trivial) (hL 0 trivial) hT
  exact congrFun (hF.eq_of_eventuallyEq hL he) z

/-- The double power series of DLMF 23.9.7 sums to the Weierstrass sigma function. -/
theorem hasSum_sigmaSeries (L : PeriodPair) (z : ℂ) :
    HasSum (fun p : ℕ × ℕ ↦ (sigmaCoeff p.1 p.2 : ℂ) * (10 * laurentCoeff L 2) ^ p.1 *
        (56 * laurentCoeff L 3) ^ p.2 * z ^ (4 * p.1 + 6 * p.2 + 1) /
          ((4 * p.1 + 6 * p.2 + 1).factorial : ℂ)) (weierstrassSigma L z) := by
  rw [← sigmaInvariantsSeries_eq L z]
  have h := (summable_norm_sigmaSeriesTerm (z, L.g₂, L.g₃)).of_norm.hasSum
  change HasSum _ (∑' p : ℕ × ℕ, sigmaSeriesTerm p (z, L.g₂, L.g₃))
  convert h using 1
  funext p
  simp only [sigmaSeriesTerm, normalizedDoubleCoeff, Rat.cast_div, Rat.cast_natCast, weight,
    laurentCoeff_two, laurentCoeff_three]
  rw [show 10 * (L.g₂ / 20) = L.g₂ / 2 by ring, show 56 * (L.g₃ / 28) = 2 * L.g₃ by ring,
    show 2 * (2 * p.1 + 3 * p.2) + 1 = 4 * p.1 + 6 * p.2 + 1 by omega]
  ring


end DLMF.Weierstrass.SigmaPowerSeries
