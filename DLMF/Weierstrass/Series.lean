/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.Weierstrass.Basic.ZetaProperties
public import DLMF.Weierstrass.Series.LogarithmicSigma
public import DLMF.Weierstrass.Series.Laurent
public import DLMF.Weierstrass.Series.SigmaCoefficients
import DLMF.Weierstrass.Series.SigmaIdentification
public import DLMF.JacobiElliptic.EisensteinSeries
import DLMF.Weierstrass.Relations.ThetaIdentities
import DLMF.Theta.Products.InfiniteProducts
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.JacobiElliptic.EisensteinCotSeries
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import DLMF.Theta.ZeroValues
import DLMF.Theta.SeriesAndZeros
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.Elementary.Basic.Trigonometric
import DLMF.Weierstrass.Basic.LatticesAndSigma

/-!
# Fourier series, series of cosecants, products and Laurent series of Weierstrass functions

Fourier series of `℘` and `ζ`, cosecant and cotangent series, product representations of `σ`
(DLMF §23.8), and the Laurent and power series of `℘`, `ζ` and `σ` with their coefficient
recursions (DLMF §23.9).

## Main definitions

* `laurentCoeff`: the Laurent coefficients `c_n` of DLMF 23.9.1.
* `sigmaCoeff`: the coefficients `a_{m,n}` of DLMF 23.9.8.

## Main results

* `weierstrassP_fourier`, `weierstrassZeta_fourier`: DLMF 23.8.1–23.8.2 under the corrected
  condition `|ℑ(z/ω₁)| < 2ℑτ`.
* `weierstrassP_csc_series`, `weierstrassZeta_cot_series`, `eta_one_csc_series`: DLMF
  23.8.3–23.8.5.
* `weierstrassSigma_prod`, `weierstrassSigma_sin_prod`: DLMF 23.8.6–23.8.7.
* `weierstrassP_laurent`, `weierstrassZeta_laurent`: DLMF 23.9.2–23.9.3.
* `laurentCoeff_two`, `laurentCoeff_three`, `laurentCoeff_recursion`: DLMF 23.9.4–23.9.5.
* `weierstrassP_halfPeriod_expansion`: DLMF 23.9.6.
* `weierstrassSigma_series`: DLMF 23.9.7.

## Implementation notes

Series are stated with `HasSum` (all of them converge absolutely). Sums from `n = 1` are
indexed by `n : ℕ` with the shift `n + 1`; the Eisenstein-bracketed cotangent series 23.8.4 is
stated as the absolutely convergent series of the bracketed pairs `n`, `-n`.

Source correction: the convergence condition of 23.8.1–23.8.2 is printed as
`ℑ(z/ω₁) < 2ℑ(ω₃/ω₁)`; the series diverge when `ℑ(z/ω₁) ≤ -2ℑ(ω₃/ω₁)` (the terms grow like
`e^{nπ(|ℑ(z/ω₁)| - 2ℑτ)}`; e.g. `ω₁ = 1.1 + 0.2i`, `ω₃ = 0.3 + 0.9i`,
`z/ω₁ = 0.3 - 2.5iℑτ` gives terms of size `10⁵, 10¹¹, 10²¹` at `n = 10, 20, 40`). The
condition used here is `|ℑ(z/ω₁)| < 2ℑ(ω₃/ω₁)`.

The coefficients `a_{m,n}` of 23.9.7 are defined by the recursion 23.9.8 (`sigmaCoeff`), by
well-founded recursion on the weight `2m + 3n`.
-/

public section

open Complex PeriodPair Asymptotics Filter Set
open scoped Real Topology

noncomputable section

namespace DLMF.Weierstrass

namespace HalfPeriods

variable (H : HalfPeriods)

/-! ### Fourier series (§23.8(i)) -/

/-- DLMF 23.8.2 (with the corrected condition `|ℑ(z/ω₁)| < 2ℑτ`), `z ∉ 𝕃`:
`ζ(z) - η₁z/ω₁ - (π/(2ω₁))cot(πz/(2ω₁)) = (2π/ω₁) ∑_{n≥1} q^{2n}/(1 - q^{2n}) sin(nπz/ω₁)`.
Corrected from the printed DLMF formula: the absolute value on `ℑ(z/ω₁)` is missing in the
printed condition, as in 23.8.1; without it the series diverges. -/
@[dlmf 23.8.E2]
theorem weierstrassZeta_fourier {z : ℂ} (hz : z ∉ H.lattice)
    (hzi : |(z / H.ω₁).im| < 2 * H.tau.im) :
    HasSum (fun n : ℕ ↦ 2 * π / H.ω₁ *
        (H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1))) *
          Complex.sin ((n + 1 : ℂ) * π * z / H.ω₁)))
      (H.weierstrassZeta z - H.eta 1 * z / H.ω₁ -
        π / (2 * H.ω₁) * Complex.cot (π * z / (2 * H.ω₁))) := by
  have hscale : (π * z / (2 * H.ω₁)).im = π / 2 * (z / H.ω₁).im := by
    rw [show π * z / (2 * H.ω₁) = (↑(π / 2) : ℂ) * (z / H.ω₁) by push_cast; ring]
    simp
  have hstrip : |(π * z / (2 * H.ω₁)).im| < π * H.tau.im := by
    rw [hscale, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    nlinarith [Real.pi_pos]
  have h := (DLMF.Theta.jacobiThetaOneTau_logDeriv H.tau_im_pos hstrip).2.mul_left
    (π / (2 * H.ω₁))
  convert h using 1
  · ext n
    simp only [HalfPeriods.nome]
    rw [show 2 * (n + 1 : ℂ) * (π * z / (2 * H.ω₁)) =
      (n + 1 : ℂ) * π * z / H.ω₁ by ring]
    ring
  · rw [H.weierstrassZeta_eq_jacobiThetaOneTau_logDeriv hz]
    ring



/-- Compact subsets of the convergence strip admit a common summable bound for the zeta Fourier
terms. -/
private lemma weierstrassZeta_fourier_bound (H : HalfPeriods) {K : Set ℂ} (hK : IsCompact K)
    (hstrip : ∀ w ∈ K, |(w / H.ω₁).im| < 2 * H.tau.im) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ w ∈ K,
      ‖2 * π / H.ω₁ * (H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1)))) *
        Complex.sin ((n + 1 : ℂ) * π * w / H.ω₁)‖ ≤ u n := by
  let f : ℂ → ℂ := fun w => π * w / (2 * H.ω₁)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨u, hu, hbound⟩ := (DLMF.Theta.jacobiTheta_logDeriv_series_uniform H.tau_im_pos
    (f '' K) (hK.image hf)).1 (by
      rintro _ ⟨w, hw, rfl⟩
      have hi : (f w).im = π / 2 * (w / H.ω₁).im := by
        dsimp only [f]
        rw [show π * w / (2 * H.ω₁) = (↑(π / 2) : ℂ) * (w / H.ω₁) by push_cast; ring]
        simp
      rw [hi, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
      nlinarith [hstrip w hw, Real.pi_pos])
  refine ⟨fun n => ‖2 * π / H.ω₁‖ * u n, hu.mul_left _, fun n w hw => ?_⟩
  have he : 2 * π / H.ω₁ * (H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1)))) *
      Complex.sin ((n + 1 : ℂ) * π * w / H.ω₁) =
      (2 * π / H.ω₁) * ((H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1)))) *
        Complex.sin (2 * (n + 1) * f w)) := by
    dsimp only [f]
    rw [show 2 * (n + 1 : ℂ) * (π * w / (2 * H.ω₁)) =
      (n + 1 : ℂ) * π * w / H.ω₁ by ring]
    ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound n (f w) ⟨w, hw, rfl⟩).1 (norm_nonneg _)

/-- A zero of the sine prefactor would lie at a real lattice point. -/
private lemma sin_fourierArgument_ne_zero (H : HalfPeriods) {z : ℂ} (hz : z ∉ H.lattice) :
    Complex.sin (π * z / (2 * H.ω₁)) ≠ 0 := by
  intro he
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp he
  apply hz
  apply H.mem_lattice_iff.mpr
  refine ⟨m, 0, ?_⟩
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at hm
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
  exact (div_eq_iff H.ω₁_ne_zero).mp hm

/-- DLMF 23.8.1 (with the corrected condition `|ℑ(z/ω₁)| < 2ℑτ`), `q = e^{iπω₃/ω₁}`, `z ∉ 𝕃`:
`℘(z) + η₁/ω₁ - (π²/(4ω₁²))csc²(πz/(2ω₁)) = -(2π²/ω₁²) ∑_{n≥1} nq^{2n}/(1 - q^{2n}) cos(nπz/ω₁)`.
Corrected from the printed DLMF formula: the printed condition lacks the absolute value on
`ℑ(z/ω₁)`; for `ℑ(z/ω₁) ≤ -2ℑτ` the series diverges (terms `10⁵, 10¹¹, 10²¹` at
`n = 10, 20, 40`). -/
@[dlmf 23.8.E1]
theorem weierstrassP_fourier {z : ℂ} (hz : z ∉ H.lattice) (hzi : |(z / H.ω₁).im| < 2 * H.tau.im) :
    HasSum (fun n : ℕ ↦ -(2 * π ^ 2 / H.ω₁ ^ 2) *
        ((n + 1 : ℂ) * H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1))) *
          Complex.cos ((n + 1 : ℂ) * π * z / H.ω₁)))
      (H.weierstrassP z + H.eta 1 / H.ω₁ -
        π ^ 2 / (4 * H.ω₁ ^ 2) * (1 / Complex.sin (π * z / (2 * H.ω₁)) ^ 2)) := by
  let T : ℕ → ℂ → ℂ := fun n w => 2 * π / H.ω₁ *
    (H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1)))) *
      Complex.sin ((n + 1 : ℂ) * π * w / H.ω₁)
  let S : Set ℂ := {w | w ∉ H.lattice ∧ |(w / H.ω₁).im| < 2 * H.tau.im}
  have hS : IsOpen S := by
    have hL : IsOpen {w : ℂ | w ∉ H.lattice} := H.periodPair.isClosed_lattice.isOpen_compl
    exact hL.inter (isOpen_lt (show Continuous (fun w : ℂ => |(w / H.ω₁).im|) by
      fun_prop) continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS z ⟨hz, hzi⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hK (w : ℂ) (hw : w ∈ Metric.closedBall z (ε / 2)) : w ∈ S := by
    have hw' : dist w z ≤ ε / 2 := hw
    exact hball (hw'.trans_lt (by linarith : ε / 2 < ε))
  obtain ⟨u, hu, hbound⟩ := weierstrassZeta_fourier_bound H (isCompact_closedBall z (ε / 2))
    (fun w hw => (hK w hw).2)
  have hdiff (n : ℕ) : Differentiable ℂ (T n) := by dsimp only [T]; fun_prop
  have hD := Complex.hasSum_deriv_of_summable_norm (F := T) (U := Metric.ball z (ε / 2))
    hu (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball
    (fun n w hw => hbound n w (Metric.ball_subset_closedBall hw)) (Metric.mem_ball_self hε2)
  have heq : (fun w => ∑' n : ℕ, T n w) =ᶠ[𝓝 z]
      fun w => H.weierstrassZeta w - H.eta 1 * w / H.ω₁ -
        π / (2 * H.ω₁) * Complex.cot (π * w / (2 * H.ω₁)) := by
    filter_upwards [Metric.ball_mem_nhds z hε2] with w hw
    simpa only [T, mul_assoc] using (weierstrassZeta_fourier H
      (hK w (Metric.ball_subset_closedBall hw)).1
          (hK w (Metric.ball_subset_closedBall hw)).2).tsum_eq
  have hsin := sin_fourierArgument_ne_zero H hz
  have hlin := ((hasDerivAt_id z).const_mul (π : ℂ)).div_const (2 * H.ω₁)
  have hcot := ((DLMF.Elementary.hasDerivAt_cot hsin).comp z hlin).const_mul
    (π / (2 * H.ω₁))
  have hder := ((hasDerivAt_weierstrassZeta H.periodPair hz).sub
    (((hasDerivAt_id z).const_mul (H.eta 1)).div_const H.ω₁)).sub hcot
  change HasDerivAt (fun w : ℂ => H.weierstrassZeta w - H.eta 1 * w / H.ω₁ -
      π / (2 * H.ω₁) * Complex.cot (π * w / (2 * H.ω₁))) _ z at hder
  have htarget := heq.deriv_eq
  rw [hder.deriv] at htarget
  rw [htarget] at hD
  have hterm (n : ℕ) : deriv (T n) z =
      (2 * π / H.ω₁ * (H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1))))) *
        (Complex.cos ((n + 1 : ℂ) * π * z / H.ω₁) * ((n + 1 : ℂ) * π / H.ω₁)) := by
    have ht := (((hasDerivAt_id z).const_mul ((n + 1 : ℂ) * π)).div_const H.ω₁).csin
    have ht' := ht.const_mul
      (2 * π / H.ω₁ * (H.nome ^ (2 * (n + 1)) / (1 - H.nome ^ (2 * (n + 1)))))
    simpa only [T, id_eq, mul_one] using! ht'.deriv
  have h := hD.neg
  convert h using 1
  · ext n
    rw [hterm]
    ring
  · simp only [HalfPeriods.weierstrassP, DLMF.Elementary.csc] at *
    ring


/-! ### Series of cosecants and cotangents (§23.8(ii)) -/

open DLMF.JacobiElliptic in
/-- `2ω₁t ∈ 𝕃` iff `t = m + nτ`. -/
private lemma two_mul_ω₁_mul_mem_lattice_iff (t : ℂ) :
    2 * H.ω₁ * t ∈ H.lattice ↔ t ∈ eisensteinSinLattice H.tau := by
  have hω := H.ω₁_ne_zero
  rw [PeriodPair.mem_lattice]
  simp only [periodPair_ω₁, periodPair_ω₂, eisensteinSinLattice, Set.mem_ofPred_eq, tau]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by field_simp; linear_combination -h / 2⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [h]; field_simp⟩

open DLMF.JacobiElliptic in
/-- Off the lattice, `2ω₁ζ(2ω₁t) - 4ω₁η₁t` is the cotangent series `∑ₙ π cot(π(t - nτ))`
(regularized), by the Liouville argument. -/
private lemma weierstrassZeta_eq_eisensteinCotSeries {t : ℂ}
    (ht : t ∉ eisensteinSinLattice H.tau) :
    2 * H.ω₁ * H.weierstrassZeta (2 * H.ω₁ * t) - 4 * H.ω₁ * H.eta 1 * t =
      eisensteinCotSeries 1 H.tau t := by
  have hω := H.ω₁_ne_zero
  have hω2 : 2 * H.ω₁ ≠ 0 := mul_ne_zero two_ne_zero hω
  have hτ := H.tau_im_pos
  set f : ℂ → ℂ := fun t => 2 * H.ω₁ * H.weierstrassZeta (2 * H.ω₁ * t) - 4 * H.ω₁ * H.eta 1 * t
    with hfdef
  have hlin : ∀ t, AnalyticAt ℂ (fun t : ℂ => 2 * H.ω₁ * t) t := fun t => by fun_prop
  have key := eq_eisensteinCotSeries_of_quasiPeriodic_off_lattice (ε := 1) (Or.inl rfl) hτ
    (f := f)
    (fun t => by
      refine ((MeromorphicAt.const _ _).mul ?_).sub (by fun_prop : AnalyticAt ℂ
        (fun t : ℂ => 4 * H.ω₁ * H.eta 1 * t) t).meromorphicAt
      exact (meromorphic_weierstrassZeta H.periodPair _).comp_analyticAt (hlin t))
    (fun t ht => by
      have ht' : 2 * H.ω₁ * t ∉ H.lattice := fun h => ht ((H.two_mul_ω₁_mul_mem_lattice_iff t).mp h)
      have := H.weierstrassZeta_add_two_mul_halfPeriod ht' (j := 1) (by simp)
      simp only [hfdef, show 2 * H.ω₁ * (t + 1) = 2 * H.ω₁ * t + 2 * H.halfPeriod 1 by simp; ring,
        this]
      ring)
    (fun t ht => by
      have ht' : 2 * H.ω₁ * t ∉ H.lattice := fun h => ht ((H.two_mul_ω₁_mul_mem_lattice_iff t).mp h)
      have := H.weierstrassZeta_add_two_mul_halfPeriod ht' (j := 3) (by simp)
      have hL := H.legendre_relation.2.2
      simp only [hfdef, show 2 * H.ω₁ * (t + H.tau) = 2 * H.ω₁ * t + 2 * H.halfPeriod 3 by
        simp [tau]; field_simp, this]
      have : H.ω₁ * H.tau = H.ω₃ := by simp [tau]; field_simp
      simp only [halfPeriod_three] at *
      linear_combination -4 * hL - 4 * H.eta 1 * this)
    (fun t _ => by
      simp only [hfdef, show 2 * H.ω₁ * -t = -(2 * H.ω₁ * t) by ring]
      rw [HalfPeriods.weierstrassZeta, DLMF.Weierstrass.weierstrassZeta_neg]; ring)
    (fun t ht => by
      have ht' : 2 * H.ω₁ * t ∉ H.lattice := fun h => ht ((H.two_mul_ω₁_mul_mem_lattice_iff t).mp h)
      exact (analyticAt_const.mul ((analyticOnNhd_weierstrassZeta H.periodPair _ ht').comp
        (hlin t))).sub (by fun_prop))
    (by
      obtain ⟨B, hB, hevB⟩ := exists_analyticAt_pi_mul_cot_sub_one_div
      have hA := analyticAt_weierstrassZeta_sub H.periodPair (w := 0) (zero_mem _)
      refine ⟨fun t => 2 * H.ω₁ * (H.weierstrassZeta (2 * H.ω₁ * t) - 1 / (2 * H.ω₁ * t - 0)) -
        4 * H.ω₁ * H.eta 1 * t - B t, ?_, ?_⟩
      · exact ((analyticAt_const.mul (hA.comp_of_eq (hlin 0) (by simp))).sub
          (by fun_prop)).sub hB
      · filter_upwards [hevB, self_mem_nhdsWithin] with t h1 h2
        have h2' : t ≠ 0 := h2
        simp only [hfdef]
        rw [← h1]
        field_simp
        ring)
  exact key t ht

/-- DLMF 23.8.3: `℘(z) = -η₁/ω₁ + (π²/(4ω₁²)) ∑_{n ∈ ℤ} csc²(π(z + 2nω₃)/(2ω₁))`, `z ∉ 𝕃`. -/
@[dlmf 23.8.E3]
theorem weierstrassP_csc_series {z : ℂ} (hz : z ∉ H.lattice) :
    HasSum (fun n : ℤ ↦ π ^ 2 / (4 * H.ω₁ ^ 2) *
        (1 / Complex.sin (π * (z + 2 * n * H.ω₃) / (2 * H.ω₁)) ^ 2))
      (H.weierstrassP z + H.eta 1 / H.ω₁) := by
  have hω := H.ω₁_ne_zero
  have hτ := H.tau_im_pos
  obtain ⟨t, rfl⟩ : ∃ t, z = 2 * H.ω₁ * t := ⟨z / (2 * H.ω₁), by field_simp⟩
  have ht : t ∉ DLMF.JacobiElliptic.eisensteinSinLattice H.tau := fun h =>
    hz ((H.two_mul_ω₁_mul_mem_lattice_iff t).mpr h)
  have hopen : IsOpen {s : ℂ | 2 * H.ω₁ * s ∉ H.lattice} :=
    (H.periodPair.isClosed_lattice.isOpen_compl).preimage (by fun_prop)
  have hev : (fun s => 2 * H.ω₁ * H.weierstrassZeta (2 * H.ω₁ * s) - 4 * H.ω₁ * H.eta 1 * s) =ᶠ[𝓝 t]
      DLMF.JacobiElliptic.eisensteinCotSeries 1 H.tau := by
    filter_upwards [hopen.mem_nhds hz] with s hs
    exact H.weierstrassZeta_eq_eisensteinCotSeries fun h =>
      hs ((H.two_mul_ω₁_mul_mem_lattice_iff s).mpr h)
  have hd : HasDerivAt (fun s => 2 * H.ω₁ * H.weierstrassZeta (2 * H.ω₁ * s) -
      4 * H.ω₁ * H.eta 1 * s) (2 * H.ω₁ * (-H.weierstrassP (2 * H.ω₁ * t) * (2 * H.ω₁)) -
        4 * H.ω₁ * H.eta 1) t := by
    have h1 := (hasDerivAt_weierstrassZeta H.periodPair hz).comp t
      ((hasDerivAt_id t).const_mul (2 * H.ω₁))
    simp only [mul_one] at h1
    exact (h1.const_mul (2 * H.ω₁)).sub (by
      simpa using (hasDerivAt_id t).const_mul (4 * H.ω₁ * H.eta 1))
  have h := DLMF.JacobiElliptic.hasSum_pi_sq_div_sin_sq (ε := 1) (Or.inl rfl) hτ ht
  rw [← hev.deriv_eq, hd.deriv] at h
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  convert h.div_const (4 * H.ω₁ ^ 2) using 1
  · funext n
    simp only [Function.comp_apply, Equiv.neg_apply, one_zpow, one_mul]
    rw [show π * (2 * H.ω₁ * t + 2 * n * H.ω₃) / (2 * H.ω₁) =
        π * (t - ((-n : ℤ) : ℂ) * H.tau) by push_cast; simp only [tau]; field_simp; ring]
    field_simp
  · field_simp
    ring

open DLMF.JacobiElliptic in
/-- DLMF 23.8.4: `ζ(z) = η₁z/ω₁ + (π/(2ω₁)) ∑_{n ∈ ℤ} cot(π(z + 2nω₃)/(2ω₁))` with the terms
`n` and `-n` bracketed (Eisenstein summation), `z ∉ 𝕃`. -/
@[dlmf 23.8.E4]
theorem weierstrassZeta_cot_series {z : ℂ} (hz : z ∉ H.lattice) :
    HasSum (fun n : ℕ ↦ π / (2 * H.ω₁) *
        (Complex.cot (π * (z + 2 * (n + 1) * H.ω₃) / (2 * H.ω₁)) +
          Complex.cot (π * (z - 2 * (n + 1) * H.ω₃) / (2 * H.ω₁))))
      (H.weierstrassZeta z - H.eta 1 * z / H.ω₁ -
        π / (2 * H.ω₁) * Complex.cot (π * z / (2 * H.ω₁))) := by
  have hω := H.ω₁_ne_zero
  have hτ := H.tau_im_pos
  obtain ⟨t, rfl⟩ : ∃ t, z = 2 * H.ω₁ * t := ⟨z / (2 * H.ω₁), by field_simp⟩
  have ht : t ∉ eisensteinSinLattice H.tau := fun h =>
    hz ((H.two_mul_ω₁_mul_mem_lattice_iff t).mpr h)
  have hft := H.weierstrassZeta_eq_eisensteinCotSeries ht
  have hN := hasSum_nat_add_neg_succ_of_hasSum
    (summable_eisensteinCotTerm (ε := 1) (Or.inl rfl) hτ t).hasSum
  rw [show (∑' n : ℤ, eisensteinCotTerm 1 H.tau n t) = eisensteinCotSeries 1 H.tau t from rfl,
    ← hft] at hN
  have hτω : H.ω₁ * H.tau = H.ω₃ := by simp [tau]; field_simp
  convert hN.div_const (2 * H.ω₁) using 1
  · funext n
    have hs1 : Int.sign ((n : ℤ) + 1) = 1 := Int.sign_eq_one_of_pos (by omega)
    have hs2 : Int.sign (-((n : ℤ) + 1)) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    simp only [eisensteinCotTerm, one_zpow, one_mul, hs1, hs2]
    rw [show π * (2 * H.ω₁ * t + 2 * (n + 1) * H.ω₃) / (2 * H.ω₁) =
        π * (t - ((-((n : ℤ) + 1) : ℤ) : ℂ) * H.tau) by
          push_cast; rw [← hτω]; field_simp; ring,
      show π * (2 * H.ω₁ * t - 2 * (n + 1) * H.ω₃) / (2 * H.ω₁) =
        π * (t - (((n : ℤ) + 1 : ℤ) : ℂ) * H.tau) by
          push_cast; rw [← hτω]; field_simp]
    push_cast
    field_simp
    ring
  · simp only [eisensteinCotTerm, zpow_zero, one_mul, Int.cast_zero, zero_mul, sub_zero,
      Int.sign_zero, mul_zero]
    rw [show π * (2 * H.ω₁ * t) / (2 * H.ω₁) = π * t by field_simp]
    field_simp
    ring

/-- The reciprocal sine square in exponential coordinates, away from its poles. -/
private lemma inv_sin_sq_eq_exp {v : ℂ} (hv : 1 - cexp (2 * I * v) ≠ 0) :
    1 / sin v ^ 2 = -4 * cexp (2 * I * v) / (1 - cexp (2 * I * v)) ^ 2 := by
  let x := cexp (2 * I * v)
  have hx0 : x ≠ 0 := exp_ne_zero _
  have hc := DLMF.Theta.exp_two_I_mul_add_inv v
  change x + x⁻¹ = 2 * cos (2 * v) at hc
  have hs := cos_sub_cos (2 * v) 0
  rw [show (2 * v + 0) / 2 = v by ring, show (2 * v - 0) / 2 = v by ring, cos_zero] at hs
  have h2 : (1 - x) ^ 2 = -4 * x * sin v ^ 2 := by
    have hxx := mul_inv_cancel₀ hx0
    linear_combination x * hc - hxx + 2 * x * hs
  have hsn : sin v ^ 2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at h2
    exact hv ((pow_eq_zero_iff two_ne_zero).mp h2)
  apply (div_eq_div_iff hsn (pow_ne_zero 2 hv)).2
  simpa only [one_mul] using h2

/-- DLMF 23.8.5: `η₁ = (π²/(2ω₁)) (1/6 + ∑_{n≥1} csc²(nπω₃/ω₁))`. -/
@[dlmf 23.8.E5]
theorem eta_one_csc_series :
    HasSum (fun n : ℕ ↦ π ^ 2 / (2 * H.ω₁) *
        (1 / Complex.sin ((n + 1 : ℂ) * π * H.ω₃ / H.ω₁) ^ 2))
      (H.eta 1 - π ^ 2 / (2 * H.ω₁) * (1 / 6)) := by
  have h := (DLMF.Theta.jacobiThetaOne_third_deriv_ratio H.tau_im_pos).mul_left
    (-(π ^ 2 / (12 * H.ω₁)))
  convert h using 1
  · ext n
    have he : cexp (2 * I * ((n + 1 : ℂ) * π * H.ω₃ / H.ω₁)) =
        H.nome ^ (2 * (n + 1)) := by
      rw [HalfPeriods.nome, ← exp_nat_mul, HalfPeriods.tau]
      congr 1
      push_cast
      ring
    have hn : 1 - cexp (2 * I * ((n + 1 : ℂ) * π * H.ω₃ / H.ω₁)) ≠ 0 := by
      rw [he]
      exact DLMF.QSeries.one_sub_ne_zero_of_norm_lt_one
        (DLMF.Theta.norm_nome_pow_lt_one H.tau_im_pos (by omega))
    rw [inv_sin_sq_eq_exp hn, he]
    simp only [HalfPeriods.nome]
    ring
  · rw [H.eta_one_eq_theta, thetaOneTripleDerivNull]
    ring


/-! ### Infinite products (§23.8(iii)) -/

/-- DLMF 23.8.7: `σ(z) = (2ω₁/π) exp(η₁z²/(2ω₁)) sin(πz/(2ω₁))
∏_{n≥1} sin(π(2nω₃ + z)/(2ω₁)) sin(π(2nω₃ - z)/(2ω₁))/sin²(πnω₃/ω₁)`, `z ∈ ℂ`. -/
@[dlmf 23.8.E7]
theorem weierstrassSigma_sin_prod (z : ℂ) :
    Multipliable (fun n : ℕ ↦ Complex.sin (π * (2 * (n + 1) * H.ω₃ + z) / (2 * H.ω₁)) *
        Complex.sin (π * (2 * (n + 1) * H.ω₃ - z) / (2 * H.ω₁)) /
          Complex.sin (π * (n + 1) * H.ω₃ / H.ω₁) ^ 2) ∧
    H.weierstrassSigma z = 2 * H.ω₁ / π * cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) *
      Complex.sin (π * z / (2 * H.ω₁)) *
      ∏' n : ℕ, Complex.sin (π * (2 * (n + 1) * H.ω₃ + z) / (2 * H.ω₁)) *
        Complex.sin (π * (2 * (n + 1) * H.ω₃ - z) / (2 * H.ω₁)) /
          Complex.sin (π * (n + 1) * H.ω₃ / H.ω₁) ^ 2 := by
  obtain ⟨hm, he⟩ := DLMF.Theta.jacobiThetaOneTau_hasProd_sin
    (π * z / (2 * H.ω₁)) H.tau_im_pos
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hterm (n : ℕ) :
      Complex.sin ((n + 1 : ℂ) * π * H.tau + π * z / (2 * H.ω₁)) *
        Complex.sin ((n + 1 : ℂ) * π * H.tau - π * z / (2 * H.ω₁)) /
          Complex.sin ((n + 1 : ℂ) * π * H.tau) ^ 2 =
      Complex.sin (π * (2 * (n + 1) * H.ω₃ + z) / (2 * H.ω₁)) *
        Complex.sin (π * (2 * (n + 1) * H.ω₃ - z) / (2 * H.ω₁)) /
          Complex.sin (π * (n + 1) * H.ω₃ / H.ω₁) ^ 2 := by
    rw [HalfPeriods.tau]
    congr 2 <;> field_simp
  refine ⟨hm.congr hterm, ?_⟩
  rw [H.weierstrassSigma_eq_theta, he, tprod_congr hterm]
  field_simp
  congr 1
  apply tprod_congr
  intro n
  congr 2 <;> ring_nf


/-- DLMF 23.8.6: `σ(z) = (2ω₁/π) exp(η₁z²/(2ω₁)) sin(πz/(2ω₁))
∏_{n≥1} (1 - 2q^{2n}cos(πz/ω₁) + q^{4n})/(1 - q^{2n})²`, `z ∈ ℂ`.
Convergence and the product identity are stated separately so zeros of the sine prefactor
are retained. Dividing by that prefactor would incorrectly assert product value zero at `z=0`. -/
@[dlmf 23.8.E6]
theorem weierstrassSigma_prod (z : ℂ) :
    Multipliable (fun n : ℕ ↦ (1 - 2 * H.nome ^ (2 * (n + 1)) * Complex.cos (π * z / H.ω₁) +
        H.nome ^ (4 * (n + 1))) / (1 - H.nome ^ (2 * (n + 1))) ^ 2)
      ∧
    H.weierstrassSigma z = 2 * H.ω₁ / π * cexp (H.eta 1 * z ^ 2 / (2 * H.ω₁)) *
      Complex.sin (π * z / (2 * H.ω₁)) *
      ∏' n : ℕ, (1 - 2 * H.nome ^ (2 * (n + 1)) * Complex.cos (π * z / H.ω₁) +
        H.nome ^ (4 * (n + 1))) / (1 - H.nome ^ (2 * (n + 1))) ^ 2 := by
  obtain ⟨hm, he⟩ := H.weierstrassSigma_sin_prod z
  have hω := H.ω₁_ne_zero
  have hterm (n : ℕ) :
      Complex.sin (π * (2 * (n + 1) * H.ω₃ + z) / (2 * H.ω₁)) *
        Complex.sin (π * (2 * (n + 1) * H.ω₃ - z) / (2 * H.ω₁)) /
          Complex.sin (π * (n + 1) * H.ω₃ / H.ω₁) ^ 2 =
      (1 - 2 * H.nome ^ (2 * (n + 1)) * Complex.cos (π * z / H.ω₁) +
        H.nome ^ (4 * (n + 1))) / (1 - H.nome ^ (2 * (n + 1))) ^ 2 := by
    let a := π * (n + 1) * H.ω₃ / H.ω₁
    let w := π * z / (2 * H.ω₁)
    have hexp : cexp (2 * I * a) = H.nome ^ (2 * (n + 1)) := by
      rw [HalfPeriods.nome, ← Complex.exp_nat_mul]
      congr 1
      dsimp [a, HalfPeriods.tau]
      push_cast
      ring
    have hne : 1 - cexp (2 * I * a) ≠ 0 := by
      rw [hexp]
      exact DLMF.QSeries.one_sub_ne_zero_of_norm_lt_one
        (DLMF.Theta.norm_nome_pow_lt_one H.tau_im_pos (by omega))
    have h := DLMF.Theta.sin_add_mul_sin_sub_div_sin_sq a w hne
    have hp : a + w = π * (2 * (n + 1) * H.ω₃ + z) / (2 * H.ω₁) := by
      dsimp [a, w]
      field_simp
    have hn : a - w = π * (2 * (n + 1) * H.ω₃ - z) / (2 * H.ω₁) := by
      dsimp [a, w]
      field_simp
    have hw : 2 * w = π * z / H.ω₁ := by dsimp [w]; field_simp
    rw [hp, hn, hw, hexp] at h
    convert h using 1
    rw [← pow_mul]
    congr 3
    ring
  exact ⟨hm.congr hterm, he.trans (by rw [tprod_congr hterm])⟩


end HalfPeriods

namespace HalfPeriods

variable (H : HalfPeriods)

section HalfPeriodValues
open Topology Filter

attribute [local fun_prop] AnalyticAt.contDiffAt in
/-- The ODE recursion for the derivatives of `℘` at a point off the lattice. -/
private lemma iteratedDeriv_weierstrassP_add_two {x : ℂ} (hx : x ∉ H.lattice) (k : ℕ) :
    iteratedDeriv (k + 2) H.weierstrassP x =
      6 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i H.weierstrassP x *
        iteratedDeriv (k - i) H.weierstrassP x - if k = 0 then H.g₂ / 2 else 0 := by
  have hU : IsOpen (H.lattice : Set ℂ)ᶜ := H.periodPair.isClosed_lattice.isOpen_compl
  have hode : deriv (deriv H.weierstrassP) =ᶠ[𝓝 x]
      fun z => 6 * (H.weierstrassP * H.weierstrassP) z - H.g₂ / 2 := by
    filter_upwards [hU.mem_nhds hx] with z hz
    simp only [HalfPeriods.weierstrassP, PeriodPair.deriv_weierstrassP, Pi.mul_apply]
    rw [PeriodPair.deriv_derivWeierstrassP _ hz]; ring
  have hPa : AnalyticOnNhd ℂ H.weierstrassP (H.lattice : Set ℂ)ᶜ :=
    H.periodPair.analyticOnNhd_weierstrassP
  have ha : AnalyticAt ℂ H.weierstrassP x := hPa x hx
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hode.iteratedDeriv_eq,
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul _ (by fun_prop),
    iteratedDeriv_mul (by fun_prop) (by fun_prop), iteratedDeriv_const]

/-- DLMF 23.9.6: as `t → 0`, for `j = 1, 2, 3`,
`℘(ω_j + t) = e_j + (3e_j² - 5c₂)t² + (10c₂e_j + 21c₃)t⁴ + (7c₂e_j² + 21c₃e_j + 5c₂²)t⁶ + O(t⁸)`. -/
@[dlmf 23.9.E6]
theorem weierstrassP_halfPeriod_expansion {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    (fun t : ℂ ↦ H.weierstrassP (H.halfPeriod j + t) -
      (H.e j + (3 * H.e j ^ 2 - 5 * laurentCoeff H.periodPair 2) * t ^ 2 +
        (10 * laurentCoeff H.periodPair 2 * H.e j + 21 * laurentCoeff H.periodPair 3) * t ^ 4 +
        (7 * laurentCoeff H.periodPair 2 * H.e j ^ 2 +
          21 * laurentCoeff H.periodPair 3 * H.e j +
          5 * laurentCoeff H.periodPair 2 ^ 2) * t ^ 6)) =O[nhds 0] fun t ↦ t ^ 8 := by
  have hω := H.halfPeriod_notMem hj
  have ha : AnalyticAt ℂ H.weierstrassP (H.halfPeriod j) :=
    H.periodPair.analyticOnNhd_weierstrassP _ hω
  have hrec := H.iteratedDeriv_weierstrassP_add_two hω
  have p0 : iteratedDeriv 0 H.weierstrassP (H.halfPeriod j) = H.e j := by
    simp [HalfPeriods.e]
  have p1 : iteratedDeriv 1 H.weierstrassP (H.halfPeriod j) = 0 := by
    simp only [iteratedDeriv_one, PeriodPair.deriv_weierstrassP]
    exact H.derivWeierstrassP_halfPeriod hj
  have p2 : iteratedDeriv 2 H.weierstrassP (H.halfPeriod j) = 6 * H.e j ^ 2 - H.g₂ / 2 := by
    have := hrec 0; norm_num [Finset.sum_range_succ, p0] at this; rw [this]; ring
  have p3 : iteratedDeriv 3 H.weierstrassP (H.halfPeriod j) = 0 := by
    have := hrec 1; norm_num [Finset.sum_range_succ, p0, p1] at this; exact this
  have p4 : iteratedDeriv 4 H.weierstrassP (H.halfPeriod j) =
      12 * H.e j * (6 * H.e j ^ 2 - H.g₂ / 2) := by
    have := hrec 2; norm_num [Finset.sum_range_succ, p0, p1, p2] at this; rw [this]; ring
  have p5 : iteratedDeriv 5 H.weierstrassP (H.halfPeriod j) = 0 := by
    have := hrec 3; norm_num [Finset.sum_range_succ, p0, p1, p2, p3] at this; exact this
  have p6 : iteratedDeriv 6 H.weierstrassP (H.halfPeriod j) =
      144 * H.e j ^ 2 * (6 * H.e j ^ 2 - H.g₂ / 2) + 36 * (6 * H.e j ^ 2 - H.g₂ / 2) ^ 2 := by
    have := hrec 4
    norm_num [Finset.sum_range_succ, p0, p1, p2, p3, p4, Nat.choose] at this; rw [this]; ring
  have p7 : iteratedDeriv 7 H.weierstrassP (H.halfPeriod j) = 0 := by
    have := hrec 5; norm_num [Finset.sum_range_succ, p0, p1, p2, p3, p4, p5, p6] at this
    exact this
  have hbig := ha.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 8
  have hcub := H.e_root_cubic hj
  have c2 := laurentCoeff_two H.periodPair
  have c3 := laurentCoeff_three H.periodPair
  have hn : (fun y : ℂ => ‖y‖ ^ 8) =O[𝓝 0] fun t : ℂ => t ^ 8 :=
    IsBigO.of_bound 1 (Eventually.of_forall fun y => by simp [norm_pow])
  refine (hbig.trans hn).congr_left fun t => ?_
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, p0, p1, p2, p3, p4, p5, p6, p7]
  rw [c2, c3]
  norm_num [Nat.factorial]
  linear_combination (3 / 4 * t ^ 4 * (H.e j * t ^ 2 + 1)) * hcub

end HalfPeriodValues
end HalfPeriods

/-- DLMF 23.9.7: `σ(z) = ∑_{m,n≥0} a_{m,n} (10c₂)^m (56c₃)^n z^{4m+6n+1}/(4m+6n+1)!`, `z ∈ ℂ`. -/
@[dlmf 23.9.E7]
theorem weierstrassSigma_series (L : PeriodPair) (z : ℂ) :
    HasSum (fun p : ℕ × ℕ ↦ (sigmaCoeff p.1 p.2 : ℂ) * (10 * laurentCoeff L 2) ^ p.1 *
        (56 * laurentCoeff L 3) ^ p.2 * z ^ (4 * p.1 + 6 * p.2 + 1) /
          ((4 * p.1 + 6 * p.2 + 1).factorial : ℂ))
      (weierstrassSigma L z) :=
  SigmaPowerSeries.hasSum_sigmaSeries L z

end DLMF.Weierstrass
