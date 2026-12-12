/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMF.Airy.Basic.Scorer
public import DLMF.Airy.Basic.ModulusPhase
import DLMF.Airy.Scorer.Expansions
import DLMF.Airy.Scorer.Representations
import DLMF.Airy.Zeros.RealAndAi
import DLMF.Airy.ModulusPhase.PhaseExpansions
import DLMF.Airy.ModulusTools
import DLMFMathlib.Analysis.ODE.SturmCount
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Real zeros of the Scorer functions

The real restrictions of `Gi`, `Gi'` and `Hi` satisfy the inhomogeneous Airy
equation. Positivity, asymptotic signs and a decreasing energy prove the
existence, simplicity and interlacing of the real zeros described in DLMF §9.12.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Airy
/-! ### Real zeros of `Gi` and `Gi'`

The real restrictions satisfy `Gi'' = x Gi - 1/π`. Positivity on `[0, ∞)` follows from the
maximum principle (`ODE.sturmCount_neg_of_maxPrinciple`) and the asymptotics 9.12.25–26; on
the negative axis `Gi = Bi - Hi`, where `Hi(x) ≤ 1/(π|x|)` is dominated by the Airy modulus
`M(x)`, so `Gi` alternates in sign at the points where the Airy phase is a multiple of `π`.
-/

/-- `Gi` on the real axis. -/
@[expose]
def ScorerZeros.gi (x : ℝ) : ℝ := (scorerGi x).re
/-- `Gi'` on the real axis. -/
@[expose]
def ScorerZeros.gi' (x : ℝ) : ℝ := (scorerGiDeriv x).re

/-- The defining equation of `gi'`. -/
theorem ScorerZeros.gi'_def (x : ℝ) : ScorerZeros.gi' x = (scorerGiDeriv x).re := rfl

/-- `Hi` on the real axis, as a real Laplace integral. -/
@[expose]
def ScorerZeros.hi (x : ℝ) : ℝ := (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) + x * t)) / π

/-- `tᵐ e^{-t³/3 + xt}` is integrable on `(0, ∞)` for real `x`. -/
theorem ScorerZeros.integrable (m : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(t ^ 3 / 3) + x * t)) (Ioi 0) := by
  have := (integrableOn_pow_mul_exp_cubic m x).re
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  beta_reduce
  rw [RCLike.re_to_complex, show (-(t : ℂ) ^ 3 / 3 + (x : ℂ) * t) =
      ((-(t ^ 3 / 3) + x * t : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- `Hi(x)` is the real number `ScorerZeros.hi x` on the real axis. -/
theorem ScorerZeros.hi_eq (x : ℝ) : scorerHi x = (ScorerZeros.hi x : ℂ) := by
  rw [(scorerHi_exp_integral x).2]
  have h := integral_pow_mul_exp_cubic_ofReal 0 x
  simp only [pow_zero, one_mul] at h
  rw [h, ScorerZeros.hi]; push_cast; rfl

/-- On the real axis, `Hi'(x) = π⁻¹ ∫₀^∞ t e^{-t³/3 + xt} dt`, a real number. -/
theorem ScorerZeros.hiDeriv_eq (x : ℝ) : scorerHiDeriv x =
    (((∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(t ^ 3 / 3) + x * t)) / π : ℝ) : ℂ) := by
  rw [scorerHiDeriv_exp_integral]
  have h := integral_pow_mul_exp_cubic_ofReal 1 x
  simp only [pow_one] at h ⊢
  rw [h]; push_cast; rfl

/-- `Gi(x)` is the real number `ScorerZeros.gi x` on the real axis. -/
theorem ScorerZeros.gi_ofReal (x : ℝ) : scorerGi x = (ScorerZeros.gi x : ℂ) := by
  have h : scorerGi x = ((DLMF.Airy.Real.airyBi x - ScorerZeros.hi x : ℝ) : ℂ) := by
    rw [scorerGi, airyBi_ofReal_eq, ScorerZeros.hi_eq]; push_cast; ring
  rw [ScorerZeros.gi, h, ofReal_re]

/-- On the real axis, `Gi = Bi - Hi`. -/
theorem ScorerZeros.gi_eq (x : ℝ) : ScorerZeros.gi x = DLMF.Airy.Real.airyBi x -
    ScorerZeros.hi x := by
  rw [ScorerZeros.gi, scorerGi, sub_re, ScorerZeros.hi_eq, ofReal_re]; rfl

/-- `Gi'(x)` is the real number `ScorerZeros.gi' x` on the real axis. -/
theorem ScorerZeros.gi'_ofReal (x : ℝ) : scorerGiDeriv x = (ScorerZeros.gi' x : ℂ) := by
  have h : ∃ r : ℝ, scorerGiDeriv x = (r : ℂ) := by
    rw [scorerGiDeriv_eq, airyBiDeriv_ofReal_eq, ScorerZeros.hiDeriv_eq]
    exact ⟨DLMF.Airy.Real.airyBiDeriv x -
        (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(t ^ 3 / 3) + x * t)) / π,
      by push_cast; ring⟩
  obtain ⟨r, hr⟩ := h
  rw [ScorerZeros.gi', hr, ofReal_re]

/-- The real function `Gi` has derivative `Gi'`. -/
theorem ScorerZeros.hasDerivAt_gi (x : ℝ) : HasDerivAt ScorerZeros.gi (ScorerZeros.gi' x) x :=
  ((isInhomogeneousAirySolution_scorerGi x).1).real_of_complex

/-- The real function `Gi'` has derivative `x Gi(x) - 1/π` (the inhomogeneous Airy equation). -/
theorem ScorerZeros.hasDerivAt_gi' (x : ℝ) :
    HasDerivAt ScorerZeros.gi' (x * ScorerZeros.gi x - 1 / π) x := by
  have h : HasDerivAt ScorerZeros.gi' _ x :=
    ((isInhomogeneousAirySolution_scorerGi x).2).real_of_complex
  refine h.congr_deriv ?_
  rw [ScorerZeros.gi_ofReal]
  simp only [add_re, re_ofReal_mul, neg_re, div_ofReal_re, one_re]
  rw [ofReal_re]; ring

/-- The derivative of `x Gi(x) - 1/π` is `Gi(x) + x Gi'(x)`. -/
theorem ScorerZeros.hasDerivAt_gi'' (x : ℝ) :
    HasDerivAt (fun t => t * ScorerZeros.gi t - 1 / π)
        (ScorerZeros.gi x + x * ScorerZeros.gi' x) x := by
  have := ((hasDerivAt_id x).mul (ScorerZeros.hasDerivAt_gi x)).sub_const (1 / π)
  convert this using 1 <;> simp

/-- The real function `Gi` is continuous. -/
theorem ScorerZeros.continuous_gi : Continuous ScorerZeros.gi :=
  continuous_iff_continuousAt.mpr fun x => (ScorerZeros.hasDerivAt_gi x).continuousAt

/-- The real function `Gi'` is continuous. -/
theorem ScorerZeros.continuous_gi' : Continuous ScorerZeros.gi' :=
  continuous_iff_continuousAt.mpr fun x => (ScorerZeros.hasDerivAt_gi' x).continuousAt

/-- `Gi(0) > 0`. -/
theorem ScorerZeros.gi_zero_pos : 0 < ScorerZeros.gi 0 := by
  rw [ScorerZeros.gi, ofReal_zero, scorer_zero.2.1, div_ofNat_re]
  exact div_pos (DLMF.Airy.Real.airyBi_pos le_rfl) (by norm_num)

/-- `Gi'(0) > 0`. -/
theorem ScorerZeros.gi'_zero_pos : 0 < ScorerZeros.gi' 0 := by
  rw [ScorerZeros.gi', ofReal_zero, scorerDeriv_zero.2.1, div_ofNat_re]
  exact div_pos DLMF.Airy.Real.airyBiDeriv_zero_pos (by norm_num)

/-- Real form of a sector bound: `‖F x‖ ≤ C x^{-p}` eventually along the positive axis. -/
theorem ScorerZeros.real_bound {F : ℂ → ℂ} {p : ℂ}
    (h : IsBigO (comap (fun z : ℂ => z) (DLMF.Core.sector (π / 3 - π / 6))) F (fun z => z ^ p)) :
    ∃ C, ∀ᶠ x : ℝ in atTop, ‖F x‖ ≤ C * x ^ p.re := by
  rw [comap_id'] at h
  obtain ⟨C, hC⟩ := (h.comp_tendsto (IntegralRepresentation.tendsto_ofReal_sector (by
    linarith [Real.pi_pos]))).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with x hx hx0
  simpa [Function.comp, Complex.norm_cpow_eq_rpow_re_of_pos hx0] using hx

/-- `Gi(x) > 0` for all sufficiently large real `x`. -/
theorem ScorerZeros.gi_eventually_pos : ∀ᶠ x in atTop, 0 < ScorerZeros.gi x := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := ScorerZeros.real_bound (scorerGi_asymptotic (δ := π / 6)
    (by positivity) (by linarith) 1)
  filter_upwards [hC, eventually_gt_atTop (max 1 (C * π))] with x hx hxM
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hxM
  have hxC : C * π < x := (le_max_right _ _).trans_lt hxM
  have hx0 : 0 < x := by linarith
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one, mul_zero, zero_add, pow_one] at hx
  rw [ScorerZeros.gi_ofReal, show (1 : ℂ) / (π * (x : ℂ)) = ((1 / (π * x) : ℝ) : ℂ) by
      push_cast; ring,
    ← ofReal_sub, norm_real, Real.norm_eq_abs] at hx
  have hre : (-(3 + 1 : ℂ)).re = -4 := by norm_num
  rw [hre, Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    at hx
  have h1 := (abs_le.mp hx).1
  have hx4 : 0 < x ^ 4 := by positivity
  have key : C * (x ^ 4)⁻¹ < 1 / (π * x) := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hx4 (by positivity)]
    have : x ≤ x ^ 3 := le_self_pow₀ hx1.le (by norm_num)
    nlinarith
  linarith

/-- `Gi'(x) < 0` for all sufficiently large real `x`. -/
theorem ScorerZeros.gi'_eventually_neg : ∀ᶠ x in atTop, ScorerZeros.gi' x < 0 := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := ScorerZeros.real_bound (scorerGiDeriv_asymptotic (δ := π / 6)
    (by positivity) (by linarith) 1)
  filter_upwards [hC, eventually_gt_atTop (max 1 (C * π))] with x hx hxM
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hxM
  have hxC : C * π < x := (le_max_right _ _).trans_lt hxM
  have hx0 : 0 < x := by linarith
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one, mul_zero, zero_add, Nat.factorial_one] at hx
  rw [ScorerZeros.gi'_ofReal, show (-1 : ℂ) / (π * (x : ℂ) ^ 2) = ((-1 / (π * x ^ 2) : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hx
  have hre : (-(3 + 2 : ℂ)).re = -5 := by norm_num
  rw [hre, Real.rpow_neg hx0.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    at hx
  have h1 := (abs_le.mp hx).2
  have hx5 : 0 < x ^ 5 := by positivity
  have key : C * (x ^ 5)⁻¹ < 1 / (π * x ^ 2) := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hx5 (by positivity)]
    have : x ≤ x ^ 3 := le_self_pow₀ hx1.le (by norm_num)
    nlinarith [pow_pos hx0 2]
  have : -1 / (π * x ^ 2) = -(1 / (π * x ^ 2)) := by ring
  linarith

/-- `Gi(x) > 0` for `x ≥ 0`. -/
theorem ScorerZeros.gi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ScorerZeros.gi x := by
  obtain ⟨X, hX, hXx⟩ := (ScorerZeros.gi_eventually_pos.and (eventually_gt_atTop x)).exists
  have hπ := Real.pi_pos
  have := ODE.sturmCount_neg_of_maxPrinciple (g := fun t => -ScorerZeros.gi t)
    (g' := fun t => -ScorerZeros.gi' t) (g'' := fun t => -(t * ScorerZeros.gi t - 1 / π))
        (a := 0) (b := X)
    ScorerZeros.continuous_gi.neg.continuousOn (fun t _ => (ScorerZeros.hasDerivAt_gi t).neg)
    (fun t _ => (ScorerZeros.hasDerivAt_gi' t).neg) (by simpa using ScorerZeros.gi_zero_pos)
    (by simpa using hX) (fun t ht h0 _ => by
      have : t * ScorerZeros.gi t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le (by linarith)
      have : 0 < 1 / π := by positivity
      linarith) x ⟨hx, hXx.le⟩
  linarith

/-- `Gi'` has at most one zero on `[0, ∞)`. -/
theorem ScorerZeros.gi'_zero_unique {y₁ y₂ : ℝ} (h₁ : 0 ≤ y₁) (hlt : y₁ < y₂)
    (e₁ : ScorerZeros.gi' y₁ = 0)
    (e₂ : ScorerZeros.gi' y₂ = 0) : False := by
  obtain ⟨X, hX, hXx⟩ := (ScorerZeros.gi'_eventually_neg.and (eventually_gt_atTop y₂)).exists
  have hle := ODE.sturmCount_nonpos_of_maxPrinciple (g := ScorerZeros.gi')
    (g' := fun t => t * ScorerZeros.gi t - 1 / π)
        (g'' := fun t => ScorerZeros.gi t + t * ScorerZeros.gi' t)
    (a := y₁) (b := X) ScorerZeros.continuous_gi'.continuousOn
    (fun t _ => ScorerZeros.hasDerivAt_gi' t) (fun t _ => ScorerZeros.hasDerivAt_gi'' t) e₁.le hX.le
    (fun t ht hpos _ => by
      have h0 : 0 < t := lt_of_le_of_lt h₁ ht.1
      have := ScorerZeros.gi_pos h0.le
      positivity)
  have hloc : IsLocalMax ScorerZeros.gi' y₂ := by
    filter_upwards [Icc_mem_nhds hlt hXx] with t ht
    rw [e₂]; exact hle t ht
  have hd0 := hloc.hasDerivAt_eq_zero (ScorerZeros.hasDerivAt_gi' y₂)
  refine ODE.sturmCount_not_isLocalMax (Eventually.of_forall fun t => ScorerZeros.hasDerivAt_gi' t)
    (ScorerZeros.hasDerivAt_gi'' y₂) hd0 ?_ hloc
  rw [e₂, mul_zero, add_zero]
  exact ScorerZeros.gi_pos (h₁.trans hlt.le)

/-- `0 < Hi(x) ≤ 1/(π|x|)` for `x < 0`. -/
theorem ScorerZeros.hi_le {x : ℝ} (hx : x < 0) : ScorerZeros.hi x ≤ 1 / (π * (-x)) := by
  have hπ := Real.pi_pos
  have hI : ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) + x * t) ≤ 1 / (-x) := by
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) + x * t)
        ≤ ∫ t in Ioi (0 : ℝ), Real.exp (x * t) := by
          refine setIntegral_mono_on (by simpa using ScorerZeros.integrable 0 x)
            (integrableOn_exp_mul_Ioi hx 0) measurableSet_Ioi fun t ht => ?_
          have ht : (0 : ℝ) < t := ht
          exact Real.exp_le_exp.mpr (by nlinarith [pow_pos ht 3])
      _ = 1 / (-x) := by rw [integral_exp_mul_Ioi hx 0]; simp; field_simp
  rw [ScorerZeros.hi, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right hI hπ.le

/-- The Airy modulus beats the Hi bound: `1/(π|x|) < M(x)` for `x ≤ -1`. -/
theorem ScorerZeros.modulus_gt {x : ℝ} (hx : x ≤ -1) : 1 / (π * (-x)) < airyModulus x := by
  have hπ := Real.pi_pos
  set s := -x with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨hb, -⟩ := ModulusPhase.modulus_bounds hs0
  rw [hs, neg_neg] at hb
  set r := s ^ (1 / 2 : ℝ)
  have hr2 : r ^ 2 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hr1 : 1 ≤ r := Real.one_le_rpow hs1 (by norm_num)
  have hrs : r ≤ s := by nlinarith
  have hM := airyModulus_pos x
  have h3 : (s ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
  have hb' : 27 / 32 ≤ π * r * airyModulus x ^ 2 := by linarith
  rw [div_lt_iff₀ (by positivity)]
  -- `(π s M)² ≥ π s · 27/32 > 1`
  have hsq : 1 < (airyModulus x * (π * s)) ^ 2 := by
    have : (airyModulus x * (π * s)) ^ 2 = (π * r * airyModulus x ^ 2) * (π * s * r) := by
      have e : s ^ 2 = s * r ^ 2 := by rw [hr2]; ring
      linear_combination (airyModulus x ^ 2 * π ^ 2) * e
    rw [this]
    have hsr : 1 ≤ s * r := one_le_mul_of_one_le_of_one_le hs1 hr1
    have h1 : 3 ≤ π * s * r := by nlinarith [Real.pi_gt_three]
    nlinarith
  nlinarith [sq_nonneg (airyModulus x * (π * s) - 1), mul_pos hM (mul_pos hπ hs0)]

/-- `Gi` takes both signs arbitrarily far to the left. -/
theorem ScorerZeros.gi_signs (M : ℝ) (σ : ℝ) (hσ : σ = 0 ∨ σ = π) :
    ∃ x < M, x ≤ -1 ∧ Real.cos (airyPhase x) = Real.cos σ := by
  have hπ := Real.pi_pos
  set A := min M (-1) - 1
  obtain ⟨m, hm⟩ := exists_nat_gt (airyPhase A / (2 * π))
  have hmA : airyPhase A < m * (2 * π) := by
    rwa [div_lt_iff₀ (by positivity)] at hm
  obtain ⟨y, hy, hyA⟩ := ((tendsto_airyPhase_atBot.eventually
    (eventually_ge_atTop (m * (2 * π) + π))).and (eventually_lt_atBot A)).exists
  have hσ0 : 0 ≤ σ ∧ σ ≤ π := by rcases hσ with rfl | rfl <;> constructor <;> linarith
  obtain ⟨x, hx, hxθ⟩ := intermediate_value_Icc' hyA.le continuous_airyPhase.continuousOn
    (show m * (2 * π) + σ ∈ Icc (airyPhase A) (airyPhase y) from
      ⟨by linarith, by linarith⟩)
  refine ⟨x, ?_, ?_, ?_⟩
  · have : A < M := by simp only [A]; linarith [min_le_left M (-1)]
    linarith [hx.2]
  · have : A ≤ -2 := by simp only [A]; linarith [min_le_right M (-1)]
    linarith [hx.2]
  · rw [hxθ, add_comm, Real.cos_add_nat_mul_two_pi]

/-- `Gi` takes both positive and negative values below every real `M`. -/
theorem ScorerZeros.gi_frequently (M : ℝ) :
    (∃ x < M, 0 < ScorerZeros.gi x) ∧ ∃ x < M, ScorerZeros.gi x < 0 := by
  have hπ := Real.pi_pos
  constructor
  · obtain ⟨x, hxM, hx1, hc⟩ := ScorerZeros.gi_signs M 0 (Or.inl rfl)
    refine ⟨x, hxM, ?_⟩
    rw [ScorerZeros.gi_eq, DLMF.Airy.Real.airyBi_eq_modulus_cos, hc, Real.cos_zero, mul_one]
    linarith [ScorerZeros.hi_le (show x < 0 by linarith), ScorerZeros.modulus_gt hx1]
  · obtain ⟨x, hxM, hx1, hc⟩ := ScorerZeros.gi_signs M π (Or.inr rfl)
    refine ⟨x, hxM, ?_⟩
    rw [ScorerZeros.gi_eq, DLMF.Airy.Real.airyBi_eq_modulus_cos, hc, Real.cos_pi, mul_neg_one]
    have : 0 < ScorerZeros.hi x := by
      rw [ScorerZeros.hi]
      exact div_pos (by simpa using integral_pow_mul_exp_cubic_pos 0 x) hπ
    linarith [airyModulus_pos x]

/-- The real function `Gi` has infinitely many negative zeros. -/
theorem ScorerZeros.gi_zeros_infinite : {x : ℝ | x < 0 ∧ ScorerZeros.gi x = 0}.Infinite :=
  ODE.sturmCount_infinite_zeros_atBot ScorerZeros.continuous_gi.continuousOn
    (fun M => (ScorerZeros.gi_frequently M).1) (fun M => (ScorerZeros.gi_frequently M).2)

/-- Gi has no nonnegative real zeros, DLMF §9.12(ix). -/
@[dlmf 9.12.ix]
theorem scorerGi_nonneg_ne_zero {x : ℝ} (hx : 0 ≤ x) :
    scorerGi x ≠ 0 := by
  rw [ScorerZeros.gi_ofReal, ofReal_ne_zero]
  exact (ScorerZeros.gi_pos hx).ne'

/-- Gi' has exactly one nonnegative real zero, DLMF §9.12(ix). -/
@[dlmf 9.12.ix]
theorem scorerGiDeriv_unique_nonneg_zero : ∃! x : ℝ, 0 ≤ x ∧ scorerGiDeriv x = 0 := by
  obtain ⟨X, hX, hX0⟩ := (ScorerZeros.gi'_eventually_neg.and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hX0.le ScorerZeros.continuous_gi'.continuousOn
    ⟨hX.le, ScorerZeros.gi'_zero_pos.le⟩
  refine ⟨x, ⟨hx.1, by rw [ScorerZeros.gi'_ofReal, hx0, ofReal_zero]⟩, fun y ⟨hy, hy0⟩ => ?_⟩
  rw [ScorerZeros.gi'_ofReal, ofReal_eq_zero] at hy0
  rcases lt_trichotomy y x with h | h | h
  · exact (ScorerZeros.gi'_zero_unique hy h hy0 hx0).elim
  · exact h
  · exact (ScorerZeros.gi'_zero_unique hx.1 h hx0 hy0).elim

/-- Infinitely many negative real zeros, DLMF §9.12(ix). -/
@[dlmf 9.12.ix]
theorem scorerGi_infinite_negative_zeros : Set.Infinite {x : ℝ | x < 0 ∧ scorerGi x = 0} := by
  convert ScorerZeros.gi_zeros_infinite using 3 with x
  rw [ScorerZeros.gi_ofReal, ofReal_eq_zero]

/-- Infinitely many negative real zeros, DLMF §9.12(ix). -/
@[dlmf 9.12.ix]
theorem scorerGiDeriv_infinite_negative_zeros :
    Set.Infinite {x : ℝ | x < 0 ∧ scorerGiDeriv x = 0} := by
  have h := ODE.sturmCount_infinite_deriv_zeros (s := Iio 0) ordConnected_Iio
    (fun x _ => ScorerZeros.hasDerivAt_gi x) ScorerZeros.gi_zeros_infinite
  convert h using 3 with x
  rw [ScorerZeros.gi'_ofReal, ofReal_eq_zero]; rfl

/-- Near a zero `x₀` of `f` with `f'(x₀) = d ≠ 0`, the sign of `f x` is that of `d (x - x₀)`. -/
private theorem ScorerZeros.eventually_sign {f : ℝ → ℝ} {d x₀ : ℝ} (hf : HasDerivAt f d x₀)
    (h0 : f x₀ = 0) (hd : d ≠ 0) : ∀ᶠ x in 𝓝[≠] x₀, 0 < f x * (d * (x - x₀)) := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ x in 𝓝[≠] x₀, 0 < slope f x₀ x * d :=
    (hsl.mul_const d).eventually (lt_mem_nhds (mul_self_pos.mpr hd))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hne
  have hx0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field, h0, sub_zero] at hx
  have e : f x * (d * (x - x₀)) = f x / (x - x₀) * d * (x - x₀) ^ 2 := by
    field_simp
  rw [e]
  exact mul_pos hx (by positivity)

/-- The energy `E = Gi'² - x Gi² + 2 Gi/π`, with `E' = -Gi²`. -/
private theorem ScorerZeros.hasDerivAt_energy (x : ℝ) :
    HasDerivAt (fun t => ScorerZeros.gi' t ^ 2 - t * ScorerZeros.gi t ^ 2 +
      2 * ScorerZeros.gi t / π) (-(ScorerZeros.gi x ^ 2)) x := by
  have h1 := (ScorerZeros.hasDerivAt_gi' x).pow 2
  have h2 := (hasDerivAt_id x).mul ((ScorerZeros.hasDerivAt_gi x).pow 2)
  have h3 := ((ScorerZeros.hasDerivAt_gi x).const_mul 2).div_const π
  refine ((h1.sub h2).add h3).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- The energy is antitone. -/
private theorem ScorerZeros.antitone_energy :
    Antitone (fun t => ScorerZeros.gi' t ^ 2 - t * ScorerZeros.gi t ^ 2 +
      2 * ScorerZeros.gi t / π) :=
  antitone_of_deriv_nonpos (fun x => (ScorerZeros.hasDerivAt_energy x).differentiableAt)
    fun x => by
      rw [(ScorerZeros.hasDerivAt_energy x).deriv]; nlinarith [sq_nonneg (ScorerZeros.gi x)]

/-- For `x < 0` with `Gi(x) < 0`, the energy is nonnegative. -/
private theorem ScorerZeros.energy_nonneg {x : ℝ} (hx : x < 0) (hg : ScorerZeros.gi x < 0) :
    0 ≤ ScorerZeros.gi' x ^ 2 - x * ScorerZeros.gi x ^ 2 + 2 * ScorerZeros.gi x / π := by
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hx.le ScorerZeros.continuous_gi.continuousOn
    ⟨hg, ScorerZeros.gi_zero_pos⟩
  have := ScorerZeros.antitone_energy hz.1.le
  simp only [hz0] at this
  norm_num at this
  nlinarith [sq_nonneg (ScorerZeros.gi' z)]

/-- At a critical point `c < 0` with `Gi(c) ≤ 0`: `Gi(c) < 0` and `c Gi(c) ≥ 2/π`. -/
private theorem ScorerZeros.critical_of_nonpos {c : ℝ} (hc : c < 0) (h1 : ScorerZeros.gi' c = 0)
    (h2 : ScorerZeros.gi c ≤ 0) : ScorerZeros.gi c < 0 ∧ 2 / π ≤ c * ScorerZeros.gi c := by
  have hπ := Real.pi_pos
  rcases h2.lt_or_eq with hlt | heq
  · refine ⟨hlt, ?_⟩
    have hE := ScorerZeros.energy_nonneg hc hlt
    rw [h1] at hE
    have : 0 ≤ ScorerZeros.gi c * (2 / π - c * ScorerZeros.gi c) := by
      have e : ScorerZeros.gi c * (2 / π - c * ScorerZeros.gi c) =
          0 ^ 2 - c * ScorerZeros.gi c ^ 2 + 2 * ScorerZeros.gi c / π := by ring
      rw [e]; exact hE
    nlinarith
  · exfalso
    -- `Gi'' (c) = -1/π`, so `Gi' < 0` just right of `c`
    have hd := ScorerZeros.hasDerivAt_gi' c
    rw [heq, mul_zero, zero_sub] at hd
    have hev := (ScorerZeros.eventually_sign hd h1 (by
      have := Real.pi_pos; exact neg_ne_zero.mpr (one_div_pos.mpr this).ne')).filter_mono
      (nhdsGT_le_nhdsNE c)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev.and
      (Ioo_mem_nhdsGT (show c < c / 2 by linarith)))
    have hu' : c < u := hu
    set x₁ := (c + u) / 2 with hx₁
    have hmem : ∀ x ∈ Ioc c x₁, ScorerZeros.gi' x < 0 ∧ x < 0 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hsub ⟨hx.1, by linarith [hx.2]⟩
      have hxc : 0 < x - c := sub_pos.mpr hx.1
      refine ⟨?_, by linarith [h2.2]⟩
      have : ScorerZeros.gi' x * ((x - c) / π) < 0 := by
        have e : ScorerZeros.gi' x * (-(1 / π) * (x - c)) =
            -(ScorerZeros.gi' x * ((x - c) / π)) := by ring
        rw [e] at h1; linarith
      by_contra hc'
      have : 0 ≤ ScorerZeros.gi' x * ((x - c) / π) :=
        mul_nonneg (not_lt.mp hc') (by positivity)
      linarith
    have hcx : c < x₁ := by rw [hx₁]; linarith
    have hanti : StrictAntiOn ScorerZeros.gi (Icc c x₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc c x₁)
        ScorerZeros.continuous_gi.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(ScorerZeros.hasDerivAt_gi x).deriv]
      exact (hmem x ⟨hx.1, hx.2.le⟩).1
    have hneg : ∀ x ∈ Ioc c x₁, ScorerZeros.gi x < 0 := fun x hx => by
      have := hanti ⟨le_rfl, hcx.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
      rwa [heq] at this
    have hEanti : StrictAntiOn (fun t => ScorerZeros.gi' t ^ 2 - t * ScorerZeros.gi t ^ 2 +
        2 * ScorerZeros.gi t / π) (Icc c x₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc c x₁)
        (fun x _ => (ScorerZeros.hasDerivAt_energy x).continuousAt.continuousWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(ScorerZeros.hasDerivAt_energy x).deriv]
      have := hneg x ⟨hx.1, hx.2.le⟩
      nlinarith
    have hlt := hEanti ⟨le_rfl, hcx.le⟩ ⟨hcx.le, le_rfl⟩ hcx
    simp only [h1, heq] at hlt
    have hE := ScorerZeros.energy_nonneg (hmem x₁ ⟨hcx, le_rfl⟩).2 (hneg x₁ ⟨hcx, le_rfl⟩)
    norm_num at hlt
    linarith

/-- A function whose derivative is positive at each of its zeros in `[p, q]` cannot vanish at
both `p < q`. -/
private theorem ScorerZeros.not_two_zeros {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {p q : ℝ} (hpq : p < q) (hp : f p = 0) (hq : f q = 0)
    (hpos : ∀ x ∈ Icc p q, f x = 0 → 0 < f' x) : False := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hdp := hpos p ⟨le_rfl, hpq.le⟩ hp
  obtain ⟨p', hp', hpq'⟩ := (((ScorerZeros.eventually_sign (hf p) hp hdp.ne').filter_mono
    (nhdsGT_le_nhdsNE p)).and (Ioo_mem_nhdsGT hpq)).exists
  have hfp' : 0 < f p' := by
    have : 0 < f' p * (p' - p) := mul_pos hdp (sub_pos.mpr hpq'.1)
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) this.le]
  set T : Set ℝ := Icc p' q ∩ {x | f x ≤ 0} with hT
  have hTc : IsClosed T := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hTn : T.Nonempty := ⟨q, ⟨hpq'.2.le, le_rfl⟩, by simp [hq]⟩
  have hTb : BddBelow T := ⟨p', fun x hx => hx.1.1⟩
  have hm := hTc.csInf_mem hTn hTb
  set m := sInf T
  have hpm : p' < m := lt_of_le_of_ne hm.1.1 (by
    rintro h; rw [← h] at hm; exact absurd (show f p' ≤ 0 from hm.2) (not_le.mpr hfp'))
  have hfm : f m = 0 := by
    by_contra hne
    have hlt : f m < 0 := lt_of_le_of_ne hm.2 hne
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hpm.le hcont.continuousOn ⟨hlt, hfp'⟩
    have : m ≤ z := csInf_le hTb ⟨⟨hz.1.le, hz.2.le.trans hm.1.2⟩, by simp [hz0]⟩
    linarith [hz.2]
  have hdm := hpos m ⟨(hpq'.1.trans hpm).le, hm.1.2⟩ hfm
  obtain ⟨x, hx, hxm⟩ := (((ScorerZeros.eventually_sign (hf m) hfm hdm.ne').filter_mono
    (nhdsLT_le_nhdsNE m)).and (Ioo_mem_nhdsLT hpm)).exists
  have hfx : f x ≤ 0 := by
    have : f' m * (x - m) < 0 := mul_neg_of_pos_of_neg hdm (sub_neg.mpr hxm.2)
    by_contra h
    nlinarith [mul_neg_of_pos_of_neg (not_le.mp h) this]
  have : m ≤ x := csInf_le hTb ⟨⟨hxm.1.le, hxm.2.le.trans hm.1.2⟩, hfx⟩
  linarith [hxm.2]

/-- A continuous function without zeros on `(a, b)` has constant sign there. -/
private theorem ScorerZeros.pos_of_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hne : ∀ x ∈ Ioo a b, f x ≠ 0) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hfx : 0 < f x) : 0 < f y := by
  by_contra h
  have hy0 : f y < 0 := lt_of_le_of_ne (not_lt.mp h) (hne y hy)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (a := y) (b := x) hf.continuousOn
    (show (0:ℝ) ∈ uIcc (f y) (f x) from Set.mem_uIcc.mpr (Or.inl ⟨hy0.le, hfx.le⟩))
  exact hne z ((ordConnected_Ioo).uIcc_subset hy hx hz) hz0

/-- Between consecutive negative zeros of `Gi` there is exactly one zero of `Gi'` (real form). -/
private theorem ScorerZeros.gi_interlace {a b : ℝ} (hab : a < b) (hb : b < 0)
    (ha0 : ScorerZeros.gi a = 0) (hb0 : ScorerZeros.gi b = 0)
    (hgap : ∀ x ∈ Ioo a b, ScorerZeros.gi x ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ ScorerZeros.gi' x = 0 := by
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab ScorerZeros.continuous_gi.continuousOn
    (ha0.trans hb0.symm) fun x _ => ScorerZeros.hasDerivAt_gi x
  refine ⟨c, ⟨hc, hc0⟩, fun d ⟨hd, hd0⟩ => ?_⟩
  by_contra hdc
  -- two distinct critical points `c₁ < c₂` in `(a, b)`
  obtain ⟨c₁, c₂, h₁, h₂, h12, e₁, e₂⟩ : ∃ c₁ c₂, c₁ ∈ Ioo a b ∧ c₂ ∈ Ioo a b ∧ c₁ < c₂ ∧
      ScorerZeros.gi' c₁ = 0 ∧ ScorerZeros.gi' c₂ = 0 := by
    rcases lt_or_gt_of_ne hdc with h | h
    · exact ⟨d, c, hd, hc, h, hd0, hc0⟩
    · exact ⟨c, d, hc, hd, h, hc0, hd0⟩
  have hsub : Icc c₁ c₂ ⊆ Ioo a b := fun x hx => ⟨h₁.1.trans_le hx.1, hx.2.trans_lt h₂.2⟩
  rcases lt_or_gt_of_ne (hgap c hc) with hneg | hpos
  · -- `Gi < 0` on `(a, b)`: zeros of `Gi'` are upcrossings
    have hneg' : ∀ x ∈ Ioo a b, ScorerZeros.gi x < 0 := fun x hx => by
      by_contra h
      have := ScorerZeros.pos_of_pos (f := fun t => -ScorerZeros.gi t)
        ScorerZeros.continuous_gi.neg (fun t ht => neg_ne_zero.mpr (hgap t ht)) hc hx
        (by linarith)
      exact h (by linarith)
    refine ScorerZeros.not_two_zeros ScorerZeros.hasDerivAt_gi' h12 e₁ e₂ fun x hx hx0 => ?_
    have hx' := hsub hx
    have := (ScorerZeros.critical_of_nonpos (hx'.2.trans hb) hx0 (hneg' x hx').le).2
    have := Real.pi_pos
    have : 1 / π < 2 / π := by gcongr; norm_num
    linarith
  · have hpos' : ∀ x ∈ Ioo a b, 0 < ScorerZeros.gi x := fun x hx =>
      ScorerZeros.pos_of_pos ScorerZeros.continuous_gi hgap hc hx hpos
    refine ScorerZeros.not_two_zeros (f := fun t => -ScorerZeros.gi' t)
      (fun x => (ScorerZeros.hasDerivAt_gi' x).neg) h12 (by simp [e₁]) (by simp [e₂])
      fun x hx _ => ?_
    have hx' := hsub hx
    have h1 : x * ScorerZeros.gi x < 0 := mul_neg_of_neg_of_pos (hx'.2.trans hb) (hpos' x hx')
    have := Real.pi_pos
    have : 0 < 1 / π := by positivity
    linarith

/-- Between consecutive negative zeros of `Gi'` there is exactly one zero of `Gi` (real form). -/
private theorem ScorerZeros.gi'_interlace {a b : ℝ} (hab : a < b) (hb : b < 0)
    (ha0 : ScorerZeros.gi' a = 0) (hb0 : ScorerZeros.gi' b = 0)
    (hgap : ∀ x ∈ Ioo a b, ScorerZeros.gi' x ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ ScorerZeros.gi x = 0 := by
  have ha : a < 0 := hab.trans hb
  have hπ := Real.pi_pos
  have hπ' : 0 < 1 / π := by positivity
  have h12 : 1 / π < 2 / π := by gcongr; norm_num
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  rcases lt_or_gt_of_ne (hgap m hm) with hneg | hpos
  · have hneg' : ∀ x ∈ Ioo a b, ScorerZeros.gi' x < 0 := fun x hx => by
      by_contra h
      have := ScorerZeros.pos_of_pos (f := fun t => -ScorerZeros.gi' t)
        ScorerZeros.continuous_gi'.neg (fun t ht => neg_ne_zero.mpr (hgap t ht)) hm hx
        (by linarith)
      exact h (by linarith)
    have hga : 0 < ScorerZeros.gi a := by
      by_contra h
      have hc := (ScorerZeros.critical_of_nonpos ha ha0 (not_lt.mp h)).2
      obtain ⟨x, hx, hxab⟩ := (((ScorerZeros.eventually_sign (ScorerZeros.hasDerivAt_gi' a) ha0
        (by linarith)).filter_mono (nhdsGT_le_nhdsNE a)).and (Ioo_mem_nhdsGT hab)).exists
      have := hneg' x hxab
      have : 0 < (a * ScorerZeros.gi a - 1 / π) * (x - a) := mul_pos (by linarith)
        (sub_pos.mpr hxab.1)
      nlinarith
    have hgb : ScorerZeros.gi b < 0 := by
      rcases lt_or_ge 0 (ScorerZeros.gi b) with h | h
      · exfalso
        have hd : b * ScorerZeros.gi b - 1 / π < 0 := by
          nlinarith [mul_neg_of_neg_of_pos hb h]
        obtain ⟨x, hx, hxab⟩ := (((ScorerZeros.eventually_sign (ScorerZeros.hasDerivAt_gi' b)
          hb0 hd.ne).filter_mono (nhdsLT_le_nhdsNE b)).and (Ioo_mem_nhdsLT hab)).exists
        have := hneg' x hxab
        have : 0 < (b * ScorerZeros.gi b - 1 / π) * (x - b) :=
          mul_pos_of_neg_of_neg hd (sub_neg.mpr hxab.2)
        nlinarith
      · exact (ScorerZeros.critical_of_nonpos hb hb0 h).1
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab.le ScorerZeros.continuous_gi.continuousOn
      ⟨hgb, hga⟩
    have hanti : StrictAntiOn ScorerZeros.gi (Icc a b) :=
      strictAntiOn_of_deriv_neg (convex_Icc a b) ScorerZeros.continuous_gi.continuousOn
        fun x hx => by
          rw [hint] at hx; rw [(ScorerZeros.hasDerivAt_gi x).deriv]; exact hneg' x hx
    exact ⟨z, ⟨hz, hz0⟩, fun y ⟨hy, hy0⟩ => hanti.injOn ⟨hy.1.le, hy.2.le⟩
      ⟨hz.1.le, hz.2.le⟩ (hy0.trans hz0.symm)⟩
  · have hpos' : ∀ x ∈ Ioo a b, 0 < ScorerZeros.gi' x := fun x hx =>
      ScorerZeros.pos_of_pos ScorerZeros.continuous_gi' hgap hm hx hpos
    have hga : ScorerZeros.gi a < 0 := by
      rcases lt_or_ge 0 (ScorerZeros.gi a) with h | h
      · exfalso
        have hd : a * ScorerZeros.gi a - 1 / π < 0 := by
          nlinarith [mul_neg_of_neg_of_pos ha h]
        obtain ⟨x, hx, hxab⟩ := (((ScorerZeros.eventually_sign (ScorerZeros.hasDerivAt_gi' a)
          ha0 hd.ne).filter_mono (nhdsGT_le_nhdsNE a)).and (Ioo_mem_nhdsGT hab)).exists
        have := hpos' x hxab
        have : (a * ScorerZeros.gi a - 1 / π) * (x - a) < 0 :=
          mul_neg_of_neg_of_pos hd (sub_pos.mpr hxab.1)
        nlinarith
      · exact (ScorerZeros.critical_of_nonpos ha ha0 h).1
    have hgb : 0 < ScorerZeros.gi b := by
      by_contra h
      have hc := (ScorerZeros.critical_of_nonpos hb hb0 (not_lt.mp h)).2
      obtain ⟨x, hx, hxab⟩ := (((ScorerZeros.eventually_sign (ScorerZeros.hasDerivAt_gi' b) hb0
        (by linarith)).filter_mono (nhdsLT_le_nhdsNE b)).and (Ioo_mem_nhdsLT hab)).exists
      have := hpos' x hxab
      have : (b * ScorerZeros.gi b - 1 / π) * (x - b) < 0 := mul_neg_of_pos_of_neg (by linarith)
        (sub_neg.mpr hxab.2)
      nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hab.le ScorerZeros.continuous_gi.continuousOn
      ⟨hga, hgb⟩
    have hmono : StrictMonoOn ScorerZeros.gi (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) ScorerZeros.continuous_gi.continuousOn
        fun x hx => by
          rw [hint] at hx; rw [(ScorerZeros.hasDerivAt_gi x).deriv]; exact hpos' x hx
    exact ⟨z, ⟨hz, hz0⟩, fun y ⟨hy, hy0⟩ => hmono.injOn ⟨hy.1.le, hy.2.le⟩
      ⟨hz.1.le, hz.2.le⟩ (hy0.trans hz0.symm)⟩

/-- Every real zero of `Gi` is simple, DLMF §9.12(ix). -/
@[dlmf 9.12.ix "special case: real zeros of Gi"]
theorem scorerGiDeriv_ne_zero_of_scorerGi_ofReal_eq_zero {x : ℝ} (hx : scorerGi x = 0) :
    scorerGiDeriv x ≠ 0 := by
  rw [ScorerZeros.gi_ofReal, ofReal_eq_zero] at hx
  rw [ScorerZeros.gi'_ofReal, ne_eq, ofReal_eq_zero]
  intro h
  rcases lt_or_ge x 0 with hneg | hnn
  · exact (ScorerZeros.critical_of_nonpos hneg h hx.le).1.ne hx
  · exact (ScorerZeros.gi_pos hnn).ne' hx

/-- Negative zeros of Gi and Gi' interlace, DLMF §9.12(ix). -/
@[dlmf 9.12.ix]
theorem scorerGi_zeros_interlace {a b : ℝ} (hab : a < b) (hb : b < 0)
    (ha0 : scorerGi a = 0) (hb0 : scorerGi b = 0)
    (hgap : ∀ x ∈ Ioo a b, scorerGi x ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ scorerGiDeriv x = 0 := by
  simp only [ScorerZeros.gi_ofReal, ScorerZeros.gi'_ofReal, ofReal_eq_zero, ne_eq] at *
  exact ScorerZeros.gi_interlace hab hb ha0 hb0 hgap

/-- The reverse interlacing of the negative zeros of Gi and Gi', DLMF §9.12(ix). -/
@[dlmf 9.12.ix]
theorem scorerGiDeriv_zeros_interlace {a b : ℝ} (hab : a < b) (hb : b < 0)
    (ha0 : scorerGiDeriv a = 0) (hb0 : scorerGiDeriv b = 0)
    (hgap : ∀ x ∈ Ioo a b, scorerGiDeriv x ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ scorerGi x = 0 := by
  simp only [ScorerZeros.gi_ofReal, ScorerZeros.gi'_ofReal, ofReal_eq_zero, ne_eq] at *
  exact ScorerZeros.gi'_interlace hab hb ha0 hb0 hgap

end DLMF.Airy

end
