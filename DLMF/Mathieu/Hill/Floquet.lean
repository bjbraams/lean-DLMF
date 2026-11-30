/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Floquet.Solutions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import DLMFMathlib.Analysis.ODE.SturmGrowth
import DLMFMathlib.Analysis.ODE.SturmSpectrum
import DLMFMathlib.Analysis.Complex.EntireFiniteZeros
import DLMFMathlib.Analysis.ODE.PerturbedOscillator
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Hill's equation: discriminant and eigenvalues (DLMF §28.29(iii))

For continuous real `π`-periodic potential `Q` of mean zero, the Hill discriminant `Δ(λ)`
is the trace of the monodromy matrix. The level sets `Δ(λ) = ±2` give the periodic and
antiperiodic eigenvalues. Each is enumerated in increasing order with multiplicity the
dimension of its solution space.

## Main results

* `hillDiscriminant_order_half`, `infinite_hillDiscriminant_eq`: growth of order `½` of the
  discriminant and infinitely many roots of the characteristic equation (§28.29(iii)).
* `tendsto_hillDiscriminant_sub_two_cos`: `Δ(k²) - 2 cos kπ → 0` as `k → +∞`.
* `setOf_eq_infinite_of_tendsto_sub_two_cos`: an entire function of order less than one with
  this asymptotic form takes every value infinitely often.
* `hillPeriodicEigenvalue_spec`, `hillAntiperiodicEigenvalue_spec`,
  `hill_eigenvalue_interlacing`: the periodic and antiperiodic eigenvalues and their
  interlacing (DLMF 28.29.16–28.29.18).
* `hillAntiperiodicEigenvalue_asymptotic`, `hillPeriodicEigenvalue_asymptotic`,
  `hill_gap_asymptotic`: eigenvalue asymptotics and instability intervals
  (DLMF 28.29.19–28.29.22).
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory intervalIntegral
open scoped Topology Classical

namespace DLMF.Mathieu

/-! ### §28.29(iii) The discriminant and the eigenvalues (real `Q`) -/

/-- Upper growth bound for the discriminant: for `‖λ‖ ≥ 1`,
`‖Δ(λ)‖ ≤ 2 e^{Mπ/2} e^{π ‖λ‖^{1/2}}`, where `‖Q‖ ≤ M` on `[0, π]`. -/
private lemma norm_hillDiscriminant_le {Q : ℝ → ℂ} (hQc : Continuous Q) {M : ℝ} (hM : 0 ≤ M)
    (hQM : ∀ x ∈ Icc 0 Real.pi, ‖Q x‖ ≤ M) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    ‖hillDiscriminant Q lam‖ ≤
      2 * Real.exp (M * Real.pi / 2) * Real.exp (Real.pi * Real.sqrt ‖lam‖) := by
  set k := Real.sqrt ‖lam‖
  have hk : 1 ≤ k := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hlam
  have hk2 : k ^ 2 = ‖lam‖ := Real.sq_sqrt (by linarith)
  have hP : ∀ x ∈ Icc 0 Real.pi, ‖-(lam + Q x)‖ ≤ M + k ^ 2 := fun x hx => by
    rw [norm_neg, hk2]; linarith [norm_add_le lam (Q x), hQM x hx]
  have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  obtain ⟨sI, sI0, sI1⟩ := hillWI_spec hQc lam
  obtain ⟨sII, sII0, sII1⟩ := hillWII_spec hQc lam
  have eI := ODE.norm_deriv_sq_add_sq_mul_norm_sq_le_exp hM hk hP sI.hasDerivAt
      sI.hasDerivAt_deriv hπ
  have eII := ODE.norm_deriv_sq_add_sq_mul_norm_sq_le_exp hM hk hP sII.hasDerivAt
      sII.hasDerivAt_deriv hπ
  rw [sI0, sI1] at eI
  rw [sII0, sII1] at eII
  simp only [norm_zero, norm_one] at eI eII
  simp only [zero_pow two_ne_zero, one_pow, mul_one, zero_add, mul_zero, add_zero,
    one_mul] at eI eII
  set B := Real.exp ((M + 2 * k) * Real.pi)
  have hB : B =
      (Real.exp (M * Real.pi / 2) * Real.exp (Real.pi * k)) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]; simp only [B]; ring_nf
  have hsq : ∀ {u : ℝ}, 0 ≤ u → u ^ 2 ≤ B → u ≤ Real.exp (M * Real.pi / 2) *
      Real.exp (Real.pi * k) := fun {u} hu h => by
    rw [hB] at h
    exact (pow_le_pow_iff_left₀ hu (by positivity) two_ne_zero).mp h
  have h1 : ‖hillWI Q Real.pi lam‖ ≤ Real.exp (M * Real.pi / 2) * Real.exp (Real.pi * k) := by
    refine hsq (norm_nonneg _) ?_
    have hk2' : 0 < k ^ 2 := by positivity
    have : k ^ 2 * ‖hillWI Q Real.pi lam‖ ^ 2 ≤ k ^ 2 * B := by
      nlinarith [sq_nonneg ‖deriv (fun x => hillWI Q x lam) Real.pi‖]
    exact le_of_mul_le_mul_left this hk2'
  have h2 : ‖deriv (fun x => hillWII Q x lam) Real.pi‖ ≤
      Real.exp (M * Real.pi / 2) * Real.exp (Real.pi * k) := by
    refine hsq (norm_nonneg _) ?_
    nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg ‖hillWII Q Real.pi lam‖)]
  calc ‖hillDiscriminant Q lam‖ ≤ ‖hillWI Q Real.pi lam‖ +
        ‖deriv (fun x => hillWII Q x lam) Real.pi‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- A solution of Hill's equation with real potential, real `λ = -t` and real data at `0` is
real, and its real part solves `y'' = (t - Q) y`. -/
private lemma hillSolution_real_of_real_data {Q : ℝ → ℝ} (hQc : Continuous Q) {t : ℝ} {w : ℝ → ℂ}
    (hw : IsHillSolution (fun x => (Q x : ℂ)) (-(t : ℂ)) w)
    (h0 : (starRingEnd ℂ) (w 0) = w 0) (h1 : (starRingEnd ℂ) (deriv w 0) = deriv w 0) :
    (∀ x, w x = ((w x).re : ℂ) ∧ deriv w x = ((deriv w x).re : ℂ)) ∧
      (∀ x, HasDerivAt (fun x => (w x).re) (deriv w x).re x) ∧
      (∀ x, HasDerivAt (fun x => (deriv w x).re) ((t - Q x) * (w x).re) x) := by
  have hd : ∀ x, HasDerivAt w (deriv w x) x ∧
      HasDerivAt (deriv w) (((t - Q x : ℝ) : ℂ) * w x) x := fun x =>
    ⟨hw.hasDerivAt x, (hw.hasDerivAt_deriv x).congr_deriv (by push_cast; ring)⟩
  have hP : Continuous fun x => t - Q x := by fun_prop
  have hr := ODE.conj_eq_of_linear_ode hP hd h0 h1
  refine ⟨fun x => ⟨(Complex.conj_eq_iff_re.mp (hr x).1).symm,
    (Complex.conj_eq_iff_re.mp (hr x).2).symm⟩, fun x => ?_, fun x => ?_⟩
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x).1
  · have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x).2
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at this
    exact this

/-- Lower growth bound for the discriminant of a real potential on the negative axis:
`Δ(-t) ≥ e^{π √(t - M)} / 2` when `|Q| ≤ M ≤ t` on `[0, π]`. -/
private lemma exp_le_norm_hillDiscriminant {Q : ℝ → ℝ} (hQc : Continuous Q) {M : ℝ}
    (hQM : ∀ x ∈ Icc 0 Real.pi, |Q x| ≤ M) {t : ℝ} (ht : M ≤ t) :
    Real.exp (Real.pi * Real.sqrt (t - M)) / 2 ≤
      ‖hillDiscriminant (fun x => (Q x : ℂ)) (-(t : ℂ))‖ := by
  have hQc' : Continuous fun x => (Q x : ℂ) := by fun_prop
  obtain ⟨sI, sI0, sI1⟩ := hillWI_spec hQc' (-(t : ℂ))
  obtain ⟨sII, sII0, sII1⟩ := hillWII_spec hQc' (-(t : ℂ))
  obtain ⟨rI, dI, dI'⟩ := hillSolution_real_of_real_data hQc sI (by simp [sI0]) (by simp [sI1])
  obtain ⟨rII, dII, dII'⟩ :=
      hillSolution_real_of_real_data hQc sII (by simp [sII0]) (by simp [sII1])
  set s := Real.sqrt (t - M)
  have hs2 : s ^ 2 = t - M := Real.sq_sqrt (by linarith)
  have hp : ∀ x ∈ Icc 0 Real.pi, s ^ 2 ≤ t - Q x := fun x hx => by
    rw [hs2]; linarith [(abs_le.mp (hQM x hx)).2]
  have lI := ODE.exp_mul_div_two_le_of_initial_one_zero Real.pi_pos.le hp dI dI' (by simp [sI0])
      (by simp [sI1])
  have lII := ODE.one_le_deriv_of_initial_zero_one Real.pi_pos.le hp dII dII' (by simp [sII0])
    (by simp [sII1])
  have hre : (hillDiscriminant (fun x => (Q x : ℂ)) (-(t : ℂ))).re =
      (hillWI (fun x => (Q x : ℂ)) Real.pi (-(t : ℂ))).re +
        (deriv (fun x => hillWII (fun x => (Q x : ℂ)) x (-(t : ℂ))) Real.pi).re := by
    simp [hillDiscriminant]
  calc Real.exp (Real.pi * s) / 2 ≤ (hillDiscriminant (fun x => (Q x : ℂ)) (-(t : ℂ))).re := by
        rw [hre, mul_comm]; linarith
    _ ≤ _ := Complex.re_le_norm _

/-- The discriminant of a real Hill equation has **order of growth exactly `½`** as
`|λ| → ∞` (DLMF §28.29(iii)): for every `ε > 0`,
`Δ(λ) = O(exp(|λ|^{1/2+ε}))`, and `Δ(λ)` is not `O(exp(|λ|^{1/2-ε}))`. Proved
from the energy bound `‖Δ(λ)‖ ≤ 2 e^{Mπ/2} e^{π |λ|^{1/2}}` and the lower bound
`Δ(-t) ≥ e^{π √(t - M)} / 2` on the negative axis. -/
@[dlmf 28.29.iii]
theorem hillDiscriminant_order_half {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    (hillDiscriminant (fun x => (Q x : ℂ)) =O[cocompact ℂ]
        fun lam => Real.exp (‖lam‖ ^ ((1 : ℝ) / 2 + ε))) ∧
      ¬ (hillDiscriminant (fun x => (Q x : ℂ)) =O[cocompact ℂ]
        fun lam => Real.exp (‖lam‖ ^ ((1 : ℝ) / 2 - ε))) := by
  have hQc : Continuous Q :=
    (Complex.continuous_re.comp hQ.continuous).congr fun x => by simp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQc.continuousOn (s := Icc 0 Real.pi))
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hQM : ∀ x ∈ Icc 0 Real.pi, |Q x| ≤ M := fun x hx =>
    (Real.norm_eq_abs (Q x) ▸ hM₀ x hx).trans (le_max_left _ _)
  have hQM' : ∀ x ∈ Icc 0 Real.pi, ‖(Q x : ℂ)‖ ≤ M := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hQM x hx
  constructor
  · refine IsBigO.of_bound (2 * Real.exp (M * Real.pi / 2)) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
      (max 1 (Real.pi ^ (1 / ε)))] with lam hlam
    have h1 : 1 ≤ ‖lam‖ := (le_max_left _ _).trans hlam
    have hr : 0 < ‖lam‖ := by linarith
    refine (norm_hillDiscriminant_le (by fun_prop) hM hQM' h1).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    have hpi : Real.pi ≤ ‖lam‖ ^ ε := by
      calc Real.pi = (Real.pi ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul Real.pi_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ ‖lam‖ ^ ε := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlam)
            hε.le
    rw [Real.rpow_add hr, Real.sqrt_eq_rpow, mul_comm (‖lam‖ ^ ((1 : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_right hpi (by positivity)
  · intro h
    obtain ⟨C, hC⟩ := h.bound
    have htend : Tendsto (fun t : ℝ => -(t : ℂ)) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [Complex.norm_real, abs_of_nonneg ht]
    set C' := max C 1
    have hev := (htend.eventually hC).and ((eventually_ge_atTop (max 1 (2 * M))).and
      (((tendsto_rpow_neg_atTop hε).eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < Real.pi / 4))).and ((Real.tendsto_sqrt_atTop.const_mul_atTop
          (by positivity : (0 : ℝ) < Real.pi / 4)).eventually_gt_atTop (Real.log (2 * C')))))
    obtain ⟨t, hCt, ht1, htε, hta⟩ := hev.exists
    have ht0 : 0 < t := by linarith [le_max_left 1 (2 * M)]
    have htM : 2 * M ≤ t := (le_max_right _ _).trans ht1
    have hnorm : ‖-(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_pos ht0]
    rw [hnorm, Real.norm_of_nonneg (Real.exp_pos _).le] at hCt
    have hlow := exp_le_norm_hillDiscriminant hQc hQM (show M ≤ t by linarith)
    set a := Real.pi / 4 * Real.sqrt t
    -- `π √(t - M) ≥ 2a`
    have h2a : 2 * a ≤ Real.pi * Real.sqrt (t - M) := by
      have : Real.sqrt t / 2 ≤ Real.sqrt (t - M) := by
        rw [show Real.sqrt t / 2 = Real.sqrt (t / 4) by
          rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      simp only [a]; nlinarith [Real.pi_pos]
    -- `t^{1/2-ε} ≤ a`
    have hexp : t ^ ((1 : ℝ) / 2 - ε) ≤ a := by
      rw [sub_eq_add_neg, Real.rpow_add ht0, ← Real.sqrt_eq_rpow, mul_comm]
      exact mul_le_mul_of_nonneg_right htε.le (Real.sqrt_nonneg _)
    have hea := Real.exp_pos a
    have hC0 : 0 ≤ C := by
      by_contra hc; push Not at hc
      have := mul_neg_of_neg_of_pos hc (Real.exp_pos (t ^ ((1 : ℝ) / 2 - ε)))
      linarith [norm_nonneg (hillDiscriminant (fun x => (Q x : ℂ)) (-(t : ℂ)))]
    have k1 : Real.exp (2 * a) / 2 ≤ C * Real.exp a := by
      have e1 : Real.exp (2 * a) ≤ Real.exp (Real.pi * Real.sqrt (t - M)) :=
        Real.exp_le_exp.mpr h2a
      have e2 : C * Real.exp (t ^ ((1 : ℝ) / 2 - ε)) ≤ C * Real.exp a :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC0
      linarith
    rw [show 2 * a = a + a by ring, Real.exp_add] at k1
    have k2 : Real.exp a ≤ 2 * C' := by
      have : Real.exp a * Real.exp a ≤ Real.exp a * (2 * C) := by linarith
      have := le_of_mul_le_mul_left this hea
      linarith [le_max_left C 1]
    have k3 := Real.exp_lt_exp.mpr hta
    rw [Real.exp_log (by positivity)] at k3
    linarith

/-- An entire function `D` of order less than one with `D(k²) - 2 cos kπ → 0` as `k → +∞`
takes every value infinitely often. -/
theorem setOf_eq_infinite_of_tendsto_sub_two_cos {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {ρ C R : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hgrowth : ∀ z, R ≤ ‖z‖ → ‖D z‖ ≤ C * Real.exp (‖z‖ ^ ρ))
    (hlim : Tendsto (fun k : ℝ => D ((k : ℂ) ^ 2) - 2 * Real.cos (k * Real.pi)) atTop (𝓝 0))
    (c : ℂ) : {z | D z = c}.Infinite := by
  intro hfin
  have hZ : {z | D z - c = 0}.Finite := by
    simpa only [sub_eq_zero] using hfin
  obtain ⟨p, hp⟩ := Complex.exists_eq_polynomial_eval_of_finite_zeros (hD.sub_const c) hZ
    (C := C + ‖c‖) (R := R) hρ0 hρ fun z hz => by
      have h1 := hgrowth z hz
      have h2 : 1 ≤ Real.exp (‖z‖ ^ ρ) := Real.one_le_exp (by positivity)
      calc ‖D z - c‖ ≤ ‖D z‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ C * Real.exp (‖z‖ ^ ρ) + ‖c‖ * Real.exp (‖z‖ ^ ρ) := by
          gcongr; nlinarith [norm_nonneg c]
        _ = _ := by ring
  -- `p (k²) = D (k²) - c` stays bounded
  have hbdd : ∀ᶠ k : ℝ in atTop, ‖p.eval ((k : ℂ) ^ 2)‖ ≤ 3 + ‖c‖ := by
    filter_upwards [(hlim.norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))]
      with k hk
    rw [← hp]
    have hcos : ‖(2 * Real.cos (k * Real.pi) : ℂ)‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp only [Complex.norm_ofNat]
      nlinarith [Real.abs_cos_le_one (k * Real.pi)]
    calc ‖D ((k : ℂ) ^ 2) - c‖ =
          ‖(D ((k : ℂ) ^ 2) - 2 * Real.cos (k * Real.pi)) +
            (2 * Real.cos (k * Real.pi) : ℂ) - c‖ := by ring_nf
      _ ≤ ‖D ((k : ℂ) ^ 2) - 2 * Real.cos (k * Real.pi)‖ +
            ‖(2 * Real.cos (k * Real.pi) : ℂ)‖ + ‖c‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 3 + ‖c‖ := by linarith
  by_cases hdeg : 0 < p.degree
  · have hz : Tendsto (fun k : ℝ => ‖(k : ℂ) ^ 2‖) atTop atTop := by
      simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact tendsto_pow_atTop two_ne_zero
    have ht := Polynomial.tendsto_norm_atTop p hdeg hz
    obtain ⟨k, hk1, hk2⟩ := (hbdd.and (ht.eventually_gt_atTop (3 + ‖c‖))).exists
    linarith
  · obtain ⟨c₀, rfl⟩ : ∃ c₀, p = Polynomial.C c₀ :=
      ⟨_, Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)⟩
    have hcos : Tendsto (fun k : ℝ => (2 * Real.cos (k * Real.pi) : ℂ)) atTop
        (𝓝 (c + c₀)) := by
      have : Tendsto (fun k : ℝ => (c + c₀) - (D ((k : ℂ) ^ 2) - 2 * Real.cos (k * Real.pi)))
          atTop (𝓝 (c + c₀ - 0)) := tendsto_const_nhds.sub hlim
      rw [sub_zero] at this
      refine this.congr fun k => ?_
      have := hp ((k : ℂ) ^ 2)
      simp only [Polynomial.eval_C] at this
      linear_combination -this
    have hev : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have hod : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have h1 := tendsto_nhds_unique (hcos.comp hev) (tendsto_const_nhds (x := (2 : ℂ))
      |>.congr fun n => by
        simp only [Function.comp, Nat.cast_mul, Nat.cast_ofNat]
        rw [show (2 * (n : ℝ)) * Real.pi = n * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
        simp)
    have h2 := tendsto_nhds_unique (hcos.comp hod) (tendsto_const_nhds (x := (-2 : ℂ))
      |>.congr fun n => by
        simp only [Function.comp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [show (2 * (n : ℝ) + 1) * Real.pi = n * (2 * Real.pi) + Real.pi by ring,
          Real.cos_add_pi, Real.cos_nat_mul_two_pi]
        simp)
    rw [h1] at h2
    norm_num at h2


/-- From the energy bound `u² ≤ B²/k²` to `u ≤ B/k`. -/
private lemma le_div_of_sq_le {u B k : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) (hk : 0 < k)
    (h : u ^ 2 ≤ B ^ 2 / k ^ 2) : u ≤ B / k := by
  rw [← div_pow] at h
  exact (pow_le_pow_iff_left₀ hu (by positivity) two_ne_zero).mp h

/-- **Asymptotic form of the discriminant** on the positive axis: for a continuous potential,
`Δ(k²) - 2 cos kπ → 0` as `k → +∞` (indeed `Δ(k²) = 2 cos kπ + O(1/k)`). -/
theorem tendsto_hillDiscriminant_sub_two_cos {Q : ℝ → ℂ} (hQ : Continuous Q) :
    Tendsto (fun k : ℝ => hillDiscriminant Q ((k : ℂ) ^ 2) - 2 * Real.cos (k * Real.pi))
      atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQ.continuousOn (s := Icc 0 Real.pi))
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hQM : ∀ x ∈ Icc 0 Real.pi, ‖Q x‖ ≤ M := fun x hx => (hM₀ x hx).trans (le_max_left _ _)
  set B := M * Real.exp ((M + 1) * Real.pi / 2)
  have hB : 0 ≤ B := by positivity
  have hB2 : B ^ 2 = M ^ 2 * Real.exp ((M + 1) * Real.pi) := by
    simp only [B]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have key : ∀ k : ℝ, 1 ≤ k → ‖hillDiscriminant Q ((k : ℂ) ^ 2) -
      2 * Real.cos (k * Real.pi)‖ ≤ 2 * B / k := by
    intro k hk
    have hk0 : 0 < k := by linarith
    obtain ⟨sI, sI0, sI1⟩ := hillWI_spec hQ ((k : ℂ) ^ 2)
    obtain ⟨sII, sII0, sII1⟩ := hillWII_spec hQ ((k : ℂ) ^ 2)
    have eI := ODE.energy_sub_harmonic_le hM hk hQM sI.hasDerivAt sI.hasDerivAt_deriv sI0 sI1 hπ
    have eII := ODE.energy_sub_harmonic_le hM hk hQM sII.hasDerivAt sII.hasDerivAt_deriv sII0
      sII1 hπ
    simp only [norm_one, norm_zero, one_mul, zero_mul, mul_zero, one_pow, zero_add, add_zero,
      neg_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_one] at eI eII
    have h1 : ‖hillWI Q Real.pi ((k : ℂ) ^ 2) - Real.cos (k * Real.pi)‖ ≤ B / k := by
      refine le_div_of_sq_le (norm_nonneg _) hB hk0 ?_
      rw [hB2, le_div_iff₀ (by positivity)]
      have hk2 : 0 < k ^ 2 := by positivity
      have := eI
      rw [show M ^ 2 * k ^ 2 * Real.exp ((M + 1) * Real.pi) / k ^ 2 =
        M ^ 2 * Real.exp ((M + 1) * Real.pi) by field_simp] at this
      nlinarith [sq_nonneg ‖deriv (fun x => hillWI Q x ((k : ℂ) ^ 2)) Real.pi -
        -(k * Real.sin (k * Real.pi) : ℂ)‖]
    have h2 : ‖deriv (fun x => hillWII Q x ((k : ℂ) ^ 2)) Real.pi - Real.cos (k * Real.pi)‖ ≤
        B / k := by
      refine le_div_of_sq_le (norm_nonneg _) hB hk0 ?_
      rw [hB2]
      have := eII
      nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg ‖hillWII Q Real.pi ((k : ℂ) ^ 2) -
        Real.sin (k * Real.pi) / k‖)]
    calc ‖hillDiscriminant Q ((k : ℂ) ^ 2) - 2 * Real.cos (k * Real.pi)‖ =
          ‖(hillWI Q Real.pi ((k : ℂ) ^ 2) - Real.cos (k * Real.pi)) +
            (deriv (fun x => hillWII Q x ((k : ℂ) ^ 2)) Real.pi - Real.cos (k * Real.pi))‖ := by
          rw [hillDiscriminant]; ring_nf
      _ ≤ B / k + B / k := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 * B / k := by ring
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, key⟩) ?_
  exact tendsto_const_nhds.div_atTop tendsto_id


/-- An `O(e^{‖z‖^ρ})` bound along `cocompact ℂ` holds explicitly for large `‖z‖`. -/
private lemma exists_bound_of_isBigO_cocompact {f : ℂ → ℂ} {ρ : ℝ}
    (h : f =O[cocompact ℂ] fun z => Real.exp (‖z‖ ^ ρ)) :
    ∃ C R : ℝ, ∀ z, R ≤ ‖z‖ → ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hC 0
  refine ⟨C, r + 1, fun z hz => ?_⟩
  have hz' : z ∈ (Metric.closedBall (0 : ℂ) r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
  have := hr hz'
  simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using this

/-- For given `ν` the characteristic equation `Δ(λ) - 2 cos(πν) = 0` has **infinitely many
roots** `λ` (DLMF §28.29(iii)), for real `Q`. -/
@[dlmf 28.29.iii]
theorem infinite_hillDiscriminant_eq {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (ν : ℂ) :
    {lam : ℂ | hillDiscriminant (fun x => (Q x : ℂ)) lam = 2 * Complex.cos (Real.pi * ν)}.Infinite
    := by
  obtain ⟨C, R, hCR⟩ := exists_bound_of_isBigO_cocompact
    (hillDiscriminant_order_half hQ (ε := 1 / 4) (by norm_num)).1
  exact setOf_eq_infinite_of_tendsto_sub_two_cos (differentiable_hillDiscriminant hQ)
    (by norm_num) (by norm_num) hCR (tendsto_hillDiscriminant_sub_two_cos hQ.continuous) _

/-- A nonzero solution of Hill's equation has positive squared norm integral over one period. -/
private lemma integral_normSq_hillSolution_pos {Q : ℝ → ℂ} (hQ : Continuous Q)
    {lam : ℂ} {w : ℝ → ℂ} (hw : IsHillSolution Q lam w) (hne : w ≠ 0) :
    0 < ∫ x in (0 : ℝ)..Real.pi, Complex.normSq (w x) := by
  have hcont : Continuous (fun x => Complex.normSq (w x)) :=
    Complex.continuous_normSq.comp hw.differentiable.continuous
  have hnonempty : (Function.support (fun x => Complex.normSq (w x)) ∩ Ioo 0 Real.pi).Nonempty := by
    by_contra! h
    have hzero : ∀ x ∈ Ioo (0 : ℝ) Real.pi, w x = 0 := by
      intro x hx
      by_contra hwx
      exact (show x ∉ (∅ : Set ℝ) from notMem_empty x)
        (h ▸ ⟨by simpa [Complex.normSq_eq_zero] using hwx, hx⟩)
    have hx : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have heq : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 (Real.pi / 2)] w :=
      (show ∀ᶠ x in 𝓝 (Real.pi / 2), x ∈ Ioo (0 : ℝ) Real.pi from
        Ioo_mem_nhds hx.1 hx.2).mono fun x hxx => (hzero x hxx).symm
    have hderiv := ((hasDerivAt_const (Real.pi / 2) (0 : ℂ)).congr_of_eventuallyEq heq.symm).deriv
    apply hne
    exact hw.eq_of_initial hQ (isHillSolution_zero Q lam) (x₀ := Real.pi / 2)
      (hzero _ hx) (by simpa using hderiv)
  have hpos : 0 < volume (Function.support (fun x => Complex.normSq (w x)) ∩ Ioo 0 Real.pi) :=
    (hcont.isOpen_support.inter isOpen_Ioo).measure_pos volume hnonempty
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun x => Complex.normSq_nonneg (w x))
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)]
  exact ⟨Real.pi_pos,
    hpos.trans_le (measure_mono <| inter_subset_inter_right _ Ioo_subset_Ioc_self)⟩

/-- An eigenvalue of Hill's equation with real potential and multiplier of norm one is real. -/
private lemma conj_eq_of_hillMultiplierSolutions_ne_bot {Q : ℝ → ℝ}
    (hQ : Continuous (fun x => (Q x : ℂ))) {lam s : ℂ} (hs : ‖s‖ = 1)
    (h : hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s ≠ ⊥) :
    starRingEnd ℂ lam = lam := by
  obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨hw, hm⟩ := hw
  let W (x : ℝ) := deriv w x * star (w x) - w x * star (deriv w x)
  have hW (x : ℝ) : HasDerivAt W
      ((starRingEnd ℂ lam - lam) * (Complex.normSq (w x) : ℂ)) x := by
    have hD := hw.hasDerivAt x
    have hD' := hw.hasDerivAt_deriv x
    convert (hD'.mul hD.star).sub (hD.mul hD'.star) using 1
    rw [← Complex.mul_conj]
    change _ = (-((lam + (Q x : ℂ))) * w x) * (starRingEnd ℂ) (w x) + _ -
      (_ + w x * (starRingEnd ℂ) (-((lam + (Q x : ℂ))) * w x))
    simp only [map_neg, map_add, map_mul, Complex.conj_ofReal]
    ring
  have hds : deriv w (0 + Real.pi) = s * deriv w 0 := by
    have h1 : HasDerivAt (fun x : ℝ => w (x + Real.pi)) (deriv w (0 + Real.pi)) 0 :=
      (hw.hasDerivAt (0 + Real.pi)).comp_add_const 0 Real.pi
    have h2 := (hw.hasDerivAt 0).const_mul s
    rw [show (fun x : ℝ => w (x + Real.pi)) = fun x => s * w x from funext hm] at h1
    exact h1.unique h2
  have hnorm : s * star s = 1 := by
    change s * (starRingEnd ℂ) s = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]
    norm_num
  have he : W Real.pi = W 0 := by
    have h0 := hm 0
    rw [zero_add] at h0 hds
    dsimp only [W]
    rw [h0, hds]
    simp only [star_mul']
    linear_combination (deriv w 0 * star (w 0) - w 0 * star (deriv w 0)) * hnorm
  have hcont : Continuous fun x => (starRingEnd ℂ lam - lam) * (Complex.normSq (w x) : ℂ) := by
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hw.differentiable.continuous))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hW x) (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
  rw [he, sub_self, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hint
  exact sub_eq_zero.mp ((mul_eq_zero.mp hint).resolve_right
    (Complex.ofReal_ne_zero.mpr (integral_normSq_hillSolution_pos hQ hw hne).ne'))

/-- The periodic and antiperiodic multipliers occur at the corresponding discriminant levels. -/
private lemma hillMultiplierSolutions_ne_bot_iff_discriminant {Q : ℝ → ℂ}
    (hQ : IsHillPotential Q) {lam s : ℂ} (hs : s = 1 ∨ s = -1) :
    hillMultiplierSolutions Q lam s ≠ ⊥ ↔ hillDiscriminant Q lam = 2 * s := by
  obtain ⟨ν, hExp, hCos⟩ : ∃ ν : ℂ, Complex.exp (Real.pi * I * ν) = s ∧
      Complex.cos (Real.pi * ν) = s := by
    rcases hs with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp [Complex.exp_pi_mul_I], by simp⟩
  rw [show 2 * s = 2 * Complex.cos (Real.pi * ν) by rw [hCos], eq_comm,
    ← exists_hillFloquet_iff_discriminant hQ]
  constructor
  · intro h
    obtain ⟨w, ⟨hw, hm⟩, hne⟩ := (Submodule.ne_bot_iff _).mp h
    have hx : ∃ x, w x ≠ 0 := by
      contrapose! hne
      exact funext hne
    exact ⟨w, hw, hx, by simpa only [hExp] using hm⟩
  · rintro ⟨w, hw, ⟨x, hx⟩, hm⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨w, ⟨hw, by simpa only [hExp] using hm⟩,
      fun hw0 => hx (congrFun hw0 x)⟩

/-- Evaluation of a multiplier solution and its derivative at zero is injective. -/
private lemma finite_hillMultiplierSolutions {Q : ℝ → ℂ} (hQ : Continuous Q) (lam s : ℂ) :
    Module.Finite ℂ (hillMultiplierSolutions Q lam s) := by
  let F : hillMultiplierSolutions Q lam s →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun w => (w.1 0, deriv w.1 0)
      map_add' := fun u v => by
        have hu : IsHillSolution Q lam u.1 := u.2.1
        have hv : IsHillSolution Q lam v.1 := v.2.1
        ext <;> simp [deriv_add (hu.differentiable 0) (hv.differentiable 0)]
      map_smul' := fun c u => by
        have hu : IsHillSolution Q lam u.1 := u.2.1
        ext <;> simp [deriv_const_smul c (hu.differentiable 0)] }
  apply Module.Finite.of_injective F
  intro u v h
  apply Subtype.ext
  exact IsHillSolution.eq_of_initial hQ u.2.1 v.2.1 (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The Hill discriminant is real at real eigenvalue parameters. -/
private lemma ofReal_re_hillDiscriminant {Q : ℝ → ℝ} (hQ : Continuous Q) (t : ℝ) :
    ((hillDiscriminant (fun x => (Q x : ℂ)) t).re : ℂ) =
      hillDiscriminant (fun x => (Q x : ℂ)) t := by
  have hQc : Continuous fun x => (Q x : ℂ) := by fun_prop
  obtain ⟨h₁, h₁₀, h₁₁⟩ := hillWI_spec hQc (-(↑(-t) : ℂ))
  obtain ⟨h₂, h₂₀, h₂₁⟩ := hillWII_spec hQc (-(↑(-t) : ℂ))
  have r₁ := (hillSolution_real_of_real_data hQ h₁
    (by rw [h₁₀]; simp) (by rw [h₁₁]; simp)).1 Real.pi
  have r₂ := (hillSolution_real_of_real_data hQ h₂
    (by rw [h₂₀]; simp) (by rw [h₂₁]; simp)).1 Real.pi
  simp only [Complex.ofReal_neg, neg_neg] at r₁ r₂
  simp only [hillDiscriminant, add_re, ofReal_add]
  rw [← r₁.1, ← r₂.2]

/-- For either sign, the real discriminant level set is infinite and has finite initial
segments. -/
private lemma hillDiscriminant_levelSet_infinite_finite_Iic {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    {t : ℝ | hillDiscriminant (fun x => (Q x : ℂ)) t = 2 * s}.Infinite ∧
      ∀ t : ℝ, {r : ℝ | r ≤ t ∧ hillDiscriminant (fun x => (Q x : ℂ)) r = 2 * s}.Finite := by
  let D := hillDiscriminant (fun x => (Q x : ℂ))
  have hs' : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hinf : {lam : ℂ | D lam = 2 * s}.Infinite := by
    rcases hs with rfl | rfl
    · simpa only [mul_zero, Complex.cos_zero] using infinite_hillDiscriminant_eq hQ 0
    · simpa only [mul_one, Complex.cos_pi] using infinite_hillDiscriminant_eq hQ 1
  have hreality {lam : ℂ} (h : D lam = 2 * s) : (lam.re : ℂ) = lam := by
    exact Complex.conj_eq_iff_re.mp (conj_eq_of_hillMultiplierSolutions_ne_bot hQ.continuous hs'
      ((hillMultiplierSolutions_ne_bot_iff_discriminant hQ hs).mpr h))
  constructor
  · intro hfin
    apply hinf ((hfin.image fun x : ℝ => (x : ℂ)).subset ?_)
    intro lam h
    exact ⟨lam.re, by change D (lam.re : ℂ) = 2 * s; rw [hreality h]; exact h, hreality h⟩
  have hQc : Continuous Q := (Complex.continuous_re.comp hQ.continuous).congr fun x => by simp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQc.continuousOn (s := Icc 0 Real.pi))
  have htend : Tendsto (fun t : ℝ => Real.exp (Real.pi * Real.sqrt (t - M)) / 2) atTop atTop := by
    have hsub : Tendsto (fun t : ℝ => t - M) atTop atTop :=
      tendsto_atTop_add_const_right _ (-M) tendsto_id
    exact (Real.tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp hsub).const_mul_atTop
      Real.pi_pos)).atTop_div_const (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htend.eventually_gt_atTop 2)
  let U := max M T
  have hbound (x : ℝ) (hx : x ≤ -U) : ‖D x‖ > 2 := by
    have hux : U ≤ -x := by linarith
    have hlow := exp_le_norm_hillDiscriminant hQc
      (fun t ht => by rw [← Real.norm_eq_abs]; exact hM t ht) ((le_max_left M T).trans hux)
    rw [ofReal_neg, neg_neg] at hlow
    exact lt_of_lt_of_le (hT (-x) ((le_max_right M T).trans hux)) hlow
  let g (x : ℝ) := (D x - 2 * s).re
  have hreal (x : ℝ) : (g x : ℂ) = D x - 2 * s := by
    have hsre : ((2 * s).re : ℂ) = 2 * s := by rcases hs with rfl | rfl <;> simp
    exact (ofReal_sub _ _).trans (congrArg₂ Sub.sub (ofReal_re_hillDiscriminant hQc x) hsre)
  have hc : ‖2 * s‖ = 2 := by rw [norm_mul, hs', norm_ofNat, mul_one]
  have hzero (x : ℝ) (hx : g x = 0) : D x = 2 * s :=
    sub_eq_zero.mp (by simpa [hx] using (hreal x).symm)
  have hne : g (-U) ≠ 0 := by
    intro h0
    have hb := hbound (-U) le_rfl
    rw [hzero _ h0, hc] at hb
    exact (lt_irrefl _ hb)
  have hg := ODE.analyticAt_re_comp_ofReal ((differentiable_hillDiscriminant hQ).sub_const (2 * s))
  intro t
  refine (ODE.zeros_Icc_finite_of_analyticAt hg hne (-U) t).subset fun x hx => ?_
  have hΔ : D x = 2 * s := hx.2
  have hle : -U ≤ x := by
    contrapose! hΔ
    intro he
    have hbig := hbound x hΔ.le
    rw [he, hc] at hbig
    exact (lt_irrefl _ hbig)
  exact ⟨⟨hle, hx.1⟩, by change g x = 0; dsimp only [g]; rw [hΔ, sub_self, zero_re]⟩

/-- The counting thresholds for either multiplier enumerate all of its Hill eigenvalues. -/
private lemma hillEigenCount_threshold_spec {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    let e (n : ℕ) := sInf {t : ℝ | n + 1 ≤ hillEigenCount Q s t}
    (∀ t : ℝ, {lam : ℝ | lam ≤ t ∧
        hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s ≠ ⊥}.Finite) ∧
      (∀ n, hillDiscriminant (fun x => (Q x : ℂ)) (e n) = 2 * s) ∧
      (∀ lam : ℂ, hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s ≠ ⊥ ↔
        ∃ n, lam = e n) ∧ Tendsto e atTop atTop := by
  dsimp only
  let w (x : ℝ) := Module.finrank ℂ (hillMultiplierSolutions (fun x => (Q x : ℂ)) x s)
  have hw (x : ℝ) : w x ≠ 0 ↔ hillDiscriminant (fun x => (Q x : ℂ)) x = 2 * s := by
    let _ := finite_hillMultiplierSolutions hQ.continuous (x : ℂ) s
    dsimp only [w]
    rw [ne_eq, Submodule.finrank_eq_zero]
    exact hillMultiplierSolutions_ne_bot_iff_discriminant hQ hs
  obtain ⟨hinf, hfin⟩ := hillDiscriminant_levelSet_infinite_finite_Iic hQ hs
  have heq : Function.support w = {x : ℝ | hillDiscriminant (fun x => (Q x : ℂ)) x = 2 * s} :=
    Set.ext hw
  obtain ⟨he, hcover, hlim⟩ := ODE.finsum_threshold_spec
    (w := w) (fun t => by
      rw [heq]
      exact (hfin t).subset fun _ hx => ⟨hx.2, hx.1⟩) (heq ▸ hinf)
  have hs' : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  refine ⟨fun t => (hfin t).subset fun x hx => ⟨hx.1,
    (hillMultiplierSolutions_ne_bot_iff_discriminant hQ hs).mp hx.2⟩,
    fun n => (hw _).mp (he n), fun lam => ⟨fun h => ?_, ?_⟩, hlim⟩
  · have hr := Complex.conj_eq_iff_re.mp
      (conj_eq_of_hillMultiplierSolutions_ne_bot hQ.continuous hs' h)
    have hne : w lam.re ≠ 0 := (hw _).mpr (by
      rw [hr]
      exact (hillMultiplierSolutions_ne_bot_iff_discriminant hQ hs).mp h)
    obtain ⟨n, hn⟩ := (hcover _).mp hne
    exact ⟨n, hr.symm.trans (congrArg Complex.ofReal hn)⟩
  · rintro ⟨n, rfl⟩
    exact (hillMultiplierSolutions_ne_bot_iff_discriminant hQ hs).mpr ((hw _).mp (he n))

/-- **Periodic eigenvalues** (DLMF 28.29.16 and §28.29(iii)) for real `Q`: every `λ_n`
satisfies `Δ(λ_n) = 2`; Hill's equation (with complex `λ`) has a nontrivial solution of period
`π` iff `λ = λ_n` for some `n`; the counting function is finite; and `λ_n → ∞`. -/
@[dlmf 28.29.E16, dlmf 28.29.iii]
theorem hillPeriodicEigenvalue_spec {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ))) :
    (∀ t : ℝ, {lam : ℝ | lam ≤ t ∧
        hillMultiplierSolutions (fun x => (Q x : ℂ)) lam 1 ≠ ⊥}.Finite) ∧
      (∀ n, hillDiscriminant (fun x => (Q x : ℂ)) (hillPeriodicEigenvalue Q n) = 2) ∧
      (∀ lam : ℂ, hillMultiplierSolutions (fun x => (Q x : ℂ)) lam 1 ≠ ⊥ ↔
        ∃ n, lam = hillPeriodicEigenvalue Q n) ∧
      Tendsto (hillPeriodicEigenvalue Q) atTop atTop := by
  obtain ⟨hfin, hΔ, hcover, hlim⟩ := hillEigenCount_threshold_spec hQ (s := 1) (Or.inl rfl)
  refine ⟨hfin, fun n => ?_, hcover, hlim⟩
  simpa only [hillPeriodicEigenvalue, mul_one] using hΔ n

/-- **Antiperiodic eigenvalues** (DLMF 28.29.17 and §28.29(iii)) for real `Q`: every `μ_n`,
`n ≥ 1`, satisfies `Δ(μ_n) = -2`; Hill's equation has a nontrivial solution with
`w(z + π) = -w(z)` (DLMF: "a solution of period `2π`", meaning antiperiodic) iff `λ = μ_n` for
some `n ≥ 1`; and `μ_n → ∞`. -/
@[dlmf 28.29.E17, dlmf 28.29.iii]
theorem hillAntiperiodicEigenvalue_spec {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) :
    (∀ t : ℝ, {lam : ℝ | lam ≤ t ∧
        hillMultiplierSolutions (fun x => (Q x : ℂ)) lam (-1) ≠ ⊥}.Finite) ∧
      (∀ n, 1 ≤ n → hillDiscriminant (fun x => (Q x : ℂ)) (hillAntiperiodicEigenvalue Q n) = -2) ∧
      (∀ lam : ℂ, hillMultiplierSolutions (fun x => (Q x : ℂ)) lam (-1) ≠ ⊥ ↔
        ∃ n, 1 ≤ n ∧ lam = hillAntiperiodicEigenvalue Q n) ∧
      Tendsto (hillAntiperiodicEigenvalue Q) atTop atTop := by
  obtain ⟨hfin, hΔ, hcover, hlim⟩ := hillEigenCount_threshold_spec hQ (s := -1) (Or.inr rfl)
  refine ⟨hfin, fun n hn => ?_, fun lam => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    simpa only [hillAntiperiodicEigenvalue, mul_neg, mul_one] using hΔ k
  · rw [hcover lam]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by omega, hk⟩
    · rintro ⟨n, hn, h⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨k, h⟩
  · exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-- **Interlacing** of the periodic and antiperiodic eigenvalues (DLMF 28.29.18):
`λ₀ < μ₁ ≤ μ₂ < λ₁ ≤ λ₂ < μ₃ ≤ μ₄ < λ₃ ≤ λ₄ < ⋯`. -/
@[dlmf 28.29.E18]
theorem hill_eigenvalue_interlacing {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ)))
    (k : ℕ) :
    hillPeriodicEigenvalue Q (2 * k) < hillAntiperiodicEigenvalue Q (2 * k + 1) ∧
      hillAntiperiodicEigenvalue Q (2 * k + 1) ≤ hillAntiperiodicEigenvalue Q (2 * k + 2) ∧
      hillAntiperiodicEigenvalue Q (2 * k + 2) < hillPeriodicEigenvalue Q (2 * k + 1) ∧
      hillPeriodicEigenvalue Q (2 * k + 1) ≤ hillPeriodicEigenvalue Q (2 * k + 2) := by
  sorry

/-- **Asymptotics of the antiperiodic eigenvalues** (DLMF 28.29.19–28.29.20): if `Q` has a
continuous second derivative, then with `N = π⁻¹ ∫₀^π Q²`, as `m → ∞`,
`μ_{2m-1} - (2m-1)² - N/(4m)² = o(m⁻²)` and `μ_{2m} - (2m-1)² - N/(4m)² = o(m⁻²)`. -/
@[dlmf 28.29.E19, dlmf 28.29.E20]
theorem hillAntiperiodicEigenvalue_asymptotic {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hQ2 : ContDiff ℝ 2 Q) :
    (fun m : ℕ => hillAntiperiodicEigenvalue Q (2 * m - 1) - (2 * m - 1 : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) ∧
      (fun m : ℕ => hillAntiperiodicEigenvalue Q (2 * m) - (2 * m - 1 : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) := by
  sorry

/-- **Asymptotics of the periodic eigenvalues** (DLMF 28.29.21): if `Q` has a continuous
second derivative, then as `m → ∞`, `λ_{2m-1} - (2m)² - N/(4m)² = o(m⁻²)` and
`λ_{2m} - (2m)² - N/(4m)² = o(m⁻²)`. -/
@[dlmf 28.29.E21]
theorem hillPeriodicEigenvalue_asymptotic {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hQ2 : ContDiff ℝ 2 Q) :
    (fun m : ℕ => hillPeriodicEigenvalue Q (2 * m - 1) - (2 * m : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) ∧
      (fun m : ℕ => hillPeriodicEigenvalue Q (2 * m) - (2 * m : ℝ) ^ 2 -
        hillMeanSquare Q / (4 * m) ^ 2) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) := by
  sorry

/-- **Instability intervals** (DLMF 28.29.22, Hochstadt): if `Q` has `k` continuous
derivatives, then `λ_{2m} - λ_{2m-1} = o(m^{-k})` and `μ_{2m} - μ_{2m-1} = o(m^{-k})` as
`m → ∞`. -/
@[dlmf 28.29.E22]
theorem hill_gap_asymptotic {Q : ℝ → ℝ} (hQ : IsHillPotential (fun x => (Q x : ℂ))) {k : ℕ}
    (hQk : ContDiff ℝ k Q) :
    (fun m : ℕ => hillPeriodicEigenvalue Q (2 * m) - hillPeriodicEigenvalue Q (2 * m - 1))
        =o[atTop] (fun m : ℕ => ((m : ℝ) ^ k)⁻¹) ∧
      (fun m : ℕ => hillAntiperiodicEigenvalue Q (2 * m) -
        hillAntiperiodicEigenvalue Q (2 * m - 1)) =o[atTop] (fun m : ℕ => ((m : ℝ) ^ k)⁻¹) := by
  sorry

end DLMF.Mathieu
