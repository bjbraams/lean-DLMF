/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Theta.Basic.Analytic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Order.Filter.AtTopBot.Interval
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy

/-!
# Joint theta convergence and the angular heat equation

Temme, *Special Functions* (1996), Chapter 12, equation (12.29), pages 324–325,
synopsis TEM-12-11. The joint domain is the amplitude plane times the upper half-plane.
The angular normalization gives the heat coefficient `-i*pi/4`.
Joint analyticity uses Mathlib's joint theta derivative and TauCeti's
`DifferentiableOn.analyticOnNhd_of_finiteDimensional`.
-/

public noncomputable section

open Complex Filter Set DLMF.Elliptic
open scoped Real Topology

namespace DLMF.Theta

/-- The two exponential terms in a half-integral theta summand are odd-index Gaussian terms. -/
private lemma half_theta_exponential_eq (n : ℕ) (z τ : ℂ) :
    exp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * exp (((2 : ℂ) * n + 1) * z * I) =
      jacobiTheta₂_term (2 * n + 1) (z / (2 * π)) (τ / 4) := by
  rw [jacobiTheta₂_term, ← exp_add]
  congr 1
  push_cast
  field_simp [DLMF.Elliptic.pi_ne_zero']
  ring

/-- Gaussian bounds for the sine and cosine summands, uniformly on amplitude strips. -/
private lemma norm_half_theta_terms_le (n : ℕ) {z τ : ℂ} {R T : ℝ}
    (hT : 0 < T) (hz : |z.im| ≤ R) (hτ : T ≤ τ.im) :
    ‖2 * (-1 : ℂ) ^ n * exp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
        sin ((2 * n + 1) * z)‖ ≤
      2 * Real.exp (-π * (T / 4 * (2 * n + 1 : ℤ) ^ 2 -
        2 * (R / (2 * π)) * |(2 * n + 1 : ℤ)|)) ∧
    ‖2 * exp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
        cos ((2 * n + 1) * z)‖ ≤
      2 * Real.exp (-π * (T / 4 * (2 * n + 1 : ℤ) ^ 2 -
        2 * (R / (2 * π)) * |(2 * n + 1 : ℤ)|)) := by
  have hz' : |(z / (2 * π)).im| ≤ R / (2 * π) := by
    simp only [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
    exact div_le_div_of_nonneg_right hz (by positivity)
  have hnz : |((-z / (2 * π)).im)| ≤ R / (2 * π) := by
    simpa only [neg_div, neg_im, abs_neg] using hz'
  have hτ' : T / 4 ≤ (τ / 4).im := by
    simpa only [Complex.div_ofNat_im] using
      div_le_div_of_nonneg_right hτ (by norm_num : 0 ≤ (4 : ℝ))
  have hp := norm_jacobiTheta₂_term_le (div_pos hT (by norm_num)) hz' hτ' (2 * n + 1)
  have hm := norm_jacobiTheta₂_term_le (div_pos hT (by norm_num)) hnz hτ' (2 * n + 1)
  have hs : 2 * (-1 : ℂ) ^ n * exp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
      sin ((2 * n + 1) * z) = (-I * (-1 : ℂ) ^ n) *
        (jacobiTheta₂_term (2 * n + 1) (z / (2 * π)) (τ / 4) -
          jacobiTheta₂_term (2 * n + 1) (-z / (2 * π)) (τ / 4)) := by
    rw [← half_theta_exponential_eq n z τ, ← half_theta_exponential_eq n (-z) τ, sin]
    ring_nf
  have hc : 2 * exp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
      cos ((2 * n + 1) * z) =
        jacobiTheta₂_term (2 * n + 1) (z / (2 * π)) (τ / 4) +
          jacobiTheta₂_term (2 * n + 1) (-z / (2 * π)) (τ / 4) := by
    rw [← half_theta_exponential_eq n z τ, ← half_theta_exponential_eq n (-z) τ, cos]
    ring_nf
  constructor
  · rw [hs, norm_mul]
    simp only [norm_neg, norm_mul, norm_I, norm_pow, norm_one, one_pow, one_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [hc]
    exact (norm_add_le _ _).trans (by linarith)

/-- All four Fourier series converge locally uniformly in the amplitude and lattice
parameter together. Powers of the nome are represented by their specified tau exponential.
Temme (12.29), synopsis TEM-12-11. -/
theorem tendstoLocallyUniformlyOn_jacobiThetaTau_series :
    TendstoLocallyUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ =>
      ∑ n ∈ Finset.range N, 2 * (-1 : ℂ) ^ n *
        exp (π * I * p.2 * ((n : ℂ) + 1 / 2) ^ 2) * sin ((2 * n + 1) * p.1))
      (fun p : ℂ × ℂ => jacobiThetaOneTau p.1 p.2) atTop {p | 0 < p.2.im} ∧
    TendstoLocallyUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ =>
      ∑ n ∈ Finset.range N, 2 * exp (π * I * p.2 * ((n : ℂ) + 1 / 2) ^ 2) *
        cos ((2 * n + 1) * p.1))
      (fun p : ℂ × ℂ => jacobiThetaTwoTau p.1 p.2) atTop {p | 0 < p.2.im} ∧
    TendstoLocallyUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ =>
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        exp (π * I * p.2 * (n : ℂ) ^ 2 + 2 * I * n * p.1))
      (fun p : ℂ × ℂ => jacobiThetaThreeTau p.1 p.2) atTop {p | 0 < p.2.im} ∧
    TendstoLocallyUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ =>
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ n *
        exp (π * I * p.2 * (n : ℂ) ^ 2 + 2 * I * n * p.1))
      (fun p : ℂ × ℂ => jacobiThetaFourTau p.1 p.2) atTop {p | 0 < p.2.im} := by
  have hlocal (F : ℕ → (ℂ × ℂ) → ℂ) (f : (ℂ × ℂ) → ℂ)
      (h : ∀ (R T : ℝ), 0 < T → TendstoUniformlyOn F f atTop
        {p : ℂ × ℂ | |p.1.im| < R ∧ T < p.2.im}) :
      TendstoLocallyUniformlyOn F f atTop {p | 0 < p.2.im} := by
    intro u hu p hp
    let V : Set (ℂ × ℂ) := {q | |q.1.im| < |p.1.im| + 1 ∧ p.2.im / 2 < q.2.im}
    have hV : V ∈ 𝓝[{p : ℂ × ℂ | 0 < p.2.im}] p := by
      apply mem_nhdsWithin_of_mem_nhds
      apply IsOpen.mem_nhds
      · exact (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst))
          continuous_const).inter
            (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
      · exact ⟨lt_add_one _, half_lt_self hp⟩
    exact ⟨V, hV, h (|p.1.im| + 1) (p.2.im / 2) (half_pos hp) u hu⟩
  have hodd (R : ℝ) {T : ℝ} (hT : 0 < T) :
      Summable (fun n : ℕ => 2 * Real.exp (-π *
        (T / 4 * (2 * n + 1 : ℤ) ^ 2 - 2 * (R / (2 * π)) * |(2 * n + 1 : ℤ)|))) := by
    have hi : Function.Injective (fun n : ℕ => (2 * n + 1 : ℤ)) := by
      intro m n hmn
      dsimp only at hmn
      omega
    simpa only [Function.comp_apply, pow_zero, one_mul] using
      ((summable_pow_mul_jacobiTheta₂_term_bound (R / (2 * π))
        (div_pos hT (by norm_num)) 0).comp_injective hi).mul_left 2
  have hb (R : ℝ) {T : ℝ} (hT : 0 < T) :
      Summable (fun n : ℤ => Real.exp (-π * (T * n ^ 2 - 2 * (R / π) * |n|))) := by
    simpa only [pow_zero, one_mul] using
      summable_pow_mul_jacobiTheta₂_term_bound (R / π) hT 0
  have hn (R T : ℝ) (hT : 0 < T) (n : ℤ) (p : ℂ × ℂ)
      (hp : |p.1.im| < R ∧ T < p.2.im) :
      ‖exp (π * I * p.2 * (n : ℂ) ^ 2 + 2 * I * n * p.1)‖ ≤
        Real.exp (-π * (T * n ^ 2 - 2 * (R / π) * |n|)) := by
    have hz : |(p.1 / π).im| ≤ R / π := by
      simp only [Complex.div_ofReal_im, abs_div, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right hp.1.le Real.pi_pos.le
    convert norm_jacobiTheta₂_term_le hT hz hp.2.le n using 1
    congr 1
    rw [jacobiTheta₂_term]
    congr 1
    field_simp [DLMF.Elliptic.pi_ne_zero']
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hlocal
    intro R T hT
    refine (tendstoUniformlyOn_tsum_nat (s := {p : ℂ × ℂ | |p.1.im| < R ∧ T < p.2.im})
      (hodd R hT) (fun n p hp =>
      (norm_half_theta_terms_le n hT hp.1.le hp.2.le).1)).congr_right ?_
    intro p hp
    exact (jacobiThetaOneTau_hasSum_sin p.1 (hT.trans hp.2)).tsum_eq
  · apply hlocal
    intro R T hT
    refine (tendstoUniformlyOn_tsum_nat (s := {p : ℂ × ℂ | |p.1.im| < R ∧ T < p.2.im})
      (hodd R hT) (fun n p hp =>
      (norm_half_theta_terms_le n hT hp.1.le hp.2.le).2)).congr_right ?_
    intro p hp
    exact (jacobiThetaTwoTau_hasSum_cos p.1 (hT.trans hp.2)).tsum_eq
  · apply hlocal
    intro R T hT
    have hf := tendstoUniformlyOn_tsum
      (s := {p : ℂ × ℂ | |p.1.im| < R ∧ T < p.2.im}) (hb R hT) (hn R T hT)
    have hc := fun u hu => Finset.tendsto_Icc_neg.eventually (hf u hu)
    apply TendstoUniformlyOn.congr_right hc
    intro p hp
    apply HasSum.tsum_eq
    convert hasSum_jacobiThetaThreeTau p.1 (hT.trans hp.2) using 2 with n
    congr 1
    ring
  · apply hlocal
    intro R T hT
    have hnf (n : ℤ) (p : ℂ × ℂ) (hp : |p.1.im| < R ∧ T < p.2.im) :
        ‖(-1 : ℂ) ^ n * exp (π * I * p.2 * (n : ℂ) ^ 2 + 2 * I * n * p.1)‖ ≤
          Real.exp (-π * (T * n ^ 2 - 2 * (R / π) * |n|)) := by
      simpa only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul] using
        hn R T hT n p hp
    have hf := tendstoUniformlyOn_tsum
      (s := {p : ℂ × ℂ | |p.1.im| < R ∧ T < p.2.im}) (hb R hT) hnf
    have hc := fun u hu => Finset.tendsto_Icc_neg.eventually (hf u hu)
    apply TendstoUniformlyOn.congr_right hc
    intro p hp
    dsimp only
    rw [jacobiThetaFourTau_eq_tsum]
    apply tsum_congr
    intro n
    congr 1
    congr 1
    ring


/-- The theta functions are jointly analytic on the amplitude plane times the upper
half-plane. Temme (12.29), synopsis TEM-12-11. -/
theorem analyticOnNhd_jacobiThetaTau_joint (j : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => jacobiThetaTau j p.1 p.2) {p | 0 < p.2.im} := by
  have hU : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  have h3 : DifferentiableOn ℂ (fun p : ℂ × ℂ => jacobiThetaThreeTau p.1 p.2)
      {p | 0 < p.2.im} := by
    intro p hp
    have hm : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.1 / π, q.2)) p := by fun_prop
    exact (DifferentiableAt.comp (𝕜 := ℂ) p
      (g := fun q : ℂ × ℂ => jacobiTheta₂ q.1 q.2)
      (f := fun q : ℂ × ℂ => (q.1 / π, q.2))
      (hasFDerivAt_jacobiTheta₂ (p.1 / π) hp).differentiableAt hm).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ => jacobiThetaTwoTau p.1 p.2)
      {p | 0 < p.2.im} := by
    intro p hp
    have hm : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.1 + π * q.2 / 2, q.2)) p := by
      fun_prop
    have hd := (h3.differentiableAt
      (hU.mem_nhds (x := (p.1 + π * p.2 / 2, p.2)) hp)).comp p hm
    have he : DifferentiableAt ℂ
        (fun q : ℂ × ℂ => exp (π * I * q.2 / 4 + I * q.1)) p := by fun_prop
    exact (he.mul hd).differentiableWithinAt
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ hU
  rcases j with _ | _ | _ | _ | _ | j
  · exact differentiableOn_const 0
  · intro p hp
    have hm : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.1 + π / 2, q.2)) p := by fun_prop
    exact ((h2.differentiableAt
      (hU.mem_nhds (x := (p.1 + π / 2, p.2)) hp)).comp p hm).neg.differentiableWithinAt
  · exact h2
  · exact h3
  · intro p hp
    have hm : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.1 + π / 2, q.2)) p := by fun_prop
    exact ((h3.differentiableAt
      (hU.mem_nhds (x := (p.1 + π / 2, p.2)) hp)).comp p hm).differentiableWithinAt
  · exact differentiableOn_const 0

/-- A shifted theta exponential has a Gaussian majorant on amplitude and lattice strips. -/
private lemma norm_shifted_theta_exponential_le (a : ℝ) (n : ℤ) {z τ : ℂ} {R T : ℝ}
    (hT : 0 < T) (hz : |z.im| ≤ R) (hτ : T ≤ τ.im) :
    ‖exp (π * I * τ * ((n : ℂ) + a) ^ 2 + 2 * I * ((n : ℂ) + a) * z)‖ ≤
      Real.exp (2 * R * |a|) *
        Real.exp (-π * (T * n ^ 2 - 2 * (T * |a| + R / π) * |n|)) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hz
  have hre : (π * I * τ * ((n : ℂ) + a) ^ 2 +
      2 * I * ((n : ℂ) + a) * z).re =
        -π * τ.im * ((n : ℝ) + a) ^ 2 - 2 * ((n : ℝ) + a) * z.im := by
    have hn : ((n : ℂ) + a) = (((n : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
    rw [hn, ← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero,
      zero_sub, mul_one, zero_add, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hprod : -((n : ℝ) + a) * z.im ≤ |(n : ℝ) + a| * R := by
    calc
      _ ≤ |((n : ℝ) + a) * z.im| := by
        simpa only [neg_mul] using (neg_le_abs (((n : ℝ) + a) * z.im))
      _ = |(n : ℝ) + a| * |z.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hna : -((n : ℝ) * a) ≤ |(n : ℝ)| * |a| := by
    simpa only [abs_mul] using neg_le_abs ((n : ℝ) * a)
  have hsum := abs_add_le (n : ℝ) a
  have hq := mul_le_mul_of_nonneg_right hτ (sq_nonneg ((n : ℝ) + a))
  have ha2 := sq_nonneg a
  have hc : -π * (T * (n : ℝ) ^ 2 - 2 * (T * |a| + R / π) * |(n : ℝ)|) =
      -π * T * (n : ℝ) ^ 2 + 2 * (π * T * |a| + R) * |(n : ℝ)| := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [norm_exp, hre, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR),
    mul_le_mul_of_nonneg_left hna (by positivity : 0 ≤ 2 * π * T),
    mul_nonneg (by positivity : 0 ≤ π * T) ha2,
    mul_le_mul_of_nonneg_left hq Real.pi_pos.le]

/-- The heat equation for a theta series with a real first characteristic and bounded phases. -/
private lemma shifted_theta_series_heat (a : ℝ) (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun σ => ∑' n : ℤ, c n *
      exp (π * I * σ * ((n : ℂ) + a) ^ 2 + 2 * I * ((n : ℂ) + a) * z)) τ =
      -I * π / 4 * iteratedDeriv 2 (fun w => ∑' n : ℤ, c n *
        exp (π * I * τ * ((n : ℂ) + a) ^ 2 + 2 * I * ((n : ℂ) + a) * w)) z := by
  let F : ℤ → ℂ → ℂ → ℂ := fun n w σ => c n *
    exp (π * I * σ * ((n : ℂ) + a) ^ 2 + 2 * I * ((n : ℂ) + a) * w)
  let B (R T : ℝ) (n : ℤ) := Real.exp (2 * R * |a|) *
    Real.exp (-π * (T * n ^ 2 - 2 * (T * |a| + R / π) * |n|))
  have hB (R : ℝ) {T : ℝ} (hT : 0 < T) : Summable (B R T) := by
    simpa only [B, pow_zero, one_mul] using
      (summable_pow_mul_jacobiTheta₂_term_bound (T * |a| + R / π) hT 0).mul_left
        (Real.exp (2 * R * |a|))
  have hbound (R T : ℝ) (hT : 0 < T) (n : ℤ) (w σ : ℂ)
      (hw : |w.im| ≤ R) (hσ : T ≤ σ.im) : ‖F n w σ‖ ≤ B R T n := by
    dsimp only [F]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans
      (norm_shifted_theta_exponential_le a n hT hw hσ)
  have hDz := Complex.iteratedDeriv_tsum_of_locally_dominated isOpen_univ
    (f := fun n w => F n w τ) (fun n => by dsimp only [F]; fun_prop)
    (fun w _ => ⟨{v : ℂ | |v.im| < |w.im| + 1},
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds
        (lt_add_one _), B (|w.im| + 1) τ.im, hB _ hτ,
      fun n v hv => hbound _ _ hτ n v τ hv.le le_rfl⟩) 2 (mem_univ z)
  have hDτ := Complex.iteratedDeriv_tsum_of_locally_dominated
    (isOpen_lt continuous_const continuous_im) (f := fun n σ => F n z σ)
    (fun n => by dsimp only [F]; fun_prop)
    (fun σ hσ => ⟨{v : ℂ | σ.im / 2 < v.im},
      (isOpen_lt continuous_const continuous_im).mem_nhds (half_lt_self hσ),
      B |z.im| (σ.im / 2), hB _ (half_pos hσ),
      fun n v hv => hbound _ _ (half_pos hσ) n z v le_rfl hv.le⟩) 1 hτ
  simp only [iteratedDeriv_one] at hDτ
  rw [hDτ, hDz, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hdf : ∀ w σ : ℂ, deriv (F n w) σ =
      c n * (exp (π * I * σ * ((n : ℂ) + a) ^ 2 +
        2 * I * ((n : ℂ) + a) * w) * (π * I * ((n : ℂ) + a) ^ 2)) := by
    intro w σ
    simpa only [F, id_eq, mul_one] using (((((hasDerivAt_id σ).const_mul (π * I)).mul_const
      (((n : ℂ) + a) ^ 2)).add_const
        (2 * I * ((n : ℂ) + a) * w)).cexp.const_mul (c n)).deriv
  have heq : (fun w => F n w τ) = fun w =>
      (c n * exp (π * I * τ * ((n : ℂ) + a) ^ 2)) *
        exp ((2 * I * ((n : ℂ) + a)) * w) := by
    funext w
    simp only [F, exp_add]
    ring
  rw [hdf, heq, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp only [exp_add]
  have hi3 : (I : ℂ) ^ 3 = -I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, I_sq]
    ring
  ring_nf
  rw [hi3]
  ring

/-- The tau derivative and the second angular-amplitude derivative satisfy the theta
heat equation. Temme (12.29), synopsis TEM-12-11. -/
theorem deriv_jacobiThetaTau_tau (j : ℕ) (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (jacobiThetaTau j z) τ =
      -I * π / 4 * iteratedDeriv 2 (fun w => jacobiThetaTau j w τ) z := by
  have heta : deriv (jacobiThetaTau j z) τ = deriv (fun σ => jacobiThetaTau j z σ) τ := rfl
  rw [heta]
  have h3 (w σ : ℂ) : jacobiThetaThreeTau w σ =
      ∑' n : ℤ, exp (π * I * σ * (n : ℂ) ^ 2 + 2 * I * n * w) := by
    rw [jacobiThetaThreeTau_eq_tsum]
    apply tsum_congr
    intro n
    congr 1
    ring
  have h4 (w σ : ℂ) : jacobiThetaFourTau w σ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * exp (π * I * σ * (n : ℂ) ^ 2 + 2 * I * n * w) := by
    rw [jacobiThetaFourTau_eq_tsum]
    apply tsum_congr
    intro n
    congr 1
    congr 1
    ring
  have h2 (w σ : ℂ) : jacobiThetaTwoTau w σ =
      ∑' n : ℤ, exp (π * I * σ * ((n : ℂ) + 1 / 2) ^ 2 +
        2 * I * ((n : ℂ) + 1 / 2) * w) := by
    rw [jacobiThetaTwoTau_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [exp_zpow_eq_exp_intCast_mul, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have h1 (w σ : ℂ) : jacobiThetaOneTau w σ =
      ∑' n : ℤ, (-I * (-1 : ℂ) ^ n) * exp (π * I * σ * ((n : ℂ) + 1 / 2) ^ 2 +
        2 * I * ((n : ℂ) + 1 / 2) * w) := by
    rw [jacobiThetaOneTau_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [exp_zpow_eq_exp_intCast_mul]
    have he : exp (π * I * σ / 4) * exp ((n * (n + 1) : ℤ) * (π * I * σ)) *
        exp ((2 * n + 1) * I * w) =
        exp (π * I * σ * ((n : ℂ) + 1 / 2) ^ 2 + 2 * I * ((n : ℂ) + 1 / 2) * w) := by
      rw [← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    linear_combination (-I * (-1 : ℂ) ^ n) * he
  rcases j with _ | _ | _ | _ | _ | j
  · simp [jacobiThetaTau]
  · simp only [jacobiThetaTau]
    have h := shifted_theta_series_heat (1 / 2) (fun n => -I * (-1 : ℂ) ^ n)
      (fun n => by simp) z hτ
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
    simpa only [← h1] using h
  · simp only [jacobiThetaTau]
    have h := shifted_theta_series_heat (1 / 2) (fun _ => (1 : ℂ)) (by simp) z hτ
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul] at h
    simpa only [← h2] using h
  · simp only [jacobiThetaTau]
    have h := shifted_theta_series_heat 0 (fun _ => (1 : ℂ)) (by simp) z hτ
    simp only [Complex.ofReal_zero, add_zero, one_mul] at h
    simpa only [← h3] using h
  · simp only [jacobiThetaTau]
    have h := shifted_theta_series_heat 0 (fun n => (-1 : ℂ) ^ n) (by simp) z hτ
    simp only [Complex.ofReal_zero, add_zero] at h
    simpa only [← h4] using h
  · simp [jacobiThetaTau]


end DLMF.Theta
