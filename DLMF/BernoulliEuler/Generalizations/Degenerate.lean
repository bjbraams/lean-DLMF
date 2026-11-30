/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Generalizations.HigherOrder
public import DLMF.Combinatorics.Basic.Stirling
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import DLMF.BernoulliEuler.Basic.Polynomials
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import TauCeti.Analysis.Complex.SlitPlane
import DLMFMathlib.Analysis.Complex.ExponentialParameter
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Combinatorics.Stirling.DefinitionsAndSeries
import DLMF.BernoulliEuler.Basic.GeneratingFunctions
import DLMFMathlib.NumberTheory.EulerNumbers
import DLMFMathlib.NumberTheory.BernoulliTaylor

/-!
# Degenerate Bernoulli numbers

The generating function of the degenerate Bernoulli numbers for real `0 < λ < 1/4`
(DLMF 24.16.7) and the correction terms used for the identity 24.16.8 in
`DLMF.BernoulliEuler.Generalizations.DegenerateAndCharacter`.

## Main definitions

* `degenerateBernoulliCorrection`: the coefficients `e₀ = 0`,
  `e_{j+1} = (1/j!) ∑_{m ≤ j} (B_{m+1}/(m+1)) s(j, m) λ^{j-m}`.

## Main results

* `hasSum_degenerateBernoulli_real`: DLMF 24.16.7 for real `0 < λ < 1/4` and real `t`.

## References

* NIST DLMF §24.16; Nörlund (1924), Milne-Thomson (1933), Carlitz (1979), Berndt (1975a).

-/

public noncomputable section

open Polynomial Finset Filter Topology

open scoped Nat Real

namespace DLMF.BernoulliEuler

/-! ### Helpers for 24.16.8: composing `t/(eᵘ-1)` with `u = ln(1+λt)/λ`

For real `0 < λ < 1/4` and real `0 < |t| < 1`, `(1+λt)^{1/λ} = eᵘ` and
`t/(eᵘ-1) = t/u + ∑_{m ≥ 0} t B_{m+1} u^m/(m+1)!`; expanding `u^m = λ^{-m} m! ∑ⱼ s(j,m)(λt)ʲ/j!`
(26.8.8) gives an absolutely convergent double series whose `tⁿ` coefficients are compared with
24.16.7. Agreement for infinitely many `λ` gives the polynomial identity. -/

section Degenerate
open DLMF.Combinatorics

/-- Coefficients of two real power series with the same sum on a punctured neighbourhood of `0`
are equal. -/
lemma coeff_eq_of_hasSum_pow_eventually {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasSum (fun n => a n * t ^ n) (f t))
    (hb : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasSum (fun n => b n * t ^ n) (f t)) : a = b := by
  have hser : ∀ c : ℕ → ℝ, (∀ᶠ t in 𝓝[≠] (0 : ℝ), HasSum (fun n => c n * t ^ n) (f t)) →
      HasFPowerSeriesAt (FormalMultilinearSeries.ofScalars ℝ c).sum
        (FormalMultilinearSeries.ofScalars ℝ c) 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), (FormalMultilinearSeries.ofScalars ℝ c).sum t = f t := by
    intro c hc
    set P := FormalMultilinearSeries.ofScalars ℝ c
    have hsumP : ∀ t : ℝ, P.sum t = ∑' n, c n * t ^ n := fun t => by
      change FormalMultilinearSeries.ofScalarsSum _ t = _
      rw [FormalMultilinearSeries.ofScalars_sum_eq]; simp [smul_eq_mul]
    obtain ⟨t0, ht0, ht00⟩ := (hc.and self_mem_nhdsWithin).exists
    have hrad : ((‖t0‖₊ : NNReal) : ENNReal) ≤ P.radius := by
      refine P.le_radius_of_tendsto (l := 0) ?_
      have := ht0.summable.tendsto_atTop_zero.norm
      simpa [P, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using this
    have hpos : 0 < P.radius := lt_of_lt_of_le (by
      simpa [ENNReal.coe_pos, nnNorm_pos] using ht00) hrad
    refine ⟨(P.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt, ?_⟩
    filter_upwards [hc] with t ht
    rw [hsumP]; exact ht.tsum_eq
  obtain ⟨h1, e1⟩ := hser a ha
  obtain ⟨h2, e2⟩ := hser b hb
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℝ),
      (FormalMultilinearSeries.ofScalars ℝ a).sum z =
        (FormalMultilinearSeries.ofScalars ℝ b).sum z := by
    refine Eventually.frequently ?_
    filter_upwards [e1, e2] with z hz1 hz2
    rw [hz1, hz2]
  have hev := (h1.analyticAt.frequently_eq_iff_eventually_eq h2.analyticAt).mp hfr
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (h1.eq_formalMultilinearSeries_of_eventually h2 hev)

/-- `u/(eᵘ - 1) = ∑ Bₙ uⁿ/n!` for real `0 < |u| < 2π`. -/
private lemma hasSum_bernoulli_mul_pow_div_real {u : ℝ} (hu : |u| < 2 * π) (hu0 : u ≠ 0) :
    HasSum (fun n : ℕ => (bernoulli n : ℝ) * u ^ n / n !) (u / (Real.exp u - 1)) := by
  have h := Complex.hasSum_bernoulli_mul_pow_div (z := (u : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by exact_mod_cast hu0)
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · ext n; push_cast; rfl
  · push_cast; rfl

/-- `∑ |Bₙ| vⁿ/n!` converges for `0 ≤ v < 2π`. -/
private lemma summable_abs_bernoulli_mul_pow_div {v : ℝ} (hv0 : 0 ≤ v) (hv : v < 2 * π) :
    Summable (fun n : ℕ => |(bernoulli n : ℝ)| * v ^ n / n !) := by
  have hsum : ∀ z : ℂ, ‖z‖ < 2 * π →
      Summable (fun n => ((bernoulli n : ℂ) / n !) * z ^ n) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact (hasSum_single 0 (fun n hn => by simp [zero_pow hn])).summable
    · exact ((Complex.hasSum_bernoulli_mul_pow_div hz hz0).congr_fun
        fun n => by ring).summable
  have h := summable_norm_mul_pow_of_summable hsum (z := (v : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hv0])
  refine h.congr fun n => ?_
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv0,
    Complex.norm_natCast, Complex.norm_ratCast]
  ring

/-- `∑ⱼ |s(j, m)| xʲ/j! = (-ln(1-x))^m/m!` for `|x| < 1`. -/
private lemma hasSum_stirlingFirst_mul_pow_div (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ => (Nat.stirlingFirst j m : ℝ) * x ^ j / j !)
      ((-Real.log (1 - x)) ^ m / m !) := by
  have h := hasSum_signedStirlingFirst_div_factorial m (x := -x) (by rwa [abs_neg])
  have h2 := h.mul_left ((-1) ^ m)
  rw [show 1 + -x = 1 - x by ring] at h2
  convert h2 using 1
  · ext j
    rcases lt_or_ge j m with hjm | hjm
    · simp [Nat.stirlingFirst_eq_zero_of_lt hjm, signedStirlingFirst_eq_zero_of_lt hjm]
    · simp only [signedStirlingFirst, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, neg_pow x j]
      obtain ⟨d, rfl⟩ : ∃ d, j = m + d := ⟨j - m, by omega⟩
      rw [Nat.add_sub_cancel_left, pow_add]
      have : ((-1 : ℝ) ^ m) ^ 2 * ((-1) ^ d) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_mul, mul_comm m 2, mul_comm d 2, pow_mul, pow_mul]; simp
      field_simp
      linear_combination (-(Nat.stirlingFirst (m + d) m : ℝ) * x ^ (m + d)) * this
  · rw [neg_pow]; ring

/-- `|ln(1+y)| ≤ |y|/(1-|y|)` for `|y| < 1`. -/
private lemma abs_log_one_add_le {y : ℝ} (hy : |y| < 1) : |Real.log (1 + y)| ≤ |y| / (1 - |y|) := by
  have h1 : 0 < 1 + y := by linarith [neg_abs_le y]
  have h2 : 0 < 1 - |y| := by linarith
  have hup := Real.log_le_sub_one_of_pos h1
  have hlo := Real.one_sub_inv_le_log_of_pos h1
  rw [abs_le]
  constructor
  · refine le_trans ?_ hlo
    have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
    rw [e]
    rcases le_or_gt 0 y with hy0 | hy0
    · have : 0 ≤ y / (1 + y) := div_nonneg hy0 h1.le
      have : 0 ≤ |y| / (1 - |y|) := div_nonneg (abs_nonneg _) h2.le
      linarith
    · rw [abs_of_neg hy0, show 1 - -y = 1 + y by ring, neg_div, neg_neg]
  · refine hup.trans ?_
    rw [le_div_iff₀ h2]
    nlinarith [le_abs_self y, abs_nonneg y]

/-- `0 ≤ -ln(1-x) ≤ x/(1-x)` for `0 ≤ x < 1`. -/
private lemma neg_log_one_sub_nonneg_and_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    0 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  refine ⟨neg_nonneg.mpr (Real.log_nonpos h1.le (by linarith)), ?_⟩
  have hlo := Real.one_sub_inv_le_log_of_pos h1
  rw [inv_eq_one_div, one_sub_div h1.ne'] at hlo
  rw [show x / (1 - x) = -((1 - x - 1) / (1 - x)) by ring]
  linarith

/-- The coefficients `e₀ = 0`, `e_{j+1} = (1/j!) ∑_{m ≤ j} (B_{m+1}/(m+1)) s(j, m) λ^{j-m}`. -/
@[expose]
noncomputable def degenerateBernoulliCorrection (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (∑ m ∈ range (j + 1), (bernoulli (m + 1) : ℝ) / (m + 1) *
      (signedStirlingFirst j m : ℝ) * l ^ (j - m)) / j !

/-- For `0 < λ < 1/4` and `0 < |t| < 1`, with `u = ln(1+λt)/λ`,
`t/(eᵘ - 1) = ∑ₙ (bₙ λⁿ + eₙ) tⁿ`. -/
lemma hasSum_bernoulliSecondKind_add_correction {l : ℝ} (hl0 : 0 < l) (hl : l < 1 / 4)
    {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ =>
        ((bernoulliSecondKind n : ℝ) * l ^ n + degenerateBernoulliCorrection l n) * t ^ n)
      (t / (Real.exp (Real.log (1 + l * t) / l) - 1)) := by
  have hl' : l ≠ 0 := hl0.ne'
  set y := l * t with hy
  have hyabs : |y| = l * |t| := by rw [hy, abs_mul, abs_of_pos hl0]
  have hy4 : |y| < 1 / 4 := by
    rw [hyabs]; nlinarith [abs_nonneg t]
  have hy1 : |y| < 1 := by linarith
  have hy0 : y ≠ 0 := mul_ne_zero hl0.ne' ht0
  have hyp : 0 < |y| := abs_pos.mpr hy0
  have h1y : 0 < 1 + y := by linarith [neg_abs_le y]
  set L := Real.log (1 + y) with hLdef
  have hL0 : L ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h1y (by
    intro h; exact hy0 (by linarith))
  set u := L / l with hu
  have hu0 : u ≠ 0 := div_ne_zero hL0 hl0.ne'
  have hpi : (4 : ℝ) / 3 < 2 * π := by linarith [Real.pi_gt_three]
  have hd : (3 : ℝ) / 4 < 1 - |y| := by linarith
  have hut : |t| / (1 - |y|) < 4 / 3 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [abs_nonneg t]
  have hu2 : |u| < 2 * π := by
    rw [hu, abs_div, abs_of_pos hl0, div_lt_iff₀ hl0]
    have := abs_log_one_add_le hy1
    have h3 : |y| / (1 - |y|) = l * (|t| / (1 - |y|)) := by rw [hyabs]; ring
    rw [h3] at this
    nlinarith
  set W := -Real.log (1 - |y|) with hW
  obtain ⟨hW0, hW1⟩ := neg_log_one_sub_nonneg_and_le (abs_nonneg y) hy1
  have hWp : 0 < W := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  set V := W / l with hV
  have hVp : 0 < V := div_pos hWp hl0
  have hV2 : V < 2 * π := by
    rw [hV, div_lt_iff₀ hl0]
    have h3 : |y| / (1 - |y|) = l * (|t| / (1 - |y|)) := by rw [hyabs]; ring
    rw [h3] at hW1
    nlinarith
  -- the double family
  set c : ℕ → ℝ := fun m => (bernoulli (m + 1) : ℝ) / (m + 1) with hc
  set F : ℕ × ℕ → ℝ := fun p => t * c p.1 / l ^ p.1 *
    ((signedStirlingFirst p.2 p.1 : ℝ) * y ^ p.2 / p.2 !) with hF
  have habsrow : ∀ m : ℕ, HasSum (fun j => |F (m, j)|) (|t| * |c m| / l ^ m * (W ^ m / m !)) := by
    intro m
    have h := (hasSum_stirlingFirst_mul_pow_div m (x := |y|) (by rwa [abs_abs])).mul_left
      (|t| * |c m| / l ^ m)
    refine h.congr_fun fun j => ?_
    simp only [hF, abs_mul, abs_div, abs_pow, abs_of_pos hl0, Nat.abs_cast]
    congr 2
    have e : ((Nat.stirlingFirst j m : ℕ) : ℝ) = |(signedStirlingFirst j m : ℝ)| := by
      rw [signedStirlingFirst]; push_cast
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    rw [e]
  have hrowsum : Summable fun m : ℕ => |t| * |c m| / l ^ m * (W ^ m / m !) := by
    have h0 := summable_abs_bernoulli_mul_pow_div hVp.le hV2
    have h1 := ((summable_nat_add_iff 1).mpr h0).mul_left (|t| / V)
    refine h1.congr fun m => ?_
    simp only [hc, abs_div, Nat.factorial_succ]
    rw [show W = V * l by rw [hV]; field_simp]
    have : |((m : ℝ) + 1)| = m + 1 := abs_of_pos (by positivity)
    rw [this]
    push_cast
    field_simp
    ring
  have hFabs : Summable fun p : ℕ × ℕ => |F p| := by
    refine (summable_prod_of_nonneg fun _ => abs_nonneg _).mpr
      ⟨fun m => (habsrow m).summable, ?_⟩
    simp_rw [fun m => (habsrow m).tsum_eq]
    exact hrowsum
  have hFs : Summable F := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hFabs)
  -- row sums
  have hrow : ∀ m : ℕ, HasSum (fun j => F (m, j)) (t * c m / l ^ m * (L ^ m / m !)) := by
    intro m
    have h := (hasSum_signedStirlingFirst_div_factorial m (x := y) hy1).mul_left
      (t * c m / l ^ m)
    exact h
  have hR := hFs.hasSum.prod_fiberwise hrow
  have hBer := (hasSum_nat_add_iff' 1).mpr (hasSum_bernoulli_mul_pow_div_real hu2 hu0)
  have hBer2 := hBer.mul_left (t / u)
  have hS : ∑' p, F p = t / u * (u / (Real.exp u - 1) - 1) := by
    refine hR.unique (hBer2.congr_fun fun m => ?_) |>.trans ?_
    · simp only [hc, hu, Nat.factorial_succ, div_pow]
      push_cast
      field_simp
      ring
    · simp
  -- column sums
  have hC := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hFs.hasSum
  have hcol : ∀ j : ℕ, HasSum (fun m => F (m, j)) (∑ m ∈ range (j + 1), F (m, j)) := by
    intro j
    exact hasSum_sum_of_ne_finset_zero fun m hm => by
      rw [hF]; dsimp only
      rw [signedStirlingFirst_eq_zero_of_lt (by simp at hm; omega)]; simp
  have hC2 := hC.prod_fiberwise fun j => hcol j
  have hGj : ∀ j : ℕ, ∑ m ∈ range (j + 1), F (m, j) = degenerateBernoulliCorrection l (j + 1) *
      t ^ (j + 1) := by
    intro j
    simp only [degenerateBernoulliCorrection, sum_div, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := by simp at hm; omega
    simp only [hF, hc, hy]
    obtain ⟨d, rfl⟩ : ∃ d, j = m + d := ⟨j - m, by omega⟩
    rw [Nat.add_sub_cancel_left]
    field_simp
    ring
  simp_rw [hGj] at hC2
  have hE : HasSum (fun n => degenerateBernoulliCorrection l n * t ^ n) (∑' p, F p) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [degenerateBernoulliCorrection] using hC2
  -- second kind
  have hb2 := hasSum_bernoulliSecondKind (t := (y : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by exact_mod_cast hy0)
  rw [show (1 : ℂ) + (y : ℂ) = ((1 + y : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log h1y.le] at hb2
  have hb3 : HasSum (fun n : ℕ => (bernoulliSecondKind n : ℝ) * l ^ n * t ^ n) (t / u) := by
    rw [← Complex.hasSum_ofReal]
    convert hb2 using 1
    · ext n; simp only [hy, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ratCast,
        mul_pow]; ring
    · simp only [hu, hLdef, hy, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv,
        mul_inv, inv_inv]; ring
  have htot := hb3.add hE
  rw [hS] at htot
  convert htot using 1
  · ext n; ring
  · have e : t / u * (u / (Real.exp u - 1)) = t / (Real.exp u - 1) := by
      rw [div_mul_div_comm, mul_comm t u, mul_div_mul_left _ _ hu0]
    rw [mul_sub, e]; ring

/-- 24.16.7 restricted to real `0 < λ` and real `t`. -/
lemma hasSum_degenerateBernoulli_real {l : ℝ} (hl0 : 0 < l) (hl : l < 1 / 4) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasSum (fun n : ℕ => aeval l (degenerateBernoulli n) / n ! * t ^ n)
      (t / (Real.exp (Real.log (1 + l * t) / l) - 1)) := by
  have h := hasSum_degenerateBernoulli (lam := (l : ℂ)) (by exact_mod_cast hl0.ne')
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using Complex.tendsto_ofReal_nhdsNE 0
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [hT.eventually h, hball] with t ht ht1
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1
  have h1 : 0 < 1 + l * t := by
    have : |l * t| < 1 := by
      rw [abs_mul, abs_of_pos hl0]; nlinarith [abs_nonneg t]
    linarith [neg_abs_le (l * t)]
  rw [← Complex.hasSum_ofReal]
  convert ht using 1
  · ext n
    have := aeval_algebraMap_apply ℂ l (degenerateBernoulli n)
    simp only [Complex.coe_algebraMap] at this
    push_cast
    rw [this]; ring
  · rw [show (1 : ℂ) + (l : ℂ) * (t : ℂ) = ((1 + l * t : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / (l : ℂ) = ((1 / l : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1.le, Real.rpow_def_of_pos h1]
    push_cast
    ring_nf

/-- The reindexing of the Bernoulli–Stirling sum in 24.16.8. -/
lemma sum_bernoulli_stirlingFirst_reindex {j : ℕ} (hj : 1 ≤ j) (l : ℝ) :
    ∑ k ∈ Icc 1 ((j + 1) / 2), ((j : ℝ) + 1) / (2 * k) * (bernoulli (2 * k) : ℝ) *
        ((-1) ^ (j + 1 - 2 * k) * (Nat.stirlingFirst j (2 * k - 1) : ℝ)) * l ^ (j + 1 - 2 * k) =
      ((j : ℝ) + 1) * ∑ m ∈ range (j + 1), (bernoulli (m + 1) : ℝ) / (m + 1) *
        (signedStirlingFirst j m : ℝ) * l ^ (j - m) := by
  set g : ℕ → ℝ := fun m => (bernoulli (m + 1) : ℝ) / (m + 1) *
    (signedStirlingFirst j m : ℝ) * l ^ (j - m) with hg
  have hinj : Set.InjOn (fun k : ℕ => 2 * k - 1) (Icc 1 ((j + 1) / 2) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    simp only at hab
    omega
  have hsub : (Icc 1 ((j + 1) / 2)).image (fun k : ℕ => 2 * k - 1) ⊆ range (j + 1) := by
    intro m hm
    simp only [mem_image, mem_Icc] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    simp only [mem_range]; omega
  rw [← sum_subset hsub, sum_image hinj, mul_sum]
  · refine sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have e2 : j - (2 * k + 1) = j + 1 - 2 * (k + 1) := by omega
    simp only [e1, e2, signedStirlingFirst]
    push_cast
    ring_nf
  · intro m hm hnot
    simp only [mem_range] at hm
    simp only [mem_image, mem_Icc, not_exists, not_and] at hnot
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp [signedStirlingFirst, Nat.stirlingFirst_succ_zero]
    · have hodd : Odd (m + 1) := by
        rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | h
        · exact (hnot r (by omega) (by omega)).elim
        · exact h
      simp [bernoulli_eq_zero_of_odd hodd (by omega)]

end Degenerate

end DLMF.BernoulliEuler

end
