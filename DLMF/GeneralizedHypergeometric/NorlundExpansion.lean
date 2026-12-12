/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Nørlund's expansion in terminating generalized hypergeometric functions

DLMF 16.10.2 is a weighted binomial transform at the auxiliary variable `t = z / (z - 1)`.
Absolute summability identifies the coefficients near zero. The fractional argument maps
the full auxiliary disk to the principal cut plane, so Cauchy's Taylor theorem gives
convergence throughout the disk and therefore in the prescribed half-plane of `z`.
-/

public noncomputable section

open Complex Filter Finset Set FormalMultilinearSeries
open scoped ENNReal Nat NNReal Topology

namespace DLMF.Hypergeometric

/-- Pochhammer quotient defining the Nørlund moments. -/
private def norlundMoment (A B : Multiset ℂ) (n : ℕ) : ℂ :=
  pochhammerProduct A n / pochhammerProduct B n

/-- Nørlund coefficient given by a truncated hypergeometric series. -/
private def norlundCoeff (a : ℂ) (A B : Multiset ℂ) (ζ : ℂ) (k : ℕ) : ℂ :=
  pochhammer a k / k.factorial * generalizedHypergeometricTruncated k ((-k : ℂ) ::ₘ A) B ζ

/-- Double summand in the Nørlund generating series. -/
private def norlundDouble (a : ℂ) (A B : Multiset ℂ) (ζ t : ℂ) (kn : ℕ × ℕ) : ℂ :=
  norlundMoment A B kn.2 * (-ζ) ^ kn.2 * (kn.1.choose kn.2 : ℂ) *
    (pochhammer a kn.1 / kn.1.factorial) * t ^ kn.1

/-- Multiplication formula for Nørlund moments. -/
private theorem norlundMoment_mul (a : ℂ) (A B : Multiset ℂ) (n : ℕ) :
    norlundMoment A B n * (pochhammer a n / n.factorial) =
      generalizedHypergeometricCoeff (a ::ₘ A) B n := by
  simp only [norlundMoment, generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Identify the moment with a hypergeometric coefficient. -/
private theorem norlundMoment_eq_coeff_one (A B : Multiset ℂ) (n : ℕ) :
    norlundMoment A B n = generalizedHypergeometricCoeff (1 ::ₘ A) B n := by
  have h (m : ℕ) : pochhammer 1 m = m.factorial := by
    induction m with
    | zero => simp
    | succ m ih => rw [pochhammer_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [← norlundMoment_mul, h, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_one]

/-- Expand a Nørlund coefficient multiplied by a power. -/
private theorem norlundCoeff_mul_pow (a : ℂ) (A B : Multiset ℂ) (ζ t : ℂ) (k : ℕ) :
    norlundCoeff a A B ζ k * t ^ k =
      ∑ n ∈ Finset.range (k + 1), norlundDouble a A B ζ t (k, n) := by
  unfold norlundCoeff generalizedHypergeometricTruncated
  rw [mul_sum, sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← norlundMoment_mul, pochhammer_neg_coe_nat, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  dsimp only [norlundDouble]
  rw [neg_pow ζ]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- The double summand vanishes outside its triangular range. -/
private theorem norlundDouble_eq_zero {a ζ t : ℂ} {A B : Multiset ℂ} {k n : ℕ}
    (h : k < n) : norlundDouble a A B ζ t (k, n) = 0 := by
  simp [norlundDouble, Nat.choose_eq_zero_of_lt h]

/-- At small auxiliary arguments the generating series is absolutely summable as a double sum. -/
private theorem summable_norm_norlundDouble (a : ℂ) {A B : Multiset ℂ} (hcard : A.card = B.card)
    (hb : LowerParametersRegular B) {ζ t : ℂ} (ht : ‖t‖ * (1 + 2 * ‖ζ‖) < 1) :
    Summable fun kn : ℕ × ℕ => ‖norlundDouble a A B ζ t kn‖ := by
  have hc : (1 ::ₘ A).card ≤ B.card + 1 := by rw [Multiset.card_cons, hcard]
  have hs := (hasSum_generalizedHypergeometric_of_norm_lt_one hc hb (z := (1/2 : ℂ))
      (by norm_num)).summable
  have hs' : Summable fun n : ℕ => ‖norlundMoment A B n‖ * (1 / 2 : ℝ) ^ n := by
    convert hs.norm using 1
    funext n
    rw [norlundMoment_eq_coeff_one, norm_mul, norm_pow]
    norm_num
  have hzero := hs'.tendsto_atTop_zero
  have hbd : BddAbove (Set.range fun n => ‖norlundMoment A B n‖ * (1 / 2 : ℝ) ^ n) :=
    hzero.bddAbove_range
  obtain ⟨C, hC⟩ := hbd
  have hC₀ : 0 ≤ C := (by positivity : 0 ≤ ‖norlundMoment A B 0‖ * (1 / 2 : ℝ) ^ 0).trans
    (hC (mem_range_self 0))
  have hCn (n : ℕ) : ‖norlundMoment A B n‖ ≤ C * 2 ^ n := by
    have hh := hC (mem_range_self n)
    rw [div_pow, one_pow, one_div, ← div_eq_mul_inv] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  have hrow (k : ℕ) : HasSum (fun n => ‖norlundDouble a A B ζ t (k, n)‖)
      (∑ n ∈ Finset.range (k + 1), ‖norlundDouble a A B ζ t (k, n)‖) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      rw [norlundDouble_eq_zero (by
        simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn),
        norm_zero])
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun k => (hrow k).summable, ?_⟩
  have ht' : ‖((‖t‖ * (1 + 2 * ‖ζ‖) : ℝ) : ℂ)‖ < 1 := by
    rwa [norm_real, Real.norm_of_nonneg (by positivity)]
  have hsmaj := ((hasSum_pochhammer_div_factorial (β := a) ht').summable.norm).mul_left C
  refine hsmaj.of_norm_bounded fun k => ?_
  rw [(hrow k).tsum_eq, Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
  have hmaj (n : ℕ) : ‖norlundDouble a A B ζ t (k, n)‖ ≤
      (C * ‖pochhammer a k / k.factorial‖ * ‖t‖ ^ k) * ((2 * ‖ζ‖) ^ n * k.choose n) := by
    simp only [norlundDouble, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    calc
      _ ≤ C * 2 ^ n * ‖ζ‖ ^ n * k.choose n * ‖pochhammer a k / k.factorial‖ * ‖t‖ ^ k := by
        gcongr
        exact hCn n
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ ∑ n ∈ Finset.range (k + 1),
          (C * ‖pochhammer a k / k.factorial‖ * ‖t‖ ^ k) * ((2 * ‖ζ‖) ^ n * k.choose n) :=
      sum_le_sum (fun n _ => hmaj n)
    _ = _ := by
      rw [← mul_sum, show (∑ n ∈ Finset.range (k + 1), (2 * ‖ζ‖) ^ n * (k.choose n : ℝ)) =
        (2 * ‖ζ‖ + 1) ^ k by simpa only [one_pow, mul_one] using (add_pow (2 * ‖ζ‖) 1 k).symm]
      simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity :
        0 ≤ ‖t‖ * (1 + 2 * ‖ζ‖)), mul_pow]
      ring

/-- The weighted binomial transform summed over the first index. -/
private theorem hasSum_norlundDouble_col (a : ℂ) (A B : Multiset ℂ) (ζ : ℂ) {t : ℂ}
    (ht : ‖t‖ < 1) (n : ℕ) :
    HasSum (fun k => norlundDouble a A B ζ t (k, n))
      ((1 - t) ^ (-a) * (generalizedHypergeometricCoeff (a ::ₘ A) B n *
        (-ζ * t / (1 - t)) ^ n)) := by
  let c := norlundMoment A B n * (-ζ) ^ n * (pochhammer a n / n.factorial) * t ^ n
  have hp := (hasSum_pochhammer_div_factorial (β := a + n) ht).mul_left c
  have hn : ∑ k ∈ Finset.range n, norlundDouble a A B ζ t (k, n) = 0 := by
    exact Finset.sum_eq_zero fun k hk => norlundDouble_eq_zero (Finset.mem_range.mp hk)
  rw [← hasSum_nat_add_iff' n, hn, sub_zero]
  have h1t : 1 - t ≠ 0 := one_sub_ne_zero_of_mem_cutPlane (mem_cutPlane_of_norm_lt_one ht)
  convert hp using 1
  · funext j
    have hc : ((j + n).choose n : ℂ) * j.factorial * n.factorial =
        ((j + n).factorial : ℂ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j n
    unfold norlundDouble
    dsimp only [c]
    rw [add_comm j n, pochhammer_add, pow_add, add_comm n j]
    change norlundMoment A B n * (-ζ) ^ n * ((j + n).choose n : ℂ) *
        (pochhammer a n * pochhammer (a + n) j / (j + n).factorial) * (t ^ n * t ^ j) = _
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (j + n).factorial_ne_zero]
    linear_combination norlundMoment A B n * (-ζ) ^ n * pochhammer a n *
      pochhammer (a + n) j * t ^ n * t ^ j * hc
  · dsimp only [c]
    rw [show -(a + (n : ℂ)) = -a - n by ring, cpow_sub _ _ h1t,
      cpow_natCast, div_pow, mul_pow, ← norlundMoment_mul]
    ring

/-- Generating function of the Nørlund coefficients. -/
private def norlundGenerating (a : ℂ) (A B : Multiset ℂ) (ζ t : ℂ) : ℂ :=
  (1 - t) ^ (-a) * generalizedHypergeometric (a ::ₘ A) B (-ζ * t / (1 - t))

/-- The generating function is identified with the weighted finite sums on a small disk. -/
private theorem hasSum_norlundCoeff_small (a : ℂ) {A B : Multiset ℂ} (hcard : A.card = B.card)
    (hb : LowerParametersRegular B) {ζ t : ℂ} (ht : ‖t‖ * (1 + 2 * ‖ζ‖) < 1) :
    HasSum (fun k => norlundCoeff a A B ζ k * t ^ k) (norlundGenerating a A B ζ t) := by
  have htn : ‖t‖ < 1 := by
    nlinarith [mul_nonneg (norm_nonneg t) (norm_nonneg ζ)]
  have hw : ‖-ζ * t / (1 - t)‖ < 1 := by
    have hh : 1 - ‖t‖ ≤ ‖1 - t‖ := by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) t
    rw [norm_div, norm_mul, norm_neg, div_lt_one (by linarith)]
    nlinarith [mul_nonneg (norm_nonneg t) (norm_nonneg ζ)]
  let D := norlundDouble a A B ζ t
  have hS : HasSum D (∑' kn, D kn) :=
    (summable_norm_norlundDouble a hcard hb ht).of_norm.hasSum
  have hrow (k : ℕ) : HasSum (fun n => D (k, n)) (norlundCoeff a A B ζ k * t ^ k) := by
    rw [norlundCoeff_mul_pow]
    exact hasSum_sum_of_ne_finset_zero fun n hn =>
      norlundDouble_eq_zero (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn)
  have houter := hS.prod_fiberwise hrow
  have hS' : HasSum (fun kn : ℕ × ℕ => D (kn.2, kn.1)) (∑' kn, D kn) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := D)).mpr hS
  have hcol := hS'.prod_fiberwise (hasSum_norlundDouble_col a A B ζ htn)
  have hc : (a ::ₘ A).card ≤ B.card + 1 := by rw [Multiset.card_cons, hcard]
  have hmain := (hasSum_generalizedHypergeometric_of_norm_lt_one hc hb hw).mul_left ((1 - t) ^ (-a))
  rw [hcol.unique hmain] at houter
  exact houter

/-- The generating function's fractional argument stays in the cut plane throughout the disk. -/
private theorem mem_cutPlane_norlund_argument {ζ t : ℂ} (hζ : ‖ζ - 1‖ < 1) (ht : ‖t‖ < 1) :
    -ζ * t / (1 - t) ∈ cutPlane := by
  let v := -ζ * t / (1 - t)
  have hne := one_sub_ne_zero_of_mem_cutPlane (mem_cutPlane_of_norm_lt_one ht)
  by_contra hv
  have hv' : 1 - v ∉ slitPlane := hv
  simp only [mem_slitPlane_iff, sub_re, sub_im, one_re, one_im, zero_sub, neg_ne_zero,
    not_or, not_lt, Classical.not_not] at hv'
  have hvR : 1 ≤ v.re := by linarith [hv'.1]
  have hvI : v.im = 0 := hv'.2
  have he : v = (v.re : ℂ) := by
    apply Complex.ext <;> simp [hvI]
  have hnorm : ‖v‖ = v.re := calc
    ‖v‖ = ‖(v.re : ℂ)‖ := congrArg norm he
    _ = _ := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hre : ‖v - 1‖ = v.re - 1 := by
    conv_lhs => rw [he, ← ofReal_one, ← ofReal_sub]
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hbound : ‖v - ζ‖ < ‖v‖ := calc
    ‖v - ζ‖ = ‖(v - 1) - (ζ - 1)‖ := by ring_nf
    _ ≤ ‖v - 1‖ + ‖ζ - 1‖ := norm_sub_le _ _
    _ < ‖v‖ := by rw [hre, hnorm]; linarith
  have hmul : t * (v - ζ) = v := by
    have h := div_mul_cancel₀ (-ζ * t) hne
    change v * (1 - t) = -ζ * t at h
    linear_combination -h
  apply lt_irrefl ‖v‖
  calc
    ‖v‖ = ‖t‖ * ‖v - ζ‖ := by rw [← norm_mul, hmul]
    _ ≤ ‖v - ζ‖ := mul_le_of_le_one_left (norm_nonneg _) ht.le
    _ < ‖v‖ := hbound

/-- Analyticity of the Nørlund generating function. -/
private theorem analyticOnNhd_norlundGenerating (a : ℂ) {A B : Multiset ℂ}
    (hcard : A.card = B.card) {ζ : ℂ} (hζ : ‖ζ - 1‖ < 1) :
    AnalyticOnNhd ℂ (norlundGenerating a A B ζ) (Metric.ball 0 1) := by
  intro t ht
  have htn : ‖t‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hB := mem_cutPlane.mp (mem_cutPlane_of_norm_lt_one htn)
  have h₁ : AnalyticAt ℂ (fun w : ℂ => 1 - w) t := analyticAt_const.sub analyticAt_id
  have hnum : AnalyticAt ℂ (fun w : ℂ => -ζ * w) t := analyticAt_const.mul analyticAt_id
  have h₂ : AnalyticAt ℂ (fun w : ℂ => -ζ * w / (1 - w)) t :=
    hnum.div h₁ (slitPlane_ne_zero hB)
  have hc : (a ::ₘ A).card = B.card + 1 := by rw [Multiset.card_cons, hcard]
  have hF := generalizedHypergeometric_principal_analytic hc _
    (mem_cutPlane_norlund_argument hζ htn)
  have hF' : AnalyticAt ℂ (fun w : ℂ => generalizedHypergeometric (a ::ₘ A) B
      (-ζ * w / (1 - w))) t :=
    AnalyticAt.comp (f := fun w : ℂ => -ζ * w / (1 - w)) hF h₂
  exact (h₁.cpow analyticAt_const hB).mul hF'

/-- Cauchy's Taylor theorem extends the identified coefficients to the whole auxiliary disk. -/
private theorem hasSum_norlundCoeff_disk (a : ℂ) {A B : Multiset ℂ} (hcard : A.card = B.card)
    (hb : LowerParametersRegular B) {ζ t : ℂ} (hζ : ‖ζ - 1‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun k => norlundCoeff a A B ζ k * t ^ k) (norlundGenerating a A B ζ t) := by
  let f := norlundGenerating a A B ζ
  let c := norlundCoeff a A B ζ
  let p := ofScalars ℂ c
  have hs : 0 < 1 + 2 * ‖ζ‖ := by positivity
  let ρ : ℝ≥0 := ⟨1 / (2 * (1 + 2 * ‖ζ‖)), by positivity⟩
  have hρ : 0 < ρ := by exact div_pos one_pos (mul_pos two_pos hs)
  have hsmall : (ρ : ℝ) * (1 + 2 * ‖ζ‖) < 1 := by
    change 1 / (2 * (1 + 2 * ‖ζ‖)) * (1 + 2 * ‖ζ‖) < 1
    field_simp
    linarith
  have hρp : (ρ : ℝ≥0∞) ≤ p.radius := by
    let r : ℂ := Complex.ofReal (ρ : ℝ)
    have hnr : ‖r‖ = (ρ : ℝ) := Complex.norm_of_nonneg ρ.2
    have h := (hasSum_norlundCoeff_small a hcard hb (ζ := ζ) (t := r)
      (by rwa [hnr])).summable.norm
    apply p.le_radius_of_summable
    simpa only [p, c, ofScalars_norm, norm_mul, norm_pow, hnr] using h
  have hp : HasFPowerSeriesAt f p 0 := ⟨ρ, hρp, ENNReal.coe_pos.mpr hρ, by
    intro w hw
    have hwρ : ‖w‖ < (ρ : ℝ) := by
      exact NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp (by simpa only [Metric.mem_eball,
        edist_zero_right, eNorm_eq_nnNorm] using hw))
    have h := hasSum_norlundCoeff_small a hcard hb (ζ := ζ) ((mul_lt_mul_of_pos_right hwρ hs).trans
      hsmall)
    simpa only [p, c, f, ofScalars_apply_eq, zero_add, smul_eq_mul, mul_comm] using h⟩
  let R : ℝ≥0 := ⟨(1 + ‖t‖) / 2, by positivity⟩
  have hR : 0 < R := by change 0 < (1 + ‖t‖) / 2; positivity
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    apply Metric.closedBall_subset_ball
    change (1 + ‖t‖) / 2 < 1
    linarith
  have hDiff := ((analyticOnNhd_norlundGenerating a hcard hζ).mono hsub).differentiableOn
  have hTaylor := hDiff.hasFPowerSeriesOnBall hR
  have hEq := hp.eq_formalMultilinearSeries hTaylor.hasFPowerSeriesAt
  rw [← hEq] at hTaylor
  have htR : t ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe]
    change ‖t‖ < (1 + ‖t‖) / 2
    linarith
  exact hTaylor.hasSum_mul_pow htR

/-- Norlund expansion with the full printed convergence half-plane and zeta disk. -/
@[dlmf 16.10.E2]
theorem generalizedHypergeometric_norlund_expansion (a : ℂ) (A B : Multiset ℂ)
    (hcard : A.card = B.card)
    (hb : LowerParametersRegular B)
    {z ζ : ℂ} (hζ : ‖ζ - 1‖ < 1) (hz : z.re < 1 / 2) :
    HasSum (fun k : ℕ => (1 - z) ^ (-a) * pochhammer a k / k.factorial *
      generalizedHypergeometricTruncated k ((-k : ℂ) ::ₘ A) B ζ * (z / (z - 1)) ^ k)
      (generalizedHypergeometric (a ::ₘ A) B (z * ζ)) := by
  let t := z / (z - 1)
  have hs : 1 - z ∈ slitPlane := by
    left
    simp only [sub_re, one_re]
    linarith
  have h₁ : 1 - z ≠ 0 := slitPlane_ne_zero hs
  have h₂ : z - 1 ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  have ht : ‖t‖ < 1 := by
    have h : normSq z < normSq (z - 1) := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
      nlinarith
    have h' : ‖z‖ < ‖z - 1‖ := by
      rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
      by_contra! hle
      exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hle 2)) h
    rw [show t = z / (z - 1) from rfl, norm_div, div_lt_one (norm_pos_iff.mpr h₂)]
    exact h'
  have he : 1 - t = (1 - z)⁻¹ := by
    dsimp only [t]
    field_simp [h₁, h₂]
    ring
  have harg : -ζ * t / (1 - t) = z * ζ := by
    rw [he]
    dsimp only [t]
    field_simp [h₂]
    ring
  have hc : (1 - z) ^ (-a) * (1 - t) ^ (-a) = 1 := by
    rw [he, inv_cpow (1 - z) (-a) (mem_slitPlane_iff_arg.mp hs).1,
      mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl h₁))]
  have h := (hasSum_norlundCoeff_disk a hcard hb hζ ht).mul_left ((1 - z) ^ (-a))
  rw [norlundGenerating, harg, ← mul_assoc, hc, one_mul] at h
  refine h.congr_fun fun k => ?_
  dsimp only [norlundCoeff, t]
  ring

end DLMF.Hypergeometric
