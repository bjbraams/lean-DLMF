/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Symmetric
import DLMF.EllipticIntegrals.SymmetricSpecialCases
import DLMF.EllipticIntegrals.SymmetricSpecialValues
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import DLMF.EllipticIntegrals.LegendreIdentities
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Fourth-argument bounds for Carlson's third-kind integral (DLMF §19.27)

For positive nodes and parameter, write `f = (xyz)^{1/3}` for the geometric mean
and `H = 3/(x⁻¹ + y⁻¹ + z⁻¹)` for the harmonic mean. The normalized `R_J` kernel
is bounded by the corresponding equal-node kernels at `H` and `f`.
These diagonal integrals reduce to logarithms.

## Main definition and result

* `geometricMeanXYZ`: the geometric mean from DLMF 19.27.1.
* `symmetricEllipticRJ_small_p_bounds`: for `0 < p < f`, bounds for the remainder
  after subtracting the logarithmic leading term. The lower bound is
  `-log(f/H)`, which can remain nonzero for unequal nodes. The upper bound
  follows by comparing the logarithm series with the diagonal integral.

## References

* DLMF §19.27.
* B. C. Carlson and J. L. Gustafson, *Asymptotic approximations for symmetric elliptic
  integrals*, (42).
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals
namespace ThirdKindParameterBounds

/-- The logarithmic function that occurs in the diagonal third-kind integral
with relative parameter `1 - t`. -/
private def diagonalLogRatio (t : ℝ) : ℝ :=
  (2 * Real.log (1 + √t) - Real.log (1 - t)) / √t

/-- The proposed elementary upper bound for the diagonal logarithmic function. -/
private def diagonalLogUpperBound (t : ℝ) : ℝ :=
  (3 / 2 - t / 2) * (-Real.log (1 - t)) + 2 + t * (2 * Real.log 2 - 2)

/-- After removal of its constant term, the upper bound has positive excess at small (t)
and coefficients of one sign at higher orders. -/
private def diagonalLogDeficitCoefficient (n : ℕ) : ℝ :=
  2 / (2 * n + 5) - (3 / 2) / (n + 2) + (1 / 2) / (n + 1)

/-- The higher coefficients of the diagonal logarithmic difference are positive. -/
private lemma diagonalLogDeficitCoefficient_pos (n : ℕ) :
    0 < diagonalLogDeficitCoefficient n := by
  rw [show diagonalLogDeficitCoefficient n =
    3 / (2 * (n + 1) * (n + 2) * (2 * n + 5)) by
      unfold diagonalLogDeficitCoefficient
      have _hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      field_simp
      ring]
  positivity

/-- The logarithmic expression has the usual odd-power series divided by the square root. -/
private lemma hasSum_diagonalLogRatio {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => 2 / (2 * n + 1) * t ^ n) (diagonalLogRatio t) := by
  let q := √t
  have hq : 0 < q := Real.sqrt_pos.mpr ht
  have hq1 : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
  have hq2 : q ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log (1 - t) = Real.log (1 + q) + Real.log (1 - q) := by
    rw [show 1 - t = (1 + q) * (1 - q) by linear_combination hq2,
      Real.log_mul (by positivity) (by linarith)]
  have h := Real.hasSum_log_sub_log_of_abs_lt_one
    (show |q| < 1 by rw [abs_of_pos hq]; exact hq1)
  have h' := h.mul_right q⁻¹
  have htarget : (Real.log (1 + q) - Real.log (1 - q)) * q⁻¹ = diagonalLogRatio t := by
    change _ = (2 * Real.log (1 + q) - Real.log (1 - t)) / q
    rw [hlog]
    ring
  rw [htarget] at h'
  refine h'.congr_fun fun n => ?_
  rw [pow_succ, pow_mul, hq2, mul_assoc, mul_inv_cancel_right₀ hq.ne']
  ring

/-- The normalized difference has a constant term and a series with negative coefficients. -/
private lemma hasSum_diagonalLogDeficit {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasSum (fun n => diagonalLogDeficitCoefficient n * t ^ (n + 1))
      (2 * Real.log 2 - 7 / 6 - (diagonalLogUpperBound t - diagonalLogRatio t) / t) := by
  let L := -Real.log (1 - t)
  let A := diagonalLogRatio t
  have hL : HasSum (fun n : ℕ => t ^ (n + 1) / (n + 1)) L :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos ht]; exact ht1)
  have hA := hasSum_diagonalLogRatio ht ht1
  have hA₁ : HasSum (fun n : ℕ => 2 / (2 * n + 3) * t ^ n) ((A - 2) / t) := by
    have H := (hasSum_nat_add_iff' 1).mpr hA
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, div_one, pow_zero,
      mul_one, Nat.cast_add, Nat.cast_one] at H
    rw [div_eq_mul_inv]
    refine (H.mul_right t⁻¹).congr_fun fun n => ?_
    rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ ht.ne']
    ring
  have hA₂ : HasSum (fun n : ℕ => 2 / (2 * n + 5) * t ^ (n + 1)) ((A - 2) / t - 2 / 3) := by
    have H := (hasSum_nat_add_iff' 1).mpr hA₁
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_zero,
      mul_one, Nat.cast_add, Nat.cast_one] at H
    exact H.congr_fun fun n => by
      congr 2
      ring
  have hL₁ : HasSum (fun n : ℕ => t ^ n / (n + 1)) (L / t) := by
    rw [div_eq_mul_inv]
    refine (hL.mul_right t⁻¹).congr_fun fun n => ?_
    rw [pow_succ]
    ring_nf
    field_simp
  have hL₂ : HasSum (fun n : ℕ => t ^ (n + 1) / (n + 2)) (L / t - 1) := by
    have H := (hasSum_nat_add_iff' 1).mpr hL₁
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, div_one,
      Nat.cast_add, Nat.cast_one] at H
    exact H.congr_fun fun n => by
      congr 1
      ring
  have H := (hA₂.sub (hL₂.mul_left (3 / 2))).add (hL.mul_left (1 / 2))
  have Htarget : ((A - 2) / t - 2 / 3) - (3 / 2) * (L / t - 1) + (1 / 2) * L =
      2 * Real.log 2 - 7 / 6 - (diagonalLogUpperBound t - diagonalLogRatio t) / t := by
    dsimp only [diagonalLogUpperBound, A, L]
    field_simp
    ring
  rw [Htarget] at H
  refine H.congr_fun fun n => ?_
  unfold diagonalLogDeficitCoefficient
  ring

/-- The upper-minus-exact diagonal logarithmic difference tends to zero at (t=1). -/
private lemma tendsto_diagonalLogUpperBound_sub_diagonalLogRatio :
    Tendsto (fun t => diagonalLogUpperBound t - diagonalLogRatio t) (𝓝[<] 1) (𝓝 0) := by
  let r : ℝ → ℝ := fun t => 1 - t
  let q : ℝ → ℝ := fun t => √t
  have hr : Tendsto r (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt r 1 := continuousAt_const.sub continuousAt_id
      simpa only [r, sub_self] using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hR : Tendsto (fun t => r t * (-Real.log (r t))) (𝓝[<] 1) (𝓝 0) := by
    have H := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).neg.comp hr
    simpa only [Real.rpow_one, neg_zero, Function.comp_def, neg_mul, mul_comm, mul_neg] using H
  let c : ℝ → ℝ := fun t => 1 / 2 - (q t * (1 + q t))⁻¹
  have hqc : Continuous q := Real.continuous_sqrt
  have hq1 : q 1 = 1 := Real.sqrt_one
  have hc : ContinuousAt c 1 :=
    continuousAt_const.sub
      ((hqc.continuousAt.mul (continuousAt_const.add hqc.continuousAt)).inv₀
        (by change q 1 * (1 + q 1) ≠ 0; rw [hq1]; norm_num))
  have hClim : Tendsto (fun t => c t * (r t * (-Real.log (r t)))) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using (hc.tendsto.mono_left nhdsWithin_le_nhds).mul hR
  let B : ℝ → ℝ := fun t => 2 + t * (2 * Real.log 2 - 2) - 2 * Real.log (1 + q t) / q t
  have hB : ContinuousAt B 1 := by
    have hlog : ContinuousAt (fun t => Real.log (1 + q t)) 1 :=
      (Real.continuousAt_log (by rw [hq1]; norm_num)).comp
        (continuousAt_const.add hqc.continuousAt)
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sub
      ((hlog.const_mul 2).div hqc.continuousAt (by rw [hq1]; norm_num))
  have hB1 : B 1 = 0 := by dsimp only [B]; rw [hq1]; ring
  have hBlim : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    simpa only [hB1] using hB.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun t => c t * (r t * (-Real.log (r t))) + B t) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_add] using hClim.add hBlim
  refine hsum.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht
  have hqt : 0 < q t := Real.sqrt_pos.mpr ht
  have hs : q t ^ 2 = t := Real.sq_sqrt ht.le
  have hqplus : 0 < 1 + q t := by positivity
  have he : c t * r t = 3 / 2 - t / 2 - (q t)⁻¹ := by
    dsimp only [c, r]
    field_simp [hqt.ne', hqplus.ne']
    linear_combination -2 * hs
  rw [← mul_assoc, he]
  dsimp only [B, r, diagonalLogUpperBound, diagonalLogRatio]
  change (3 / 2 - t / 2 - (q t)⁻¹) * (-Real.log (1 - t)) +
    (2 + t * (2 * Real.log 2 - 2) - 2 * Real.log (1 + q t) / q t) = _
  rw [show √t = q t from rfl]
  ring


/-- The diagonal third-kind logarithmic expression is below its elementary upper bound. -/
private lemma diagonalLogRatio_le_upper {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    diagonalLogRatio t ≤ diagonalLogUpperBound t := by
  have hlim : Tendsto (fun s => (diagonalLogUpperBound s - diagonalLogRatio s) / s)
      (𝓝[<] 1) (𝓝 0) := by
    have hId : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have H := tendsto_diagonalLogUpperBound_sub_diagonalLogRatio.div hId one_ne_zero
    change Tendsto (fun s => (diagonalLogUpperBound s - diagonalLogRatio s) / s) _
      (𝓝 (0 / 1)) at H
    rwa [zero_div] at H
  have hh : ∀ᶠ s in 𝓝[<] 1, (diagonalLogUpperBound s - diagonalLogRatio s) / s ≤
      (diagonalLogUpperBound t - diagonalLogRatio t) / t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht1)]
      with s hs1 hs
    have hs0 : 0 < s := ht.trans hs
    have hT := hasSum_diagonalLogDeficit ht ht1
    have hS := hasSum_diagonalLogDeficit hs0 hs1
    have h := Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hs.le _)
        (diagonalLogDeficitCoefficient_pos n).le) hT.summable hS.summable
    rw [hT.tsum_eq, hS.tsum_eq] at h
    linarith
  have h := mul_nonneg (le_of_tendsto hlim hh) ht.le
  rw [div_mul_cancel₀ _ ht.ne'] at h
  exact sub_nonneg.mp h

/-- The real third-kind integrand with the factor (1/sqrt{xyz}) removed. -/
private def normalizedKernel (x y z p t : ℝ) : ℝ :=
  (√((1 + t / x) * (1 + t / y) * (1 + t / z)) * (t + p))⁻¹

/-- Positivity of the normalized third-kind kernel on the integration ray. -/
private lemma normalizedKernel_pos {x y z p t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hp : 0 < p) (ht : 0 < t) : 0 < normalizedKernel x y z p t := by
  unfold normalizedKernel
  positivity

/-- The normalized real kernel represents (R_J) after rescaling by (2sqrt{xyz}/3). -/
private lemma normalizedKernel_integrable_and_integral {x y z p : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) :
    IntegrableOn (normalizedKernel x y z p) (Ioi 0) ∧
      ((∫ t in Ioi (0 : ℝ), normalizedKernel x y z p t : ℝ) : ℂ) =
        (2 * (√(x * y * z) : ℂ) / 3) * symmetricEllipticRJ x y z p := by
  let b := √(x * y * z)
  let f := fun t : ℝ => (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hI : IntegrableOn f (Ioi 0) :=
    (integrableOn_carlsonRootProduct_inv_of_nonneg hx hy.le hz.le (fun _ => hz.ne') hp).2
  have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (normalizedKernel x y z p t : ℂ) = (b : ℂ) * f t := by
    change 0 < t at ht
    let R := (1 + t / x) * (1 + t / y) * (1 + t / z)
    have hX : 0 ≤ t + x := by positivity
    have hY : 0 ≤ t + y := by positivity
    have hZ : 0 ≤ t + z := by positivity
    have hroot : carlsonRootProduct x y z t = (b : ℂ) * (√R : ℂ) := by
      unfold carlsonRootProduct
      rw [← ofReal_add, ← ofReal_add, ← ofReal_add, Carlson.ofReal_cpow_half hX,
        Carlson.ofReal_cpow_half hY, Carlson.ofReal_cpow_half hZ]
      rw [← ofReal_mul, ← ofReal_mul, ← ofReal_mul,
        ← Real.sqrt_mul hX, ← Real.sqrt_mul (mul_nonneg hX hY)]
      congr 1
      dsimp only [b]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ x * y * z)]
      congr 1
      dsimp only [R]
      field_simp
      ring
    change ((((√R * (t + p))⁻¹ : ℝ) : ℂ)) = (b : ℂ) * f t
    rw [ofReal_inv, ofReal_mul]
    change _ = (b : ℂ) * (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹
    have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
    rw [hroot, ← ofReal_add, mul_assoc (b : ℂ), mul_inv (b : ℂ),
      ← mul_assoc, mul_inv_cancel₀ hbC, one_mul]
  have hScaled : IntegrableOn (fun t => (b : ℂ) * f t) (Ioi 0) := hI.const_mul _
  have hcast : IntegrableOn (fun t => (normalizedKernel x y z p t : ℂ)) (Ioi 0) :=
    hScaled.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioi
  have hreal : IntegrableOn (normalizedKernel x y z p) (Ioi 0) := by
    have h := hcast.re
    change IntegrableOn (fun t => (normalizedKernel x y z p t : ℂ).re) (Ioi 0) at h
    simpa only [Complex.ofReal_re] using h
  refine ⟨hreal, ?_⟩
  have hn := not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hp)
  rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi heq,
    integral_const_mul, symmetricEllipticRJ]
  simp only [hn, ↓reduceIte]
  change _ = 2 * (b : ℂ) / 3 * (3 / 2 * ∫ t in Ioi (0 : ℝ), f t)
  ring

/-- For (0<p<a), the normalized equal-node integral is an elementary logarithm. -/
private lemma integral_normalizedKernel_diagonal {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hpa : p < a) :
    (∫ u in Ioi (0 : ℝ), normalizedKernel a a a p u) =
      (diagonalLogRatio (1 - p / a) - 2) / (1 - p / a) := by
  let t := 1 - p / a
  let q := √t
  let b := √a
  have ht : 0 < t := sub_pos.mpr ((div_lt_one ha).mpr hpa)
  have hq : 0 < q := Real.sqrt_pos.mpr ht
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hpS : 0 < √p := Real.sqrt_pos.mpr hp
  have hs : a - p = a * t := by dsimp only [t]; field_simp
  have hs' : √(a - p) = b * q := by rw [hs, Real.sqrt_mul ha.le]
  have hlog : Real.log ((√a + √(a - p)) / √p) =
      (2 * Real.log (1 + q) - Real.log (1 - t)) / 2 := by
    rw [hs', show √a + b * q = b * (1 + q) by change b + b * q = _; ring]
    rw [Real.log_div (by positivity) hpS.ne', Real.log_mul hb.ne' (by positivity),
      show 1 - t = p / a by dsimp only [t]; ring,
      Real.log_div hp.ne' ha.ne', Real.log_sqrt ha.le, Real.log_sqrt hp.le]
    ring
  have hrc := (symmetricEllipticRC_of_gt hp hpa).2
  rw [hlog, hs'] at hrc
  have hi := (normalizedKernel_integrable_and_integral ha ha ha hp).2
  have ha𝕔 := ofReal_mem_slitPlane.mpr ha
  have hp𝕔 := ofReal_mem_slitPlane.mpr hp
  rw [symmetricEllipticRJ_self_self_self_eq ha𝕔 hp𝕔 (by exact_mod_cast hpa.ne.symm),
    Carlson.ofReal_cpow_half ha.le, hrc,
    show √(a * a * a) = a * b by
      rw [show a * a * a = a ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq ha.le]] at hi
  change _ = (diagonalLogRatio t - 2) / t
  unfold diagonalLogRatio
  change _ = ((2 * Real.log (1 + q) - Real.log (1 - t)) / q - 2) / t
  have H : (∫ t in Ioi (0 : ℝ), normalizedKernel a a a p t) =
      (2 * (a * b) / 3) *
        (3 / (a - p) * ((2 * Real.log (1 + q) - Real.log (1 - t)) / 2 / (b * q) - 1 / b)) := by
    exact_mod_cast hi
  rw [H, hs]
  field_simp [ha.ne', hb.ne', hq.ne', ht.ne']

/-- The logarithmic normalization of the fourth-argument asymptotic. -/
private lemma log_four_mul_div_eq {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Real.log (4 * a / p) = 2 * Real.log 2 + Real.log (a / p) := by
  rw [show 4 * a / p = (2 : ℝ) ^ 2 * (a / p) by ring,
    Real.log_mul (by norm_num) (div_ne_zero ha.ne' hp.ne'), Real.log_pow]
  norm_num

/-- The diagonal upper bound in the fourth argument of the third-kind integral. -/
private lemma integral_normalizedKernel_diagonal_le {a p : ℝ} (ha : 0 < a)
    (hp : 0 < p) (hpa : p < a) :
    (∫ t in Ioi (0 : ℝ), normalizedKernel a a a p t) ≤
      Real.log (4 * a / p) - 2 + 3 * p / (2 * (a - p)) * Real.log (a / p) := by
  let t := 1 - p / a
  have ht : 0 < t := sub_pos.mpr ((div_lt_one ha).mpr hpa)
  have ht1 : t < 1 := by dsimp only [t]; linarith [div_pos hp ha]
  have hr : 1 - t = p / a := by dsimp only [t]; ring
  have he : -Real.log (1 - t) = Real.log (a / p) := by
    rw [hr, Real.log_div hp.ne' ha.ne', Real.log_div ha.ne' hp.ne']
    ring
  have hs : a - p = a * t := by dsimp only [t]; field_simp
  have hc : 3 * p / (2 * (a - p)) = 3 * (1 - t) / (2 * t) := by
    rw [hr, hs]
    field_simp
  rw [integral_normalizedKernel_diagonal ha hp hpa, log_four_mul_div_eq ha hp, hc, ← he]
  change (diagonalLogRatio t - 2) / t ≤ _
  calc
    _ ≤ (diagonalLogUpperBound t - 2) / t :=
      div_le_div_of_nonneg_right (sub_le_sub_right (diagonalLogRatio_le_upper ht ht1) _) ht.le
    _ = _ := by
      unfold diagonalLogUpperBound
      field_simp
      ring

/-- The diagonal lower bound in the fourth argument of the third-kind integral. -/
private lemma le_integral_normalizedKernel_diagonal {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Real.log (4 * a / p) - 2 ≤ ∫ t in Ioi (0 : ℝ), normalizedKernel a a a p t := by
  by_cases hL : Real.log (4 * a / p) ≤ 2
  · apply (sub_nonpos.mpr hL).trans
    exact setIntegral_nonneg measurableSet_Ioi fun t ht => (normalizedKernel_pos ha ha ha hp ht).le
  have hLgt : 2 < Real.log (4 * a / p) := lt_of_not_ge hL
  have hpa : p < a := by
    by_contra! hpa
    have hn : Real.log (4 * a / p) ≤ Real.log 4 :=
      Real.log_le_log (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h ⊢
      linarith
    exact hL ((hn.trans h4))
  let t := 1 - p / a
  let q := √t
  have ht : 0 < t := sub_pos.mpr ((div_lt_one ha).mpr hpa)
  have ht1 : t < 1 := by dsimp only [t]; linarith [div_pos hp ha]
  have hq : 0 < q := Real.sqrt_pos.mpr ht
  have hq1 : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
  have hlog : Real.log (4 * a / p) =
      2 * Real.log 2 - Real.log (1 - t) := by
    rw [log_four_mul_div_eq ha hp, show 1 - t = p / a by dsimp only [t]; ring,
      Real.log_div hp.ne' ha.ne', Real.log_div ha.ne' hp.ne']
    ring
  have hlog' : Real.log (2 / (1 + q)) ≤ 1 - q := by
    have h₁ : 0 < 1 + q := by positivity
    have h₂ : 2 / (1 + q) ≤ 2 - q := (div_le_iff₀ h₁).mpr
      (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1.le)])
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hA : Real.log (4 * a / p) ≤ diagonalLogRatio t := by
    change Real.log (4 * a / p) ≤ (2 * Real.log (1 + q) - Real.log (1 - t)) / q
    apply (le_div_iff₀ hq).mpr
    rw [Real.log_div (by norm_num) (by positivity : 1 + q ≠ 0)] at hlog'
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hLgt.le)]
  rw [integral_normalizedKernel_diagonal ha hp hpa]
  apply (le_div_iff₀ ht).mpr
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hLgt.le) ht1.le).trans
    (sub_le_sub_right hA _)

/-- An elementary three-variable geometric mean inequality in the normalization used here. -/
private lemma geometricMean_le_arithmeticMean {x y z : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x * y * z) ^ (1 / 3 : ℝ) ≤ (x + y + z) / 3 := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) hx hy hz (by norm_num)
  rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]
  linarith

/-- The cube of the geometric mean is the product of the three nodes. -/
private lemma geometricMean_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((x * y * z) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x * y * z := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- The product of the shifted reciprocal nodes is bounded by the geometric and arithmetic
means of the reciprocal nodes. -/
private lemma mul_one_add_bounds {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 ≤ t) :
    let G := (x * y * z) ^ (1 / 3 : ℝ)
    let A := (x + y + z) / 3
    (1 + t * G) ^ (3 : ℕ) ≤ (1 + t * x) * (1 + t * y) * (1 + t * z) ∧
      (1 + t * x) * (1 + t * y) * (1 + t * z) ≤ (1 + t * A) ^ (3 : ℕ) := by
  intro G A
  have _hG : 0 < G := Real.rpow_pos_of_pos (by positivity) _
  have hG3 : G ^ 3 = x * y * z := geometricMean_cube hx.le hy.le hz.le
  have h1 : G ≤ A := geometricMean_le_arithmeticMean hx.le hy.le hz.le
  have hG2 : G ^ 2 = (x * y * (x * z) * (y * z)) ^ (1 / 3 : ℝ) := by
    apply (pow_left_inj₀ (sq_nonneg _) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [geometricMean_cube (mul_nonneg hx.le hy.le) (mul_nonneg hx.le hz.le)
      (mul_nonneg hy.le hz.le)]
    calc
      _ = (G ^ 3) ^ 2 := by ring
      _ = _ := by rw [hG3]; ring
  have h2 : G ^ 2 ≤ (x * y + x * z + y * z) / 3 := by
    rw [hG2]
    exact geometricMean_le_arithmeticMean (mul_nonneg hx.le hy.le)
      (mul_nonneg hx.le hz.le) (mul_nonneg hy.le hz.le)
  constructor
  · have hmono1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * t)
    have hmono2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * t ^ 2)
    dsimp only [A] at hmono1
    nlinarith only [hmono1, hmono2, congrArg (fun u => t ^ 3 * u) hG3]
  · have hx' : 0 ≤ 1 + t * x := by positivity
    have hy' : 0 ≤ 1 + t * y := by positivity
    have hz' : 0 ≤ 1 + t * z := by positivity
    have hmean := geometricMean_le_arithmeticMean hx' hy' hz'
    have H := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hmean 3
    rw [geometricMean_cube hx' hy' hz'] at H
    convert H using 1
    congr 1
    dsimp only [A]
    ring

/-- Replacing the nodes by their harmonic and geometric means bounds the normalized kernel. -/
private lemma normalizedKernel_bounds {x y z p t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hp : 0 < p) (ht : 0 < t) :
    let H := 3 / (x⁻¹ + y⁻¹ + z⁻¹)
    let F := (x * y * z) ^ (1 / 3 : ℝ)
    normalizedKernel H H H p t ≤ normalizedKernel x y z p t ∧
      normalizedKernel x y z p t ≤ normalizedKernel F F F p t := by
  intro H F
  have _hH : 0 < H := by dsimp only [H]; positivity
  have _hF : 0 < F := by dsimp only [F]; positivity
  have hH_inv : H⁻¹ = (x⁻¹ + y⁻¹ + z⁻¹) / 3 := by dsimp only [H]; rw [inv_div]
  have hF_inv : F⁻¹ = (x⁻¹ * y⁻¹ * z⁻¹) ^ (1 / 3 : ℝ) := by
    dsimp only [F]
    rw [← mul_inv, ← mul_inv, Real.inv_rpow (by positivity)]
  have h := mul_one_add_bounds (inv_pos.mpr hx) (inv_pos.mpr hy) (inv_pos.mpr hz) ht.le
  dsimp only at h
  have hF₃ :
      (1 + t * F⁻¹) * (1 + t * F⁻¹) * (1 + t * F⁻¹) ≤
        (1 + t * x⁻¹) * (1 + t * y⁻¹) * (1 + t * z⁻¹) := by
    rw [hF_inv]
    simpa only [pow_succ, pow_zero, one_mul] using h.1
  have hH₃ :
      (1 + t * x⁻¹) * (1 + t * y⁻¹) * (1 + t * z⁻¹) ≤
        (1 + t * H⁻¹) * (1 + t * H⁻¹) * (1 + t * H⁻¹) := by
    rw [hH_inv]
    simpa only [pow_succ, pow_zero, one_mul] using h.2
  simp only [normalizedKernel, div_eq_mul_inv]
  exact ⟨inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hH₃) (by positivity)),
    inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hF₃) (by positivity))⟩

end ThirdKindParameterBounds

/-- DLMF 19.27.1: `f = (xyz)^{1/3}`. -/
@[expose,
  dlmf 19.27.E1]
def geometricMeanXYZ (x y z : ℝ) : ℝ := (x * y * z) ^ (1 / 3 : ℝ)

open ThirdKindParameterBounds in
/-- DLMF 19.27.12, corrected to Carlson–Gustafson (1994, (42)); see the module docstring.
For `x, y, z > 0` and `0 < p < f`,
`R_J(x, y, z, p) = (3/(2√(xyz)))(ln(4f/p) - 2 + r)` with
`-ln(f/H) ≤ r ≤ (3p/(2(f - p))) ln(f/p)`, where `H = 3/(x⁻¹ + y⁻¹ + z⁻¹)`.
Thus `R_J = (3/(2√(xyz)))(ln(4f/p) - 2 + O(1))` as `p/f → 0`.
The printed relative error `O(p/f)` requires `x = y = z`. -/
@[dlmf 19.27.E12]
theorem symmetricEllipticRJ_small_p_bounds {x y z p : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hpf : p < geometricMeanXYZ x y z) :
    ∃ r : ℝ, symmetricEllipticRJ x y z p =
        ((3 / (2 * √(x * y * z)) * (Real.log (4 * geometricMeanXYZ x y z / p) - 2 + r) : ℝ) : ℂ) ∧
      -Real.log (geometricMeanXYZ x y z / (3 / (x⁻¹ + y⁻¹ + z⁻¹))) ≤ r ∧
      r ≤ 3 * p / (2 * (geometricMeanXYZ x y z - p)) * Real.log (geometricMeanXYZ x y z / p) := by
  let F := geometricMeanXYZ x y z
  let H := 3 / (x⁻¹ + y⁻¹ + z⁻¹)
  let I := ∫ t in Ioi (0 : ℝ), normalizedKernel x y z p t
  let r := I - Real.log (4 * F / p) + 2
  have hH : 0 < H := by dsimp only [H]; positivity
  have hF : 0 < F := by dsimp only [F, geometricMeanXYZ]; positivity
  obtain ⟨hI, hmeasure⟩ := normalizedKernel_integrable_and_integral hx hy hz hp
  have hIh := (normalizedKernel_integrable_and_integral hH hH hH hp).1
  have hIf := (normalizedKernel_integrable_and_integral hF hF hF hp).1
  have hlo : (∫ t in Ioi (0 : ℝ), normalizedKernel H H H p t) ≤ I :=
    setIntegral_mono_on hIh hI measurableSet_Ioi
      (fun t ht => (normalizedKernel_bounds hx hy hz hp ht).1)
  have hhi : I ≤ ∫ t in Ioi (0 : ℝ), normalizedKernel F F F p t :=
    setIntegral_mono_on hI hIf measurableSet_Ioi
      (fun t ht => (normalizedKernel_bounds hx hy hz hp ht).2)
  have hL := (le_integral_normalizedKernel_diagonal hH hp).trans hlo
  have hU := hhi.trans (integral_normalizedKernel_diagonal_le hF hp hpf)
  have hLog : Real.log (4 * H / p) - Real.log (4 * F / p) = -Real.log (F / H) := by
    rw [log_four_mul_div_eq hH hp, log_four_mul_div_eq hF hp,
      Real.log_div hH.ne' hp.ne', Real.log_div hF.ne' hp.ne', Real.log_div hF.ne' hH.ne']
    ring
  have hb : 0 < √(x * y * z) := Real.sqrt_pos.mpr (by positivity)
  have hb𝕔 : ((√(x * y * z) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  refine ⟨r, ?_, ?_, ?_⟩
  · change symmetricEllipticRJ x y z p =
      ((3 / (2 * √(x * y * z)) * (Real.log (4 * F / p) - 2 + r) : ℝ) : ℂ)
    rw [show Real.log (4 * F / p) - 2 + r = I by dsimp only [r]; ring]
    apply (mul_right_cancel₀ hb𝕔)
    push_cast
    field_simp [hb𝕔]
    linear_combination -3 * hmeasure
  · change -Real.log (F / H) ≤ r
    rw [← hLog]
    dsimp only [r]
    linarith
  · change r ≤ 3 * p / (2 * (F - p)) * Real.log (F / p)
    dsimp only [r]
    linarith

end DLMF.EllipticIntegrals
