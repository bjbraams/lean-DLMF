/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.QFamilies
import DLMF.OrthogonalPolynomials.QFamilies.BasicIdentities
import DLMF.QHypergeometric.SearsTransformation
import DLMF.QHypergeometric.Basic.ShiftedFactorials
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Askey–Wilson generating coefficients as a finite convolution

Sears’ terminating balanced transformation (DLMF 17.9.14) turns the Askey–Wilson
representation of DLMF 18.28.1_5 into the convolution of two Gauss-type basic
hypergeometric coefficient sequences. The four lower-product norm conditions ensure
regularity of the original coefficients. The identity holds for arbitrary nonzero complex
Laurent variable, base and first parameter; the other parameters may vanish.

The regular transformation proof uses the foundational index subtraction identity
DLMF 17.2.14. Continuity on a product of punctured neighborhoods removes its additional
transformation denominators, using the proved punctured-regularity APIs of Sears’ transformation.
-/

public noncomputable section
open Complex Finset Filter DLMF.QSeries DLMF.QHypergeometric
open scoped Topology

namespace DLMF.OrthogonalPolynomials
/-- Finite convolution form of the Askey–Wilson polynomial on a regular parameter set. -/
private theorem askeyWilson_eq_qPochhammer_convolution_of_regular
    {a b c d q z : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hz : z ≠ 0)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (hac : ‖a * c‖ < 1)
    (had : ‖a * d‖ < 1) (hcd : ‖c * d‖ < 1) (n : ℕ)
    (hE : qPochhammer (z * q ^ (1 - (n : ℤ)) / c) q n ≠ 0)
    (hF : qPochhammer (z * q ^ (1 - (n : ℤ)) / d) q n ≠ 0) :
    askeyWilson a b c d q n ((z + z⁻¹) / 2) =
      (qPochhammer (a * b) q n * qPochhammer (c * d) q n * qPochhammer q q n) *
      ∑ k ∈ range (n + 1),
        (qPochhammer (a * z) q k * qPochhammer (b * z) q k /
          (qPochhammer (a * b) q k * qPochhammer q q k)) *
        (qPochhammer (c / z) q (n - k) * qPochhammer (d / z) q (n - k) /
          (qPochhammer (c * d) q (n - k) * qPochhammer q q (n - k))) *
        z⁻¹ ^ k * z ^ (n - k) := by
  let Q := q ^ (1 - (n : ℤ))
  let P := q ^ ((n : ℤ) - 1)
  have hQ : Q ≠ 0 := zpow_ne_zero _ hq0
  have hP : P ≠ 0 := zpow_ne_zero _ hq0
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← zpow_add₀ hq0]
    simp
  have hQeq : q * q⁻¹ ^ n = Q := by
    dsimp only [Q]
    rw [zpow_sub₀ hq0, zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
  have hfinite {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) : qPochhammer w q k ≠ 0 :=
    qPochhammer_ne_zero_of_factors hq (one_sub_mul_pow_ne_zero_of_norm hw hq) k
  have hbal : (a * b) * (a * c) * (a * d) =
      (a * z) * (a / z) * (a * b * c * d * P) * q * q⁻¹ ^ n := by
    rw [mul_assoc _ q, hQeq]
    field_simp
    linear_combination -hPQ
  have h1 : (a * z) * q * q⁻¹ ^ n / (a * c) = z * Q / c := by
    rw [mul_assoc _ q, hQeq]
    field_simp
  have h2 : (a * z) * q * q⁻¹ ^ n / (a * d) = z * Q / d := by
    rw [mul_assoc _ q, hQeq]
    field_simp
  have hS := searsSum_transformation_first n hq0 hq
    (mul_ne_zero ha hz) (div_ne_zero ha hz)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) hP)
    (mul_ne_zero ha hb) (mul_ne_zero ha hc) (mul_ne_zero ha hd) hbal
    (hfinite hab n) (hfinite hac n) (hfinite had n)
    (by simpa only [h1] using hE) (by simpa only [h2] using hF)
  have h3 : a * b / (a / z) = b * z := by field_simp
  have h4 : a * b / (a * b * c * d * P) = Q / (c * d) := by
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero ha hb) hc) hd) hP) (mul_ne_zero hc hd)).mpr
    linear_combination -a * b * c * d * hPQ
  have h5 : a * c / (a * z) = c / z := by field_simp
  have h6 : a * d / (a * z) = d / z := by field_simp
  rw [h1, h2, h3, h4, h5, h6] at hS
  have hAW : askeyWilsonLaurent a b c d q n z =
      searsSum q n (a * z) (a / z) (a * b * c * d * P) (a * b) (a * c) (a * d) := by
    unfold askeyWilsonLaurent terminatingBasicHypergeometric searsSum
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one]
    norm_num only [show (1 + (3 : ℤ) - 4) = 0 by norm_num, zpow_zero, mul_one]
    exact sum_congr rfl fun _ _ => by dsimp only [P]; ring
  have hprefix {w : ℂ} (hw : qPochhammer w q n ≠ 0) {k : ℕ} (hk : k ≤ n) :
      qPochhammer w q k ≠ 0 := by
    rw [qPochhammer_split w q hk] at hw
    exact (mul_ne_zero_iff.mp hw).1
  have hrevne {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) {k : ℕ} (hk : k ≤ n) :
      qPochhammer (Q / w) q k ≠ 0 := by
    have he := qPochhammer_mul_pow_reverse hw0 hq0 (n - k) k
    rw [Nat.sub_add_cancel hk] at he
    have ht := hfinite (norm_mul_pow_lt_one hw hq (n - k)) k
    rw [he] at ht
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1
  have hQq : Q / q = q⁻¹ ^ n := by rw [← hQeq]; field_simp
  have hQc : Q / (c / z) = z * Q / c := by field_simp
  have hQd : Q / (d / z) = z * Q / d := by field_simp
  have hterm (k : ℕ) (hk : k ≤ n) :
      (qPochhammer (a * z) q k * qPochhammer (b * z) q k /
        (qPochhammer (a * b) q k * qPochhammer q q k)) *
      (qPochhammer (c / z) q (n - k) * qPochhammer (d / z) q (n - k) /
        (qPochhammer (c * d) q (n - k) * qPochhammer q q (n - k))) *
      z⁻¹ ^ k * z ^ (n - k) =
      z ^ n * (qPochhammer (c / z) q n * qPochhammer (d / z) q n /
        (qPochhammer (c * d) q n * qPochhammer q q n)) *
        (qPochhammer (q⁻¹ ^ n) q k * qPochhammer (a * z) q k *
          qPochhammer (b * z) q k * qPochhammer (Q / (c * d)) q k /
          (qPochhammer (a * b) q k * qPochhammer (z * Q / c) q k *
            qPochhammer (z * Q / d) q k * qPochhammer q q k) * q ^ k) := by
    have hEk := hprefix hE hk
    have hFk := hprefix hF hk
    have hEkr : qPochhammer (Q / (c / z)) q k ≠ 0 := by rw [hQc]; exact hEk
    have hFkr : qPochhammer (Q / (d / z)) q k ≠ 0 := by rw [hQd]; exact hFk
    have hrc := hrevne (mul_ne_zero hc hd) hcd hk
    have hrq := hrevne hq0 hq hk
    have hcsub := qPochhammer_sub_index_ratio (div_ne_zero hc hz) (mul_ne_zero hc hd)
      hq0 hk hEkr hrc
    have hdsub := qPochhammer_sub_index_ratio (div_ne_zero hd hz) hq0
      hq0 hk hFkr hrq
    have hrat : qPochhammer (c / z) q (n - k) * qPochhammer (d / z) q (n - k) /
        (qPochhammer (c * d) q (n - k) * qPochhammer q q (n - k)) =
        (qPochhammer (c / z) q (n - k) / qPochhammer (c * d) q (n - k)) *
        (qPochhammer (d / z) q (n - k) / qPochhammer q q (n - k)) := by ring
    rw [hrat, hcsub, hdsub, hQc, hQd, hQq, pow_sub₀ z hz hk]
    have hcdrat : c * d / (c / z) = d * z := by field_simp
    have hqrat : q / (d / z) = q * z / d := by field_simp
    rw [hcdrat, hqrat]
    simp only [mul_pow, div_pow, inv_pow]
    have hdk : d ^ k ≠ 0 := pow_ne_zero k hd
    have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
    have hCD := hfinite hcd n
    have hQQ := hfinite hq n
    have hABk := hfinite hab k
    have hQQk := hfinite hq k
    dsimp only [Q] at hEk hFk hrc hrq ⊢
    field_simp
  have hconv : (∑ k ∈ range (n + 1),
      (qPochhammer (a * z) q k * qPochhammer (b * z) q k /
        (qPochhammer (a * b) q k * qPochhammer q q k)) *
      (qPochhammer (c / z) q (n - k) * qPochhammer (d / z) q (n - k) /
        (qPochhammer (c * d) q (n - k) * qPochhammer q q (n - k))) *
      z⁻¹ ^ k * z ^ (n - k)) =
      z ^ n * (qPochhammer (c / z) q n * qPochhammer (d / z) q n /
        (qPochhammer (c * d) q n * qPochhammer q q n)) *
        searsSum q n (a * z) (b * z) (Q / (c * d)) (a * b) (z * Q / c) (z * Q / d) := by
    rw [searsSum, mul_sum]
    exact sum_congr rfl fun k hk => hterm k (by simpa using mem_range.mp hk)
  rw [hconv, askeyWilson_laurent_representation hq hab hac had n hz, hAW]
  have hAC := hfinite hac n
  have hAD := hfinite had n
  have hCD := hfinite hcd n
  have hQQ := hfinite hq n
  have haN : a ^ n ≠ 0 := pow_ne_zero n ha
  rw [mul_pow] at hS
  rw [inv_pow]
  field_simp
  linear_combination qPochhammer (a * b) q n * hS
/-- Finite convolution identity without artificial exclusions of zero or removable
transformation parameters. The four displayed product norms ensure the original denominators
are regular; the Laurent variable is any nonzero complex number. -/
theorem askeyWilson_eq_qPochhammer_convolution {a b c d q z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (hac : ‖a * c‖ < 1)
    (had : ‖a * d‖ < 1) (hcd : ‖c * d‖ < 1) (n : ℕ) :
    askeyWilson a b c d q n ((z + z⁻¹) / 2) =
      (qPochhammer (a * b) q n * qPochhammer (c * d) q n * qPochhammer q q n) *
      ∑ k ∈ range (n + 1),
        (qPochhammer (a * z) q k * qPochhammer (b * z) q k /
          (qPochhammer (a * b) q k * qPochhammer q q k)) *
        (qPochhammer (c / z) q (n - k) * qPochhammer (d / z) q (n - k) /
          (qPochhammer (c * d) q (n - k) * qPochhammer q q (n - k))) *
        z⁻¹ ^ k * z ^ (n - k) := by
  let F : ℂ × ℂ × ℂ → ℂ := fun p => askeyWilson a p.1 p.2.1 p.2.2 q n ((z + z⁻¹) / 2)
  let G : ℂ × ℂ × ℂ → ℂ := fun p =>
    (qPochhammer (a * p.1) q n * qPochhammer (p.2.1 * p.2.2) q n * qPochhammer q q n) *
    ∑ k ∈ range (n + 1),
      (qPochhammer (a * z) q k * qPochhammer (p.1 * z) q k /
        (qPochhammer (a * p.1) q k * qPochhammer q q k)) *
      (qPochhammer (p.2.1 / z) q (n - k) * qPochhammer (p.2.2 / z) q (n - k) /
        (qPochhammer (p.2.1 * p.2.2) q (n - k) * qPochhammer q q (n - k))) *
      z⁻¹ ^ k * z ^ (n - k)
  have hfinite {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) : qPochhammer w q k ≠ 0 :=
    qPochhammer_ne_zero_of_factors hq (one_sub_mul_pow_ne_zero_of_norm hw hq) k
  have hprod {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) :
      (∏ j ∈ range k, (1 - w * q ^ j)) ≠ 0 := by
    simpa only [← qPochhammer_eq_prod] using hfinite hw k
  have hF : Continuous F := by
    dsimp only [F, askeyWilson]
    simp only [qPochhammer_eq_prod]
    fun_prop
  have hG : ContinuousAt G (b, c, d) := by
    dsimp only [G]
    simp only [qPochhammer_eq_prod]
    fun_prop (disch := first | exact mul_ne_zero (hprod hab _) (hprod hq _) |
      exact mul_ne_zero (hprod hcd _) (hprod hq _))
  let L := (𝓝[≠] b) ×ˢ ((𝓝[≠] c) ×ˢ (𝓝[≠] d))
  have hbt : Tendsto (fun p : ℂ × ℂ × ℂ => p.1) L (𝓝[≠] b) := tendsto_fst
  have hct : Tendsto (fun p : ℂ × ℂ × ℂ => p.2.1) L (𝓝[≠] c) :=
    tendsto_fst.comp tendsto_snd
  have hdt : Tendsto (fun p : ℂ × ℂ × ℂ => p.2.2) L (𝓝[≠] d) :=
    tendsto_snd.comp tendsto_snd
  have hbnh := hbt.mono_right nhdsWithin_le_nhds
  have hcnh := hct.mono_right nhdsWithin_le_nhds
  have hdnh := hdt.mono_right nhdsWithin_le_nhds
  have ht := hbnh.prodMk_nhds (hcnh.prodMk_nhds hdnh)
  have hne (x : ℂ) : ∀ᶠ y : ℂ in 𝓝[≠] x, y ≠ 0 := by
    by_cases hx : x = 0
    · subst x
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)
  have hbnz := hbt.eventually (hne b)
  have hcnz := hct.eventually (hne c)
  have hdnz := hdt.eventually (hne d)
  have hEt := hct.eventually (SearsTransformation.eventually_qPochhammer_div_ne_zero
    (z * q ^ (1 - (n : ℤ))) q c n)
  have hFt := hdt.eventually (SearsTransformation.eventually_qPochhammer_div_ne_zero
    (z * q ^ (1 - (n : ℤ))) q d n)
  have hAB := ((hbnh.const_mul a).norm).eventually (gt_mem_nhds hab)
  have hAC := ((hcnh.const_mul a).norm).eventually (gt_mem_nhds hac)
  have hAD := ((hdnh.const_mul a).norm).eventually (gt_mem_nhds had)
  have hCD := ((hcnh.mul hdnh).norm).eventually (gt_mem_nhds hcd)
  have heq : F =ᶠ[L] G := by
    filter_upwards [hbnz, hcnz, hdnz, hEt, hFt, hAB, hAC, hAD, hCD] with
      p hb hc hd hE hF hab hac had hcd
    exact askeyWilson_eq_qPochhammer_convolution_of_regular ha hb hc hd hz hq0 hq
      hab hac had hcd n hE hF
  have : L.NeBot := by dsimp only [L]; infer_instance
  have hlimF : Tendsto F L (𝓝 (F (b, c, d))) := hF.continuousAt.tendsto.comp ht
  have hlimG : Tendsto G L (𝓝 (G (b, c, d))) := hG.tendsto.comp ht
  have hvalue : F (b, c, d) = G (b, c, d) :=
    tendsto_nhds_unique hlimF (hlimG.congr' heq.symm)
  dsimp only [F, G] at hvalue
  exact hvalue
end DLMF.OrthogonalPolynomials
