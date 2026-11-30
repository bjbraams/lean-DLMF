/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.SymmetricAddition.FirstAndSecondKinds
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.Addition
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Symmetric elliptic addition of the third kind (DLMF §19.26(i))

For nonnegative Carlson nodes with at most one zero and a positive fourth argument, the
two shifted `R_J` integrals and an `R_C` correction add to the unshifted `R_J`.
The two shifts are the positive intersections of a secant with the cubic under the
square root. Its slope gives the lower limit for the quadratic-kernel correction.

## Main result

* `symmetricEllipticRJ_add_symmetricEllipticRJ`: DLMF 19.26.9 and 19.26.10. The proof differentiates
  the tail integrals along the secant, then sends the first shift to infinity.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace DLMF.EllipticIntegrals
namespace ThirdKindAddition

/-- The positive square root of the cubic defining the real Carlson integrands. -/
private def rootProduct (x y z t : ℝ) : ℝ :=
  √((t + x) * (t + y) * (t + z))

/-- The slope from the negative point over zero to the positive point over the shift. -/
private def chordSlope (x y z t : ℝ) : ℝ :=
  (rootProduct x y z 0 + rootProduct x y z t) / t

/-- The other positive root of the intersection of the chord and the cubic. -/
private def complementaryShift (x y z t : ℝ) : ℝ :=
  chordSlope x y z t ^ 2 - t - x - y - z

/-- The square of the root product on the nonnegative ray. -/
private lemma rootProduct_sq {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    rootProduct x y z t ^ 2 = (t + x) * (t + y) * (t + z) :=
  Real.sq_sqrt (by positivity)

/-- The root product is strictly positive at a positive shift. -/
private lemma rootProduct_pos {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 < t) :
    0 < rootProduct x y z t :=
  Real.sqrt_pos.mpr (by positivity)

/-- The chord takes the positive root value at its first shifted point. -/
private lemma chordSlope_mul {x y z t : ℝ} (ht : 0 < t) :
    chordSlope x y z t * t = rootProduct x y z 0 + rootProduct x y z t :=
  div_mul_cancel₀ _ ht.ne'

/-- The product of the two shifts is determined by the linear coefficient of the cubic. -/
private lemma mul_complementaryShift {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 < t) :
    t * complementaryShift x y z t =
      x * y + x * z + y * z + 2 * rootProduct x y z 0 * chordSlope x y z t := by
  have h₀ := rootProduct_sq hx hy hz (t := 0) le_rfl
  simp only [zero_add] at h₀
  have h₁ := rootProduct_sq hx hy hz ht.le
  have h₂ := chordSlope_mul (x := x) (y := y) (z := z) ht
  have h₃ := congrArg (fun u : ℝ => u ^ 2) h₂
  apply (mul_left_cancel₀ ht.ne')
  unfold complementaryShift
  linear_combination h₃ - h₀ + h₁ - 2 * rootProduct x y z 0 * h₂

/-- The complementary shift stays strictly positive. -/
private lemma complementaryShift_pos {x y z t : ℝ} (h : CarlsonNonnegDomain x y z) (ht : 0 < t) :
    0 < complementaryShift x y z t := by
  obtain ⟨hx, hy, hz, h₀x, h₀y⟩ := h
  have hsum : 0 < x * y + x * z + y * z := by
    rcases hx.eq_or_lt with rfl | hx
    · obtain ⟨hy, hz⟩ := h₀x rfl
      positivity
    · rcases hy.eq_or_lt with rfl | hy
      · have hz := h₀y rfl
        positivity
      · positivity
  have h₀ : 0 ≤ rootProduct x y z 0 := Real.sqrt_nonneg _
  have h₁ := rootProduct_pos hx hy hz ht
  have hs : 0 < chordSlope x y z t := div_pos (add_pos_of_nonneg_of_pos h₀ h₁) ht
  apply (mul_pos_iff_of_pos_left ht).mp
  rw [mul_complementaryShift hx hy hz ht]
  positivity

/-- The factorization of the difference of the cubic and the square of its chord. -/
private lemma cubic_sub_chord_sq {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 < t) (u : ℝ) :
    (u + x) * (u + y) * (u + z) -
      (chordSlope x y z t * u - rootProduct x y z 0) ^ 2 =
        u * (u - t) * (u - complementaryShift x y z t) := by
  have h₀ := rootProduct_sq hx hy hz (t := 0) le_rfl
  simp only [zero_add] at h₀
  have h₁ := mul_complementaryShift hx hy hz ht
  unfold complementaryShift at h₁ ⊢
  linear_combination -h₀ - u * h₁

/-- The chord takes the positive root value at its other shifted point. -/
private lemma rootProduct_complementaryShift {x y z t : ℝ} (h : CarlsonNonnegDomain x y z)
    (ht : 0 < t) :
    rootProduct x y z (complementaryShift x y z t) =
      chordSlope x y z t * complementaryShift x y z t - rootProduct x y z 0 := by
  have ⟨hx, hy, hz, _, _⟩ := h
  let m := complementaryShift x y z t
  let q := chordSlope x y z t
  let P := rootProduct x y z 0
  have hm := complementaryShift_pos h ht
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hq : 0 < q := div_pos (add_pos_of_nonneg_of_pos hP (rootProduct_pos hx hy hz ht)) ht
  have hqsq : q ^ 2 = t + m + x + y + z := by dsimp only [m, q, complementaryShift]; ring
  have hq₂ : 0 ≤ 2 * q ^ 2 - t := by linarith
  have hm_eq : t * m = x * y + x * z + y * z + 2 * P * q := mul_complementaryShift hx hy hz ht
  have hqp : 0 ≤ q * m - P := by
    apply (mul_nonneg_iff_of_pos_left ht).mp
    calc
      _ = q * (x * y + x * z + y * z) + P * (2 * q ^ 2 - t) := by linear_combination q * hm_eq
      _ ≥ 0 := by positivity
  have hsq := cubic_sub_chord_sq hx hy hz ht m
  change (m + x) * (m + y) * (m + z) - (q * m - P) ^ 2 = m * (m - t) * (m - m) at hsq
  simp only [sub_self, mul_zero] at hsq
  change √((m + x) * (m + y) * (m + z)) = q * m - P
  rw [sub_eq_zero.mp hsq, Real.sqrt_sq hqp]

/-- The square root in the third-kind correction term is the absolute value of the chord
at the negative parameter. -/
private lemma correction_difference_eq_sq {x y z p t : ℝ} (h : CarlsonNonnegDomain x y z)
    (ht : 0 < t) :
    let γ := p * (p + t) * (p + complementaryShift x y z t)
    let δ := (p - x) * (p - y) * (p - z)
    γ - δ = (p * chordSlope x y z t + rootProduct x y z 0) ^ 2 := by
  dsimp only
  have hcubic := cubic_sub_chord_sq h.1 h.2.1 h.2.2.1 ht (-p)
  linear_combination hcubic

/-- The derivative of the secant slope in terms of the difference of the shifts. -/
private lemma hasDerivAt_chordSlope {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 0 < t) : HasDerivAt (chordSlope x y z)
      ((t - complementaryShift x y z t) / (2 * rootProduct x y z t)) t := by
  let m := complementaryShift x y z t
  let q := chordSlope x y z t
  let P := rootProduct x y z 0
  let Q := rootProduct x y z t
  let f' := (t + x) * (t + y) + (t + x) * (t + z) + (t + y) * (t + z)
  have hQQ : 0 < Q := rootProduct_pos hx hy hz ht
  have hq : q * t = P + Q := chordSlope_mul ht
  have hq₂ : q ^ 2 = t + m + x + y + z := by dsimp only [m, q, complementaryShift]; ring
  have htm : t * m = x * y + x * z + y * z + 2 * P * q := mul_complementaryShift hx hy hz ht
  have hf' : f' - 2 * q * Q = t * (t - m) := by
    dsimp only [f']
    linear_combination -2 * t * hq₂ - htm + 2 * q * hq
  have hprod : 0 < (t + x) * (t + y) * (t + z) := by positivity
  have hf : HasDerivAt (fun u => (u + x) * (u + y) * (u + z)) f' t := by
    convert ((((hasDerivAt_id t).add_const x).mul
      ((hasDerivAt_id t).add_const y)).mul ((hasDerivAt_id t).add_const z)) using 1
    · funext u
      simp only [Pi.mul_apply, id_eq]
    · simp only [id_eq, Pi.mul_apply]
      ring
  have hQ : HasDerivAt (rootProduct x y z) (f' / (2 * Q)) t := by
    change HasDerivAt (fun u => √((u + x) * (u + y) * (u + z))) (f' / (2 * Q)) t
    simpa only [Q, rootProduct, div_eq_inv_mul] using hf.sqrt hprod.ne'
  refine ((hQ.const_add P).div (hasDerivAt_id t) ht.ne').congr_deriv ?_
  change (f' / (2 * Q) * t - (P + Q) * 1) / t ^ 2 = (t - m) / (2 * Q)
  rw [← hq]
  field_simp [hQQ.ne']
  linear_combination hf'

/-- The derivative of the complementary shift comes from the chord intersection. -/
private lemma hasDerivAt_complementaryShift {x y z t : ℝ} (h : CarlsonNonnegDomain x y z)
    (ht : 0 < t) :
    HasDerivAt (complementaryShift x y z)
      (-rootProduct x y z (complementaryShift x y z t) / rootProduct x y z t) t := by
  let m := complementaryShift x y z t
  let q := chordSlope x y z t
  let P := rootProduct x y z 0
  let Q := rootProduct x y z t
  have hQQ : 0 < Q := rootProduct_pos h.1 h.2.1 h.2.2.1 ht
  have hq : q * t = P + Q := chordSlope_mul ht
  have hqD := hasDerivAt_chordSlope h.1 h.2.1 h.2.2.1 ht
  have hs := ((hqD.pow 2).sub (hasDerivAt_id t)).sub_const x |>.sub_const y |>.sub_const z
  refine hs.congr_deriv ?_
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change 2 * q * ((t - m) / (2 * Q)) - 1 = -rootProduct x y z m / Q
  rw [rootProduct_complementaryShift h ht]
  change 2 * q * ((t - m) / (2 * Q)) - 1 = -(q * m - P) / Q
  field_simp [hQQ.ne']
  linear_combination hq

/-- The chord slope grows to infinity as the first shift tends to infinity. -/
private lemma tendsto_chordSlope_atTop {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Tendsto (chordSlope x y z) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h₀ : 0 ≤ rootProduct x y z 0 := Real.sqrt_nonneg _
  have htQ : t * √t ≤ rootProduct x y z t := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change (t * √t) ^ 2 ≤ rootProduct x y z t ^ 2
    rw [mul_pow, Real.sq_sqrt ht.le, rootProduct_sq hx hy hz ht.le]
    have hxy : t * t ≤ (t + x) * (t + y) :=
      mul_le_mul (le_add_of_nonneg_right hx) (le_add_of_nonneg_right hy) ht.le (by positivity)
    simpa only [pow_two] using mul_le_mul hxy (le_add_of_nonneg_right hz)
      ht.le (by positivity)
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm]
  exact htQ.trans (le_add_of_nonneg_left h₀)

/-- The complementary shift tends to zero along the positive ray. -/
private lemma tendsto_complementaryShift_atTop {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : Tendsto (complementaryShift x y z) atTop (𝓝 0) := by
  let P := rootProduct x y z 0
  have hI : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h (c : ℝ) : Tendsto (fun t : ℝ => 1 + c * t⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using (hI.const_mul c).const_add 1
  let v : ℝ → ℝ := fun t => (1 + x * t⁻¹) * (1 + y * t⁻¹) * (1 + z * t⁻¹) * t⁻¹
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [mul_one, mul_zero] using (((h x).mul (h y)).mul (h z)).mul hI
  have hV : Tendsto (fun t => √(v t)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hv
  have hq : Tendsto (fun t => P * (t⁻¹) ^ 2 + √(v t)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      ((hI.pow 2).const_mul P).add hV
  have hlim : Tendsto (fun t => (x * y + x * z + y * z) * t⁻¹ +
      (2 * P) * (P * (t⁻¹) ^ 2 + √(v t))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hI.const_mul (x * y + x * z + y * z)).add (hq.const_mul (2 * P))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hv₀ : 0 ≤ v t := by dsimp only [v]; positivity
  have hQ : rootProduct x y z t / t ^ 2 = √(v t) := by
    apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg t)) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt (show 0 ≤ (t + x) * (t + y) * (t + z) by positivity),
      Real.sq_sqrt hv₀]
    dsimp only [v]
    field_simp
  have hq_eq : chordSlope x y z t / t = P * (t⁻¹) ^ 2 + √(v t) := by
    rw [← hQ, chordSlope]
    change (P + rootProduct x y z t) / t / t = _
    ring
  rw [← hq_eq]
  apply (mul_left_cancel₀ ht.ne')
  rw [mul_complementaryShift hx hy hz ht]
  field_simp
  ring

/-- The complex third-kind kernel with its original normalization omitted. -/
private def kernel (x y z p t : ℝ) : ℂ :=
  (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹

/-- The third-kind kernel on the positive real integration ray. -/
private lemma kernel_eq_ofReal {x y z p t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) :
    kernel x y z p t = (((rootProduct x y z t * (t + p))⁻¹ : ℝ) : ℂ) := by
  unfold kernel rootProduct carlsonRootProduct
  rw [← ofReal_add, ← ofReal_add, ← ofReal_add,
    Carlson.ofReal_cpow_half (by positivity : 0 ≤ t + x),
    Carlson.ofReal_cpow_half (by positivity : 0 ≤ t + y),
    Carlson.ofReal_cpow_half (by positivity : 0 ≤ t + z)]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (t + x) * (t + y)),
    Real.sqrt_mul (by positivity : 0 ≤ t + x)]
  push_cast
  rfl

/-- The real third-kind kernel is continuous at positive points. -/
private lemma continuousAt_kernel {x y z p t : ℝ} (h : CarlsonNonnegDomain x y z)
    (hp : 0 < p) (ht : 0 < t) : ContinuousAt (kernel x y z p) t := by
  have hc : Continuous (fun u => rootProduct x y z u * (u + p)) := by
    unfold rootProduct
    fun_prop
  have ht₀ : rootProduct x y z t * (t + p) ≠ 0 :=
    mul_ne_zero (rootProduct_pos h.1 h.2.1 h.2.2.1 ht).ne' (by positivity)
  refine (Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt.inv₀ ht₀)).congr ?_
  filter_upwards [eventually_gt_nhds ht] with u hu
  exact (kernel_eq_ofReal h.1 h.2.1 h.2.2.1 hu.le).symm

/-- The real third-kind kernel is integrable with any admissible choice of its nodes. -/
private lemma integrableOn_kernel {x y z p : ℝ} (h : CarlsonNonnegDomain x y z) (hp : 0 < p) :
    IntegrableOn (kernel x y z p) (Ioi 0) := by
  obtain ⟨hx, hy, hz, h₀x, h₀y⟩ := h
  rcases hx.eq_or_lt with rfl | hx
  · obtain ⟨hy, hz⟩ := h₀x rfl
    unfold kernel carlsonRootProduct
    simpa only [ofReal_zero] using
      integrableOn_symmetricEllipticRJ_integrand (Or.inr rfl)
        (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz) (ofReal_mem_slitPlane.mpr hp)
  · exact (integrableOn_carlsonRootProduct_inv_of_nonneg hx hy hz
      (fun hh => (h₀y hh).ne') hp).2

/-- Translating the four arguments of `R_J` turns it into a tail integral. -/
private lemma symmetricEllipticRJ_eq_mul_tail {x y z p t : ℝ} (hp : 0 < p + t) :
    symmetricEllipticRJ (x + t : ℝ) (y + t : ℝ) (z + t : ℝ) (p + t : ℝ) =
      (3 / 2 : ℂ) * ∫ u in Ioi t, kernel x y z p u := by
  have hn := not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hp)
  simp only [symmetricEllipticRJ, hn, ↓reduceIte]
  have hset : (fun u : ℝ => u + t) ⁻¹' Ioi t = Ioi 0 := by ext u; simp
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (Homeomorph.addRight t).measurableEmbedding (kernel x y z p) (Ioi t)
  rw [hset] at hshift
  rw [← hshift]
  congr 1
  simp only [kernel, carlsonRootProduct, ofReal_add, add_left_comm, add_comm]

/-- The derivative of the quadratic tail that occurs in the third-kind correction. -/
lemma hasDerivAt_quadraticTail {a δ : ℝ} (ha : 0 < a) (hδ : 0 < a ^ 2 + δ) :
    HasDerivAt (fun b => ∫ u in Ioi b, ((u ^ 2 + δ : ℝ) : ℂ)⁻¹)
      (-((a ^ 2 + δ : ℝ) : ℂ)⁻¹) a := by
  let b := (√(max 0 (-δ)) + a) / 2
  have hf : √(max 0 (-δ)) < a := (Real.sqrt_lt' ha).mpr
    (max_lt (sq_pos_of_pos ha) (by linarith))
  have hb₁ : √(max 0 (-δ)) < b := by dsimp only [b]; linarith
  have hb₂ : b < a := by dsimp only [b]; linarith
  have hb : 0 < b := (Real.sqrt_nonneg _).trans_lt hb₁
  have hmax := (Real.sqrt_lt' hb).mp hb₁
  have hbδ : 0 < b ^ 2 + δ := by linarith [(le_max_right 0 (-δ)).trans_lt hmax]
  have hI := (symmetricEllipticRC_eq_integral_quadratic_tail (sq_nonneg b) hbδ).1
  rw [Real.sqrt_sq hb.le] at hI
  have hI' : IntegrableOn (fun u : ℝ => ((u ^ 2 + δ : ℝ) : ℂ)⁻¹) (Ioi b) := by
    convert hI using 1
    funext u
    congr 2
    ring
  have hc : ContinuousAt (fun u : ℝ => ((u ^ 2 + δ : ℝ) : ℂ)) a := by fun_prop
  exact hI'.hasDerivAt_integral_Ioi (hc.inv₀ (ofReal_ne_zero.mpr hδ.ne')) hb₂

/-- The sum of the two third-kind tails and twice the correction tail is constant. -/
private lemma add_tails_add_correction_eq_integral {x y z p l : ℝ} (h : CarlsonNonnegDomain x y z)
    (hp : 0 < p) (hl : 0 < l) :
    let δ := (p - x) * (p - y) * (p - z)
    let a := p * chordSlope x y z l + rootProduct x y z 0
    (∫ u in Ioi l, kernel x y z p u) +
      (∫ u in Ioi (complementaryShift x y z l), kernel x y z p u) +
      2 * (∫ u in Ioi a, ((u ^ 2 + δ : ℝ) : ℂ)⁻¹) = ∫ u in Ioi 0, kernel x y z p u := by
  have ⟨hx, hy, hz, _, _⟩ := h
  let M := complementaryShift x y z
  let A := fun t => p * chordSlope x y z t + rootProduct x y z 0
  let δ := (p - x) * (p - y) * (p - z)
  let T := fun t => ∫ u in Ioi t, kernel x y z p u
  let C := fun a => ∫ u in Ioi a, ((u ^ 2 + δ : ℝ) : ℂ)⁻¹
  let F := fun t => T t + T (M t) + 2 * C (A t)
  have hA (t : ℝ) (ht : 0 < t) : 0 < A t := by
    have hP : 0 ≤ rootProduct x y z 0 := Real.sqrt_nonneg _
    have hQ := rootProduct_pos hx hy hz ht
    have hq : 0 < chordSlope x y z t := div_pos (add_pos_of_nonneg_of_pos hP hQ) ht
    exact add_pos_of_pos_of_nonneg (mul_pos hp hq) hP
  have hδ (t : ℝ) (ht : 0 < t) : A t ^ 2 + δ = p * (p + t) * (p + M t) := by
    have H := correction_difference_eq_sq (p := p) h ht
    dsimp only at H
    linear_combination -H
  have hI := integrableOn_kernel h hp
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt F 0 t := by
    have hm : 0 < M t := complementaryShift_pos h ht
    have hat := hA t ht
    have hδt : 0 < A t ^ 2 + δ := by rw [hδ t ht]; positivity
    have dT := hI.hasDerivAt_integral_Ioi (continuousAt_kernel h hp ht) ht
    have dT' := hI.hasDerivAt_integral_Ioi (continuousAt_kernel h hp hm) hm
    have dM := hasDerivAt_complementaryShift h ht
    have dA := ((hasDerivAt_chordSlope hx hy hz ht).const_mul p).add_const (rootProduct x y z 0)
    have dC := hasDerivAt_quadraticTail hat hδt
    have D := (dT.add (dT'.scomp t dM)).add ((dC.scomp t dA).const_mul (2 : ℂ))
    refine D.congr_deriv ?_
    rw [kernel_eq_ofReal hx hy hz ht.le, kernel_eq_ofReal hx hy hz hm.le, hδ t ht]
    simp only [Complex.real_smul]
    push_cast
    rw [show complementaryShift x y z t = M t from rfl,
      add_comm (t : ℂ) p, add_comm (M t : ℂ) p]
    have ht0 : (rootProduct x y z t : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (rootProduct_pos hx hy hz ht).ne'
    have hm0 : (rootProduct x y z (M t) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (rootProduct_pos hx hy hz hm).ne'
    have hpt : (p : ℂ) + t ≠ 0 := by exact_mod_cast (show 0 < p + t by positivity).ne'
    have hpm : (p : ℂ) + M t ≠ 0 := by exact_mod_cast (show 0 < p + M t by positivity).ne'
    field_simp [ht0, hm0, hpt, hpm, ofReal_ne_zero.mpr hp.ne']
    ring
  have hConst (t : ℝ) (ht : 0 < t) : F t = F l :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun u hu => (hD u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hD u hu).deriv) ht hl
  have hFl : Tendsto F atTop (𝓝 (F l)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hConst t ht).symm
  have hM₀ : Tendsto M atTop (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_complementaryShift_atTop hx hy hz, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (complementaryShift_pos h ht).le
  have hATop : Tendsto A atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop hp (tendsto_chordSlope_atTop hx hy hz))
  have hF₀ : Tendsto F atTop (𝓝 (T 0)) := by
    have hT := tendsto_integral_Ioi_zero (μ := volume) (f := kernel x y z p) tendsto_id
    have hT₀ : Tendsto T (𝓝[Ici 0] 0) (𝓝 (T 0)) := hI.continuousWithinAt_Ici_primitive_Ioi
    have hTM := hT₀.comp hM₀
    have hC := tendsto_integral_Ioi_zero (μ := volume) (f := fun u => ((u ^ 2 + δ : ℝ) : ℂ)⁻¹) hATop
    simpa only [F, T, C, Function.comp_def, id_eq, zero_add, mul_zero, add_zero] using
      (hT.add hTM).add (hC.const_mul (2 : ℂ))
  exact tendsto_nhds_unique hFl hF₀

end ThirdKindAddition

open ThirdKindAddition in
/-- DLMF 19.26.9 with 19.26.10: `R_J(x + λ, y + λ, z + λ, p + λ) + R_J(x + μ, y + μ, z + μ, p + μ)
= R_J(x, y, z, p) - 3 R_C(γ - δ, γ)`, `γ = p(p + λ)(p + μ)`, `δ = (p - x)(p - y)(p - z)`, with
`λ, μ` as in (19.26.1)–(19.26.2) and `p > 0` (the identity fails for `p < 0`). -/
@[dlmf 19.26.E9, dlmf 19.26.E10]
theorem symmetricEllipticRJ_add_symmetricEllipticRJ {x y z p l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hp : 0 < p)
    (hl : 0 < l) (hm : 0 < m)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    let γ := p * (p + l) * (p + m)
    let δ := (p - x) * (p - y) * (p - z)
    symmetricEllipticRJ ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) ((p + l : ℝ) : ℂ) +
        symmetricEllipticRJ ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ)
            ((p + m : ℝ) : ℂ) =
      symmetricEllipticRJ x y z p - 3 * symmetricEllipticRC ((γ - δ : ℝ) : ℂ) (γ : ℂ) := by
  let γ := p * (p + l) * (p + m)
  let δ := (p - x) * (p - y) * (p - z)
  let a := p * chordSlope x y z l + rootProduct x y z 0
  have hmEq : complementaryShift x y z l = m := by
    rw [(symmetricElliptic_addition_mu_iff h hl).mp hμ]
    unfold complementaryShift chordSlope rootProduct
    simp only [zero_add, add_comm l, div_pow]
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have ha : 0 ≤ a := by
    have hP : 0 ≤ rootProduct x y z 0 := Real.sqrt_nonneg _
    have hQ := rootProduct_pos h.1 h.2.1 h.2.2.1 hl
    have hq : 0 < chordSlope x y z l := div_pos (add_pos_of_nonneg_of_pos hP hQ) hl
    dsimp only [a]
    positivity
  have hγδ : γ - δ = a ^ 2 := by
    have H := correction_difference_eq_sq (p := p) h hl
    dsimp only at H
    rw [hmEq] at H
    exact H
  have hRC := (symmetricEllipticRC_eq_integral_quadratic_tail
    (show 0 ≤ γ - δ by rw [hγδ]; positivity) hγ).2
  rw [hγδ, Real.sqrt_sq ha] at hRC
  have hRC' : symmetricEllipticRC (γ - δ : ℝ) γ =
      ∫ u in Ioi a, ((u ^ 2 + δ : ℝ) : ℂ)⁻¹ := by
    rw [hγδ, hRC]
    congr with u
    congr 2
    linear_combination hγδ
  have H := add_tails_add_correction_eq_integral h hp hl
  dsimp only at H
  rw [hmEq] at H
  change (∫ u in Ioi l, kernel x y z p u) + (∫ u in Ioi m, kernel x y z p u) +
    2 * (∫ u in Ioi a, ((u ^ 2 + δ : ℝ) : ℂ)⁻¹) = _ at H
  change _ = symmetricEllipticRJ x y z p - 3 * symmetricEllipticRC (γ - δ : ℝ) γ
  rw [hRC',
    symmetricEllipticRJ_eq_mul_tail (show 0 < p + l by positivity),
    symmetricEllipticRJ_eq_mul_tail (show 0 < p + m by positivity)]
  have h₀ := symmetricEllipticRJ_eq_mul_tail (x := x) (y := y) (z := z) (p := p) (t := 0)
    (by rwa [add_zero])
  simp only [add_zero] at h₀
  rw [h₀]
  linear_combination (3 / 2 : ℂ) * H

end DLMF.EllipticIntegrals
