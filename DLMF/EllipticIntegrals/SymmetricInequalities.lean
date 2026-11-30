/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Carlson.Elliptic.Applications
import Carlson.Elliptic.CapacityBound
import Carlson.Mean.Capacity
import Carlson.Mean.StrictOrder
public import DLMF.EllipticIntegrals.Inequalities
import DLMF.EllipticIntegrals.IncompleteInequalities
public import DLMF.EllipticIntegrals.Symmetric
import DLMF.EllipticIntegrals.SymmetricQuadratic
import DLMF.EllipticIntegrals.Quadratic
import DLMF.EllipticIntegrals.AGMSequences
import DLMF.EllipticIntegrals.SymmetricSpecialCases
import DLMF.EllipticIntegrals.SymmetricSpecialValues
import DLMF.EllipticIntegrals.CompleteSecondKindBounds
import DLMF.EllipticIntegrals.SymmetricBounds
import DLMF.EllipticIntegrals.Legendre
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inequalities for the symmetric elliptic integrals (DLMF §19.24)

Inequalities for the complete integrals (§19.24(i)) and the incomplete integrals (§19.24(ii)).
All variables are real and positive (or nonnegative where DLMF says so); on such arguments the
symmetric integrals of `DLMF.EllipticIntegrals` are real, and the inequalities are stated for
their real parts (`symmetricEllipticRF_ofReal_im` etc. record that the imaginary parts vanish).

## Main results

* `symmetricEllipticRF_zero_log_bounds`, `symmetricEllipticRG_zero_bounds`,
  `symmetricEllipticRG_zero_sq_bounds`, `symmetricEllipticRJ_zero_bounds`: bounds for
  `R_F(0, y, z)`, `R_G(0, y, z)`, `R_G(0, y², z²)` and `R_J(0, y, z, p)` (DLMF 19.24.1–19.24.4).
* `symmetricEllipticRF_zero_agm_bounds`: the AGM bounds `1/aₙ ≤ (2/π) R_F(0, a₀², g₀²) ≤ 1/gₙ`
  (DLMF 19.24.5, 19.24.6).
* `ellipsePerimeter_eq_symmetricEllipticRG`: `L(a, b) = 8 R_G(0, a², b²)` (DLMF 19.24.7).
* `symmetricEllipticRF_symmetricEllipticRG_complete_bounds`,
  `symmetricEllipticRG_div_symmetricEllipticRF_agm_bounds`: DLMF 19.24.8 and Neuman's bounds
  19.24.9.
* `symmetricEllipticRF_ge`, `symmetricEllipticRF_le`, `symmetricEllipticRJ_bounds`,
  `symmetricEllipticRG_bounds`: bounds by elementary means (DLMF 19.24.10–19.24.12).
* `symmetricEllipticR_mul_neg_gt`, `symmetricEllipticRF_symmetricEllipticRG_gt`: Neuman's bounds
  (DLMF 19.24.13, 19.24.14).
* `symmetricEllipticRF_symmetricEllipticRC_bounds`: `R_C(x, (y+z)/2) ≤ R_F(x, y, z) ≤ R_C(x, √(yz))`
  (DLMF 19.24.15).

## Implementation notes

* The condition `y ≤ z` in (19.24.1)–(19.24.2) only identifies the smaller variable
  (19.24.i.p1). `R_D(0, y, z)` is the case `p = z` of (19.24.4) (19.24.i.p2). The perimeter in
  (19.24.7) is `ellipsePerimeter` of §19.9(i), so the approximations of §19.9(i) apply
  (19.24.i.p4). The bounds (19.24.10)–(19.24.12) are special cases of Carlson (1966),
  Theorems 2 and 3 ("all variables are positive", 19.24.ii.p1); the cases `R_C`, `R_D` are
  included (19.24.Px1.p1).
* The lower bound in (19.24.10) comes from `lean-codes`' capacity bound
  `Carlson.inv_dupMean_le_carlsonRF_sq` (Carlson 1966, Theorem 3). The AGM bounds in
  (19.24.5) use the RF–AGM identity from §19.22 and Mathlib's `NNReal.agmSequences` bounds.
  The upper bound in (19.24.10) uses monotonicity of Carlson's hypergeometric mean;
  (19.24.13)–(19.24.14) use strict exponential Jensen inequalities for the real R-averages.
  The `R_J` bounds use the five-node capacity inequality and order monotonicity; the `R_G`
  bounds are Jensen bounds before and after Euler transformation. The `R_F`–`R_C` bounds in
  (19.24.15) compare the real integral kernels using strict arithmetic–geometric mean
  inequalities and `lean-codes`' `integral_lt_integral_of_ae_lt`. The complete `R_G` bounds
  in (19.24.2) use `Carlson.carlsonRE_eq_compEllIntEk` and the bounds for `E(k)` from §19.9.
* The complete `R_J` bounds (19.24.4) use the three-node R-average: order monotonicity gives
  the upper bound, and Euler transformation followed by Jensen gives the lower bound.
* The perimeter identity (19.24.7) uses the positive-semiaxis formula
  `Carlson.ellipse_perimeter` from `lean-codes` and checks the degenerate semiaxes directly.
  Reflection and periodicity reduce the full arc-length integral to a quadrant for every real
  pair of semiaxes.

## References

* NIST DLMF §19.24.
* B. C. Carlson, *Some inequalities for hypergeometric functions*, Proc. AMS 17 (1966);
  formalized in `lean-codes` (`Carlson.Mean.*`, `Carlson.Elliptic.CapacityBound`).
* E. Neuman, *Bounds for symmetric elliptic integrals*, J. Approx. Theory 122 (2003).
-/

public noncomputable section

open Complex Set MeasureTheory
open scoped Real NNReal

namespace DLMF.EllipticIntegrals

/-! ### Reality on nonnegative arguments -/

/-- For `t + r ≥ 0`, the principal square root of the real number `t + r` is `√(t + r)`. -/
private lemma ofReal_add_ofReal_cpow_half {t r : ℝ} (h : 0 ≤ t + r) :
    ((t : ℂ) + (r : ℂ)) ^ (1 / 2 : ℂ) = ((√(t + r) : ℝ) : ℂ) := by
  rw [← ofReal_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow h, Real.sqrt_eq_rpow]

/-- For real arguments with `t + x, t + y, t + z ≥ 0`, the root product `s(t)` of (19.16.4) is
the real `√(t + x) √(t + y) √(t + z)`. -/
private lemma carlsonRootProduct_ofReal {x y z t : ℝ} (hx : 0 ≤ t + x) (hy : 0 ≤ t + y)
    (hz : 0 ≤ t + z) :
    carlsonRootProduct (x : ℂ) (y : ℂ) (z : ℂ) t = ((√(t + x) * √(t + y) * √(t + z) : ℝ) : ℂ) := by
  rw [carlsonRootProduct, ofReal_add_ofReal_cpow_half hx, ofReal_add_ofReal_cpow_half hy,
    ofReal_add_ofReal_cpow_half hz]
  push_cast; ring

/-- `R_F(x, y, z)` is real for nonnegative real `x, y, z`. -/
theorem symmetricEllipticRF_ofReal_im {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (symmetricEllipticRF x y z).im = 0 := by
  have h : (∫ t in Ioi (0 : ℝ), (carlsonRootProduct (x : ℂ) (y : ℂ) (z : ℂ) t)⁻¹) =
      ∫ t in Ioi (0 : ℝ), (((√(t + x) * √(t + y) * √(t + z))⁻¹ : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [carlsonRootProduct_ofReal (by linarith) (by linarith) (by linarith), ofReal_inv]
  rw [symmetricEllipticRF, h, integral_complex_ofReal]
  simp

/-! ### Strict comparisons for the R-function -/

/-- DLMF 19.24.13 (Neuman): if `a ≠ 0` is real, all components of `𝐛` and `𝐳` are positive and
the components of `𝐳` are not all equal, then `R_a(𝐛; 𝐳) R_{-a}(𝐛; 𝐳) > 1` and
`R_a(𝐛; 𝐳) + R_{-a}(𝐛; 𝐳) > 2`. In `symmetricEllipticR a 𝐛 𝐳 = R_{-a}(𝐛; 𝐳)` notation,
`R_a(𝐛; 𝐳) = symmetricEllipticR (-a) 𝐛 𝐳`. -/
@[dlmf 19.24.E13]
theorem symmetricEllipticR_mul_neg_gt {ι : Type*} [Fintype ι] {a : ℝ} (ha : a ≠ 0) {b z : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hz : ∀ i, 0 < z i) (hne : ∃ i j, z i ≠ z j) :
    1 < (symmetricEllipticR (-a : ℂ) (fun i => (b i : ℂ)) (fun i => (z i : ℂ))).re *
        (symmetricEllipticR (a : ℂ) (fun i => (b i : ℂ)) (fun i => (z i : ℂ))).re ∧
      2 < (symmetricEllipticR (-a : ℂ) (fun i => (b i : ℂ)) (fun i => (z i : ℂ))).re +
        (symmetricEllipticR (a : ℂ) (fun i => (b i : ℂ)) (fun i => (z i : ℂ))).re := by
  have : Nonempty ι := ⟨hne.choose⟩
  have hdom : (fun i => (z i : ℂ)) ∈ Carlson.carlsonRSlitDomain :=
    fun i => ofReal_mem_slitPlane.mpr (hz i)
  have he (t : ℝ) :
      (symmetricEllipticR (t : ℂ) (fun i => (b i : ℂ)) (fun i => (z i : ℂ))).re =
        Carlson.carlsonRReal (-t) b z := by
    rw [symmetricEllipticR_of_mem _ _ hdom, ← ofReal_neg,
      ← Carlson.ofReal_carlsonRReal (-t) hb hz, ofReal_re]
  rw [show (-a : ℂ) = ((-a : ℝ) : ℂ) by simp, he, he, neg_neg]
  have hp := Carlson.carlsonRReal_pos a hb hz
  have hn := Carlson.carlsonRReal_pos (-a) hb hz
  have h₁ := Carlson.mul_carlsonLReal_zero_lt_log_carlsonRReal ha hb hz hne
  have h₂ := Carlson.mul_carlsonLReal_zero_lt_log_carlsonRReal (neg_ne_zero.mpr ha) hb hz hne
  have hm : 1 < Carlson.carlsonRReal a b z * Carlson.carlsonRReal (-a) b z := by
    apply (Real.log_lt_log_iff (by positivity) (mul_pos hp hn)).mp
    rw [Real.log_one, Real.log_mul hp.ne' hn.ne']
    linarith
  exact ⟨hm, by nlinarith [sq_nonneg (Carlson.carlsonRReal a b z -
    Carlson.carlsonRReal (-a) b z)]⟩

/-! ### §19.24(i) Complete integrals -/

/-- DLMF 19.24.1: `ln 4 ≤ √z R_F(0, y, z) + ln √(y/z) ≤ π/2` for `0 < y ≤ z` (the condition
`y ≤ z` only identifies the smaller variable, 19.24.i.p1). -/
@[dlmf 19.24.E1]
theorem symmetricEllipticRF_zero_log_bounds {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    Real.log 4 ≤ √z * (symmetricEllipticRF 0 y z).re + Real.log √(y / z) ∧
      √z * (symmetricEllipticRF 0 y z).re + Real.log √(y / z) ≤ π / 2 := by
  have hz : 0 < z := hy.trans_le hyz
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  rcases hyz.lt_or_eq with hyz' | rfl
  · set k := √(1 - y / z) with hk
    have hb : 0 < 1 - y / z := sub_pos.mpr ((div_lt_one hz).mpr hyz')
    have hk0 : 0 < k := Real.sqrt_pos.mpr hb
    have hk2' : k ^ 2 = 1 - y / z := Real.sq_sqrt hb.le
    have hk1 : k < 1 := by
      rw [hk, Real.sqrt_lt' zero_lt_one]; linarith [div_pos hy hz]
    have hRF : symmetricEllipticRF 0 y z = ((√z)⁻¹ : ℝ) * completeEllipticK k := by
      rw [symmetricEllipticRF_zero_eq_carlsonRK (ofReal_mem_slitPlane.mpr hy)
        (ofReal_mem_slitPlane.mpr hz), Carlson.carlsonRK_eq_compEllIntKk hy hyz, ← hk,
        completeEllipticK_ofReal_carlson (by nlinarith)]
      have := Real.pi_pos
      push_cast
      field_simp
    have he : √z * (symmetricEllipticRF 0 y z).re = (completeEllipticK k).re := by
      rw [hRF, re_ofReal_mul]; field_simp
    have hyz2 : y / z = 1 - k ^ 2 := by rw [hk2']; ring
    rw [he, hyz2]
    exact log_four_le_completeEllipticK_add_log hk0 hk1
  · have hys : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
    rw [symmetricEllipticRF_zero_self hys, div_self hy.ne', Real.sqrt_one, Real.log_one, add_zero,
      show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hy.le,
      Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
    have he : √y * (((π / 2 : ℂ) * (((√y)⁻¹ : ℝ) : ℂ))).re = π / 2 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul, ofReal_re]
      field_simp
    rw [he]
    refine ⟨?_, le_rfl⟩
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h4]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]

/-- DLMF 19.24.2: `1/2 ≤ z^{-1/2} R_G(0, y, z) ≤ π/4` for `0 ≤ y ≤ z`, `z > 0`. -/
@[dlmf 19.24.E2]
theorem symmetricEllipticRG_zero_bounds {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : 0 < z) :
    1 / 2 ≤ (√z)⁻¹ * (symmetricEllipticRG 0 y z).re ∧ (√z)⁻¹ *
        (symmetricEllipticRG 0 y z).re ≤ π / 4 := by
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hpower : (z : ℂ) ^ (1 / 2 : ℂ) = (√z : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hz.le, ← Real.sqrt_eq_rpow]
  by_cases hy0 : y = 0
  · subst y
    simp only [ofReal_zero]
    rw [(symmetricEllipticRG_zero_self (y := (1 : ℂ)) one_mem_slitPlane
      (ofReal_mem_slitPlane.mpr hz)).2, hpower]
    simp only [mul_re, div_ofNat_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have he : (√z)⁻¹ * ((1 / 2) * √z) = 1 / 2 := by field_simp
    rw [he]
    exact ⟨le_rfl, by linarith [Real.two_le_pi]⟩
  have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  by_cases heq : y = z
  · subst z
    rw [(symmetricEllipticRG_zero_self (ofReal_mem_slitPlane.mpr hy')
      (z := (1 : ℂ)) one_mem_slitPlane).1, hpower]
    simp only [mul_re, div_ofNat_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have he : (√y)⁻¹ * (π / 4 * √y) = π / 4 := by field_simp
    rw [he]
    exact ⟨by linarith [Real.two_le_pi], le_rfl⟩
  have hyz' : y < z := lt_of_le_of_ne hyz heq
  have hb : 0 < 1 - y / z := sub_pos.mpr ((div_lt_one hz).mpr hyz')
  have hb1 : 1 - y / z < 1 := by linarith [div_pos hy' hz]
  have hk0 : 0 < √(1 - y / z) := Real.sqrt_pos.mpr hb
  have hk1 : √(1 - y / z) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hb1)
  have hk2 : √(1 - y / z) ^ 2 < 1 := by nlinarith
  have hRE := Carlson.carlsonRE_eq_compEllIntEk hy' hyz
  rw [← completeEllipticE_ofReal hk2.le] at hRE
  have hRG : symmetricEllipticRG 0 y z = ((√z / 2 : ℝ) : ℂ) * completeEllipticE (√(1 - y / z)) := by
    rw [symmetricEllipticRG_zero_eq_carlsonRE (ofReal_mem_slitPlane.mpr hy')
      (ofReal_mem_slitPlane.mpr hz), hRE]
    push_cast
    field_simp
    ring
  have he : (√z)⁻¹ * (symmetricEllipticRG 0 y z).re =
      (completeEllipticE (√(1 - y / z))).re / 2 := by
    rw [hRG]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    field_simp
  rw [he]
  obtain ⟨hL, hU⟩ := one_le_completeEllipticE_le hk0 hk1
  constructor <;> linarith

/-- DLMF 19.24.3: `((y^{3/2} + z^{3/2})/2)^{2/3} ≤ (4/π) R_G(0, y², z²) ≤ ((y² + z²)/2)^{1/2}`
for `y, z > 0`. -/
@[dlmf 19.24.E3]
theorem symmetricEllipticRG_zero_sq_bounds {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    ((y ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) ≤
        4 / π * (symmetricEllipticRG 0 ((y ^ 2 : ℝ) : ℂ) ((z ^ 2 : ℝ) : ℂ)).re ∧
      4 / π * (symmetricEllipticRG 0 ((y ^ 2 : ℝ) : ℂ) ((z ^ 2 : ℝ) : ℂ)).re ≤
          √((y ^ 2 + z ^ 2) / 2) := by
  wlog hyz : y ≤ z generalizing y z
  · simpa only [add_comm, symmetricEllipticRG_comm_right] using
      this hz hy (le_of_not_ge hyz)
  let r := y / z
  let k := √(1 - r ^ 2)
  have hr : 0 < r := div_pos hy hz
  have hr' : r ≤ 1 := (div_le_one hz).mpr hyz
  have hr₂ : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr'
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk1 : k ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hk₂ : k ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hr₂)
  have hk₂_le : k ^ 2 ≤ 1 := by rw [hk₂]; nlinarith
  have hcom : √(1 - k ^ 2) = r := by rw [hk₂, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hyn : 0 < y ^ 2 := by positivity
  have hzn : 0 < z ^ 2 := by positivity
  have hRE := Carlson.carlsonRE_eq_compEllIntEk hyn (pow_le_pow_left₀ hy.le hyz 2)
  rw [← div_pow, Real.sqrt_sq hz.le] at hRE
  change _ = 2 / π * (z : ℂ) * Carlson.Real.compEllIntEk k at hRE
  rw [← completeEllipticE_ofReal hk₂_le] at hRE
  have hR : symmetricEllipticRG 0 (y ^ 2 : ℝ) (z ^ 2 : ℝ) =
      ((z / 2 : ℝ) : ℂ) * completeEllipticE k := by
    rw [symmetricEllipticRG_zero_eq_carlsonRE (ofReal_mem_slitPlane.mpr hyn)
      (ofReal_mem_slitPlane.mpr hzn), hRE]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hmid : 4 / π * (symmetricEllipticRG 0 (y ^ 2 : ℝ) (z ^ 2 : ℝ)).re =
      z * (2 / π * (completeEllipticE k).re) := by
    rw [hR, re_ofReal_mul]
    ring
  have hy' : y = r * z := by dsimp only [r]; field_simp
  have hlower : ((y ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) =
      z * (((1 + r ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ)) := by
    have hyP := congrArg (fun u : ℝ => u ^ (3 / 2 : ℝ)) hy'
    change y ^ (3 / 2 : ℝ) = (r * z) ^ (3 / 2 : ℝ) at hyP
    rw [Real.mul_rpow hr.le hz.le] at hyP
    rw [hyP, show (r ^ (3 / 2 : ℝ) * z ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ)) / 2 =
        z ^ (3 / 2 : ℝ) * ((1 + r ^ (3 / 2 : ℝ)) / 2) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hz.le,
      show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]
  have hupper : √((y ^ 2 + z ^ 2) / 2) = z * √((1 + r ^ 2) / 2) := by
    have hy₂ : y ^ 2 = r ^ 2 * z ^ 2 := by rw [← mul_pow, ← hy']
    rw [hy₂, show (r ^ 2 * z ^ 2 + z ^ 2) / 2 = z ^ 2 * ((1 + r ^ 2) / 2) by ring,
      Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
  have hE := completeEllipticE_bounds hk0 hk1
  rw [hcom, hk₂, sub_sub_cancel] at hE
  rw [hlower, hmid, hupper]
  exact ⟨mul_le_mul_of_nonneg_left hE.1 hz.le, mul_le_mul_of_nonneg_left hE.2 hz.le⟩

/-- DLMF 19.24.4: `(2/√p) (2yz + yp + zp)^{-1/2} ≤ (4/(3π)) R_J(0, y, z, p) ≤ (y z p²)^{-3/8}`
for `y, z, p > 0`; the case `p = z` gives bounds for `R_D(0, y, z)` (19.24.i.p2). -/
@[dlmf 19.24.E4]
theorem symmetricEllipticRJ_zero_bounds {y z p : ℝ} (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) :
    2 / √p * (2 * y * z + y * p + z * p) ^ (-1 / 2 : ℝ) ≤
        4 / (3 * π) * (symmetricEllipticRJ 0 y z p).re ∧
      4 / (3 * π) * (symmetricEllipticRJ 0 y z p).re ≤ (y * z * p ^ 2) ^ (-3 / 8 : ℝ) := by
  let b : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
  let v : Fin 3 → ℝ := ![y, z, p]
  have hb : b ∈ ProbabilityTheory.mvRealBetaDomain := by
    intro i; fin_cases i <;> norm_num [b]
  have hv : ∀ i, 0 < v i := by intro i; fin_cases i <;> assumption
  have he : 4 / (3 * π) * (symmetricEllipticRJ 0 y z p).re = Carlson.carlsonRReal (-3 / 2) b v := by
    rw [symmetricEllipticRJ_zero_left (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz)
      (ofReal_mem_slitPlane.mpr hp), symmetricEllipticR_of_mem _ _
      (vec3_mem_carlsonRSlitDomain (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz)
          (ofReal_mem_slitPlane.mpr hp))]
    have H := Carlson.ofReal_carlsonRReal (-3 / 2) hb hv
    have hnodes : (fun i => ((![y,z,p] : Fin 3 → ℝ) i : ℂ)) = ![(y:ℂ),z,p] := by
      funext i; fin_cases i <;> rfl
    norm_num only [b, v, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] at H
    have hparams : (fun i => ((![1/2,1/2,1] : Fin 3 → ℝ) i : ℂ)) = ![1/2,1/2,1] := by
      funext i; fin_cases i <;> norm_num
    rw [hparams] at H
    rw [neg_div, ← hnodes, ← H]
    simp only [mul_re, div_ofNat_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    norm_num
    field_simp
    rfl
  rw [he]
  constructor
  · rw [Carlson.carlsonRReal_euler (-3/2) hb hv]
    have hsum : -(∑ i, b i) - (-3/2:ℝ) = -1/2 := by norm_num [b, Fin.sum_univ_succ]
    rw [hsum]
    have H := (Carlson.carlsonRReal_bounds_of_nonpos (by norm_num : (-1/2:ℝ) ≤ 0)
      hb (fun i => inv_pos.mpr (hv i))).1
    have hf : (∏ i, v i ^ (-b i)) = (√y * √z * p)⁻¹ := by
      simp only [b, v, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Real.rpow_neg (le_of_lt hy), Real.rpow_neg (le_of_lt hz), Real.rpow_neg (le_of_lt hp),
        ← Real.sqrt_eq_rpow, Real.rpow_one, mul_inv_rev]
      ring
    have hs : (∑ i, (b i / ∑ j, b j) * (v i)⁻¹) =
        (2*y*z+y*p+z*p)/(4*y*z*p) := by
      norm_num [b, v, Fin.sum_univ_succ]
      field_simp
      ring
    rw [hf]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by positivity))
    rw [hs]
    have ht : 0 < 2*y*z+y*p+z*p := by positivity
    have heq : 2 / √p * (2*y*z+y*p+z*p) ^ (-1/2:ℝ) =
        (√y*√z*p)⁻¹ * ((2*y*z+y*p+z*p)/(4*y*z*p)) ^ (-1/2:ℝ) := by
      rw [Real.div_rpow ht.le (by positivity)]
      rw [show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg ht.le,
        Real.rpow_neg (by positivity : 0 ≤ 4*y*z*p)]
      simp only [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4*y*z), Real.sqrt_mul (by positivity : 0 ≤ 4*y),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
      field_simp
      nlinarith [Real.sq_sqrt hp.le]
    exact heq.le
  · have hm := Carlson.monotone_carlsonMeanReal hb hv
      (show -(∑ i, b i) ≤ (-3/2:ℝ) by norm_num [b, Fin.sum_univ_succ])
    dsimp only at hm
    rw [Carlson.carlsonMeanReal_neg_sum hb hv] at hm
    have H := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hm (by norm_num : (-3/2:ℝ) ≤ 0)
    rw [Carlson.carlsonMeanReal_rpow (by norm_num : (-3/2:ℝ) ≠ 0) hb hv] at H
    refine H.trans_eq ?_
    rw [← Real.exp_mul, Real.rpow_def_of_pos (by positivity : 0 < y*z*p^2)]
    congr 1
    simp only [b, v, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, Real.log_mul hy.ne' hz.ne',
      Real.log_mul (mul_pos hy hz).ne' (pow_ne_zero 2 hp.ne'), Real.log_pow]
    norm_num
    ring

/-- DLMF 19.24.5 with 19.24.6: for `a₀ ≥ g₀ > 0` and the AGM sequences
`a_{n+1} = (aₙ + gₙ)/2`, `g_{n+1} = √(aₙ gₙ)` (19.24.6, §19.8(i)),
`1/aₙ ≤ (2/π) R_F(0, a₀², g₀²) ≤ 1/gₙ` for every `n`. -/
@[dlmf 19.24.E5, dlmf 19.24.E6]
theorem symmetricEllipticRF_zero_agm_bounds {a g : ℕ → ℝ} (hg0 : 0 < g 0) (hag : g 0 ≤ a 0)
    (ha : ∀ n, a (n + 1) = (a n + g n) / 2) (hg : ∀ n, g (n + 1) = √(a n * g n)) (n : ℕ) :
    1 / a n ≤ 2 / π * (symmetricEllipticRF 0 ((a 0 ^ 2 : ℝ) : ℂ) ((g 0 ^ 2 : ℝ) : ℂ)).re ∧
      2 / π * (symmetricEllipticRF 0 ((a 0 ^ 2 : ℝ) : ℂ) ((g 0 ^ 2 : ℝ) : ℂ)).re ≤ 1 / g n := by
  let a₀ : ℝ≥0 := ⟨a 0, (hg0.trans_le hag).le⟩
  let g₀ : ℝ≥0 := ⟨g 0, hg0.le⟩
  have ha₀ : 0 < a₀ := hg0.trans_le hag
  have hg₀ : 0 < g₀ := hg0
  have hseq : ∀ n, a n = agmA a₀ g₀ n ∧ g n = agmG a₀ g₀ n := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [ha, hg, ih.1, ih.2, agmA_succ, agmG_succ]
      exact ⟨rfl, rfl⟩
  have hpos : ∀ n, 0 < a n ∧ 0 < g n := by
    intro n
    induction n with
    | zero => exact ⟨hg0.trans_le hag, hg0⟩
    | succ n ih =>
      rw [ha, hg]
      exact ⟨by linarith [ih.1, ih.2], Real.sqrt_pos.2 (mul_pos ih.1 ih.2)⟩
  have hbounds : g n ≤ (NNReal.agm a₀ g₀ : ℝ) ∧ (NNReal.agm a₀ g₀ : ℝ) ≤ a n := by
    rw [(hseq n).1, (hseq n).2]
    cases n with
    | zero =>
      have hga : g₀ ≤ a₀ := hag
      have hl : g₀ ≤ NNReal.agm a₀ g₀ := by
        simpa [min_eq_right hga] using (NNReal.min_le_agm (x := a₀) (y := g₀))
      have hu : NNReal.agm a₀ g₀ ≤ a₀ := by
        simpa [max_eq_left hga] using (NNReal.agm_le_max (x := a₀) (y := g₀))
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    | succ n =>
      exact ⟨by exact_mod_cast (NNReal.agmSequences_fst_le_agm (x := a₀) (y := g₀) n),
        by exact_mod_cast (NNReal.agm_le_agmSequences_snd (x := a₀) (y := g₀) n)⟩
  have hRF := congrArg Complex.re (symmetricEllipticRF_zero_eq_inv_agm ha₀ hg₀)
  have hRF' : 2 / π * (symmetricEllipticRF 0 ((a 0 ^ 2 : ℝ) : ℂ) ((g 0 ^ 2 : ℝ) : ℂ)).re =
      (NNReal.agm a₀ g₀ : ℝ)⁻¹ := by
    have hcoef : (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoef, ← Complex.ofReal_inv] at hRF
    change ((((2 / π : ℝ) : ℂ) *
        symmetricEllipticRF 0 ((a 0 : ℂ) ^ 2) ((g 0 : ℂ) ^ 2)).re) = _ at hRF
    simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hRF
  rw [hRF', one_div, one_div]
  exact ⟨inv_anti₀ (by exact_mod_cast NNReal.agm_pos ha₀ hg₀) hbounds.2,
    inv_anti₀ (hpos n).2 hbounds.1⟩

/-- Reflection symmetry and period `π` reduce the ellipse perimeter to one quadrant. -/
lemma ellipsePerimeter_eq_four_mul_quarter (a b : ℝ) :
    ellipsePerimeter a b = 4 * ∫ t in (0 : ℝ)..(π / 2),
      Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
  let f : ℝ → ℝ := fun t => Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)
  have hf : Continuous f := by fun_prop
  have hp : Function.Periodic f π := by intro t; simp [f, Real.sin_add_pi, Real.cos_add_pi]
  have hs : ∀ t, f (π - t) = f t := by intro t; simp [f, Real.sin_pi_sub, Real.cos_pi_sub]
  have H := hp.intervalIntegral_add_zsmul_eq 2 0 (fun t u => hf.intervalIntegrable t u)
  norm_num only [zero_add, zsmul_eq_mul, Int.cast_ofNat] at H
  have Hq := intervalIntegral.integral_comp_sub_left f (a := 0) (b := π / 2) π
  simp only [hs, sub_zero, show π - π / 2 = π / 2 by ring] at Hq
  change (∫ t in (0 : ℝ)..(2 * π), f t) = 4 * ∫ t in (0 : ℝ)..(π / 2), f t
  rw [H, ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ← Hq]
  ring

/-- DLMF 19.24.7: the perimeter of an ellipse with semiaxes `a, b`,
`L(a, b) = 8 R_G(0, a², b²)`, with `L` the arc-length integral `ellipsePerimeter` of §19.9(i)
(`DLMF.EllipticIntegrals.ellipsePerimeter`). Valid for all real `a, b` (both sides depend on
`a², b²` only). -/
@[dlmf 19.24.E7]
theorem ellipsePerimeter_eq_symmetricEllipticRG (a b : ℝ) :
    (ellipsePerimeter a b : ℂ) = 8 * symmetricEllipticRG 0 ((a ^ 2 : ℝ) : ℂ) ((b ^ 2 : ℝ) : ℂ) := by
  rw [ellipsePerimeter_eq_four_mul_quarter]
  have hcos (b : ℝ) : (∫ t in (0 : ℝ)..(π / 2),
      Real.sqrt (b ^ 2 * Real.cos t ^ 2)) = |b| := by
    have he : (∫ t in (0 : ℝ)..(π / 2), Real.sqrt (b ^ 2 * Real.cos t ^ 2)) =
        ∫ t in (0 : ℝ)..(π / 2), |b| * Real.cos t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' := uIcc_of_le (show (0 : ℝ) ≤ π / 2 by positivity) ▸ ht
      have hc : 0 ≤ Real.cos t :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1, Real.pi_pos], ht'.2⟩
      rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hc]
    rw [he, intervalIntegral.integral_const_mul, integral_cos]
    simp
  have hsin (a : ℝ) : (∫ t in (0 : ℝ)..(π / 2),
      Real.sqrt (a ^ 2 * Real.sin t ^ 2)) = |a| := by
    have he : (∫ t in (0 : ℝ)..(π / 2), Real.sqrt (a ^ 2 * Real.sin t ^ 2)) =
        ∫ t in (0 : ℝ)..(π / 2), |a| * Real.sin t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' := uIcc_of_le (show (0 : ℝ) ≤ π / 2 by positivity) ▸ ht
      have hs : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_pos])
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
    rw [he, intervalIntegral.integral_const_mul, integral_sin]
    simp
  by_cases ha : a = 0
  · subst a
    simp only [zero_pow two_ne_zero, zero_mul, zero_add, ofReal_zero]
    rw [hcos]
    by_cases hb : b = 0
    · subst b
      simp [symmetricEllipticRG]
    · rw [(symmetricEllipticRG_zero_self (y := (1 : ℂ)) one_mem_slitPlane
        (ofReal_mem_slitPlane.mpr (sq_pos_of_ne_zero hb))).2,
        Carlson.ofReal_cpow_half (sq_nonneg b), Real.sqrt_sq_eq_abs]
      push_cast; ring
  by_cases hb : b = 0
  · subst b
    simp only [zero_pow two_ne_zero, zero_mul, add_zero, ofReal_zero]
    rw [hsin, symmetricEllipticRG_comm_right,
      (symmetricEllipticRG_zero_self (y := (1 : ℂ)) one_mem_slitPlane
        (ofReal_mem_slitPlane.mpr (sq_pos_of_ne_zero ha))).2,
      Carlson.ofReal_cpow_half (sq_nonneg a), Real.sqrt_sq_eq_abs]
    push_cast; ring
  have H := Carlson.ellipse_perimeter (abs_pos.mpr ha) (abs_pos.mpr hb)
  simp only [sq_abs, ← Real.sqrt_eq_rpow] at H
  rw [symmetricEllipticRG_zero_eq_carlsonRE (ofReal_mem_slitPlane.mpr (sq_pos_of_ne_zero ha))
    (ofReal_mem_slitPlane.mpr (sq_pos_of_ne_zero hb))]
  rw [H]
  ring


/-- DLMF 19.24.8: for `x, y > 0`, `x ≠ y`,
`R_F(x, y, 0) R_G(x, y, 0) > π²/8` and `R_F(x, y, 0) + 2 R_G(x, y, 0) > π`. -/
@[dlmf 19.24.E8]
theorem symmetricEllipticRF_symmetricEllipticRG_complete_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    π ^ 2 / 8 < (symmetricEllipticRF x y 0).re * (symmetricEllipticRG x y 0).re ∧
      π < (symmetricEllipticRF x y 0).re + 2 * (symmetricEllipticRG x y 0).re := by
  have h := symmetricEllipticR_mul_neg_gt (a := -1/2) (by norm_num)
    (b := fun _ : Fin 2 => 1/2) (z := ![x,y]) (by intro i; norm_num)
    (by intro i; fin_cases i <;> assumption) ⟨0,1,hxy⟩
  have he : (fun i => ((![x,y] : Fin 2 → ℝ) i : ℂ)) = ![(x:ℂ),y] := by
    ext i; fin_cases i <;> rfl
  simp only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat, neg_div, neg_neg, he] at h
  have hb : (![1/2,1/2] : Fin 2 → ℂ) = (fun _ => 1/2) := by
    ext i; fin_cases i <;> rfl
  have hF : symmetricEllipticRF x y 0 = (π/2) *
      symmetricEllipticR (1/2) (fun _ : Fin 2 => 1/2) ![x, y] := by
    rw [← symmetricEllipticRF_comm_right, ← symmetricEllipticRF_comm_left]
    simpa only [hb] using symmetricEllipticRF_zero_left (ofReal_mem_slitPlane.mpr hx)
        (ofReal_mem_slitPlane.mpr hy)
  have hG : symmetricEllipticRG x y 0 = (π/4) *
      symmetricEllipticR (-1/2) (fun _ : Fin 2 => 1/2) ![x, y] := by
    rw [← symmetricEllipticRG_comm_right, ← symmetricEllipticRG_comm_left]
    simpa only [hb] using
        (symmetricEllipticRG_zero_left (ofReal_mem_slitPlane.mpr hx)
            (ofReal_mem_slitPlane.mpr hy)).1
  rw [hF, hG]
  simp only [mul_re, div_ofNat_re, ofReal_re, ofReal_im, div_ofNat_im, zero_div,
    zero_mul, sub_zero]
  constructor
  · have := mul_pos Real.pi_pos Real.pi_pos
    nlinarith [mul_lt_mul_of_pos_left h.1 (div_pos this (by norm_num : (0:ℝ)<8))]
  · nlinarith [mul_lt_mul_of_pos_left h.2 Real.pi_pos]

/-- `R_G(0, y, z)/R_F(0, y, z) = (z/2) E(k)/K(k)` with `k = √(1 - y/z)`, for `0 < y < z`. -/
private lemma symmetricEllipticRG_div_symmetricEllipticRF_zero {y z : ℝ} (hy : 0 < y)
    (hyz : y < z) :
    (symmetricEllipticRG 0 y z).re / (symmetricEllipticRF 0 y z).re =
      z / 2 * ((completeEllipticE (√(1 - y / z))).re / (completeEllipticK (√(1 - y / z))).re) := by
  have hz : 0 < z := hy.trans hyz
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  set k := √(1 - y / z) with hk
  have hb : 0 < 1 - y / z := sub_pos.mpr ((div_lt_one hz).mpr hyz)
  have hk0 : 0 < k := Real.sqrt_pos.mpr hb
  have hk2' : k ^ 2 = 1 - y / z := Real.sq_sqrt hb.le
  have hk2 : k ^ 2 < 1 := by rw [hk2']; linarith [div_pos hy hz]
  have hRF : symmetricEllipticRF 0 y z = ((√z)⁻¹ : ℝ) * completeEllipticK k := by
    rw [symmetricEllipticRF_zero_eq_carlsonRK (ofReal_mem_slitPlane.mpr hy)
      (ofReal_mem_slitPlane.mpr hz), Carlson.carlsonRK_eq_compEllIntKk hy hyz.le, ← hk,
      completeEllipticK_ofReal_carlson hk2.le]
    have := Real.pi_pos
    push_cast
    field_simp
  have hRE := Carlson.carlsonRE_eq_compEllIntEk hy hyz.le
  rw [← hk, ← completeEllipticE_ofReal hk2.le] at hRE
  have hRG : symmetricEllipticRG 0 y z = ((√z / 2 : ℝ) : ℂ) * completeEllipticE k := by
    rw [symmetricEllipticRG_zero_eq_carlsonRE (ofReal_mem_slitPlane.mpr hy)
      (ofReal_mem_slitPlane.mpr hz), hRE]
    push_cast
    field_simp
    ring
  have hK : 0 < (completeEllipticK k).re := by
    have hM : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt (1 - k ^ 2).toNNReal) :=
      NNReal.agm_pos one_pos (NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr (by linarith)))
    have e : completeEllipticK k =
        ((π / (2 * (NNReal.agm 1 (NNReal.sqrt (1 - k ^ 2).toNNReal) : ℝ)) : ℝ) : ℂ) := by
      rw [completeEllipticK_eq_pi_div_agm (m := k ^ 2) (by push_cast; ring) hk2]; push_cast; rfl
    rw [e, ofReal_re]
    positivity
  rw [hRF, hRG, re_ofReal_mul, re_ofReal_mul]
  field_simp
  rw [Real.sq_sqrt hz.le]
  ring

/-- DLMF 19.24.9 (Neuman): with `a₁ = (a₀ + g₀)/2`, `g₁ = √(a₀ g₀)` (19.24.6) and `a₀ ≥ g₀ > 0`,
`g₁²/2 ≤ R_G(a₀², g₀², 0)/R_F(a₀², g₀², 0) ≤ a₁²/2`, with equality (in either inequality) iff
`a₀ = g₀`. -/
@[dlmf 19.24.E9]
theorem symmetricEllipticRG_div_symmetricEllipticRF_agm_bounds {a₀ g₀ : ℝ} (hg : 0 < g₀)
    (hag : g₀ ≤ a₀) :
    let a₁ := (a₀ + g₀) / 2
    let g₁ := √(a₀ * g₀)
    let r := (symmetricEllipticRG ((a₀ ^ 2 : ℝ) : ℂ) ((g₀ ^ 2 : ℝ) : ℂ) 0).re /
      (symmetricEllipticRF ((a₀ ^ 2 : ℝ) : ℂ) ((g₀ ^ 2 : ℝ) : ℂ) 0).re
    g₁ ^ 2 / 2 ≤ r ∧ r ≤ a₁ ^ 2 / 2 ∧ (g₁ ^ 2 / 2 = r ↔ a₀ = g₀) ∧ (r = a₁ ^ 2 / 2 ↔ a₀ = g₀) := by
  intro a₁ g₁ r
  have ha : 0 < a₀ := hg.trans_le hag
  have hg1 : g₁ ^ 2 = a₀ * g₀ := Real.sq_sqrt (by positivity)
  have hr : r = (symmetricEllipticRG 0 ((g₀ ^ 2 : ℝ) : ℂ) ((a₀ ^ 2 : ℝ) : ℂ)).re /
      (symmetricEllipticRF 0 ((g₀ ^ 2 : ℝ) : ℂ) ((a₀ ^ 2 : ℝ) : ℂ)).re := by
    simp only [r]
    rw [← symmetricEllipticRG_comm_right, ← symmetricEllipticRG_comm_left,
        ← symmetricEllipticRG_comm_right,
      ← symmetricEllipticRF_comm_right, ← symmetricEllipticRF_comm_left,
          ← symmetricEllipticRF_comm_right]
  rcases hag.lt_or_eq with hlt | heq
  · have hsq : g₀ ^ 2 < a₀ ^ 2 := by nlinarith
    rw [symmetricEllipticRG_div_symmetricEllipticRF_zero (by positivity) hsq] at hr
    have hk0 : 0 < √(1 - g₀ ^ 2 / a₀ ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr hsq))
    have hk1 : √(1 - g₀ ^ 2 / a₀ ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; have := div_pos (pow_pos hg 2) (pow_pos ha 2); linarith
    obtain ⟨h1, h2⟩ := completeEllipticE_div_completeEllipticK_bounds hk0 hk1
    have hkp : √(1 - √(1 - g₀ ^ 2 / a₀ ^ 2) ^ 2) = g₀ / a₀ := by
      have : g₀ ^ 2 / a₀ ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
      rw [Real.sq_sqrt (by linarith), sub_sub_cancel, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq hg.le, Real.sqrt_sq ha.le]
    rw [hkp] at h1 h2
    have hA : (0 : ℝ) < a₀ ^ 2 / 2 := by positivity
    have l1 : g₁ ^ 2 / 2 < r := by
      rw [hr, hg1]
      have := mul_lt_mul_of_pos_left h1 hA
      calc a₀ * g₀ / 2 = a₀ ^ 2 / 2 * (g₀ / a₀) := by field_simp
        _ < _ := this
    have l2 : r < a₁ ^ 2 / 2 := by
      rw [hr]
      have := mul_lt_mul_of_pos_left h2 hA
      calc _ < a₀ ^ 2 / 2 * ((1 + g₀ / a₀) / 2) ^ 2 := this
        _ = a₁ ^ 2 / 2 := by simp only [a₁]; field_simp
    exact ⟨l1.le, l2.le, ⟨fun h => absurd h l1.ne, fun h => absurd h hlt.ne'⟩,
      ⟨fun h => absurd h l2.ne, fun h => absurd h hlt.ne'⟩⟩
  · subst heq
    have hys : ((g₀ ^ 2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by positivity)
    have hval : r = g₀ ^ 2 / 2 := by
      rw [hr, (symmetricEllipticRG_zero_self hys hys).1, symmetricEllipticRF_zero_self hys]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity),
        show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
        show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul, ← ofReal_mul,
        ofReal_re, ofReal_re, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hg.le]
      have := Real.pi_pos
      field_simp
      norm_num
    have e1 : g₁ ^ 2 / 2 = g₀ ^ 2 / 2 := by rw [hg1]; ring
    have e2 : a₁ ^ 2 / 2 = g₀ ^ 2 / 2 := by simp only [a₁]; ring
    rw [hval, e1, e2]
    simp

/-! ### §19.24(ii) Incomplete integrals -/

/-- DLMF 19.24.10 (lower bound): `3/(√x + √y + √z) ≤ R_F(x, y, z)` for positive `x, y, z`.
From `lean-codes`' `Carlson.inv_dupMean_le_carlsonRF_sq` (Carlson 1966, Theorem 3). The AGM bounds
in (19.24.5) use the RF–AGM identity from §19.22 and Mathlib's `NNReal.agmSequences` bounds.
The upper bound in (19.24.10) uses monotonicity of Carlson's hypergeometric mean;
(19.24.13)–(19.24.14) use strict exponential Jensen inequalities for the real R-averages.
The `R_J` bounds use the five-node capacity inequality and order monotonicity; the `R_G`
bounds are Jensen bounds before and after Euler transformation. The `R_F`–`R_C` bounds in
(19.24.15) compare the real integral kernels using strict arithmetic–geometric mean
inequalities and `lean-codes`' `integral_lt_integral_of_ae_lt`. The complete `R_G` bounds
in (19.24.2) use `Carlson.carlsonRE_eq_compEllIntEk` and the bounds for `E(k)` from §19.9. -/
@[dlmf 19.24.E10]
theorem symmetricEllipticRF_ge {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    3 / (√x + √y + √z) ≤ (symmetricEllipticRF x y z).re := by
  have h := Carlson.inv_dupMean_le_carlsonRF_sq (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
    (Real.sqrt_pos.mpr hz)
  simp only [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le, Carlson.dupMean,
    inv_div] at h
  rw [symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hx) (ofReal_mem_slitPlane.mpr hy)
    (ofReal_mem_slitPlane.mpr hz)]
  exact h

/-- DLMF 19.24.10 (upper bound): `R_F(x, y, z) ≤ (xyz)^{-1/6}` for positive `x, y, z`. -/
@[dlmf 19.24.E10]
theorem symmetricEllipticRF_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (symmetricEllipticRF x y z).re ≤ (x * y * z) ^ (-1 / 6 : ℝ) := by
  let b : Fin 3 → ℝ := fun _ => 1 / 2
  let v : Fin 3 → ℝ := ![x, y, z]
  have hb : b ∈ ProbabilityTheory.mvRealBetaDomain := by intro i; norm_num [b]
  have hv : ∀ i, 0 < v i := by intro i; fin_cases i <;> assumption
  have hm := Carlson.monotone_carlsonMeanReal hb hv
    (show -(∑ i, b i) ≤ (-1 / 2 : ℝ) by norm_num [b, Fin.sum_univ_succ])
  dsimp only at hm
  rw [Carlson.carlsonMeanReal_neg_sum hb hv] at hm
  have hbound := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hm (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  rw [Carlson.carlsonMeanReal_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0) hb hv] at hbound
  rw [symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hx)
    (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz), Carlson.carlsonRF]
  have he := Carlson.ofReal_carlsonRReal (-1 / 2) hb hv
  norm_num only [b, v, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] at he
  rw [neg_div]
  rw [← show (fun i => ((![x,y,z] : Fin 3 → ℝ) i : ℂ)) = ![(x:ℂ),y,z] by ext i; fin_cases i <;> rfl,
    ← he, ofReal_re]
  simp only [neg_div] at hbound
  refine hbound.trans_eq ?_
  rw [← Real.exp_mul]
  rw [Real.rpow_def_of_pos (mul_pos (mul_pos hx hy) hz)]
  congr 1
  simp only [b, v, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Real.log_mul hx.ne' hy.ne', Real.log_mul (mul_pos hx hy).ne' hz.ne']
  ring

/-- On positive real nodes, the real part of `R_J(x, y, z, p)` is the real Carlson
R-average with five half-parameters and repeated last node `p`. This makes the general
capacity bound applicable without a separate equal-node aggregation argument. -/
private lemma re_symmetricEllipticRJ_eq_carlsonRReal {x y z p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hp : 0 < p) :
    (symmetricEllipticRJ x y z p).re = Carlson.carlsonRReal (-3/2)
      (fun _ : Fin 5 => 1/2) ![x,y,z,p,p] := by
  have hv : ∀ i, 0 < (![x,y,z,p,p] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> assumption
  have hc := Carlson.capacity_integral_eq_carlsonRReal hv (by norm_num)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hc
  rw [neg_div, ← hc]
  have hnp : ¬ IsNegReal (p:ℂ) := not_isNegReal_of_mem_slitPlane
    (ofReal_mem_slitPlane.mpr hp)
  rw [symmetricEllipticRJ, ite_eq_right hnp]
  have he : (∫ t in Ioi (0:ℝ), (carlsonRootProduct x y z t * ((t:ℂ)+p))⁻¹) =
      ((∫ t in Ioi (0:ℝ), Carlson.capacityKernel (![x,y,z,p,p] : Fin 5 → ℝ) t : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change 0 < t at ht
    rw [carlsonRootProduct_ofReal (by linarith) (by linarith) (by linarith)]
    simp only [Carlson.capacityKernel, Fin.prod_univ_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    simp only [Fin.prod_univ_zero, mul_one]
    rw [← ofReal_add, ← ofReal_mul, ← ofReal_inv]
    congr 2
    have hpp := Real.sq_sqrt (show 0 ≤ t+p by linarith)
    nth_rw 1 [← hpp]
    ring
  rw [he]
  norm_num [mul_re]

/-- DLMF 19.24.11: `(5/(√x + √y + √z + 2√p))³ ≤ R_J(x, y, z, p) ≤ (x y z p²)^{-3/10}` for
positive `x, y, z, p`. -/
@[dlmf 19.24.E11]
theorem symmetricEllipticRJ_bounds {x y z p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hp : 0 < p) :
    (5 / (√x + √y + √z + 2 * √p)) ^ 3 ≤ (symmetricEllipticRJ x y z p).re ∧
      (symmetricEllipticRJ x y z p).re ≤ (x * y * z * p ^ 2) ^ (-3 / 10 : ℝ) := by
  let b : Fin 5 → ℝ := fun _ => 1 / 2
  let v : Fin 5 → ℝ := ![x,y,z,p,p]
  have hb : b ∈ ProbabilityTheory.mvRealBetaDomain := by intro i; norm_num [b]
  have hv : ∀ i, 0 < v i := by intro i; fin_cases i <;> assumption
  rw [re_symmetricEllipticRJ_eq_carlsonRReal hx hy hz hp]
  constructor
  · by_cases hn : ∃ i j, v i ≠ v j
    · have h := (Carlson.carlsonRReal_capacity_lower_bound hv (by norm_num) hn).le
      have hs : ∑ i, √(v i) = √x + √y + √z + 2 * √p := by
        norm_num [v, Fin.sum_univ_succ]; ring
      simpa only [Fintype.card_fin, Nat.cast_ofNat, hs, show (1-(5:ℝ)/2) = -3/2 by norm_num] using h
    · push Not at hn
      have hxp : x=p := hn 0 3
      have hyp : y=p := hn 1 3
      have hzp : z=p := hn 2 3
      subst x; subst y; subst z
      have hv' : (![p,p,p,p,p] : Fin 5 → ℝ) = fun _ => p := by ext i; fin_cases i <;> rfl
      rw [hv', Carlson.carlsonRReal_const (-3/2) p hb]
      have he : √p+√p+√p+2*√p = 5*√p := by ring
      rw [he, div_mul_eq_div_div, div_self (by norm_num : (5:ℝ) ≠ 0),
        one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le,
        ← Real.rpow_neg hp.le]
      norm_num
  · have hm := Carlson.monotone_carlsonMeanReal hb hv
      (show -(∑ i, b i) ≤ (-3 / 2 : ℝ) by norm_num [b, Fin.sum_univ_succ])
    dsimp only at hm
    rw [Carlson.carlsonMeanReal_neg_sum hb hv] at hm
    have hbound := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hm (by norm_num : (-3/2:ℝ) ≤ 0)
    rw [Carlson.carlsonMeanReal_rpow (by norm_num : (-3/2:ℝ) ≠ 0) hb hv] at hbound
    refine hbound.trans_eq ?_
    rw [← Real.exp_mul, Real.rpow_def_of_pos (by positivity : 0 < x*y*z*p^2)]
    congr 1
    simp only [b, v, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, Real.log_mul hx.ne' hy.ne', Real.log_mul (mul_pos hx hy).ne' hz.ne',
      Real.log_mul (mul_pos (mul_pos hx hy) hz).ne' (pow_ne_zero 2 hp.ne'), Real.log_pow]
    ring

/-- DLMF 19.24.12: `(√x + √y + √z)/3 ≤ R_G(x, y, z) ≤
min(√((x + y + z)/3), (x² + y² + z²)/(3√(xyz)))` for positive `x, y, z`. -/
@[dlmf 19.24.E12]
theorem symmetricEllipticRG_bounds {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (√x + √y + √z) / 3 ≤ (symmetricEllipticRG x y z).re ∧
      (symmetricEllipticRG x y z).re ≤
          min (√((x + y + z) / 3)) ((x ^ 2 + y ^ 2 + z ^ 2) / (3 * √(x * y *
        z))) := by
  let b : Fin 3 → ℝ := fun _ => 1 / 2
  let v : Fin 3 → ℝ := ![x,y,z]
  have hb : b ∈ ProbabilityTheory.mvRealBetaDomain := by intro i; norm_num [b]
  have hv : ∀ i, 0 < v i := by intro i; fin_cases i <;> assumption
  have he : (symmetricEllipticRG x y z).re = Carlson.carlsonRReal (1 / 2) b v := by
    rw [symmetricEllipticRG_eq_symmetricEllipticR (ofReal_mem_slitPlane.mpr hx)
      (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz),
      symmetricEllipticR_of_mem _ _ (vec3_mem_carlsonRSlitDomain (ofReal_mem_slitPlane.mpr hx)
        (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz)), neg_div, neg_neg]
    have hc := Carlson.ofReal_carlsonRReal (1 / 2) hb hv
    norm_num only [b, v, ofReal_div, ofReal_one, ofReal_ofNat] at hc
    rw [← show (fun i => ((![x, y, z] : Fin 3 → ℝ) i : ℂ)) = ![(x:ℂ), y, z] by ext i;
                                                                               fin_cases i <;> rfl,
      ← hc, ofReal_re]
  rw [he, le_min_iff]
  have h := Carlson.carlsonRReal_bounds_of_nonneg_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) hb hv
  have hs : (∑ i, (b i / ∑ j, b j) * v i) = (x+y+z)/3 := by
    norm_num [b, v, Fin.sum_univ_succ]; ring
  have hp : (∑ i, (b i / ∑ j, b j) * v i ^ (1/2:ℝ)) = (√x+√y+√z)/3 := by
    simp only [← Real.sqrt_eq_rpow]
    norm_num [b, v, Fin.sum_univ_succ]; ring
  refine ⟨by simpa only [hp] using h.2, ⟨?_, ?_⟩⟩
  · simpa only [hs, ← Real.sqrt_eq_rpow] using h.1
  · rw [Carlson.carlsonRReal_euler (1/2) hb hv]
    norm_num only [b, Fin.sum_univ_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat]
    have hneg := (Carlson.carlsonRReal_bounds_of_nonpos (by norm_num : (-2:ℝ) ≤ 0)
      hb (fun i => inv_pos.mpr (hv i))).2
    have hfac : (∏ i, v i ^ (-b i)) = (√(x*y*z))⁻¹ := by
      simp only [b, Real.rpow_neg (hv _).le, ← Real.sqrt_eq_rpow, Finset.prod_inv_distrib]
      congr 1
      norm_num [v, Fin.prod_univ_succ]
      rw [Real.sqrt_mul (mul_nonneg hx.le hy.le), Real.sqrt_mul hx.le]
      ring
    have hsum : (∑ i, (b i / ∑ j, b j) * (v i)⁻¹ ^ (-2:ℝ)) = (x^2+y^2+z^2)/3 := by
      simp only [Real.inv_rpow (hv _).le, Real.rpow_neg (hv _).le, inv_inv, Real.rpow_two]
      norm_num [b, v, Fin.sum_univ_succ]; ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq ?_
    rw [hsum]
    ring
/-- DLMF 19.24.14: for positive `x, y, z`, not all equal, `R_F(x, y, z) R_G(x, y, z) > 1` and
`R_F(x, y, z) + R_G(x, y, z) > 2` (the case `a = 1/2` of (19.24.13)). -/
@[dlmf 19.24.E14]
theorem symmetricEllipticRF_symmetricEllipticRG_gt {x y z : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z)
    (hne : ¬ (x = y ∧ y = z)) :
    1 < (symmetricEllipticRF x y z).re * (symmetricEllipticRG x y z).re ∧
      2 < (symmetricEllipticRF x y z).re + (symmetricEllipticRG x y z).re := by
  have hn : ∃ i j, (![x, y, z] : Fin 3 → ℝ) i ≠ ![x, y, z] j := by
    by_contra! hn
    exact hne ⟨hn 0 1, hn 1 2⟩
  have hp : ∀ i, 0 < (![x, y, z] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> assumption
  have h := symmetricEllipticR_mul_neg_gt (a := -1 / 2) (by norm_num) (b := fun _ : Fin 3 => 1 / 2)
    (by intro i; norm_num) hp hn
  rw [symmetricEllipticRF_eq_symmetricEllipticR (ofReal_mem_slitPlane.mpr hx)
    (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz),
    symmetricEllipticRG_eq_symmetricEllipticR (ofReal_mem_slitPlane.mpr hx)
      (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz)]
  have he : (fun i => ((![x, y, z] : Fin 3 → ℝ) i : ℂ)) = ![(x : ℂ), y, z] := by
    ext i; fin_cases i <;> rfl
  simpa only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat, neg_div, neg_neg, he] using h

/-- On nonnegative real arguments, `R_F` is its convergent real square-root integral. -/
private lemma symmetricEllipticRF_re_integral_and_integrable {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    (symmetricEllipticRF x y z).re =
        (1 / 2) * ∫ t in Ioi (0 : ℝ), (√(t + x) * √(t + y) * √(t + z))⁻¹ ∧
      IntegrableOn (fun t => (√(t + x) * √(t + y) * √(t + z))⁻¹) (Ioi (0 : ℝ)) := by
  have he : (fun t : ℝ => (carlsonRootProduct x y z t)⁻¹) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => (((√(t + x) * √(t + y) * √(t + z))⁻¹ : ℝ) : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [carlsonRootProduct_ofReal (by linarith) (by linarith) (by linarith), ofReal_inv]
  have hxc : IsCarlsonArgument (x : ℂ) := by
    rcases hx.eq_or_lt with hh | hh
    · exact Or.inr (by exact_mod_cast hh.symm)
    · exact Or.inl (ofReal_mem_slitPlane.mpr hh)
  have hi := (integrableOn_symmetricEllipticRF_integrand hxc (ofReal_mem_slitPlane.mpr hy)
    (ofReal_mem_slitPlane.mpr hz)).congr he
  constructor
  · rw [symmetricEllipticRF, integral_congr_ae he, integral_complex_ofReal]
    simp
  · change Integrable (fun t : ℝ => (√(t + x) * √(t + y) * √(t + z))⁻¹)
      (volume.restrict (Ioi (0 : ℝ)))
    have hir := hi.re
    convert hir using 1

/-- Replacing two distinct positive arguments by their arithmetic or geometric mean
strictly brackets the real `R_F` kernel. -/
private lemma symmetricEllipticRF_RC_kernel_bounds {x y z t : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hyz : y ≠ z) :
    (√(t + x) * (t + (y + z) / 2))⁻¹ < (√(t + x) * √(t + y) * √(t + z))⁻¹ ∧
      (√(t + x) * √(t + y) * √(t + z))⁻¹ < (√(t + x) * (t + √(y * z)))⁻¹ := by
  have hp : 0 < √(t + x) := Real.sqrt_pos.mpr (by linarith)
  have hq : 0 < √(t + y) * √(t + z) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hs : (√(t + y) * √(t + z)) ^ 2 = (t + y) * (t + z) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have ha : √(t + y) * √(t + z) < t + (y + z) / 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hyz)]
  have hne : √y ≠ √z := by
    intro h
    exact hyz ((Real.sqrt_inj hy.le hz.le).mp h)
  have hg : 0 < y + z - 2 * √(y * z) := by
    rw [Real.sqrt_mul hy.le]
    nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt hz.le,
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hb : t + √(y * z) < √(t + y) * √(t + z) := by
    nlinarith [Real.sq_sqrt (mul_pos hy hz).le, Real.sqrt_nonneg (y * z), mul_pos ht hg]
  constructor
  · rw [mul_assoc]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (mul_lt_mul_of_pos_left ha hp)
  · rw [mul_assoc]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (mul_lt_mul_of_pos_left hb hp)

/-- DLMF 19.24.15: `R_C(x, (y + z)/2) ≤ R_F(x, y, z) ≤ R_C(x, √(yz))` for `x ≥ 0` and `y, z > 0`,
with equality (in either inequality) iff `y = z`. -/
@[dlmf 19.24.E15]
theorem symmetricEllipticRF_symmetricEllipticRC_bounds {x y z : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) (hz : 0 < z) :
    (symmetricEllipticRC x (((y + z) / 2 : ℝ) : ℂ)).re ≤ (symmetricEllipticRF x y z).re ∧
      (symmetricEllipticRF x y z).re ≤ (symmetricEllipticRC x ((√(y * z) : ℝ) : ℂ)).re ∧
      ((symmetricEllipticRC x (((y + z) / 2 : ℝ) : ℂ)).re =
          (symmetricEllipticRF x y z).re ↔ y = z) ∧
      ((symmetricEllipticRF x y z).re =
          (symmetricEllipticRC x ((√(y * z) : ℝ) : ℂ)).re ↔ y = z) := by
  have hA : 0 < (y + z) / 2 := by positivity
  have hG : 0 < √(y * z) := Real.sqrt_pos.mpr (mul_pos hy hz)
  have hrc (q : ℝ) (hq : 0 < q) : symmetricEllipticRC x q = symmetricEllipticRF x q q :=
    symmetricEllipticRC_eq_symmetricEllipticRF _
      (not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hq))
  rw [hrc _ hA, hrc _ hG]
  by_cases hyz : y = z
  · subst z
    rw [show (y + y) / 2 = y by ring,
      show √(y * y) = y by rw [← sq, Real.sqrt_sq hy.le]]
    simp
  · have hi := symmetricEllipticRF_re_integral_and_integrable hx hy hz
    have hia := symmetricEllipticRF_re_integral_and_integrable hx hA hA
    have hig := symmetricEllipticRF_re_integral_and_integrable hx hG hG
    have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by
      intro hzero
      have h := Measure.restrict_eq_zero.mp hzero
      simp at h⟩
    have hprod (q t : ℝ) (hq : 0 < q) (ht : 0 < t) :
        (√(t + x) * √(t + q) * √(t + q))⁻¹ = (√(t + x) * (t + q))⁻¹ := by
      rw [mul_assoc, ← sq, Real.sq_sqrt (by linarith)]
    have hL : (∫ t in Ioi (0 : ℝ),
        (√(t + x) * √(t + (y + z) / 2) * √(t + (y + z) / 2))⁻¹) <
        ∫ t in Ioi (0 : ℝ), (√(t + x) * √(t + y) * √(t + z))⁻¹ := by
      apply integral_lt_integral_of_ae_lt hia.2 hi.2
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [hprod _ _ hA ht]
      exact (symmetricEllipticRF_RC_kernel_bounds hx hy hz ht hyz).1
    have hU : (∫ t in Ioi (0 : ℝ), (√(t + x) * √(t + y) * √(t + z))⁻¹) <
        ∫ t in Ioi (0 : ℝ), (√(t + x) * √(t + √(y * z)) * √(t + √(y * z)))⁻¹ := by
      apply integral_lt_integral_of_ae_lt hi.2 hig.2
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [hprod _ _ hG ht]
      exact (symmetricEllipticRF_RC_kernel_bounds hx hy hz ht hyz).2
    have hL' : (symmetricEllipticRF x (((y + z) / 2 : ℝ) : ℂ) (((y + z) / 2 : ℝ) : ℂ)).re <
        (symmetricEllipticRF x y z).re := by
      rw [hia.1, hi.1]
      linarith
    have hU' : (symmetricEllipticRF x y z).re <
        (symmetricEllipticRF x ((√(y * z) : ℝ) : ℂ) ((√(y * z) : ℝ) : ℂ)).re := by
      rw [hi.1, hig.1]
      linarith
    exact ⟨hL'.le, hU'.le, iff_of_false (ne_of_lt hL') hyz,
      iff_of_false (ne_of_lt hU') hyz⟩

end DLMF.EllipticIntegrals
