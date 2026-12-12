/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.ModulusPhase.Representations
public import DLMF.Airy.ModulusPhase.ModulusPhaseCoefficients
import DLMF.Airy.ModulusTools
import DLMFMathlib.Analysis.Asymptotics.Watson
public import DLMF.Airy.ModulusPhase.NicholsonKernel

/-!
# Nicholson representations for Airy moduli

The Nicholson-type formula for `Ai Ai' + Bi Bi'`, monotonicity of the Airy moduli
(DLMF §9.8(iii)) and the signed remainder estimate for the expansion of `N²` at `-∞`
(DLMF §9.8(iv)). Nicholson's kernels, the integrals for `M²` and `N²` and the remainder estimate
for `M²` live in `DLMF.Airy.ModulusPhase.NicholsonKernel`.

## Main definitions

* `ModulusPhase.kernel1`: the Nicholson kernel for `Ai Ai' + Bi Bi'`.

## Main results

* `ModulusPhase.cross_eq_integral`: the Nicholson-type formula for `Ai Ai' + Bi Bi'`.
* `ModulusPhase.derivSq_error`: error bounds for the expansion of `N²` at `-∞`.
* `monotone_airy_modulus`, `monotone_airy_modulus_deriv`: `M` and `M'` are strictly increasing
  on `(-∞, 0]` (DLMF §9.8(iii)).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology

namespace DLMF.Airy

/-! ### Nicholson's formula on the real line and its consequences -/

section Nicholson

open scoped Nat

/-- Error bound for the truncated expansion of `N²` at `-∞` with `N + 1` terms. -/
theorem ModulusPhase.derivSq_error {x : ℝ} (hx : x < 0) (N : ℕ) :
    |airyDerivModulus x ^ 2 - ∑ k ∈ Finset.range (N + 1),
        (-x) ^ (1 / 2 : ℝ) / π * x ^ (-(3 * k : ℤ)) * airyDerivModulusCoeff k| ≤
      (|airyModulusCoeff (N + 1)| + π * ((π * Real.sqrt π)⁻¹ / 2 *
        (Real.Gamma ((3 * N + 2 : ℕ) + 1 / 2) / (12 ^ N * N !)))) *
        |(-x) ^ (1 / 2 : ℝ) / π * x ^ (-(3 * (N + 1 : ℕ) : ℤ))| := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ x = -s := ⟨-x, by linarith, by ring⟩
  rw [neg_neg]
  have hπ := Real.pi_pos
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
  have hsq : s * s ^ (-1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) := by
    rw [show s * s ^ (-1 / 2 : ℝ) = s ^ (1 : ℝ) * s ^ (-1 / 2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hs]; norm_num
  -- decomposition of `N²`
  have hN : airyDerivModulus (-s) ^ 2 = (π * Real.sqrt π)⁻¹ / 2 *
      (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) + s * airyModulus (-s) ^ 2 := by
    rw [ModulusPhase.derivSq_eq_integral, ModulusPhase.sq_eq_integral]; ring
  have hsum : ∑ k ∈ Finset.range (N + 1),
      s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * k : ℤ)) * airyDerivModulusCoeff k =
      s * (s ^ (-1 / 2 : ℝ) / π * airyModulusSum false (N + 1) (-s)) +
        ∑ j ∈ Finset.range N, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
          (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1)) := by
    simp only [airyModulusSum, Bool.false_eq_true, ite_false, Finset.mul_sum]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    have h0 : airyDerivModulusCoeff 0 = airyModulusCoeff 0 := by
      simp [airyDerivModulusCoeff]
    rw [h0]
    simp only [CharP.cast_eq_zero, mul_zero, neg_zero, zpow_zero, mul_one]
    rw [show s ^ (1 / 2 : ℝ) / π * airyModulusCoeff 0 - s * (s ^ (-1 / 2 : ℝ) / π *
      airyModulusCoeff 0) = 0 by rw [← hsq]; ring, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsq]; push_cast; ring
  rw [hN, hsum]
  have e1 := (ModulusPhase.sq_error_bound (x := -s) (by linarith) (N + 1)).1
  rw [neg_neg] at e1
  have e2 := ModulusPhase.kernel2_error hs N
  have key : (π * Real.sqrt π)⁻¹ / 2 * (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) +
      s * airyModulus (-s) ^ 2 - (s * (s ^ (-1 / 2 : ℝ) / π * airyModulusSum false (N + 1) (-s)) +
        ∑ j ∈ Finset.range N, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
          (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1))) =
      s * (airyModulus (-s) ^ 2 - s ^ (-1 / 2 : ℝ) / π * airyModulusSum false (N + 1) (-s)) +
      ((π * Real.sqrt π)⁻¹ / 2 * (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) -
        ∑ j ∈ Finset.range N, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
          (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1))) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have hphi : |s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (N + 1 : ℕ) : ℤ))| =
      s ^ (-(((3 * N + 2 : ℕ) : ℝ) + 1 / 2)) / π := by
    rw [abs_mul, abs_of_pos (by positivity), zpow_neg, abs_inv, abs_zpow, abs_neg, abs_of_pos hs,
      show (3 * ((N + 1 : ℕ) : ℤ)) = ((3 * N + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Real.rpow_neg hs.le, Real.rpow_add hs, Real.rpow_natCast,
      show s ^ (3 * N + 3) = s ^ (3 * N + 2) * (s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) by
        rw [← Real.rpow_add hs]; norm_num; ring]
    field_simp
  have hpsi : s * |s ^ (-1 / 2 : ℝ) / π * airyModulusCoeff (N + 1) *
      (-s) ^ (-(3 * (N + 1 : ℕ) : ℤ))| =
      |airyModulusCoeff (N + 1)| * |s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (N + 1 : ℕ) : ℤ))| := by
    rw [← hsq, ← abs_of_pos hs]
    simp only [abs_mul, abs_div, abs_of_pos hπ, abs_abs]
    ring
  rw [hphi] at hpsi ⊢
  rw [abs_mul, abs_of_pos hs]
  have := mul_le_mul_of_nonneg_left e1 hs.le
  push_cast at this hpsi e2 ⊢
  rw [hpsi] at this
  have e2' : (π * Real.sqrt π)⁻¹ / 2 * (Real.Gamma ((3 * N + 2 : ℕ) + 1 / 2) *
      s ^ (-(((3 * N + 2 : ℕ) : ℝ) + 1 / 2)) / (12 ^ N * N !)) =
      π * ((π * Real.sqrt π)⁻¹ / 2 * (Real.Gamma ((3 * N + 2 : ℕ) + 1 / 2) / (12 ^ N * N !))) *
        (s ^ (-(((3 * N + 2 : ℕ) : ℝ) + 1 / 2)) / π) := by
    field_simp
  push_cast at e2'
  rw [e2'] at e2
  nlinarith [this, e2]

/-- The exponential remainder is continuous. -/
theorem ModulusPhase.continuous_remainder (K : ℕ) : Continuous (ModulusPhase.remainder K) := by
  unfold ModulusPhase.remainder; fun_prop

/-- `|R_K(w)| ≤ w^K / K!` for `w ≥ 0`. -/
theorem ModulusPhase.remainder_abs_le (K : ℕ) {w : ℝ} (hw : 0 ≤ w) : |ModulusPhase.remainder K w| ≤
    w ^ K / K ! := by
  have hb := ModulusPhase.remainder_bounds K hw
  have : |ModulusPhase.remainder K w| = (-1) ^ K * ModulusPhase.remainder K w := by
    rw [← abs_of_nonneg hb.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [this]; exact hb.2

/-- The moment `t^{3K+3/2}` written in the kernel's factored form. -/
theorem ModulusPhase.pow_factor {t : ℝ} (ht : 0 < t) (K : ℕ) :
    t ^ ((((3 * K + 2 : ℕ) : ℝ) + 1 / 2) - 1) = t ^ (3 * K) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) := by
  rw [show (((3 * K + 2 : ℕ) : ℝ) + 1 / 2) - 1 = ((3 * K + 2 : ℕ) : ℝ) + (-(1 / 2)) by ring,
    Real.rpow_add ht, Real.rpow_natCast, pow_add]; ring

/-- The pointwise first-neglected-term bound for the `N²` error integrand. -/
theorem ModulusPhase.derivError_pointwise (s : ℝ) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1) ^ K * (Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
            ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))) ∧
    (-1) ^ K * (Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
            ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))) ≤
      Real.exp (-s * t) * t ^ ((((3 * K + 2 : ℕ) : ℝ) + 1 / 2) - 1) *
        ((6 * K + 7) / (24 * 12 ^ K * (K + 1 : ℕ)!)) := by
  have hu : 0 ≤ t ^ 3 / 12 := by positivity
  obtain ⟨p0, p1⟩ := ModulusPhase.remainder_bounds K hu
  obtain ⟨q0, q1⟩ := ModulusPhase.remainder_bounds (K + 1) hu
  set p := (-1) ^ K * ModulusPhase.remainder K (t ^ 3 / 12)
  set q := (-1) ^ (K + 1) * ModulusPhase.remainder (K + 1) (t ^ 3 / 12)
  have ex : 0 < Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) := by positivity
  have e : (-1) ^ K * (Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
      (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
          ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))) =
      Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * (t ^ 2 * p / 4 + q / (2 * t)) := by
    simp only [p, q, pow_succ]; ring
  rw [e, ModulusPhase.pow_factor ht K]
  constructor
  · positivity
  · have hb : t ^ 2 * p / 4 + q / (2 * t) ≤ t ^ (3 * K) * t ^ 2 *
        ((6 * K + 7) / (24 * 12 ^ K * (K + 1 : ℕ)!)) := by
      have h1 : t ^ 2 * p / 4 ≤ t ^ 2 * ((t ^ 3 / 12) ^ K / K !) / 4 := by gcongr
      have h2 : q / (2 * t) ≤ (t ^ 3 / 12) ^ (K + 1) / (K + 1)! / (2 * t) := by gcongr
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [Nat.factorial_succ, div_pow, div_pow, pow_mul, pow_succ, pow_succ]
      push_cast
      field_simp
      ring
    calc _ ≤ Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * (t ^ (3 * K) * t ^ 2 *
          ((6 * K + 7) / (24 * 12 ^ K * (K + 1 : ℕ)!))) := mul_le_mul_of_nonneg_left hb ex.le
      _ = _ := by ring

/-- The truncation error of `π^{-3/2}/2 ∫₀^∞ e^{-st} t^{3/2} e^{-t³/12} dt` as an integral of the
exponential remainder. -/
theorem ModulusPhase.kernel2_error_integral {s : ℝ} (hs : 0 < s) (K : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
      ModulusPhase.remainder K (t ^ 3 / 12)) (Ioi 0) ∧
    (π * Real.sqrt π)⁻¹ / 2 * (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) -
      ∑ j ∈ Finset.range K, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
        (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1)) =
      (π * Real.sqrt π)⁻¹ / 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (t ^ 2 * t ^ (-(1 / 2) : ℝ)) * ModulusPhase.remainder K (t ^ 3 / 12) := by
  set B : ℕ → ℝ → ℝ := fun j t => Real.exp (-s * t) * t ^ ((((3 * j + 2 : ℕ) : ℝ) + 1 / 2) - 1) *
    ((-1) ^ j / (12 ^ j * j !))
  have hB : ∀ j, IntegrableOn (B j) (Ioi 0) := fun j =>
    (ModulusPhase.moment_integral (3 * j + 2) hs).1.mul_const _
  have hBi : ∀ j, ∫ t in Ioi (0 : ℝ), B j t =
      Real.Gamma ((3 * j + 2 : ℕ) + 1 / 2) * s ^ (-(((3 * j + 2 : ℕ) : ℝ) + 1 / 2)) *
        ((-1) ^ j / (12 ^ j * j !)) := fun j => by
    rw [integral_mul_const, (ModulusPhase.moment_integral (3 * j + 2) hs).2]
  have hpt : ∀ t : ℝ, 0 < t → ModulusPhase.kernel2 (-s) t =
      Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) * ModulusPhase.remainder K (t ^ 3 / 12) +
        ∑ j ∈ Finset.range K, B j t := by
    intro t ht
    simp only [ModulusPhase.kernel2, ModulusPhase.remainder, B]
    have : ∀ j ∈ Finset.range K, Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
        ((-(t ^ 3 / 12)) ^ j / j !) = Real.exp (-s * t) *
          t ^ ((((3 * j + 2 : ℕ) : ℝ) + 1 / 2) - 1) * ((-1) ^ j / (12 ^ j * j !)) := by
      intro j _
      rw [ModulusPhase.pow_factor ht j, neg_pow, div_pow, pow_mul]
      field_simp
    rw [← Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring
  have hA : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
      ModulusPhase.remainder K (t ^ 3 / 12)) (Ioi 0) := by
    refine ((ModulusPhase.integrable_kernel2 (-s)).sub
      (integrable_finsetSum (Finset.range K) fun k _ => hB k)).congr_fun
      (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hpt t ht]
    ring
  refine ⟨hA, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add hA (integrable_finsetSum (Finset.range K) fun k _ => hB k),
    integral_finsetSum (Finset.range K) fun k _ => hB k, mul_add, Finset.mul_sum]
  simp only [hBi, ModulusPhase.deriv_term_identity _ hs, add_sub_cancel_right]

/-- The `N²` error integrand `e^{-st} t^{-1/2} (t² R_K/4 - R_{K+1}/(2t))` is integrable. -/
theorem ModulusPhase.integrable_derivError (s : ℝ) (hs : 0 < s) (K : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
      (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
          ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t)))
      (Ioi 0) := by
  have hc := ModulusPhase.continuous_remainder
  refine ((ModulusPhase.moment_integral (3 * K + 2) hs).1.mul_const
    ((6 * K + 7) / (24 * 12 ^ K * (K + 1 : ℕ)!))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    have : t ≠ 0 := ht.ne'
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) t :=
      Real.continuousAt_rpow_const _ _ (Or.inl this)
    have h2 : ContinuousAt (fun t : ℝ => ModulusPhase.remainder K (t ^ 3 / 12)) t :=
      ((hc K).comp (by fun_prop)).continuousAt
    have h3 : ContinuousAt (fun t : ℝ => ModulusPhase.remainder (K + 1) (t ^ 3 / 12)) t :=
      ((hc (K + 1)).comp (by fun_prop)).continuousAt
    have h5 : ContinuousAt (fun t : ℝ => 2 * t) t := by fun_prop
    exact (((Real.continuous_exp.continuousAt).comp (by fun_prop)).mul h1).mul
      ((((continuousAt_id.pow 2).mul h2).div_const 4).sub
        (h3.div h5 (by simpa using this)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    obtain ⟨h0, h1⟩ := ModulusPhase.derivError_pointwise s K ht
    have e : ‖Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
            ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))‖ =
        (-1) ^ K * (Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
            ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))) := by
      rw [← abs_of_nonneg h0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_eq_abs]
    rw [e]
    exact h1

/-- Integration by parts for the `M²` error integrand:
`s ∫ e^{-st} t^{-1/2} R_{K+1}(t³/12) = ∫ e^{-st} t^{-1/2}(t² R_K/4 - R_{K+1}/(2t)) - ½ ∫ e^{-st}
t^{3/2} R_K`. -/
theorem ModulusPhase.derivError_byParts {s : ℝ} (hs : 0 < s) (K : ℕ) :
    s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        ModulusPhase.remainder (K + 1) (t ^ 3 / 12) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
            ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))) -
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
        ModulusPhase.remainder K (t ^ 3 / 12)) / 2 := by
  set F : ℝ → ℝ := fun t => Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
      ModulusPhase.remainder (K + 1) (t ^ 3 / 12)
  set E : ℝ → ℝ := fun t => Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
    (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
        ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t))
  set B : ℝ → ℝ := fun t => Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
    ModulusPhase.remainder K (t ^ 3 / 12)
  have hA : IntegrableOn F (Ioi 0) := (ModulusPhase.sq_error_integral hs (K + 1)).1
  have hE : IntegrableOn E (Ioi 0) := ModulusPhase.integrable_derivError s hs K
  have hB : IntegrableOn B (Ioi 0) := (ModulusPhase.kernel2_error_integral hs K).1
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (-s * F t + (E t - B t / 2)) t := by
    intro t (ht : 0 < t)
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * t) * (-s)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-s)).exp
    have h2 := Real.hasDerivAt_rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl ht.ne')
    have h3 : HasDerivAt (fun t : ℝ => ModulusPhase.remainder (K + 1) (t ^ 3 / 12))
        (-ModulusPhase.remainder K (t ^ 3 / 12) * (3 * t ^ 2 / 12)) t := by
      have h4 : HasDerivAt (fun t : ℝ => t ^ 3 / 12) (3 * t ^ 2 / 12) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 12
      exact (ModulusPhase.hasDerivAt_remainder K (t ^ 3 / 12)).comp t h4
    convert (h1.mul h2).mul h3 using 1
    simp only [F, E, B, Pi.mul_apply]
    rw [Real.rpow_sub_one ht.ne']
    field_simp
    ring
  have f'int : IntegrableOn (fun t => -s * F t + (E t - B t / 2)) (Ioi 0) :=
    (hA.const_mul (-s)).add (hE.sub (hB.div_const 2))
  have hlim : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv f'int hA
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF0]
    set p : ℝ := ((3 * (K + 1) : ℕ) : ℝ) + (-(1 / 2))
    have hp : 0 < p := by simp only [p]; push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hg : Tendsto (fun t : ℝ => t ^ p / (12 ^ (K + 1) * (K + 1)!)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).div_const
        (12 ^ (K + 1) * ((K + 1)! : ℝ))).tendsto
      rw [Real.zero_rpow hp.ne', zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rcases ht.eq_or_lt with rfl | ht
    · rw [hF0, norm_zero, Real.zero_rpow hp.ne', zero_div]
    · have hb := ModulusPhase.remainder_abs_le (K + 1) (w := t ^ 3 / 12) (by positivity)
      have he : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hw : 0 < t ^ (-(1 / 2) : ℝ) := by positivity
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hw]
      have e : t ^ p / (12 ^ (K + 1) * (K + 1)!) =
          t ^ (-(1 / 2) : ℝ) * ((t ^ 3 / 12) ^ (K + 1) / (K + 1)!) := by
        simp only [p]
        rw [Real.rpow_add ht, Real.rpow_natCast, div_pow, pow_mul]
        field_simp
      rw [e]
      calc Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * |ModulusPhase.remainder (K + 1) (t ^ 3 / 12)|
          ≤ 1 * t ^ (-(1 / 2) : ℝ) * ((t ^ 3 / 12) ^ (K + 1) / (K + 1)!) := by gcongr
        _ = _ := by ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv f'int hlim
  rw [hF0, sub_zero] at key
  have i1 : ∫ t in Ioi (0 : ℝ), -s * F t + (E t - B t / 2) =
      (∫ t in Ioi (0 : ℝ), -s * F t) + ∫ t in Ioi (0 : ℝ), (E t - B t / 2) :=
    integral_add (hA.const_mul (-s)) (hE.sub (hB.div_const 2))
  have i2 : ∫ t in Ioi (0 : ℝ), (E t - B t / 2) =
      (∫ t in Ioi (0 : ℝ), E t) - ∫ t in Ioi (0 : ℝ), B t / 2 :=
    integral_sub hE (hB.div_const 2)
  rw [i1, i2, integral_const_mul, integral_div] at key
  linarith

/-- `d_{K+1} = (d_{K+1} - a_{K+1}) (6K+7)/(12(K+1))` for the `N²` and `M²` coefficients. -/
theorem ModulusPhase.derivCoeff_eq (K : ℕ) :
    airyDerivModulusCoeff (K + 1) = (airyDerivModulusCoeff (K + 1) - airyModulusCoeff (K + 1)) *
      ((6 * K + 7) / (12 * (K + 1))) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : (1 - 6 * ((K + 1 : ℕ) : ℝ)) ≠ 0 := by push_cast; linarith
  have h2 : (12 * ((K : ℝ) + 1)) ≠ 0 := by positivity
  simp only [airyDerivModulusCoeff]
  field_simp
  push_cast
  ring

/-- The first neglected term of the `N²` expansion as a moment integral. -/
theorem ModulusPhase.derivModulus_term_identity (K : ℕ) {s : ℝ} (hs : 0 < s) :
    (π * Real.sqrt π)⁻¹ * (Real.Gamma ((3 * K + 2 : ℕ) + 1 / 2) *
      s ^ (-(((3 * K + 2 : ℕ) : ℝ) + 1 / 2)) * ((6 * K + 7) / (24 * 12 ^ K * (K + 1 : ℕ)!))) *
        (-1) ^ K =
      s ^ (1 / 2 : ℝ) / π * airyDerivModulusCoeff (K + 1) * (-s) ^ (-(3 * (K + 1 : ℕ) : ℤ)) := by
  have h := ModulusPhase.deriv_term_identity K hs
  rw [ModulusPhase.derivCoeff_eq K]
  have e : s ^ (1 / 2 : ℝ) / π * ((airyDerivModulusCoeff (K + 1) - airyModulusCoeff (K + 1)) *
      ((6 * K + 7) / (12 * (K + 1)))) * (-s) ^ (-(3 * (K + 1 : ℕ) : ℤ)) =
      (s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (K + 1 : ℕ) : ℤ)) *
        (airyDerivModulusCoeff (K + 1) - airyModulusCoeff (K + 1))) *
          ((6 * K + 7) / (12 * (K + 1))) := by ring
  rw [e, ← h, Nat.factorial_succ]
  push_cast
  field_simp
  norm_num

/-- Splitting the truncated `N²` series into the `M²` series and the kernel-2 series. -/
theorem ModulusPhase.derivSum_split {s : ℝ} (hs : 0 < s) (K : ℕ) :
    s ^ (1 / 2 : ℝ) / π * airyModulusSum true (K + 1) (-s) =
      s * (s ^ (-1 / 2 : ℝ) / π * airyModulusSum false (K + 1) (-s)) +
        ∑ j ∈ Finset.range K, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
          (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1)) := by
  have hsq : s * s ^ (-1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) := by
    rw [show s * s ^ (-1 / 2 : ℝ) = s ^ (1 : ℝ) * s ^ (-1 / 2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hs]; norm_num
  simp only [airyModulusSum, ite_true, Bool.false_eq_true, ite_false, Finset.mul_sum]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : airyDerivModulusCoeff 0 = airyModulusCoeff 0 := by
    simp [airyDerivModulusCoeff]
  rw [h0]
  simp only [CharP.cast_eq_zero, mul_zero, neg_zero, zpow_zero, mul_one]
  rw [show s ^ (1 / 2 : ℝ) / π * airyModulusCoeff 0 - s * (s ^ (-1 / 2 : ℝ) / π *
    airyModulusCoeff 0) = 0 by rw [← hsq]; ring, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hsq]; push_cast; ring

/-- The error of the truncated expansion of `N²` at `-∞` as a single integral:
`N(-s)² - (s^{1/2}/π) ∑_{k<K+1} d_k (-s)^{-3k} =
π^{-3/2} ∫₀^∞ e^{-st} t^{-1/2} (t² R_K(t³/12)/4 - R_{K+1}(t³/12)/(2t)) dt`. -/
theorem ModulusPhase.derivSq_error_integral {s : ℝ} (hs : 0 < s) (K : ℕ) :
    airyDerivModulus (-s) ^ 2 - s ^ (1 / 2 : ℝ) / π * airyModulusSum true (K + 1) (-s) =
      (π * Real.sqrt π)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        (t ^ 2 * ModulusPhase.remainder K (t ^ 3 / 12) / 4 -
            ModulusPhase.remainder (K + 1) (t ^ 3 / 12) / (2 * t)) := by
  have hN : airyDerivModulus (-s) ^ 2 = (π * Real.sqrt π)⁻¹ / 2 *
      (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) + s * airyModulus (-s) ^ 2 := by
    rw [ModulusPhase.derivSq_eq_integral, ModulusPhase.sq_eq_integral]; ring
  have h1 := (ModulusPhase.sq_error_integral hs (K + 1)).2
  have h2 := (ModulusPhase.kernel2_error_integral hs K).2
  have h3 := ModulusPhase.derivError_byParts hs K
  rw [hN, ModulusPhase.derivSum_split hs K]
  have : (π * Real.sqrt π)⁻¹ / 2 * (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) +
      s * airyModulus (-s) ^ 2 - (s * (s ^ (-1 / 2 : ℝ) / π * airyModulusSum false (K + 1) (-s)) +
        ∑ j ∈ Finset.range K, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
          (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1))) =
      s * (airyModulus (-s) ^ 2 - s ^ (-1 / 2 : ℝ) / π * airyModulusSum false (K + 1) (-s)) +
      ((π * Real.sqrt π)⁻¹ / 2 * (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) -
        ∑ j ∈ Finset.range K, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
          (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1))) := by ring
  rw [this, h1, h2]
  have e : s * ((π * Real.sqrt π)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      t ^ (-(1 / 2) : ℝ) * ModulusPhase.remainder (K + 1) (t ^ 3 / 12)) = (π * Real.sqrt π)⁻¹ *
      (s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        ModulusPhase.remainder (K + 1) (t ^ 3 / 12)) := by ring
  rw [e, h3]
  ring

/-- The cross-term Nicholson kernel `e^{xt} e^{-t³/12} t^{1/2}`. -/
@[expose]
noncomputable def ModulusPhase.kernel1 (x t : ℝ) : ℝ :=
  Real.exp (x * t) * (Real.exp (-(t ^ 3 / 12)) * (t ^ 1 * t ^ (-(1 / 2) : ℝ)))

/-- Nicholson-type formula for `Ai Ai' + Bi Bi'` on the real line. -/
theorem ModulusPhase.cross_eq_integral (x : ℝ) :
    DLMF.Airy.Real.airyAi x * DLMF.Airy.Real.airyAiDeriv x + DLMF.Airy.Real.airyBi x *
        DLMF.Airy.Real.airyBiDeriv x =
      (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel1 x t) / (2 * (π * Real.sqrt π)) := by
  have h := ModulusPhase.cross_integral x
  rw [airyAi_ofReal_eq, airyBi_ofReal_eq, airyAiDeriv_ofReal_eq, airyBiDeriv_ofReal_eq,
    ModulusPhase.pi_cpow] at h
  have hI : (∫ t : ℝ in Ioi 0, exp ((x : ℂ) * t - (t : ℂ) ^ 3 / 12) *
      ((t : ℂ) ^ 1 * (t : ℂ) ^ (-1 / 2 : ℂ))) =
          ((∫ t in Ioi (0 : ℝ), ModulusPhase.kernel1 x t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hc : ((t : ℂ) ^ (-1 / 2 : ℂ)) = ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht.le]; push_cast; ring_nf
    simp only [ModulusPhase.kernel1]
    rw [hc]; push_cast
    rw [sub_eq_add_neg, Complex.exp_add]; ring
  rw [hI] at h
  exact_mod_cast h

/-- `|x|^{1/2} M(x)² < 1/π` for `x < 0`. -/
theorem ModulusPhase.sqrt_mul_sq_lt {s : ℝ} (hs : 0 < s) : s ^ (1 / 2 : ℝ) *
    airyModulus (-s) ^ 2 < 1 / π := by
  have hπ := Real.pi_pos
  rw [ModulusPhase.sqrt_mul_sq hs]
  have hG : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-(1 / 2) : ℝ) = Real.sqrt π := by
    rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num)]
    norm_num
  have hint := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at hint
  have hlt : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * (Real.exp (-(u ^ 3 / (12 * s ^ 3))) *
      u ^ (-(1 / 2) : ℝ))) < ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-(1 / 2) : ℝ) := by
    rw [← sub_pos, ← integral_sub hint (ModulusPhase.integrable_scaled hs.le)]
    refine ModulusPhase.integral_pos
        (hint.sub (ModulusPhase.integrable_scaled hs.le)) fun u hu => ?_
    have : Real.exp (-(u ^ 3 / (12 * s ^ 3))) < 1 := Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (by positivity))
    have h2 : 0 < Real.exp (-u) * u ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith
  rw [hG] at hlt
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
  rw [div_lt_div_iff₀ (by positivity) hπ]
  nlinarith

end Nicholson

/-- `M(x)` is strictly increasing on `(-∞, 0]`, DLMF §9.8(iii). -/
theorem monotone_airy_modulus :
    StrictMonoOn (airyModulus) (Iic 0) := by
  intro x _ y _ hxy
  exact lt_of_pow_lt_pow_left₀ 2 (airyModulus_pos y).le (ModulusPhase.sq_strictMono hxy)

/-- `M'(x)` is strictly increasing on `(-∞, 0]`, DLMF §9.8(iii). -/
theorem monotone_airy_modulus_deriv :
    StrictMonoOn (deriv airyModulus) (Iic 0) := by
  have hπ := Real.pi_pos
  set C : ℝ → ℝ := fun x => DLMF.Airy.Real.airyAi x * DLMF.Airy.Real.airyAiDeriv x +
      DLMF.Airy.Real.airyBi x * DLMF.Airy.Real.airyBiDeriv x
  have hC : ∀ x, HasDerivAt C (airyDerivModulus x ^ 2 + x * airyModulus x ^ 2) x := fun x => by
    have h := ((DLMF.Airy.Real.hasDerivAt_airyAi x).mul
        (DLMF.Airy.Real.hasDerivAt_airyAiDeriv x)).add
      ((DLMF.Airy.Real.hasDerivAt_airyBi x).mul (DLMF.Airy.Real.hasDerivAt_airyBiDeriv x))
    refine h.congr_deriv ?_
    rw [airyDerivModulus_sq, airyModulus_sq]; ring
  have hD : ∀ x, HasDerivAt (deriv airyModulus)
      (((airyDerivModulus x ^ 2 + x * airyModulus x ^ 2) * airyModulus x -
        C x * (C x / airyModulus x)) / airyModulus x ^ 2) x := fun x => by
    rw [deriv_airyModulus]
    exact (hC x).div (hasDerivAt_airyModulus x) (airyModulus_pos x).ne'
  refine strictMonoOn_of_deriv_pos (convex_Iic 0)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Iic, mem_Iio] at hx
  rw [(hD x).deriv]
  have hM := airyModulus_pos x
  have hL := airy_lagrange x
  rw [← airyModulus_sq, ← airyDerivModulus_sq] at hL
  have hb := ModulusPhase.sqrt_mul_sq_lt (s := -x) (by linarith)
  rw [neg_neg] at hb
  have hsq : ((-x) ^ (1 / 2 : ℝ)) ^ 2 = -x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have key : 0 < 1 / π ^ 2 + x * airyModulus x ^ 4 := by
    have h0 : 0 ≤ (-x) ^ (1 / 2 : ℝ) * airyModulus x ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
    have h1 : ((-x) ^ (1 / 2 : ℝ) * airyModulus x ^ 2) ^ 2 < (1 / π) ^ 2 :=
      pow_lt_pow_left₀ hb h0 (by norm_num)
    rw [mul_pow, hsq] at h1
    have : (1 / π) ^ 2 = 1 / π ^ 2 := by ring
    nlinarith
  have e : ((airyDerivModulus x ^ 2 + x * airyModulus x ^ 2) * airyModulus x -
      C x * (C x / airyModulus x)) / airyModulus x ^ 2 =
      (1 / π ^ 2 + x * airyModulus x ^ 4) / airyModulus x ^ 3 := by
    have hNC : (airyDerivModulus x ^ 2 + x * airyModulus x ^ 2) * airyModulus x ^ 2 - C x ^ 2 =
        1 / π ^ 2 + x * airyModulus x ^ 4 := by
      simp only [C]
      field_simp
      linear_combination hL
    rw [← hNC]
    field_simp
  rw [e]; positivity

end DLMF.Airy
end
