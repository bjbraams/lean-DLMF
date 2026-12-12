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

/-!
# Nicholson's kernel for the Airy moduli

Nicholson's integral formula for the Airy modulus `M`, the analogous formula for the derivative
modulus `N`, and the signed remainder estimate for the expansion of `M²` at `-∞`
(DLMF §9.8(iv)).

## Main definitions

* `ModulusPhase.kernel`, `ModulusPhase.kernel2`: the Nicholson kernels for `M²` and `N²`.
* `ModulusPhase.remainder`: the remainder of the exponential series for `e^{-w}`.

## Main results

* `ModulusPhase.sq_eq_integral`: Nicholson's formula
  `M(x)² = π^{-3/2} ∫₀^∞ e^{xt - t³/12} t^{-1/2} dt` (DLMF 9.11.4).
* `ModulusPhase.derivSq_eq_integral`: the Nicholson-type formula for `N²`.
* `ModulusPhase.sq_strictMono`: `M²` is strictly increasing on `ℝ`.
* `ModulusPhase.sq_error_bound`: error bounds for the expansion of `M²` at `-∞`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology

namespace DLMF.Airy

/-! ### Nicholson's formula on the real line and its consequences -/

section Nicholson

open scoped Nat

/-- The real Nicholson kernel `e^{xt} e^{-t³/12} t^{-1/2}`. -/
@[expose]
noncomputable def ModulusPhase.kernel (x t : ℝ) : ℝ :=
  Real.exp (x * t) * (Real.exp (-(t ^ 3 / 12)) * t ^ (-(1 / 2) : ℝ))

/-- The defining equation of `kernel`. -/
theorem ModulusPhase.kernel_def (x t : ℝ) :
    ModulusPhase.kernel x t = Real.exp (x * t) * (Real.exp (-(t ^ 3 / 12)) * t ^ (-(1 / 2) : ℝ)) :=
  rfl

/-- The real Nicholson kernel is positive on `(0, ∞)`. -/
theorem ModulusPhase.kernel_pos (x : ℝ) {t : ℝ} (ht : 0 < t) : 0 < ModulusPhase.kernel x t := by
  unfold ModulusPhase.kernel; positivity

/-- **Nicholson's formula on the real line** (DLMF 9.11.4):
`M(x)² = π^{-3/2} ∫₀^∞ e^{xt - t³/12} t^{-1/2} dt`. -/
theorem ModulusPhase.sq_eq_integral (x : ℝ) :
    airyModulus x ^ 2 = (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel x t) / (π * Real.sqrt π) := by
  have h := (ModulusPhase.modulus_sq_exp_integral x).2
  rw [airyAi_ofReal_eq, airyBi_ofReal_eq, ModulusPhase.pi_cpow] at h
  have hI : (∫ t : ℝ in Ioi 0, exp ((x : ℂ) * t - (t : ℂ) ^ 3 / 12) * (t : ℂ) ^ (-1 / 2 : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), ModulusPhase.kernel x t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [ModulusPhase.kernel]
    rw [ofReal_mul, ofReal_mul, ofReal_exp, ofReal_exp, ofReal_cpow ht.le]
    push_cast
    rw [sub_eq_add_neg, Complex.exp_add, show (-(1 / 2) : ℂ) = -1 / 2 by ring]; ring
  rw [hI] at h
  rw [airyModulus_sq]
  exact_mod_cast h

/-- The real Nicholson kernel is integrable on `(0, ∞)`. -/
theorem ModulusPhase.integrable_kernel (x : ℝ) : IntegrableOn (ModulusPhase.kernel x) (Ioi 0) :=
  ModulusPhase.integrableOn_exp x

/-- A function positive on `(0, ∞)` and integrable there has positive integral. -/
theorem ModulusPhase.integral_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ t, 0 < t → 0 < f t) : 0 < ∫ t in Ioi (0 : ℝ), f t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (hpos t ht).le
  · have : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun t (ht : 0 < t) =>
      ⟨(hpos t ht).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono this)
    rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- `M²` is strictly increasing on the whole real line. -/
theorem ModulusPhase.sq_strictMono : StrictMono fun x => airyModulus x ^ 2 := by
  intro x y hxy
  simp only [ModulusPhase.sq_eq_integral]
  have hπ : 0 < π * Real.sqrt π := by positivity
  refine div_lt_div_of_pos_right ?_ hπ
  rw [← sub_pos, ← integral_sub (ModulusPhase.integrable_kernel y)
      (ModulusPhase.integrable_kernel x)]
  refine ModulusPhase.integral_pos
      ((ModulusPhase.integrable_kernel y).sub (ModulusPhase.integrable_kernel x))
    fun t ht => ?_
  simp only [ModulusPhase.kernel]
  have h1 : Real.exp (x * t) < Real.exp (y * t) := Real.exp_lt_exp.2 (by nlinarith)
  have h2 : 0 < Real.exp (-(t ^ 3 / 12)) * t ^ (-(1 / 2) : ℝ) := by positivity
  nlinarith

/-- Scaling form of Nicholson's formula: for `s > 0`,
`s^{1/2} M(-s)² = π^{-3/2} ∫₀^∞ e^{-u} e^{-u³/(12 s³)} u^{-1/2} du`. -/
theorem ModulusPhase.sqrt_mul_sq {s : ℝ} (hs : 0 < s) :
    s ^ (1 / 2 : ℝ) * airyModulus (-s) ^ 2 = (∫ u in Ioi (0 : ℝ),
      Real.exp (-u) * (Real.exp (-(u ^ 3 / (12 * s ^ 3))) * u ^ (-(1 / 2) : ℝ))) /
        (π * Real.sqrt π) := by
  rw [ModulusPhase.sq_eq_integral, mul_div_assoc']
  congr 1
  have h := integral_comp_mul_left_Ioi (ModulusPhase.kernel (-s)) 0 (inv_pos.mpr hs)
  rw [mul_zero, smul_eq_mul, inv_inv] at h
  have hs12 : 0 < s ^ (1 / 2 : ℝ) := by positivity
  have key : ∀ u ∈ Ioi (0 : ℝ), ModulusPhase.kernel (-s) (s⁻¹ * u) = s ^ (1 / 2 : ℝ) *
      (Real.exp (-u) * (Real.exp (-(u ^ 3 / (12 * s ^ 3))) * u ^ (-(1 / 2) : ℝ))) := by
    intro u (hu : 0 < u)
    simp only [ModulusPhase.kernel]
    rw [Real.mul_rpow (inv_pos.mpr hs).le hu.le, Real.inv_rpow hs.le, Real.rpow_neg hs.le,
      inv_inv]
    have : -s * (s⁻¹ * u) = -u := by field_simp
    rw [this, mul_pow, inv_pow]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul] at h
  have hs0 : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by
    rw [← Real.rpow_add hs]; norm_num
  apply mul_left_cancel₀ hs12.ne'
  rw [← mul_assoc, hs0, h]

/-- The scaled Nicholson integrand is integrable. -/
theorem ModulusPhase.integrable_scaled {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (fun u : ℝ =>
    Real.exp (-u) * (Real.exp (-(u ^ 3 / (12 * s ^ 3))) * u ^ (-(1 / 2) : ℝ))) (Ioi 0) := by
  have hint := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
  refine hint.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      ((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (by positivity), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    have : Real.exp (-(t ^ 3 / (12 * s ^ 3))) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity))
    have h0 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
    have h1 : 0 < Real.exp (-t) := Real.exp_pos _
    calc Real.exp (-t) * (Real.exp (-(t ^ 3 / (12 * s ^ 3))) * t ^ (-(1 / 2) : ℝ))
        ≤ Real.exp (-t) * (1 * t ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = _ := by ring

/-- The remainder of the exponential series for `e^{-w}` after `K` terms. -/
@[expose]
noncomputable def ModulusPhase.remainder (K : ℕ) (w : ℝ) : ℝ :=
  Real.exp (-w) - ∑ k ∈ Finset.range K, (-w) ^ k / k !

/-- The defining equation of `remainder`. -/
theorem ModulusPhase.remainder_def (K : ℕ) (w : ℝ) :
    ModulusPhase.remainder K w = Real.exp (-w) - ∑ k ∈ Finset.range K, (-w) ^ k / k ! := rfl

/-- Derivative of the partial sums of `e^{-w}`. -/
theorem ModulusPhase.hasDerivAt_partial (K : ℕ) (w : ℝ) :
    HasDerivAt (fun w : ℝ => ∑ k ∈ Finset.range (K + 1), (-w) ^ k / k !)
      (-∑ k ∈ Finset.range K, (-w) ^ k / k !) w := by
  induction K with
  | zero => simpa using hasDerivAt_const w (1 : ℝ)
  | succ K ih =>
    have h := ih.add (((hasDerivAt_neg w).pow (K + 1)).div_const ((K + 1) ! : ℝ))
    simp only [Finset.sum_range_succ] at h ⊢
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Derivative of the exponential remainder: `R_{K+1}' = -R_K`. -/
theorem ModulusPhase.hasDerivAt_remainder (K : ℕ) (w : ℝ) :
    HasDerivAt (ModulusPhase.remainder (K + 1)) (-ModulusPhase.remainder K w) w := by
  have h := ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).sub
    (ModulusPhase.hasDerivAt_partial K w)
  unfold ModulusPhase.remainder
  exact h.congr_deriv (by ring)

/-- `R_{K+1}(0) = 0`. -/
theorem ModulusPhase.remainder_zero (K : ℕ) : ModulusPhase.remainder (K + 1) 0 = 0 := by
  simp [ModulusPhase.remainder, Finset.sum_range_succ']

/-- The alternating bound for the exponential remainder: for `w ≥ 0`,
`0 ≤ (-1)^K R_K(w) ≤ w^K / K!`. -/
theorem ModulusPhase.remainder_bounds (K : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ (-1) ^ K * ModulusPhase.remainder K w ∧ (-1) ^ K * ModulusPhase.remainder K w ≤
        w ^ K / K ! := by
  induction K generalizing w with
  | zero =>
    simp only [pow_zero, one_mul, ModulusPhase.remainder, Finset.range_zero,
        Finset.sum_empty, sub_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ K ih =>
    have hg : ∀ v : ℝ, HasDerivAt (fun v => (-1) ^ (K + 1) * ModulusPhase.remainder (K + 1) v)
        ((-1) ^ K * ModulusPhase.remainder K v) v := fun v => by
      convert (ModulusPhase.hasDerivAt_remainder K v).const_mul ((-1 : ℝ) ^ (K + 1)) using 1; ring
    have hh : ∀ v : ℝ, HasDerivAt (fun v => v ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) -
        (-1) ^ (K + 1) * ModulusPhase.remainder (K + 1) v)
            (v ^ K / (Nat.factorial K : ℝ) - (-1) ^ K * ModulusPhase.remainder K v) v :=
      fun v => by
        convert ((hasDerivAt_pow (K + 1) v).div_const (Nat.factorial (K + 1) : ℝ)).sub (hg v)
          using 1
        rw [Nat.factorial_succ]; push_cast; field_simp
    have mono : ∀ {f f' : ℝ → ℝ}, (∀ v, HasDerivAt f (f' v) v) → (∀ v, 0 ≤ v → 0 ≤ f' v) →
        f 0 ≤ f w := by
      intro f f' hf hf'
      have hm : MonotoneOn f (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun v _ => (hf v).continuousAt.continuousWithinAt)
          (fun v _ => (hf v).hasDerivWithinAt) ?_
        intro v hv
        rw [interior_Ici] at hv
        exact hf' v (le_of_lt hv)
      exact hm (Set.self_mem_Ici) hw hw
    constructor
    · have := mono hg (fun v hv => (ih hv).1)
      simpa [ModulusPhase.remainder_zero] using this
    · have := mono hh (fun v hv => sub_nonneg.mpr (ih hv).2)
      simp only [ModulusPhase.remainder_zero, mul_zero, sub_zero, ne_eq,
          Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, zero_pow, zero_div] at this
      linarith

/-- `Γ(m + 1/2) = √π ∏_{j<m} (2j+1) / 2^m`. -/
theorem ModulusPhase.gamma_half (m : ℕ) :
    Real.Gamma (m + 1 / 2) = Real.sqrt π * (∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)) / 2 ^ m := by
  induction m with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = (m + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ, pow_succ]
    field_simp

/-- The moment terms of the expansion of `M²` at `-∞`. -/
theorem ModulusPhase.term_identity (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (π * Real.sqrt π)⁻¹ * (Real.Gamma ((3 * k : ℕ) + 1 / 2) * s ^ (-(((3 * k : ℕ) : ℝ) + 1 / 2)) *
      ((-1) ^ k / (12 ^ k * k !))) =
      s ^ (-1 / 2 : ℝ) / π * airyModulusCoeff k * (-s) ^ (-(3 * k : ℤ)) := by
  have hπ := Real.pi_pos
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
  rw [ModulusPhase.gamma_half, airyModulusCoeff, Real.rpow_neg hs.le, Real.rpow_add hs,
    Real.rpow_natCast, zpow_neg, show (3 * (k : ℤ)) = ((3 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, neg_pow s, show (-1 : ℝ) ^ (3 * k) = (-1) ^ k by
      rw [pow_mul]; norm_num,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hs.le]
  have h1 : (0 : ℝ) < s ^ (1 / 2 : ℝ) := by positivity
  have h3 : (96 : ℝ) ^ k = 2 ^ (3 * k) * 12 ^ k := by rw [pow_mul, ← mul_pow]; norm_num
  rw [h3]
  field_simp
  rw [← pow_mul, pow_mul]
  norm_num
  exact neg_one_pow_eq_or ℝ k

/-- The terms `e^{-st} t^{3k-1/2}` integrate to `Γ(3k+1/2) s^{-(3k+1/2)}`. -/
theorem ModulusPhase.term_integral (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ ((((3 * k : ℕ) : ℝ) + 1 / 2) - 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ ((((3 * k : ℕ) : ℝ) + 1 / 2) - 1) =
      Real.Gamma ((3 * k : ℕ) + 1 / 2) * s ^ (-(((3 * k : ℕ) : ℝ) + 1 / 2)) :=
  ⟨integrableOn_exp_neg_mul_mul_rpow_sub_one (by positivity) hs,
    integral_exp_neg_mul_mul_rpow_sub_one (by positivity) hs⟩

/-- The error of the truncated expansion of `M²` at `-∞` as an integral of the exponential
remainder: for `s > 0`, `M(-s)² - (s^{-1/2}/π) ∑_{k<N} c_k (-s)^{-3k} =
π^{-3/2} ∫₀^∞ e^{-st} t^{-1/2} R_N(t³/12) dt`. -/
theorem ModulusPhase.sq_error_integral {s : ℝ} (hs : 0 < s) (N : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        ModulusPhase.remainder N (t ^ 3 / 12))
      (Ioi 0) ∧
    airyModulus (-s) ^ 2 - s ^ (-1 / 2 : ℝ) / π * airyModulusSum false N (-s) =
      (π * Real.sqrt π)⁻¹ * ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * ModulusPhase.remainder N (t ^ 3 / 12) := by
  set B : ℕ → ℝ → ℝ := fun k t => Real.exp (-s * t) * t ^ ((((3 * k : ℕ) : ℝ) + 1 / 2) - 1) *
    ((-1) ^ k / (12 ^ k * k !))
  have hB : ∀ k, IntegrableOn (B k) (Ioi 0) := fun k =>
      (ModulusPhase.term_integral k hs).1.mul_const _
  have hBi : ∀ k, ∫ t in Ioi (0 : ℝ), B k t =
      Real.Gamma ((3 * k : ℕ) + 1 / 2) * s ^ (-(((3 * k : ℕ) : ℝ) + 1 / 2)) *
        ((-1) ^ k / (12 ^ k * k !)) := fun k => by
    rw [integral_mul_const, (ModulusPhase.term_integral k hs).2]
  have hpt : ∀ t : ℝ, 0 < t → ModulusPhase.kernel (-s) t =
      Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * ModulusPhase.remainder N (t ^ 3 / 12) +
        ∑ k ∈ Finset.range N, B k t := by
    intro t ht
    simp only [ModulusPhase.kernel, ModulusPhase.remainder, B]
    have : ∀ k ∈ Finset.range N, Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
        ((-(t ^ 3 / 12)) ^ k / k !) = Real.exp (-s * t) * t ^ ((((3 * k : ℕ) : ℝ) + 1 / 2) - 1) *
          ((-1) ^ k / (12 ^ k * k !)) := by
      intro k _
      rw [show (((3 * k : ℕ) : ℝ) + 1 / 2) - 1 = ((3 * k : ℕ) : ℝ) + (-(1 / 2)) by ring,
        Real.rpow_add ht, Real.rpow_natCast, neg_pow, div_pow, pow_mul]
      field_simp
    rw [← Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring
  have hA : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
      ModulusPhase.remainder N (t ^ 3 / 12)) (Ioi 0) := by
    refine ((ModulusPhase.integrable_kernel (-s)).sub
        (integrable_finsetSum (Finset.range N) fun k _ => hB k)).congr_fun
      (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hpt t ht]
    ring
  refine ⟨hA, ?_⟩
  rw [ModulusPhase.sq_eq_integral, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add hA (integrable_finsetSum (Finset.range N) fun k _ => hB k),
        integral_finsetSum (Finset.range N) fun k _ => hB k]
  simp only [hBi, airyModulusSum, Bool.false_eq_true, ite_false]
  rw [Finset.mul_sum, div_eq_inv_mul, mul_add, Finset.mul_sum]
  have : ∀ k ∈ Finset.range N, (π * Real.sqrt π)⁻¹ * (Real.Gamma ((3 * k : ℕ) + 1 / 2) *
      s ^ (-(((3 * k : ℕ) : ℝ) + 1 / 2)) * ((-1) ^ k / (12 ^ k * k !))) =
      s ^ (-1 / 2 : ℝ) / π * (airyModulusCoeff k * (-s) ^ (-(3 * k : ℤ))) := by
    intro k _; rw [ModulusPhase.term_identity k hs]; ring
  rw [Finset.sum_congr rfl this]
  ring

/-- Signed first-neglected-term bound for the expansion of `M²` at `-∞` (DLMF §9.8(iv)). -/
theorem ModulusPhase.sq_error_bound {x : ℝ} (hx : x < 0) (N : ℕ) :
    |(airyModulus x ^ 2) - ((-x) ^ (-1 / 2 : ℝ) / π) *
        airyModulusSum false N x| ≤ |((-x) ^ (-1 / 2 : ℝ) / π) * airyModulusCoeff N *
        x ^ (-(3 * N : ℤ))| ∧
      0 ≤ ((airyModulus x ^ 2) - ((-x) ^ (-1 / 2 : ℝ) / π) * airyModulusSum false N x) *
          (((-x) ^ (-1 / 2 : ℝ) / π) * airyModulusCoeff N * x ^ (-(3 * N : ℤ))) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ x = -s := ⟨-x, by linarith, by ring⟩
  rw [neg_neg]
  have hπ := Real.pi_pos
  have hc : 0 < (π * Real.sqrt π)⁻¹ := by positivity
  obtain ⟨hA, hE⟩ := ModulusPhase.sq_error_integral hs N
  rw [hE, ← ModulusPhase.term_identity N hs]
  set J := ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
      ModulusPhase.remainder N (t ^ 3 / 12)
  set G := Real.Gamma ((3 * N : ℕ) + 1 / 2) * s ^ (-(((3 * N : ℕ) : ℝ) + 1 / 2))
  have hJ1 : 0 ≤ (-1) ^ N * J := by
    rw [← integral_const_mul]
    refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have := (ModulusPhase.remainder_bounds N (w := t ^ 3 / 12) (by positivity)).1
    have : 0 ≤ Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith
  have hJ2 : (-1) ^ N * J ≤ G / (12 ^ N * N !) := by
    have hI := (ModulusPhase.term_integral N hs)
    rw [show G / (12 ^ N * N !) = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        t ^ ((((3 * N : ℕ) : ℝ) + 1 / 2) - 1) / (12 ^ N * N !) by
      rw [integral_div, hI.2], ← integral_const_mul]
    refine setIntegral_mono_on (hA.const_mul _) (hI.1.div_const _) measurableSet_Ioi
      fun t (ht : 0 < t) => ?_
    have hb := (ModulusPhase.remainder_bounds N (w := t ^ 3 / 12) (by positivity)).2
    have h0 : 0 ≤ Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) := by positivity
    have e : Real.exp (-s * t) * t ^ ((((3 * N : ℕ) : ℝ) + 1 / 2) - 1) / (12 ^ N * N !) =
        Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * ((t ^ 3 / 12) ^ N / N !) := by
      rw [show (((3 * N : ℕ) : ℝ) + 1 / 2) - 1 = ((3 * N : ℕ) : ℝ) + (-(1 / 2)) by ring,
        Real.rpow_add ht, Real.rpow_natCast, div_pow, pow_mul]
      field_simp
    rw [e]
    calc (-1) ^ N * (Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) * ModulusPhase.remainder N (t ^ 3 / 12))
        = Real.exp (-s * t) * t ^ (-(1 / 2) : ℝ) *
            ((-1) ^ N * ModulusPhase.remainder N (t ^ 3 / 12)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb h0
  have hsq : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hab : |(-1 : ℝ) ^ N| = 1 := by simp
  have hG : 0 ≤ G / (12 ^ N * N !) := hJ1.trans hJ2
  constructor
  · rw [show (π * Real.sqrt π)⁻¹ * J = (-1) ^ N * ((π * Real.sqrt π)⁻¹ * ((-1) ^ N * J)) by
      rw [← mul_assoc ((-1 : ℝ) ^ N), mul_comm ((-1 : ℝ) ^ N), mul_assoc,
          ← mul_assoc ((-1 : ℝ) ^ N),
        ← pow_two, hsq, one_mul],
      show (π * Real.sqrt π)⁻¹ * (G * ((-1) ^ N / (12 ^ N * N !))) =
        (-1) ^ N * ((π * Real.sqrt π)⁻¹ * (G / (12 ^ N * N !))) by ring,
      abs_mul ((-1 : ℝ) ^ N), abs_mul ((-1 : ℝ) ^ N), hab, one_mul, one_mul,
      abs_of_nonneg (mul_nonneg hc.le hJ1), abs_of_nonneg (mul_nonneg hc.le hG)]
    exact mul_le_mul_of_nonneg_left hJ2 hc.le
  · have : (π * Real.sqrt π)⁻¹ * J * ((π * Real.sqrt π)⁻¹ * (G * ((-1) ^ N / (12 ^ N * N !)))) =
        ((π * Real.sqrt π)⁻¹ * ((-1) ^ N * J)) * ((π * Real.sqrt π)⁻¹ * (G / (12 ^ N * N !))) := by
      ring
    rw [this]
    exact mul_nonneg (mul_nonneg hc.le hJ1) (mul_nonneg hc.le hG)

/-- The second Nicholson kernel `e^{xt} e^{-t³/12} t^{3/2}`. -/
@[expose]
noncomputable def ModulusPhase.kernel2 (x t : ℝ) : ℝ :=
  Real.exp (x * t) * (Real.exp (-(t ^ 3 / 12)) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)))

/-- The second Nicholson kernel is integrable on `(0, ∞)`. -/
theorem ModulusPhase.integrable_kernel2 (x : ℝ) : IntegrableOn (ModulusPhase.kernel2 x) (Ioi 0) :=
  ModulusPhase.integrableOn_exp_pow x 2

/-- **Nicholson-type formula for `N²`** on the real line:
`N(x)² = π^{-3/2} (½ ∫₀^∞ e^{xt - t³/12} t^{3/2} dt - x ∫₀^∞ e^{xt - t³/12} t^{-1/2} dt)`. -/
theorem ModulusPhase.derivSq_eq_integral (x : ℝ) :
    airyDerivModulus x ^ 2 = ((∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 x t) / 2 -
      x * ∫ t in Ioi (0 : ℝ), ModulusPhase.kernel x t) / (π * Real.sqrt π) := by
  have h := ModulusPhase.derivModulus_sq_integral x
  rw [airyAiDeriv_ofReal_eq, airyBiDeriv_ofReal_eq, ModulusPhase.pi_cpow] at h
  have hc : ∀ t : ℝ, 0 < t → ((t : ℂ) ^ (-1 / 2 : ℂ)) = ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    intro t ht; rw [ofReal_cpow ht.le]; push_cast; ring_nf
  have hI : (∫ t : ℝ in Ioi 0, exp ((x : ℂ) * t - (t : ℂ) ^ 3 / 12) * (t : ℂ) ^ (-1 / 2 : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), ModulusPhase.kernel x t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [ModulusPhase.kernel]
    rw [hc t ht]; push_cast
    rw [sub_eq_add_neg, Complex.exp_add]; ring
  have hI2 : (∫ t : ℝ in Ioi 0, exp ((x : ℂ) * t - (t : ℂ) ^ 3 / 12) *
      ((t : ℂ) ^ 2 * (t : ℂ) ^ (-1 / 2 : ℂ))) =
          ((∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 x t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [ModulusPhase.kernel2]
    rw [hc t ht]; push_cast
    rw [sub_eq_add_neg, Complex.exp_add]; ring
  rw [hI, hI2] at h
  rw [airyDerivModulus_sq]
  have h' : ((DLMF.Airy.Real.airyAiDeriv x ^ 2 + DLMF.Airy.Real.airyBiDeriv x ^ 2 : ℝ) : ℂ) =
      ((((∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 x t) / 2 - x * ∫ t in Ioi (0 : ℝ),
          ModulusPhase.kernel x t) /
        (π * Real.sqrt π) : ℝ) : ℂ) := by
    push_cast; rw [h]; push_cast; ring
  exact_mod_cast h'

/-- Strict monotonicity of Laplace-type integrals `∫₀^∞ e^{xt} w(t) dt` in `x` for a positive
weight `w`. -/
theorem ModulusPhase.integral_exp_strictMono {w : ℝ → ℝ} (hw : ∀ t, 0 < t → 0 < w t)
    (hint : ∀ a : ℝ, IntegrableOn (fun t => Real.exp (a * t) * w t) (Ioi 0)) {x y : ℝ}
    (hxy : x < y) :
    ∫ t in Ioi (0 : ℝ), Real.exp (x * t) * w t < ∫ t in Ioi (0 : ℝ), Real.exp (y * t) * w t := by
  rw [← sub_pos, ← integral_sub (hint y) (hint x)]
  refine ModulusPhase.integral_pos ((hint y).sub (hint x)) fun t ht => ?_
  have h1 : Real.exp (x * t) < Real.exp (y * t) := Real.exp_lt_exp.2 (by nlinarith)
  have := hw t ht
  nlinarith

/-- The moment terms `e^{-st} t^{m-1/2}` integrate to `Γ(m+1/2) s^{-(m+1/2)}`. -/
theorem ModulusPhase.moment_integral (m : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (((m : ℝ) + 1 / 2) - 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (((m : ℝ) + 1 / 2) - 1) =
      Real.Gamma (m + 1 / 2) * s ^ (-((m : ℝ) + 1 / 2)) :=
  ⟨integrableOn_exp_neg_mul_mul_rpow_sub_one (by positivity) hs,
    integral_exp_neg_mul_mul_rpow_sub_one (by positivity) hs⟩

/-- The moment terms of the expansion of `N²` at `-∞` coming from `∫ e^{-st} t^{3/2} e^{-t³/12}`. -/
theorem ModulusPhase.deriv_term_identity (j : ℕ) {s : ℝ} (hs : 0 < s) :
    (π * Real.sqrt π)⁻¹ / 2 * (Real.Gamma ((3 * j + 2 : ℕ) + 1 / 2) *
      s ^ (-(((3 * j + 2 : ℕ) : ℝ) + 1 / 2)) * ((-1) ^ j / (12 ^ j * j !))) =
      s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
        (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1)) := by
  have hπ := Real.pi_pos
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
  have hP : ∏ i ∈ Finset.range (3 * (j + 1)), (2 * (i : ℝ) + 1) =
      (∏ i ∈ Finset.range (3 * j + 2), (2 * (i : ℝ) + 1)) * (6 * j + 5) := by
    rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring, Finset.prod_range_succ]; push_cast; ring
  rw [airyDerivModulusCoeff, airyModulusCoeff, hP, ModulusPhase.gamma_half (3 * j + 2)]
  generalize ∏ i ∈ Finset.range (3 * j + 2), (2 * (i : ℝ) + 1) = P
  rw [Real.rpow_neg hs.le, Real.rpow_add hs, Real.rpow_natCast, zpow_neg,
    show (3 * ((j + 1 : ℕ) : ℤ)) = ((3 * j + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    neg_pow s, show (-1 : ℝ) ^ (3 * j + 3) = -(-1) ^ j by
      rw [show 3 * j + 3 = 3 * (j + 1) by ring, pow_mul]; norm_num; ring,
    show s ^ (3 * j + 3) = s ^ (3 * j + 2) * s by ring, Nat.factorial_succ]
  have h3 : (96 : ℝ) ^ (j + 1) = 2 ^ (3 * j + 2) * 12 ^ j * 24 := by
    rw [pow_succ, pow_add, pow_mul, show (96 : ℝ) = 2 ^ 3 * 12 by norm_num, mul_pow]; ring
  rw [h3]
  push_cast
  have h65 : (1 - 6 * ((j : ℝ) + 1)) ≠ 0 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have h1 : (0 : ℝ) < s ^ (1 / 2 : ℝ) := by positivity
  have hsq : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by rw [← Real.rpow_add hs]; norm_num
  have hpj : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  have e1 : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by rw [sq, hsq]
  have e2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e1, e2]
  ring

/-- The truncation error of `π^{-3/2}/2 ∫₀^∞ e^{-st} t^{3/2} e^{-t³/12} dt` at `s → +∞`. -/
theorem ModulusPhase.kernel2_error {s : ℝ} (hs : 0 < s) (N : ℕ) :
    |(π * Real.sqrt π)⁻¹ / 2 * (∫ t in Ioi (0 : ℝ), ModulusPhase.kernel2 (-s) t) -
      ∑ j ∈ Finset.range N, s ^ (1 / 2 : ℝ) / π * (-s) ^ (-(3 * (j + 1 : ℕ) : ℤ)) *
        (airyDerivModulusCoeff (j + 1) - airyModulusCoeff (j + 1))| ≤
      (π * Real.sqrt π)⁻¹ / 2 * (Real.Gamma ((3 * N + 2 : ℕ) + 1 / 2) *
        s ^ (-(((3 * N + 2 : ℕ) : ℝ) + 1 / 2)) / (12 ^ N * N !)) := by
  have hπ := Real.pi_pos
  have hc : 0 < (π * Real.sqrt π)⁻¹ / 2 := by positivity
  set B : ℕ → ℝ → ℝ := fun j t => Real.exp (-s * t) * t ^ ((((3 * j + 2 : ℕ) : ℝ) + 1 / 2) - 1) *
    ((-1) ^ j / (12 ^ j * j !))
  have hB : ∀ j, IntegrableOn (B j) (Ioi 0) := fun j =>
    (ModulusPhase.moment_integral (3 * j + 2) hs).1.mul_const _
  have hBi : ∀ j, ∫ t in Ioi (0 : ℝ), B j t =
      Real.Gamma ((3 * j + 2 : ℕ) + 1 / 2) * s ^ (-(((3 * j + 2 : ℕ) : ℝ) + 1 / 2)) *
        ((-1) ^ j / (12 ^ j * j !)) := fun j => by
    rw [integral_mul_const, (ModulusPhase.moment_integral (3 * j + 2) hs).2]
  have hpw : ∀ t : ℝ, 0 < t → ∀ j : ℕ, t ^ ((((3 * j + 2 : ℕ) : ℝ) + 1 / 2) - 1) =
      t ^ (3 * j) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) := fun t ht j => by
    rw [show (((3 * j + 2 : ℕ) : ℝ) + 1 / 2) - 1 = ((3 * j + 2 : ℕ) : ℝ) + (-(1 / 2)) by ring,
      Real.rpow_add ht, Real.rpow_natCast, pow_add]; ring
  have hpt : ∀ t : ℝ, 0 < t → ModulusPhase.kernel2 (-s) t =
      Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) * ModulusPhase.remainder N (t ^ 3 / 12) +
        ∑ j ∈ Finset.range N, B j t := by
    intro t ht
    simp only [ModulusPhase.kernel2, ModulusPhase.remainder, B]
    have : ∀ j ∈ Finset.range N, Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
        ((-(t ^ 3 / 12)) ^ j / j !) = Real.exp (-s * t) *
          t ^ ((((3 * j + 2 : ℕ) : ℝ) + 1 / 2) - 1) * ((-1) ^ j / (12 ^ j * j !)) := by
      intro j _
      rw [hpw t ht j, neg_pow, div_pow, pow_mul]
      field_simp
    rw [← Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring
  have hg : IntegrableOn
      (fun t : ℝ => Real.exp (-s * t) * t ^ ((((3 * N + 2 : ℕ) : ℝ) + 1 / 2) - 1) /
      (12 ^ N * N !)) (Ioi 0) := (ModulusPhase.moment_integral (3 * N + 2) hs).1.div_const _
  have hA : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) *
      ModulusPhase.remainder N (t ^ 3 / 12)) (Ioi 0) := by
    refine ((ModulusPhase.integrable_kernel2 (-s)).sub
      (integrable_finsetSum (Finset.range N) fun k _ => hB k)).congr_fun
      (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hpt t ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add hA (integrable_finsetSum (Finset.range N) fun k _ => hB k),
    integral_finsetSum (Finset.range N) fun k _ => hB k, mul_add, Finset.mul_sum]
  simp only [hBi, ModulusPhase.deriv_term_identity _ hs, add_sub_cancel_right]
  rw [abs_mul, abs_of_pos hc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [show Real.Gamma ((3 * N + 2 : ℕ) + 1 / 2) * s ^ (-(((3 * N + 2 : ℕ) : ℝ) + 1 / 2)) /
      (12 ^ N * N !) = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        t ^ ((((3 * N + 2 : ℕ) : ℝ) + 1 / 2) - 1) / (12 ^ N * N !) by
    rw [integral_div, (ModulusPhase.moment_integral (3 * N + 2) hs).2]]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hb := ModulusPhase.remainder_bounds N (w := t ^ 3 / 12) (by positivity)
  have h0 : 0 ≤ Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) := by positivity
  have habs : |ModulusPhase.remainder N (t ^ 3 / 12)| ≤ (t ^ 3 / 12) ^ N / N ! := by
    have : |ModulusPhase.remainder N (t ^ 3 / 12)| = (-1) ^ N *
        ModulusPhase.remainder N (t ^ 3 / 12) := by
      rw [← abs_of_nonneg hb.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [this]; exact hb.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, hpw t ht N]
  calc Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) * |ModulusPhase.remainder N (t ^ 3 / 12)|
      ≤ Real.exp (-s * t) * (t ^ 2 * t ^ (-(1 / 2) : ℝ)) * ((t ^ 3 / 12) ^ N / N !) :=
        mul_le_mul_of_nonneg_left habs h0
    _ = _ := by rw [div_pow, pow_mul]; field_simp

end Nicholson

end DLMF.Airy

end
