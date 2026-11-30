/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.QSeries.QCalculus
public import Mathlib.NumberTheory.Real.Irrational
public import DLMF.QSeries.Basic.Calculus
public import DLMF.QSeries.Basic.Pochhammer
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Additional q-calculus and Lambert identities

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 10, Theorems
10.2 and 10.4, equations (10.10)–(10.25), and Exercises 10.10 and 10.13.
The constants theorem retains the finite right limit at the origin. The Jackson
limits and termwise identities use Mathlib's slope limit and its theorems on dominated
summation and regrouping absolutely convergent double series.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology Real

namespace DLMF.QSeries

/-- Jackson derivative of a real power on the positive ray.
Duverney (10.11). -/
theorem qDeriv_cpow_real {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) (a : ℝ) :
    qDeriv q (fun z : ℂ => z ^ (a : ℂ)) x =
      (((1 - q ^ a) / (1 - q) * x ^ (a - 1) : ℝ) : ℂ) := by
  simp only [qDeriv, ← ofReal_mul, ← ofReal_cpow hx.le,
    ← ofReal_cpow (mul_nonneg hq0.le hx.le), ← ofReal_sub, ← ofReal_one, ← ofReal_div]
  rw [Real.mul_rpow hq0.le hx.le, Real.rpow_sub hx, Real.rpow_one]
  push_cast
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hq₀ : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq1.ne')
  field_simp

/-- The real-parameter Jackson difference quotient tends to a real derivative; complex
analyticity of the extension is unnecessary. Duverney (10.12). -/
theorem tendsto_qDeriv_of_hasDerivAt_real {f : ℂ → ℂ} {x : ℝ} {f' : ℂ}
    (hf : HasDerivAt (fun t : ℝ => f t) f' x) (hx : x ≠ 0) :
    Tendsto (fun q : ℝ => qDeriv q f x) (𝓝[<] 1) (𝓝 f') := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hf
  have hmap : Tendsto (fun q : ℝ => q * x) (𝓝[<] 1) (𝓝[≠] x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun q : ℝ => q * x) := by fun_prop
      simpa only [one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [mem_compl_iff, mem_singleton_iff]
      exact fun he => (ne_of_lt (mem_Iio.mp hq)) (mul_right_cancel₀ hx (he.trans (one_mul x).symm))
  refine (hs.comp hmap).congr' ?_
  filter_upwards [] with q
  simp only [Function.comp_apply, slope_def_module, qDeriv, Complex.real_smul, ofReal_inv,
    ofReal_sub, ofReal_mul]
  rw [show (q : ℂ) * x - x = -((1 - q) * x) by ring,
    show f ((q : ℂ) * x) - f x = -(f x - f ((q : ℂ) * x)) by ring]
  simp only [div_eq_mul_inv, inv_neg]
  ring

/-- A logarithmically periodic sine has zero Jackson derivative on the positive ray.
Duverney's counterexample following Theorem 10.2. -/
theorem qDeriv_sin_log_eq_zero {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qDeriv q (fun z : ℂ => (Real.sin (2 * Real.pi * Real.log z.re / Real.log q) : ℂ)) x =
      0 := by
  have hlog : Real.log q ≠ 0 := ne_of_lt (Real.log_neg hq0 hq1)
  have harg : 2 * Real.pi * Real.log (q * x) / Real.log q =
      2 * Real.pi * Real.log x / Real.log q + 2 * Real.pi := by
    rw [Real.log_mul hq0.ne' hx.ne']
    field_simp
    ring
  simp only [qDeriv, ofReal_re, ← ofReal_mul, harg, Real.sin_add_two_pi, sub_self, zero_div]

/-- The logarithmically periodic zero-Jackson-derivative example is nonconstant.
Its value at one is zero, while this theorem supplies a positive point with nonzero value.
Duverney following Theorem 10.2. -/
theorem exists_pos_sin_log_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ x : ℝ, 0 < x ∧ Real.sin (2 * Real.pi * Real.log x / Real.log q) ≠ 0 := by
  have hlog : Real.log q ≠ 0 := ne_of_lt (Real.log_neg hq0 hq1)
  refine ⟨Real.exp (Real.log q / 4), Real.exp_pos _, ?_⟩
  rw [Real.log_exp, show 2 * Real.pi * (Real.log q / 4) / Real.log q = Real.pi / 2 by
    field_simp; ring, Real.sin_pi_div_two]
  norm_num

/-- A positive geometric grid approaches the origin from the right. -/
private theorem tendsto_geometricGrid_nhdsWithin_zero {q x : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    Tendsto (fun n : ℕ => x * q ^ n) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).const_mul x
  · exact Eventually.of_forall fun n => mul_pos hx (pow_pos hq₀ n)

/-- A finite right limit bounds the function on some positive interval from the origin. -/
private theorem exists_norm_le_of_tendsto_right_zero {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 L)) :
    ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ‖f (t : ℂ)‖ ≤ ‖L‖ + 1 := by
  have h := Metric.tendsto_nhds.mp hf 1 zero_lt_one
  obtain ⟨r, hr, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨r, hr, fun t ht => ?_⟩
  have hdist : ‖f (t : ℂ) - L‖ < 1 := by
    rw [← dist_eq_norm]
    exact hbound ht
  calc ‖f (t : ℂ)‖ = ‖(f (t : ℂ) - L) + L‖ := by rw [sub_add_cancel]
    _ ≤ ‖f (t : ℂ) - L‖ + ‖L‖ := norm_add_le _ _
    _ ≤ ‖L‖ + 1 := by linarith

/-- Multiplication by a positive base less than one preserves each positive interval from zero. -/
private theorem geometricGrid_mem_Ioo {q x r : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ Ioo 0 r) (n : ℕ) : x * q ^ n ∈ Ioo 0 r := by
  obtain ⟨hx₀, hxr⟩ := hx
  exact ⟨mul_pos hx₀ (pow_pos hq₀ n),
    (mul_le_of_le_one_right hx₀.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hxr⟩

/-- Constants are characterized by their zero Jackson derivative if a finite right limit
exists. Duverney Theorem 10.2. -/
theorem qDeriv_eq_zero_iff_eq_limit {q upper : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hupper : 0 < upper) {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 L)) :
    (∀ x ∈ Ioo (0 : ℝ) upper, qDeriv q f x = 0) ↔
      ∀ x ∈ Ioo (0 : ℝ) upper, f x = L := by
  have hq₀' : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq1.ne')
  constructor
  · intro h x hx
    have hstep (y : ℝ) (hy : y ∈ Ioo 0 upper) : f y = f (q * y : ℝ) := by
      have hy₀ : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioo.mp hy).1.ne'
      have hz := h y hy
      unfold qDeriv at hz
      rw [div_eq_zero_iff, or_iff_left (mul_ne_zero hq₀' hy₀)] at hz
      simpa only [ofReal_mul] using sub_eq_zero.mp hz
    have hgrid (n : ℕ) : f (x * q ^ n : ℝ) = f x := by
      induction n with
      | zero => simp
      | succ n ih =>
        have he : x * q ^ (n + 1) = q * (x * q ^ n) := by rw [pow_succ]; ring
        rw [he, ← hstep _ (geometricGrid_mem_Ioo hq0 hq1 hx n), ih]
    refine tendsto_nhds_unique ?_ (hf.comp
      (tendsto_geometricGrid_nhdsWithin_zero hq0 hq1 (mem_Ioo.mp hx).1))
    exact tendsto_const_nhds.congr (fun n => (hgrid n).symm)
  · intro h x hx
    have hqx : q * x ∈ Ioo 0 upper :=
      ⟨mul_pos hq0 hx.1, (mul_lt_mul_of_pos_left hx.2 hq0).trans_le
        (mul_le_of_le_one_left hupper.le hq1.le)⟩
    simp only [qDeriv, ← ofReal_mul, h x hx, h _ hqx, sub_self, zero_div]

/-- Finite right limits suffice for absolute convergence of the Jackson series.
Duverney Theorem 10.4. -/
theorem summable_jackson_of_tendsto {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 L)) :
    Summable (fun k : ℕ => f (x * q ^ k) * (q : ℂ) ^ k) := by
  obtain ⟨r, hr, hbound⟩ := exists_norm_le_of_tendsto_right_zero hf
  have hs := (summable_geometric_of_lt_one hq0.le hq1).mul_left (‖L‖ + 1)
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [(tendsto_geometricGrid_nhdsWithin_zero hq0 hq1 hx).eventually
    ((nhdsGT_basis 0).mem_of_mem hr)] with k hk
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hq0.le]
  exact mul_le_mul_of_nonneg_right (by simpa only [ofReal_mul, ofReal_pow] using hbound _ hk)
    (pow_nonneg hq0.le _)

/-- The Jackson primitive tends to zero at its lower endpoint.
Duverney Theorem 10.4. -/
theorem tendsto_jacksonIntegral_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : ℂ → ℂ} {L : ℂ} (hf : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun x : ℝ => jacksonIntegral q x f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hr, hbound⟩ := exists_norm_le_of_tendsto_right_zero hf
  have hT (k : ℕ) : Tendsto (fun x : ℝ => x * q ^ k) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun x : ℝ => x * q ^ k) := by fun_prop
      simpa only [zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos (mem_Ioi.mp hx) (pow_pos hq0 k)
  have hsum := tendsto_tsum_of_dominated_convergence
    (f := fun (x : ℝ) (k : ℕ) => f (x * q ^ k : ℝ) * (q : ℂ) ^ k)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (‖L‖ + 1))
    (fun k => (hf.comp (hT k)).mul_const ((q : ℂ) ^ k)) (by
      filter_upwards [(nhdsGT_basis 0).mem_of_mem hr] with x hx k
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_right
        (hbound _ (geometricGrid_mem_Ioo hq0 hq1 hx k)) (pow_nonneg hq0.le k))
  have hscale : Tendsto (fun x : ℝ => (x : ℂ) * (1 - (q : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x : ℂ) * (1 - (q : ℂ))) := by fun_prop
    simpa only [ofReal_zero, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [jacksonIntegral, ofReal_mul, ofReal_pow, zero_mul] using hscale.mul hsum

/-- Uniqueness of the Jackson primitive with zero right limit.
Duverney Theorem 10.4. -/
theorem eq_jacksonIntegral_of_qDeriv_eq {q upper : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hupper : 0 < upper) {f F : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 L))
    (hF : Tendsto (fun t : ℝ => F t) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ x ∈ Ioo (0 : ℝ) upper, qDeriv q F x = f x) :
    ∀ x ∈ Ioo (0 : ℝ) upper, F x = jacksonIntegral q x f := by
  let G (z : ℂ) := F z - jacksonIntegral q z f
  have hq₁' : (q : ℂ) ≠ 1 := by exact_mod_cast hq1.ne
  have hG : Tendsto (fun x : ℝ => G x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [G, sub_self] using hF.sub (tendsto_jacksonIntegral_zero hq0 hq1 hf)
  have hzero (x : ℝ) (hx : x ∈ Ioo 0 upper) : qDeriv q G x = 0 := by
    have hpos := (mem_Ioo.mp hx).1
    have hJ := qDeriv_jacksonIntegral hq₁' (ofReal_ne_zero.mpr hpos.ne')
      (summable_jackson_of_tendsto hq0 hq1 hpos hf)
    have he : qDeriv q G x = qDeriv q F x - qDeriv q (fun z => jacksonIntegral q z f) x := by
      simp only [G, qDeriv]
      rw [← sub_div]
      congr 1
      ring
    rw [he, hd x hx, hJ, sub_self]
  intro x hx
  exact sub_eq_zero.mp ((qDeriv_eq_zero_iff_eq_limit hq0 hq1 hupper hG).mp hzero x hx)

/-- Termwise Jackson differentiation of a convergent power series away from zero.
Duverney (10.21). -/
theorem hasSum_qDeriv_powerSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k : ℕ => a k * z ^ k) (f z))
    {z : ℂ} (hz : ‖z‖ < R) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ => a (k + 1) * (1 - (q : ℂ) ^ (k + 1)) /
      (1 - q) * z ^ k) (qDeriv q f z) := by
  have hqz : ‖(q : ℂ) * z‖ < R := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hq0.le]
    exact (mul_lt_mul_of_pos_left hz hq0).trans_le (mul_le_of_le_one_left hR.le hq1.le)
  have h := ((hf z hz).sub (hf ((q : ℂ) * z) hqz)).div_const ((1 - (q : ℂ)) * z)
  have he := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, pow_zero, mul_one, sub_self, zero_div, sub_zero] at he
  have hq₁ : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq1.ne')
  refine he.congr_fun fun k => ?_
  simp only [mul_pow, pow_succ z]
  field_simp [hq₁, hz0]

/-- Termwise Jackson integration of a convergent power series.
Duverney (10.22). -/
theorem hasSum_jacksonIntegral_powerSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k : ℕ => a k * z ^ k) (f z))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ => a k * (1 - q) * z ^ (k + 1) /
      (1 - (q : ℂ) ^ (k + 1))) (jacksonIntegral q z f) := by
  let F : ℕ × ℕ → ℂ := fun jn => a jn.1 * (z * (q : ℂ) ^ jn.2) ^ jn.1 * (q : ℂ) ^ jn.2
  have hq : ‖(q : ℂ)‖ = q := by simp only [norm_real, Real.norm_of_nonneg hq0.le]
  have H : Summable F := by
    refine (((hf z hz).summable.norm).mul_of_nonneg
      (summable_geometric_of_lt_one hq0.le hq1)
      (fun _ => norm_nonneg _) (fun n => pow_nonneg hq0.le n)).of_norm_bounded ?_
    rintro ⟨j, n⟩
    have hn := pow_le_one₀ hq0.le hq1.le (n := n)
    simp only [F, norm_mul, norm_pow, hq]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) hn
  have hj (j : ℕ) :
      HasSum (fun n => F (j, n)) (a j * z ^ j * (1 - (q : ℂ) ^ (j + 1))⁻¹) := by
    have hn : ‖(q : ℂ) ^ (j + 1)‖ < 1 := by
      rw [norm_pow, hq]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    refine ((hasSum_geometric_of_norm_lt_one hn).mul_left (a j * z ^ j)).congr_fun fun n => ?_
    simp only [F, mul_pow, ← pow_mul, one_mul, pow_add, Nat.mul_comm j n]
    ring
  have hn (n : ℕ) : HasSum (fun j => F (j, n)) (f (z * (q : ℂ) ^ n) * (q : ℂ) ^ n) := by
    have hzn : ‖z * (q : ℂ) ^ n‖ < R := by
      rw [norm_mul, norm_pow, hq]
      exact (mul_lt_mul_of_pos_right hz (pow_pos hq0 n)).trans_le
        (mul_le_of_le_one_right hR.le (pow_le_one₀ hq0.le hq1.le))
    exact (hf _ hzn).mul_right _
  have hswap : HasSum (fun nj : ℕ × ℕ => F nj.swap) (∑' jn, F jn) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr H.hasSum
  have hJ := hswap.prod_fiberwise hn
  have hasSum := (H.hasSum.prod_fiberwise hj).mul_left (z * (1 - (q : ℂ)))
  rw [← hJ.tsum_eq] at hasSum
  refine hasSum.congr_fun fun j => ?_
  simp only [pow_succ, div_eq_mul_inv]
  ring

/-- The Jackson differential equation for the unscaled little q-exponential, throughout
its product-continuation domain away from the origin.
Duverney (10.27). -/
theorem qDeriv_inv_qPochhammerInf {q z : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ n : ℕ, 1 - z * q ^ n ≠ 0) :
    (1 - q) * qDeriv q (fun w => (qPochhammerInf w q)⁻¹) z =
      (qPochhammerInf z q)⁻¹ := by
  have hq₀ : 1 - q ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hq)
  have hp := qPochhammerInf_ne_zero hq hz
  have he : (qPochhammerInf (q * z) q)⁻¹ = (1 - z) * (qPochhammerInf z q)⁻¹ := by
    have hs : (qPochhammerInf (q * z) q) ≠ 0 := by
      intro hc
      exact hp (by rw [qPochhammerInf_shift hq, mul_comm z q, hc, mul_zero])
    have h₀ : 1 - z ≠ 0 := by simpa using hz 0
    have hshift := qPochhammerInf_shift (a := z) hq
    rw [mul_comm z q] at hshift
    rw [hshift, mul_inv_rev]
    field_simp [h₀, hs]
  rw [qDeriv, he]
  field_simp [hq₀, hz0]
  ring

/-- The divisor Lambert identity `∑_{k ≥ 1} q^k / (1 - q^k)² = ∑_{k ≥ 1} k q^k / (1 - q^k)` for
`|q| < 1` (Duverney, Exercise 10.10). Both sides equal `∑_{n ≥ 1} σ₁(n) qⁿ`; the proof
regroups the absolutely convergent double series `∑_{c, d ≥ 1} c q^{cd}` with Mathlib's
`tsum_prod_pow_eq_tsum_sigma` and `tsum_pow_div_one_sub_eq_tsum_sigma`. -/
theorem tsum_pow_div_one_sub_pow_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2) =
      ∑' k : ℕ, (k + 1) * q ^ (k + 1) / (1 - q ^ (k + 1)) := by
  have hR := tsum_pow_div_one_sub_eq_tsum_sigma hq 1
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℂ) ^ 1 * q ^ n / (1 - q ^ n))] at hR
  have hL := tsum_prod_pow_eq_tsum_sigma 1 hq
  rw [tsum_pnat_eq_tsum_succ (f := fun d : ℕ => ∑' c : ℕ+, (c : ℂ) ^ 1 * q ^ (d * c))] at hL
  push_cast at hR hL
  simp only [pow_one] at hR hL
  rw [hR, ← hL]
  refine tsum_congr fun d => ?_
  have hd : ‖q ^ (d + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero d)
  rw [← tsum_coe_mul_geometric_of_norm_lt_one hd,
    ← tsum_zero_pnat_eq_tsum_nat (f := fun n : ℕ => (n : ℂ) * (q ^ (d + 1)) ^ n)]
  · simp [pow_mul]
  · exact (hasSum_coe_mul_geometric_of_norm_lt_one hd).summable

namespace Real

/-- The Erdős–Borwein constant, defined by its absolutely convergent dyadic Lambert series.
Duverney Exercise 10.13. -/
@[expose]
def erdosBorweinConstant : ℝ := ∑' n : ℕ, ((2 : ℝ) ^ (n + 1) - 1)⁻¹

/-- Defining series of the Erdős–Borwein constant. Duverney Exercise 10.13. -/
theorem erdosBorweinConstant_def :
    erdosBorweinConstant = ∑' n : ℕ, ((2 : ℝ) ^ (n + 1) - 1)⁻¹ := rfl

/-- Absolute convergence of the Erdős–Borwein series.
Duverney Exercise 10.13. -/
theorem summable_erdosBorweinConstant :
    Summable (fun n : ℕ => ((2 : ℝ) ^ (n + 1) - 1)⁻¹) := by
  have hs : Summable (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) := by
    simpa only [← inv_pow] using
      (summable_geometric_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
        (show (2 : ℝ)⁻¹ < 1 by norm_num))
  refine Summable.of_nonneg_of_le (fun n => inv_nonneg.mpr (sub_nonneg.mpr
    (one_le_pow₀ (by norm_num)))) (fun n => ?_) hs
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hle : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; linarith
  exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hle) (by positivity)).2 hle

/-- The quadratically convergent Erdős–Borwein series.
Duverney Exercise 10.13. -/
theorem hasSum_erdosBorweinConstant_accelerated :
    HasSum (fun n : ℕ => ((2 : ℝ) ^ (n + 1) + 1) /
      ((2 : ℝ) ^ ((n + 1) ^ 2) * ((2 : ℝ) ^ (n + 1) - 1)))
      erdosBorweinConstant := by
  sorry

/-- Irrationality of the Erdős–Borwein constant.
Duverney Exercise 10.13. -/
theorem irrational_erdosBorweinConstant : Irrational erdosBorweinConstant := by
  sorry

end Real
end DLMF.QSeries
