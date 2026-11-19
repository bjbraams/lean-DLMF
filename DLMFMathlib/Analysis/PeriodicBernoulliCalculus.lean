/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import DLMFMathlib.Analysis.EulerMaclaurin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import DLMFMathlib.Analysis.Integral.BoundedPowerKernel
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.SlitPlane
/-!
# Derivatives of periodic Bernoulli functions

The periodic Bernoulli function `periodicBernoulli n` is continuous when `n ≠ 1`.
Its right derivative is always `n * periodicBernoulli (n - 1)`, and this is its
ordinary derivative when `n ≥ 3`. The equality of the Bernoulli polynomial and
its derivative at the unit interval endpoints makes the integer joins smooth.

The right-hand floor stabilization generalizes the argument of
TauCeti's `Int.hasDerivWithinAt_fract_sq_sub_fract` in
`TauCeti.Analysis.Calculus.Deriv.Fract`. The proof uses Mathlib's floor calculus,
Bernoulli polynomial derivatives and endpoint identities directly.

For `p ≥ 2`, `z` in the principal slit plane and `Re q > 1`, the weighted
tail satisfies the integration-by-parts recurrence with denominator exponent
`q + 1` and endpoint value `-B_(p+1)/((p+1) z^q)`. The bounded-kernel integrability
criterion and TauCeti's uniform slit-plane power estimate give integrability and
the vanishing endpoint at infinity. Mathlib supplies the half-line integration
by parts. All complex powers retain the principal branch.
The constant Bernoulli part has an explicit endpoint integral, and two integrations
by parts give a recurrence between consecutive even-index normalized tails.
Mathlib's Bernoulli Fourier series also gives the endpoint absolute-value bound
`|B̃_(2m)(t)| ≤ |B_(2m)|` for every real argument and `m ≥ 1`.
Signed odd Bernoulli polynomials are nonnegative on the first half interval by
inductive concavity. Their derivatives control even-polynomial monotonicity and
the sharp bound for the difference from the endpoint value.
-/

public noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology Real Nat NNReal

/-- Periodic Bernoulli functions other than the sawtooth are continuous. -/
theorem continuous_periodicBernoulli {n : ℕ} (hn : n ≠ 1) : Continuous (periodicBernoulli n) :=
  (continuous_bernoulliFun n).continuousOn.comp_fract''
    (bernoulliFun_endpoints_eq_of_ne_one hn).symm

/-- The periodic Bernoulli derivative from the right, including integer base points. -/
theorem hasDerivWithinAt_periodicBernoulli_Ioi (n : ℕ) (x : ℝ) :
    HasDerivWithinAt (periodicBernoulli n) ((n : ℝ) * periodicBernoulli (n - 1) x) (Ioi x) x := by
  have hp := (hasDerivAt_bernoulliFun n (x - (⌊x⌋ : ℝ))).comp x
    ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ))
  have hp' : HasDerivAt (fun u : ℝ => bernoulliFun n (u - (⌊x⌋ : ℝ)))
      ((n : ℝ) * periodicBernoulli (n - 1) x) x := by
    simpa only [Function.comp_def, id_eq, mul_one, periodicBernoulli, Int.fract] using hp
  refine hp'.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [periodicBernoulli, Int.fract])
  -- Use the right-hand floor stabilization of TauCeti's periodic quadratic proof.
  filter_upwards [Ioo_mem_nhdsGT (Int.lt_floor_add_one x)] with u hu
  have hfl : ⌊u⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr
    ⟨(Int.floor_le x).trans hu.1.le, hu.2⟩
  rw [periodicBernoulli, Int.fract, hfl]

/-- All periodic Bernoulli functions of index at least three have the usual global derivative. -/
theorem hasDerivAt_periodicBernoulli_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (periodicBernoulli n) ((n : ℝ) * periodicBernoulli (n - 1) x) x := by
  by_cases hx : ∃ m : ℤ, x = m
  · rcases hx with ⟨m, rfl⟩
    have he : (m : ℝ) - ((m - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    have hp := (hasDerivAt_bernoulliFun n ((m : ℝ) - ((m - 1 : ℤ) : ℝ))).comp (m : ℝ)
      ((hasDerivAt_id (m : ℝ)).sub_const ((m - 1 : ℤ) : ℝ))
    have hp' : HasDerivAt (fun u : ℝ => bernoulliFun n (u - ((m - 1 : ℤ) : ℝ)))
        ((n : ℝ) * periodicBernoulli (n - 1) (m : ℝ)) (m : ℝ) := by
      simpa only [Function.comp_def, id_eq, mul_one, he, periodicBernoulli,
        Int.fract_intCast, bernoulliFun_endpoints_eq_of_ne_one (by omega : n - 1 ≠ 1)] using hp
    have hl : HasDerivWithinAt (periodicBernoulli n)
        ((n : ℝ) * periodicBernoulli (n - 1) (m : ℝ)) (Iio (m : ℝ)) (m : ℝ) := by
      refine hp'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hm : ((m - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        filter_upwards [Ioo_mem_nhdsLT hm] with u hu
        have hfl : ⌊u⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨hu.1.le, by
          have ha : ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) := by push_cast; ring
          simpa only [ha] using hu.2⟩
        rw [periodicBernoulli, Int.fract, hfl]
      · rw [periodicBernoulli, Int.fract_intCast, he,
          bernoulliFun_endpoints_eq_of_ne_one (by omega : n ≠ 1)]
    have hd := hl.Iic_of_Iio.union (hasDerivWithinAt_periodicBernoulli_Ioi n (m : ℝ)).Ici_of_Ioi
    have hu : Iic (m : ℝ) ∪ Ici (m : ℝ) = univ := by
      ext u
      simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
      exact le_total u m
    rw [hu] at hd
    exact hd.hasDerivAt (by simp)
  · have hxne : x ≠ (⌊x⌋ : ℝ) := fun he => hx ⟨⌊x⌋, he⟩
    have hxl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) hxne.symm
    have hp := (hasDerivAt_bernoulliFun n (x - (⌊x⌋ : ℝ))).comp x
      ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ))
    have hp' : HasDerivAt (fun u : ℝ => bernoulliFun n (u - (⌊x⌋ : ℝ)))
        ((n : ℝ) * periodicBernoulli (n - 1) x) x := by
      simpa only [Function.comp_def, id_eq, mul_one, periodicBernoulli, Int.fract] using hp
    apply hp'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hxl (Int.lt_floor_add_one x)] with u hu
    have hfl : ⌊u⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
    rw [periodicBernoulli, Int.fract, hfl]

/-- Bounded periodic Bernoulli weights are integrable against decaying shifted principal powers. -/
theorem integrableOn_periodicBernoulli_mul_cpow (p : ℕ) {z q : ℂ}
    (hz : z ∈ slitPlane) (hq : 1 < q.re) :
    IntegrableOn (fun t : ℝ => (periodicBernoulli p t : ℂ) * ((t : ℂ) + z) ^ (-q)) (Ioi 0) := by
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le p
  have hm : AEStronglyMeasurable (fun t : ℝ => (periodicBernoulli p t : ℂ))
      (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_periodicBernoulli p)).aestronglyMeasurable
  have hi := MeasureTheory.integrableOn_ofReal_add_cpow_smul_of_bounded
    (f := fun t : ℝ => (periodicBernoulli p t : ℂ)) (s := -q) hz (by simpa using neg_lt_neg hq)
    hm (ae_of_all _ (fun t => by simpa only [Complex.norm_real] using hM t))
  simpa only [smul_eq_mul, mul_comm] using hi

/-- Positive real part of the denominator exponent makes every weighted periodic tail vanish. -/
theorem tendsto_periodicBernoulli_mul_cpow_atTop (p : ℕ) {z q : ℂ}
    (hz : z ∈ slitPlane) (hq : 0 < q.re) :
    Tendsto (fun t : ℝ => (periodicBernoulli p t : ℂ) * ((t : ℂ) + z) ^ (-q))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le p
  have hM0 : 0 ≤ M := (norm_nonneg (periodicBernoulli p 0)).trans (hM 0)
  obtain ⟨U, hU, _, C, _, hb⟩ :=
    TauCeti.exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow hz (-q)
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have htend : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have hdecay := ((tendsto_rpow_neg_atTop hq).comp htend).const_mul (M * C)
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hdecay)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_mul, Complex.norm_real]
  calc
    _ ≤ M * (C * (1 + t) ^ (-q).re) :=
      mul_le_mul (hM t) (hb z hzU t ht) (norm_nonneg _) hM0
    _ = M * C * (1 + t) ^ (-q.re) := by simp only [Complex.neg_re]; ring

/-- The periodic Bernoulli weighted-tail integration by parts recurrence on the principal slit. -/
theorem integral_periodicBernoulli_div_cpow {p : ℕ} (hp : 2 ≤ p) {z q : ℂ}
    (hz : z ∈ slitPlane) (hq : 1 < q.re) :
    (∫ t : ℝ in Ioi 0, (periodicBernoulli p t : ℂ) / ((t : ℂ) + z) ^ q) =
      -(bernoulli (p + 1) : ℂ) / ((p + 1 : ℂ) * z ^ q) +
        q / (p + 1 : ℂ) *
          ∫ t : ℝ in Ioi 0, (periodicBernoulli (p + 1) t : ℂ) / ((t : ℂ) + z) ^ (q + 1) := by
  let u : ℝ → ℂ := fun t => (periodicBernoulli (p + 1) t : ℂ)
  let u' : ℝ → ℂ := fun t => (p + 1 : ℂ) * (periodicBernoulli p t : ℂ)
  let v : ℝ → ℂ := fun t => ((t : ℂ) + z) ^ (-q)
  let v' : ℝ → ℂ := fun t => -q * ((t : ℂ) + z) ^ (-(q + 1))
  have hu (t : ℝ) : HasDerivAt u (u' t) t := by
    simpa only [u, u', Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_cancel, Complex.ofReal_add, Complex.ofReal_one] using
      (hasDerivAt_periodicBernoulli_of_three_le (by omega : 3 ≤ p + 1) t).ofReal_comp
  have hv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v (v' t) t := by
    have hd := (((hasDerivAt_id (t : ℂ)).add_const z).cpow_const (c := -q)
      (TauCeti.ofReal_add_mem_slitPlane hz ht)).comp_ofReal
    have he : -q - 1 = -(q + 1) := by ring
    simpa only [v, v', id_eq, mul_one, he] using hd
  have hq' : 1 < (q + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hI := (integrableOn_periodicBernoulli_mul_cpow p hz hq).const_mul (p + 1 : ℂ)
  have hJ := (integrableOn_periodicBernoulli_mul_cpow (p + 1) hz hq').const_mul (-q)
  have hsum : IntegrableOn (u' * v + u * v') (Ioi 0) := by
    dsimp only [IntegrableOn]
    convert hI.add hJ using 1
    funext t
    dsimp only [u, u', v, v', Pi.add_apply, Pi.mul_apply]
    ring
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ))
      (𝓝 ((bernoulli (p + 1) : ℂ) * z ^ (-q))) := by
    have hc := ((hu 0).continuousAt.mul (hv 0 le_rfl).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [u, v, periodicBernoulli, bernoulliFun_eval_zero] using hc
  have hinfty : Tendsto (u * v) atTop (𝓝 (0 : ℂ)) := by
    simpa only [u, v, Pi.mul_def] using
      tendsto_periodicBernoulli_mul_cpow_atTop (p + 1) hz (zero_lt_one.trans hq)
  have hg := MeasureTheory.integral_Ioi_deriv_mul_eq_sub (u := u) (v := v) (u' := u') (v' := v')
    (fun t _ => hu t) (fun t ht => hv t ht.le) hsum hzero hinfty
  have heq : (fun t => u' t * v t + u t * v' t) =
      (fun t : ℝ => (p + 1 : ℂ) *
        ((periodicBernoulli p t : ℂ) * ((t : ℂ) + z) ^ (-q)) +
        -q * ((periodicBernoulli (p + 1) t : ℂ) * ((t : ℂ) + z) ^ (-(q + 1)))) := by
    funext t
    dsimp only [u, u', v, v']
    ring
  rw [heq, integral_add hI hJ, integral_const_mul, integral_const_mul] at hg
  have hp0 : (p + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have hfinal : (∫ t : ℝ in Ioi 0,
      (periodicBernoulli p t : ℂ) * ((t : ℂ) + z) ^ (-q)) =
      (-(bernoulli (p + 1) : ℂ) * z ^ (-q) + q *
        ∫ t : ℝ in Ioi 0, (periodicBernoulli (p + 1) t : ℂ) *
          ((t : ℂ) + z) ^ (-(q + 1))) / (p + 1 : ℂ) := by
    apply (eq_div_iff hp0).mpr
    linear_combination hg
  calc
    _ = ∫ t : ℝ in Ioi 0, (periodicBernoulli p t : ℂ) * ((t : ℂ) + z) ^ (-q) := by
      simp only [Complex.cpow_neg, div_eq_mul_inv]
    _ = _ := hfinal
    _ = _ := by
      simp only [Complex.cpow_neg, div_eq_mul_inv, mul_inv_rev]
      ring

/-- The weighted-tail recurrence for ordinary natural powers. -/
theorem integral_periodicBernoulli_div_pow {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (∫ t : ℝ in Ioi 0, (periodicBernoulli p t : ℂ) / ((t : ℂ) + z) ^ q) =
      -(bernoulli (p + 1) : ℂ) / ((p + 1 : ℂ) * z ^ q) +
        (q : ℂ) / (p + 1 : ℂ) *
          ∫ t : ℝ in Ioi 0, (periodicBernoulli (p + 1) t : ℂ) / ((t : ℂ) + z) ^ (q + 1) := by
  have hq' : 1 < (q : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < q)
  have hh := integral_periodicBernoulli_div_cpow hp hz hq'
  simpa only [← Nat.cast_add_one, Complex.cpow_natCast] using hh

/-- Separating the constant Bernoulli part of a shifted kernel gives its explicit
endpoint term and the periodic-Bernoulli tail on the principal slit plane. -/
theorem integral_bernoulli_sub_periodicBernoulli_div_pow {p : ℕ} (hp : 2 ≤ p) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (∫ t : ℝ in Ioi 0, ((bernoulli p : ℂ) - periodicBernoulli p t) /
        ((p : ℂ) * ((t : ℂ) + z) ^ p)) =
      (bernoulli p : ℂ) / ((p : ℂ) * (p - 1) * z ^ (p - 1)) -
        (p : ℂ)⁻¹ * ∫ t : ℝ in Ioi 0,
          (periodicBernoulli p t : ℂ) / ((t : ℂ) + z) ^ p := by
  have hpR : 1 < (p : ℂ).re := by
    simp only [natCast_re]
    exact_mod_cast (by omega : 1 < p)
  have hconst : IntegrableOn (fun t : ℝ => 1 / ((t : ℂ) + z) ^ p) (Ioi 0) := by
    have h := integrableOn_ofReal_add_cpow_smul_of_bounded (f := fun _ : ℝ => (1 : ℂ))
      (M := 1) (s := -(p : ℂ)) hz (by simpa only [neg_re] using neg_lt_neg hpR)
      aestronglyMeasurable_const (ae_of_all _ (fun _ => by simp))
    simpa only [smul_eq_mul, mul_one, cpow_neg, cpow_natCast, one_div] using h
  have hper : IntegrableOn (fun t : ℝ => (periodicBernoulli p t : ℂ) /
      ((t : ℂ) + z) ^ p) (Ioi 0) := by
    simpa only [cpow_neg, cpow_natCast, div_eq_mul_inv] using
      integrableOn_periodicBernoulli_mul_cpow p hz hpR
  have he : (fun t : ℝ => ((bernoulli p : ℂ) - periodicBernoulli p t) /
      ((p : ℂ) * ((t : ℂ) + z) ^ p)) =
      fun t : ℝ => (p : ℂ)⁻¹ * ((bernoulli p : ℂ) * (1 / ((t : ℂ) + z) ^ p) -
        (periodicBernoulli p t : ℂ) / ((t : ℂ) + z) ^ p) := by
    funext t
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, integral_const_mul, integral_sub (hconst.const_mul _) hper,
    integral_const_mul, MeasureTheory.integral_Ioi_one_div_ofReal_add_pow hp hz]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Two integrations by parts relate the normalized tails at consecutive even
Bernoulli indices; the intervening odd Bernoulli number vanishes. -/
theorem integral_periodicBernoulli_div_pow_two_mul {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (2 * m : ℂ)⁻¹ * (∫ t : ℝ in Ioi 0,
      (periodicBernoulli (2 * m) t : ℂ) / ((t : ℂ) + z) ^ (2 * m)) =
      -(bernoulli (2 * (m + 1)) : ℂ) /
        ((2 * (m + 1) : ℂ) * (2 * (m + 1) - 1) * z ^ (2 * (m + 1) - 1)) +
      (2 * (m + 1) : ℂ)⁻¹ * (∫ t : ℝ in Ioi 0,
        (periodicBernoulli (2 * (m + 1)) t : ℂ) /
          ((t : ℂ) + z) ^ (2 * (m + 1))) := by
  have h1 := integral_periodicBernoulli_div_pow
    (p := 2 * m) (q := 2 * m) (by omega) (by omega) hz
  have h2 := integral_periodicBernoulli_div_pow
    (p := 2 * m + 1) (q := 2 * m + 1) (by omega) (by omega) hz
  have hodd : bernoulli (2 * m + 1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
  simp only [hodd, Rat.cast_zero, neg_zero, zero_div, zero_add] at h1
  have hi : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  have hi' : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
  rw [hi] at h2
  rw [h1, h2]
  have hpow : z ^ (2 * m + 1) = z ^ (2 * (m + 1) - 1) := by rw [hi']
  rw [hpow]
  push_cast
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmp : (2 * m + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
  have hcalc (a b c d v w : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
      a⁻¹ * (a / b * (-d / (c * v) + b / c * w)) =
        -d / (c * b * v) + c⁻¹ * w := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  convert hcalc (2 * m) (2 * m + 1) (2 * (m + 1))
    (bernoulli (2 * (m + 1))) (z ^ (2 * (m + 1) - 1))
    (∫ t : ℝ in Ioi 0, (periodicBernoulli (2 * (m + 1)) t : ℂ) /
      ((t : ℂ) + z) ^ (2 * (m + 1))) (mul_ne_zero (by norm_num) hm0) hmp using 1 <;> ring

/-- An even Bernoulli polynomial on the unit interval is bounded in absolute value
by its value at the left endpoint. This includes both endpoints. -/
theorem abs_bernoulliFun_two_mul_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * m) x| ≤ |(bernoulli (2 * m) : ℝ)| := by
  have hm0 : m ≠ 0 := by omega
  let K : ℝ := (-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) / 2 / (2 * m)!
  have hK : K ≠ 0 := by
    dsimp only [K]
    exact div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))) (by norm_num))
      (by positivity)
  have hs : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * n * x))
      (K * bernoulliFun (2 * m) x) := hasSum_one_div_nat_pow_mul_cos hm0 hx
  have h0 : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * m))
      (K * (bernoulli (2 * m) : ℝ)) := by
    simpa only [mul_zero, Real.cos_zero, mul_one, Polynomial.eval_zero_map,
      Polynomial.bernoulli_eval_zero, eq_ratCast] using
      hasSum_one_div_nat_pow_mul_cos hm0 (x := 0) ⟨le_rfl, zero_le_one⟩
  have hn : 0 ≤ K * (bernoulli (2 * m) : ℝ) := h0.nonneg (fun n => by positivity)
  have hb := hs.norm_le_of_bounded h0 (fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ (2 * m))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  rw [Real.norm_eq_abs, abs_mul, ← abs_of_nonneg hn, abs_mul] at hb
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr hK)).mp hb

/-- An even periodic Bernoulli function is bounded by the corresponding Bernoulli number. -/
theorem abs_periodicBernoulli_two_mul_le {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |periodicBernoulli (2 * m) t| ≤ |(bernoulli (2 * m) : ℝ)| :=
  abs_bernoulliFun_two_mul_le hm ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Signed odd Bernoulli polynomials are nonnegative on the first half interval. -/
theorem bernoulliFun_odd_mul_negOnePow_nonneg (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ (-1 : ℝ) ^ (n + 1) * bernoulliFun (2 * n + 1) x := by
  induction n generalizing x with
  | zero => simpa [bernoulliFun_one] using hx.2
  | succ n ih =>
    let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ (n + 1 + 1) * bernoulliFun (2 * (n + 1) + 1) t
    have hd (t : ℝ) : HasDerivAt f
        ((-1 : ℝ) ^ (n + 1 + 1) *
          ((2 * (n + 1) + 1 : ℕ) * bernoulliFun (2 * (n + 1)) t)) t := by
      simpa only [Nat.add_sub_cancel] using
        (hasDerivAt_bernoulliFun (2 * (n + 1) + 1) t).const_mul ((-1 : ℝ) ^ (n + 1 + 1))
    have hdd (t : ℝ) : HasDerivAt (deriv f)
        (-((2 * (n + 1) + 1 : ℕ) : ℝ) * (2 * (n + 1) : ℕ) *
          ((-1 : ℝ) ^ (n + 1) * bernoulliFun (2 * n + 1) t)) t := by
      have e : deriv f = fun t => (-1 : ℝ) ^ (n + 1 + 1) *
          ((2 * (n + 1) + 1 : ℕ) * bernoulliFun (2 * (n + 1)) t) :=
        funext fun t => (hd t).deriv
      rw [e]
      convert ((hasDerivAt_bernoulliFun (2 * (n + 1)) t).const_mul
        ((2 * (n + 1) + 1 : ℕ) : ℝ)).const_mul ((-1 : ℝ) ^ (n + 1 + 1)) using 1
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ]
      ring
    have hc : ConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) f := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t _ => (hdd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_one, (hdd t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (ih (interior_subset ht))
    have h0 : f 0 = 0 := by
      simp only [f, bernoulliFun_eval_zero,
        bernoulli_eq_zero_of_odd (show Odd (2 * (n + 1) + 1) from ⟨n + 1, rfl⟩)
          (by omega), Rat.cast_zero, mul_zero]
    have hhalf : f (1 / 2) = 0 := by
      simp only [one_div, f, bernoulliFun_eval_half_eq_zero, mul_zero]
    have h := hc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num)
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num)
      (show 0 ≤ 1 - 2 * x by linarith [hx.2]) (by linarith [hx.1] : 0 ≤ 2 * x)
      (by ring : 1 - 2 * x + 2 * x = 1)
    simpa only [h0, hhalf, smul_eq_mul, mul_zero, add_zero, zero_add,
      show 2 * x * (1 / 2) = x by ring, f] using h

/-- The signed even Bernoulli polynomial increases on the first half interval. -/
theorem monotoneOn_negOnePow_mul_bernoulliFun_even {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (fun x : ℝ => (-1 : ℝ) ^ m * bernoulliFun (2 * m) x)
      (Icc 0 (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    ((continuous_const.mul (continuous_bernoulliFun _)).continuousOn)
    (fun x _ => ((hasDerivAt_bernoulliFun _ x).const_mul _).differentiableAt.differentiableWithinAt)
  intro x hx
  dsimp only [Pi.mul_def]
  rw [deriv_const_mul _ (hasDerivAt_bernoulliFun _ x).differentiableAt,
    (hasDerivAt_bernoulliFun _ x).deriv]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp := bernoulliFun_odd_mul_negOnePow_nonneg n (interior_subset hx)
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  nlinarith [mul_nonneg (Nat.cast_nonneg (2 * (n + 1)) :
    (0 : ℝ) ≤ (2 * (n + 1) : ℕ)) hp]

/-- The sharp difference from an even Bernoulli number is attained at one half. -/
theorem abs_bernoulliFun_two_mul_sub_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |bernoulliFun (2 * n) x - bernoulli (2 * n)| ≤
      (2 - (2 : ℝ) ^ (1 - 2 * (n : ℤ))) * |(bernoulli (2 * n) : ℝ)| := by
  wlog hx : x ≤ 1 / 2 generalizing x
  · have h := this (x := 1 - x) (by linarith) (by linarith) (by linarith)
    rwa [bernoulliFun_eval_one_sub, pow_mul, neg_one_sq, one_pow, one_mul] at h
  have hm := monotoneOn_negOnePow_mul_bernoulliFun_even hn
  have h0 := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num)
    ⟨hx0, hx⟩ hx0
  have hhalf := hm ⟨hx0, hx⟩
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num) hx
  have habs (y : ℝ) : |(-1 : ℝ) ^ n * y| = |y| := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hdiff : |bernoulliFun (2 * n) x - bernoulli (2 * n)| ≤
      |bernoulliFun (2 * n) (1 / 2) - bernoulli (2 * n)| := by
    rw [← habs (bernoulliFun (2 * n) x - bernoulli (2 * n)),
      ← habs (bernoulliFun (2 * n) (1 / 2) - bernoulli (2 * n))]
    simp only [bernoulliFun_eval_zero] at h0
    rw [abs_of_nonneg (by nlinarith :
      0 ≤ (-1 : ℝ) ^ n * (bernoulliFun (2 * n) x - bernoulli (2 * n))),
      abs_of_nonneg (by nlinarith :
      0 ≤ (-1 : ℝ) ^ n * (bernoulliFun (2 * n) (1 / 2) - bernoulli (2 * n)))]
    nlinarith
  have hzp : (2 : ℝ) ^ (1 - 2 * (n : ℤ)) = 2 / 2 ^ (2 * n) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
    norm_cast
  have hq : 2 / (2 : ℝ) ^ (2 * n) ≤ 2 := by
    apply div_le_self (by norm_num)
    exact one_le_pow₀ (by norm_num)
  calc
    _ ≤ |bernoulliFun (2 * n) (1 / 2) - bernoulli (2 * n)| := hdiff
    _ = _ := by
      rw [one_div, bernoulliFun_eval_half, hzp,
        show (2 / (2 : ℝ) ^ (2 * n) - 1) * bernoulli (2 * n) - bernoulli (2 * n) =
          -(2 - 2 / (2 : ℝ) ^ (2 * n)) * bernoulli (2 * n) by ring,
        abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hq)]

/-- The endpoint-minus-periodic even Bernoulli kernel has its alternating sign. -/
theorem negOnePow_mul_bernoulli_sub_periodicBernoulli_nonneg {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) : 0 ≤ (-1 : ℝ) ^ (m + 1) *
      ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) := by
  have hsign {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
      0 ≤ (-1 : ℝ) ^ (m + 1) * ((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) t) := by
    have h := monotoneOn_negOnePow_mul_bernoulliFun_even hm
      (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num) ht ht.1
    simp only [bernoulliFun_eval_zero] at h
    rw [pow_succ]
    nlinarith
  dsimp only [periodicBernoulli]
  by_cases hx : Int.fract x ≤ 1 / 2
  · exact hsign ⟨Int.fract_nonneg x, hx⟩
  · have h := hsign (t := 1 - Int.fract x) ⟨by linarith [Int.fract_lt_one x], by linarith⟩
    rwa [bernoulliFun_eval_one_sub, pow_mul, neg_one_sq, one_pow, one_mul] at h

/-- Periodic Bernoulli functions of degree at least two are globally Lipschitz. -/
theorem exists_lipschitzWith_periodicBernoulli {p : ℕ} (hp : 2 ≤ p) :
    ∃ K : ℝ≥0, LipschitzWith K (periodicBernoulli p) := by
  obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le (p - 1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let K : ℝ≥0 := ⟨(p : ℝ) * M, mul_nonneg (Nat.cast_nonneg p) hM0⟩
  have hbound (a b : ℝ) (hab : a ≤ b) :
      ‖periodicBernoulli p b - periodicBernoulli p a‖ ≤ (K : ℝ) * (b - a) := by
    apply norm_image_sub_le_of_norm_deriv_right_le_segment
      (continuous_periodicBernoulli (by omega)).continuousOn
      (fun x _ => (hasDerivWithinAt_periodicBernoulli_Ioi p x).Ici_of_Ioi)
      (fun x _ => ?_) b ⟨hab, le_rfl⟩
    rw [norm_mul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hM x) (Nat.cast_nonneg p)
  refine ⟨K, (lipschitzWith_iff_norm_sub_le).mpr fun a b => ?_⟩
  rcases le_total b a with h | h
  · rw [Real.norm_of_nonneg (sub_nonneg.mpr h)]
    exact hbound b a h
  · rw [norm_sub_rev (periodicBernoulli p a), norm_sub_rev a,
      Real.norm_of_nonneg (sub_nonneg.mpr h)]
    exact hbound a b h

/-- Smooth periodic Bernoulli primitives are continuously differentiable. -/
theorem contDiff_one_periodicBernoulli {p : ℕ} (hp : 3 ≤ p) :
    ContDiff ℝ 1 (periodicBernoulli p) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_periodicBernoulli_of_three_le hp x).differentiableAt, ?_⟩
  have he : deriv (periodicBernoulli p) = fun x => (p : ℝ) * periodicBernoulli (p - 1) x :=
    funext fun x => (hasDerivAt_periodicBernoulli_of_three_le hp x).deriv
  rw [he]
  exact continuous_const.mul (continuous_periodicBernoulli (by omega))

/-- Integration by parts against a periodic Bernoulli primitive on integer endpoints. -/
theorem integral_periodicBernoulli_mul_eq_sub (a b : ℤ) {p : ℕ}
    (hp : 1 ≤ p) {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli p x * g x =
      (bernoulli (p + 1) : ℝ) / (p + 1) * (g b - g a) -
        (p + 1 : ℝ)⁻¹ * ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli (p + 1) x * deriv g x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_periodicBernoulli (by omega : 2 ≤ p + 1)
  have hc : AbsolutelyContinuousOnInterval (periodicBernoulli (p + 1)) a b :=
    hK.lipschitzOnWith.absolutelyContinuousOnInterval
  have h := hc.integral_mul_deriv_eq_deriv_mul hg
  have hd : (∫ x in (a : ℝ)..(b : ℝ), deriv (periodicBernoulli (p + 1)) x * g x) =
      ∫ x in (a : ℝ)..(b : ℝ), (p + 1 : ℝ) * periodicBernoulli p x * g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hc.ae_differentiableAt] with x hx hxab
    have hr := (hasDerivWithinAt_periodicBernoulli_Ioi (p + 1) x).derivWithin
      (uniqueDiffWithinAt_Ioi x)
    have he := (hx (uIoc_subset_uIcc hxab)).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi x)
    have heq := he.symm.trans hr
    rw [heq]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hend (k : ℤ) : periodicBernoulli (p + 1) k = bernoulli (p + 1) := by
    simp [periodicBernoulli, bernoulliFun_eval_zero]
  rw [hd, hend a, hend b] at h
  have heq : (∫ x in (a : ℝ)..(b : ℝ), (p + 1 : ℝ) * periodicBernoulli p x * g x) =
      (p + 1 : ℝ) * ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli p x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [heq] at h
  have hp0 : (p + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination h
