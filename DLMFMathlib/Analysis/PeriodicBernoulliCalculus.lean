/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import DLMFMathlib.Analysis.EulerMaclaurin
public import DLMFMathlib.Analysis.Integral.BoundedPowerKernel
import Mathlib.Topology.Algebra.Order.Floor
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
-/

public noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology Real Nat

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
