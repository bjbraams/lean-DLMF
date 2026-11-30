/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMFMathlib.Analysis.Integral.PrincipalValue
import DLMFMathlib.Analysis.Integral.PrincipalValueExcision
import DLMFMathlib.Analysis.Integral.ImproperDerivatives
import DLMFMathlib.Analysis.Integral.PrincipalValueLogarithm
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.Addition
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
public import DLMF.EllipticIntegrals.SymmetricPrincipalValueTools

/-!
# Principal values and the change of parameter of `R_J` (DLMF §19.16(i), §19.21(iii))

For real `p < 0` DLMF defines `R_J(x, y, z, p)` as the Cauchy principal value of
`(3/2) ∫₀^∞ dt/(s(t)(t + p))` about `t = -p`. The integrability of the integrand minus its
singular part, the limits of the excised integrals and the complete case (19.21.15) live in
`DLMF.EllipticIntegrals.SymmetricPrincipalValueTools`. For the general change of parameter
(19.21.12–19.21.13), a rational square-root substitution gives a quadratic tail integral when
the parameters are positive. Negative parameters are handled by subtracting their logarithmic
comparison kernels and integrating one smooth logarithmic primitive. The results include
principal values at one or two poles and a zero node.

## Main results

* `symmetricEllipticRJ_change_parameter_of_pos`,
  `symmetricEllipticRJ_change_parameter_of_neg_difference`: the general identity
  (19.21.12–19.21.13), assembled here as `symmetricEllipticRJ_change_parameter'`,
  allowing `p = x` or `q = x`; `SymmetricConnection` gives the DLMF corollary.

-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- Integrability of the `R_F` and `R_J` kernels with at most one zero real node. -/
lemma integrableOn_carlsonRootProduct_inv_of_nonneg {x y z : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y = 0 → z ≠ 0) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t => (carlsonRootProduct x y z t)⁻¹) (Ioi 0) ∧
      IntegrableOn (fun t => (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹) (Ioi 0) := by
  have hx' := ofReal_mem_slitPlane.mpr hx
  have hp' := ofReal_mem_slitPlane.mpr hp
  by_cases hy0 : y = 0
  · have hz' := ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hz (Ne.symm (hyz hy0)))
    subst y
    have hF := integrableOn_symmetricEllipticRF_integrand (Or.inr rfl) hx' hz'
    have hJ := integrableOn_symmetricEllipticRJ_integrand (Or.inr rfl) hx' hz' hp'
    constructor
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hF
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hJ
  have hy' := ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hy (Ne.symm hy0))
  by_cases hz0 : z = 0
  · subst z
    have hF := integrableOn_symmetricEllipticRF_integrand (Or.inr rfl) hx' hy'
    have hJ := integrableOn_symmetricEllipticRJ_integrand (Or.inr rfl) hx' hy' hp'
    constructor
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hF
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hJ
  have hz' := ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hz (Ne.symm hz0))
  exact ⟨integrableOn_symmetricEllipticRF_integrand (Or.inl hx') hy' hz',
    integrableOn_symmetricEllipticRJ_integrand (Or.inl hx') hy' hz' hp'⟩

/-- Subtraction of a negative-parameter pole with at most one zero real node. -/
lemma symmetricEllipticRJ_of_neg_eq_integral_sub_of_nonneg {x y z p : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y = 0 → z ≠ 0) (hp : p < 0) :
    IntegrableOn (fun t : ℝ => (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ -
      (Icc (-p / 2) (3 * -p / 2)).indicator
        (fun t => (carlsonRootProduct x y z (-p))⁻¹ / ((t : ℂ) + p)) t) (Ioi 0) ∧
      symmetricEllipticRJ x y z p = (3 / 2) * ∫ t in Ioi (0 : ℝ),
        (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ -
          (Icc (-p / 2) (3 * -p / 2)).indicator
            (fun t => (carlsonRootProduct x y z (-p))⁻¹ / ((t : ℂ) + p)) t := by
  have hs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
      IntegrableOn (fun t : ℝ => (carlsonRootProduct a b c t * ((t : ℂ) + p))⁻¹ -
        (Icc (-p / 2) (3 * -p / 2)).indicator
          (fun t => (carlsonRootProduct a b c (-p))⁻¹ / ((t : ℂ) + p)) t) (Ioi 0) ∧
        symmetricEllipticRJ a b c p = (3 / 2) * ∫ t in Ioi (0 : ℝ),
          (carlsonRootProduct a b c t * ((t : ℂ) + p))⁻¹ -
            (Icc (-p / 2) (3 * -p / 2)).indicator
              (fun t => (carlsonRootProduct a b c (-p))⁻¹ / ((t : ℂ) + p)) t := by
    have ha' : (a : ℂ) ∈ slitPlane ∨ (a : ℂ) = 0 := by
      rcases ha.eq_or_lt with ha | ha
      · right; exact_mod_cast ha.symm
      · exact Or.inl (ofReal_mem_slitPlane.mpr ha)
    have hb' := ofReal_mem_slitPlane.mpr hb
    have hc' := ofReal_mem_slitPlane.mpr hc
    constructor
    · simpa only [ofReal_neg, sub_neg_eq_add] using
        integrableOn_carlsonRootProduct_mul_sub_inv_sub_indicator ha' hb' hc' (neg_pos.mpr hp)
    · exact symmetricEllipticRJ_of_neg_eq_integral_sub ha' hb' hc' hp
  by_cases hy0 : y = 0
  · have hz' := lt_of_le_of_ne hz (Ne.symm (hyz hy0))
    subst y
    obtain ⟨hI, hV⟩ := hs 0 x z le_rfl hx hz'
    rw [symmetricEllipticRJ_comm_left] at hV
    constructor
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hI
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hV
  have hy' := lt_of_le_of_ne hy (Ne.symm hy0)
  by_cases hz0 : z = 0
  · subst z
    obtain ⟨hI, hV⟩ := hs 0 x y le_rfl hx hy'
    rw [symmetricEllipticRJ_comm_left, symmetricEllipticRJ_comm_right] at hV
    constructor
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hI
    · simpa only [carlsonRootProduct, ofReal_zero, mul_comm, mul_left_comm, mul_assoc] using hV
  exact hs x y z hx.le hy' (lt_of_le_of_ne hz (Ne.symm hz0))

namespace SymmetricParameterChange

/-- The parameter contribution after subtracting a logarithmic comparison kernel. -/
@[expose]
def regularizedParameterKernel (x y z A p t : ℝ) : ℂ :=
  -((p - x : ℝ) : ℂ) * (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ -
    (A : ℂ)⁻¹ * (((t : ℂ) + p)⁻¹ - ((t : ℂ) + 1)⁻¹)

/-- The regularized parameter contribution is integrable and its integral is explicit. -/
lemma integrableOn_regularizedParameterKernel_and_integral {x y z A p : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y = 0 → z ≠ 0) (hp : p ≠ 0)
    (hres : p < 0 → -((p - x : ℝ) : ℂ) * (carlsonRootProduct x y z (-p))⁻¹ = (A : ℂ)⁻¹) :
    IntegrableOn (regularizedParameterKernel x y z A p) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), regularizedParameterKernel x y z A p t =
        -(2 / 3) * ((p - x : ℝ) : ℂ) * symmetricEllipticRJ x y z p +
          (A : ℂ)⁻¹ * (Real.log |p| : ℂ) := by
  rcases lt_or_gt_of_ne hp with hp | hp
  · let J : ℝ → ℂ := fun t => (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ -
      (Icc (-p / 2) (3 * -p / 2)).indicator
        (fun t => (carlsonRootProduct x y z (-p))⁻¹ / ((t : ℂ) + p)) t
    let K : ℝ → ℂ := fun t => ((t : ℂ) + p)⁻¹ - ((t : ℂ) + 1)⁻¹ -
      (Icc (-p / 2) (3 * -p / 2)).indicator (fun t : ℝ => ((t : ℂ) + p)⁻¹) t
    obtain ⟨hiJ, hV⟩ := symmetricEllipticRJ_of_neg_eq_integral_sub_of_nonneg hx hy hz hyz hp
    change IntegrableOn J (Ioi 0) at hiJ
    change symmetricEllipticRJ x y z p = (3 / 2) * ∫ t in Ioi (0 : ℝ), J t at hV
    have hiK : IntegrableOn K (Ioi 0) := by
      simpa only [ofReal_neg, sub_neg_eq_add] using
        integrableOn_complex_inv_sub_inv_add_sub_indicator (neg_pos.mpr hp)
    have hK : ∫ t in Ioi (0 : ℝ), K t = (-Real.log (-p) : ℝ) := by
      simpa only [ofReal_neg, sub_neg_eq_add] using
        integral_complex_inv_sub_inv_add_sub_indicator (neg_pos.mpr hp)
    have heq : regularizedParameterKernel x y z A p =
        fun t => -((p - x : ℝ) : ℂ) * J t - (A : ℂ)⁻¹ * K t := by
      funext t
      have hr := hres hp
      simp only [regularizedParameterKernel, J, K, div_eq_mul_inv, mul_neg]
      by_cases ht : t ∈ Icc (-p * (2 : ℝ)⁻¹) (-(3 * p) * (2 : ℝ)⁻¹)
      · simp only [indicator_of_mem ht]
        linear_combination (((t : ℂ) + p)⁻¹) * hr
      · simp only [indicator_of_notMem ht, sub_zero]
    have hi := (hiJ.const_mul (-((p - x : ℝ) : ℂ))).sub (hiK.const_mul (A : ℂ)⁻¹)
    refine ⟨by rw [heq]; exact hi, ?_⟩
    rw [heq, integral_sub (hiJ.const_mul _) (hiK.const_mul _), integral_const_mul,
      integral_const_mul, hK, abs_of_neg hp]
    push_cast
    linear_combination (2 / 3 : ℂ) * ((p : ℂ) - x) * hV
  · have hiJ := (integrableOn_carlsonRootProduct_inv_of_nonneg hx hy hz hyz hp).2
    have hiB := integrableOn_complex_inv_add_sub_inv_add hp
    have hi := (hiJ.const_mul (-((p - x : ℝ) : ℂ))).sub (hiB.const_mul (A : ℂ)⁻¹)
    refine ⟨hi, ?_⟩
    have hI := integral_sub (hiJ.const_mul (-((p - x : ℝ) : ℂ)))
      (hiB.const_mul (A : ℂ)⁻¹)
    change (∫ t in Ioi (0 : ℝ), -((p - x : ℝ) : ℂ) *
      (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ -
        (A : ℂ)⁻¹ * (((t : ℂ) + p)⁻¹ - ((t : ℂ) + 1)⁻¹)) = _
    rw [hI, integral_const_mul, integral_const_mul, integral_complex_inv_add_sub_inv_add hp,
      abs_of_pos hp]
    simp only [symmetricEllipticRJ,
      not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hp), ↓reduceIte]
    push_cast
    ring

end SymmetricParameterChange

namespace SymmetricParameterChange

/-- A smooth primitive after all parameter poles have been subtracted. -/
@[expose]
def logarithmicPrimitive (x y z A t : ℝ) : ℝ :=
  (2 * Real.log (t + 1) - Real.log (t + x) -
    2 * Real.log (substitution x y z t + A)) / A

/-- The derivative of the smooth logarithmic primitive. -/
lemma hasDerivAt_logarithmicPrimitive {x y z A t : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hA : 0 < A) (ht : 0 < t) :
    HasDerivAt (logarithmicPrimitive x y z A)
      ((2 / (t + 1) - 1 / (t + x) -
        2 * (((2 * t + y + z) * (t + x) - (t + y) * (t + z)) /
          (2 * substitution x y z t * (t + x) ^ 2)) /
            (substitution x y z t + A)) / A) t := by
  have hu := substitution_pos hx hy hz ht
  have H := (((((hasDerivAt_id t).add_const 1).log
    (show id t + 1 ≠ 0 by simp only [id_eq]; positivity)).const_mul 2).sub
      (((hasDerivAt_id t).add_const x).log
        (show id t + x ≠ 0 by simp only [id_eq]; positivity))).sub
      ((((hasDerivAt_substitution hx hy hz ht).add_const A).log (by positivity)).const_mul 2)
  have H' := H.div_const A
  convert H' using 1
  · funext s; rfl
  · simp only [id_eq]
    ring

/-- The smooth logarithmic primitive vanishes at infinity. -/
lemma tendsto_logarithmicPrimitive {x y z A : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hA : 0 < A) :
    Tendsto (logarithmicPrimitive x y z A) atTop (𝓝 0) := by
  let u := substitution x y z
  have hu := tendsto_substitution_atTop hx hy hz
  have hsmall : Tendsto (fun t => A / u t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hu
  have harg := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
  simp only [add_zero] at harg
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  simp only [Real.log_one] at hlog
  have H := (((Real.tendsto_log_add_sub_log_add_atTop 1 y).add
    (Real.tendsto_log_add_sub_log_add_atTop 1 z)).sub (hlog.const_mul 2)).div_const A
  simp only [zero_add, mul_zero, sub_zero, zero_div, Function.comp_def] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht1 : 0 < t + 1 := by positivity
  have htx : 0 < t + x := by positivity
  have hty : 0 < t + y := by positivity
  have htz : 0 < t + z := by positivity
  have hut : 0 < u t := substitution_pos hx hy hz ht
  have hsq := substitution_sq hx hy hz ht.le
  change (u t) ^ 2 = (t + y) * (t + z) / (t + x) at hsq
  have hLogSq : 2 * Real.log (u t) =
      Real.log (t + y) + Real.log (t + z) - Real.log (t + x) := by
    have hlogpow := Real.log_pow (u t) 2
    norm_num only [Nat.cast_ofNat] at hlogpow
    rw [← hlogpow, hsq, Real.log_div (by positivity) htx.ne',
      Real.log_mul hty.ne' htz.ne']
  have hLogAdd : Real.log (u t + A) = Real.log (u t) + Real.log (1 + A / u t) := by
    rw [← Real.log_mul hut.ne' (by positivity : (1 + A / u t : ℝ) ≠ 0)]
    congr 1
    field_simp
  change _ = logarithmicPrimitive x y z A t
  dsimp only [logarithmicPrimitive]
  change _ = (2 * Real.log (t + 1) - Real.log (t + x) - 2 * Real.log (u t + A)) / A
  rw [hLogAdd]
  congr 1
  linear_combination hLogSq

/-- The smooth logarithmic primitive is continuous at the endpoint of the integration ray.
No separate assumptions `0 ≤ y`; `0 ≤ z` are required. -/
lemma continuousAt_logarithmicPrimitive_zero' {x y z A : ℝ} (hx : 0 < x)
     (hA : 0 < A) : ContinuousAt (logarithmicPrimitive x y z A) 0 := by
  have hu : ContinuousAt (substitution x y z) 0 := by
    change ContinuousAt (fun t : ℝ => Real.sqrt ((t + y) * (t + z) / (t + x))) 0
    fun_prop (disch := positivity)
  have hu0 : 0 ≤ substitution x y z 0 := Real.sqrt_nonneg _
  change ContinuousAt (fun t : ℝ => (2 * Real.log (t + 1) - Real.log (t + x) -
    2 * Real.log (substitution x y z t + A)) / A) 0
  fun_prop (disch := positivity)

-- `_hy` and `_hz` are hypotheses of the source statement; the proof does not use them.
/-- The smooth logarithmic primitive is continuous at the endpoint of the integration ray. -/
lemma continuousAt_logarithmicPrimitive_zero {x y z A : ℝ} (hx : 0 < x) (_hy : 0 ≤ y)
    (_hz : 0 ≤ z) (hA : 0 < A) : ContinuousAt (logarithmicPrimitive x y z A) 0 := by
  exact continuousAt_logarithmicPrimitive_zero' (x := x) (y := y) (z := z) (A := A) (hx := hx) (hA
    := hA)

end SymmetricParameterChange

namespace SymmetricParameterChange

/-- The smooth primitive differentiates to the sum of the regularized parameter kernels. -/
lemma logarithmicPrimitive_derivative_eq {x y z A p q t : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hA : 0 < A) (ht : 0 < t) (htp : t + p ≠ 0) (htq : t + q ≠ 0)
    (hpq : (p - x) * (q - x) = (y - x) * (z - x))
    (hAsq : A ^ 2 = -(p * q / x - y * z / x)) :
    (((2 / (t + 1) - 1 / (t + x) -
        2 * (((2 * t + y + z) * (t + x) - (t + y) * (t + z)) /
          (2 * substitution x y z t * (t + x) ^ 2)) /
            (substitution x y z t + A)) / A : ℝ) : ℂ) =
      (carlsonRootProduct x y z t)⁻¹ + regularizedParameterKernel x y z A p t +
        regularizedParameterKernel x y z A q t := by
  let u := substitution x y z t
  let d := ((2 * t + y + z) * (t + x) - (t + y) * (t + z)) / (2 * u * (t + x) ^ 2)
  have hu : 0 < u := substitution_pos hx hy hz ht
  have htx : t + x ≠ 0 := by positivity
  have hden : u ^ 2 - A ^ 2 = (t + p) * (t + q) / (t + x) := by
    rw [hAsq]
    simpa only [u, sub_neg_eq_add, add_sub_assoc] using
      substitution_sq_add htx hx.ne' (substitution_sq hx hy hz ht.le) hpq
  have hdenne : u ^ 2 - A ^ 2 ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero htp htq) htx
  have hF : (1 - (p - x) / (t + p) - (q - x) / (t + q)) / ((t + x) * u) =
      2 * d / (u ^ 2 - A ^ 2) := by
    rw [hden]
    dsimp [d]
    field_simp [hu.ne']
    linear_combination -hpq
  have hsum : 1 / (t + p) + 1 / (t + q) - 1 / (t + x) =
      2 * u * d / (u ^ 2 - A ^ 2) := by
    rw [hden]
    dsimp [d]
    field_simp [hu.ne']
    linear_combination -hpq
  have hsumpq : 1 / (t + p) + 1 / (t + q) =
      1 / (t + x) + 2 * u * d / (u ^ 2 - A ^ 2) := by linear_combination hsum
  have halg : (2 / (t + 1) - 1 / (t + x) - 2 * d / (u + A)) / A =
      (1 - (p - x) / (t + p) - (q - x) / (t + q)) / ((t + x) * u) -
        A⁻¹ * (1 / (t + p) + 1 / (t + q) - 2 / (t + 1)) := by
    rw [hF, hsumpq]
    field_simp [hdenne, hA.ne', show u + A ≠ 0 by positivity]
    ring
  have hc := congrArg (fun r : ℝ => (r : ℂ)) halg
  push_cast at hc
  simp only [regularizedParameterKernel, carlsonRootProduct_eq hx hy hz ht]
  convert hc using 1 <;> simp only [d, u, div_eq_mul_inv, mul_inv, ofReal_add, ofReal_mul,
    ofReal_pow, ofReal_ofNat, ofReal_sub, ofReal_inv, ofReal_one]; ring

end SymmetricParameterChange

/-- The change of parameter of `R_J` for positive real variables and parameters. -/
theorem symmetricEllipticRJ_change_parameter_of_pos {x y z p q : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y = 0 → z ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (hpq : (p - x) * (q - x) = (y - x) * (z - x)) :
    ((p - x : ℝ) : ℂ) * symmetricEllipticRJ x y z p + ((q - x : ℝ) : ℂ) *
      symmetricEllipticRJ x y z q =
        3 * symmetricEllipticRF x y z -
          3 * symmetricEllipticRC (y * z / x : ℝ) (p * q / x : ℝ) := by
  let C : ℝ := p * q / x - y * z / x
  let u := SymmetricParameterChange.substitution x y z
  let G : ℝ → ℂ := fun v => ∫ s in Ioi v, ((s ^ 2 + C : ℝ) : ℂ)⁻¹
  let F : ℝ → ℂ := fun t => (carlsonRootProduct x y z t)⁻¹ -
    ((p - x : ℝ) : ℂ) * (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ -
    ((q - x : ℝ) : ℂ) * (carlsonRootProduct x y z t * ((t : ℂ) + q))⁻¹
  have hG : ∀ v : ℝ, 0 < v → 0 < v ^ 2 + C →
      HasDerivAt G (-((v ^ 2 + C : ℝ) : ℂ)⁻¹) v := by
    intro v hv hden
    have hb : Real.sqrt (max 0 (-C)) < v := by
      calc
        Real.sqrt (max 0 (-C)) < Real.sqrt (v ^ 2) :=
          Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt (by positivity) (by linarith))
        _ = v := Real.sqrt_sq hv.le
    obtain ⟨a, hba, hav⟩ := exists_between hb
    have ha : 0 < a := (Real.sqrt_nonneg _).trans_lt hba
    have haC : 0 < a ^ 2 + C := by
      have hb2 := Real.sq_sqrt (le_max_left 0 (-C))
      have haa := pow_lt_pow_left₀ hba (Real.sqrt_nonneg _) two_ne_zero
      linarith [le_max_right 0 (-C)]
    have hi : IntegrableOn (fun s : ℝ => ((s ^ 2 + C : ℝ) : ℂ)⁻¹) (Ioi a) := by
      have H := (symmetricEllipticRC_eq_integral_quadratic_tail (sq_nonneg a) haC).1
      simpa only [Real.sqrt_sq ha.le, show ∀ s : ℝ, s ^ 2 + (a ^ 2 + C) - a ^ 2 =
        s ^ 2 + C by intro s; ring] using H
    exact hi.hasDerivAt_integral_Ioi
      (ContinuousAt.inv₀ (by fun_prop) (ofReal_ne_zero.mpr hden.ne')) hav
  have hu (t : ℝ) (ht : 0 < t) : 0 < u t :=
    SymmetricParameterChange.substitution_pos hx hy hz ht
  have hunonneg (t : ℝ) : 0 ≤ u t := Real.sqrt_nonneg _
  have hden (t : ℝ) (ht : 0 ≤ t) : (u t) ^ 2 + C = (t + p) * (t + q) / (t + x) := by
    simpa only [u, C, add_sub_assoc] using
      SymmetricParameterChange.substitution_sq_add (by positivity) hx.ne'
        (SymmetricParameterChange.substitution_sq hx hy hz ht) hpq
  have hdenpos (t : ℝ) (ht : 0 ≤ t) : 0 < (u t) ^ 2 + C := by
    rw [hden t ht]
    positivity
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => G (u t)) (-(1 / 2 : ℂ) * F t) t := by
    have hd : HasDerivAt u
        (((2 * t + y + z) * (t + x) - (t + y) * (t + z)) /
          (2 * u t * (t + x) ^ 2)) t := by
      simpa only [u] using
        SymmetricParameterChange.hasDerivAt_substitution hx hy hz ht
    have H := (hG (u t) (hu t ht) (hdenpos t ht.le)).scomp t hd
    have htx : (t + x : ℝ) ≠ 0 := by positivity
    have htp : (t + p : ℝ) ≠ 0 := by positivity
    have htq : (t + q : ℝ) ≠ 0 := by positivity
    have halg : -((u t) ^ 2 + C)⁻¹ *
        (((2 * t + y + z) * (t + x) - (t + y) * (t + z)) /
          (2 * u t * (t + x) ^ 2)) =
        -(1 / 2 : ℝ) * ((1 - (p - x) / (t + p) - (q - x) / (t + q)) /
          ((t + x) * u t)) := by
      rw [hden t ht.le]
      field_simp [(hu t ht).ne']
      linear_combination -hpq
    refine H.congr_deriv ?_
    dsimp only [F]
    rw [SymmetricParameterChange.carlsonRootProduct_eq hx hy hz ht]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) halg
    push_cast at hc
    simp only [Complex.real_smul]
    convert hc using 1 <;> simp only [div_eq_mul_inv, mul_inv, ofReal_add, ofReal_mul,
      ofReal_pow, ofReal_ofNat, ofReal_sub, ofReal_inv] <;> ring
  have hps := ofReal_mem_slitPlane.mpr hp
  have hqs := ofReal_mem_slitPlane.mpr hq
  obtain ⟨hiF, hiP⟩ := integrableOn_carlsonRootProduct_inv_of_nonneg hx hy hz hyz hp
  have hiQ := (integrableOn_carlsonRootProduct_inv_of_nonneg hx hy hz hyz hq).2
  have hi : IntegrableOn F (Ioi 0) :=
    (hiF.sub (hiP.const_mul ((p - x : ℝ) : ℂ))).sub (hiQ.const_mul ((q - x : ℝ) : ℂ))
  have hucont : ContinuousAt u 0 := by
    change ContinuousAt (fun t : ℝ => Real.sqrt ((t + y) * (t + z) / (t + x))) 0
    fun_prop (disch := positivity)
  have hcont : ContinuousWithinAt (fun t => G (u t)) (Ici 0) 0 := by
    by_cases hu0 : u 0 = 0
    · have hC : 0 < C := by
        simpa only [hu0, zero_pow two_ne_zero, zero_add] using hdenpos 0 le_rfl
      have hiG : IntegrableOn (fun s : ℝ => ((s ^ 2 + C : ℝ) : ℂ)⁻¹) (Ioi 0) := by
        simpa only [Real.sqrt_zero, sub_zero, add_zero] using
          (symmetricEllipticRC_eq_integral_quadratic_tail (x := 0) le_rfl hC).1
      have hm : StronglyMeasurable (fun s : ℝ => ((s ^ 2 + C : ℝ) : ℂ)⁻¹) :=
        (by fun_prop : Measurable fun s : ℝ => ((s ^ 2 + C : ℝ) : ℂ)⁻¹).stronglyMeasurable
      have hcg := hiG.continuousWithinAt_integral_Ioi le_rfl hm.stronglyMeasurableAtFilter
        (show ContinuousAt (fun s : ℝ => ((s ^ 2 + C : ℝ) : ℂ)⁻¹) 0 by
          apply ContinuousAt.inv₀ (by fun_prop)
          simpa only [zero_pow two_ne_zero, zero_add] using ofReal_ne_zero.mpr hC.ne')
      change ContinuousWithinAt G (Ici 0) 0 at hcg
      have hcg' : ContinuousWithinAt G (Ici 0) (u 0) := by simpa only [hu0] using hcg
      exact hcg'.comp hucont.continuousWithinAt (fun t ht => hunonneg t)
    · exact ((hG (u 0) (lt_of_le_of_ne (hunonneg 0) (Ne.symm hu0))
        (hdenpos 0 le_rfl)).continuousAt.comp hucont).continuousWithinAt
  have hlim : Tendsto (fun t => G (u t)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (SymmetricParameterChange.tendsto_substitution_atTop hx hy hz)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hderiv t ht) (hi.const_mul (-(1 / 2 : ℂ))) hlim
  have hu0 : u 0 = Real.sqrt (y * z / x) := by simp [u, SymmetricParameterChange.substitution]
  have hRC := (symmetricEllipticRC_eq_integral_quadratic_tail
    (by positivity : 0 ≤ y * z / x) (by positivity : 0 < p * q / x)).2
  have hG0 : G (u 0) = symmetricEllipticRC (y * z / x : ℝ) (p * q / x : ℝ) := by
    rw [hu0, hRC]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp [G, C]
    congr 2
    ring
  rw [integral_const_mul, zero_sub, hG0] at hI
  have hInt : ∫ t in Ioi (0 : ℝ), F t =
      2 * symmetricEllipticRF x y z - (2 / 3) * ((p - x : ℝ) : ℂ) * symmetricEllipticRJ x y z p -
        (2 / 3) * ((q - x : ℝ) : ℂ) * symmetricEllipticRJ x y z q := by
    rw [show (∫ t in Ioi (0 : ℝ), F t) =
      (∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t)⁻¹) -
        ((p - x : ℝ) : ℂ) * (∫ t in Ioi (0 : ℝ),
          (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹) -
        ((q - x : ℝ) : ℂ) * (∫ t in Ioi (0 : ℝ),
          (carlsonRootProduct x y z t * ((t : ℂ) + q))⁻¹) by
      dsimp [F]
      have h1 := integral_sub (hiF.sub (hiP.const_mul ((p - x : ℝ) : ℂ)))
        (hiQ.const_mul ((q - x : ℝ) : ℂ))
      have h2 := integral_sub hiF (hiP.const_mul ((p - x : ℝ) : ℂ))
      simp only [Pi.sub_apply] at h1 h2
      rw [h1, h2, integral_const_mul, integral_const_mul]]
    simp only [symmetricEllipticRF, symmetricEllipticRJ,
      not_isNegReal_of_mem_slitPlane hps, not_isNegReal_of_mem_slitPlane hqs, ↓reduceIte]
    ring
  rw [hInt] at hI
  linear_combination 3 * hI

/-- The change of parameter of `R_J` when the quadratic difference is negative. -/
theorem symmetricEllipticRJ_change_parameter_of_neg_difference {x y z p q : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y = 0 → z ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : (p - x) * (q - x) = (y - x) * (z - x))
    (hC : p * q / x - y * z / x < 0) :
    ((p - x : ℝ) : ℂ) * symmetricEllipticRJ x y z p + ((q - x : ℝ) : ℂ) *
      symmetricEllipticRJ x y z q =
        3 * symmetricEllipticRF x y z -
          3 * symmetricEllipticRC (y * z / x : ℝ) (p * q / x : ℝ) := by
  let C := p * q / x - y * z / x
  let A := Real.sqrt (-C)
  have hA : 0 < A := Real.sqrt_pos.mpr (neg_pos.mpr hC)
  have hAsq : A ^ 2 = -(p * q / x - y * z / x) := Real.sq_sqrt (by linarith)
  have hres (r s : ℝ) (hr : r < 0) (hrs : r * s = p * q)
      (hrel : (r - x) * (s - x) = (y - x) * (z - x)) :
      -((r - x : ℝ) : ℂ) * (carlsonRootProduct x y z (-r))⁻¹ = (A : ℂ)⁻¹ := by
    have hroot := (SymmetricParameterChange.carlsonRootProduct_at_neg_parameter
      hx hy hz hr hrel).2
    rw [hrs] at hroot
    change carlsonRootProduct x y z (-r) = (((x - r) * A : ℝ) : ℂ) at hroot
    rw [hroot]
    have hxr : (x : ℂ) - r ≠ 0 := by
      exact_mod_cast (show x - r ≠ 0 by linarith)
    push_cast
    rw [show -((r : ℂ) - x) = (x : ℂ) - r by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hxr, one_mul]
  obtain ⟨hiP, hIP⟩ :=
    SymmetricParameterChange.integrableOn_regularizedParameterKernel_and_integral
      hx hy hz hyz hp (fun hr => hres p q hr rfl hpq)
  obtain ⟨hiQ, hIQ⟩ :=
    SymmetricParameterChange.integrableOn_regularizedParameterKernel_and_integral
      hx hy hz hyz hq (fun hr => hres q p hr (mul_comm _ _)
        (by rw [mul_comm]; exact hpq))
  have hiF := (integrableOn_carlsonRootProduct_inv_of_nonneg hx hy hz hyz
    (p := 1) zero_lt_one).1
  let R : ℝ → ℂ := fun t => (carlsonRootProduct x y z t)⁻¹ +
    SymmetricParameterChange.regularizedParameterKernel x y z A p t +
      SymmetricParameterChange.regularizedParameterKernel x y z A q t
  let H := SymmetricParameterChange.logarithmicPrimitive x y z A
  let D : ℝ → ℂ := fun t => ((deriv H t : ℝ) : ℂ)
  have hiR : IntegrableOn R (Ioi 0) := (hiF.add hiP).add hiQ
  have heq : D =ᵐ[volume.restrict (Ioi (0 : ℝ))] R := by
    have hpAE : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ≠ -p := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using
        (measure_singleton (-p) : volume.restrict (Ioi (0 : ℝ)) {-p} = 0)
    have hqAE : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ≠ -q := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using
        (measure_singleton (-q) : volume.restrict (Ioi (0 : ℝ)) {-q} = 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hpAE, hqAE] with t ht htp htq
    dsimp only [D, H]
    rw [(SymmetricParameterChange.hasDerivAt_logarithmicPrimitive hx hy hz hA ht).deriv]
    exact SymmetricParameterChange.logarithmicPrimitive_derivative_eq hx hy hz hA ht
      (by intro h; exact htp (by linarith)) (by intro h; exact htq (by linarith)) hpq hAsq
  have hiD : IntegrableOn D (Ioi 0) := hiR.congr_fun_ae heq.symm
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => (H t : ℂ)) (D t) t := by
    have hh := SymmetricParameterChange.hasDerivAt_logarithmicPrimitive hx hy hz hA ht
    exact hh.differentiableAt.hasDerivAt.ofReal_comp
  have hc0 : ContinuousAt H 0 :=
    SymmetricParameterChange.continuousAt_logarithmicPrimitive_zero hx hy hz hA
  have hc : ContinuousWithinAt (fun t => (H t : ℂ)) (Ici 0) 0 :=
    (Complex.continuous_ofReal.continuousAt.comp hc0).continuousWithinAt
  have hlim : Tendsto (fun t => (H t : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (SymmetricParameterChange.tendsto_logarithmicPrimitive hx hy hz hA)
    simpa only [Function.comp_def, ofReal_zero] using h
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun t ht => hd t ht) hiD hlim
  rw [integral_congr_ae heq, zero_sub] at hFTC
  have hIR : ∫ t in Ioi (0 : ℝ), R t =
      2 * symmetricEllipticRF x y z - (2 / 3) * ((p - x : ℝ) : ℂ) * symmetricEllipticRJ x y z p -
        (2 / 3) * ((q - x : ℝ) : ℂ) * symmetricEllipticRJ x y z q +
          (A : ℂ)⁻¹ * ((Real.log |p| : ℂ) + Real.log |q|) := by
    have h1 : (∫ t in Ioi (0 : ℝ), R t) =
        (∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t)⁻¹ +
          SymmetricParameterChange.regularizedParameterKernel x y z A p t) +
        ∫ t in Ioi (0 : ℝ), SymmetricParameterChange.regularizedParameterKernel x y z A q t := by
      simpa only [Pi.add_apply] using integral_add (hiF.add hiP) hiQ
    have h2 : (∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t)⁻¹ +
        SymmetricParameterChange.regularizedParameterKernel x y z A p t) =
        (∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t)⁻¹) +
          ∫ t in Ioi (0 : ℝ), SymmetricParameterChange.regularizedParameterKernel x y z A p t := by
      simpa only [Pi.add_apply] using integral_add hiF hiP
    rw [h1, h2, hIP, hIQ]
    simp only [symmetricEllipticRF]
    ring
  rw [hIR] at hFTC
  have hη : p * q / x ≠ 0 := div_ne_zero (mul_ne_zero hp hq) hx.ne'
  have hlog : Real.log |p * q / x| = Real.log |p| + Real.log |q| - Real.log x := by
    rw [abs_div, abs_mul, abs_of_pos hx,
      Real.log_div (mul_ne_zero (abs_pos.mpr hp).ne' (abs_pos.mpr hq).ne') hx.ne',
      Real.log_mul (abs_pos.mpr hp).ne' (abs_pos.mpr hq).ne']
  have hRC := neg_two_mul_symmetricEllipticRC_eq_log_abs
    (by positivity : 0 ≤ y * z / x) hη (by linarith : p * q / x < y * z / x)
  have hsqrt : Real.sqrt (y * z / x - p * q / x) = A := by
    congr 1
    dsimp [C, A]
    ring
  rw [hsqrt, hlog] at hRC
  have hu0 : SymmetricParameterChange.substitution x y z 0 = Real.sqrt (y * z / x) := by
    simp [SymmetricParameterChange.substitution]
  have hRCeq : (A : ℂ)⁻¹ * ((Real.log |p| : ℂ) + Real.log |q|) + (H 0 : ℂ) =
      -2 * symmetricEllipticRC (y * z / x : ℝ) (p * q / x : ℝ) := by
    rw [hRC]
    dsimp only [H, SymmetricParameterChange.logarithmicPrimitive]
    simp only [zero_add, Real.log_one, mul_zero, zero_sub, hu0]
    push_cast
    field_simp
    ring
  linear_combination -(3 / 2 : ℂ) * hFTC + (3 / 2 : ℂ) * hRCeq

/-- The change of parameter of `R_J`, stronger than DLMF, which assumes `p ≠ x` and `q ≠ x`.
The identity also holds at these exceptional parameters whenever `p,q` are nonzero. -/
@[dlmf 19.21.E12 "stronger than DLMF: allows p = x or q = x",
  dlmf 19.21.E13 "stronger than DLMF: allows p = x or q = x"]
theorem symmetricEllipticRJ_change_parameter' {x y z p q : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hyz : y = 0 → z ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : (p - x) * (q - x) = (y - x) * (z - x)) :
    ((p - x : ℝ) : ℂ) * symmetricEllipticRJ x y z p + ((q - x : ℝ) : ℂ) *
      symmetricEllipticRJ x y z q =
        3 * symmetricEllipticRF x y z -
          3 * symmetricEllipticRC (y * z / x : ℝ) (p * q / x : ℝ) := by
  rcases lt_or_gt_of_ne hp with hpn | hpp
  · exact symmetricEllipticRJ_change_parameter_of_neg_difference hx hy hz hyz hp hq hpq
      (SymmetricParameterChange.carlsonRootProduct_at_neg_parameter hx hy hz hpn hpq).1
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · apply symmetricEllipticRJ_change_parameter_of_neg_difference hx hy hz hyz hp hq hpq
    have hrel : (q - x) * (p - x) = (y - x) * (z - x) := by rw [mul_comm]; exact hpq
    simpa only [mul_comm q p] using
      (SymmetricParameterChange.carlsonRootProduct_at_neg_parameter hx hy hz hqn hrel).1
  · exact symmetricEllipticRJ_change_parameter_of_pos hx hy hz hyz hpp hqp hpq

end DLMF.EllipticIntegrals
