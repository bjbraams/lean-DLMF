/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ExpIntegrals.Basic.Functions
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.IncrementSeries
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.Regularized
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.ExpIntegrals.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DLMF.IncompleteGamma.SineCosine.GeneralizedIntegrals

/-!
# Generalized sine and cosine integrals through incomplete Gamma

The generalized sine and cosine integrals `si(a,z)`, `ci(a,z)`, `Si(a,z)`, `Ci(a,z)` of
DLMF §8.21, defined on the logarithmic plane and on the principal branch, with their
incomplete Gamma representations, integrals, complementary relations, special values and
series (DLMF 8.21.1–8.21.15). The definitions, DLMF 8.21.1, 8.21.3, 8.21.4 and the analytic
dependence on the parameter live in `DLMF.IncompleteGamma.SineCosine.GeneralizedIntegrals`.

## Main definitions

* `gammaSinHalfPiContinued`, `gammaCosHalfPiContinued`: `Γ(a) sin(πa/2)` and `Γ(a) cos(πa/2)`
  with their removable singularities filled by limits.

## Main results

* `genLowerTrig_gamma`: the incomplete Gamma representation DLMF 8.21.2.
* `genCosIntTail_horizontal_integral`: DLMF 8.21.5.
* `genSinInt_segment_integral`, `genCosInt_segment_integral`: DLMF 8.21.6 and 8.21.7.
* `genSinInt_complement`, `genCosInt_complement`: DLMF 8.21.8 and 8.21.9.
* `genTrig_order_zero`, `genSinInt_order_zero`: the order-zero cases DLMF 8.21.10 and 8.21.11.
* `genSinInt_value_at_infinity`, `genCosInt_value_at_infinity`: DLMF 8.21.12 and 8.21.13.
* `genSinInt_hasSum`, `genCosInt_hasSum`: the power series DLMF 8.21.14 and 8.21.15.

## Implementation notes

Ordinary limits at infinity in DLMF 8.21.12 and 8.21.13 need `Re a < 1`; other values are
interpreted by continuation in the parameter.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent


/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (z+t)^(a-1)*cos (z+t))
0 (genCosIntTail a z)`. -/
@[dlmf 8.21.E5]
theorem genCosIntTail_horizontal_integral {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => (z+t)^(a-1)*cos (z+t)) 0 (genCosIntTail a z) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ => -genCosIntTail a (z+t)) ((z+t)^(a-1)*cos (z+t)) t := by
    intro t ht
    refine (hasDerivAt_comp_add_ofReal (g := fun w => -genCosIntTail a w)
      (hasDerivAt_genTrigTail a (add_ofReal_mem_slitPlane hz ht)).2.neg).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun t : ℝ => (z+t)^(a-1)*cos (z+t)) (Ici 0) := by
    refine ContinuousOn.mul (fun t ht => ?_) (by fun_prop)
    exact ((continuousAt_const.add continuous_ofReal.continuousAt).cpow continuousAt_const
      (add_ofReal_mem_slitPlane hz ht)).continuousWithinAt
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc
      (tendsto_genTrigTail_add_ofReal ha z).2.neg
  simpa using h

/-- Γ(a)sin(πa/2), with removable even-integer singularities filled by limits. -/
@[expose]
def gammaSinHalfPiContinued (a : ℂ) : ℂ :=
  limUnder (𝓝[≠] a) (fun b : ℂ => Gamma b*sin (π*b/2))

/-- Γ(a)cos(πa/2), with removable odd-integer singularities filled by limits. -/
@[expose]
def gammaCosHalfPiContinued (a : ℂ) : ℂ :=
  limUnder (𝓝[≠] a) (fun b : ℂ => Gamma b*cos (π*b/2))

/-- Punctured neighbourhoods avoid the nonpositive integers. -/
theorem GeneralizedTrigIntegrals.eventually_nhdsNE_regular (a : ℂ) : ∀ᶠ b : ℂ in 𝓝[≠] a,
    ∀ m : ℕ, b ≠ -m := by
  by_cases h : ∃ n : ℕ, a = -n
  · obtain ⟨n, rfl⟩ := h; exact eventually_nhdsNE_neg_nat_ne n
  · push Not at h
    filter_upwards [nhdsWithin_le_nhds ((differentiable_one_div_Gamma a).continuousAt.eventually_ne
      (inv_ne_zero (Gamma_ne_zero h)))] with b hb m hm
    apply hb; rw [hm, Gamma_neg_nat_eq_zero, inv_zero]

/-- For `z ≠ 0`, `exp(log z - πi/2) = -iz`. -/
theorem GeneralizedTrigIntegrals.exp_log_sub_half_pi {z : ℂ} (hz : z ≠ 0) : exp
    (log z - π*I/2) = -I*z := by
  have hI : exp (π*I/2) = I := by
    rw [show (π:ℂ)*I/2 = ((π/2:ℝ):ℂ)*I by push_cast; ring, Complex.exp_mul_I]; simp
  rw [Complex.exp_sub, Complex.exp_log hz, hI]; field_simp; rw [I_sq]; ring

/-- For `z ≠ 0`, `exp(log z + πi/2) = iz`. -/
theorem GeneralizedTrigIntegrals.exp_log_add_half_pi {z : ℂ} (hz : z ≠ 0) : exp
    (log z + π*I/2) = I*z := by
  have hI : exp (π*I/2) = I := by
    rw [show (π:ℂ)*I/2 = ((π/2:ℝ):ℂ)*I by push_cast; ring, Complex.exp_mul_I]; simp
  rw [Complex.exp_add, Complex.exp_log hz, hI]; ring

/-- `si(a,z) + Si(a,z) = Γ(a) sin(πa/2)` at regular parameters. -/
theorem GeneralizedTrigIntegrals.genSin_add_tail {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    {z : ℂ} (hz : z ≠ 0) :
    genSinInt a z + genSinIntTail a z = Gamma a * sin (π*a/2) := by
  have hG := Gamma_ne_zero ha
  have hs₁ := tricomiIncompleteGamma_hasSum_alternating ha (-I*z)
  have hs₂ := tricomiIncompleteGamma_hasSum_alternating ha (I*z)
  have hD := (hs₁.sub hs₂).mul_left (Gamma a/(2*I))
  have hodd : HasSum (fun m : ℕ => GeneralizedTrigIntegrals.trigTerm z 1 ∅ m a)
      (Gamma a/(2*I)*(DLMF.Statistical.tricomiIncompleteGamma a (-I*z) -
          DLMF.Statistical.tricomiIncompleteGamma a (I*z))) := by
    have hinj : Function.Injective (fun m : ℕ => 2*m+1) := fun m n h => by simp at h; omega
    rw [← hinj.hasSum_iff] at hD
    · refine hD.congr_fun fun m => ?_
      simp only [Function.comp_apply, GeneralizedTrigIntegrals.trigTerm,
          Finset.notMem_empty, ite_false]
      have hk : a + ((2*m+1:ℕ):ℂ) ≠ 0 := by
        intro h; exact ha (2*m+1) (by linear_combination h)
      have hI2 : I^(2*m+1) = I*(-1)^m := by rw [pow_succ, pow_mul, I_sq]; ring
      have hnI2 : (-I)^(2*m+1) = -(I*(-1)^m) := by rw [pow_succ, pow_mul, neg_sq, I_sq]; ring
      rw [show (-(-I*z)) = I*z by ring, show (-(I*z)) = (-I)*z by ring, mul_pow, mul_pow, hI2, hnI2]
      have hf : ((2*m+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hk' : ((2*m+1:ℕ):ℂ) + a ≠ 0 := by rw [add_comm]; exact hk
      field_simp
      ring
    · intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r, by omega⟩
        · exact absurd ⟨r, hr.symm⟩ hk
      have hI2 : I^(2*m) = (-1)^m := by rw [pow_mul, I_sq]
      have hnI2 : (-I)^(2*m) = (-1)^m := by rw [pow_mul, neg_sq, I_sq]
      rw [show (-(-I*z)) = I*z by ring, show (-(I*z)) = (-I)*z by ring, mul_pow, mul_pow, hI2, hnI2,
        sub_self, mul_zero]
  have hsi : genSinInt a z = exp (a*log z) *
      (Gamma a/(2*I)*(DLMF.Statistical.tricomiIncompleteGamma a (-I*z) -
      DLMF.Statistical.tricomiIncompleteGamma a (I*z))) := by
    rw [genSinInt, GeneralizedTrigIntegrals.genSinIntOnLog_eq, Complex.exp_log hz, hodd.tsum_eq]
  rw [hsi, genSinIntTail, genSinIntTailOnLog, upperIncompleteGammaOnLog_eq_Gamma_sub ha,
    upperIncompleteGammaOnLog_eq_Gamma_sub ha, lowerIncompleteGammaOnLog, lowerIncompleteGammaOnLog,
    GeneralizedTrigIntegrals.exp_log_sub_half_pi hz,
        GeneralizedTrigIntegrals.exp_log_add_half_pi hz,
    show a*(log z - π*I/2) = a*log z + (-π*I*a/2) by ring,
    show a*(log z + π*I/2) = a*log z + π*I*a/2 by ring, Complex.exp_add, Complex.exp_add]
  have hE : exp (π*I*a/2) * exp (-π*I*a/2) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have hsin : sin (π*a/2) = (exp (-π*I*a/2) - exp (π*I*a/2))*I/2 := by
    rw [Complex.sin]; ring_nf
  rw [hsin]
  set E := exp (π*I*a/2)
  set E' := exp (-π*I*a/2)
  set X := exp (a*log z)
  field_simp
  linear_combination (-(X*DLMF.Statistical.tricomiIncompleteGamma a (-(I*z))) +
      X*DLMF.Statistical.tricomiIncompleteGamma a (I*z))*hE + (E - E')*I_sq

/-- `ci(a,z) + Ci(a,z) = Γ(a) cos(πa/2)` at regular parameters. -/
theorem GeneralizedTrigIntegrals.genCos_add_tail {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    {z : ℂ} (hz : z ≠ 0) :
    genCosInt a z + genCosIntTail a z = Gamma a * cos (π*a/2) := by
  have hG := Gamma_ne_zero ha
  have hs₁ := tricomiIncompleteGamma_hasSum_alternating ha (-I*z)
  have hs₂ := tricomiIncompleteGamma_hasSum_alternating ha (I*z)
  have hD := (hs₁.add hs₂).mul_left (Gamma a/2)
  have heven : HasSum (fun m : ℕ => GeneralizedTrigIntegrals.trigTerm z 0 ∅ m a)
      (Gamma a/2*(DLMF.Statistical.tricomiIncompleteGamma a (-I*z) +
          DLMF.Statistical.tricomiIncompleteGamma a (I*z))) := by
    have hinj : Function.Injective (fun m : ℕ => 2*m) := fun m n h => by simp at h; omega
    rw [← hinj.hasSum_iff] at hD
    · refine hD.congr_fun fun m => ?_
      simp only [Function.comp_apply, GeneralizedTrigIntegrals.trigTerm, Finset.notMem_empty,
          ite_false, add_zero]
      have hk : a + ((2*m:ℕ):ℂ) ≠ 0 := by
        intro h; exact ha (2*m) (by linear_combination h)
      have hI2 : I^(2*m) = (-1)^m := by rw [pow_mul, I_sq]
      have hnI2 : (-I)^(2*m) = (-1)^m := by rw [pow_mul, neg_sq, I_sq]
      rw [show (-(-I*z)) = I*z by ring, show (-(I*z)) = (-I)*z by ring, mul_pow, mul_pow, hI2, hnI2]
      have hf : ((2*m).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hk' : ((2*m:ℕ):ℂ) + a ≠ 0 := by rw [add_comm]; exact hk
      field_simp
      ring
    · intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact absurd ⟨r, by simp only; omega⟩ hk
        · exact ⟨r, hr⟩
      have hI2 : I^(2*m+1) = I*(-1)^m := by rw [pow_succ, pow_mul, I_sq]; ring
      have hnI2 : (-I)^(2*m+1) = -(I*(-1)^m) := by rw [pow_succ, pow_mul, neg_sq, I_sq]; ring
      rw [show (-(-I*z)) = I*z by ring, show (-(I*z)) = (-I)*z by ring, mul_pow, mul_pow, hI2, hnI2]
      ring
  have hci : genCosInt a z = exp (a*log z) *
      (Gamma a/2*(DLMF.Statistical.tricomiIncompleteGamma a (-I*z) +
          DLMF.Statistical.tricomiIncompleteGamma a (I*z))) := by
    rw [genCosInt, GeneralizedTrigIntegrals.genCosIntOnLog_eq, Complex.exp_log hz, heven.tsum_eq]
  rw [hci, genCosIntTail, genCosIntTailOnLog, upperIncompleteGammaOnLog_eq_Gamma_sub ha,
    upperIncompleteGammaOnLog_eq_Gamma_sub ha, lowerIncompleteGammaOnLog, lowerIncompleteGammaOnLog,
    GeneralizedTrigIntegrals.exp_log_sub_half_pi hz,
        GeneralizedTrigIntegrals.exp_log_add_half_pi hz,
    show a*(log z - π*I/2) = a*log z + (-π*I*a/2) by ring,
    show a*(log z + π*I/2) = a*log z + π*I*a/2 by ring, Complex.exp_add, Complex.exp_add]
  have hE : exp (π*I*a/2) * exp (-π*I*a/2) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have hcos : cos (π*a/2) = (exp (π*I*a/2) + exp (-π*I*a/2))/2 := by
    rw [Complex.cos]; ring_nf
  rw [hcos]
  set E := exp (π*I*a/2)
  set E' := exp (-π*I*a/2)
  set X := exp (a*log z)
  field_simp
  linear_combination (-(X*DLMF.Statistical.tricomiIncompleteGamma a (-(I*z))) -
      X*DLMF.Statistical.tricomiIncompleteGamma a (I*z))*hE

/-- Continuity of the indicated function: `Continuous fun b => genSinIntTail b z`. -/
theorem GeneralizedTrigIntegrals.genSinIntTail_continuous (z : ℂ) : Continuous fun b =>
    genSinIntTail b z := by
  unfold genSinIntTail genSinIntTailOnLog
  have h1 := continuous_upperIncompleteGammaOnLog_param (log z - π*I/2)
  have h2 := continuous_upperIncompleteGammaOnLog_param (log z + π*I/2)
  exact (((by fun_prop : Continuous fun b : ℂ => exp (π*I*b/2)).mul h1).sub
    ((by fun_prop : Continuous fun b : ℂ => exp (-π*I*b/2)).mul h2)).div_const _

/-- Continuity of the indicated function: `Continuous fun b => genCosIntTail b z`. -/
theorem GeneralizedTrigIntegrals.genCosIntTail_continuous (z : ℂ) : Continuous fun b =>
    genCosIntTail b z := by
  unfold genCosIntTail genCosIntTailOnLog
  have h1 := continuous_upperIncompleteGammaOnLog_param (log z - π*I/2)
  have h2 := continuous_upperIncompleteGammaOnLog_param (log z + π*I/2)
  exact (((by fun_prop : Continuous fun b : ℂ => exp (π*I*b/2)).mul h1).add
    ((by fun_prop : Continuous fun b : ℂ => exp (-π*I*b/2)).mul h2)).div_const _

/-- DLMF 8.21.8: for `a ∉ {-1, -3, -5, …}` and `z ≠ 0`, `si(a, z) = Γ(a) sin(πa/2) - Si(a, z)`,
where `Γ(a) sin(πa/2)` is continued across its removable singularities at the even nonpositive
integers (`gammaSinHalfPiContinued`). -/
@[dlmf 8.21.E8]
theorem genSinInt_complement {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n+1)) {z : ℂ} (hz : z ≠ 0) :
    genSinInt a z=gammaSinHalfPiContinued a-genSinIntTail a z := by
  have hcont : ContinuousAt (fun b => genSinInt b z + genSinIntTail b z) a :=
    (genSinInt_parameter_analytic ha (log z)).continuousAt.add
      (GeneralizedTrigIntegrals.genSinIntTail_continuous z).continuousAt
  have hlim : Tendsto (fun b : ℂ => Gamma b*sin (π*b/2)) (𝓝[≠] a)
      (𝓝 (genSinInt a z + genSinIntTail a z)) := by
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [GeneralizedTrigIntegrals.eventually_nhdsNE_regular a] with b hb
    exact GeneralizedTrigIntegrals.genSin_add_tail hb hz
  rw [gammaSinHalfPiContinued, hlim.limUnder_eq]; ring

/-- DLMF 8.21.9: for `a ∉ {0, -2, -4, …}` and `z ≠ 0`, `ci(a, z) = Γ(a) cos(πa/2) - Ci(a, z)`,
where `Γ(a) cos(πa/2)` is continued across its removable singularities at the odd negative
integers (`gammaCosHalfPiContinued`). -/
@[dlmf 8.21.E9]
theorem genCosInt_complement {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n : ℂ)) {z : ℂ} (hz : z ≠ 0) :
    genCosInt a z=gammaCosHalfPiContinued a-genCosIntTail a z := by
  have hcont : ContinuousAt (fun b => genCosInt b z + genCosIntTail b z) a :=
    (genCosInt_parameter_analytic ha (log z)).continuousAt.add
      (GeneralizedTrigIntegrals.genCosIntTail_continuous z).continuousAt
  have hlim : Tendsto (fun b : ℂ => Gamma b*cos (π*b/2)) (𝓝[≠] a)
      (𝓝 (genCosInt a z + genCosIntTail a z)) := by
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [GeneralizedTrigIntegrals.eventually_nhdsNE_regular a] with b hb
    exact GeneralizedTrigIntegrals.genCos_add_tail hb hz
  rw [gammaCosHalfPiContinued, hlim.limUnder_eq]; ring

/-- Ordinary infinity limits need Re a<1; other values are interpreted by parameter continuation. -/
@[dlmf 8.21.E12]
theorem genSinInt_value_at_infinity {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n+1)) (ha1 : a.re < 1) :
    Tendsto (fun x : ℝ => genSinInt a x) atTop (𝓝 (gammaSinHalfPiContinued a)) := by
  have h := ((tendsto_genTrigTail_add_ofReal ha1 0).1).const_sub (gammaSinHalfPiContinued a)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [zero_add, genSinInt_complement ha (ofReal_ne_zero.mpr hx.ne')]

/-- The map `(fun x : ℝ => genCosInt a x)` tends to `(𝓝 (gammaCosHalfPiContinued a))` along
`atTop`. -/
@[dlmf 8.21.E13]
theorem genCosInt_value_at_infinity {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n : ℂ)) (ha1 : a.re < 1) :
    Tendsto (fun x : ℝ => genCosInt a x) atTop (𝓝 (gammaCosHalfPiContinued a)) := by
  have h := ((tendsto_genTrigTail_add_ofReal ha1 0).2).const_sub (gammaCosHalfPiContinued a)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [zero_add, genCosInt_complement ha (ofReal_ne_zero.mpr hx.ne')]

/-- Ein at the negative rotated argument, by the parities of Cin and Si. -/
theorem expIntegralEin_neg_mul_I_eq (z : ℂ) : expIntegralEin (-I*z)=cosIntegralCin
    z-I*sinIntegral z := by
  have h := expIntegralEin_mul_I (-z)
  rw [show I*(-z)=-I*z by ring, cosIntegralCin_even, sinIntegral_odd] at h
  rw [h]; ring

/-- DLMF 8.21.10: for `z ≠ 0`, `Si(0, z) = -si(z)` and `Ci(0, z) = -Ci(z)`, in terms of the
sine-integral tail `si` and the cosine integral `Ci` of DLMF §6.2. -/
@[dlmf 8.21.E10]
theorem genTrig_order_zero {z : ℂ} (hz : z ≠ 0) :
    genSinIntTail 0 z = -sinIntegralTail z ∧ genCosIntTail 0 z = -cosIntegral z := by
  have h1 : exp (log z-π*I/2)=-I*z := by
    rw [Complex.exp_sub, Complex.exp_log hz, show (π:ℂ)*I/2=(π/2:ℂ)*I by ring,
      Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    field_simp
  have h2 : exp (log z+π*I/2)=I*z := by
    rw [Complex.exp_add, Complex.exp_log hz, show (π:ℂ)*I/2=(π/2:ℂ)*I by ring,
      Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  simp only [genSinIntTail, genCosIntTail, genSinIntTailOnLog, genCosIntTailOnLog, mul_zero,
    zero_div, Complex.exp_zero, one_mul, upperIncompleteGammaOnLog_zero, h1, h2,
        expIntegralEin_mul_I,
    expIntegralEin_neg_mul_I_eq, sinIntegralTail, cosIntegral]
  constructor
  · field_simp; ring_nf
  · ring

/-- DLMF 8.21.11: for `z ≠ 0`, `si(0, z) = Si(z)`, the sine integral of DLMF 6.2.9. -/
@[dlmf 8.21.E11]
theorem genSinInt_order_zero {z : ℂ} (hz : z ≠ 0) :
    genSinInt 0 z=sinIntegral z := by
  simp only [genSinInt,genSinIntOnLog,zero_mul,Complex.exp_zero,one_mul,add_zero]
  unfold sinIntegral
  apply tsum_congr
  intro k
  rw [show (2*k+1:ℂ)*log z=((2*k+1:ℕ):ℂ)*log z by push_cast; ring, Complex.exp_nat_mul,
                                                    Complex.exp_log hz]
  ring

/-- The logarithmic cosine series is absolutely convergent at every logarithmic argument. -/
theorem genCosIntOnLog_hasSum (a w : ℂ) :
    HasSum (fun k : ℕ=>exp (a*w)*(-1:ℂ)^k*(exp w)^(2*k)/
      ((2*k+a)*(2*k).factorial)) (genCosIntOnLog a w) := by
  have hs := (summable_genTrig_coeff a (exp w) 0).hasSum.mul_left (exp (a*w))
  have he (k : ℕ) : exp ((2*k:ℂ)*w)=(exp w)^(2*k) := by
    rw [show (2*k:ℂ)=((2*k:ℕ):ℂ) by push_cast; ring,exp_nat_mul]
  unfold genCosIntOnLog
  simp_rw [he]
  convert hs using 1
  · funext k
    push_cast
    ring
  · congr 1
    apply tsum_congr
    intro k
    push_cast
    ring

/-- The logarithmic sine series is absolutely convergent at every logarithmic argument. -/
theorem genSinIntOnLog_hasSum (a w : ℂ) :
    HasSum (fun k : ℕ=>exp (a*w)*(-1:ℂ)^k*(exp w)^(2*k+1)/
      ((2*k+a+1)*(2*k+1).factorial)) (genSinIntOnLog a w) := by
  have hs := (summable_genTrig_coeff a (exp w) 1).hasSum.mul_left (exp (a*w))
  have he (k : ℕ) : exp ((2*k+1:ℂ)*w)=(exp w)^(2*k+1) := by
    rw [show (2*k+1:ℂ)=((2*k+1:ℕ):ℂ) by push_cast; ring,exp_nat_mul]
  unfold genSinIntOnLog
  simp_rw [he]
  convert hs using 1
  · funext k
    push_cast
    ring
  · congr 1
    apply tsum_congr
    intro k
    push_cast
    ring

/-- DLMF 8.21.2: for `a ∉ {0, -1, -2, …}`, every `w` and `ε = ±1`,
`ci(a, z) + εi si(a, z) = e^{επia/2} γ(a, z e^{-επi/2})` at `z = e^w`, with all functions on the
logarithmic plane. -/
@[dlmf 8.21.E2]
theorem genLowerTrig_gamma {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (w : ℂ) {ε : ℝ} (hε : ε=1 ∨ ε = -1) :
    genCosIntOnLog a w+ε*I*genSinIntOnLog a w=exp (ε*π*I*a/2)*lowerIncompleteGammaOnLog a
        (w-ε*π*I/2) := by
  have ht : ((ε:ℂ)*I)^2= -1 := by
    rcases hε with rfl | rfl <;> norm_num [Complex.I_sq]
  have he : -exp (w-ε*π*I/2)=((ε:ℂ)*I)*exp w := by
    rw [sub_eq_add_neg,exp_add]
    rcases hε with rfl | rfl
    · simp only [ofReal_one,one_mul]
      rw [show -(π*I/2)= -π/2*I by ring,exp_neg_pi_div_two_mul_I]
      ring
    · simp only [ofReal_neg,ofReal_one,neg_mul,one_mul]
      rw [show -(-(π*I)/2)=π/2*I by ring,exp_pi_div_two_mul_I]
      ring
  let f : ℕ→ℂ := fun k=>exp (a*w)*((ε:ℂ)*I)^k*(exp w)^k/
    ((a+k)*(k.factorial:ℂ))
  have hce : HasSum (fun k=>f (2*k)) (genCosIntOnLog a w) := by
    refine (genCosIntOnLog_hasSum a w).congr_fun fun k=>?_
    dsimp [f]
    rw [pow_mul,ht]
    push_cast
    ring
  have hso : HasSum (fun k=>f (2*k+1)) (ε*I*genSinIntOnLog a w) := by
    refine ((genSinIntOnLog_hasSum a w).mul_left (ε*I)).congr_fun fun k=>?_
    dsimp [f]
    rw [pow_succ,pow_mul,ht]
    push_cast
    ring
  have hs := (tricomiIncompleteGamma_hasSum_alternating ha (exp (w-ε*π*I/2))).mul_left
    (Gamma a*exp (a*w))
  have hfull : HasSum f
      (Gamma a*exp (a*w)*DLMF.Statistical.tricomiIncompleteGamma a (exp (w-ε*π*I/2))) := by
    refine hs.congr_fun fun k=>?_
    dsimp [f]
    rw [he,mul_pow]
    field_simp [Gamma_ne_zero ha]
    simp only [mul_pow]
  have hsum := (hce.even_add_odd hso).unique hfull
  rw [hsum,lowerIncompleteGammaOnLog]
  have hp : exp (a*w)=exp (ε*π*I*a/2)*exp (a*(w-ε*π*I/2)) := by
    rw [←exp_add]
    congr 1
    ring
  rw [hp]
  ring

/-- The series with terms `(fun k : ℕ => z^a*(-1 : ℂ)^k*z^(2*k+1)/((2*k+a+1)*(2*k+1).factorial))`
converges to `(genSinInt a z)`. -/
@[dlmf 8.21.E14]
theorem genSinInt_hasSum {a : ℂ} {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => z^a*(-1 : ℂ)^k*z^(2*k+1)/((2*k+a+1)*(2*k+1).factorial))
        (genSinInt a z) := by
  have hs := (summable_genTrig_coeff a z 1).hasSum.mul_left (z^a)
  have he (k : ℕ) : exp ((2*k+1:ℂ)*log z)=z^(2*k+1) := by
    rw [show (2*k+1:ℂ)*log z=((2*k+1:ℕ):ℂ)*log z by push_cast; ring,
      Complex.exp_nat_mul,Complex.exp_log hz]
  rw [genSinInt,genSinIntOnLog]
  rw [show exp (a*log z)=z^a by rw [cpow_def_of_ne_zero hz]; congr 1; ring]
  simp_rw [he]
  convert hs using 1
  · funext k
    push_cast
    ring
  · congr 1
    apply tsum_congr
    intro k
    push_cast
    ring

/-- The series with terms `(fun k : ℕ => z^a*(-1 : ℂ)^k*z^(2*k)/((2*k+a)*(2*k).factorial))`
converges to `(genCosInt a z)`. -/
@[dlmf 8.21.E15]
theorem genCosInt_hasSum {a : ℂ} {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => z^a*(-1 : ℂ)^k*z^(2*k)/((2*k+a)*(2*k).factorial)) (genCosInt a z) := by
  have hs := (summable_genTrig_coeff a z 0).hasSum.mul_left (z^a)
  have he (k : ℕ) : exp ((2*k+0:ℂ)*log z)=z^(2*k+0) := by
    rw [show (2*k+0:ℂ)*log z=((2*k+0:ℕ):ℂ)*log z by push_cast; ring,
      Complex.exp_nat_mul,Complex.exp_log hz]
  rw [genCosInt,genCosIntOnLog]
  rw [show exp (a*log z)=z^a by rw [cpow_def_of_ne_zero hz]; congr 1; ring]
  simp only [Nat.add_zero] at hs he
  simp only [add_zero] at he
  simp_rw [he]
  convert hs using 1
  · funext k
    push_cast
    ring
  · congr 1
    apply tsum_congr
    intro k
    push_cast
    ring

/-- Termwise integration of `∑ t^{s+2k} c_k` over `[0,1]`. -/
theorem hasSum_integral_cpow_two_mul {s : ℂ} (hs : -1 < s.re) {c : ℕ → ℂ}
    (hc : Summable fun k => ‖c k‖) :
    HasSum (fun k : ℕ => c k/(s+2*k+1))
      (∫ t : ℝ in (0:ℝ)..1, ∑' k : ℕ, (t:ℂ)^(s+2*k)*c k) := by
  have hb : ∀ k : ℕ, ∀ t : ℝ, t ∈ Set.uIoc (0:ℝ) 1 → ‖(t:ℂ)^(s+2*k)*c k‖ ≤ t^s.re*‖c k‖ := by
    intro k t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ?_
    simp
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := fun (k : ℕ) (t:ℝ) => (t:ℂ)^(s+2*k)*c k)
    (f := fun t : ℝ => ∑' k : ℕ, (t:ℂ)^(s+2*k)*c k)
    (fun (k : ℕ) (t : ℝ) => t^s.re*‖c k‖)
    (fun k => ((Complex.measurable_ofReal.pow_const _).mul_const _).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun t ht => hb k t ht)
    (Eventually.of_forall fun t _ => hc.mul_left _)
    (by
      simp_rw [tsum_mul_left]
      exact (intervalIntegral.intervalIntegrable_rpow' hs).mul_const _)
    (Eventually.of_forall fun t ht => (Summable.of_norm_bounded (hc.mul_left (t^s.re))
      (fun k => hb k t ht)).hasSum)
  refine hsum.congr_fun fun k => ?_
  have hre : -1 < (s+2*k).re := by simp; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hne : s+2*k+1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  rw [intervalIntegral.integral_mul_const, integral_cpow (Or.inl hre)]
  simp only [ofReal_one, one_cpow, ofReal_zero, zero_cpow hne]
  field_simp
  ring

/-- DLMF 8.21.6: for `Re a > -1` and `z` in the slit plane, `si(a, z) = ∫₀^z t^{a-1} sin t dt`
along the segment from `0` to `z`, with the principal power. -/
@[dlmf 8.21.E6]
theorem genSinInt_segment_integral {a : ℂ} (ha : -1 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    genSinInt a z=primitive (fun t => t^(a-1)*sin t) z := by
  have hz0 := slitPlane_ne_zero hz
  set c : ℕ → ℂ := fun k => z^(a-1)*((-1:ℂ)^k*z^(2*k+1)/((2*k+1).factorial : ℂ))
  have hc : Summable fun k => ‖c k‖ := by
    have h := ((Real.summable_pow_div_factorial ‖z‖).comp_injective
      (strictMono_nat_of_lt_succ (f := fun k : ℕ => 2*k+1) (fun k => by omega)).injective).mul_left
      ‖z^(a-1)‖
    refine h.congr fun k => ?_
    simp [c]
  have hI := hasSum_integral_cpow_two_mul ha hc
  have hint : (∫ t : ℝ in (0:ℝ)..1, (0+(t:ℂ)*(z-0))^(a-1)*sin (0+(t:ℂ)*(z-0))) =
      ∫ t : ℝ in (0:ℝ)..1, ∑' k : ℕ, (t:ℂ)^(a+2*k)*c k := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    rw [zero_add, sub_zero, ofReal_mul_cpow_of_pos ht.1 hz0, ← (Complex.hasSum_sin _).tsum_eq,
      ← tsum_mul_left]
    congr 1; funext k
    simp only [c]
    rw [mul_pow, show a+2*(k:ℂ) = (a-1) + ((2*k+1 : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ ht0,
      cpow_natCast]
    ring
  rw [primitive, segmentIntegral, hint, ← hI.tsum_eq, sub_zero, ← tsum_mul_left,
    ← (genSinInt_hasSum hz0).tsum_eq]
  congr 1; funext k
  have hza : z ^ a = z * z ^ (a-1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring]
    rw [Complex.cpow_add _ _ hz0, Complex.cpow_one]
  simp only [c]
  rw [hza]
  have hne : a+2*k+1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hne' : 2*k+a+1 ≠ 0 := by rw [show 2*(k:ℂ)+a+1 = a+2*k+1 by ring]; exact hne
  have hf : ((2*k+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

/-- DLMF 8.21.7: for `Re a > 0` and `z` in the slit plane, `ci(a, z) = ∫₀^z t^{a-1} cos t dt`
along the segment from `0` to `z`, with the principal power. -/
@[dlmf 8.21.E7]
theorem genCosInt_segment_integral {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    genCosInt a z=primitive (fun t => t^(a-1)*cos t) z := by
  have hz0 := slitPlane_ne_zero hz
  set c : ℕ → ℂ := fun k => z^(a-1)*((-1:ℂ)^k*z^(2*k)/((2*k).factorial : ℂ))
  have hc : Summable fun k => ‖c k‖ := by
    have h := ((Real.summable_pow_div_factorial ‖z‖).comp_injective
      (strictMono_nat_of_lt_succ (f := fun k : ℕ => 2*k) (fun k => by omega)).injective).mul_left
      ‖z^(a-1)‖
    refine h.congr fun k => ?_
    simp [c]
  have hI := hasSum_integral_cpow_two_mul (s := a-1) (by simp; linarith) hc
  have hint : (∫ t : ℝ in (0:ℝ)..1, (0+(t:ℂ)*(z-0))^(a-1)*cos (0+(t:ℂ)*(z-0))) =
      ∫ t : ℝ in (0:ℝ)..1, ∑' k : ℕ, (t:ℂ)^(a-1+2*k)*c k := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    rw [zero_add, sub_zero, ofReal_mul_cpow_of_pos ht.1 hz0, ← (Complex.hasSum_cos _).tsum_eq,
      ← tsum_mul_left]
    congr 1; funext k
    simp only [c]
    rw [mul_pow, show a-1+2*(k:ℂ) = (a-1) + ((2*k : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ ht0,
      cpow_natCast]
    ring
  rw [primitive, segmentIntegral, hint, ← hI.tsum_eq, sub_zero, ← tsum_mul_left,
    ← (genCosInt_hasSum hz0).tsum_eq]
  congr 1; funext k
  have hza : z ^ a = z * z ^ (a-1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring]
    rw [Complex.cpow_add _ _ hz0, Complex.cpow_one]
  simp only [c]
  rw [hza]
  have hne : a-1+2*k+1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hne' : 2*k+a ≠ 0 := by rw [show 2*(k:ℂ)+a = a-1+2*k+1 by ring]; exact hne
  have hf : ((2*k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

end DLMF.Confluent
end
