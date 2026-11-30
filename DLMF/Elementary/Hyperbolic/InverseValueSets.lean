/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.Hyperbolic
public import Mathlib.NumberTheory.Bernoulli
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.NumberTheory.BernoulliTaylor

import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMF.Elementary.Trigonometric.DirectIdentities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic functions: inverse value sets and definitions

The value sets of the inverse hyperbolic functions, `sinhc`, `tanhc` and the function vector,
with the interrelations, special values and inequalities of DLMF §§4.30–4.32.

## Main definitions

* `arcsinhValues`, `arccoshValues`, `arctanhValues`, `arccschValues`, `arcsechValues`,
  `arccothValues`: the sets of all finite inverse values.
* `sinhc`, `tanhc`: the removable quotients `sinh z / z` and `tanh z / z`.
* `hyperbolicFunctionVector`: the vector of the six hyperbolic functions.

## Main results

* `hyperbolicFunctionVector_eq_of_sinh_eq`–`hyperbolicFunctionVector_eq_of_coth_eq`: Table 4.30.1.
* `sinh_div_limit`, `tanh_div_limit`, `cosh_sub_one_div_sq_limit`: DLMF 4.31.1–4.31.3.
* `hyperbolic_special_values`, `hyperbolic_real_infinity`: Table 4.31.1.
* `cosh_le_sinhc_cube`, `sin_cos_lt_tanh_lt`, `cosh_sub_lower`, `arctan_le_tanh`: the
  inequalities DLMF 4.32.1–4.32.4.

## Implementation notes

The principal inverse functions choose one value on each cut; the other cut value is represented
by a one-sided limit. Multivalued inverses are sets of solutions, with poles excluded from the
inverse equations.
-/

public noncomputable section

open Complex Filter Set MeasureTheory

open scoped Real Topology

namespace DLMF.Elementary

/-- All finite inverse-sinh values. -/
@[expose]
def arcsinhValues (z : ℂ) : Set ℂ := {w | Complex.sinh w=z}

/-- Membership in `arcsinhValues`. -/
theorem mem_arcsinhValues (z : ℂ) {w} :
    w ∈ arcsinhValues z ↔ Complex.sinh w=z := Iff.rfl
/-- All finite inverse-cosh values. -/
@[expose]
def arccoshValues (z : ℂ) : Set ℂ := {w | Complex.cosh w=z}

/-- Membership in `arccoshValues`. -/
theorem mem_arccoshValues (z : ℂ) {w} :
    w ∈ arccoshValues z ↔ Complex.cosh w=z := Iff.rfl
/-- All finite inverse-tanh values; totalized pole values are excluded. -/
@[expose]
def arctanhValues (z : ℂ) : Set ℂ := {w | Complex.cosh w ≠ 0 ∧ Complex.tanh w=z}

/-- Membership in `arctanhValues`. -/
theorem mem_arctanhValues (z : ℂ) {w} :
    w ∈ arctanhValues z ↔ Complex.cosh w ≠ 0 ∧ Complex.tanh w=z := Iff.rfl
/-- All finite inverse-csch values. -/
@[expose]
def arccschValues (z : ℂ) : Set ℂ := {w | Complex.sinh w ≠ 0 ∧ csch w=z}

/-- Membership in `arccschValues`. -/
theorem mem_arccschValues (z : ℂ) {w} :
    w ∈ arccschValues z ↔ Complex.sinh w ≠ 0 ∧ csch w=z := Iff.rfl
/-- All finite inverse-sech values. -/
@[expose]
def arcsechValues (z : ℂ) : Set ℂ := {w | Complex.cosh w ≠ 0 ∧ sech w=z}

/-- Membership in `arcsechValues`. -/
theorem mem_arcsechValues (z : ℂ) {w} :
    w ∈ arcsechValues z ↔ Complex.cosh w ≠ 0 ∧ sech w=z := Iff.rfl
/-- All finite inverse-coth values. -/
@[expose]
def arccothValues (z : ℂ) : Set ℂ := {w | Complex.sinh w ≠ 0 ∧ coth w=z}

/-- Membership in `arccothValues`. -/
theorem mem_arccothValues (z : ℂ) {w} :
    w ∈ arccothValues z ↔ Complex.sinh w ≠ 0 ∧ coth w=z := Iff.rfl
/-- Analytic logarithm normalized at the origin, used when the principal logarithm can wrap. -/
@[expose]
def IsNormalizedAnalyticLog (U : Set ℂ) (f L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L U ∧ L 0=0 ∧ ∀ z ∈ U, Complex.exp (L z)=f z

/-- The defining condition of `IsNormalizedAnalyticLog`. -/
theorem isNormalizedAnalyticLog_iff (U : Set ℂ) (f L : ℂ → ℂ) :
    IsNormalizedAnalyticLog U f L ↔ AnalyticOnNhd ℂ L U ∧ L 0=0 ∧ ∀ z ∈ U, Complex.exp (L z)=f z :=
        Iff.rfl
/-- The removable sinh quotient at the origin. -/
@[expose]
def sinhc (z : ℂ) : ℂ := if z=0 then 1 else Complex.sinh z/z

/-- The defining equation of `sinhc`. -/
theorem sinhc_def (z : ℂ) :
    sinhc z = if z=0 then 1 else Complex.sinh z/z := rfl
/-- The removable tanh quotient at the origin. -/
@[expose]
def tanhc (z : ℂ) : ℂ := if z=0 then 1 else Complex.tanh z/z

/-- The defining equation of `tanhc`. -/
theorem tanhc_def (z : ℂ) :
    tanhc z = if z=0 then 1 else Complex.tanh z/z := rfl
/-- Real nonnegative finite values, fixing the square-root convention in Table4.30.1. -/
@[expose]
def IsSinhCoshPos (z : ℂ) : Prop :=
  Complex.sinh z ≠ 0 ∧ Complex.cosh z ≠ 0 ∧
  0 ≤ (Complex.sinh z).re ∧ (Complex.sinh z).im=0 ∧
  0 ≤ (Complex.cosh z).re ∧ (Complex.cosh z).im=0

/-- The defining condition of `IsSinhCoshPos`. -/
theorem isSinhCoshPos_iff (z : ℂ) :
    IsSinhCoshPos z ↔ Complex.sinh z ≠ 0 ∧ Complex.cosh z ≠ 0 ∧ 0 ≤ (Complex.sinh z).re ∧
        (Complex.sinh z).im=0 ∧ 0 ≤ (Complex.cosh z).re ∧ (Complex.cosh z).im=0 := Iff.rfl
/-- The six hyperbolic functions in the row order of Table4.30.1. -/
@[expose]
def hyperbolicFunctionVector (z : ℂ) : Fin 6 → ℂ :=
    ![Complex.sinh z, Complex.cosh z, Complex.tanh z, csch z, sech z, coth z]

/-- The defining equation of `hyperbolicFunctionVector`. -/
theorem hyperbolicFunctionVector_def (z : ℂ) :
    hyperbolicFunctionVector z = ![Complex.sinh z, Complex.cosh z, Complex.tanh z, csch z, sech z,
        coth z] := rfl
/-- The principal square root of the square of a nonnegative real number. -/
private lemma complexSqrt_ofReal_sq {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt ((x:ℂ)^2) = x := by
  have h : Complex.sqrt ((x^2:ℝ):ℂ) = (Real.sqrt (x^2):ℂ) :=
    Complex.sqrt_of_nonneg (by exact_mod_cast sq_nonneg x)
  rw [← Complex.ofReal_pow, h, Real.sqrt_sq hx]

/-- Under `IsSinhCoshPos`, `sinh z` and `cosh z` are positive reals with `γ² = 1 + σ²`. -/
private lemma exists_sinh_cosh_pos_of_isSinhCoshPos {z : ℂ} (hz : IsSinhCoshPos z) :
    ∃ σ γ : ℝ, 0 < σ ∧ 0 < γ ∧ γ^2 = 1+σ^2 ∧ Complex.sinh z = σ ∧ Complex.cosh z = γ := by
  obtain ⟨hs0, hc0, hsr, hsi, hcr, hci⟩ := hz
  have hs : Complex.sinh z = ((Complex.sinh z).re:ℂ) := Complex.ext (by simp) (by simp [hsi])
  have hc : Complex.cosh z = ((Complex.cosh z).re:ℂ) := Complex.ext (by simp) (by simp [hci])
  refine ⟨(Complex.sinh z).re, (Complex.cosh z).re, ?_, ?_, ?_, hs, hc⟩
  · refine lt_of_le_of_ne hsr ?_
    intro h; apply hs0; rw [hs, ← h]; simp
  · refine lt_of_le_of_ne hcr ?_
    intro h; apply hc0; rw [hc, ← h]; simp
  · have h := Complex.cosh_sq_sub_sinh_sq z
    rw [hs, hc] at h
    have h' : (((Complex.cosh z).re^2 - (Complex.sinh z).re^2 : ℝ):ℂ) = 1 := by push_cast; exact h
    have := Complex.ofReal_injective (h'.trans Complex.ofReal_one.symm)
    linarith

/-- Table4.30.1, column1: all six entries with the stated real nonnegative branch. -/
@[dlmf 4.30.T1]
theorem hyperbolicFunctionVector_eq_of_sinh_eq {z a : ℂ} (hz : IsSinhCoshPos z)
    (ha : hyperbolicFunctionVector z 0=a) :
    hyperbolicFunctionVector z = ![a, Complex.sqrt (1+a^2), a/Complex.sqrt (1+a^2), a⁻¹,
        1/Complex.sqrt (1+a^2), Complex.sqrt (1+a^2)/a] := by
  obtain ⟨σ, γ, hσ, hγ, hγσ, hs, hc⟩ := exists_sinh_cosh_pos_of_isSinhCoshPos hz
  have hγσ' : (γ:ℂ)^2 = 1+(σ:ℂ)^2 := by exact_mod_cast hγσ
  have ha' : a = (σ:ℂ) := by
    rw [← ha]; simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh, hs,
        hc]
  subst ha'
  have hσ0 : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hr : Complex.sqrt (1+(σ:ℂ)^2) = ((γ:ℝ):ℂ) := by
    rw [← complexSqrt_ofReal_sq (by positivity : (0:ℝ) ≤ γ)]
    congr 1
    field_simp
    linear_combination -hγσ'
  rw [hr]
  push_cast
  funext j
  fin_cases j <;> simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh,
      hs, hc]

/-- Table4.30.1, column2: all six entries with the stated real nonnegative branch. -/
@[dlmf 4.30.T1]
theorem hyperbolicFunctionVector_eq_of_cosh_eq {z a : ℂ} (hz : IsSinhCoshPos z)
    (ha : hyperbolicFunctionVector z 1=a) :
    hyperbolicFunctionVector z = ![Complex.sqrt (a^2-1), a, Complex.sqrt (a^2-1)/a, 1/Complex.sqrt
        (a^2-1),
        a⁻¹, a/Complex.sqrt (a^2-1)] := by
  obtain ⟨σ, γ, hσ, hγ, hγσ, hs, hc⟩ := exists_sinh_cosh_pos_of_isSinhCoshPos hz
  have hγσ' : (γ:ℂ)^2 = 1+(σ:ℂ)^2 := by exact_mod_cast hγσ
  have ha' : a = (γ:ℂ) := by
    rw [← ha]; simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh, hs,
        hc]
  subst ha'
  have hσ0 : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hr : Complex.sqrt ((γ:ℂ)^2-1) = ((σ:ℝ):ℂ) := by
    rw [← complexSqrt_ofReal_sq (by positivity : (0:ℝ) ≤ σ)]
    congr 1
    field_simp
    linear_combination hγσ'
  rw [hr]
  push_cast
  funext j
  fin_cases j <;> simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh,
      hs, hc]

/-- Table4.30.1, column3: all six entries with the stated real nonnegative branch. -/
@[dlmf 4.30.T1]
theorem hyperbolicFunctionVector_eq_of_tanh_eq {z a : ℂ} (hz : IsSinhCoshPos z)
    (ha : hyperbolicFunctionVector z 2=a) :
    hyperbolicFunctionVector z = ![a/Complex.sqrt (1-a^2), 1/Complex.sqrt (1-a^2), a, Complex.sqrt
        (1-a^2)/a,
        Complex.sqrt (1-a^2), a⁻¹] := by
  obtain ⟨σ, γ, hσ, hγ, hγσ, hs, hc⟩ := exists_sinh_cosh_pos_of_isSinhCoshPos hz
  have hγσ' : (γ:ℂ)^2 = 1+(σ:ℂ)^2 := by exact_mod_cast hγσ
  have ha' : a = (σ:ℂ)/γ := by
    rw [← ha]; simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh, hs,
        hc]
  subst ha'
  have hσ0 : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hr : Complex.sqrt (1-((σ:ℂ)/γ)^2) = ((1/γ:ℝ):ℂ) := by
    rw [← complexSqrt_ofReal_sq (by positivity : (0:ℝ) ≤ 1/γ)]
    congr 1
    push_cast
    field_simp
    linear_combination hγσ'
  rw [hr]
  push_cast
  funext j
  fin_cases j <;> simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh,
      hs, hc] <;>
    field_simp

/-- Table4.30.1, column4: all six entries with the stated real nonnegative branch. -/
@[dlmf 4.30.T1]
theorem hyperbolicFunctionVector_eq_of_csch_eq {z a : ℂ} (hz : IsSinhCoshPos z)
    (ha : hyperbolicFunctionVector z 3=a) :
    hyperbolicFunctionVector z = ![a⁻¹, Complex.sqrt (1+a^2)/a, 1/Complex.sqrt (1+a^2), a,
        a/Complex.sqrt (1+a^2), Complex.sqrt (1+a^2)] := by
  obtain ⟨σ, γ, hσ, hγ, hγσ, hs, hc⟩ := exists_sinh_cosh_pos_of_isSinhCoshPos hz
  have hγσ' : (γ:ℂ)^2 = 1+(σ:ℂ)^2 := by exact_mod_cast hγσ
  have ha' : a = (σ:ℂ)⁻¹ := by
    rw [← ha]; simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh, hs,
        hc]
  subst ha'
  have hσ0 : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hr : Complex.sqrt (1+((σ:ℂ)⁻¹)^2) = ((γ/σ:ℝ):ℂ) := by
    rw [← complexSqrt_ofReal_sq (by positivity : (0:ℝ) ≤ γ/σ)]
    congr 1
    push_cast
    field_simp
    linear_combination -hγσ'
  rw [hr]
  push_cast
  funext j
  fin_cases j <;> simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh,
      hs, hc] <;>
    field_simp

/-- Table4.30.1, column5: all six entries with the stated real nonnegative branch. -/
@[dlmf 4.30.T1]
theorem hyperbolicFunctionVector_eq_of_sech_eq {z a : ℂ} (hz : IsSinhCoshPos z)
    (ha : hyperbolicFunctionVector z 4=a) :
    hyperbolicFunctionVector z = ![Complex.sqrt (1-a^2)/a, a⁻¹, Complex.sqrt (1-a^2),
        a/Complex.sqrt (1-a^2),
        a, 1/Complex.sqrt (1-a^2)] := by
  obtain ⟨σ, γ, hσ, hγ, hγσ, hs, hc⟩ := exists_sinh_cosh_pos_of_isSinhCoshPos hz
  have hγσ' : (γ:ℂ)^2 = 1+(σ:ℂ)^2 := by exact_mod_cast hγσ
  have ha' : a = (γ:ℂ)⁻¹ := by
    rw [← ha]; simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh, hs,
        hc]
  subst ha'
  have hσ0 : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hr : Complex.sqrt (1-((γ:ℂ)⁻¹)^2) = ((σ/γ:ℝ):ℂ) := by
    rw [← complexSqrt_ofReal_sq (by positivity : (0:ℝ) ≤ σ/γ)]
    congr 1
    push_cast
    field_simp
    linear_combination hγσ'
  rw [hr]
  push_cast
  funext j
  fin_cases j <;> simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh,
      hs, hc] <;>
    field_simp

/-- Table4.30.1, column6: all six entries with the stated real nonnegative branch. -/
@[dlmf 4.30.T1]
theorem hyperbolicFunctionVector_eq_of_coth_eq {z a : ℂ} (hz : IsSinhCoshPos z)
    (ha : hyperbolicFunctionVector z 5=a) :
    hyperbolicFunctionVector z = ![1/Complex.sqrt (a^2-1), a/Complex.sqrt (a^2-1), a⁻¹,
        Complex.sqrt (a^2-1),
        Complex.sqrt (a^2-1)/a, a] := by
  obtain ⟨σ, γ, hσ, hγ, hγσ, hs, hc⟩ := exists_sinh_cosh_pos_of_isSinhCoshPos hz
  have hγσ' : (γ:ℂ)^2 = 1+(σ:ℂ)^2 := by exact_mod_cast hγσ
  have ha' : a = (γ:ℂ)/σ := by
    rw [← ha]; simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh, hs,
        hc]
  subst ha'
  have hσ0 : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hr : Complex.sqrt (((γ:ℂ)/σ)^2-1) = ((1/σ:ℝ):ℂ) := by
    rw [← complexSqrt_ofReal_sq (by positivity : (0:ℝ) ≤ 1/σ)]
    congr 1
    push_cast
    field_simp
    linear_combination hγσ'
  rw [hr]
  push_cast
  funext j
  fin_cases j <;> simp [hyperbolicFunctionVector, csch, sech, coth, Complex.tanh_eq_sinh_div_cosh,
      hs, hc] <;>
    field_simp

/-- The map `(fun z : ℂ => Complex.sinh z/z)` tends to `(𝓝 1)` along `(𝓝[≠] 0)`. -/
@[dlmf 4.31.E1]
theorem sinh_div_limit  : Tendsto (fun z : ℂ => Complex.sinh z/z) (𝓝[≠] 0) (𝓝 1) := by
  simpa [slope_fun_def_field] using (Complex.hasDerivAt_sinh (0:ℂ)).tendsto_slope

/-- The map `(fun z : ℂ => Complex.tanh z/z)` tends to `(𝓝 1)` along `(𝓝[≠] 0)`. -/
@[dlmf 4.31.E2]
theorem tanh_div_limit  : Tendsto (fun z : ℂ => Complex.tanh z/z) (𝓝[≠] 0) (𝓝 1) := by
  have hd:HasDerivAt Complex.tanh (1:ℂ) 0 := by
    convert (Complex.hasDerivAt_sinh (0:ℂ)).div (Complex.hasDerivAt_cosh (0:ℂ)) (by simp) using 1
    · ext w; exact Complex.tanh_eq_sinh_div_cosh w
    · simp
  simpa [slope_fun_def_field,Complex.tanh] using hd.tendsto_slope

/-- The map `(fun z : ℂ => (Complex.cosh z-1)/z^2)` tends to `(𝓝 (1/2))` along `(𝓝[≠] 0)`. -/
@[dlmf 4.31.E3]
theorem cosh_sub_one_div_sq_limit  : Tendsto (fun z : ℂ => (Complex.cosh z-1)/z^2) (𝓝[≠] 0)
    (𝓝 (1/2)) := by
  have hd:HasDerivAt (fun z:ℂ=>Complex.sinh (z/2)) ((1:ℂ)/2) 0 := by
    simpa only [zero_div,Complex.cosh_zero,one_mul,Function.comp_def,id_eq] using
      (Complex.hasDerivAt_sinh ((0:ℂ)/2)).comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).div_const (2:ℂ))
  have hh:Tendsto (fun z:ℂ=>Complex.sinh (z/2)/z) (𝓝[≠] 0) (𝓝 ((1:ℂ)/2)) := by
    simpa [slope_fun_def_field] using hd.tendsto_slope
  have hlim:=(hh.pow 2).const_mul 2
  convert hlim using 1
  · ext z
    have hc:Complex.cosh z-1=2*Complex.sinh (z/2)^2 := by
      have h:=Complex.cosh_two_mul (z/2)
      rw [show (2:ℂ)*(z/2)=z by ring] at h
      linear_combination h+Complex.cosh_sq_sub_sinh_sq (z/2)
    rw [hc,div_pow]
    ring
  · norm_num

/-- Every finite entry of Table4.31.1; zeros at excluded pole entries are Lean totalizations, whose
meromorphic poles are asserted separately below. -/
@[dlmf 4.31.T1]
theorem hyperbolic_special_values  :
    hyperbolicFunctionVector 0 = ![0,1,0,0,1,0] ∧
    hyperbolicFunctionVector (π*I/2) = ![I,0,0,-I,0,0] ∧
    hyperbolicFunctionVector (π*I) = ![0,-1,0,0,-1,0] ∧
    hyperbolicFunctionVector (3*π*I/2) = ![-I,0,0,I,0,0] := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext j <;> fin_cases j <;>
    norm_num [hyperbolicFunctionVector,csch,sech,coth,Complex.tanh_eq_sinh_div_cosh,
      show (π:ℂ)*I/2=(π/2)*I by ring,
      show (3:ℂ)*π*I/2=(π+π/2)*I by ring,
      Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.sin_add,Complex.cos_add]

/-- A function with nonzero derivative at a point does not vanish on a punctured
neighbourhood of that point (isolated zeros of analytic functions). -/
private lemma eventually_ne_zero_of_hasDerivAt_ne_zero {f : ℂ → ℂ} {p c : ℂ} (ha : AnalyticAt ℂ f p)
    (hd : HasDerivAt f c p) (hc : c ≠ 0) : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h0 : HasDerivAt f 0 p := (hasDerivAt_const p (0:ℂ)).congr_of_eventuallyEq h
    exact hc (hd.unique h0)
  · exact h

/-- The norm of the reciprocal of a function tends to infinity at a zero, provided the function
is continuous there and does not vanish nearby. -/
private lemma tendsto_norm_inv_atTop_of_zero {f : ℂ → ℂ} {p : ℂ}
    (hf : ContinuousAt f p) (h0 : f p = 0)
    (hne : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0) : Tendsto (fun z => ‖(f z)⁻¹‖) (𝓝[≠] p) atTop := by
  have hn : Tendsto (fun z => ‖f z‖) (𝓝[≠] p) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (hf.norm.tendsto).mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
      simpa [h0] using this
    · filter_upwards [hne] with z hz
      exact norm_pos_iff.mpr hz
  exact (tendsto_inv_nhdsGT_zero.comp hn).congr (fun z => by simp [norm_inv])

/-- DLMF Table 4.31.1, the row `x → +∞` on the real line: `sinh x` and `cosh x` tend to `+∞`,
`tanh x` and `coth x` tend to `1`, and `csch x` and `sech x` tend to `0`. -/
@[dlmf 4.31.T1]
theorem hyperbolic_real_infinity  :
    Tendsto Real.sinh atTop atTop ∧ Tendsto Real.cosh atTop atTop ∧
    Tendsto Real.tanh atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => (Real.sinh x)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (Real.cosh x)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => Real.cosh x/Real.sinh x) atTop (𝓝 1) := by
  have hs : Tendsto Real.sinh atTop atTop :=
    tendsto_atTop_mono' atTop
        ((eventually_ge_atTop 0).mono fun x hx => Real.self_le_sinh_iff.mpr hx)
      tendsto_id
  have hc : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun x => (Real.sinh_lt_cosh x).le) hs
  have he : Tendsto (fun x:ℝ => Real.exp (-(2*x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have key : ∀ x, Real.tanh x = (1 - Real.exp (-(2*x)))/(1+Real.exp (-(2*x))) := by
    intro x
    rw [Real.tanh_eq]
    have h1 : Real.exp (-(2*x)) = Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2*Real.exp (-x)) * h2
  have ht : Tendsto Real.tanh atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub he |>.div (tendsto_const_nhds.add he)
        (by norm_num : (1:ℝ)+0 ≠ 0)
    simp only [sub_zero, add_zero, div_one] at this
    exact this.congr (fun x => (key x).symm)
  refine ⟨hs, hc, ht, hs.inv_tendsto_atTop, hc.inv_tendsto_atTop, ?_⟩
  have := ht.inv₀ one_ne_zero
  simp only [inv_one] at this
  exact this.congr (fun x => by simp [Real.tanh_eq_sinh_div_cosh, inv_div])

/-- DLMF Table 4.31.1, the poles at `z = kπi`: `|csch z|` and `|coth z|` tend to `∞` as `z → kπi`,
for every integer `k`. -/
@[dlmf 4.31.T1]
theorem hyperbolic_table_sinh_poles (k : ℤ) :
    Tendsto (fun z : ℂ => ‖csch z‖) (𝓝[≠] ((k:ℂ)*π*I)) atTop ∧
    Tendsto (fun z : ℂ => ‖coth z‖) (𝓝[≠] ((k:ℂ)*π*I)) atTop := by
  have hp : Complex.sinh ((k:ℂ)*π*I) = 0 := (sinh_zeros _).mpr ⟨k, rfl⟩
  have hne := eventually_ne_zero_of_hasDerivAt_ne_zero (Complex.differentiable_sinh.analyticAt _)
    (Complex.hasDerivAt_sinh ((k:ℂ)*π*I))
    (by intro h; have := Complex.cosh_sq_sub_sinh_sq ((k:ℂ)*π*I); rw [h, hp] at this;
        norm_num at this)
  have hinv := tendsto_norm_inv_atTop_of_zero Complex.continuous_sinh.continuousAt hp hne
  refine ⟨hinv, ?_⟩
  have hC : 0 < ‖Complex.cosh ((k:ℂ)*π*I)‖ := by
    rw [norm_pos_iff]; intro h
    have := Complex.cosh_sq_sub_sinh_sq ((k:ℂ)*π*I); rw [h, hp] at this; norm_num at this
  have hcl : Tendsto (fun z => ‖Complex.cosh z‖) (𝓝[≠] ((k:ℂ)*π*I))
      (𝓝 ‖Complex.cosh ((k:ℂ)*π*I)‖) :=
    (Complex.continuous_cosh.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
  exact (hcl.pos_mul_atTop hC hinv).congr (fun z => by simp [coth, div_eq_mul_inv])

/-- DLMF Table 4.31.1, the poles at `z = (k + 1/2)πi`: `|tanh z|` and `|sech z|` tend to `∞` as
`z → (k + 1/2)πi`, for every integer `k`. -/
@[dlmf 4.31.T1]
theorem hyperbolic_table_cosh_poles (k : ℤ) :
    Tendsto (fun z : ℂ => ‖Complex.tanh z‖) (𝓝[≠] (((k:ℂ)+1/2)*π*I)) atTop ∧
    Tendsto (fun z : ℂ => ‖sech z‖) (𝓝[≠] (((k:ℂ)+1/2)*π*I)) atTop := by
  have hp : Complex.cosh (((k:ℂ)+1/2)*π*I) = 0 := (cosh_zeros _).mpr ⟨k, rfl⟩
  have hS : Complex.sinh (((k:ℂ)+1/2)*π*I) ≠ 0 := by
    intro h; have := Complex.cosh_sq_sub_sinh_sq (((k:ℂ)+1/2)*π*I); rw [h, hp] at this;
        norm_num at this
  have hne := eventually_ne_zero_of_hasDerivAt_ne_zero (Complex.differentiable_cosh.analyticAt _)
    (Complex.hasDerivAt_cosh (((k:ℂ)+1/2)*π*I)) hS
  have hinv := tendsto_norm_inv_atTop_of_zero Complex.continuous_cosh.continuousAt hp hne
  refine ⟨?_, hinv⟩
  have hC : 0 < ‖Complex.sinh (((k:ℂ)+1/2)*π*I)‖ := norm_pos_iff.mpr hS
  have hcl : Tendsto (fun z => ‖Complex.sinh z‖) (𝓝[≠] (((k:ℂ)+1/2)*π*I))
      (𝓝 ‖Complex.sinh (((k:ℂ)+1/2)*π*I)‖) :=
    (Complex.continuous_sinh.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
  exact (hcl.pos_mul_atTop hC hinv).congr
    (fun z => by simp [Complex.tanh_eq_sinh_div_cosh, div_eq_mul_inv])

/-- A function vanishing at `0` with positive derivative on `(0,∞)` is positive there. -/
private lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hp : ∀ x, 0 < x → 0 < f' x) {x : ℝ}
    (hx : 0 < x) : 0 < f x := by
  have hm : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y hy).deriv]; exact hp y hy
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rwa [h0] at this

/-- The auxiliary numerator for the derivative of the Lazarević ratio is positive. -/
private lemma lazarevic_numerator_pos {x : ℝ} (hx : 0 < x) :
    0 < x * (3 + 2 * Real.sinh x ^ 2) - 3 * Real.sinh x * Real.cosh x := by
  have hg : ∀ t : ℝ, 0 < t → 0 < t * Real.cosh t - Real.sinh t := by
    intro t ht
    exact pos_of_hasDerivAt_pos (f := fun u => u * Real.cosh u - Real.sinh u)
      (f' := fun u => u * Real.sinh u) (by fun_prop) (by simp)
      (fun u _ => by
        have h := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
        exact h.congr_deriv (by simp only [id_eq]; ring))
      (fun u hu => mul_pos hu (Real.sinh_pos_iff.mpr hu)) ht
  exact pos_of_hasDerivAt_pos
      (f := fun u => u * (3 + 2 * Real.sinh u ^ 2) - 3 * Real.sinh u * Real.cosh u)
    (f' := fun u => 4 * Real.sinh u * (u * Real.cosh u - Real.sinh u))
    (by fun_prop) (by simp)
    (fun u _ => by
      have h := ((hasDerivAt_id u).mul
          ((Real.hasDerivAt_sinh u).pow 2 |>.const_mul 2 |>.const_add 3)).sub
        (((Real.hasDerivAt_sinh u).mul (Real.hasDerivAt_cosh u)).const_mul 3)
      have hh : 1 * (3 + 2 * Real.sinh u ^ 2) + u * (2 * (2 * Real.sinh u * Real.cosh u)) -
          3 * (Real.cosh u * Real.cosh u + Real.sinh u * Real.sinh u) =
          4 * Real.sinh u * (u * Real.cosh u - Real.sinh u) := by
        nlinarith [Real.cosh_sq_sub_sinh_sq u]
      simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by omega,
        pow_one] at h
      convert h.congr_deriv hh using 1
      funext t
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
      ring)
    (fun u hu => by have := hg u hu; have := Real.sinh_pos_iff.mpr hu; positivity) hx

/-- DLMF 4.32.1: `cosh x ≤ (sinh x / x)³` for every real `x`, with the value `1` of `sinh x / x` at
`x = 0`. -/
@[dlmf 4.32.E1]
theorem cosh_le_sinhc_cube (x : ℝ) : Real.cosh x ≤ (if x=0 then 1 else Real.sinh x/x)^3 := by
  let s : ℝ → ℝ := dslope Real.sinh 0
  have hs0 : s 0 = 1 := by simp [s, dslope_same, Real.deriv_sinh]
  have hseq : ∀ t : ℝ, t ≠ 0 → s t = Real.sinh t / t := by
    intro t ht
    simp [s, dslope_of_ne _ ht, slope_def_field]
  have hscont : Continuous s := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      exact continuousAt_dslope_same.mpr (Real.differentiable_sinh.differentiableAt)
    · exact (continuousAt_dslope_of_ne ht).mpr Real.continuous_sinh.continuousAt
  have hsne : ∀ t, s t ≠ 0 := by
    intro t
    by_cases ht : t = 0
    · simp [ht, hs0]
    · rw [hseq t ht]
      exact div_ne_zero (Real.sinh_ne_zero.mpr ht) ht
  let g : ℝ → ℝ := fun t => Real.cosh t / s t ^ 3
  have hgcont : Continuous g := by
    exact Real.continuous_cosh.div (hscont.pow 3) (fun t => pow_ne_zero 3 (hsne t))
  have hgzero : g 0 = 1 := by simp [g, hs0]
  have hgformula : ∀ t, t ≠ 0 → g t = t ^ 3 * Real.cosh t / Real.sinh t ^ 3 := by
    intro t ht
    dsimp only [g]
    rw [hseq t ht]
    field_simp
  have hgderiv : ∀ t, 0 < t → HasDerivAt g
      (-(t ^ 2 * (t * (3 + 2 * Real.sinh t ^ 2) - 3 * Real.sinh t * Real.cosh t)) /
        Real.sinh t ^ 4) t := by
    intro t ht
    have hn : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
    have hd := (((hasDerivAt_pow 3 t).mul (Real.hasDerivAt_cosh t)).div
      ((Real.hasDerivAt_sinh t).pow 3) (pow_ne_zero 3 hn))
    have he : (3 * t ^ 2 * Real.cosh t + t ^ 3 * Real.sinh t) * Real.sinh t ^ 3 -
        t ^ 3 * Real.cosh t * (3 * Real.sinh t ^ 2 * Real.cosh t) =
        -t ^ 2 * (t * (3 + 2 * Real.sinh t ^ 2) - 3 * Real.sinh t * Real.cosh t) *
          Real.sinh t ^ 2 := by
      linear_combination (-3 * t ^ 3 * Real.sinh t ^ 2) * (Real.cosh_sq_sub_sinh_sq t)
    have hd' : HasDerivAt (fun t => t ^ 3 * Real.cosh t / Real.sinh t ^ 3)
        (-(t ^ 2 * (t * (3 + 2 * Real.sinh t ^ 2) - 3 * Real.sinh t * Real.cosh t)) /
          Real.sinh t ^ 4) t := by
      simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat,
        show 3 - 1 = (2 : ℕ) by omega] at hd
      apply hd.congr_deriv
      rw [he]
      field_simp
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (show t ∈ {y : ℝ | y ≠ 0} from ht.ne')] with u hu
    exact hgformula u hu
  have hmono : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hgcont.continuousOn ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hgderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hgderiv t ht).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (sq_nonneg t) (lazarevic_numerator_pos ht).le))
          (pow_nonneg (Real.sinh_pos_iff.mpr ht).le _)
  have hpos : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ (if x=0 then 1 else Real.sinh x/x)^3 := by
    intro x hx
    have h := hmono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx) hx
    rw [hgzero] at h
    have heq : (if x=0 then 1 else Real.sinh x/x) = s x := by
      by_cases hx : x = 0 <;> simp [hx, hs0, hseq]
    rw [heq]
    have hdpos : 0 < s x ^ 3 := pow_pos (by
      by_cases h : x = 0
      · simp [h, hs0]
      · rw [hseq x h]; exact div_pos (Real.sinh_pos_iff.mpr (lt_of_le_of_ne hx (Ne.symm h)))
            (lt_of_le_of_ne hx (Ne.symm h))) _
    dsimp only [g] at h
    rw [div_le_iff₀ hdpos] at h
    linarith
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have h := hpos (-x) (neg_nonneg.mpr hx)
    simpa [Real.cosh_neg, Real.sinh_neg] using h

/-- `tanh x < x` and `x - x³/3 < tanh x` for `x > 0`. -/
private lemma tanh_bounds_of_pos {x : ℝ} (hx : 0 < x) :
    x - x^3/3 < Real.tanh x ∧ Real.tanh x < x := by
  have hc := Real.cosh_pos x
  -- sinh x < x cosh x
  have g := pos_of_hasDerivAt_pos (f := fun t => t*Real.cosh t - Real.sinh t)
    (f' := fun t => t*Real.sinh t) (by fun_prop) (by simp)
    (fun t _ => by
      have := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
      exact this.congr_deriv (by
        simp only [id_eq]
        ring))
    (fun t ht => mul_pos ht (Real.sinh_pos_iff.mpr ht)) hx
  have k := fun {y : ℝ} (hy : 0 < y) => pos_of_hasDerivAt_pos
    (f := fun t => t*Real.cosh t - (1-t^2/3)*Real.sinh t)
    (f' := fun t => t^2/3*Real.cosh t + 5*t/3*Real.sinh t) (by fun_prop) (by simp)
    (fun t _ => by
      have := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
        ((((hasDerivAt_pow 2 t).div_const 3).const_sub 1).mul (Real.hasDerivAt_sinh t))
      exact this.congr_deriv (by
        simp only [id_eq, Nat.cast_ofNat]
        ring))
    (fun t ht => by
      have := Real.cosh_pos t
      have := Real.sinh_pos_iff.mpr ht
      positivity) hy
  have h := pos_of_hasDerivAt_pos (f := fun t => Real.sinh t - (t-t^3/3)*Real.cosh t)
    (f' := fun t => t*(t*Real.cosh t - (1-t^2/3)*Real.sinh t)) (by fun_prop) (by simp)
    (fun t _ => by
      have := (Real.hasDerivAt_sinh t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3))).mul (Real.hasDerivAt_cosh t))
      exact this.congr_deriv (by
        simp only [id_eq, Pi.sub_apply, Nat.cast_ofNat]
        ring))
    (fun t ht => mul_pos ht (k ht)) hx
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · rw [lt_div_iff₀ hc]; linarith
  · rw [div_lt_iff₀ hc]; linarith

/-- DLMF 4.32.2: `sin x cos x < tanh x < x` for `x > 0`. -/
@[dlmf 4.32.E2]
theorem sin_cos_lt_tanh_lt {x : ℝ} (hx : 0<x) : Real.sin x*Real.cos x < Real.tanh x ∧
    Real.tanh x<x := by
  obtain ⟨h1, h2⟩ := tanh_bounds_of_pos hx
  refine ⟨?_, h2⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have hcos := Real.cos_bound (x := x) (by rw [abs_of_pos hx]; exact hx1)
    rw [abs_of_pos hx] at hcos
    have hc0 : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hs := (Real.sin_lt hx).le
    have hcub : Real.cos x ≤ 1 - x^2/2 + x^4*(5/96) := by
      have := (abs_le.mp hcos).2; linarith
    calc Real.sin x*Real.cos x ≤ x*Real.cos x := mul_le_mul_of_nonneg_right hs hc0
      _ ≤ x*(1 - x^2/2 + x^4*(5/96)) := mul_le_mul_of_nonneg_left hcub hx.le
      _ ≤ x - x^3/3 := by
          have e : x - x^3/3 - x*(1 - x^2/2 + x^4*(5/96)) = x^3*(1/6 - 5*x^2/96) := by ring
          have : 0 ≤ x^3*(1/6 - 5*x^2/96) := mul_nonneg (pow_pos hx 3).le (by nlinarith)
          linarith
      _ < Real.tanh x := h1
  · have hsc : Real.sin x*Real.cos x ≤ 1/2 := by
      nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]
    have ht : 1/2 < Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
      have he : 3 < Real.exp (2*x) := by
        have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2*x by linarith); nlinarith
      have hpos := Real.exp_pos (-x)
      have hmul : Real.exp x * Real.exp x = Real.exp (2*x) := by rw [← Real.exp_add]; ring_nf
      have hinv : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    linarith

/-- DLMF 4.32.3: `|cosh x - cosh y| ≥ |x - y| √(sinh x sinh y)` for `x, y > 0`. -/
@[dlmf 4.32.E3]
theorem cosh_sub_lower {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    |Real.cosh x-Real.cosh y| ≥ |x-y| *Real.sqrt (Real.sinh x*Real.sinh y) := by
  have hd : Real.cosh x - Real.cosh y = 2*Real.sinh ((x+y)/2)*Real.sinh ((x-y)/2) := by
    have h1 := Real.cosh_add ((x+y)/2) ((x-y)/2)
    have h2 := Real.cosh_sub ((x+y)/2) ((x-y)/2)
    rw [show (x+y)/2+(x-y)/2 = x by ring] at h1
    rw [show (x+y)/2-(x-y)/2 = y by ring] at h2
    rw [h1, h2]; ring
  have hsp : 0 < Real.sinh ((x+y)/2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsd : |x-y|/2 ≤ |Real.sinh ((x-y)/2)| := by
    rw [Real.abs_sinh, show |(x-y)/2| = |x-y|/2 by rw [abs_div, abs_two]]
    exact Real.self_le_sinh_iff.mpr (by positivity)
  have hprod : Real.sinh x*Real.sinh y ≤ Real.sinh ((x+y)/2)^2 := by
    have e1 : Real.sinh x*Real.sinh y = (Real.cosh (x+y) - Real.cosh (x-y))/2 := by
      rw [Real.cosh_add, Real.cosh_sub]; ring
    have e2 : Real.sinh ((x+y)/2)^2 = (Real.cosh (x+y) - 1)/2 := by
      have := Real.cosh_two_mul ((x+y)/2)
      rw [show 2*((x+y)/2) = x+y by ring] at this
      nlinarith [Real.cosh_sq ((x+y)/2)]
    rw [e1, e2]; linarith [Real.one_le_cosh (x-y)]
  have hsq : Real.sqrt (Real.sinh x*Real.sinh y) ≤ Real.sinh ((x+y)/2) := by
    rw [Real.sqrt_le_left hsp.le]
    exact hprod
  rw [hd, abs_mul, abs_mul, abs_two, abs_of_pos hsp, ge_iff_le]
  calc (|x-y|)*Real.sqrt (Real.sinh x*Real.sinh y) ≤ (|x-y|)*Real.sinh ((x+y)/2) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = 2*Real.sinh ((x+y)/2)*(|x-y|/2) := by ring
    _ ≤ 2*Real.sinh ((x+y)/2)*|Real.sinh ((x-y)/2)| := by gcongr

/-- DLMF 4.32.4: `arctan x ≤ (π/2) tanh x` for `x ≥ 0`. -/
@[dlmf 4.32.E4]
theorem arctan_le_tanh {x : ℝ} (hx : 0≤x) : Real.arctan x ≤ π/2*Real.tanh x := by
  have hs : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx
  have hm := Real.sin_arctan_strictMono.monotone hs
  have hc : Real.sqrt (1 + Real.sinh x ^ 2) = Real.cosh x := by
    have he : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq x]
    rw [he, Real.sqrt_sq_eq_abs, abs_of_pos (Real.cosh_pos x)]
  rw [Real.sin_arctan (Real.sinh x), hc, ← Real.tanh_eq_sinh_div_cosh] at hm
  have h := Real.mul_le_sin (Real.arctan_nonneg.mpr hx) (Real.arctan_lt_pi_div_two x).le
  have hh := mul_le_mul_of_nonneg_left (h.trans hm) (show 0 ≤ π / 2 by positivity)
  have he : π / 2 * (2 / π * Real.arctan x) = Real.arctan x := by
    field_simp
  rwa [he] at hh

end DLMF.Elementary
end
