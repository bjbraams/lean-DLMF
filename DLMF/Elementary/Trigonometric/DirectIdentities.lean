/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.Trigonometric
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMFMathlib.Analysis.Complex.TrigonometricProducts
import DLMFMathlib.NumberTheory.EulerNumbers
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.ExponentialBounds
public import DLMF.Elementary.Trigonometric.Inequalities

/-!
# Complex trigonometric functions: identities and products

This file proves the addition, multiple-angle and Cartesian identities, and products and partial
fractions of DLMF §§4.21–4.22, and defines the solution predicates of the differential equations
DLMF 4.20.10–4.20.11. The inequalities, the secant series and the general solutions of the
differential equations (DLMF §§4.18–4.20) live in `DLMF.Elementary.Trigonometric.Inequalities`.
The cosecant and secant, their reciprocal relations, zeros, poles and derivatives
are in `DLMF.Elementary.Basic.Trigonometric`.

## Main definitions

* `IsTrigEnergySolution`, `IsTrigRiccatiSolution`: the differential equations
  DLMF 4.20.10–4.20.11.

## Main results

* `sin_add_cos_phase`, `cot_add_sub`, `two_sin_mul_sin`, `sin_half_roots`, `cos_half_roots`,
  `tan_half_roots_and_ratios`: addition and half-angle identities (DLMF §4.21).
* `de_moivre_int`, `de_moivre_complex`: De Moivre's formula (DLMF 4.21.34).
* `norm_sin_explicit`, `norm_cos_explicit`, `norm_tan_explicit`: Cartesian moduli
  (DLMF 4.21.41–4.21.43).
* `cos_infinite_product`, `hasSum_csc_sq_partial_fraction`: DLMF 4.22.2 and 4.22.4.

## Implementation notes

Reciprocal functions are totalized at poles; identities that need finite values state the pole
exclusions. The logarithmic Bernoulli expansions are in
`DLMF.Elementary.Trigonometric.LogarithmicSeries`. The cosecant-square expansion uses Mathlib's
cotangent derivative, Eisenstein-series summability and dominated convergence for sums.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat

namespace DLMF.Elementary

/-- The defining condition of `IsTrigLinearSolution`. -/
theorem isTrigLinearSolution_iff (a : ℂ) (w : ℂ→ℂ) (U : Set ℂ) :
    IsTrigLinearSolution a w U ↔ ∀ z∈U,deriv (deriv w) z+a^2*w z=0 := Iff.rfl

/-- The trigonometric energy equation. -/
@[expose,
  dlmf 4.20.E10]
def IsTrigEnergySolution (a : ℂ) (w : ℂ→ℂ) (U : Set ℂ) : Prop :=
  ∀ z∈U,(deriv w z)^2+a^2*(w z)^2=1

/-- The defining condition of `IsTrigEnergySolution`. -/
theorem isTrigEnergySolution_iff (a : ℂ) (w : ℂ→ℂ) (U : Set ℂ) :
    IsTrigEnergySolution a w U ↔ ∀ z∈U,(deriv w z)^2+a^2*(w z)^2=1 := Iff.rfl

/-- The trigonometric Riccati equation, considered away from poles of solutions. -/
@[expose,
  dlmf 4.20.E11]
def IsTrigRiccatiSolution (a : ℂ) (w : ℂ→ℂ) (U : Set ℂ) : Prop :=
  ∀ z∈U,deriv w z-a^2*(w z)^2=1

/-- The defining condition of `IsTrigRiccatiSolution`. -/
theorem isTrigRiccatiSolution_iff (a : ℂ) (w : ℂ→ℂ) (U : Set ℂ) :
    IsTrigRiccatiSolution a w U ↔ ∀ z∈U,deriv w z-a^2*(w z)^2=1 := Iff.rfl

/-- DLMF 4.21.E1: sin add cos phase. -/
@[dlmf 4.21.E1]
theorem sin_add_cos_phase (u : ℂ) :
    Complex.sin u+Complex.cos u=(Real.sqrt 2:ℂ)*Complex.sin (u+π/4) ∧
    Complex.sin u-Complex.cos u=(Real.sqrt 2:ℂ)*Complex.sin (u-π/4) ∧
    Complex.sin u+Complex.cos u=(Real.sqrt 2:ℂ)*Complex.cos (u-π/4) ∧
    Complex.sin u-Complex.cos u= -(Real.sqrt 2:ℂ)*Complex.cos (u+π/4) := by
  have hs : Complex.sin ((Real.pi:ℂ)/4)=(Real.sqrt 2:ℂ)/2 := by exact_mod_cast Real.sin_pi_div_four
  have hc : Complex.cos ((Real.pi:ℂ)/4)=(Real.sqrt 2:ℂ)/2 := by exact_mod_cast Real.cos_pi_div_four
  have hr : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  rw [Complex.sin_add,Complex.sin_sub,Complex.cos_sub,Complex.cos_add,hs,hc]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -((Complex.sin u+Complex.cos u)/2)*hr
  · linear_combination -((Complex.sin u-Complex.cos u)/2)*hr
  · linear_combination -((Complex.sin u+Complex.cos u)/2)*hr
  · linear_combination -((Complex.sin u-Complex.cos u)/2)*hr

/-- DLMF 4.21.E5: cot add sub. -/
@[dlmf 4.21.E5]
theorem cot_add_sub {u v : ℂ} (hu : Complex.sin u≠0) (hv : Complex.sin v≠0) :
    Complex.cot (u+v)=(Complex.cot u*Complex.cot v-1)/(Complex.cot u+Complex.cot v) ∧
    Complex.cot (u-v)=(-Complex.cot u*Complex.cot v-1)/(Complex.cot u-Complex.cot v) := by
  have hAdd (a b : ℂ) (ha : Complex.sin a≠0) (hb : Complex.sin b≠0) :
      Complex.cot (a+b)=(Complex.cot a*Complex.cot b-1)/(Complex.cot a+Complex.cot b) := by
    unfold Complex.cot
    rw [Complex.sin_add,Complex.cos_add]
    field_simp
    ring
  refine ⟨hAdd u v hu hv,?_⟩
  have hn : Complex.sin (-v)≠0 := by simpa only [Complex.sin_neg,neg_ne_zero] using hv
  simpa [Complex.cot,Complex.cos_neg,Complex.sin_neg,sub_eq_add_neg,div_neg] using hAdd u (-v) hu hn

/-- DLMF 4.21.E10: tan add sub values. -/
@[dlmf 4.21.E10]
theorem tan_add_sub_values {u v : ℂ} (hu : Complex.cos u≠0) (hv : Complex.cos v≠0) :
    Complex.tan u+Complex.tan v=Complex.sin (u+v)/(Complex.cos u*Complex.cos v) ∧
    Complex.tan u-Complex.tan v=Complex.sin (u-v)/(Complex.cos u*Complex.cos v) := by
  constructor
  · rw [Complex.tan_eq_sin_div_cos,Complex.tan_eq_sin_div_cos,Complex.sin_add]
    field_simp
  · rw [Complex.tan_eq_sin_div_cos,Complex.tan_eq_sin_div_cos,Complex.sin_sub]
    field_simp

/-- DLMF 4.21.E11: cot add sub values. -/
@[dlmf 4.21.E11]
theorem cot_add_sub_values {u v : ℂ} (hu : Complex.sin u≠0) (hv : Complex.sin v≠0) :
    Complex.cot u+Complex.cot v=Complex.sin (v+u)/(Complex.sin u*Complex.sin v) ∧
    Complex.cot u-Complex.cot v=Complex.sin (v-u)/(Complex.sin u*Complex.sin v) := by
  constructor
  · rw [Complex.cot,Complex.cot,Complex.sin_add]
    field_simp
  · rw [Complex.cot,Complex.cot,Complex.sin_sub]
    field_simp

/-- DLMF 4.21.E15: two sin mul sin. -/
@[dlmf 4.21.E15]
theorem two_sin_mul_sin (u v : ℂ) : 2*Complex.sin u*Complex.sin v=Complex.cos
    (u-v)-Complex.cos (u+v) := by
  rw [Complex.cos_sub,Complex.cos_add]
  ring

/-- DLMF 4.21.E16: two cos mul cos. -/
@[dlmf 4.21.E16]
theorem two_cos_mul_cos (u v : ℂ) : 2*Complex.cos u*Complex.cos v=Complex.cos
    (u-v)+Complex.cos (u+v) := by
  rw [Complex.cos_sub,Complex.cos_add]
  ring

/-- DLMF 4.21.E17: two sin mul cos. -/
@[dlmf 4.21.E17]
theorem two_sin_mul_cos (u v : ℂ) : 2*Complex.sin u*Complex.cos v=Complex.sin
    (u-v)+Complex.sin (u+v) := by
  rw [Complex.sin_sub,Complex.sin_add]
  ring

/-- DLMF 4.21.E18: sin sq sub sin sq. -/
@[dlmf 4.21.E18]
theorem sin_sq_sub_sin_sq (u v : ℂ) : (Complex.sin u)^2-(Complex.sin v)^2=Complex.sin
    (u+v)*Complex.sin (u-v) := by
  rw [Complex.sin_add,Complex.sin_sub]
  linear_combination -(Complex.sin u)^2*(Complex.sin_sq_add_cos_sq v)+
    (Complex.sin v)^2*(Complex.sin_sq_add_cos_sq u)

/-- DLMF 4.21.E19: cos sq sub cos sq. -/
@[dlmf 4.21.E19]
theorem cos_sq_sub_cos_sq (u v : ℂ) : (Complex.cos u)^2-(Complex.cos v)^2=
    -Complex.sin (u+v)*Complex.sin (u-v) := by
  rw [Complex.cos_sq',Complex.cos_sq']
  linear_combination -(sin_sq_sub_sin_sq u v)

/-- DLMF 4.21.E20: cos sq sub sin sq. -/
@[dlmf 4.21.E20]
theorem cos_sq_sub_sin_sq (u v : ℂ) : (Complex.cos u)^2-(Complex.sin v)^2=Complex.cos
    (u+v)*Complex.cos (u-v) := by
  rw [Complex.cos_add,Complex.cos_sub]
  linear_combination -(Complex.cos u)^2*(Complex.sin_sq_add_cos_sq v)+
    (Complex.sin v)^2*(Complex.sin_sq_add_cos_sq u)

/-- DLMF 4.21.E21: sin half roots. -/
@[dlmf 4.21.E21]
theorem sin_half_roots (z : ℂ) : Complex.sin (z/2)=Complex.sqrt ((1-Complex.cos z)/2) ∨
    Complex.sin (z/2)= -Complex.sqrt ((1-Complex.cos z)/2) := by
  apply (sq_eq_sq_iff_eq_or_eq_neg).mp
  rw [Complex.sq_sqrt]
  have h := Complex.cos_two_mul_eq_one_sub (z/2)
  rw [show (2:ℂ)*(z/2)=z by ring] at h
  linear_combination h/2

/-- DLMF 4.21.E22: cos half roots. -/
@[dlmf 4.21.E22]
theorem cos_half_roots (z : ℂ) : Complex.cos (z/2)=Complex.sqrt ((1+Complex.cos z)/2) ∨
    Complex.cos (z/2)= -Complex.sqrt ((1+Complex.cos z)/2) := by
  apply (sq_eq_sq_iff_eq_or_eq_neg).mp
  rw [Complex.sq_sqrt]
  have h := Complex.cos_two_mul (z/2)
  rw [show (2:ℂ)*(z/2)=z by ring] at h
  linear_combination -h/2

/-- DLMF 4.21.E23: tan half roots and ratios. -/
@[dlmf 4.21.E23]
theorem tan_half_roots_and_ratios {z : ℂ} (hs : Complex.sin z≠0) :
    (Complex.tan (z/2)=Complex.sqrt ((1-Complex.cos z)/(1+Complex.cos z)) ∨
      Complex.tan (z/2)= -Complex.sqrt ((1-Complex.cos z)/(1+Complex.cos z))) ∧
    Complex.tan (z/2)=(1-Complex.cos z)/Complex.sin z ∧
    Complex.tan (z/2)=Complex.sin z/(1+Complex.cos z) := by
  have hsin : Complex.sin z=2*Complex.sin (z/2)*Complex.cos (z/2) := by
    rw [← Complex.sin_two_mul,show (2:ℂ)*(z/2)=z by ring]
  have hcos : Complex.cos z=2*(Complex.cos (z/2))^2-1 := by
    rw [← Complex.cos_two_mul,show (2:ℂ)*(z/2)=z by ring]
  have hc : Complex.cos (z/2)≠0 := by intro h; apply hs; simp [hsin,h]
  have hp : 1+Complex.cos z≠0 := by
    rw [hcos]
    convert mul_ne_zero (two_ne_zero : (2:ℂ)≠0) (pow_ne_zero 2 hc) using 1; ring
  have hcircle:=Complex.sin_sq_add_cos_sq (z/2)
  have hr1 : Complex.tan (z/2)=(1-Complex.cos z)/Complex.sin z := by
    rw [Complex.tan]
    field_simp [hc,hs]
    rw [hsin,hcos]
    linear_combination 2*Complex.cos (z/2)*hcircle
  have hr2 : Complex.tan (z/2)=Complex.sin z/(1+Complex.cos z) := by
    rw [Complex.tan]
    field_simp [hc,hp]
    rw [hsin,hcos]
    ring
  refine ⟨?_,hr1,hr2⟩
  apply (sq_eq_sq_iff_eq_or_eq_neg).mp
  rw [Complex.sq_sqrt,Complex.tan]
  field_simp [hc,hp]
  rw [hcos]
  linear_combination 2*(Complex.cos (z/2))^2*hcircle

/-- DLMF 4.21.E27: sin double tan. -/
@[dlmf 4.21.E27]
theorem sin_double_tan {z : ℂ} (hc : Complex.cos z≠0) :
    Complex.sin (2*z)=2*Complex.tan z/(1+(Complex.tan z)^2) := by
  unfold Complex.tan
  rw [Complex.sin_two_mul]
  field_simp
  linear_combination (Complex.sin z)*(Complex.sin_sq_add_cos_sq z)

/-- DLMF 4.21.E28: cos double tan. -/
@[dlmf 4.21.E28]
theorem cos_double_tan {z : ℂ} (hc : Complex.cos z≠0) :
    Complex.cos (2*z)=(1-(Complex.tan z)^2)/(1+(Complex.tan z)^2) := by
  unfold Complex.tan
  rw [Complex.cos_two_mul']
  field_simp
  linear_combination ((Complex.cos z)^2-(Complex.sin z)^2)*(Complex.sin_sq_add_cos_sq z)

/-- DLMF 4.21.E29: tan double cot. -/
@[dlmf 4.21.E29]
theorem tan_double_cot {z : ℂ} (hs : Complex.sin z≠0) (hc : Complex.cos z≠0) :
    Complex.tan (2*z)=2*Complex.cot z/((Complex.cot z)^2-1) ∧
    Complex.tan (2*z)=2/(Complex.cot z-Complex.tan z) := by
  have ht : Complex.tan z≠0 := div_ne_zero hs hc
  rw [Complex.tan_two_mul,cot_eq_inv_tan]
  constructor <;> field_simp [ht]

/-- DLMF 4.21.E32: sin quadruple. -/
@[dlmf 4.21.E32]
theorem sin_quadruple (z : ℂ) :
    Complex.sin (4*z)=8*(Complex.cos z)^3*Complex.sin z-4*Complex.cos z*Complex.sin z := by
  rw [show (4:ℂ)*z=2*(2*z) by ring,Complex.sin_two_mul,Complex.sin_two_mul,Complex.cos_two_mul]
  ring

/-- DLMF 4.21.E33: cos quadruple. -/
@[dlmf 4.21.E33]
theorem cos_quadruple (z : ℂ) :
    Complex.cos (4*z)=8*(Complex.cos z)^4-8*(Complex.cos z)^2+1 := by
  rw [show (4:ℂ)*z=2*(2*z) by ring,Complex.cos_two_mul,Complex.cos_two_mul]
  ring

/-- DLMF 4.21.E34: de moivre int. -/
@[dlmf 4.21.E34]
theorem de_moivre_int (z : ℂ) (n : ℤ) :
    Complex.cos (n*z)+I*Complex.sin (n*z)=(Complex.cos z+I*Complex.sin z)^n := by
  rw [mul_comm I,← Complex.exp_mul_I,mul_assoc,Complex.exp_int_mul]
  rw [mul_comm I,← Complex.exp_mul_I]

/-- Complex De Moivre formula with the precise principal logarithm strip convention. -/
@[dlmf 4.21]
theorem de_moivre_complex {z : ℂ} (hlo : -π<z.re) (hhi : z.re≤π) (n : ℂ) :
    Complex.cos (n*z)+I*Complex.sin (n*z)=(Complex.cos z+I*Complex.sin z)^n := by
  rw [mul_comm I,← Complex.exp_mul_I,mul_comm I,← Complex.exp_mul_I]
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),Complex.log_exp]
  · congr 1; ring
  · simpa using hlo
  · simpa using hhi

/-- Factorization of `x^n-y^n` over the powers of a primitive root of unity, indexed by `range n`.
-/
private lemma pow_sub_pow_eq_prod_range_sub_primitiveRoot_mul {ζ : ℂ} {n : ℕ} (hn : 0<n)
    (h : IsPrimitiveRoot ζ n)
    (x y : ℂ) : x^n-y^n = ∏ k∈Finset.range n, (x-ζ^k*y) := by
  classical
  rw [h.pow_sub_pow_eq_prod_sub_mul x y hn]
  have hinj : Set.InjOn (fun k : ℕ => ζ^k) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    exact h.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have himg : (Finset.range n).image (fun k : ℕ => ζ^k) = Polynomial.nthRootsFinset n (1:ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
      rw [Polynomial.mem_nthRootsFinset hn]
      rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.prod_image hinj]

/-- DLMF 4.21.E35: sin multiple product. -/
@[dlmf 4.21.E35]
theorem sin_multiple_product (z : ℂ) {n : ℕ} (hn : 0<n) :
    Complex.sin (n*z)=2^(n-1)*∏ k∈Finset.range n,Complex.sin (z+k*π/n) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set ζ := Complex.exp (2*π*I/n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  set u := Complex.exp (2*z*I)
  have hs : ∀ k : ℕ, Complex.sin (z+k*π/n) =
      Complex.exp (-(z*I)) * Complex.exp (-(π*I/n))^k * ((-1)*(1-ζ^k*u)/(2*I)) := by
    intro k
    set E := Complex.exp ((z+k*π/n)*I)
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have h1 : Complex.exp (-(z*I)) * Complex.exp (-(π*I/n))^k = E⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]; congr 1; field_simp; ring
    have h2 : ζ^k*u = E^2 := by
      simp only [ζ, u, E]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1;
          field_simp; ring
    have h3 : Complex.exp (-((z+k*π/n)*I)) = E⁻¹ := Complex.exp_neg _
    rw [Complex.sin, neg_mul, h3, h1, h2, show Complex.exp ((z+k*π/n)*I) = E from rfl]
    field_simp
    linear_combination (1 - E^2)*Complex.I_sq
  simp_rw [hs]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  have hprod : ∏ k∈Finset.range n, (1-ζ^k*u) = 1-u^n := by
    rw [← pow_sub_pow_eq_prod_range_sub_primitiveRoot_mul hn hζ, one_pow]
  rw [hprod]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hS : ((∑ i ∈ Finset.range (m+1), i : ℕ) : ℂ) = (m+1)*m/2 := by
    have := Finset.sum_range_id_mul_two (m+1)
    rw [Nat.add_sub_cancel] at this
    have h' : ((∑ i ∈ Finset.range (m+1), i : ℕ) : ℂ) * 2 = (m+1)*m := by exact_mod_cast this
    linear_combination h'/2
  have hP : Complex.exp (-(π*I/((m+1:ℕ):ℂ)))^(∑ i ∈ Finset.range (m+1), i) = (-I)^m := by
    rw [← Complex.exp_nat_mul, hS]
    rw [show (m+1:ℂ)*m/2*(-(π*I/((m+1:ℕ):ℂ))) = m*(-(π/2*I)) by push_cast; field_simp,
      Complex.exp_nat_mul, show -(π/2*I) = -((π/2:ℂ)*I) by ring, Complex.exp_neg,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hP, Nat.add_sub_cancel]
  set F := Complex.exp (((m+1:ℕ):ℂ)*z*I)
  have hF0 : F ≠ 0 := Complex.exp_ne_zero _
  have hF1 : Complex.exp (-(z*I))^(m+1) = F⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
  have hF2 : u^(m+1) = F^2 := by
    simp only [u, F]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; ring
  have hF3 : Complex.sin (((m+1:ℕ):ℂ)*z) = (F⁻¹ - F)*I/2 := by
    rw [Complex.sin, ← Complex.exp_neg]; simp only [F]; ring_nf
  rw [hF1, hF2, hF3, neg_pow, mul_pow, pow_succ (-1:ℂ), pow_succ I, pow_succ (2:ℂ)]
  have hm : ((-1:ℂ)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hIm : I^m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h2m : (2:ℂ)^m ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  linear_combination (1-F^2)*Complex.I_sq + (1-F^2)*hm

/-- DLMF 4.21.E36: tan half substitution. -/
@[dlmf 4.21.E36]
theorem tan_half_substitution {z : ℂ} (hz : Complex.cos (z/2)≠0) :
    Complex.sin z=2*Complex.tan (z/2)/(1+(Complex.tan (z/2))^2) ∧
    Complex.cos z=(1-(Complex.tan (z/2))^2)/(1+(Complex.tan (z/2))^2) ∧
    HasDerivAt (fun w : ℂ => Complex.tan (w/2)) ((1+(Complex.tan (z/2))^2)/2) z := by
  have hsin := sin_double_tan hz
  have hcos := cos_double_tan hz
  rw [show (2:ℂ)*(z/2)=z by ring] at hsin hcos
  refine ⟨hsin,hcos,?_⟩
  have hd:=(Complex.hasDerivAt_tan hz).comp z ((hasDerivAt_id z).div_const 2)
  convert hd using 1
  · rfl
  · rw [Complex.tan]
    field_simp
    linear_combination (Complex.sin_sq_add_cos_sq (z/2))

/-- DLMF 4.21.E40: cot real imag. -/
@[dlmf 4.21.E40]
theorem cot_real_imag {z : ℂ} (hz : Complex.sin z≠0) :
    Complex.cot z=((Real.sin (2*z.re):ℂ)-I*Real.sinh (2*z.im))/
      ((Real.cosh (2*z.im):ℂ)-Real.cos (2*z.re)) := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, z = x + y*I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
  have hre : ((x:ℂ) + y*I).re = x := by simp
  have him : ((x:ℂ) + y*I).im = y := by simp
  rw [hre, him]
  have hD : (Real.cosh (2*y):ℂ)-Real.cos (2*x) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    intro h0
    have h0' : Real.cosh (2*y) - Real.cos (2*x) = 0 := by exact_mod_cast h0
    rw [Real.cosh_two_mul, Real.cos_two_mul, Real.cosh_sq] at h0'
    have h2 := Real.sin_sq_add_cos_sq x
    have hs : Real.sinh y = 0 := by nlinarith [sq_nonneg (Real.sinh y), sq_nonneg (Real.sin x)]
    have hsx : Real.sin x = 0 := by nlinarith [sq_nonneg (Real.sinh y), sq_nonneg (Real.sin x)]
    rw [Real.sinh_eq_zero] at hs
    apply hz
    rw [hs]; simp [← Complex.ofReal_sin, hsx]
  rw [Complex.cot, div_eq_div_iff hz hD]
  push_cast
  rw [Complex.sin_two_mul, Complex.cos_two_mul, Complex.sinh_two_mul, Complex.cosh_two_mul,
    Complex.cos_add_mul_I, Complex.sin_add_mul_I]
  have h1 := Complex.sin_sq_add_cos_sq (x:ℂ)
  have h2 := Complex.cosh_sq_sub_sinh_sq (y:ℂ)
  linear_combination (-(2:ℂ)*Complex.cosh y*Complex.cos x) * h1 +
    (Complex.cosh y*Complex.cos x + Complex.sinh y*I*Complex.sin x) * h2 +
    (2*Complex.cosh y*Complex.sinh y^2*Complex.cos x) * Complex.I_sq

/-- DLMF 4.21.E41: norm sin explicit. -/
@[dlmf 4.21.E41]
theorem norm_sin_explicit (z : ℂ) :
    ‖Complex.sin z‖=Real.sqrt ((Real.sin z.re)^2+(Real.sinh z.im)^2) ∧
    ‖Complex.sin z‖=Real.sqrt ((Real.cosh (2*z.im)-Real.cos (2*z.re))/2) := by
  have h : ‖Complex.sin z‖=Real.sqrt ((Real.sin z.re)^2+(Real.sinh z.im)^2) := by
    rw [← Trigonometric.norm_sq_sin,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨h,?_⟩
  rw [h]
  congr 1
  rw [Real.cosh_two_mul,Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq z.re,Real.cosh_sq_sub_sinh_sq z.im]

/-- DLMF 4.21.E42: norm cos explicit. -/
@[dlmf 4.21.E42]
theorem norm_cos_explicit (z : ℂ) :
    ‖Complex.cos z‖=Real.sqrt ((Real.cos z.re)^2+(Real.sinh z.im)^2) ∧
    ‖Complex.cos z‖=Real.sqrt ((Real.cosh (2*z.im)+Real.cos (2*z.re))/2) := by
  have h : ‖Complex.cos z‖=Real.sqrt ((Real.cos z.re)^2+(Real.sinh z.im)^2) := by
    rw [← Trigonometric.norm_sq_cos,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨h,?_⟩
  rw [h]
  congr 1
  rw [Real.cosh_two_mul,Real.cos_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq z.im]

/-- DLMF 4.21.E43: norm tan explicit. -/
@[dlmf 4.21.E43]
theorem norm_tan_explicit {z : ℂ} :
    ‖Complex.tan z‖=Real.sqrt ((Real.cosh (2*z.im)-Real.cos (2*z.re))/
      (Real.cosh (2*z.im)+Real.cos (2*z.re))) := by
  have hp : 0≤(Real.cosh (2*z.im)-Real.cos (2*z.re))/2 := by
    rw [Real.cosh_two_mul,Real.cos_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq z.im,Real.sin_sq_add_cos_sq z.re,
      sq_nonneg (Real.sin z.re),sq_nonneg (Real.sinh z.im)]
  rw [Complex.tan,norm_div,(norm_sin_explicit z).2,(norm_cos_explicit z).2,← Real.sqrt_div hp]
  congr 1
  exact div_div_div_cancel_right₀ (two_ne_zero : (2:ℝ)≠0) _ _

/-- DLMF 4.22.E2: cos infinite product. -/
@[dlmf 4.22.E2]
theorem cos_infinite_product (z : ℂ) :
    Tendsto (fun N : ℕ => ∏ n∈Finset.range N,
      (1-4*z^2/(((2*n+1:ℕ):ℂ)^2*(π:ℂ)^2))) atTop (𝓝 (Complex.cos z)) := by
  have h := (Complex.hasProd_cosh_product (Complex.I * z)).tendsto_prod_nat
  convert h using 1
  · funext N
    apply Finset.prod_congr rfl
    intro n hn
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  · rw [mul_comm Complex.I z, Complex.cosh_mul_I]

/-- The reciprocal-square lattice sum on the upper half-plane, from Mathlib’s cotangent
derivative. -/
private lemma cscSq_tsum_upperHalfPlane {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (∑' n : ℤ, 1 / (z + n) ^ 2) = (π : ℂ) ^ 2 / Complex.sin (π * z) ^ 2 := by
  have hzsin : Complex.sin (π * z) ≠ 0 := by
    have := UpperHalfPlane.coe_mem_integerComplement ⟨z, hz⟩
    exact sin_pi_mul_ne_zero this
  have hd : HasDerivAt (fun w : ℂ => (π : ℂ) * Complex.cot (π * w))
      (-(π : ℂ) ^ 2 / Complex.sin (π * z) ^ 2) z := by
    have hcos := (Complex.hasDerivAt_cos (π * z)).comp z ((hasDerivAt_id z).const_mul (π : ℂ))
    have hsin := (Complex.hasDerivAt_sin (π * z)).comp z ((hasDerivAt_id z).const_mul (π : ℂ))
    have hh := (hcos.div hsin hzsin).const_mul (π : ℂ)
    simp only [Function.comp_apply, mul_one] at hh
    have htrig := Complex.sin_sq_add_cos_sq (π * z)
    convert hh using 1
    · funext w; simp [Complex.cot]
    · field_simp
      linear_combination htrig
  have hh := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) (by omega) hz
  rw [iteratedDerivWithin_one,
    derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz, hd.deriv] at hh
  norm_num at hh
  simpa [one_div, neg_div] using (congrArg Neg.neg hh).symm

/-- The reciprocal-square lattice sum extends to the real axis by dominated convergence. -/
private lemma cscSq_tsum_closedUpperHalfPlane {z : ℂ} (hz : z ∈ Complex.integerComplement)
    (him : 0 ≤ z.im) :
    (∑' n : ℤ, 1 / (z + n) ^ 2) = (π : ℂ) ^ 2 / Complex.sin (π * z) ^ 2 := by
  have hsin : Complex.sin (π * z) ≠ 0 := sin_pi_mul_ne_zero hz
  have hzn : ∀ n : ℤ, z + n ≠ 0 := fun n => integerComplement_add_ne_zero hz n
  have hsum : Summable (fun n : ℤ => ‖1 / (z + n) ^ 2‖) := by
    have hh := (EisensteinSeries.linear_right_summable z 1 (k := 2) (by norm_num)).norm
    simpa only [Int.cast_one, one_mul, zpow_ofNat, one_div] using hh
  let f : ℝ → ℤ → ℂ := fun t n => 1 / (z + n + t * I) ^ 2
  have hlim : Tendsto (fun t : ℝ => ∑' n : ℤ, f t n) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, 1 / (z + n) ^ 2)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro n
      have hcts : ContinuousAt (fun t : ℝ => 1 / (z + n + t * I) ^ 2) 0 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        simpa using pow_ne_zero 2 (hzn n)
      simpa [f] using hcts.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht n
      have ht : 0 < t := ht
      have hnorm : ‖z + n‖ ≤ ‖z + n + t * I‖ := by
        have h1 : ‖z + n‖ ^ 2 = (z.re + n) ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm]; simp [Complex.normSq_apply, pow_two]
        have h2 : ‖z + n + t * I‖ ^ 2 = (z.re + n) ^ 2 + (z.im + t) ^ 2 := by
          rw [Complex.sq_norm]; simp [Complex.normSq_apply, pow_two]
        nlinarith [norm_nonneg (z + n), norm_nonneg (z + n + t * I)]
      simp only [f, norm_div, norm_one, norm_pow]
      exact one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr (hzn n)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  have hs : Tendsto (fun t : ℝ => (π : ℂ) ^ 2 / Complex.sin (π * (z + t * I)) ^ 2)
      (𝓝[>] 0) (𝓝 ((π : ℂ) ^ 2 / Complex.sin (π * z) ^ 2)) := by
    have hc : ContinuousAt (fun t : ℝ => (π : ℂ) ^ 2 / Complex.sin (π * (z + t * I)) ^ 2) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simpa using pow_ne_zero 2 hsin
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have he : (fun t : ℝ => ∑' n : ℤ, f t n) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => (π : ℂ) ^ 2 / Complex.sin (π * (z + t * I)) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have ht' : z + t * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (z + t * I).im
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      linarith
    simpa [f, add_assoc, add_comm, add_left_comm] using (cscSq_tsum_upperHalfPlane ht')
  exact tendsto_nhds_unique (hlim.congr' he) hs

/-- Reflection extends the reciprocal-square lattice sum to the full complement of the integers. -/
private lemma cscSq_tsum_integerComplement {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (∑' n : ℤ, 1 / (z + n) ^ 2) = (π : ℂ) ^ 2 / Complex.sin (π * z) ^ 2 := by
  rcases le_total 0 z.im with h | h
  · exact cscSq_tsum_closedUpperHalfPlane hz h
  · have hz' : -z ∈ Complex.integerComplement := by
      rintro ⟨n, hn⟩
      apply hz
      refine ⟨-n, ?_⟩
      push_cast
      simpa using congrArg Neg.neg hn
    have hs := cscSq_tsum_closedUpperHalfPlane hz' (by simpa using neg_nonneg.mpr h)
    have he : (∑' n : ℤ, 1 / (-z + n) ^ 2) = ∑' n : ℤ, 1 / (z + n) ^ 2 := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => 1 / (-z + n) ^ 2)]
      congr 1
      funext n
      simp only [Equiv.neg_apply, Int.cast_neg]
      rw [show -z + -(n : ℂ) = -(z + n) by ring, neg_sq]
    rw [he, show (π : ℂ) * -z = -(π * z) by ring, Complex.sin_neg, neg_sq] at hs
    exact hs

/-- DLMF 4.22.E4: hasSum csc sq partial fraction. -/
@[dlmf 4.22.E4]
theorem hasSum_csc_sq_partial_fraction {z : ℂ} (hz : Complex.sin z≠0) :
    HasSum (fun n : ℤ => 1/(z-n*π)^2) ((csc z)^2) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : z / π ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    apply hz
    have he : z = (n : ℂ) * π := by
      have h := congrArg (fun w : ℂ => w * π) hn
      field_simp at h
      exact h.symm
    rw [he, Complex.sin_int_mul_pi]
  have hh : HasSum (fun n : ℤ => 1 / (z / π + n) ^ 2)
      ((π : ℂ) ^ 2 / Complex.sin (π * (z / π)) ^ 2) := by
    rw [← cscSq_tsum_integerComplement hw]
    have h := EisensteinSeries.linear_right_summable (z / π) 1 (k := 2) (by norm_num)
    apply Summable.hasSum
    simpa only [Int.cast_one, one_mul, zpow_ofNat, one_div] using h
  have h := ((Equiv.neg ℤ).hasSum_iff.mpr hh).mul_left ((π : ℂ) ^ 2)⁻¹
  convert h using 1
  · funext n
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
    field_simp
    ring
  · rw [show (π : ℂ) * (z / π) = z by field_simp]
    simp only [DLMF.Elementary.csc, inv_pow]
    field_simp

end DLMF.Elementary
end
