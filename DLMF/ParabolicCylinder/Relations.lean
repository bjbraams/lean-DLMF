/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.ErrorFunctions.Basic.Functions
public import DLMF.Confluent.Basic.Whittaker
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import DLMF.ErrorFunctions.Repeated
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMF.ParabolicCylinder.WronskiansAndConnections
import DLMF.ParabolicCylinder.EquationAndIntegrals
import DLMF.ErrorFunctions.AnalyticProperties
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.ParabolicCylinder.Basic.Weber
import DLMF.Bessel.Basic.SecondKind
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Order.Interval.Finset.Box
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import DLMFMathlib.Analysis.SpecialFunctions.Pow.HalfPowersAndRays

/-!
# Special cases, relations to other functions and addition theorems

This file treats the special cases of the parabolic cylinder functions at half-integral
parameters, their relations to Dawson's integral, Bessel, Kummer and Whittaker functions
(DLMF §12.7), and the addition theorems of DLMF §12.13.

## Main definitions

* `hhFunction`: the repeated Gaussian tail integral `Hh_n(z) = ∫₀^∞ tⁿ/n! e^{-(z+t)²/2} dt`
  (DLMF 12.7.7); the index `-1` denotes the Gaussian itself.

## Main results

* `parabolicCylinderV_nat_add_half`, `parabolicCylinderV_neg_half`,
  `parabolicCylinderU_nat_add_half_deriv`: the special cases DLMF 12.7.3, 12.7.4 and 12.7.6.
* `parabolicCylinderU_hh`: `U(n + 1/2, z)` in terms of `Hh_n` (DLMF 12.7.7).
* `parabolicCylinderU_neg_two_eq_besselK`, `parabolicCylinderU_neg_one_eq_besselK`,
  `parabolicCylinderU_zero_eq_sqrt_mul_besselK`,
  `parabolicCylinderU_one_eq_besselK`: the Bessel-function cases DLMF 12.7.8–12.7.11.
* `parabolicCylinderU_kummerU_odd`, `parabolicCylinderU_whittaker`: `U(a,z)` in terms of Kummer's
  `U` and Whittaker's `W` (DLMF 12.7.14).
* `hasSum_parabolicCylinderU_add_sub`, `hasSum_parabolicCylinderU_add_add`,
  `hasSum_parabolicCylinderV_add_sub`,
  `hasSum_parabolicCylinderV_add_add`: the addition theorems DLMF 12.13.1–12.13.4.
* `parabolicCylinderU_rotational_addition`: the rotational addition theorem DLMF 12.13.5, with
  the factor `(cos t)^{-a-1/2}` that the DLMF display omits.

## Implementation notes

The Bessel-function cases use principal branches in the right half-plane; continuation
elsewhere inherits the logarithm of `z²`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Confluent

open DLMF.Bessel

/-- DLMF 12.7.3: `V(n + 1/2, z) = √(2/π) e^{z²/4} (-i)ⁿ Hₙ(iz)`, with the physicists' Hermite
polynomial. -/
@[dlmf 12.7.E3]
theorem parabolicCylinderV_nat_add_half (n : ℕ) (z : ℂ) :
    parabolicCylinderV (n+1/2) z=(Real.sqrt (2/π):ℂ)*exp (z^2/4)*(-I)^n*Polynomial.aeval (I*z)
        (Polynomial.hermite n) := by
  rw [parabolicCylinderV_eq_mul_I]
  rw [show (1/2:ℂ)-(n+1/2)=-(n:ℂ) by ring, Gamma_neg_nat_eq_zero]
  simp only [div_zero, zero_mul, zero_add]
  have hu := parabolicCylinderD_nat n (I*z)
  simp only [parabolicCylinderD] at hu
  rw [show -(n+1/2:ℂ)=-(n:ℂ)-1/2 by ring, hu]
  have he : exp (-I*π*((n+1/2:ℂ)/2-1/4))=(-I)^n := by
    rw [show -I*π*((n+1/2:ℂ)/2-1/4)=(n:ℂ)*(-π/2*I) by ring,
      Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]
  rw [he]
  have hz : -(I*z)^2/4=z^2/4 := by rw [mul_pow, I_sq]; ring
  rw [hz]
  ring

/-- DLMF 12.7.4: `V(-1/2, z) = (2/√π) e^{z²/4} F(z/√2)`, with Dawson's integral `F`. -/
@[dlmf 12.7.E4]
theorem parabolicCylinderV_neg_half (z : ℂ) :
    parabolicCylinderV (-1/2) z=2/Real.sqrt π*exp (z^2/4)*dawsonF (z/Real.sqrt 2) := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 : (Real.sqrt 2:ℂ) ≠ 0 := by
                                      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpp : (Real.sqrt π:ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have h2 : (2:ℂ)^((-1/2:ℂ)/2 + 3/4) = Real.sqrt 2 := by
    rw [show (-1/2:ℂ)/2 + 3/4 = 1/2 by norm_num, two_cpow_half]
  rw [parabolicCylinderV, parabolicCylinderVZero, parabolicCylinderVDerivZero,
      parabolicCylinderOdd_kummer_alternative, dawsonF_eq_kummerM, h2,
    show (1/4:ℂ) + (-1/2)/2 = 0 by norm_num, Complex.Gamma_zero, inv_zero, mul_zero, zero_mul,
    zero_add, show (1/4:ℂ) - (-1/2)/2 = 1/2 by norm_num, show (3/4:ℂ) + (-1/2)/2 = 1/2 by norm_num,
    show -(-1/2:ℂ)/2 + 3/4 = 1 by norm_num, Complex.Gamma_one_half_eq_sqrt, div_pow, hs]
  rw [← hpp]
  field_simp
  rw [hs]; ring

/-- DLMF 12.7.6: `U(n + 1/2, z) = √(π/2) ((-1)ⁿ/n!) e^{-z²/4} dⁿ/dzⁿ (e^{z²/2} erfc(z/√2))`. -/
@[dlmf 12.7.E6]
theorem parabolicCylinderU_nat_add_half_deriv (n : ℕ) (z : ℂ) :
    parabolicCylinderU (n+1/2) z=(Real.sqrt (π/2):ℂ)*(-1)^n/(n.factorial:ℂ)*exp
        (-z^2/4)*iteratedDeriv n
        (fun z : ℂ => exp (z^2/2)*erfc (z/Real.sqrt 2)) z := by
  have h := iteratedDeriv_exp_mul_parabolicCylinderU (1/2) z n
  have hf : (fun w : ℂ => exp (1*w^2/4)*parabolicCylinderU (1/2) w)=
      (fun w => (Real.sqrt (π/2):ℂ)*(exp (w^2/2)*erfc (w/Real.sqrt 2))) := by
    funext w
    rw [parabolicCylinderU_half]
    have he : exp (w^2/4)*exp (w^2/4)=exp (w^2/2) := by rw [← Complex.exp_add]; congr 1; ring
    simp only [one_mul]
    linear_combination (Real.sqrt (π/2):ℂ)*erfc (w/Real.sqrt 2)*he
  rw [hf,iteratedDeriv_const_mul_field,show (1/2:ℂ)+1/2=1 by norm_num,
    pochhammer_nat_one,show (1/2:ℂ)+n=n+1/2 by ring] at h
  simp only [one_mul] at h
  have he : exp (-z^2/4)*exp (z^2/4)=1 := by
                                            rw [← Complex.exp_add,
                                              show -z^2/4+z^2/4=(0:ℂ) by ring, Complex.exp_zero]
  have hn : ((-1:ℂ)^n)^2=1 := by rw [← pow_mul,mul_comm n 2,pow_mul]; simp
  have hn0 : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc
    parabolicCylinderU (n+1/2) z = ((-1:ℂ)^n/(n.factorial:ℂ)*exp (-z^2/4))*
        ((-1:ℂ)^n*(n.factorial:ℂ)*exp (z^2/4)*parabolicCylinderU (n+1/2) z) := by
      rw [show ((-1:ℂ)^n/(n.factorial:ℂ)*exp (-z^2/4))*
          ((-1:ℂ)^n*(n.factorial:ℂ)*exp (z^2/4)*parabolicCylinderU (n+1/2) z)=
          ((-1:ℂ)^n)^2*(exp (-z^2/4)*exp (z^2/4))*parabolicCylinderU (n+1/2) z by field_simp,
        he,hn]
      ring
    _ = _ := by rw [←h]; ring

/-- The repeated Gaussian tail integral `∫₀∞ tⁿ/n! exp (-(z+t)²/2) dt`; the index `-1` denotes the
Gaussian itself. -/
@[expose,
  dlmf 12.7.E7]
def hhFunction (n : ℤ) (z : ℂ) : ℂ :=
  if n = -1 then exp (-z^2/2) else
      (∫ t : ℝ in Ioi 0, (t:ℂ)^n.toNat/(n.toNat.factorial:ℂ)*exp (-(z+t)^2/2))

/-- DLMF 12.7.7: for integers `n ≥ -1`, `U(n + 1/2, z) = e^{z²/4} Hhₙ(z) = √π 2^{(n-1)/2} e^{z²/4}
iⁿerfc(z/√2)`. -/
@[dlmf 12.7.E7]
theorem parabolicCylinderU_hh (n : ℤ) (hn : -1 ≤ n) (z : ℂ) :
    parabolicCylinderU (n+1/2) z=exp (z^2/4)*hhFunction n z ∧
        parabolicCylinderU (n+1/2) z=Real.sqrt π*2^(((n:ℂ)-1)/2)*exp (z^2/4)*iteratedErfc n
            (z/Real.sqrt 2) := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hπ0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  constructor
  · by_cases h : n= -1
    · subst n
      norm_num only [Int.cast_neg,Int.cast_one]
      rw [show -(1/2:ℂ)= -1/2 by ring, parabolicCylinderU_neg_half, hhFunction, ite_eq_left rfl,
                                   ← Complex.exp_add]
      congr 1
      ring
    · have hn0 : 0≤n := by omega
      lift n to ℕ using hn0 with m
      rw [hhFunction,ite_eq_right (by omega)]
      simp only [Int.toNat_natCast,Int.cast_natCast]
      change parabolicCylinderU (m+1/2) z=exp (z^2/4)*gaussianProbabilityHh m z
      rw [gaussianProbabilityHh_eq_parabolicCylinderU, ←mul_assoc, ←Complex.exp_add, show z^2/4 +
          -z^2/4=(0:ℂ) by ring]
      simp
  · rw [show ((n:ℂ)-1)/2=((n-1:ℤ):ℂ)/2 by push_cast; ring,two_cpow_intCast_div_two,
      iteratedErfc_eq_parabolicCylinderU_int n hn]
    rw [show (Real.sqrt 2:ℂ)*(z/(Real.sqrt 2:ℂ))=z by field_simp]
    have hc : (Real.sqrt π:ℂ)*(Real.sqrt
        2:ℂ)^(n-1)*(2/((Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(n+1)))=1 := by
      rw [show n+1=(n-1)+2 by ring,zpow_add₀ hs0,zpow_ofNat,hs]
      field_simp
    have he : exp (z^2/4)*exp (-(z/(Real.sqrt 2:ℂ))^2/2)=1 := by
      rw [←Complex.exp_add,div_pow,hs]
      convert Complex.exp_zero using 1; ring
    symm
    calc
      _ = ((Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(n-1)*(2/((Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(n+1))))*
          (exp (z^2/4)*exp (-(z/(Real.sqrt 2:ℂ))^2/2))*parabolicCylinderU ((n:ℂ)+1/2) z := by ring
      _ = _ := by rw [hc,he]; ring

/-- On the right half-plane, `log (z² / 2) = 2 log z - log 2`. -/
theorem log_sq_div_two {z : ℂ} (hz : 0 < z.re) : log (z^2/2) = 2*log z - Real.log 2 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hsq : log (z^2) = 2*log z := by
    have : z^2 = exp (2*log z) := by
      rw [show 2*log z = log z + log z by ring, Complex.exp_add, Complex.exp_log hz0, sq]
    rw [this, Complex.log_exp] <;> simp [Complex.log_im] <;> linarith [ha.1, ha.2, Real.pi_pos]
  rw [div_eq_inv_mul, show (2:ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.log_ofReal_mul (by norm_num) (pow_ne_zero 2 hz0), hsq, Real.log_inv]
  push_cast; ring

/-- Powers of `z² / 2` on the right half-plane. -/
theorem sq_div_two_cpow {z : ℂ} (hz : 0 < z.re) (s : ℂ) :
    (z^2/2)^s = exp (s*(2*log z - Real.log 2)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero (pow_ne_zero 2 hz0) two_ne_zero),
    log_sq_div_two hz, mul_comm]

/-- Powers of two through the real logarithm. -/
theorem two_cpow_eq_exp (s : ℂ) : (2:ℂ)^s = exp (s * Real.log 2) := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, mul_comm,
    show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]

/-- On the right half-plane, `z²/4` lies in the slit plane. -/
theorem sq_div_four_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : z^2/4 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hy : z.im = 0
  · left; simp [sq, hy]; positivity
  · right; simp only [sq, div_im, mul_im, mul_re]; norm_num
    intro h
    have : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact hz.ne' h'
    · exact hy h'

/-- `(z/(2π))^{1/2} = z^{1/2}/√(2π)`. -/
theorem div_two_pi_cpow_half {z : ℂ} (hz : z ≠ 0) :
    (z/(2*π))^(1/2:ℂ) = z^(1/2:ℂ) / Real.sqrt (2*π) := by
  have hpos : (0:ℝ) < 2*π := by positivity
  have hsq : (Real.sqrt (2*π):ℂ) = exp (Real.log (2*π) * (1/2:ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; push_cast; ring_nf
  rw [show z/(2*π) = (((2*π)⁻¹:ℝ):ℂ) * z by push_cast; ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) hz),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul (by positivity) hz, hsq, Real.log_inv,
    ← Complex.exp_sub]
  congr 1; push_cast; ring

/-- `U(0,z) = z^{1/2} K_{1/4}(z²/4)/√(2π)` on the right half-plane. -/
theorem parabolicCylinderU_zero_eq_besselK {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU 0 z = z^(1/2:ℂ) / Real.sqrt (2*π) * besselK (1/4) (z^2/4) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw := sq_div_four_mem_slitPlane hz
  have hK := kummerU_besselK (-1/4) (z^2/4) hw
  rw [show (-1/4:ℂ) + 1/2 = 0/2 + 1/4 by ring, show 2*(-1/4:ℂ)+1 = 1/2 by ring,
    show 2*(z^2/4) = z^2/2 by ring, show (-1/4:ℂ) = -(1/4) by ring, besselK_neg _ hw, neg_neg] at hK
  have hsq : (Real.sqrt (2*π):ℂ) = (Real.sqrt 2:ℂ) * Real.sqrt π := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have h2 : (Real.sqrt 2:ℂ) = exp (Real.log 2 * (1/2:ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  have he : exp (-z^2/4) * exp (z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have key : (2:ℂ)^(-(1/4)-0/2:ℂ) * (z^2/2)^(1/4:ℂ) * Real.sqrt 2 = z^(1/2:ℂ) := by
    rw [sq_div_two_cpow hz, two_cpow_eq_exp, Complex.cpow_def_of_ne_zero hz0, h2,
      ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs0 : (Real.sqrt 2:ℂ) ≠ 0 := by
                                      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  rw [parabolicCylinderU_eq_kummerU 0 hz, hK, ← key, hsq]
  calc _ = ((2:ℂ)^(-(1/4)-0/2:ℂ) * (z^2/2)^(1/4:ℂ) * Real.sqrt 2) * (exp (-z^2/4) * exp (z^2/4)) *
        besselK (1/4) (z^2/4) / (Real.sqrt 2 * Real.sqrt π) := by field_simp
    _ = _ := by rw [he]; ring

/-- `U'(0,z) = -z^{3/2} K_{3/4}(z²/4)/(2√(2π))` on the right half-plane. -/
theorem deriv_parabolicCylinderU_zero_eq_besselK {z : ℂ} (hz : 0 < z.re) :
    deriv (parabolicCylinderU 0) z = -(z * z^(1/2:ℂ)) / (2 * Real.sqrt (2*π)) *
        besselK (3/4) (z^2/4) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw := sq_div_four_mem_slitPlane hz
  have hzs : z ∈ slitPlane := Or.inl hz
  have hev : parabolicCylinderU 0 =ᶠ[nhds z] fun w => w^(1/2:ℂ) / Real.sqrt (2*π) *
      besselK (1/4) (w^2/4) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
      fun w hw => parabolicCylinderU_zero_eq_besselK hw
  have hd1 := (Complex.hasStrictDerivAt_cpow_const (c := (1/2:ℂ)) hzs).hasDerivAt
  have hd2 : HasDerivAt (fun w : ℂ => w^2/4) (z/2) z := by
    convert (hasDerivAt_pow 2 z).div_const 4 using 1; ring
  have hd := (hd1.div_const (Real.sqrt (2*π):ℂ)).mul ((hasDerivAt_besselK (1/4) hw).comp z hd2)
  have hd' : HasDerivAt (fun w : ℂ => w^(1/2:ℂ) / Real.sqrt (2*π) * besselK (1/4) (w^2/4)) _ z := hd
  rw [hev.deriv_eq, hd'.deriv, Function.comp_apply]
  have hrec := besselK_add_sub (1/4) hw
  rw [show (1/4:ℂ) - 1 = -(3/4) by ring, besselK_neg _ hw, show (1/4:ℂ) + 1 = 5/4 by ring] at hrec
  rw [show (1/4:ℂ) + 1 = 5/4 by ring, Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  have hp0 : (Real.sqrt (2*π):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2*π)).ne'
  field_simp at hrec ⊢
  linear_combination z^(1/2:ℂ) * hrec

/-- Principal branches in the right half-plane; continuation elsewhere inherits the logarithm of z
squared. -/
@[dlmf 12.7.E8]
theorem parabolicCylinderU_neg_two_eq_besselK {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU (-2) z=z^(5/2:ℂ)/(4*Real.sqrt (2*π))*(2*besselK (1/4) (z^2/4)+3*besselK (3/4)
        (z^2/4)-besselK (5/4) (z^2/4)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw := sq_div_four_mem_slitPlane hz
  have hrec := besselK_add_sub (1/4) hw
  rw [show (1/4:ℂ) - 1 = -(3/4) by ring, besselK_neg _ hw, show (1/4:ℂ) + 1 = 5/4 by ring] at hrec
  have h1 := parabolicCylinderU_recurrence_sub 0 z
  rw [deriv_parabolicCylinderU_zero_eq_besselK hz, parabolicCylinderU_zero_eq_besselK hz,
      show (0:ℂ) - 1 = -1 by ring] at h1
  have h := parabolicCylinderU_three_term (-1) z
  rw [show (-1:ℂ) - 1 = -2 by ring, show (-1:ℂ) + 1 = 0 by
                                ring, parabolicCylinderU_zero_eq_besselK hz] at h
  rw [show (5/2:ℂ) = 2 + 1/2 by norm_num, Complex.cpow_add _ _ hz0, Complex.cpow_two]
  have hp0 : (Real.sqrt (2*π):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2*π)).ne'
  field_simp at hrec
  linear_combination -h + z*h1 - (z^(1/2:ℂ)/(4*Real.sqrt (2*π))) * hrec

/-- Principal branches in the right half-plane; continuation elsewhere inherits the logarithm of z
squared. -/
@[dlmf 12.7.E9]
theorem parabolicCylinderU_neg_one_eq_besselK {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU (-1)
        z=z^(3/2:ℂ)/(2*Real.sqrt (2*π))*(besselK (1/4) (z^2/4)+besselK (3/4) (z^2/4)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h := parabolicCylinderU_recurrence_sub 0 z
  rw [deriv_parabolicCylinderU_zero_eq_besselK hz, parabolicCylinderU_zero_eq_besselK hz,
      show (0:ℂ) - 1 = -1 by ring] at h
  rw [show (3/2:ℂ) = 1 + 1/2 by norm_num, Complex.cpow_add _ _ hz0, Complex.cpow_one]
  have hp0 : (Real.sqrt (2*π):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2*π)).ne'
  field_simp at h ⊢
  linear_combination h

/-- Principal branches in the right half-plane; continuation elsewhere inherits the logarithm of z
squared. -/
@[dlmf 12.7.E10]
theorem parabolicCylinderU_zero_eq_sqrt_mul_besselK {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU (0) z=(z/(2*π))^(1/2:ℂ)*besselK (1/4) (z^2/4) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [parabolicCylinderU_zero_eq_besselK hz, div_two_pi_cpow_half hz0]

/-- Principal branches in the right half-plane; continuation elsewhere inherits the logarithm of z
squared. -/
@[dlmf 12.7.E11]
theorem parabolicCylinderU_one_eq_besselK {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU (1) z=z^(3/2:ℂ)/Real.sqrt
        (2*π)*(besselK (3/4) (z^2/4)-besselK (1/4) (z^2/4)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h := parabolicCylinderU_recurrence_add 0 z
  rw [deriv_parabolicCylinderU_zero_eq_besselK hz, parabolicCylinderU_zero_eq_besselK hz,
      show (0:ℂ) + 1 = 1 by ring] at h
  rw [show (3/2:ℂ) = 1 + 1/2 by norm_num, Complex.cpow_add _ _ hz0, Complex.cpow_one]
  have hp0 : (Real.sqrt (2*π):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2*π)).ne'
  field_simp at h ⊢
  linear_combination h

/-- DLMF 12.7.14: for `ℜz > 0`, `U(a, z) = 2^{-3/4-a/2} z e^{-z²/4} U(a/2 + 3/4, 3/2, z²/2)`, with
Kummer's function `U`. -/
@[dlmf 12.7.E14]
theorem parabolicCylinderU_kummerU_odd (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU a z=2^(-3/4-a/2)*z*exp (-z^2/4)*kummerU (a/2+3/4) (3/2) (z^2/2) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have key : (2:ℂ)^(-(1/4)-a/2) * (z^2/2)^(1-1/2:ℂ) = 2^(-3/4-a/2) * z := by
    rw [sq_div_two_cpow hz, two_cpow_eq_exp, two_cpow_eq_exp]
    conv_rhs => rw [← Complex.exp_log hz0]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [parabolicCylinderU_eq_kummerU a hz,
      kummerU_kummer_transform_all _ _ (div_ne_zero (pow_ne_zero 2 hz0) two_ne_zero),
    show a/2+1/4-1/2+1 = a/2+3/4 by ring, show (2:ℂ)-1/2 = 3/2 by norm_num]
  linear_combination (exp (-z^2/4) * kummerU (a/2+3/4) (3/2) (z^2/2)) * key

/-- DLMF 12.7.14: for `ℜz > 0`, `U(a, z) = 2^{-a/2} z^{-1/2} W_{-a/2, ±1/4}(z²/2)`, with the
Whittaker function `W` and the principal square root. -/
@[dlmf 12.7.E14]
theorem parabolicCylinderU_whittaker (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    parabolicCylinderU a z=2^(-a/2)*z^(-1/2:ℂ)*whittakerW (-a/2) (1/4) (z^2/2) ∧
        parabolicCylinderU a z=2^(-a/2)*z^(-1/2:ℂ)*whittakerW (-a/2) (-1/4) (z^2/2) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have key1 : (2:ℂ)^(-a/2) * z^(-1/2:ℂ) * (z^2/2)^(1/2 + 1/4:ℂ) = 2^(-3/4-a/2) * z := by
    rw [sq_div_two_cpow hz, two_cpow_eq_exp, two_cpow_eq_exp, Complex.cpow_def_of_ne_zero hz0]
    conv_rhs => rw [← Complex.exp_log hz0]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have key2 : (2:ℂ)^(-a/2) * z^(-1/2:ℂ) * (z^2/2)^(1/2 + -1/4:ℂ) = 2^(-(1/4)-a/2) := by
    rw [sq_div_two_cpow hz, two_cpow_eq_exp, two_cpow_eq_exp, Complex.cpow_def_of_ne_zero hz0]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  constructor
  · rw [parabolicCylinderU_kummerU_odd a hz, whittakerW, show (1:ℂ)/2 + 1/4 - -a/2 =
        a/2+3/4 by ring,
      show (1:ℂ) + 2*(1/4) = 3/2 by ring, show -(z^2/2)/2 = -z^2/4 by ring]
    linear_combination (-(exp (-z^2/4) * kummerU (a/2+3/4) (3/2) (z^2/2))) * key1
  · rw [parabolicCylinderU_eq_kummerU a hz, whittakerW, show (1:ℂ)/2 + -1/4 - -a/2 =
        a/2+1/4 by ring,
      show (1:ℂ) + 2*(-1/4) = 1/2 by ring, show -(z^2/2)/2 = -z^2/4 by ring]
    linear_combination (-(exp (-z^2/4) * kummerU (a/2+1/4) (1/2) (z^2/2))) * key2

/-- The series with terms
`(fun m : ℕ => exp (1*(x*y/2+y^2/4))*((-y)^m/(m.factorial:ℂ))*parabolicCylinderU (a-m) x)` converges
to `(parabolicCylinderU a (x+y))`. -/
@[dlmf 12.13.E1]
theorem hasSum_parabolicCylinderU_add_sub (a x y : ℂ) :
    HasSum (fun m : ℕ => exp (1*(x*y/2+y^2/4))*((-y)^m/(m.factorial:ℂ))*parabolicCylinderU (a-m) x)
        (parabolicCylinderU a (x+y)) := by
  have hf : Differentiable ℂ (fun w => exp (-1*w^2/4) * parabolicCylinderU a w) :=
    (by fun_prop : Differentiable ℂ (fun w : ℂ => exp (-1*w^2/4))).mul
        (differentiable_parabolicCylinderU a)
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x+y)).mul_left (exp ((x+y)^2/4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_neg_mul_parabolicCylinderU] at h
  have he : exp ((x+y)^2/4) * exp (-1*(x+y)^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have he2 : exp (1*(x*y/2+y^2/4)) = exp ((x+y)^2/4) * exp (-1*x^2/4) := by
    rw [← Complex.exp_add]; ring_nf
  convert h using 1
  · funext m; rw [he2, neg_pow]; ring
  · rw [← mul_assoc, he, one_mul]

/-- The series with terms `(fun m : ℕ => exp (-1*(x*y/2+y^2/4))*((-1)^m*pochhammer (a+1/2)
m*y^m/(m.factorial:ℂ))*parabolicCylinderU (a+m) x)` converges to `(parabolicCylinderU a (x+y))`. -/
@[dlmf 12.13.E2]
theorem hasSum_parabolicCylinderU_add_add (a x y : ℂ) :
    HasSum (fun m : ℕ =>
        exp (-1*(x*y/2+y^2/4))*((-1)^m*pochhammer (a+1/2)
            m*y^m/(m.factorial:ℂ))*parabolicCylinderU (a+m) x)
        (parabolicCylinderU a (x+y)) := by
  have hf : Differentiable ℂ (fun w => exp (1*w^2/4) * parabolicCylinderU a w) :=
    (by fun_prop : Differentiable ℂ (fun w : ℂ => exp (1*w^2/4))).mul
        (differentiable_parabolicCylinderU a)
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x+y)).mul_left (exp (-1*(x+y)^2/4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_mul_parabolicCylinderU] at h
  have he : exp (-1*(x+y)^2/4) * exp (1*(x+y)^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have he2 : exp (-1*(x*y/2+y^2/4)) = exp (-1*(x+y)^2/4) * exp (1*x^2/4) := by
    rw [← Complex.exp_add]; ring_nf
  convert h using 1
  · funext m; rw [he2, show (1/2:ℂ)+a = a+1/2 by ring]; ring
  · rw [← mul_assoc, he, one_mul]

/-- The series with terms `(fun m : ℕ => exp (1*(x*y/2+y^2/4))*((-1)^m*pochhammer (1/2-a)
m*y^m/(m.factorial:ℂ))*parabolicCylinderV (a-m) x)` converges to `(parabolicCylinderV a (x+y))`. -/
@[dlmf 12.13.E3]
theorem hasSum_parabolicCylinderV_add_sub (a x y : ℂ) :
    HasSum (fun m : ℕ =>
        exp (1*(x*y/2+y^2/4))*((-1)^m*pochhammer (1/2-a)
            m*y^m/(m.factorial:ℂ))*parabolicCylinderV (a-m) x)
        (parabolicCylinderV a (x+y)) := by
  have hf : Differentiable ℂ (fun w => exp (-1*w^2/4) * parabolicCylinderV a w) :=
    (by fun_prop : Differentiable ℂ (fun w : ℂ => exp (-1*w^2/4))).mul
        (differentiable_parabolicCylinderV a)
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x+y)).mul_left (exp ((x+y)^2/4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_neg_mul_parabolicCylinderV] at h
  have he : exp ((x+y)^2/4) * exp (-1*(x+y)^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have he2 : exp (1*(x*y/2+y^2/4)) = exp ((x+y)^2/4) * exp (-1*x^2/4) := by
    rw [← Complex.exp_add]; ring_nf
  convert h using 1
  · funext m; rw [he2]; ring
  · rw [← mul_assoc, he, one_mul]

/-- The series with terms
`(fun m : ℕ => exp (-1*(x*y/2+y^2/4))*(y^m/(m.factorial:ℂ))*parabolicCylinderV (a+m) x)` converges
to `(parabolicCylinderV a (x+y))`. -/
@[dlmf 12.13.E4]
theorem hasSum_parabolicCylinderV_add_add (a x y : ℂ) :
    HasSum (fun m : ℕ => exp (-1*(x*y/2+y^2/4))*(y^m/(m.factorial:ℂ))*parabolicCylinderV (a+m) x)
        (parabolicCylinderV a (x+y)) := by
  have hf : Differentiable ℂ (fun w => exp (1*w^2/4) * parabolicCylinderV a w) :=
    (by fun_prop : Differentiable ℂ (fun w : ℂ => exp (1*w^2/4))).mul
        (differentiable_parabolicCylinderV a)
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x+y)).mul_left (exp (-1*(x+y)^2/4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_mul_parabolicCylinderV] at h
  have he : exp (-1*(x+y)^2/4) * exp (1*(x+y)^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have he2 : exp (-1*(x*y/2+y^2/4)) = exp (-1*(x+y)^2/4) * exp (1*x^2/4) := by
    rw [← Complex.exp_add]; ring_nf
  convert h using 1
  · funext m; rw [he2]; ring
  · rw [← mul_assoc, he, one_mul]

/-- The rotational addition theorem, DLMF 12.13.5 with the factor `(cos t)^{-a-1/2}`:
for `Re a ≤ -1/2` and `0 ≤ t ≤ π/4`,
`U(a, x cos t + y sin t) = (cos t)^{-a-1/2} e^{(x sin t - y cos t)²/4}
  ∑ₘ (-1)^m (a+1/2)_m/m! (tan t)^m U(m+a, x) U(-m-1/2, y)`,
with `|Im y| ≤ Re x` at `t = π/4`. When also `|Im y| = Re x`, assume
`Re a < -1/2` or a terminating parameter `a = -n-1/2` for a natural number `n`.
DLMF prints the right side without the factor
`(cos t)^{-a-1/2}`, which is false for `0 < t` unless `a = -1/2`; see the DLMF errata
report. -/
@[dlmf 12.13.E5]
theorem parabolicCylinderU_rotational_addition {a : ℂ} (ha : a.re ≤ -1/2) (x y : ℂ)
    {t : ℝ} (ht : 0 ≤ t)
    (htπ : t ≤ π/4) (hend : t = π/4 → |y.im| ≤ x.re)
    (hboundary : t = π/4 → |y.im| = x.re →
      a.re < -1/2 ∨ ∃ n : ℕ, a = -(n : ℂ)-1/2) :
    HasSum (fun m : ℕ =>
        (Real.cos t : ℂ) ^ (-a-1/2)*exp ((x*Real.sin t-y*Real.cos t)^2/4)*(-1)^m*
          pochhammer (a+1/2) m/(m.factorial:ℂ)*(Real.tan t:ℂ)^m*parabolicCylinderU (m+a) x*
          parabolicCylinderU (-m-1/2) y)
        (parabolicCylinderU a (x*Real.cos t+y*Real.sin t)) := by
  sorry

/- DLMF 12.13.6 as printed fails at n = 0, z = 0: the left side is
√(π/2), the right side 1. It is intentionally not admitted. See
`DLMF111214Acquisition.md` for the checked counterexample and source status. -/

end DLMF.Confluent
