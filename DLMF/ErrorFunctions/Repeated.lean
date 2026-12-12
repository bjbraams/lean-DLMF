/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.BoundsAsymptotics.GaussianRemainders
public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Confluent.Basic.Tricomi
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.ErrorFunctions.BoundsAsymptotics.ContinuedFractions
import DLMF.ErrorFunctions.Relations
import DLMF.ParabolicCylinder.EquationAndIntegrals
import DLMF.IncompleteGamma.FractionTools
import DLMF.Confluent.Relations
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Order.Interval.Finset.Box
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import Mathlib.Analysis.Convex.Contractible
public import DLMF.ErrorFunctions.RepeatedPCF
import DLMFMathlib.Analysis.SpecialFunctions.Pow.HalfPowersAndRays

/-!
# Repeated integrals of the complementary error function (DLMF §7.18)

The repeated integrals `iⁿ erfc(z)`: relations to Hermite polynomials, confluent
hypergeometric and parabolic cylinder functions, a continued fraction, and the asymptotic
expansion (DLMF 7.18.8–7.18.14). The initial values, derivatives, recurrence, differential
equation and power series (DLMF 7.18.1–7.18.7) live in `DLMF.ErrorFunctions.RepeatedPCF`.

## Main results

* `iteratedErfc_hermite`: the relation to Hermite polynomials (DLMF 7.18.8).
* `iteratedErfc_kummerM`, `iteratedErfc_kummerU`, `iteratedErfc_kummerUConnectionOnLog`,
  `iteratedErfc_parabolicCylinderU`, `iteratedErfc_probability`: confluent hypergeometric, parabolic
  cylinder and probability-function representations (DLMF 7.18.9–7.18.12).
* `iteratedErfc_continuedFraction`: the continued fraction (DLMF 7.18.13).
* `IteratedErfcLaplace.iteratedErfc_eq_laplace`, `IteratedErfcLaplace.iteratedErfc_eq_rotate`:
  the Laplace form of `iⁿerfc z` and its rotation by `|θ| < π/4`.
* `iteratedErfc_asymptotic`: the asymptotic expansion in the sector `|ph z| ≤ 3π/4 - δ`
  (DLMF 7.18.14).

## Implementation notes

The repeated integrals `iteratedErfc` are defined in `DLMF.ErrorFunctions.Basic.Functions`.
The asymptotic expansion follows from a rotated Laplace form by
Watson's lemma.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat Interval
open DLMF.Core

namespace DLMF.Confluent

/-- `(-1)ⁿ iⁿerfc z + iⁿerfc(-z) = (i⁻ⁿ/(2^{n-1} n!)) Hₙ(iz)` (DLMF 7.18.8), with the physicists'
Hermite polynomial. -/
@[dlmf 7.18.E8]
theorem iteratedErfc_hermite (n : ℕ) (z : ℂ) :
    (-1 : ℂ)^n*iteratedErfc n z+iteratedErfc n
        (-z)=I^(-(n : ℤ))/((2 : ℂ)^((n : ℤ)-1)*(n.factorial :
            ℂ))*hermitePolynomialHEval n (I*z) := by
  let J (k : ℕ) : ℂ := (-1:ℂ)^k*iteratedErfc k z+iteratedErfc k (-z)
  have hstep (k : ℕ) : 2*(k+2)*J (k+2)=2*z*J (k+1)+J k := by
    have hp := iteratedErfc_recurrence (n:=k+2) (by omega) z
    have hm := iteratedErfc_recurrence (n:=k+2) (by omega) (-z)
    have hk0 : (k:ℂ)+2≠0 := by exact_mod_cast (show k+2≠0 by omega)
    simp only [Nat.cast_add,Nat.cast_ofNat,
      show (k:ℤ)+2-1=(k:ℤ)+1 by ring,add_sub_cancel_right] at hp hm
    field_simp [hk0] at hp hm
    dsimp only [J]
    simp only [pow_add,pow_one,neg_one_sq,mul_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linear_combination (-1:ℂ)^k*hp+hm
  have hmain (k : ℕ) : (2:ℂ)^k*(k.factorial:ℂ)*J k=2*(-I)^k*hermitePolynomialHEval k (I*z) := by
    induction k using Nat.twoStepInduction with
    | zero =>
      dsimp only [J]
      norm_num only [Nat.cast_zero]
      rw [(iteratedErfc_initial z).2,(iteratedErfc_initial (-z)).2,erfc_neg]
      simp [hermitePolynomialHEval_zero]
    | one =>
      have hp := iteratedErfc_recurrence (n:=1) (by omega) z
      have hm := iteratedErfc_recurrence (n:=1) (by omega) (-z)
      norm_num only [Nat.cast_one,Int.natCast_one,sub_self,show (1:ℤ)-2= -1 by norm_num] at hp hm
      rw [(iteratedErfc_initial z).2,(iteratedErfc_initial z).1] at hp
      rw [(iteratedErfc_initial (-z)).2,(iteratedErfc_initial (-z)).1,erfc_neg,neg_sq] at hm
      dsimp only [J]
      norm_num only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,hermitePolynomialHEval_one]
      linear_combination (norm := ring_nf) -2*hp+2*hm
      simp [I_sq]
    | more k ih0 ih1 =>
      rw [hermitePolynomialHEval_succ_succ]
      have hs := hstep k
      rw [show k+2=(k+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ,
                                pow_succ, pow_succ]
      push_cast
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ih1
      linear_combination (norm := ring_nf)
          (2:ℂ)^(k+1)*((k:ℂ)+1)*(k.factorial:ℂ)*hs+2*z*ih1+2*((k:ℂ)+1)*ih0
      simp [I_sq]
  have hn0 : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hIinv : I⁻¹= -I := by norm_num
  rw [zpow_neg,zpow_natCast,←inv_pow,hIinv,zpow_sub₀ (by norm_num : (2:ℂ)≠0),zpow_natCast,zpow_one]
  change J n = _
  have h := hmain n
  field_simp [hn0]
  linear_combination h

/-- `iⁿerfc z` through Kummer's function (DLMF 7.18.9): `iⁿerfc z = e^{-z²} (M(n/2+1/2, 1/2, z²)/(2ⁿ
Γ(n/2+1)) - z M(n/2+1, 3/2, z²)/(2^{n-1} Γ(n/2+1/2)))`. -/
@[dlmf 7.18.E9]
theorem iteratedErfc_kummerM (n : ℕ) (z : ℂ) :
    iteratedErfc n z=exp
        (-z^2)*(kummerM ((n : ℂ)/2+1/2) (1/2) (z^2)/((2 : ℂ)^n*Gamma ((n : ℂ)/2+1))-z*kummerM
        ((n : ℂ)/2+1) (3/2) (z^2)/((2 : ℂ)^((n : ℤ)-1)*Gamma ((n : ℂ)/2+1/2))) := by
  let s : ℂ := Real.sqrt 2
  have hs : s^2=2 := by dsimp [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  have hπ0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hA : (2:ℂ)/s^(n+1)*s^(-(n:ℤ)-1)=1/(2:ℂ)^n := by
    rw [show -(n:ℤ)-1= -((n:ℤ)+1) by ring,zpow_neg,← Int.natCast_add_one,zpow_natCast]
    have hn : (s^(n+1))^2=(2:ℂ)^(n+1) := by rw [←pow_mul,mul_comm (n+1) 2,pow_mul,hs]
    calc
      2/s^(n+1)*(s^(n+1))⁻¹=2/((s^(n+1))^2) := by ring
      _ = _ := by rw [hn,pow_succ]; field_simp
  have hB : (2:ℂ)/s^(n+1)*s^(-(n:ℤ))*s=1/(2:ℂ)^((n:ℤ)-1) := by
    have hp : s^(-(n:ℤ))=s^(-(n:ℤ)-1)*s := by
      calc
        s^(-(n:ℤ))=s^((-(n:ℤ)-1)+1) := by congr 1; ring
        _ = _ := by rw [zpow_add₀ hs0,zpow_one]
    rw [hp,zpow_sub₀ (by norm_num : (2:ℂ)≠0),zpow_natCast,zpow_one]
    linear_combination (norm := ring_nf) 2*hA
    simp only [hs]
    ring
  rw [iteratedErfc_eq_parabolicCylinderU_nat, parabolicCylinderU, parabolicCylinderEven,
      parabolicCylinderOdd]
  change 2/((Real.sqrt π:ℂ)*s^(n+1))*exp (-z^2/2)*
    ((Real.sqrt π:ℂ)*2^(-(((n:ℂ)+1/2)/2+1/4))*(Gamma (3/4+((n:ℂ)+1/2)/2))⁻¹*
      (exp (-(s*z)^2/4)*kummerM (((n:ℂ)+1/2)/2+1/4) (1/2) ((s*z)^2/2))-
      (Real.sqrt π:ℂ)*2^(-(((n:ℂ)+1/2)/2-1/4))*(Gamma (1/4+((n:ℂ)+1/2)/2))⁻¹*
      (s*z*exp (-(s*z)^2/4)*kummerM (((n:ℂ)+1/2)/2+3/4) (3/2) ((s*z)^2/2))) = _
  rw [show -(((n:ℂ)+1/2)/2+1/4)=((-(n:ℤ)-1:ℤ):ℂ)/2 by push_cast; ring,
    show -(((n:ℂ)+1/2)/2-1/4)=((-(n:ℤ):ℤ):ℂ)/2 by push_cast; ring,
    two_cpow_intCast_div_two,two_cpow_intCast_div_two,mul_pow,hs]
  rw [show 3/4+((n:ℂ)+1/2)/2=n/2+1 by ring,
    show 1/4+((n:ℂ)+1/2)/2=n/2+1/2 by ring,
    show ((n:ℂ)+1/2)/2+1/4=n/2+1/2 by ring,
    show ((n:ℂ)+1/2)/2+3/4=n/2+1 by ring,
    show (2*z^2)/2=z^2 by ring,show -(2*z^2)/4= -z^2/2 by ring]
  have he : exp (-z^2/2)*exp (-z^2/2)=exp (-z^2) := by rw [←Complex.exp_add]; congr 1; ring
  calc
    _ = (exp (-z^2/2)*exp (-z^2/2))*
        ((2/s^(n+1)*s^(-(n:ℤ)-1))*kummerM ((n:ℂ)/2+1/2) (1/2) (z^2)/Gamma ((n:ℂ)/2+1)-
          (2/s^(n+1)*s^(-(n:ℤ))*s)*z*kummerM ((n:ℂ)/2+1) (3/2) (z^2)/Gamma ((n:ℂ)/2+1/2)) := by
      field_simp [hπ0]
      ring
    _ = _ := by rw [he,hA,hB]; ring

/-- `iⁿerfc z = (e^{-z²}/(2ⁿ√π)) U(n/2+1/2, 1/2, z²)` for `Re z > 0` (DLMF 7.18.10). -/
@[dlmf 7.18.E10]
theorem iteratedErfc_kummerU (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedErfc n z=exp (-z^2)/((2 : ℂ)^n*Real.sqrt π)*kummerU ((n : ℂ)/2+1/2) (1/2) (z^2) := by
  let s : ℂ := Real.sqrt 2
  have hs : s^2=2 := by dsimp [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs0 : s≠0 := by dsimp [s]; exact_mod_cast hspos.ne'
  rw [iteratedErfc_eq_parabolicCylinderU_nat,
      parabolicCylinderU_eq_kummerU _ (by
                           simp only [mul_re, ofReal_re, ofReal_im, zero_mul,
                             sub_zero]; positivity)]
  change 2/((Real.sqrt π:ℂ)*s^(n+1))*exp (-z^2/2)*
      ((2:ℂ)^(-(1/4)-((n:ℂ)+1/2)/2)*exp (-(s*z)^2/4)*
        kummerU (((n:ℂ)+1/2)/2+1/4) (1/2) ((s*z)^2/2)) = _
  rw [show (-(1/4)-((n:ℂ)+1/2)/2)=((-(n:ℤ)-1:ℤ):ℂ)/2 by push_cast; ring,
    two_cpow_intCast_div_two, mul_pow, hs,
    show (((n:ℂ)+1/2)/2+1/4)=(n:ℂ)/2+1/2 by ring,
    show (2*z^2)/2=z^2 by ring]
  have hscale : (2:ℂ)/s^(n+1)*s^(-(n:ℤ)-1)=1/(2:ℂ)^n := by
    rw [show -(n:ℤ)-1= -((n:ℤ)+1) by ring,zpow_neg,← Int.natCast_add_one,zpow_natCast]
    have hn : (s^(n+1))^2=(2:ℂ)^(n+1) := by
      rw [← pow_mul,mul_comm (n+1) 2,pow_mul,hs]
    calc
      2/s^(n+1)*(s^(n+1))⁻¹=2/((s^(n+1))^2) := by ring
      _ = _ := by rw [hn,pow_succ]; field_simp
  have he : exp (-z^2/2)*exp (-(2*z^2)/4)=exp (-z^2) := by rw [← Complex.exp_add]; congr 1; ring
  calc
    _ = (2/s^(n+1)*s^(-(n:ℤ)-1))/(Real.sqrt π:ℂ)*
        (exp (-z^2/2)*exp (-(2*z^2)/4))*kummerU ((n:ℂ)/2+1/2) (1/2) (z^2) := by ring
    _ = _ := by rw [hscale,he]; ring

/-- DLMF 7.18.10 for every `z ≠ 0`: `iⁿerfc z = (e^{-z²}/(2ⁿ√π)) U(n/2+1/2, 1/2, z²)`, where `U` is
evaluated through its connection formula on the logarithm `2 log z` of `z²`, so that no branch
cut of `z²` intervenes. -/
@[dlmf 7.18.E10]
theorem iteratedErfc_kummerUConnectionOnLog (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedErfc n z=exp (-z^2)/((2 : ℂ)^n*Real.sqrt π)*kummerUConnectionOnLog ((n : ℂ)/2+1/2) (1/2)
        (2*log z) := by
  have hp0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg : Gamma (-1/2:ℂ)= -2*(Real.sqrt π:ℂ) := by
    have h := Gamma_add_one (-1/2:ℂ) (by norm_num)
    rw [show (-1/2:ℂ)+1=1/2 by ring,Complex.Gamma_one_half_eq_sqrt] at h
    linear_combination 2*h
  have he : exp (2*log z)=z^2 := by
                                   simpa only [Nat.cast_ofNat, Complex.exp_log hz] using
                                     Complex.exp_nat_mul (log z) 2
  rw [iteratedErfc_kummerM,kummerUConnectionOnLog]
  norm_num only [show (1:ℂ)-1/2=1/2 by ring,show (1/2:ℂ)-1= -1/2 by ring,
    show (2:ℂ)-1/2=3/2 by ring]
  rw [show (n:ℂ)/2+1/2-1/2+1=n/2+1 by ring,
    show (1/2:ℂ)*(2*log z)=log z by ring,Complex.exp_log hz,he,
    Complex.Gamma_one_half_eq_sqrt, show -(1/2:ℂ)= -1/2 by
        ring, hg, zpow_sub₀ (by norm_num : (2:ℂ)≠0), zpow_natCast, zpow_one]
  field_simp [hp0]
  ring

/-- `iⁿerfc z = (e^{-z²/2}/(2^{n-1}π)^{1/2}) U(n + 1/2, z√2)` with the parabolic cylinder function
`U(a,·)` (DLMF 7.18.11). -/
@[dlmf 7.18.E11]
theorem iteratedErfc_parabolicCylinderU (n : ℕ) (z : ℂ) :
    iteratedErfc n z=exp (-z^2/2)/((2 : ℂ)^((n : ℤ)-1)*π)^(1/2 : ℂ)*parabolicCylinderU (n+1/2)
        (z*Real.sqrt 2) := by
  rw [iteratedErfc_normalization, iteratedErfc_eq_parabolicCylinderU_nat,
      mul_comm z (Real.sqrt 2:ℂ)]
  ring

/-- `iⁿerfc z = Hhₙ(√2 z)/(2^{n-1}π)^{1/2}` with the Hh function of DLMF 7.18.12. -/
@[dlmf 7.18.E12]
theorem iteratedErfc_probability (n : ℕ) (z : ℂ) :
    iteratedErfc n z=gaussianProbabilityHh n (Real.sqrt 2*z)/((2 : ℂ)^((n : ℤ)-1)*π)^(1/2 : ℂ) := by
  rw [iteratedErfc_normalization, gaussianProbabilityHh_sqrt_two,
    iteratedErfc, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((n : ℤ) = -1) by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((n : ℤ) < 0) by omega))]
  simp only [Int.toNat_natCast]
  have hs0 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  field_simp [hs0]

/-- Continued-fraction representation: `HasContinuedFraction (fun k => if k=0 then 1/2 else (n+k :
ℂ)/2) (fun _ => z) (iteratedErfc n z/iteratedErfc ((n : ℤ)-1) z)`. -/
@[dlmf 7.18.E13]
theorem iteratedErfc_continuedFraction (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasContinuedFraction (fun k => if k=0 then 1/2 else (n+k : ℂ)/2) (fun _ => z)
        (iteratedErfc n z/iteratedErfc ((n : ℤ)-1) z) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set aR : ℕ → ℕ → ℂ := fun n k => if k=0 then 1/2 else (n+k : ℂ)/2 with haR
  set ρ : ℕ → ℂ := fun n => iteratedErfc n z/iteratedErfc ((n : ℤ)-1) z with hρ
  have hpos : ∀ n k : ℕ, 1 ≤ k → aR n k = (((n + k : ℝ) / 2 : ℝ) : ℂ) := fun n k hk => by
    simp only [aR, show k ≠ 0 by omega, ↓reduceIte]; push_cast; ring
  have hpos' : ∀ n k : ℕ, 1 ≤ k → (0 : ℝ) < (n + k : ℝ) / 2 := fun n k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have hne : ∀ k, 1 ≤ k → aR n k ≠ 0 := fun k hk => by
    rw [hpos n k hk]; exact_mod_cast (hpos' n k hk).ne'
  rw [IncompleteGammaFractions.hasContinuedFraction_iff hne]
  suffices H : ∀ m, Tendsto (GenContFract.ofFun 0 (aR m) (fun _ => z)).convs atTop
      (𝓝 (ρ m)) from H n
  intro m
  induction m with
  | zero =>
    -- the case `n = 0` is DLMF 7.9.1 after an equivalence transformation
    have h1 := erfc_continuedFraction_one hz
    rw [IncompleteGammaFractions.hasContinuedFraction_iff (fun k hk => by
      simp only [show k ≠ 0 by omega, ↓reduceIte]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero)] at h1
    set r : ℕ → ℂ := fun k => if Even k then z⁻¹ else z with hr
    have hr0 : ∀ k, r k ≠ 0 := fun k => by
      simp only [r]; split_ifs
      · exact inv_ne_zero hz0
      · exact hz0
    set A1 : ℕ → ℂ := fun k => if k = 0 then 1 else (k : ℂ) / 2 with hA1
    have hEa : A1 = fun k => (if k = 0 then r 0 else r (k - 1) * r k) *
          (if k = 0 then z else (k : ℂ) / 2) := by
      funext k
      rcases k with _ | j
      · simp only [A1, r, ↓reduceIte, show Even 0 from ⟨0, rfl⟩]; field_simp
      · simp only [A1, r, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rcases Nat.even_or_odd j with hj | hj
        · have hj' : ¬ Even (j + 1) := Nat.not_even_iff_odd.mpr hj.add_one
          simp only [hj, hj', ↓reduceIte]
          field_simp
        · have hj' : Even (j + 1) := hj.add_one
          have hj2 : ¬ Even j := Nat.not_even_iff_odd.mpr hj
          simp only [hj2, hj', ↓reduceIte]
          field_simp
    have hEb : (fun _ : ℕ => z) = fun k => r k * (if Even k then z ^ 2 else 1) := by
      funext k
      simp only [r]
      split_ifs
      · field_simp
      · rw [mul_one]
    have e0 : aR 0 = fun k : ℕ => if k = 0 then (1/2 : ℂ) * A1 0 else A1 k := by
      funext k; rcases k with _ | k <;> simp [aR, A1]
    have hconv : ∀ N, (GenContFract.ofFun 0 (aR 0) (fun _ => z)).convs N =
        (1/2 : ℂ) * (GenContFract.ofFun 0 (fun k => if k=0 then z else (k : ℂ)/2)
          (fun k => if Even k then z^2 else 1)).convs N := by
      intro N
      rw [e0, GenContFract.ofFun_convs_mul_first_num, hEa, hEb,
          GenContFract.ofFun_convs_equiv r hr0]
    rw [show (GenContFract.ofFun 0 (aR 0) (fun _ => z)).convs = fun N =>
      (1/2 : ℂ) * (GenContFract.ofFun 0 (fun k => if k=0 then z else (k : ℂ)/2)
          (fun k => if Even k then z^2 else 1)).convs N from funext hconv]
    convert h1.const_mul (1/2 : ℂ) using 2
    obtain ⟨hm1, h0⟩ := iteratedErfc_initial z
    have hp : (Real.sqrt π : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simp only [ρ, Nat.cast_zero, zero_sub]
    rw [h0, hm1, show -z ^ 2 = -(z ^ 2) by ring, Complex.exp_neg]
    field_simp
  | succ m ih =>
    have hv : ρ m ≠ 0 :=
        GenContFract.ofFun_sFraction_const_limit_ne_zero hz (c := fun k => (m + k : ℝ) / 2)
      (fun k hk => hpos' m k hk) (fun k hk => hpos m k hk) (by simp [aR]) ih
    have ht := GenContFract.tendsto_ofFun_tail_convs hv ih
    have e : aR (m + 1) = fun k => if k = 0 then ((m : ℂ) + 1)⁻¹ * aR m (0 + 1)
        else aR m (k + 1) := by
      funext k
      rcases k with _ | k
      · simp only [aR, ↓reduceIte, one_ne_zero, zero_add, Nat.cast_one]
        have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        field_simp
      · simp only [aR, Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
    rw [show (GenContFract.ofFun 0 (aR (m + 1)) (fun _ => z)).convs = fun N =>
      ((m : ℂ) + 1)⁻¹ * (GenContFract.ofFun 0 (fun k => aR m (k + 1))
        (fun _ => z)).convs N from funext fun N => by
          rw [e]
          exact GenContFract.ofFun_convs_mul_first_num (a := fun k => aR m (k + 1))
            (b := fun _ => z) _ N]
    convert ht.const_mul ((m : ℂ) + 1)⁻¹ using 2
    -- the three-term recurrence DLMF 7.18.7
    have hrec := iteratedErfc_recurrence (n := m + 1) (by omega) z
    have i1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have i2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
    rw [i1, i2] at hrec
    simp only [ρ] at hv ⊢
    rw [i1]
    set P := iteratedErfc (m : ℤ) z
    set Q := iteratedErfc ((m : ℤ) - 1) z
    have hP : P ≠ 0 := fun h0 => hv (by rw [h0, zero_div])
    have hQ : Q ≠ 0 := fun h0 => hv (by rw [h0, div_zero])
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [hrec]
    simp only [aR, ↓reduceIte]
    push_cast
    field_simp
    ring

/-- Integrability of the weighted Gaussian kernel `tⁿ e^{-t²/4}` along a ray `|arg t| < π/4`,
against any real exponential. -/
theorem IteratedErfcLaplace.integrableOn_pow_gauss_rotate (n : ℕ) (c : ℝ) {θ : ℝ}
    (hθ : |θ| < π / 4) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) •
      ((((r : ℂ) * exp (θ * I)) ^ n) * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4)))) (Ioi 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_rpow_mul_exp_neg_le' (n : ℝ) one_pos
  have hint := (integrableOn_gauss_rotate (c - 1) hθ).norm.const_mul (max 1 K)
  refine hint.mono' (by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
  have hr : (0 : ℝ) < r := hr
  have hbound : r ^ n * Real.exp (-r) ≤ max 1 K := by
    rcases le_or_gt r 1 with h1 | h1
    · have : r ^ n ≤ 1 := pow_le_one₀ hr.le h1
      have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc r ^ n * Real.exp (-r) ≤ 1 * 1 := by gcongr
        _ ≤ _ := by simp
    · have := hK r h1.le
      rw [Real.rpow_natCast, neg_one_mul] at this
      exact this.trans (le_max_right _ _)
  rw [norm_smul, norm_smul, norm_mul, norm_pow, norm_mul, Complex.norm_real, norm_exp_ofReal_mul_I,
    mul_one, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have he : Real.exp (-c * r) = (r ^ n * Real.exp (-r)) * Real.exp (-(c - 1) * r) / r ^ n := by
    rw [mul_assoc, ← Real.exp_add]
    field_simp
    ring_nf
  have hrn : 0 < r ^ n := pow_pos hr n
  calc Real.exp (-c * r) * (r ^ n * ‖cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4))‖)
      = (r ^ n * Real.exp (-r)) * (Real.exp (-(c - 1) * r) *
          ‖cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4))‖) := by
        rw [he]; field_simp
    _ ≤ max 1 K * (Real.exp (-(c - 1) * r) * ‖cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4))‖) := by
        gcongr
/-- Laplace form of the repeated erfc integral:
`iⁿerfc z = 2 π^{-1/2} e^{-z²} / (2^{n+1} n!) ∫₀^∞ e^{-zs} sⁿ e^{-s²/4} ds`. -/
theorem IteratedErfcLaplace.iteratedErfc_eq_laplace (n : ℕ) (z : ℂ) :
    iteratedErfc n z = 2 / Real.sqrt π * cexp (-z ^ 2) / (2 ^ (n + 1) * (n.factorial : ℂ)) *
      ∫ s in Ioi (0 : ℝ), cexp (-(z * s)) * ((s : ℂ) ^ n * cexp (-((s : ℂ) ^ 2 / 4))) := by
  have hn1 : (n : ℤ) ≠ -1 := by omega
  have hn0 : ¬ (n : ℤ) < 0 := by omega
  simp only [iteratedErfc, hn1, hn0, ↓reduceIte, Int.toNat_natCast]
  have h2 := integral_comp_mul_left_Ioi
    (fun t : ℝ => cexp (-(z * t)) * ((t : ℂ) ^ n * cexp (-((t : ℂ) ^ 2 / 4)))) 0
    (two_pos : (0 : ℝ) < 2)
  rw [mul_zero] at h2
  have hcomp : ∫ s in Ioi (0 : ℝ), cexp (-(z * ((2 * s : ℝ) : ℂ))) *
      ((((2 * s : ℝ) : ℂ)) ^ n * cexp (-((((2 * s : ℝ) : ℂ)) ^ 2 / 4))) =
      ∫ s in Ioi (0 : ℝ), (2 ^ n * (n.factorial : ℂ) * cexp (z ^ 2)) *
        ((s : ℂ) ^ n / (n.factorial : ℂ) * cexp (-(z + s) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    rw [mul_pow]
    field_simp
    have he : cexp (-(z * 2 * s)) * cexp (-(2 ^ 2 * (s : ℂ) ^ 2 / 4)) =
        cexp (z ^ 2) * cexp (-(z + s) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
    linear_combination (s : ℂ) ^ n * he
  rw [hcomp, integral_const_mul] at h2
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hE : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by rw [← Complex.exp_add]; simp
  rw [Complex.real_smul] at h2
  generalize (∫ s in Ioi (0 : ℝ), cexp (-(z * s)) * ((s : ℂ) ^ n * cexp (-((s : ℂ) ^ 2 / 4)))) = I2
    at h2 ⊢
  generalize (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n / (n.factorial : ℂ) * cexp (-(z + t) ^ 2)) = I1
    at h2 ⊢
  push_cast at h2
  have hI2 : I2 = 2 * (2 ^ n * (n.factorial : ℂ) * cexp (z ^ 2) * I1) := by
    rw [h2]; ring
  rw [hI2]
  field_simp
  linear_combination (-(2 * 2 ^ n * I1)) * hE

/-- Rotated Laplace form of the repeated erfc integral, valid for every complex `z` and
`|θ| < π/4`. -/
theorem IteratedErfcLaplace.iteratedErfc_eq_rotate (n : ℕ) {θ : ℝ} (hθ : |θ| < π / 4) (z : ℂ) :
    iteratedErfc n z = 2 / Real.sqrt π * cexp (-z ^ 2) / (2 ^ (n + 1) * (n.factorial : ℂ)) *
      (exp (θ * I) * ∫ r in Ioi (0 : ℝ), cexp (-(z * exp (θ * I) * r)) *
        ((((r : ℂ) * exp (θ * I)) ^ n) * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4)))) := by
  have hL : Differentiable ℂ (fun w : ℂ => ∫ r in Ioi (0 : ℝ), cexp (-(w * r)) •
      ((((r : ℂ) * exp (θ * I)) ^ n) * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4)))) := fun w =>
    (differentiableOn_integral_cexp_neg_mul_smul
      (IteratedErfcLaplace.integrableOn_pow_gauss_rotate n (w.re - 1) hθ)).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
  simp only [smul_eq_mul] at hL
  have hd2 : Differentiable ℂ (fun z : ℂ => 2 / Real.sqrt π * cexp (-z ^ 2) /
      (2 ^ (n + 1) * (n.factorial : ℂ)) * (exp (θ * I) * ∫ r in Ioi (0 : ℝ),
        cexp (-(z * exp (θ * I) * r)) *
        ((((r : ℂ) * exp (θ * I)) ^ n) * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4))))) := by
    have := hL.comp (differentiable_id.mul_const (exp (θ * I)))
    exact (((differentiable_const _).mul (by fun_prop)).div_const _).mul
      ((differentiable_const _).mul this)
  have hreal : ∀ x : ℝ, 0 < x → iteratedErfc n x = 2 / Real.sqrt π * cexp (-(x : ℂ) ^ 2) /
      (2 ^ (n + 1) * (n.factorial : ℂ)) * (exp (θ * I) * ∫ r in Ioi (0 : ℝ),
        cexp (-((x : ℂ) * exp (θ * I) * r)) *
        ((((r : ℂ) * exp (θ * I)) ^ n) * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4)))) := by
    intro x hx
    rw [IteratedErfcLaplace.iteratedErfc_eq_laplace n x]
    congr 1
    have hy : ∀ y ∈ [[0, θ]], |y| ≤ π / 4 := fun y hy =>
      (abs_le_abs_of_mem_uIcc_zero hy).trans hθ.le
    refine integral_cexp_neg_mul_mul_eq_rotate (F := fun t => t ^ n * cexp (-(t ^ 2 / 4)))
      (σ := 1) (C := 1) (k := n) one_pos (fun r _ y _ => by fun_prop)
      (fun r hr hr1 y hy' => ?_) (fun r hr y hy' => ?_) (fun y hy' => ?_)
    · rw [sub_self, Real.rpow_zero, mul_one, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le]
      have h1 : r ^ n ≤ 1 := pow_le_one₀ hr.le hr1
      have h2 := norm_cexp_neg_ofReal_mul_exp_ofReal_mul_I_sq_le_one r (hy y hy')
      calc r ^ n * _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · rw [one_mul, Real.rpow_natCast, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith)]
      have h2 := norm_cexp_neg_ofReal_mul_exp_ofReal_mul_I_sq_le_one r (hy y hy')
      calc r ^ n * _ ≤ r ^ n * 1 := by gcongr
        _ = r ^ n := mul_one _
    · rw [re_ofReal_mul, exp_ofReal_mul_I_re]
      have := hy y hy'
      exact mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le y, Real.pi_pos],
        by linarith [le_abs_self y, Real.pi_pos]⟩)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), iteratedErfc n w = 2 / Real.sqrt π * cexp (-w ^ 2) /
      (2 ^ (n + 1) * (n.factorial : ℂ)) * (exp (θ * I) * ∫ r in Ioi (0 : ℝ),
        cexp (-(w * exp (θ * I) * r)) *
        ((((r : ℂ) * exp (θ * I)) ^ n) * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4)))) := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      simpa using Complex.tendsto_ofReal_nhdsNE 1
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with r hr
    exact hreal r hr
  exact ((differentiable_iteratedErfc n).differentiableOn.analyticOnNhd isOpen_univ
    ).eqOn_of_preconnected_of_frequently_eq
    (hd2.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) hfreq
    (mem_univ z)

/-- Taylor remainders of `tⁿ e^{-t²/4}` along a ray, in the form required by Watson's lemma
with `μ = n + 1`. -/
theorem IteratedErfcLaplace.pow_gauss_sub_sum_isBigO (n : ℕ) (θ : ℝ) (N : ℕ) :
    (fun r : ℝ => ((r : ℂ) * exp (θ * I)) ^ n * cexp (-(((r : ℂ) * exp (θ * I)) ^ 2 / 4)) -
      ∑ k ∈ Finset.range N,
        (((r : ℂ) * exp (θ * I)) ^ ((k : ℂ) + ((n : ℂ) + 1) - 1)) • gaussQuarterCoeff k)
      =O[𝓝[>] 0] fun r => r ^ ((N : ℝ) + ((n : ℂ) + 1).re - 1) := by
  have h1 : (fun r : ℝ => ((r : ℂ) * exp (θ * I)) ^ n) =O[𝓝[>] 0] fun r : ℝ => r ^ n := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)
    rw [norm_pow, norm_mul, Complex.norm_real, norm_exp_ofReal_mul_I, mul_one, norm_pow, one_mul]
  have h := h1.mul (gauss_sub_sum_isBigO θ N)
  refine h.congr' (Eventually.of_forall fun r => ?_) ?_
  · simp only [add_sub_cancel_right, cpow_natCast, smul_eq_mul, mul_sub,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (k : ℂ) + ((n : ℂ) + 1) - 1 = ((k + n : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
      pow_add]
    ring
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    simp only [one_re, add_sub_cancel_right, add_re, natCast_re]
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    ring

/-- `iⁿerfc z ~ 2π^{-1/2} e^{-z²} ∑ (-1)ᵐ (2m+n)!/(n! m!) (2z)^{-n-1-2m}` in a rotated sector. -/
theorem IteratedErfcLaplace.iteratedErfc_rotatedSector (n : ℕ) {θ δ : ℝ}
    (hθ : |θ| < π / 4) (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap (fun z : ℂ => z * exp (θ * I)) (sectorAtTop δ))
      (fun m z => 2 / Real.sqrt π * exp (-z ^ 2) / (2 * z) ^ (n + 1 + 2 * m))
      (fun m => (-1 : ℂ) ^ m * (2 * m + n).factorial / ((n.factorial : ℂ) * m.factorial))
      (iteratedErfc n) := by
  have hθ' : |θ| < π / 2 := by linarith [Real.pi_pos]
  have hW := hasAsymptoticExpansion_integral_cexp_smul_rotate_comap
    (F := fun t => t ^ n * cexp (-(t ^ 2 / 4))) (a := gaussQuarterCoeff) (μ := (n : ℂ) + 1)
    (c := 0) hθ' (by simp; positivity) hδ (IteratedErfcLaplace.integrableOn_pow_gauss_rotate n 0 hθ)
    (IteratedErfcLaplace.pow_gauss_sub_sum_isBigO n θ)
  have hE := hW.even (fun m => by
    have : ¬ Even (2 * m + 1) := by simp
    simp [gaussQuarterCoeff, this])
  set c0 : ℂ := 2 / Real.sqrt π / (2 ^ (n + 1) * (n.factorial : ℂ)) with hc0
  have h3 := (hE.const_smul c0).smul_left (fun z : ℂ => cexp (-z ^ 2))
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  refine ((h3.congr' (Eventually.of_forall fun z => ?_)).smul_scale
    (κ := fun m => (Real.sqrt π / 2 : ℂ) * 2 ^ (n + 1 + 2 * m))
    (ψ := fun m z => 2 / Real.sqrt π * exp (-z ^ 2) / (2 * z) ^ (n + 1 + 2 * m))
    fun m => Eventually.of_forall fun z => ?_).congr_coeff (congrFun ?_)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [IteratedErfcLaplace.iteratedErfc_eq_rotate n hθ z, hc0]
    ring
  · simp only
    rw [show -(((2 * m : ℕ) : ℂ) + ((n : ℂ) + 1)) = -((n + 1 + 2 * m : ℕ) : ℂ) by push_cast; ring,
      cpow_neg, cpow_natCast, mul_pow]
    field_simp
  · funext m
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    simp only [Pi.smul_apply, smul_eq_mul, gaussQuarterCoeff, even_two_mul, ite_true,
      show 2 * m / 2 = m by omega, hc0]
    rw [show ((2 * m : ℕ) : ℂ) + ((n : ℂ) + 1) = ((2 * m + n : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
    rw [div_pow, pow_add 2 (n + 1), pow_mul]
    have h4 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    norm_num
    field_simp

/-- The asymptotic expansion `iⁿerfc z ~ (2/√π) e^{-z²} ∑ₘ (-1)^m (2m+n)!/(n! m! (2z)^{n+2m+1})`
as `z → ∞` in `|ph z| ≤ 3π/4 - δ` (DLMF 7.18.14). -/
@[dlmf 7.18.E14]
theorem iteratedErfc_asymptotic (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (sector (3*π/4-δ)) (fun m z => 2/Real.sqrt π*exp (-z^2)/(2*z)^(n+1+2*m))
        (fun m => (-1 : ℂ)^m*(2*m+n).factorial/((n.factorial : ℂ)*m.factorial))
        (iteratedErfc n) := by
  set d := min δ (π / 4) with hd
  have hd0 : 0 < d := lt_min hδ (by positivity)
  have hdδ : d ≤ δ := min_le_left _ _
  have hdπ : d ≤ π / 4 := min_le_right _ _
  have hcov := le_sup_comap_rotate (α := 3 * π / 4 - δ) (β := π / 4 - d / 2) (γ := π / 2 - d / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hcos : 0 < Real.cos (π / 2 - d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hβ : |π / 4 - d / 2| < π / 4 := by
    rw [abs_lt]; constructor <;> linarith
  have h1 := IteratedErfcLaplace.iteratedErfc_rotatedSector n (θ := -(π / 4 - d / 2))
      (by rwa [abs_neg]) hcos
  have h2 := IteratedErfcLaplace.iteratedErfc_rotatedSector n (θ := π / 4 - d / 2) hβ hcos
  exact (h1.sup h2).mono hcov

/-- Compatibility spelling for the noninteger logarithmic connection expression. -/
@[deprecated iteratedErfc_kummerUConnectionOnLog (since := "2026-11-14")]
alias iteratedErfc_kummerUOnLog := iteratedErfc_kummerUConnectionOnLog

end DLMF.Confluent
