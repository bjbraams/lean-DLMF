/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LogarithmicAsymptotics
import DLMFMathlib.Analysis.Asymptotics.McMahonCoefficients
import DLMFMathlib.Analysis.Asymptotics.ComplexPowerSeries
import DLMF.Bessel.OrderAndZeroProperties
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.RingTheory.PowerSeries.Log
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Complete McMahon expansions with effective formal coefficients

Olver, *Asymptotics and Special Functions*, Chapter 7, §6.5 and §7,
pp. 247–249. The formal phase is the zero-constant
primitive of `(P Q'-Q P')/(P²+Q²)`, hence `atan(Q/P)` as a formal germ.
Generic McMahon reversion then determines every zero correction coefficient.
Both enumerations are complete; Y indexing is continued from order one half
on the component `nu>-1/2`, where no positive zero disappears at the origin.
-/

public noncomputable section

open Complex Filter Asymptotics PowerSeries
open scoped Real Topology ComplexConjugate

namespace DLMF.Bessel

/-- The even formal Hankel amplitude `P`, including its unit constant coefficient.
Olver, Chapter 7, §6.5. -/
@[expose]
def hankelCosineSeries (ν : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n % 2 = 0 then (-1 : ℂ) ^ (n / 2) * largeArgumentCoefficient ν n
    else 0

/-- The odd formal Hankel amplitude `Q`.
Olver, Chapter 7, §6.5. -/
@[expose]
def hankelSineSeries (ν : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n % 2 = 1 then
    (-1 : ℂ) ^ ((n - 1) / 2) * largeArgumentCoefficient ν n else 0

/-- The actual zero-constant arctangent phase coefficient algorithm, formed by a
formal derivative and primitive. No analytic sum of this generally divergent series
is used. Olver, Chapter 7, §6.5. -/
@[expose]
def besselZeroPhaseSeries (ν : ℂ) : ℂ⟦X⟧ :=
  let P := hankelCosineSeries ν
  let Q := hankelSineSeries ν
  PowerSeries.mk fun n => if n = 0 then 0 else
    PowerSeries.coeff (n - 1)
      ((P * PowerSeries.derivative Q - Q * PowerSeries.derivative P) * (P ^ 2 + Q ^ 2)⁻¹) /
      (n : ℂ)

/-- The complete correction series obtained by formal McMahon inversion of the actual
Bessel tangent equation. Olver, Chapter 7, §6.5. -/
@[expose]
def besselZeroCorrectionSeries (ν : ℂ) : ℂ⟦X⟧ := mcMahonSeries (besselZeroPhaseSeries ν)

/-- The even Hankel coefficient formula. -/
theorem hankelCosineSeries_def (ν : ℂ) : hankelCosineSeries ν =
    PowerSeries.mk (fun n => if n % 2 = 0 then
      (-1 : ℂ) ^ (n / 2) * largeArgumentCoefficient ν n else 0) := rfl

/-- The odd Hankel coefficient formula. -/
theorem hankelSineSeries_def (ν : ℂ) : hankelSineSeries ν =
    PowerSeries.mk (fun n => if n % 2 = 1 then
      (-1 : ℂ) ^ ((n - 1) / 2) * largeArgumentCoefficient ν n else 0) := rfl

/-- The explicit formal phase derivative and primitive. -/
theorem besselZeroPhaseSeries_def (ν : ℂ) : besselZeroPhaseSeries ν =
    let P := hankelCosineSeries ν
    let Q := hankelSineSeries ν
    PowerSeries.mk (fun n => if n = 0 then 0 else
      PowerSeries.coeff (n - 1)
        ((P * PowerSeries.derivative Q - Q * PowerSeries.derivative P) * (P ^ 2 + Q ^ 2)⁻¹) /
        (n : ℂ)) := rfl

/-- The defining complete reversion algorithm. -/
theorem besselZeroCorrectionSeries_def (ν : ℂ) :
    besselZeroCorrectionSeries ν = mcMahonSeries (besselZeroPhaseSeries ν) := rfl

/-- The first four coefficients of the formal Bessel tangent phase, obtained from
`(P Q′ - Q P′)/(P² + Q²)` and its zero-constant primitive. -/
theorem coeff_besselZeroPhaseSeries_le_three (ν : ℂ) :
    ![coeff 0 (besselZeroPhaseSeries ν), coeff 1 (besselZeroPhaseSeries ν),
      coeff 2 (besselZeroPhaseSeries ν), coeff 3 (besselZeroPhaseSeries ν)] =
      ![0, largeArgumentCoefficient ν 1, 0,
        -largeArgumentCoefficient ν 3 + largeArgumentCoefficient ν 1 *
          largeArgumentCoefficient ν 2 - largeArgumentCoefficient ν 1 ^ 3 / 3] := by
  let P := hankelCosineSeries ν
  let Q := hankelSineSeries ν
  let V := (P ^ 2 + Q ^ 2)⁻¹
  have hP0 : coeff 0 P = 1 := by simp [P, hankelCosineSeries]
  have hP1 : coeff 1 P = 0 := by simp [P, hankelCosineSeries]
  have hP2 : coeff 2 P = -largeArgumentCoefficient ν 2 := by simp [P, hankelCosineSeries]
  have hQ0 : coeff 0 Q = 0 := by simp [Q, hankelSineSeries]
  have hQ1 : coeff 1 Q = largeArgumentCoefficient ν 1 := by simp [Q, hankelSineSeries]
  have hQ2 : coeff 2 Q = 0 := by simp [Q, hankelSineSeries]
  have hQ3 : coeff 3 Q = -largeArgumentCoefficient ν 3 := by simp [Q, hankelSineSeries]
  have hU0 : constantCoeff (P ^ 2 + Q ^ 2) ≠ 0 := by
    simp only [map_add, map_pow, ← coeff_zero_eq_constantCoeff_apply, hP0, hQ0]
    norm_num
  have hV0 : coeff 0 V = 1 := by
    dsimp only [V]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, map_add, map_pow, map_pow]
    simp only [← coeff_zero_eq_constantCoeff_apply, hP0, hQ0]
    norm_num
  have hmul : V * (P ^ 2 + Q ^ 2) = 1 := PowerSeries.inv_mul_cancel _ hU0
  have hV1 : coeff 1 V = 0 := by
    have he := congrArg (coeff 1) hmul
    simp [coeff_mul, pow_two, Finset.Nat.antidiagonal_succ, hP0, hP1, hQ0, hQ1, hV0] at he
    exact he
  have hV2 : coeff 2 V = 2 * largeArgumentCoefficient ν 2 -
      largeArgumentCoefficient ν 1 ^ 2 := by
    have he := congrArg (coeff 2) hmul
    simp [coeff_mul, pow_two, Finset.Nat.antidiagonal_succ, hP0, hP1, hP2,
      hQ0, hQ1, hQ2, hV0, hV1] at he
    linear_combination he
  have hphase (n : ℕ) : coeff n (besselZeroPhaseSeries ν) =
      if n = 0 then 0 else coeff (n - 1) ((P * derivative Q - Q * derivative P) * V) /
        (n : ℂ) := by simp only [besselZeroPhaseSeries, coeff_mk, P, Q, V]
  ext i
  fin_cases i <;>
    simp [hphase, coeff_mul, coeff_derivative, Finset.Nat.antidiagonal_succ,
      hP0, hP1, hP2, hQ0, hQ1, hQ2, hQ3, hV0, hV1, hV2]
  ring


/-- The first four correction coefficients recover the printed McMahon terms.
Olver, Chapter 7, §6.5, (6.03), pp. 247–248. -/
theorem coeff_besselZeroCorrectionSeries_le_three (ν : ℂ) :
    ![PowerSeries.coeff 0 (besselZeroCorrectionSeries ν),
      PowerSeries.coeff 1 (besselZeroCorrectionSeries ν),
      PowerSeries.coeff 2 (besselZeroCorrectionSeries ν),
      PowerSeries.coeff 3 (besselZeroCorrectionSeries ν)] =
      ![0, -(4 * ν ^ 2 - 1) / 8, 0,
        -4 * (4 * ν ^ 2 - 1) * (28 * ν ^ 2 - 31) / (3 * 8 ^ 3)] := by
  have hp := coeff_besselZeroPhaseSeries_le_three ν
  have hp0 : coeff 0 (besselZeroPhaseSeries ν) = 0 := by
    simpa using congrFun hp (0 : Fin 4)
  have hp1 : coeff 1 (besselZeroPhaseSeries ν) = largeArgumentCoefficient ν 1 := by
    simpa using congrFun hp (1 : Fin 4)
  have hp2 : coeff 2 (besselZeroPhaseSeries ν) = 0 := by
    simpa using congrFun hp (2 : Fin 4)
  have hp3 : coeff 3 (besselZeroPhaseSeries ν) = -largeArgumentCoefficient ν 3 +
      largeArgumentCoefficient ν 1 * largeArgumentCoefficient ν 2 -
        largeArgumentCoefficient ν 1 ^ 3 / 3 := by
    simpa using congrFun hp (3 : Fin 4)
  have hs := mcMahonSeries_coeff_le_two (besselZeroPhaseSeries ν)
  have h0 : coeff 0 (besselZeroCorrectionSeries ν) = 0 := by
    simpa only [besselZeroCorrectionSeries, hp0, neg_zero] using hs.1
  have h1 : coeff 1 (besselZeroCorrectionSeries ν) = -largeArgumentCoefficient ν 1 := by
    simpa only [besselZeroCorrectionSeries, hp1] using hs.2.1
  have h2 : coeff 2 (besselZeroCorrectionSeries ν) = 0 := by
    simpa only [besselZeroCorrectionSeries, hp0, hp1, hp2, zero_mul, neg_zero,
      sub_zero, add_zero] using hs.2.2
  have h3 := mcMahonSeries_coeff_three (besselZeroPhaseSeries ν)
  ext i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceFinMk, h0, h1, h2]
  · norm_num [largeArgumentCoefficient_succ, largeArgumentCoefficient_zero]
    ring
  · rw [besselZeroCorrectionSeries, h3, hp0, hp1, hp2, hp3]
    norm_num [largeArgumentCoefficient_succ, largeArgumentCoefficient_zero]
    ring

/-- Conjugation formula for the large-argument coefficients. -/
private theorem conj_largeArgumentCoefficient (ν : ℝ) (n : ℕ) :
    conj (largeArgumentCoefficient (ν : ℂ) n) = largeArgumentCoefficient (ν : ℂ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [largeArgumentCoefficient_succ]
    simp [map_div₀, map_ofNat, ih]

/-- Identify the normalized Hankel series in coefficient form. -/
private theorem normalizedHankelSeries_eq (ν : ℝ) :
    (PowerSeries.mk fun n => I ^ n * largeArgumentCoefficient ν n) =
      hankelCosineSeries ν + C I * hankelSineSeries ν := by
  ext n
  simp only [coeff_mk, map_add, coeff_C_mul, hankelCosineSeries, hankelSineSeries]
  by_cases hn : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    have hI : I ^ n = (-1 : ℂ) ^ (n / 2) := by
      conv_lhs => rw [he, pow_mul, I_sq]
    simp [hn, hI]
  · have hn' : n % 2 = 1 := by omega
    have he : n = 2 * ((n - 1) / 2) + 1 := by omega
    have hI : I ^ n = I * (-1 : ℂ) ^ ((n - 1) / 2) := by
      conv_lhs => rw [he, pow_succ, pow_mul, I_sq, mul_comm]
    simp [hn', hI, mul_assoc]

/-- Formal power series differentiation commutes with conjugation of coefficients. -/
private theorem derivative_map_conj (F : ℂ⟦X⟧) :
    derivative (PowerSeries.map (starRingEnd ℂ) F) =
      PowerSeries.map (starRingEnd ℂ) (derivative F) := by
  ext n
  simp [coeff_derivative, map_mul]

/-- Identify the formal logarithmic series with the logarithm. -/
private theorem logSeries_eq_log : logSeries = PowerSeries.log ℂ := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [coeff_logSeries]
  · rw [coeff_logSeries, coeff_log, ite_eq_right hn, map_div₀, map_pow, map_neg, map_one,
      map_natCast]

/-- Imaginary coefficients of the logarithm of the normalized Hankel expansion. -/
private theorem coeff_logOf_normalizedHankelSeries_im (ν : ℝ) (n : ℕ) :
    (↑((coeff n (logOf (PowerSeries.mk fun k =>
      I ^ k * largeArgumentCoefficient ν k))).im) : ℂ) = coeff n (besselZeroPhaseSeries ν) := by
  let P := hankelCosineSeries (ν : ℂ)
  let Q := hankelSineSeries (ν : ℂ)
  let T : ℂ⟦X⟧ := PowerSeries.mk fun k => I ^ k * largeArgumentCoefficient ν k
  let S : ℂ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map (starRingEnd ℂ)
  let A := logOf T
  let R := C (-I / 2) * (A - S A)
  have hT : T = P + C I * Q := normalizedHankelSeries_eq ν
  have hP : S P = P := by
    ext k
    simp only [S, P, coeff_map, hankelCosineSeries, coeff_mk]
    split_ifs <;> simp [conj_largeArgumentCoefficient]
  have hQ : S Q = Q := by
    ext k
    simp only [S, Q, coeff_map, hankelSineSeries, coeff_mk]
    split_ifs <;> simp [conj_largeArgumentCoefficient]
  have hSI : S (C I) = C (-I) := by simp [S]
  have hST : S T = P - C I * Q := by
    rw [hT, map_add, map_mul, hP, hQ, hSI, map_neg, neg_mul, sub_eq_add_neg]
  have hnorm : T * S T = P ^ 2 + Q ^ 2 := by
    have hI : (C I : ℂ⟦X⟧) ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
    rw [hST, hT]
    linear_combination -(Q ^ 2) * hI
  have hT0 : constantCoeff T = 1 := by simp [T]
  have hN0 : constantCoeff (P ^ 2 + Q ^ 2) ≠ 0 := by
    simp [P, Q, hankelCosineSeries, hankelSineSeries]
  have hSub : HasSubst (T - 1) := HasSubst.of_constantCoeff_zero' (by simp [hT0])
  have hg : (derivative (PowerSeries.log ℂ)).subst (T - 1) * T = 1 := by
    have h := congrArg (fun F : ℂ⟦X⟧ => F.subst (T - 1))
      (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
    simp only [subst_mul hSub, subst_add hSub, subst_X hSub] at h
    have h1 : (1 : ℂ⟦X⟧).subst (T - 1) = 1 := by rw [← coe_substAlgHom hSub, map_one]
    rwa [h1, show 1 + (T - 1) = T by ring] at h
  have hAT : derivative A * T = derivative T := by
    rw [show A = (PowerSeries.log ℂ).subst (T - 1) from rfl, derivative_subst hSub,
      map_sub, derivative_one, sub_zero, mul_right_comm, hg, one_mul]
  have hSAT : derivative (S A) * S T = derivative (S T) := by
    have h := congrArg S hAT
    simpa only [map_mul, S, ← derivative_map_conj] using h
  have hcross : derivative (A - S A) * (P ^ 2 + Q ^ 2) =
      derivative T * S T - derivative (S T) * T := by
    rw [← hnorm, map_sub, sub_mul, ← mul_assoc, hAT,
      mul_comm T (S T), ← mul_assoc, hSAT]
  have hprod : derivative T * S T - derivative (S T) * T =
      C (2 * I) * (P * derivative Q - Q * derivative P) := by
    rw [hST, hT]
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero,
      add_zero, map_mul, map_ofNat]
    ring
  have hscale : C (-I / 2) * C (2 * I) = (1 : ℂ⟦X⟧) := by
    rw [← map_mul, show (-I / 2) * (2 * I) = 1 by linear_combination -I_sq, map_one]
  have hRprod : derivative R * (P ^ 2 + Q ^ 2) = P * derivative Q - Q * derivative P := by
    dsimp only [R]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
      mul_assoc, hcross, hprod,
      ← mul_assoc, hscale, one_mul]
  have hRder : derivative R =
      (P * derivative Q - Q * derivative P) * (P ^ 2 + Q ^ 2)⁻¹ := by
    rw [← hRprod, mul_assoc, PowerSeries.mul_inv_cancel _ hN0, mul_one]
  have hcoeff (k : ℕ) : coeff k R = (↑((coeff k A).im) : ℂ) := by
    dsimp only [R]
    rw [coeff_C_mul, map_sub]
    change (-I / 2) * (coeff k A - coeff k (PowerSeries.map (starRingEnd ℂ) A)) = _
    rw [coeff_map]
    apply Complex.ext
    · simp [mul_re, div_ofNat_re, div_ofNat_im]
      ring
    · simp [mul_im, div_ofNat_re, div_ofNat_im]
  have hEq : R = besselZeroPhaseSeries ν := by
    ext k
    cases k with
    | zero =>
      rw [hcoeff, coeff_zero_eq_constantCoeff_apply, show constantCoeff A = 0 from
        constantCoeff_logOf hT0]
      simp [besselZeroPhaseSeries, coeff_mk]
    | succ k =>
      have h := congrArg (coeff k) hRder
      rw [coeff_derivative] at h
      rw [besselZeroPhaseSeries_def]
      simp only [coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      change coeff (k + 1) R = coeff k
        ((P * derivative Q - Q * derivative P) * (P ^ 2 + Q ^ 2)⁻¹) / (k + 1 : ℕ)
      have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      rw [← h, Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ hk]
  exact (hcoeff n).symm.trans (congrArg (coeff n) hEq)

/-- Sign change under rescaling the Bessel zero phase series by minus one. -/
private theorem rescale_neg_one_besselZeroPhaseSeries (ν : ℝ) :
    PowerSeries.rescale (-1) (besselZeroPhaseSeries ν) = -besselZeroPhaseSeries ν := by
  let T : ℂ⟦X⟧ := PowerSeries.mk fun n => I ^ n * largeArgumentCoefficient ν n
  let A := logOf T
  have hc : constantCoeff T = 1 := by simp [T]
  have hSub : HasSubst (T - 1) := HasSubst.of_constantCoeff_zero' (by simp [hc])
  have hT : PowerSeries.rescale (-1) T = PowerSeries.map (starRingEnd ℂ) T := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_rescale, coeff_map, T, coeff_mk]
    rw [map_mul, map_pow, conj_I, conj_largeArgumentCoefficient, neg_eq_neg_one_mul I,
      mul_pow, mul_assoc]
  have hA : PowerSeries.rescale (-1) A = PowerSeries.map (starRingEnd ℂ) A := by
    calc
      _ = logOf (PowerSeries.rescale (-1) T) := by
        dsimp only [A, logOf_eq]
        conv_lhs => rw [rescale_eq_subst]
        rw [subst_comp_subst_apply hSub (HasSubst.smul_X' _), ← rescale_eq_subst,
          map_sub, map_one]
      _ = _ := by
        rw [hT]
        dsimp only [A, logOf_eq]
        have h := PowerSeries.map_subst hSub (h := starRingEnd ℂ) (PowerSeries.log ℂ)
        change @Eq (MvPowerSeries Unit ℂ) _ _
        simp only [map_log, map_sub, map_one] at h
        convert h.symm using 1 <;> rfl
  ext n
  have h := congrArg (coeff n) hA
  rw [coeff_rescale, coeff_map] at h
  have hi := congrArg Complex.im h
  have hp : (-1 : ℂ) ^ n = (↑((-1 : ℝ) ^ n) : ℂ) := by
    push_cast
    rfl
  rw [hp, im_ofReal_mul, conj_im] at hi
  rw [coeff_rescale, map_neg, ← coeff_logOf_normalizedHankelSeries_im ν n, hp, ← ofReal_mul,
    ← ofReal_neg]
  exact congrArg Complex.ofReal hi

/-- The fourth correction coefficient vanishes, by oddness of the formal phase. -/
theorem coeff_four_besselZeroCorrectionSeries (ν : ℝ) :
    coeff 4 (besselZeroCorrectionSeries ν) = 0 := by
  let F := (1 + PowerSeries.X * besselZeroPhaseSeries ν) ^ (4 : ℕ)
  have he : PowerSeries.rescale (-1) F = F := by
    dsimp only [F]
    rw [map_pow, map_add, map_one, map_mul, rescale_neg_one_X,
      rescale_neg_one_besselZeroPhaseSeries, neg_mul_neg]
  have hh := congrArg (coeff 5) he
  rw [coeff_rescale] at hh
  have hf : coeff 5 F = 0 := by
    norm_num at hh
    linear_combination -hh / 2
  have h := natCast_mul_coeff_mcMahonSeries (besselZeroPhaseSeries ν) (n := 4) (by decide)
  change (4 : ℂ) * coeff 4 (besselZeroCorrectionSeries ν) = -coeff 5 F at h
  rw [hf, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- Eventual formula for the imaginary logarithm of the normalized real Hankel wave. -/
private theorem eventually_log_normalizedRealHankel_im (ν : ℝ) :
    (fun x => (Complex.log (normalizedRealHankel ν x)).im) =ᶠ[atTop]
      fun x => realHankelPhase ν x - realHankelLeadingPhase ν x := by
  let e (x : ℝ) := realHankelPhase ν x - realHankelLeadingPhase ν x
  have he : ∀ᶠ x in atTop, |e x| < π := by
    have h := (tendsto_realHankelPhase_sub_leading ν).abs
    exact h.eventually (Iio_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with x he' hx
  let H := hankelH1 ν x
  let r := Real.sqrt (π * x / 2) * ‖H‖
  have hH : 0 < ‖H‖ := norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx)
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr (by positivity)) hH
  have hphase : H = exp ((realHankelPhase ν x : ℂ) * I) * (‖H‖ : ℂ) :=
    ((eq_div_iff (ofReal_ne_zero.mpr hH.ne')).mp (exp_realHankelPhase_mul_I ν hx)).symm
  have hF : normalizedRealHankel ν x = (r : ℂ) * exp ((e x : ℂ) * I) := by
    have hE : exp (-I * (realHankelLeadingPhase ν x : ℂ)) *
        exp ((realHankelPhase ν x : ℂ) * I) = exp ((e x : ℂ) * I) := by
      rw [← exp_add]
      congr 1
      dsimp only [e]
      push_cast
      ring
    change (Real.sqrt (π * x / 2) : ℂ) * exp (-I * (realHankelLeadingPhase ν x : ℂ)) * H = _
    rw [hphase, show (r : ℂ) = (Real.sqrt (π * x / 2) : ℂ) * (‖H‖ : ℂ) from ofReal_mul _ _,
      ← hE]
    ring
  have ha : toIocMod Real.two_pi_pos (-π) (e x) = e x :=
    (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr
      ⟨(abs_lt.mp he').1, by linarith [(abs_lt.mp he').2]⟩
  rw [Complex.log_im, hF, arg_real_mul _ hr, arg_exp_mul_I, ha]

/-- The reciprocal of a real variable tends to complex zero at infinity. -/
private theorem tendsto_inv_ofReal_zero_atTop :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
  have h := continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using h

/-- Power series asymptotics of the real Hankel phase after subtracting the leading phase. -/
private theorem hasAsymptoticPowerSeries_realHankelPhase_sub_leading (ν : ℝ) :
    HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹) (besselZeroPhaseSeries ν)
      (fun x => (↑(realHankelPhase ν x - realHankelLeadingPhase ν x : ℝ) : ℂ)) := by
  let T : ℂ⟦X⟧ := PowerSeries.mk fun n => I ^ n * largeArgumentCoefficient ν n
  let F := normalizedRealHankel ν
  let A := logOf T
  have hT : constantCoeff T = 1 := by simp [T]
  have hLog : HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹) A
      (fun x => Complex.log (F x)) := by
    have h := (hasAsymptoticPowerSeries_normalizedRealHankel ν).log tendsto_inv_ofReal_zero_atTop
      (show constantCoeff T ∈ Complex.slitPlane by rw [hT]; exact Or.inl (by simp))
    simpa only [F, A, T, hT, Complex.log_one, map_zero, zero_add, inv_one, map_one,
      one_mul, logSeries_eq_log, logOf_eq] using h
  have hProj : HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹) (besselZeroPhaseSeries ν)
      (fun x => (↑((Complex.log (F x)).im) : ℂ)) := by
    intro N
    obtain ⟨K, hK⟩ := (hLog N).bound
    refine IsBigO.of_bound K ?_
    filter_upwards [hK] with x hx
    let V : ℂ := Complex.log (F x) -
      ∑ n ∈ Finset.range N, (((x : ℂ)⁻¹) ^ n) * coeff n A
    have hV : ((V.im : ℝ) : ℂ) = ((Complex.log (F x)).im : ℂ) -
        ∑ n ∈ Finset.range N, (((x : ℂ)⁻¹) ^ n) * coeff n (besselZeroPhaseSeries ν) := by
      simp only [V, sub_im, Complex.im_sum, ofReal_sub, ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← ofReal_inv, ← ofReal_pow, im_ofReal_mul, ofReal_mul,
        ← coeff_logOf_normalizedHankelSeries_im ν n]
    simp only [smul_eq_mul, ← hV]
    calc
      _ = |V.im| := by rw [norm_real, Real.norm_eq_abs]
      _ ≤ ‖V‖ := abs_im_le_norm _
      _ ≤ _ := by simpa only [V, smul_eq_mul] using hx
  refine hProj.congr' ?_
  filter_upwards [eventually_log_normalizedRealHankel_im ν] with x hx
  exact congrArg Complex.ofReal hx

/-- The full all-orders J-zero expansion for its complete ordered positive enumeration.
Olver, Chapter 7, §6.5, pp. 247–248. -/
@[dlmf 10.21.E19
  "stronger than DLMF: complete series by McMahon inversion, -1 < ν in place of 0 ≤ ν"]
theorem Real.hasAsymptoticPowerSeries_besselJ_positive_zeros {ν : ℝ} (hν : -1 < ν)
    (j : ℕ → ℝ) (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (besselJ ν x = 0 ↔ ∃ n, j n = x))
    (hjlim : Tendsto j atTop atTop) :
    let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
    HasAsymptoticPowerSeries atTop (fun n => (β n : ℂ)⁻¹)
      (besselZeroCorrectionSeries ν) (fun n => ((j n - β n : ℝ) : ℂ)) := by
  let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
  have hp := realHankelPhase_eq_of_besselJ_positive_zeros hν j hjpos hjmono hjrange
  have h := (hasAsymptoticPowerSeries_realHankelPhase_sub_leading ν).mcMahon_inversion
    (ξ := fun x : ℝ => (x : ℂ)) tendsto_inv_ofReal_zero_atTop
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => Complex.ofReal_ne_zero.mpr hx.ne')
    hjlim (T := fun n => (β n : ℂ)) ?_
  · simpa only [Complex.ofReal_sub, β, besselZeroCorrectionSeries] using h
  · exact Eventually.of_forall fun n => by
      rw [← Complex.ofReal_add]
      congr 1
      rw [realHankelLeadingPhase, hp n]
      dsimp only [β]
      ring

/-- The full all-orders Y-zero expansion with its source-continuous positive indexing.
The range `nu>-1/2` is the complete positive-zero component containing `nu=1/2`.
Olver, Chapter 7, §§6.5–7.3, pp. 247–249. -/
@[dlmf 10.21.E19
  "stronger than DLMF: complete series by McMahon inversion, -1/2 < ν in place of 0 ≤ ν"]
theorem Real.hasAsymptoticPowerSeries_besselY_positive_zeros {ν : ℝ} (hν : -1 / 2 < ν)
    (y : ℕ → ℝ) (hypos : ∀ n, 0 < y n) (hymono : StrictMono y)
    (hyrange : ∀ x : ℝ, 0 < x → (besselY ν x = 0 ↔ ∃ n, y n = x))
    (hylim : Tendsto y atTop atTop) :
    let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 3 / 4) * Real.pi
    HasAsymptoticPowerSeries atTop (fun n => (β n : ℂ)⁻¹)
      (besselZeroCorrectionSeries ν) (fun n => ((y n - β n : ℝ) : ℂ)) := by
  let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 3 / 4) * Real.pi
  have hp := realHankelPhase_eq_of_besselY_positive_zeros (by linarith : -(1 / 2 : ℝ) < ν)
    y hypos hymono hyrange
  have h := (hasAsymptoticPowerSeries_realHankelPhase_sub_leading ν).mcMahon_inversion
    (ξ := fun x : ℝ => (x : ℂ)) tendsto_inv_ofReal_zero_atTop
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => Complex.ofReal_ne_zero.mpr hx.ne')
    hylim (T := fun n => (β n : ℂ)) ?_
  · simpa only [Complex.ofReal_sub, β, besselZeroCorrectionSeries] using h
  · exact Eventually.of_forall fun n => by
      rw [← Complex.ofReal_add]
      congr 1
      rw [realHankelLeadingPhase, hp n]
      dsimp only [β]
      ring

end DLMF.Bessel
