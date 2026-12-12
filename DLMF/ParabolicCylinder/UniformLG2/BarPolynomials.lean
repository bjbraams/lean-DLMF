/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.UniformLG2.NegativeParameterEstimates
import DLMF.ParabolicCylinder.WronskiansAndConnections
import DLMF.ParabolicCylinder.Basic.WeberEquation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Barred coefficients for the positive-parameter uniform expansions

For positive parameter `a = μ²/2`: the barred polynomials `Ū_s`, the amplitude
`A = (t² + 1)^{-1/4}` and the barred coefficients `Ā_s` of DLMF 12.10.27, their Liouville–Green
recursion and their bounds on the whole line.

## Main definitions

* `CylinderUniformExpansion.barPoly`, `CylinderUniformExpansion.qPolynomial`,
  `CylinderUniformExpansion.rPolynomial`: the barred polynomials `Re(i^e P(-it))`, in particular
  `Q_s(t) = Re(i^s u_s(-it))` (DLMF 12.10.27).
* `CylinderUniformExpansion.posAmplitude`, `CylinderUniformExpansion.posAmplitudeDeriv`,
  `CylinderUniformExpansion.posAmplitudeDeriv2`: the amplitude `A = (t² + 1)^{-1/4}` and its
  derivatives.
* `CylinderUniformExpansion.posCoeff`, `CylinderUniformExpansion.posCoeffDeriv`,
  `CylinderUniformExpansion.posCoeffDeriv2`: the coefficients `Ā_s(t) = Q_s(t)/(t² + 1)^{3s/2}`
  and their derivatives.

## Main results

* `CylinderUniformExpansion.P_recursion`: the Liouville–Green recursion for the barred
  coefficients.
* `CylinderUniformExpansion.abs_posCoeff_le`, `CylinderUniformExpansion.abs_posCoeffDeriv_le`:
  bounds for the barred coefficients and their derivatives.
* `CylinderUniformExpansion.tendsto_posCoeff`: the limits of `Ā_s` at `+∞`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open Polynomial

/-! ### Positive parameter: the whole-line expansion and the normalizer identity -/

/-- The barred polynomial `t ↦ Re(i^e P(-it))`, as a real polynomial. -/
@[expose]
noncomputable def CylinderUniformExpansion.barPoly (e : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (P.natDegree + 1), C (P.coeff n * (I^e * (-I)^n).re) * X^n

/-- Evaluation of the barred polynomial. -/
lemma CylinderUniformExpansion.barPoly_eval (e : ℕ) (P : Polynomial ℝ) (t : ℝ) :
    (CylinderUniformExpansion.barPoly e P).eval t = (I^e * aeval (-I * t) P).re := by
  rw [CylinderUniformExpansion.barPoly, eval_finsetSum, aeval_eq_sum_range, Finset.mul_sum,
      Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [Complex.real_smul, show I^e * ((P.coeff n : ℂ) * (-I * t)^n) =
    ((P.coeff n * t^n : ℝ) : ℂ) * (I^e * (-I)^n) by push_cast; ring, Complex.re_ofReal_mul]
  ring

/-- `i^e (-i)^n` is real when `n + e` is even. -/
lemma CylinderUniformExpansion.im_I_pow {e n : ℕ} (h : Even (n + e)) : (I^e * (-I)^n).im = 0 := by
  obtain ⟨k, hk⟩ := h
  have : I^e * (-I)^n = (((-1)^n * (-1)^k : ℝ) : ℂ) := by
    rw [neg_pow, show I^e * ((-1)^n * I^n) = (-1)^n * I^(n+e) by ring, hk, ← two_mul,
      pow_mul, I_sq]
    push_cast; ring
  rw [this, Complex.ofReal_im]

/-- For a polynomial of parity `e`, `i^e P(-it)` is real. -/
lemma CylinderUniformExpansion.barPoly_real {e D : ℕ} {P : Polynomial ℝ}
    (hP : HasParityDegreeSupport e D P) (t : ℝ) :
    I^e * aeval (-I * t) P = (((CylinderUniformExpansion.barPoly e P).eval t : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [CylinderUniformExpansion.barPoly_eval, Complex.ofReal_re]
  · rw [Complex.ofReal_im, aeval_eq_sum_range, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [Complex.real_smul, show I^e * ((P.coeff n : ℂ) * (-I * t)^n) =
      ((P.coeff n * t^n : ℝ) : ℂ) * (I^e * (-I)^n) by push_cast; ring, Complex.im_ofReal_mul]
    by_cases hc : P.coeff n = 0
    · simp [hc]
    · rw [CylinderUniformExpansion.im_I_pow (hP n hc).1, mul_zero]

/-- The barred polynomial has degree at most that of `P`. -/
lemma CylinderUniformExpansion.natDegree_barPoly (e : ℕ) (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    (CylinderUniformExpansion.barPoly e P).natDegree ≤ d := by
  refine (natDegree_sum_le_of_forall_le _ _ fun n hn => ?_)
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := Finset.mem_range.1 hn; omega

/-- Coefficients of the barred polynomial. -/
lemma CylinderUniformExpansion.barPoly_coeff (e : ℕ) (P : Polynomial ℝ) (n : ℕ) :
    (CylinderUniformExpansion.barPoly e P).coeff n = P.coeff n * (I^e * (-I)^n).re := by
  rw [CylinderUniformExpansion.barPoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hn
    have : P.natDegree < n := by simpa using hn
    simp [coeff_eq_zero_of_natDegree_lt this]

/-- The barred polynomial keeps the parity class. -/
lemma CylinderUniformExpansion.barPoly_hasParityDegreeSupport {e D : ℕ} {P : Polynomial ℝ}
    (hP : HasParityDegreeSupport e D P) (e' : ℕ) :
    HasParityDegreeSupport e D (CylinderUniformExpansion.barPoly e' P) := fun n hn => by
  rw [CylinderUniformExpansion.barPoly_coeff] at hn
  exact hP n (left_ne_zero_of_mul hn)

/-- Parity: `P(-t) = (-1)^e P(t)` for `P` of parity `e`. -/
lemma CylinderUniformExpansion.eval_neg {e D : ℕ} {P : Polynomial ℝ}
    (hP : HasParityDegreeSupport e D P) (t : ℝ) :
    P.eval (-t) = (-1)^e * P.eval t := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hc : P.coeff n = 0
  · simp [hc]
  · have h2 : (-1:ℝ)^(n+e) = 1 := (hP n hc).1.neg_one_pow
    have : (-1:ℝ)^n = (-1)^e := by
      calc (-1:ℝ)^n = (-1)^n * ((-1)^e)^2 := by
            rw [← pow_mul, mul_comm e 2, pow_mul]; norm_num
        _ = (-1)^(n+e) * (-1)^e := by ring
        _ = (-1)^e := by rw [h2, one_mul]
    rw [neg_pow, this]; ring

/-- Derivative of `t ↦ i^e P(-it)` (complex-valued). -/
lemma CylinderUniformExpansion.hasDerivAt_aeval (e : ℕ) (P : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => I^e * aeval (-I * t) P)
      (I^(e+3) * aeval (-I * t) (derivative P)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -I * (t:ℂ)) (-I) t := by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul (-I)).comp_ofReal
  have := ((P.hasDerivAt_aeval (-I * (t:ℂ))).comp t h1).const_mul (I^e)
  refine this.congr_deriv ?_
  rw [pow_add, show I^3 = -I by rw [pow_succ, I_sq]; ring]; ring

/-- Derivative of the barred polynomial. -/
lemma CylinderUniformExpansion.hasDerivAt_barPoly (e : ℕ) (P : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun t => (CylinderUniformExpansion.barPoly e P).eval t)
        ((CylinderUniformExpansion.barPoly (e+3) (derivative P)).eval t) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (CylinderUniformExpansion.hasDerivAt_aeval e P t)
  simp only [Function.comp_def, Complex.reCLM_apply] at h
  rw [CylinderUniformExpansion.barPoly_eval]
  exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun x => CylinderUniformExpansion.barPoly_eval e P x)

/-- `Q_s(t) = Re(i^s u_s(-it))` (DLMF 12.10.27). -/
@[expose]
noncomputable def CylinderUniformExpansion.qPolynomial (s : ℕ) : Polynomial ℝ :=
    CylinderUniformExpansion.barPoly s (parabolicCylinderOlverU s)
/-- `R_s(t) = Re(i^{s+1} r_{s-1}(-it))`. -/
@[expose]
noncomputable def CylinderUniformExpansion.rPolynomial (s : ℕ) : Polynomial ℝ :=
    CylinderUniformExpansion.barPoly (s+1) (parabolicCylinderOlverPair s).2

/-- The barred form of DLMF 12.10.11: `(t²+1)Q_s' - 3stQ_s = R_s`. -/
lemma CylinderUniformExpansion.QR_eq (s : ℕ) (t : ℝ) :
    (t^2+1) * (CylinderUniformExpansion.barPoly (s+3) (derivative (parabolicCylinderOlverU s))).eval
        t -
      3*s*t*(CylinderUniformExpansion.qPolynomial s).eval t = (CylinderUniformExpansion.rPolynomial
        s).eval t := by
  have h := congrArg (aeval (-I * (t:ℂ))) (CylinderLiouvilleGreen.olverU_eq s)
  simp only [map_sub, map_mul, map_pow, aeval_X, map_one, aeval_C] at h
  simp only [CylinderUniformExpansion.qPolynomial, CylinderUniformExpansion.rPolynomial,
      CylinderUniformExpansion.barPoly_eval]
  set U' := aeval (-I * (t:ℂ)) (derivative (parabolicCylinderOlverU s))
  set U := aeval (-I * (t:ℂ)) (parabolicCylinderOlverU s)
  set ρ := aeval (-I * (t:ℂ)) (parabolicCylinderOlverPair s).2
  have hI2 : I^2 = -1 := I_sq
  have hc : ((t^2+1 : ℝ) : ℂ) * (I^(s+3) * U') - ((3*s*t : ℝ) : ℂ) * (I^s * U) =
      I^(s+1) * ρ := by
    rw [← h]
    push_cast
    rw [pow_add, pow_add]
    linear_combination (-(3*(t:ℂ)*(s:ℂ)*I^s*U) + I*I^s*U') * hI2
  have := congrArg Complex.re hc
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at this
  linarith

/-- The barred form of DLMF 12.10.12. -/
lemma CylinderUniformExpansion.rPolynomial_succ (s : ℕ) (t : ℝ) :
    (CylinderUniformExpansion.rPolynomial (s+1)).eval t =
        1/8*(3*t^2-2)*(CylinderUniformExpansion.qPolynomial s).eval t -
      3/2*(s+1)*t*(CylinderUniformExpansion.rPolynomial s).eval t +
      1/2*(t^2+1)*(CylinderUniformExpansion.barPoly (s+1+3)
          (derivative (parabolicCylinderOlverPair s).2)).eval t := by
  have h := congrArg (aeval (-I * (t:ℂ))) (CylinderLiouvilleGreen.olverPair_snd_succ s)
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, aeval_C] at h
  simp only [CylinderUniformExpansion.qPolynomial, CylinderUniformExpansion.rPolynomial,
      CylinderUniformExpansion.barPoly_eval]
  have hU : parabolicCylinderOlverU s = (parabolicCylinderOlverPair s).1 := rfl
  rw [hU]
  set U := aeval (-I * (t:ℂ)) (parabolicCylinderOlverPair s).1
  set ρ := aeval (-I * (t:ℂ)) (parabolicCylinderOlverPair s).2
  set ρ' := aeval (-I * (t:ℂ)) (derivative (parabolicCylinderOlverPair s).2)
  set ρ1 := aeval (-I * (t:ℂ)) (parabolicCylinderOlverPair (s+1)).2
  have hI2 : I^2 = -1 := I_sq
  have hc : I^(s+1+1) * ρ1 = ((1/8*(3*t^2-2) : ℝ) : ℂ) * (I^s * U) -
      ((3/2*(s+1)*t : ℝ) : ℂ) * (I^(s+1) * ρ) + ((1/2*(t^2+1) : ℝ) : ℂ) * (I^(s+1+3) * ρ') := by
    rw [h]
    push_cast
    simp only [pow_add, pow_one]
    linear_combination (3/2*(t:ℂ)*(s:ℂ)*I^s*ρ*I + 3/2*(t:ℂ)*I^s*ρ*I + 1/4*I^s*U -
      1/2*I^s*ρ'*I^2 + 3/8*(t:ℂ)^2*I^s*U*(I^2-1)) * hI2
  have := congrArg Complex.re hc
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at this
  linarith

/-- Derivative of `q(t) (t²+1)^c`. -/
lemma CylinderUniformExpansion.hasDerivAt_mul_rpow {q : ℝ → ℝ} {d t : ℝ}
    (hq : HasDerivAt q d t) (c : ℝ) :
    HasDerivAt (fun t => q t * (t^2+1) ^ c) ((d * (t^2+1) + 2*c*t*q t) * (t^2+1) ^ (c-1)) t := by
  have hy : 0 < t^2+1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t^2+1) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 1
  have h2 := h1.rpow_const (p := c) (Or.inl hy.ne')
  have := hq.mul h2
  convert this using 1
  have e : (t^2+1) ^ c = (t^2+1) * (t^2+1) ^ (c-1) := by
    conv_lhs => rw [show c = 1 + (c-1) by ring]
    rw [Real.rpow_add hy, Real.rpow_one]
  rw [e]; ring

/-- The amplitude `A = (t²+1)^{-1/4}` for positive parameter. -/
@[expose]
noncomputable def CylinderUniformExpansion.posAmplitude (t : ℝ) : ℝ := (t^2+1) ^ (-1/4:ℝ)
/-- `A'`. -/
@[expose]
noncomputable def CylinderUniformExpansion.posAmplitudeDeriv (t : ℝ) : ℝ := -(t/2) *
    (t^2+1) ^ (-5/4:ℝ)
/-- `A''`. -/
@[expose]
noncomputable def CylinderUniformExpansion.posAmplitudeDeriv2 (t : ℝ) : ℝ := (3*t^2-2)/4 *
    (t^2+1) ^ (-9/4:ℝ)

/-- `A' = -(t/2)(t²+1)^{-5/4}`. -/
lemma CylinderUniformExpansion.hasDerivAt_posAmplitude (t : ℝ) : HasDerivAt
    CylinderUniformExpansion.posAmplitude (CylinderUniformExpansion.posAmplitudeDeriv t) t := by
  have := CylinderUniformExpansion.hasDerivAt_mul_rpow (hasDerivAt_const t (1:ℝ)) (-1/4) (t := t)
  simp only [one_mul] at this
  unfold CylinderUniformExpansion.posAmplitude CylinderUniformExpansion.posAmplitudeDeriv
  convert this using 1
  rw [show (-1/4:ℝ) - 1 = -5/4 by norm_num]; ring

/-- `A'' = (3t²-2)/4 · (t²+1)^{-9/4}`. -/
lemma CylinderUniformExpansion.hasDerivAt_posAmplitudeDeriv (t : ℝ) : HasDerivAt
    CylinderUniformExpansion.posAmplitudeDeriv
    (CylinderUniformExpansion.posAmplitudeDeriv2 t) t := by
  have := CylinderUniformExpansion.hasDerivAt_mul_rpow ((hasDerivAt_id' t).const_mul (-1/2:ℝ))
      (-5/4) (t := t)
  unfold CylinderUniformExpansion.posAmplitudeDeriv CylinderUniformExpansion.posAmplitudeDeriv2
  convert this using 1
  · funext t; ring
  · rw [show (-5/4:ℝ) - 1 = -9/4 by norm_num]; ring

/-- `A > 0`. -/
lemma CylinderUniformExpansion.posAmplitude_pos (t : ℝ) : 0 <
    CylinderUniformExpansion.posAmplitude t := Real.rpow_pos_of_pos (by positivity) _

/-- `A⁻² = √(t²+1)`. -/
lemma CylinderUniformExpansion.posAmplitude_sq_recip (t : ℝ) :
    (CylinderUniformExpansion.posAmplitude t ^ 2)⁻¹ = Real.sqrt (t^2+1) := by
  have hy : 0 < t^2+1 := by positivity
  rw [CylinderUniformExpansion.posAmplitude, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      ← Real.rpow_neg hy.le,
    Real.sqrt_eq_rpow]
  norm_num

/-- `A⁻⁴ = t²+1`. -/
lemma CylinderUniformExpansion.posAmplitude_pow_four_recip (t : ℝ) :
    (CylinderUniformExpansion.posAmplitude t ^ 4)⁻¹ = t^2+1 := by
  have hy : 0 < t^2+1 := by positivity
  rw [CylinderUniformExpansion.posAmplitude, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      ← Real.rpow_neg hy.le]
  norm_num

/-- `ξ̄' = √(t²+1)` (DLMF 12.10.26). -/
lemma CylinderUniformExpansion.hasDerivAt_xiBar (t : ℝ) : HasDerivAt parabolicCylinderXiBar
    (Real.sqrt (t^2+1)) t := by
  have hy : 0 < t^2+1 := by positivity
  set r := Real.sqrt (t^2+1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hy
  have hr2 : r^2 = t^2+1 := Real.sq_sqrt hy.le
  have h1 : HasDerivAt (fun t : ℝ => t^2+1) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (t^2+1)) (2*t / (2 * r)) t := h1.sqrt hy.ne'
  have htr : 0 < t + r := by
    have : |t| < r := by
      rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le t]
  have hl : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t^2+1)))
      ((1 + 2*t/(2*r)) / (t + r)) t :=
    ((hasDerivAt_id t).add hs).log htr.ne'
  have := (((hasDerivAt_id t).mul hs).add hl).div_const 2
  have e : parabolicCylinderXiBar = fun x => ((((id : ℝ → ℝ) * fun t : ℝ => Real.sqrt (t^2+1)) +
      fun t : ℝ => Real.log (t + Real.sqrt (t^2+1))) : ℝ → ℝ) x / 2 := by
    funext x; simp [parabolicCylinderXiBar]
  rw [e]
  convert this using 1
  simp only [id]
  field_simp
  rw [← hr]
  nlinarith [hr2]

/-- Coefficient `Ā_s(t) = Q_s(t)/(t²+1)^{3s/2}`. -/
@[expose]
noncomputable def CylinderUniformExpansion.posCoeff (s : ℕ) (t : ℝ) : ℝ :=
    (CylinderUniformExpansion.qPolynomial s).eval t * (t^2+1) ^ (-(3*s/2:ℝ))
/-- `Ā_s' = R_s(t)/(t²+1)^{(3s+2)/2}`. -/
@[expose]
noncomputable def CylinderUniformExpansion.posCoeffDeriv (s : ℕ) (t : ℝ) : ℝ :=
  (CylinderUniformExpansion.rPolynomial s).eval t * (t^2+1) ^ (-((3*s+2)/2:ℝ))
/-- `Ā_s''`. -/
@[expose]
noncomputable def CylinderUniformExpansion.posCoeffDeriv2 (s : ℕ) (t : ℝ) : ℝ :=
  ((CylinderUniformExpansion.barPoly (s+1+3) (derivative (parabolicCylinderOlverPair s).2)).eval t *
      (t^2+1) -
    (3*s+2)*t*(CylinderUniformExpansion.rPolynomial s).eval t) * (t^2+1) ^ (-((3*s+4)/2):ℝ)

/-- `Ā_s'`. -/
lemma CylinderUniformExpansion.hasDerivAt_posCoeff (s : ℕ) (t : ℝ) : HasDerivAt
    (CylinderUniformExpansion.posCoeff s) (CylinderUniformExpansion.posCoeffDeriv s t) t := by
  have := CylinderUniformExpansion.hasDerivAt_mul_rpow
      (CylinderUniformExpansion.hasDerivAt_barPoly s (parabolicCylinderOlverU s) t) (-(3*s/2))
  unfold CylinderUniformExpansion.posCoeff CylinderUniformExpansion.posCoeffDeriv
  refine this.congr_deriv ?_
  rw [← CylinderUniformExpansion.QR_eq s t, show -(3*(s:ℝ)/2) - 1 = -((3*s+2)/2) by
      ring, CylinderUniformExpansion.qPolynomial]; ring

/-- `Ā_s''`. -/
lemma CylinderUniformExpansion.hasDerivAt_posCoeffDeriv (s : ℕ) (t : ℝ) : HasDerivAt
    (CylinderUniformExpansion.posCoeffDeriv s) (CylinderUniformExpansion.posCoeffDeriv2 s t) t := by
  have := CylinderUniformExpansion.hasDerivAt_mul_rpow
      (CylinderUniformExpansion.hasDerivAt_barPoly (s+1) (parabolicCylinderOlverPair s).2 t)
    (-((3*s+2)/2))
  unfold CylinderUniformExpansion.posCoeffDeriv CylinderUniformExpansion.posCoeffDeriv2
  refine this.congr_deriv ?_
  rw [show -((3*(s:ℝ)+2)/2) - 1 = -((3*s+4)/2) by ring, CylinderUniformExpansion.rPolynomial]; ring

/-- Continuity of `Ā_s''`. -/
lemma CylinderUniformExpansion.continuous_posCoeffDeriv2 (s : ℕ) : Continuous
    (CylinderUniformExpansion.posCoeffDeriv2 s) := by
  unfold CylinderUniformExpansion.posCoeffDeriv2
  refine Continuous.mul (by fun_prop) ?_
  exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)

/-- **The Liouville–Green recursion for the barred coefficients** with `A = (t²+1)^{-1/4}`. -/
lemma CylinderUniformExpansion.P_recursion (s : ℕ) (t : ℝ) :
    CylinderUniformExpansion.posAmplitude t ^ 2 * CylinderUniformExpansion.posCoeffDeriv2 s t + 2 *
        CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv t *
        CylinderUniformExpansion.posCoeffDeriv s t +
      CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv2 t *
          CylinderUniformExpansion.posCoeff s t = 2 *
          CylinderUniformExpansion.posCoeffDeriv (s+1) t := by
  have hy : 0 < t^2+1 := by positivity
  set y := t^2+1
  set Z := y ^ (-((3*(s:ℝ)+5)/2))
  have e1 : CylinderUniformExpansion.posAmplitude t ^ 2 * y ^ (-((3*(s:ℝ)+4)/2)) = Z := by
    rw [CylinderUniformExpansion.posAmplitude, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    exact CylinderLiouvilleGreen.rpow_mul hy (by push_cast; ring)
  have e2 : CylinderUniformExpansion.posAmplitude t * y ^ (-5/4:ℝ) *
      y ^ (-((3*(s:ℝ)+2)/2)) = Z := by
    rw [CylinderUniformExpansion.posAmplitude,
        CylinderLiouvilleGreen.rpow_mul hy (c := -3/2) (by norm_num)]
    exact CylinderLiouvilleGreen.rpow_mul hy (by ring)
  have e3 : CylinderUniformExpansion.posAmplitude t * y ^ (-9/4:ℝ) * y ^ (-(3*(s:ℝ)/2)) = Z := by
    rw [CylinderUniformExpansion.posAmplitude,
        CylinderLiouvilleGreen.rpow_mul hy (c := -5/2) (by norm_num)]
    exact CylinderLiouvilleGreen.rpow_mul hy (by ring)
  have e4 : y ^ (-((3*((s+1:ℕ):ℝ)+2)/2)) = Z := by simp only [Z]; congr 1; push_cast; ring
  have hp := CylinderUniformExpansion.rPolynomial_succ s t
  simp only [CylinderUniformExpansion.posCoeffDeriv2, CylinderUniformExpansion.posCoeffDeriv,
      CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.posAmplitudeDeriv,
      CylinderUniformExpansion.posAmplitudeDeriv2]
  rw [e4, hp]
  linear_combination
    ((CylinderUniformExpansion.barPoly (s+1+3) (derivative (parabolicCylinderOlverPair s).2)).eval t
        * y -
      (3*s+2)*t*(CylinderUniformExpansion.rPolynomial s).eval t) * e1 +
    (-t * (CylinderUniformExpansion.rPolynomial s).eval t) * e2 +
        ((3*t^2-2)/4 * (CylinderUniformExpansion.qPolynomial s).eval t) * e3

/-- `|P(t)| ≤ (∑|coeff|)·(t²+1)^{d/2}` for `deg P ≤ d`. -/
lemma CylinderUniformExpansion.abs_eval_le (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) (t : ℝ) :
    |P.eval t| ≤ (∑ i ∈ Finset.range (d+1), |P.coeff i|) * (t^2+1) ^ ((d:ℝ)/2) := by
  have hy : 1 ≤ t^2+1 := by nlinarith [sq_nonneg t]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : |t| ≤ (t^2+1) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  calc |t|^i ≤ ((t^2+1) ^ (1/2:ℝ))^i := pow_le_pow_left₀ (abs_nonneg _) h1 i
    _ = (t^2+1) ^ ((i:ℝ)/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    _ ≤ (t^2+1) ^ ((d:ℝ)/2) := Real.rpow_le_rpow_of_exponent_le hy (by
        have : (i:ℝ) ≤ d := by exact_mod_cast hi
        linarith)

/-- `(t²+1)^{-3/2} ≤ (1+t²)⁻¹`. -/
lemma CylinderUniformExpansion.rpow_le_recip (t : ℝ) : (t^2+1) ^ (-(3/2):ℝ) ≤ (1+t^2)⁻¹ := by
  have hy : 1 ≤ t^2+1 := by nlinarith [sq_nonneg t]
  calc (t^2+1) ^ (-(3/2):ℝ) ≤ (t^2+1) ^ (-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    _ = (1+t^2)⁻¹ := by rw [Real.rpow_neg_one, add_comm]

/-- Domination by `K (1+t²)⁻¹` gives integrability. -/
lemma CylinderUniformExpansion.integrable_of_le {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ t, |f t| ≤ K * (1 + t^2)⁻¹) : Integrable (fun t => |f t|) :=
  (integrable_inv_one_add_sq.const_mul K).mono' hf.abs.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_abs]; exact hK t)

/-- Domination by `K (1+t²)⁻¹` gives the tail bound `K π`. -/
lemma CylinderUniformExpansion.tail_le {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ t, |f t| ≤ K * (1 + t^2)⁻¹) (t : ℝ) : ∫ x in Ioi t, |f x| ≤ K * π := by
  refine (setIntegral_le_integral (CylinderUniformExpansion.integrable_of_le hf hK)
    (Eventually.of_forall fun _ => abs_nonneg _)).trans ?_
  calc ∫ x, |f x| ≤ ∫ x, K * (1 + x^2)⁻¹ :=
        integral_mono (CylinderUniformExpansion.integrable_of_le hf hK)
            (integrable_inv_one_add_sq.const_mul K) hK
    _ = K * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- Parity and degree of `Q_s`. -/
lemma CylinderUniformExpansion.hasParityDegreeSupport_qPolynomial (s : ℕ) : HasParityDegreeSupport s
    (3*s)
    (CylinderUniformExpansion.qPolynomial s) :=
  CylinderUniformExpansion.barPoly_hasParityDegreeSupport
      (CylinderLiouvilleGreen.olverPair_inv s).1 s

/-- `|Ā_s(t)| ≤ K_s` on `ℝ`. -/
lemma CylinderUniformExpansion.abs_posCoeff_le (s : ℕ) (t : ℝ) :
    |CylinderUniformExpansion.posCoeff s t| ≤ ∑ i ∈
        Finset.range (3*s+1), |(CylinderUniformExpansion.qPolynomial s).coeff i| := by
  have hy : 0 < t^2+1 := by positivity
  have h := CylinderUniformExpansion.abs_eval_le (CylinderUniformExpansion.qPolynomial s)
      (HasParityDegreeSupport.natDegree_le
        (CylinderUniformExpansion.hasParityDegreeSupport_qPolynomial s)) t
  rw [CylinderUniformExpansion.posCoeff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)]
  have e : (t^2+1) ^ (((3*s:ℕ):ℝ)/2) * (t^2+1) ^ (-(3*s/2:ℝ)) = 1 := by
    rw [← Real.rpow_add hy]; push_cast; ring_nf; exact Real.rpow_zero _
  calc |(CylinderUniformExpansion.qPolynomial s).eval t| * (t^2+1) ^ (-(3*s/2:ℝ))
      ≤ (∑ i ∈ Finset.range (3*s+1), |(CylinderUniformExpansion.qPolynomial s).coeff i|) *
          (t^2+1) ^ (((3*s:ℕ):ℝ)/2) *
          (t^2+1) ^ (-(3*s/2:ℝ)) := by gcongr
    _ = _ := by rw [mul_assoc, e, mul_one]

/-- `|Ā_N'(t)| ≤ K (1+t²)⁻¹` on `ℝ`. -/
lemma CylinderUniformExpansion.abs_posCoeffDeriv_le (N : ℕ) : ∃ K,
    ∀ t, |CylinderUniformExpansion.posCoeffDeriv N t| ≤ K * (1 + t^2)⁻¹ := by
  rcases N with _ | m
  · refine ⟨0, fun t => ?_⟩
    simp [CylinderUniformExpansion.posCoeffDeriv, CylinderUniformExpansion.rPolynomial,
        CylinderUniformExpansion.barPoly, parabolicCylinderOlverPair]
  · have hd : (CylinderUniformExpansion.rPolynomial (m+1)).natDegree ≤ 3*m+2 :=
      CylinderUniformExpansion.natDegree_barPoly _ _
          (CylinderLiouvilleGreen.natDegree_olverPair_snd m)
    refine ⟨∑ i ∈ Finset.range (3*m+2+1), |(CylinderUniformExpansion.rPolynomial (m+1)).coeff i|,
      fun t => ?_⟩
    have hy : 0 < t^2+1 := by positivity
    have h := CylinderUniformExpansion.abs_eval_le (CylinderUniformExpansion.rPolynomial (m+1)) hd t
    rw [CylinderUniformExpansion.posCoeffDeriv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)]
    have e : (t^2+1) ^ (((3*m+2:ℕ):ℝ)/2) * (t^2+1) ^ (-((3*((m+1:ℕ):ℝ)+2)/2)) =
        (t^2+1) ^ (-(3/2):ℝ) := by
      rw [← Real.rpow_add hy]; push_cast; ring_nf
    have hS : 0 ≤ ∑ i ∈ Finset.range (3*m+2+1), |(CylinderUniformExpansion.rPolynomial (m+1)).coeff
      i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |(CylinderUniformExpansion.rPolynomial (m+1)).eval t| * (t^2+1) ^ (-((3*((m+1:ℕ):ℝ)+2)/2))
        ≤ (∑ i ∈ Finset.range (3*m+2+1), |(CylinderUniformExpansion.rPolynomial (m+1)).coeff i|) *
            (t^2+1) ^ (((3*m+2:ℕ):ℝ)/2) * (t^2+1) ^ (-((3*((m+1:ℕ):ℝ)+2)/2)) := by gcongr
      _ = (∑ i ∈ Finset.range (3*m+2+1), |(CylinderUniformExpansion.rPolynomial (m+1)).coeff i|) *
          (t^2+1) ^ (-(3/2):ℝ) := by
          rw [mul_assoc, e]
      _ ≤ _ := mul_le_mul_of_nonneg_left (CylinderUniformExpansion.rpow_le_recip t) hS

/-- `A A'' = (3t²-2)/4 · (t²+1)^{-5/2}`. -/
lemma CylinderUniformExpansion.posAmplitude_mul_posAmplitudeDeriv2 (t : ℝ) :
    CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv2 t =
        (3*t^2-2)/4 * (t^2+1) ^ (-(5/2):ℝ) := by
  have hy : 0 < t^2+1 := by positivity
  unfold CylinderUniformExpansion.posAmplitude CylinderUniformExpansion.posAmplitudeDeriv2
  rw [mul_left_comm, CylinderLiouvilleGreen.rpow_mul hy (c := -(5/2)) (by norm_num)]

/-- The error-control integrand is dominated by `(3/4)(1+t²)⁻¹`. -/
lemma CylinderUniformExpansion.abs_V_le (t : ℝ) :
    |CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv2 t -
        (fun _ => (0:ℝ)) t * CylinderUniformExpansion.posAmplitude t ^ 2| ≤ 3/4 * (1 + t^2)⁻¹ := by
  have hy : 0 < t^2+1 := by positivity
  simp only [zero_mul, sub_zero]
  rw [CylinderUniformExpansion.posAmplitude_mul_posAmplitudeDeriv2, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy _)]
  have h1 : |(3*t^2-2)/4| ≤ 3/4 * (t^2+1) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have e : (t^2+1) * (t^2+1) ^ (-(5/2):ℝ) = (t^2+1) ^ (-(3/2):ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (t^2+1)]
    rw [← Real.rpow_add hy]; norm_num
  calc |(3*t^2-2)/4| * (t^2+1) ^ (-(5/2):ℝ) ≤ 3/4 * (t^2+1) * (t^2+1) ^ (-(5/2):ℝ) := by
        gcongr
    _ = 3/4 * (t^2+1) ^ (-(3/2):ℝ) := by rw [mul_assoc, e]
    _ ≤ _ := by gcongr; exact CylinderUniformExpansion.rpow_le_recip t

/-- Continuity of the error-control integrand. -/
lemma CylinderUniformExpansion.continuous_V :
    Continuous (fun t => CylinderUniformExpansion.posAmplitude t *
        CylinderUniformExpansion.posAmplitudeDeriv2 t - (fun _ => (0:ℝ)) t *
        CylinderUniformExpansion.posAmplitude t ^ 2) := by
  have h1 : Continuous CylinderUniformExpansion.posAmplitude :=
      continuous_iff_continuousAt.2 fun t =>
    (CylinderUniformExpansion.hasDerivAt_posAmplitude t).continuousAt
  have h2 : Continuous CylinderUniformExpansion.posAmplitudeDeriv2 := by
    unfold CylinderUniformExpansion.posAmplitudeDeriv2
    exact Continuous.mul (by fun_prop)
      (Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity))
  exact (h1.mul h2).sub (continuous_const.mul (h1.pow 2))

/-- `A(t) → 0` as `t → ∞`. -/
lemma CylinderUniformExpansion.tendsto_posAmplitude : Tendsto CylinderUniformExpansion.posAmplitude
    atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^2+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp h
  refine this.congr fun t => ?_
  simp only [Function.comp, CylinderUniformExpansion.posAmplitude]; norm_num

/-- `t²/(t²+1) → 1`. -/
lemma CylinderUniformExpansion.tendsto_sq_div : Tendsto (fun t : ℝ => t^2/(t^2+1)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1/(1 + (t^2)⁻¹)) atTop (𝓝 (1/(1+0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add
      ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop)) (by norm_num)
  rw [show (1:ℝ)/(1+0) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : t^2 ≠ 0 := by positivity
  field_simp

/-- `Ā_s(t) → c̄_s` as `t → ∞`. -/
lemma CylinderUniformExpansion.tendsto_posCoeff (s : ℕ) :
    Tendsto (CylinderUniformExpansion.posCoeff s) atTop
        (𝓝 ((CylinderUniformExpansion.qPolynomial s).coeff (3*s))) := by
  have h1 := CylinderLiouvilleGreen.tendsto_eval_div_pow (CylinderUniformExpansion.qPolynomial s)
      (HasParityDegreeSupport.natDegree_le
        (CylinderUniformExpansion.hasParityDegreeSupport_qPolynomial s))
  have h2 : Tendsto (fun t : ℝ => (t^2/(t^2+1)) ^ (3*s/2:ℝ)) atTop (𝓝 1) := by
    have := CylinderUniformExpansion.tendsto_sq_div.rpow_const (p := 3*s/2) (Or.inl one_ne_zero)
    simpa using this
  have := h1.mul h2
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht0
  have hy : 0 < t^2+1 := by positivity
  rw [CylinderUniformExpansion.posCoeff, Real.div_rpow (by positivity) hy.le, Real.rpow_neg hy.le,
    show (t^2) ^ (3*(s:ℝ)/2) = t ^ (3*s) by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast]; push_cast; ring_nf]
  have : t ^ (3*s) ≠ 0 := by positivity
  field_simp

end DLMF.Confluent
end
