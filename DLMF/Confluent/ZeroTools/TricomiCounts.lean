/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.ZeroTools.SturmComparison
public import DLMF.OrthogonalPolynomials.ClassicalInstances
public import DLMF.Confluent.Basic.Tricomi
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Confluent.BasicProperties.Conjugation
import DLMF.Confluent.AsymptoticConsequences
import DLMF.Confluent.Relations
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Regularized
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tricomi zeros on the positive and negative axes

For real parameters, Tricomi's function satisfies a real self-adjoint equation
on the positive axis. Its asymptotic sign and comparison functions determine
the zero count; boundary connections control zeros on the negative axis
(DLMF §13.9(ii)).

## Main results

* `KummerUZeroCount.realU_isSol`.
* `KummerUZeroCount.realU_simple`.
* `KummerUZeroCount.realU_posZeros_count`.
* `KummerUZeroCount.connection_neg`.
-/

public noncomputable section

open Set Filter Topology

namespace DLMF.Confluent

section Kummer

open Complex DLMF.Hypergeometric DLMF.OrthogonalPolynomials

/-- `U(a,b,x)` on the positive real axis, as a real function (its real part). -/
@[expose]
def KummerUZeroCount.realU (a b : ℝ) (x : ℝ) : ℝ := (kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re

/-- The derivative `-a U(a+1,b+1,x)` of `KummerUZeroCount.realU` (DLMF 13.3.22). -/
@[expose]
def KummerUZeroCount.derivRealU (a b : ℝ) (x : ℝ) : ℝ := -a *
    (kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)).re

/-- The coefficient `q(x) = -a x^{b-1} e^{-x}` of the self-adjoint form of Kummer's equation. -/
@[expose]
def KummerUZeroCount.selfAdjointCoeff (a b : ℝ) (x : ℝ) : ℝ := -a * (x ^ (b - 1) * Real.exp (-x))

/-- The weight `x^b e^{-x}` is positive on `(0, ∞)`. -/
theorem KummerUZeroCount.laguerreWeight_pos (b : ℝ) : ∀ x ∈ Ioi (0:ℝ), 0 <
    laguerreWeight b x := fun _ hx =>
  mul_pos (Real.rpow_pos_of_pos hx b) (Real.exp_pos _)

/-- `U(a,b,x)` is real for real `a`, `b` and `x > 0`. -/
theorem KummerUZeroCount.realU_im (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    (kummerU (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  have h := conj_kummerU (a : ℂ) (b : ℂ) (z := (x : ℂ)) (ofReal_mem_slitPlane.2 hx)
  simp only [conj_ofReal] at h
  exact conj_eq_iff_im.mp h

/-- `U(a,b,x)` equals the real number `KummerUZeroCount.realU a b x` for `x > 0`. -/
theorem KummerUZeroCount.realU_eq (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    kummerU (a : ℂ) (b : ℂ) (x : ℂ) = (KummerUZeroCount.realU a b x : ℂ) :=
  Complex.ext (by simp [KummerUZeroCount.realU]) (by simp [KummerUZeroCount.realU_im a b hx])

/-- The shifted values `U(a+k, b+k, x)` are real. -/
theorem KummerUZeroCount.realU_eq_add (a b : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    kummerU ((a : ℂ) + k) ((b : ℂ) + k) (x : ℂ) =
      ((kummerU ((a : ℂ) + k) ((b : ℂ) + k) (x : ℂ)).re : ℂ) := by
  have h := KummerUZeroCount.realU_eq (a + k) (b + k) hx
  push_cast at h
  rw [h]; simp [KummerUZeroCount.realU]

/-- **Self-adjoint form of Kummer's equation.** For real `a`, `b`, the function `U(a,b,·)`
solves `(x^b e^{-x} y')' - a x^{b-1} e^{-x} y = 0` on `(0, ∞)` (DLMF 13.2.1 with 13.3.22). -/
theorem KummerUZeroCount.realU_isSol (a b : ℝ) : IsSturmTypeSolutionIoi (laguerreWeight b)
    (KummerUZeroCount.selfAdjointCoeff a b) (KummerUZeroCount.realU a b)
    (KummerUZeroCount.derivRealU a b) := by
  intro x hx
  have hx' : (0:ℝ) < x := hx
  have hz : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx'
  refine ⟨?_, ?_⟩
  · have h := (hasDerivAt_kummerU (a : ℂ) (b : ℂ) hz).real_of_complex
    refine h.congr_deriv ?_
    simp only [KummerUZeroCount.derivRealU]
    rw [show -(a : ℂ) * kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) x =
      ((-a : ℝ) : ℂ) * kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) x by push_cast; ring, re_ofReal_mul]
  · have h1 := (hasDerivAt_kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) hz).real_of_complex
    have hdU : HasDerivAt (KummerUZeroCount.derivRealU a b)
        (-a * (-(a + 1) * (kummerU ((a : ℂ) + 2) ((b : ℂ) + 2) (x : ℂ)).re)) x := by
      refine (h1.const_mul (-a)).congr_deriv ?_
      rw [show -((a : ℂ) + 1) * kummerU ((a : ℂ) + 1 + 1) ((b : ℂ) + 1 + 1) x =
        ((-(a + 1) : ℝ) : ℂ) * kummerU ((a : ℂ) + 2) ((b : ℂ) + 2) x by
          push_cast; ring_nf, re_ofReal_mul]
    have hpow := Real.hasDerivAt_rpow_const (x := x) (p := b) (Or.inl hx'.ne')
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hp : HasDerivAt (laguerreWeight b) (b * x ^ (b - 1) * Real.exp (-x) +
        x ^ b * (Real.exp (-x) * (-1))) x := hpow.mul hexp
    have hprod := hp.mul hdU
    convert hprod using 1
    -- the contiguous relation 13.3.14 at `x`
    have hc := kummerU_ode_contiguous (a : ℂ) (b : ℂ) (x : ℂ) (ofReal_ne_zero.2 hx'.ne')
    have e1 := KummerUZeroCount.realU_eq_add a b 1 hx'
    have e2 := KummerUZeroCount.realU_eq_add a b 2 hx'
    push_cast at e1 e2
    rw [e1, e2, KummerUZeroCount.realU_eq a b hx'] at hc
    set U0 := KummerUZeroCount.realU a b x
    set U1 := (kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)).re
    set U2 := (kummerU ((a : ℂ) + 2) ((b : ℂ) + 2) (x : ℂ)).re
    have hr : (a + 1) * x * U2 + (x - b) * U1 - U0 = 0 := by exact_mod_cast hc
    have hxb : x ^ b = x * x ^ (b - 1) := by
      rw [Real.rpow_sub_one hx'.ne']; field_simp
    simp only [KummerUZeroCount.selfAdjointCoeff, laguerreWeight, KummerUZeroCount.derivRealU]
    rw [hxb]
    linear_combination (-(a * x ^ (b - 1) * Real.exp (-x))) * hr

/-- **Simple zeros.** For `a ∉ -ℕ`, the zeros of `U(a,b,·)` on `(0, ∞)` are simple, by the
Wronskian 13.2.34 of `𝐌(a,b,·)` and `U(a,b,·)`. -/
theorem KummerUZeroCount.realU_simple (a b : ℝ) (ha : ∀ n : ℕ, a ≠ -(n : ℝ)) :
    ∀ x ∈ Ioi (0:ℝ), KummerUZeroCount.realU a b x = 0 → KummerUZeroCount.derivRealU a b x ≠ 0 := by
  intro x hx h0 hd
  have hx' : (0:ℝ) < x := hx
  have hz : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx'
  have ha' : ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ) := fun k h => ha k (by exact_mod_cast h)
  have hW := wronskian_regularizedHGFun_kummerU (a : ℂ) (b : ℂ) hz
  have hU : kummerU (a : ℂ) (b : ℂ) (x : ℂ) = 0 := by
      rw [KummerUZeroCount.realU_eq a b hx', h0]; simp
  have hdU : deriv (kummerU (a : ℂ) (b : ℂ)) (x : ℂ) = 0 := by
    have e1 := KummerUZeroCount.realU_eq_add a b 1 hx'
    push_cast at e1
    rw [deriv_kummerU _ _ hz, e1]
    simp only [KummerUZeroCount.derivRealU] at hd
    rw [show -(a : ℂ) * ((kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)).re : ℂ) =
      ((-a * (kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)).re : ℝ) : ℂ) by push_cast; ring, hd]
    simp
  simp only [ODE.wronskian, hU, hdU, mul_zero, zero_mul, sub_zero] at hW
  have hG : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero ha'
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx'.ne'
  have hpw : (x : ℂ) ^ (-(b : ℂ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hx0 h.1
  have : -((x : ℂ) ^ (-(b : ℂ)) * exp (x : ℂ)) / Gamma (a : ℂ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero hpw (exp_ne_zero _))) hG
  exact this hW.symm

/-- **Behaviour at `∞`.** `U(a,b,x) x^a → 1` as `x → ∞` (DLMF 13.2.6), for real parameters. -/
theorem KummerUZeroCount.realU_asymp (a b : ℝ) : Tendsto
    (fun x => KummerUZeroCount.realU a b x * x ^ a) atTop (𝓝 1) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_kummerU_mul_cpow_atTop (a : ℂ) (b : ℂ))
  rw [one_re] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [KummerUZeroCount.realU_eq a b hx, ← ofReal_cpow hx.le, ← ofReal_mul, ofReal_re]

/-- Two-sided bounds `x^{-a}/2 ≤ U(a,b,x) ≤ 2 x^{-a}` for large `x`. -/
theorem KummerUZeroCount.realU_eventually (a b : ℝ) :
    ∀ᶠ x in atTop, x ^ (-a) / 2 ≤ KummerUZeroCount.realU a b x ∧ KummerUZeroCount.realU a b x ≤
        2 * x ^ (-a) := by
  have h := KummerUZeroCount.realU_asymp a b
  filter_upwards [h.eventually (Ioo_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)
    (show (1:ℝ) < 2 by norm_num)), eventually_gt_atTop 0] with x hx hx0
  have hp : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hneg : x ^ (-a) = (x ^ a)⁻¹ := Real.rpow_neg hx0.le a
  rw [hneg]
  obtain ⟨h1, h2⟩ := hx
  constructor
  · rw [show (x ^ a)⁻¹ / 2 = (1 / 2) / x ^ a by field_simp, div_le_iff₀ hp]; linarith
  · rw [show 2 * (x ^ a)⁻¹ = 2 / x ^ a by ring, le_div_iff₀ hp]; linarith

/-- **Polynomial case.** For `b > 0` and `n ∈ ℕ`, the positive zeros of `U(-n,b,·)` are those of
the Laguerre polynomial `L_n^{(b-1)}` (DLMF 13.6.19 and 18.16(iv)), `n` simple points. -/
theorem KummerUZeroCount.base_zeros {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ e : Fin n → ℝ, StrictMono e ∧ (∀ i, 0 < e i) ∧
      ∀ x ∈ Ioi (0:ℝ), KummerUZeroCount.realU (-(n : ℝ)) b x = 0 ↔ ∃ i, x = e i := by
  obtain ⟨e, he, hpos, hz⟩ := laguerrePolynomialL_zeros_pos (α := b - 1) (by linarith) n
  refine ⟨e, he, hpos, fun x hx => ?_⟩
  have hα : ∀ k : ℕ, (((b - 1 : ℝ) : ℂ)) + 1 ≠ -(k : ℂ) := fun k h => by
    have : ((b : ℝ) : ℂ) = -(k : ℂ) := by push_cast at h ⊢; linear_combination h
    have h2 : b = -(k : ℝ) := by exact_mod_cast this
    have := k.cast_nonneg (α := ℝ); linarith
  have hL := (kummerU_laguerrePolynomialL n ((b - 1 : ℝ) : ℂ) (x : ℂ) hα).2
  rw [show ((b - 1 : ℝ) : ℂ) + 1 = (b : ℂ) by push_cast; ring] at hL
  have hcast : ((-(n : ℝ) : ℝ) : ℂ) = -(n : ℂ) := by push_cast; ring
  rw [← ofReal_eq_zero, ← KummerUZeroCount.realU_eq _ _ (show (0:ℝ) < x from hx), hcast, hL]
  have hne : (-1 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)
  rw [mul_eq_zero, or_iff_right hne, hz]
  simp only [ofReal_inj]

/-- `U(-n,b,x)` is a real polynomial in `x`, times `(-1)ⁿ n!`. -/
theorem KummerUZeroCount.base_poly {b : ℝ} (hb : 0 < b) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    KummerUZeroCount.realU (-(n : ℝ)) b x = (-1) ^ n * n.factorial *
        (laguerreRealPolynomial (b - 1) n).eval x := by
  have hα : ∀ k : ℕ, (((b - 1 : ℝ) : ℂ)) + 1 ≠ -(k : ℂ) := fun k h => by
    have : ((b : ℝ) : ℂ) = -(k : ℂ) := by push_cast at h ⊢; linear_combination h
    have h2 : b = -(k : ℝ) := by exact_mod_cast this
    have := k.cast_nonneg (α := ℝ); linarith
  have hL := (kummerU_laguerrePolynomialL n ((b - 1 : ℝ) : ℂ) (x : ℂ) hα).2
  rw [show ((b - 1 : ℝ) : ℂ) + 1 = (b : ℂ) by push_cast; ring] at hL
  have hcast : ((-(n : ℝ) : ℝ) : ℂ) = -(n : ℂ) := by push_cast; ring
  have hP : laguerrePolynomialL ((b - 1 : ℝ) : ℂ) n (x : ℂ) =
      (((laguerreRealPolynomial (b - 1) n).eval x : ℝ) : ℂ) := by
    rw [← eval_map_laguerreRealPolynomial, Polynomial.eval_map_algebraMap,
      ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  apply ofReal_injective
  rw [← KummerUZeroCount.realU_eq _ _ hx, hcast, hL, hP]
  push_cast; ring

/-- **Weight bounds for the polynomial case.** For `b ≥ 1`, `p U(-n,b,·)² = O(x)` on `(0, 1)` and
`p U(-n,b,·)² = O(1)` near `∞`. -/
theorem KummerUZeroCount.base_bounds {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ K > 0, (∀ x ∈ Ioo (0:ℝ) 1, laguerreWeight b x *
        KummerUZeroCount.realU (-(n : ℝ)) b x ^ 2 ≤ K * x) ∧
      ∃ s₀, ∀ x ∈ Ioi s₀, laguerreWeight b x * KummerUZeroCount.realU (-(n : ℝ)) b x ^ 2 ≤ K := by
  set P := laguerreRealPolynomial (b - 1) n
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Icc (0:ℝ) 1))
  set K := (n.factorial : ℝ) ^ 2 * Mp ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, hK0, fun x hx => ?_, ?_⟩
  · rw [KummerUZeroCount.base_poly (by linarith) n hx.1]
    have hM := hMp x (Ioo_subset_Icc_self hx)
    rw [Real.norm_eq_abs] at hM
    have hsq : ((-1) ^ n * (n.factorial : ℝ) * P.eval x) ^ 2 ≤ K := by
      rw [mul_pow, mul_pow,
        show ((-1:ℝ) ^ n) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
      have : P.eval x ^ 2 ≤ Mp ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM 2
      nlinarith [sq_nonneg (n.factorial : ℝ)]
    have hp1 : laguerreWeight b x ≤ x := by
      simp only [laguerreWeight]
      have h1 : x ^ b ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hb
      rw [Real.rpow_one] at h1
      have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.1])
      have h3 : 0 ≤ x ^ b := (Real.rpow_pos_of_pos hx.1 b).le
      nlinarith [Real.exp_pos (-x)]
    have hp0 : 0 ≤ laguerreWeight b x := (KummerUZeroCount.laguerreWeight_pos b x hx.1).le
    calc laguerreWeight b x * _ ≤ x * K := mul_le_mul hp1 hsq (sq_nonneg _) hx.1.le
      _ = K * x := by ring
  · have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b + 2 * n) 1 one_pos
    have hev := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num))).and
      ((KummerUZeroCount.realU_eventually (-(n : ℝ)) b).and (eventually_gt_atTop 0))
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev
    refine ⟨s₀, fun x hx => ?_⟩
    obtain ⟨h1, ⟨h2, h3⟩, hx0⟩ := hs₀ x (le_of_lt hx)
    rw [neg_neg] at h2 h3
    have hxn : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n
    rw [hxn] at h2 h3
    have hxn0 : 0 < x ^ n := pow_pos hx0 n
    have hU2 : KummerUZeroCount.realU (-(n : ℝ)) b x ^ 2 ≤ 4 * (x ^ n) ^ 2 := by
      have : 0 ≤ KummerUZeroCount.realU (-(n : ℝ)) b x := by linarith
      nlinarith
    have hpow : x ^ (b + 2 * n) = x ^ b * (x ^ n) ^ 2 := by
      rw [Real.rpow_add hx0, ← pow_mul, show (2 * (n : ℝ)) = ((n * 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hpow, neg_one_mul] at h1
    have hp0 : 0 ≤ laguerreWeight b x := (KummerUZeroCount.laguerreWeight_pos b x hx0).le
    simp only [laguerreWeight] at hp0 ⊢
    calc x ^ b * Real.exp (-x) * KummerUZeroCount.realU (-(n : ℝ)) b x ^ 2
        ≤ x ^ b * Real.exp (-x) * (4 * (x ^ n) ^ 2) := mul_le_mul_of_nonneg_left hU2 hp0
      _ = 4 * (x ^ b * (x ^ n) ^ 2 * Real.exp (-x)) := by ring
      _ ≤ 4 * (1 / 4) := by linarith
      _ ≤ K := by rw [hK]; nlinarith [sq_nonneg ((n.factorial : ℝ) * Mp)]

/-- The coefficients `q` are ordered by the first parameter. -/
theorem KummerUZeroCount.selfAdjointCoeff_lt {a a' : ℝ} (b : ℝ) (h : a' < a) : ∀ x ∈ Ioi (0:ℝ),
    KummerUZeroCount.selfAdjointCoeff a b x < KummerUZeroCount.selfAdjointCoeff a' b x :=
  fun x hx => by
    have : 0 < x ^ (b - 1) * Real.exp (-x) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
    simp only [KummerUZeroCount.selfAdjointCoeff]; nlinarith

/-- **Zero count of `U(a,b,·)` on `(0, ∞)`.** For `b ≥ 1` and `a < 0` nonintegral, `U(a,b,x)`
has exactly `⌈-a⌉` positive zeros. With `n = ⌊-a⌋`, the count is squeezed between Sturm
comparisons with the polynomial cases `U(-n,b,·)` and `U(-n-1,b,·)`. -/
theorem KummerUZeroCount.realU_posZeros_count {a b : ℝ} (hb : 1 ≤ b) (ha : a < 0)
    (hai : ∀ n : ℤ, a ≠ n) :
    {x : ℝ | 0 < x ∧ kummerU (a : ℂ) (b : ℂ) (x : ℂ) = 0}.encard = Int.toNat ⌈-a⌉ := by
  set Z := {x : ℝ | 0 < x ∧ kummerU (a : ℂ) (b : ℂ) (x : ℂ) = 0} with hZ
  have hZ' : Z = {x | 0 < x ∧ KummerUZeroCount.realU a b x = 0} := by
    ext x
    simp only [hZ, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h0⟩; exact ⟨hx, by simp [KummerUZeroCount.realU, h0]⟩
    · rintro ⟨hx, h0⟩; exact ⟨hx, by rw [KummerUZeroCount.realU_eq a b hx, h0]; simp⟩
  -- `n = ⌊-a⌋`, so that `n < -a < n + 1`
  set n := (⌊-a⌋).toNat with hn
  have hfl : (0:ℤ) ≤ ⌊-a⌋ := Int.floor_nonneg.2 (by linarith)
  have hnz : (n : ℤ) = ⌊-a⌋ := Int.toNat_of_nonneg hfl
  have hn1 : (n : ℝ) < -a := by
    have h1 : ((⌊-a⌋ : ℤ) : ℝ) ≤ -a := Int.floor_le _
    have h2 : ((⌊-a⌋ : ℤ) : ℝ) ≠ -a := fun h => hai (-⌊-a⌋) (by push_cast; linarith)
    have : ((n : ℤ) : ℝ) = ((⌊-a⌋ : ℤ) : ℝ) := by rw [hnz]
    push_cast at this
    rw [this]; exact lt_of_le_of_ne h1 h2
  have hn2 : -a < (n : ℝ) + 1 := by
    have h1 := Int.lt_floor_add_one (-a)
    have : ((n : ℤ) : ℝ) = ((⌊-a⌋ : ℤ) : ℝ) := by rw [hnz]
    push_cast at this
    rw [this]; exact h1
  have hceil : Int.toNat ⌈-a⌉ = n + 1 := by
    have h1 : ⌈-a⌉ ≤ (n : ℤ) + 1 := Int.ceil_le.2 (by push_cast; linarith)
    have h2 : (n : ℤ) < ⌈-a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
    omega
  have hai' : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m h => hai (-(m : ℤ)) (by push_cast; exact h)
  have hb0 : 0 < b := by linarith
  have hp := KummerUZeroCount.laguerreWeight_pos b
  have hy := KummerUZeroCount.realU_isSol a b
  -- the upper bound, by comparison with `U(-n-1,b,·)`
  have hupper : Z.Finite ∧ Z.ncard ≤ n + 1 := by
    rw [hZ']
    obtain ⟨e, -, -, hez⟩ := KummerUZeroCount.base_zeros hb0 (n + 1)
    obtain ⟨K, hK, -, s₁, hs₁⟩ := KummerUZeroCount.base_bounds hb (n + 1)
    have hev := ((KummerUZeroCount.realU_eventually a b).and
        (KummerUZeroCount.realU_eventually (-((n + 1 : ℕ) : ℝ)) b)).and
      (eventually_ge_atTop (1:ℝ))
    obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 hev
    refine KummerUZeroCount.upper_count hp hy (KummerUZeroCount.realU_isSol (-((n + 1 : ℕ) : ℝ)) b)
      (KummerUZeroCount.selfAdjointCoeff_lt b (by push_cast; linarith)) (e := e)
          (fun x hx h0 => (hez x hx).1 h0)
      (KummerUZeroCount.realU_simple a b hai') (δ := s₂) (fun x hx => ?_)
          (s₀ := max s₁ s₂) (C := 4) hK
      (fun x hx => ?_) (fun x hx => hs₁ x (lt_of_le_of_lt (le_max_left _ _) hx))
    · obtain ⟨⟨⟨h1, -⟩, -⟩, h3⟩ := hs₂ x (le_of_lt hx)
      have : 0 < x ^ (-a) / 2 := by
        have := Real.rpow_pos_of_pos (show (0:ℝ) < x by linarith) (-a); linarith
      linarith
    · have hx2 : s₂ ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx)
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, -⟩⟩, h5⟩ := hs₂ x hx2
      rw [neg_neg] at h3
      have hx0 : (0:ℝ) < x := by linarith
      have hpa : 0 < x ^ (-a) := Real.rpow_pos_of_pos hx0 _
      have hle : x ^ (-a) ≤ x ^ (((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h5 (by push_cast; linarith)
      have hu0 : 0 < KummerUZeroCount.realU (-((n + 1 : ℕ) : ℝ)) b x := by
        have := Real.rpow_pos_of_pos hx0 (((n + 1 : ℕ) : ℝ)); linarith
      rw [abs_of_pos (by linarith), abs_of_pos hu0]
      linarith
  -- the lower bound, by comparison with `U(-n,b,·)`
  obtain ⟨e, he, heI, hez⟩ := KummerUZeroCount.base_zeros hb0 n
  obtain ⟨K, hK, hK0, s₁, hs₁⟩ := KummerUZeroCount.base_bounds hb n
  obtain ⟨cz, hcz, hczZ⟩ :=
      KummerUZeroCount.lower_count hp hy (KummerUZeroCount.realU_isSol (-(n : ℝ)) b)
    (KummerUZeroCount.selfAdjointCoeff_lt b (by linarith)) he heI hez (s₀ := s₁) (s₀' := 1)
        one_pos hK hs₁ hK0
  have hsub : range cz ⊆ Z := by
    rintro _ ⟨i, rfl⟩
    rw [hZ']
    exact hczZ i
  have hlow := ncard_le_ncard hsub hupper.1
  rw [ncard_range_of_injective hcz.injective, Nat.card_eq_fintype_card, Fintype.card_fin] at hlow
  rw [hceil, ← hupper.1.cast_ncard_eq, le_antisymm hupper.2 hlow]

end Kummer

/-! ### Tricomi's `U` on the negative real axis -/

section NegativeAxis

open Complex DLMF.Hypergeometric
open scoped _root_.Real

/-- **DLMF 13.2.41 on the negative real axis.** For `x < 0`, where the principal branch has
`ph x = π`, the lower-sign connection formula
`𝐌(a,b,x) = e^{πia} U(a,b,x)/Γ(b-a) + e^{-πi(b-a)} e^x U(b-a,b,-x)/Γ(a)` holds for all complex
`a`, `b`. -/
theorem KummerUZeroCount.connection_neg (a b : ℂ) {x : ℝ} (hx : x < 0) :
    regularizedHGFun {a} {b} (x : ℂ) =
      exp (a * π * I) / Gamma (b - a) * kummerU a b x +
        exp (-(b - a) * π * I) / Gamma a * exp (x : ℂ) * kummerU (b - a) b (-(x : ℂ)) := by
  have hz0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne
  have harg : arg (x : ℂ) = π := arg_ofReal_of_neg hx
  have hc : ∀ w : ℂ, (-(x : ℂ)) ^ w = (x : ℂ) ^ w * exp ((-1) * π * I * w) := by
    refine neg_cpow_of_arg hz0 (-1) (Or.inr rfl) ?_ ?_ <;> rw [harg] <;> simp <;>
      linarith [Real.pi_pos]
  have hiG : Continuous fun s : ℂ => (Gamma s)⁻¹ := by
    simpa [one_div] using differentiable_one_div_Gamma.continuous
  have hnz : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr hz0
  refine eq_of_continuousAt_of_integerComplement
    (f := fun c => regularizedHGFun {a} {c} x)
    (g := fun c => exp (a * π * I) / Gamma (c - a) * kummerU a c x +
      exp (-(c - a) * π * I) / Gamma a * exp (x : ℂ) * kummerU (c - a) c (-(x : ℂ))) ?_ ?_ ?_
  · exact (continuous_regularizedConfluent.comp (by fun_prop :
      Continuous fun c : ℂ => (a, c, (x : ℂ)))).continuousAt
  · simp only [div_eq_mul_inv]
    refine ContinuousAt.add (ContinuousAt.mul (continuousAt_const.mul
      (hiG.comp (by fun_prop : Continuous fun c : ℂ => c - a)).continuousAt)
      (continuousAt_kummerU_comp continuousAt_const continuousAt_id hz0)) ?_
    refine ContinuousAt.mul ((ContinuousAt.mul (by fun_prop) continuousAt_const).mul
      continuousAt_const) (continuousAt_kummerU_comp (by fun_prop) continuousAt_id hnz)
  · intro c hc'
    have hcz := forall_of_mem_integerComplement hc'
    have hcn : ∀ k : ℕ, c ≠ -k := fun k h => hcz (-k) (by simp [h])
    rw [regularizedConfluent_eq_div_Gamma hcn]
    have := kummerM_div_Gamma_connection_of_not_int a c hcz (-1) (Or.inr rfl) (hc _)
    rw [this]
    congr 3 <;> ring_nf

/-- `𝐌(a,b,x)` is real for real `a`, `b`, `x`. -/
theorem KummerUZeroCount.regM_im (a b x : ℝ) :
    (regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)).im = 0 := by
  rw [regularizedConfluent_eq_tsum]
  have : ∀ n : ℕ, pochhammer (a : ℂ) n * (x : ℂ) ^ n / n.factorial * (Gamma ((b : ℂ) + n))⁻¹ =
      (((ascPochhammer ℝ n).eval a * x ^ n / n.factorial * (Real.Gamma (b + n))⁻¹ : ℝ) : ℂ) := by
    intro n
    rw [pochhammer_ofReal, show (b : ℂ) + n = ((b + n : ℝ) : ℂ) by push_cast; ring,
                                                                     Complex.Gamma_ofReal]
    push_cast; ring
  simp_rw [this, ← ofReal_tsum, ofReal_im]

/-- Continuity of `z ↦ z^s` at a negative real point within the closed upper half-plane. -/
theorem KummerUZeroCount.continuousWithinAt_cpow_of_neg (s : ℂ) {x : ℝ} (hx : x < 0) :
    ContinuousWithinAt (fun z : ℂ => z ^ s) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
  have hl := continuousWithinAt_log_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using hx)
    (by simp)
  have h : ContinuousWithinAt (fun z => exp (log z * s)) {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    (hl.mul (continuousWithinAt_const (b := s))).cexp
  have hz0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne
  refine h.congr_of_eventuallyEq ?_ (by rw [cpow_def_of_ne_zero hz0])
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with z hz
  exact cpow_def_of_ne_zero hz s

/-- For noninteger `b`, `U(a,b,·)` is continuous at a negative real point within the closed upper
half-plane (its connection formula is). -/
theorem KummerUZeroCount.continuousWithinAt_kummerU_of_neg (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n)
    {x : ℝ} (hx : x < 0) :
    ContinuousWithinAt (kummerU a b) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
  have hbk : ∀ k : ℕ, b ≠ -k := fun k h => hb (-k) (by simp [h])
  have h2b : ∀ k : ℕ, 2 - b ≠ -k := fun k h => hb (k + 2) (by push_cast; linear_combination -h)
  have hfun : kummerU a b = fun z => Gamma (1 - b) / Gamma (a - b + 1) * kummerM a b z +
      Gamma (b - 1) / Gamma a * z ^ (1 - b) * kummerM (a - b + 1) (2 - b) z := by
    funext z; rw [kummerU_eq_connection a b z hb]; rfl
  rw [hfun]
  have hM1 := (hasFPowerSeriesOnBall_kummerM (a := a) hbk).analyticAt_of_mem
    (y := (x : ℂ)) (by simp)
  have hM2 := (hasFPowerSeriesOnBall_kummerM (a := a - b + 1) h2b).analyticAt_of_mem
    (y := (x : ℂ)) (by simp)
  exact (continuousWithinAt_const.mul hM1.continuousAt.continuousWithinAt).add
    ((continuousWithinAt_const.mul (KummerUZeroCount.continuousWithinAt_cpow_of_neg (1 - b) hx)).mul
      hM2.continuousAt.continuousWithinAt)

/-- **The Wronskian 13.2.34 on the negative real axis**, written with the principal values of the
contiguous functions: for `x < 0` and all complex `a`, `b`,
`𝐌(a,b,x)(-a U(a+1,b+1,x)) - U(a,b,x)(a 𝐌(a+1,b+1,x)) = -x^{-b} e^x / Γ(a)`. -/
theorem KummerUZeroCount.wronskian_neg (a b : ℂ) {x : ℝ} (hx : x < 0) :
    regularizedHGFun {a} {b} (x : ℂ) * (-a * kummerU (a + 1) (b + 1) x) -
      kummerU a b x * (a * regularizedHGFun {a + 1} {b + 1} (x : ℂ)) =
        -((x : ℂ) ^ (-b) * exp (x : ℂ)) / Gamma a := by
  have hz0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne
  set H : Set ℂ := {z : ℂ | 0 ≤ z.im} with hH
  -- noninteger second parameter: limit from the upper half-plane
  have key : ∀ c ∈ integerComplement,
      regularizedHGFun {a} {c} (x : ℂ) * (-a * kummerU (a + 1) (c + 1) x) -
        kummerU a c x * (a * regularizedHGFun {a + 1} {c + 1} (x : ℂ)) =
          -((x : ℂ) ^ (-c) * exp (x : ℂ)) / Gamma a := by
    intro c hc
    have hcz := forall_of_mem_integerComplement hc
    have hc1 : ∀ n : ℤ, c + 1 ≠ n := fun n h => hcz (n - 1) (by push_cast; linear_combination h)
    set F : ℂ → ℂ := fun z => regularizedHGFun {a} {c} z * (-a * kummerU (a + 1) (c + 1) z) -
        kummerU a c z * (a * regularizedHGFun {a + 1} {c + 1} z) with hF
    set G : ℂ → ℂ := fun z => -(z ^ (-c) * exp z) / Gamma a with hG
    have hMc : ∀ (p q : ℂ), Continuous fun z : ℂ => regularizedHGFun {p} {q} z := fun p q =>
      continuous_regularizedConfluent.comp (by fun_prop : Continuous fun z : ℂ => (p, q, z))
    have hFc : ContinuousWithinAt F H (x : ℂ) :=
      ((hMc a c).continuousWithinAt.mul (continuousWithinAt_const.mul
        (KummerUZeroCount.continuousWithinAt_kummerU_of_neg (a + 1) hc1 hx))).sub
        ((KummerUZeroCount.continuousWithinAt_kummerU_of_neg a hcz hx).mul
          (continuousWithinAt_const.mul (hMc (a + 1) (c + 1)).continuousWithinAt))
    have hGc : ContinuousWithinAt G H (x : ℂ) :=
      (((KummerUZeroCount.continuousWithinAt_cpow_of_neg (-c) hx).mul
        (Complex.continuous_exp.continuousWithinAt)).neg).div_const _
    -- the path `ε ↦ x + iε`
    set g : ℝ → ℂ := fun ε => (x : ℂ) + ε * I with hg
    have hgt : Tendsto g (𝓝[>] 0) (𝓝[H] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous g := by fun_prop
        have h0 : g 0 = x := by simp [hg]
        exact h0 ▸ (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp [hH, hg, le_of_lt (mem_Ioi.1 hε)]
    have h1 := hFc.tendsto.comp hgt
    have h2 := hGc.tendsto.comp hgt
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0:ℝ) < ε := hε
    have hz : g ε ∈ slitPlane := by
      rw [mem_slitPlane_iff]; right; simp [hg, hε'.ne']
    have hW := wronskian_regularizedHGFun_kummerU_all a c hz
    rw [ODE.wronskian, deriv_kummerU _ _ hz, deriv_regularizedConfluent] at hW
    simp only [Function.comp_apply, hF, hG]
    rw [← hW]
  refine eq_of_continuousAt_of_integerComplement
    (f := fun c => regularizedHGFun {a} {c} (x : ℂ) * (-a * kummerU (a + 1) (c + 1) x) -
        kummerU a c x * (a * regularizedHGFun {a + 1} {c + 1} (x : ℂ)))
    (g := fun c => -((x : ℂ) ^ (-c) * exp (x : ℂ)) / Gamma a) ?_ ?_ key
  · have hR : ∀ (p : ℂ) (q : ℂ → ℂ), Continuous q →
        ContinuousAt (fun c => regularizedHGFun {p} {q c} (x : ℂ)) b := fun p q hq =>
      (continuous_regularizedConfluent.comp (by fun_prop :
        Continuous fun c : ℂ => (p, q c, (x : ℂ)))).continuousAt
    exact ((hR a id continuous_id).mul (continuousAt_const.mul
      (continuousAt_kummerU_comp continuousAt_const (by fun_prop) hz0))).sub
      ((continuousAt_kummerU_comp continuousAt_const continuousAt_id hz0).mul
        (continuousAt_const.mul (hR (a + 1) (fun c => c + 1) (by fun_prop))))
  · exact (((continuousAt_id.neg.const_cpow (Or.inl hz0)).mul continuousAt_const).neg).div_const _

/-- `U(a,b,·)` and `𝐌(a,b,·)` have no common zero on the negative axis when `a ∉ -ℕ`, by
`KummerUZeroCount.wronskian_neg`. -/
theorem KummerUZeroCount.neg_no_common_zero {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {x : ℝ} (hx : x < 0)
    (hU : kummerU a b x = 0) (hM : regularizedHGFun {a} {b} (x : ℂ) = 0) : False := by
  have hW := KummerUZeroCount.wronskian_neg a b hx
  rw [hU, hM] at hW
  have hz0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne
  have hpw : (x : ℂ) ^ (-b) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz0 h.1
  have : -((x : ℂ) ^ (-b) * exp (x : ℂ)) / Gamma a ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero hpw (exp_ne_zero _))) (Gamma_ne_zero ha)
  exact this (by simpa using hW.symm)

/-- The term `e^{-πi s} e^x U(b-a,b,-x)/Γ(a)` of `KummerUZeroCount.connection_neg` is `e^{-πi s}`
times a real number. -/
theorem KummerUZeroCount.neg_second_term (a b : ℝ) {x : ℝ} (hx : x < 0) (θ : ℂ) :
    θ / Gamma (a : ℂ) * exp (x : ℂ) * kummerU ((b : ℂ) - a) b (-(x : ℂ)) =
      θ * ((Real.exp x * KummerUZeroCount.realU (b - a) b (-x) / Real.Gamma a : ℝ) : ℂ) := by
  have ht : (0:ℝ) < -x := by linarith
  have hU := KummerUZeroCount.realU_eq (b - a) b ht
  push_cast at hU
  rw [hU, Complex.Gamma_ofReal]
  push_cast
  ring

/-- **No zeros on the negative axis, noninteger `b - a`.** For real `a ∉ -ℕ` and real `b` with
`b - a ∉ ℤ`, the principal branch of `U(a,b,·)` has no zeros on `(-∞, 0)`. -/
theorem KummerUZeroCount.realU_neg_ne_zero_of_nonint (a b : ℝ) (ha : ∀ m : ℕ, a ≠ -(m : ℝ))
    (hba : ∀ n : ℤ, b - a ≠ n) {x : ℝ} (hx : x < 0) : kummerU (a : ℂ) b x ≠ 0 := by
  intro hU
  have ha' : ∀ m : ℕ, (a : ℂ) ≠ -(m : ℂ) := fun m h => ha m (by exact_mod_cast h)
  have hL := KummerUZeroCount.connection_neg (a : ℂ) b hx
  rw [hU, mul_zero, zero_add, KummerUZeroCount.neg_second_term a b hx] at hL
  set Q := Real.exp x * KummerUZeroCount.realU (b - a) b (-x) / Real.Gamma a with hQ
  have him := KummerUZeroCount.regM_im a b x
  rw [hL] at him
  have hE : exp (-((b : ℂ) - a) * π * I) = exp (((-(b - a) * π : ℝ) : ℂ) * I) := by
    push_cast; ring_nf
  rw [hE, Complex.mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im,
    mul_zero, zero_add] at him
  have hsin : Real.sin (-(b - a) * π) ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff]
    rintro ⟨n, hn⟩
    apply hba (-n)
    have := Real.pi_pos
    push_cast
    have : ((n : ℝ) + (b - a)) * π = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hQ0 : Q = 0 := (mul_eq_zero.1 him).resolve_left hsin
  refine KummerUZeroCount.neg_no_common_zero ha' hx hU ?_
  rw [hL, hQ0]; simp

/-- **Imaginary part on the negative axis, integer `b`.** For `n, k ∈ ℕ` with `k ≤ n` and
`x < 0`, `Im U(n,k,x) = (-1)^k π 𝐌(n,k,x) / Γ(n-k+1)`. -/
theorem KummerUZeroCount.realU_neg_im_nat (n k : ℕ) (hkn : k ≤ n) {x : ℝ} (hx : x < 0) :
    (kummerU (n : ℂ) (k : ℂ) x).im =
      (-1) ^ k * π * (regularizedHGFun {((n : ℝ) : ℂ)} {(k : ℂ)} (x : ℂ)).re /
        Real.Gamma (n - k + 1) := by
  set f : ℝ → ℝ := fun a => (kummerU (a : ℂ) (k : ℂ) x).im with hf
  set g : ℝ → ℝ := fun a => (-1) ^ k * π * (regularizedHGFun {(a : ℂ)} {(k : ℂ)} (x : ℂ)).re /
    Real.Gamma (a - k + 1) with hg
  have hz0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne
  have hpos : (0:ℝ) < n - k + 1 := by
    have : (k:ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  -- the identity for noninteger `a ∈ (n, n+1)`
  have hoff : ∀ a ∈ Ioo (n : ℝ) (n + 1), f a = g a := by
    intro a ha
    have hai : ∀ m : ℤ, a ≠ m := fun m h => by
      rw [h] at ha
      have h1 : (n : ℤ) < m := by exact_mod_cast ha.1
      have h2 : m < (n : ℤ) + 1 := by exact_mod_cast ha.2
      omega
    have ha0 : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg n) ha.1
    have hka : ∀ m : ℤ, (k : ℝ) - a ≠ m := fun m h => hai (k - m) (by push_cast; linarith)
    have hG1 : Real.Gamma (a - k + 1) ≠ 0 := Real.Gamma_ne_zero fun m h =>
      hai (k - 1 - m) (by push_cast; linarith)
    have hG2 : Real.Gamma (k - a) ≠ 0 := Real.Gamma_ne_zero fun m h =>
      hka (-m) (by push_cast; linarith)
    have hL := KummerUZeroCount.connection_neg (a : ℂ) (k : ℂ) hx
    rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; rfl,
                                            KummerUZeroCount.neg_second_term a k hx] at hL
    set Q := Real.exp x * KummerUZeroCount.realU (k - a) k (-x) / Real.Gamma a
    set Mr := (regularizedHGFun {(a : ℂ)} {((k : ℝ) : ℂ)} (x : ℂ)).re with hMr
    have hMc : regularizedHGFun {(a : ℂ)} {((k : ℝ) : ℂ)} (x : ℂ) = (Mr : ℂ) :=
      Complex.ext (by simp [hMr]) (by have := KummerUZeroCount.regM_im a k x; simpa using this)
    rw [hMc, show ((k : ℝ) : ℂ) - a = ((k - a : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal] at hL
    -- solve for `U`
    have hE1 : exp ((a : ℂ) * π * I) ≠ 0 := exp_ne_zero _
    have hGc : ((Real.Gamma (k - a) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG2
    have hU : kummerU (a : ℂ) ((k : ℝ) : ℂ) x = (Real.Gamma (k - a) : ℂ) *
        (exp (((-(a * π)) : ℝ) * I) * Mr - (-1) ^ k * Q) := by
      have hk : exp (-(((k - a : ℝ) : ℂ)) * π * I) = exp (((a * π : ℝ) : ℂ) * I) * (-1) ^ k := by
        rw [show -(((k - a : ℝ) : ℂ)) * π * I = ((a * π : ℝ) : ℂ) * I + (k : ℂ) * (-(π * I))
          by push_cast; ring, exp_add, exp_nat_mul, exp_neg, exp_pi_mul_I]
        norm_num
      rw [hk] at hL
      have hE : exp (((-(a * π)) : ℝ) * I) * exp ((a : ℂ) * π * I) = 1 := by
        rw [← exp_add]; push_cast; ring_nf; exact exp_zero
      have hE' : exp (((a * π : ℝ) : ℂ) * I) = exp ((a : ℂ) * π * I) := by push_cast; ring_nf
      rw [hE'] at hL
      have hinv : (Real.Gamma (k - a) : ℂ) * (Real.Gamma (k - a) : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ hGc
      rw [hL]
      linear_combination (-(kummerU (a : ℂ) ((k : ℝ) : ℂ) x) * exp (((-(a * π)) : ℝ) * I) *
        exp ((a : ℂ) * π * I)) * hinv + (-(kummerU (a : ℂ) ((k : ℝ) : ℂ) x) -
        (Real.Gamma (k - a) : ℂ) * (-1) ^ k * Q) * hE
    have hfa : f a = Real.Gamma (k - a) * (-Real.sin (a * π) * Mr) := by
      simp only [hf]
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, hU]
      have h1 : ((-1 : ℂ) ^ k * (Q : ℂ)) = (((-1) ^ k * Q : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.mul_im, Complex.sub_im, Complex.mul_im, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im, ofReal_re, ofReal_im, ofReal_im, ofReal_re, ofReal_im,
        Real.sin_neg]
      ring
    -- Gamma reflection
    have hrefl := Real.Gamma_mul_Gamma_one_sub (k - a)
    rw [show 1 - (k - a) = a - k + 1 by ring] at hrefl
    have hsin : Real.sin (π * (k - a)) = -((-1) ^ k * Real.sin (a * π)) := by
      rw [show π * (k - a) = k * π - a * π by ring, Real.sin_nat_mul_pi_sub]
    have hsin0 : Real.sin (π * (k - a)) ≠ 0 := by
      intro h; rw [h, div_zero] at hrefl
      exact mul_ne_zero hG2 hG1 hrefl
    have hprod : Real.Gamma (k - a) * Real.Gamma (a - k + 1) * Real.sin (π * (k - a)) = π := by
      rw [hrefl]; field_simp
    rw [hfa]
    simp only [hg]
    rw [eq_div_iff hG1]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsin] at hprod
    have : Mr = (regularizedHGFun {(a : ℂ)} {(k : ℂ)} (x : ℂ)).re := by
      simp [hMr]
    rw [← this]
    linear_combination ((-1 : ℝ) ^ k * Mr) * hprod + (Real.Gamma (k - a) *
      Real.Gamma (a - k + 1) * Real.sin (a * π) * Mr) * hsq
  -- continuity at `n`
  have hfc : ContinuousAt f n := by
    have h := continuousAt_kummerU_comp (A := id) (B := fun _ => (k : ℂ)) (b := ((n : ℝ) : ℂ))
      continuousAt_id continuousAt_const hz0
    exact Complex.continuous_im.continuousAt.comp
      (h.comp (f := fun a : ℝ => (a : ℂ)) continuous_ofReal.continuousAt)
  have hgc : ContinuousAt g n := by
    have hM : Continuous fun a : ℝ => (regularizedHGFun {(a : ℂ)} {(k : ℂ)} (x : ℂ)).re :=
      Complex.continuous_re.comp (continuous_regularizedConfluent.comp
        (by fun_prop : Continuous fun a : ℝ => ((a : ℂ), (k : ℂ), (x : ℂ))))
    have hG : ContinuousAt (fun a : ℝ => Real.Gamma (a - k + 1)) n :=
      (Real.differentiableAt_Gamma (fun m h => by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
        ).continuousAt.comp (by fun_prop)
    exact (continuousAt_const.mul hM.continuousAt).div hG (Real.Gamma_pos_of_pos hpos).ne'
  have := tendsto_nhds_unique (hfc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (n : ℝ))))
    ((hgc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT (show (n : ℝ) < n + 1 by linarith))
        fun a ha => (hoff a ha).symm))
  simpa [hf, hg] using this

/-- **No zeros on the negative axis, integer parameters.** For `n, k ∈ ℕ` with `1 ≤ n` and
`k ≤ n`, `U(n,k,·)` has no zeros on `(-∞, 0)`. -/
theorem KummerUZeroCount.realU_neg_ne_zero_nat (n k : ℕ) (hn : 1 ≤ n) (hkn : k ≤ n)
    {x : ℝ} (hx : x < 0) :
    kummerU (n : ℂ) (k : ℂ) x ≠ 0 := by
  intro hU
  have him := KummerUZeroCount.realU_neg_im_nat n k hkn hx
  rw [hU, zero_im] at him
  have hpos : (0:ℝ) < n - k + 1 := by
    have : (k:ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hG := Real.Gamma_pos_of_pos hpos
  have hpk : ((-1 : ℝ) ^ k * π) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) Real.pi_ne_zero
  have hMr : (regularizedHGFun {((n : ℝ) : ℂ)} {(k : ℂ)} (x : ℂ)).re = 0 := by
    have h := him.symm
    rw [div_eq_zero_iff, or_iff_left hG.ne', mul_eq_zero, or_iff_right hpk] at h
    exact h
  have hM : regularizedHGFun {(n : ℂ)} {(k : ℂ)} (x : ℂ) = 0 := by
    have hi := KummerUZeroCount.regM_im n k x
    push_cast at hMr hi
    exact Complex.ext hMr hi
  refine KummerUZeroCount.neg_no_common_zero (a := (n : ℂ)) (fun m h => ?_) hx hU hM
  have : (n : ℝ) = -(m : ℝ) := by exact_mod_cast h
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]

/-- **No zeros on the negative axis (DLMF 13.9.13 in pointwise form).** For real `a ∉ -ℕ` and
real `b ≤ a + 1`, the principal branch of `U(a,b,·)` has no zeros on `(-∞, 0)`. -/
theorem KummerUZeroCount.realU_neg_ne_zero {a b : ℝ} (h : a + 1 ≥ b)
    (ha : ∀ m : ℕ, a ≠ -(m : ℝ)) {x : ℝ}
    (hx : x < 0) : kummerU (a : ℂ) b x ≠ 0 := by
  have hz0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne
  have hpw : ∀ c : ℂ, (x : ℂ) ^ c ≠ 0 := fun c => by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz0 h.1
  by_cases hba : ∀ n : ℤ, b - a ≠ n
  · exact KummerUZeroCount.realU_neg_ne_zero_of_nonint a b ha hba hx
  push Not at hba
  obtain ⟨j, hj⟩ := hba
  have hj1 : j ≤ 1 := by
    have : (j : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hb : b = a + j := by linarith
  have hnat : ∀ (z : ℤ), 0 ≤ z → ((z.toNat : ℕ) : ℂ) = ((z : ℝ) : ℂ) := fun z hz => by
    have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
    have h2 : ((((z.toNat : ℕ) : ℤ) : ℝ) : ℂ) = ((z : ℝ) : ℂ) := by rw [this]
    push_cast at h2 ⊢; exact h2
  rcases eq_or_lt_of_le hj1 with hj1 | hj1
  · -- `b = a + 1`
    subst hj1
    rw [kummerU_kummer_transform_all _ _ hz0]
    refine mul_ne_zero (hpw _) ?_
    rw [show (a : ℂ) - b + 1 = 0 by rw [hb]; push_cast; ring, kummerU_zero]
    exact one_ne_zero
  have hj0 : j ≤ 0 := by omega
  have ha' : (a : ℂ) - b + 1 = (((1 - j : ℤ) : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have hb' : (2 : ℂ) - b = ((2 - b : ℝ) : ℂ) := by push_cast; ring
  by_cases hai : ∀ m : ℤ, a ≠ m
  · rw [kummerU_kummer_transform_all _ _ hz0]
    refine mul_ne_zero (hpw _) ?_
    rw [ha', hb']
    refine KummerUZeroCount.realU_neg_ne_zero_of_nonint _ _ (fun m hm => ?_)
        (fun m hm => hai (1 - m) ?_) hx
    · have : ((1 - j : ℤ) : ℝ) ≥ 1 := by
        have : (1 : ℤ) ≤ 1 - j := by omega
        exact_mod_cast this
      linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
    · push_cast at hm ⊢; linarith
  push Not at hai
  obtain ⟨m, hm⟩ := hai
  have hm1 : 1 ≤ m := by
    by_contra hcon
    refine ha (-m).toNat ?_
    have h3 := hnat (-m) (by omega)
    have h4 : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
      have := congrArg Complex.re h3
      simpa using this
    rw [hm, h4]; ring
  by_cases hbn : 0 ≤ m + j
  · have hA : (a : ℂ) = ((m.toNat : ℕ) : ℂ) := by rw [hnat m (by omega), hm]
    have hB : (b : ℂ) = (((m + j).toNat : ℕ) : ℂ) := by
      rw [hnat _ hbn, hb, hm]; push_cast; ring
    rw [hA, hB]
    exact KummerUZeroCount.realU_neg_ne_zero_nat _ _ (by omega) (by omega) hx
  · rw [kummerU_kummer_transform_all _ _ hz0]
    refine mul_ne_zero (hpw _) ?_
    have hn : (a : ℂ) - b + 1 = (((1 - j).toNat : ℕ) : ℂ) := by
      rw [ha', hnat _ (by omega)]
    have hk : (2 : ℂ) - b = (((2 - m - j).toNat : ℕ) : ℂ) := by
      rw [hnat _ (by omega), hb, hm]; push_cast; ring
    rw [hn, hk]
    exact KummerUZeroCount.realU_neg_ne_zero_nat _ _ (by omega) (by omega) hx

end NegativeAxis

end DLMF.Confluent
