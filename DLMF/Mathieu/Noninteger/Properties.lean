/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Noninteger.Basic
import DLMF.Mathieu.Noninteger.EigenfunctionData
import DLMF.Mathieu.Noninteger.RealContinuation
import DLMF.Mathieu.Noninteger.ExpSeries
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.Floquet
import DLMF.Mathieu.Properties.FloquetExponents
import DLMF.Mathieu.Properties.BasicSolutions
import DLMF.Mathieu.Basic.Floquet
import DLMF.Mathieu.Basic.Properties

/-!
# Mathieu functions of noninteger order: normality of real parameters

For real `ν ∉ ℤ` and real `q`, the straight segment from `0` to `q` is normal
(`DLMF.Mathieu.MathieuNormalSegment`), so `λ_ν(q)` and `me_ν(z, q)` of
`DLMF.Mathieu.Noninteger.Basic` are given by a genuine continuation (DLMF §28.12(i)). The proof
follows the root of `cos πν = w_I(π; a, tq)` along `t ∈ [0, 1]`
(`DLMF.Mathieu.Noninteger.RealContinuation`) and builds the continued coefficient sequence from
the Floquet solution with that characteristic exponent, normalized by 28.14.5. The eigenvalue and
eigenfunction properties of §28.12 are in `DLMF.Mathieu.Noninteger.Eigenfunctions`.

## Main results

* `mathieuNormalSegment_real`: normality of real parameters (DLMF §28.12(i)).
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology Real Classical ComplexConjugate

namespace DLMF.Mathieu

/-! ### Normality of real parameters (DLMF §28.12(i)) -/

/-- At `q = 0` and `a = ν²` an admissible coefficient sequence is `c₀ δ₀` with `c₀² = 1`. -/
private lemma isMeCoeffSeq_zero_q {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) {c : ℤ → ℂ}
    (h : IsMeCoeffSeq ν 0 (ν ^ 2) c) : c = Pi.single 0 (c 0) ∧ c 0 ^ 2 = 1 := by
  have hcm : ∀ m : ℤ, m ≠ 0 → c m = 0 := by
    intro m hm
    have := h.1 m
    simp only [zero_mul, zero_sub, add_zero, neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (sq_sub_add_two_mul_sq_ne_zero hν hm)
  refine ⟨funext fun m => ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp
    · simp [hm, hcm m hm]
  · have h2 := hasSum_single (f := fun m : ℤ => c m ^ 2) (0 : ℤ) fun m hm => by simp [hcm m hm]
    exact h2.unique h.2.2

/-- The coefficients of an absolutely convergent series `∑ c_m e^{i(ν+2m)x}` are determined by
its values on `ℝ`. -/
private lemma eq_of_tsum_exp_series_eq {ν : ℂ} {c d : ℤ → ℂ} (hc : Summable fun m => ‖c m‖)
    (hd : Summable fun m => ‖d m‖)
    (h : ∀ x : ℝ, ∑' m : ℤ, c m * Complex.exp (I * (ν + 2 * m) * x) =
      ∑' m : ℤ, d m * Complex.exp (I * (ν + 2 * m) * x)) : c = d := by
  funext n
  have h1 := integral_tsum_exp_series_mul_exp (ν := ν) hc n
  have h2 := integral_tsum_exp_series_mul_exp (ν := ν) hd n
  simp only [h] at h1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_left_cancel₀ hπ (h1.symm.trans h2)

/-- The series of an admissible coefficient sequence is a Floquet solution. -/
private lemma isFloquetSolution_tsum_of_isMeCoeffSeq {ν q a : ℂ} {c : ℤ → ℂ}
    (h : IsMeCoeffSeq ν q a c) :
    IsFloquetSolution a q ν (fun z => ∑' m : ℤ, c m * Complex.exp (I * (ν + 2 * m) * z)) := by
  refine ⟨isMathieuSolution_tsum_exp_series h.1 h.2.1, fun h0 => ?_, fun z => ?_⟩
  · have hc : c = 0 := by
      refine eq_of_tsum_exp_series_eq (ν := ν) h.2.1 (by simp) fun x => ?_
      simpa using congrFun h0 (x : ℂ)
    have : HasSum (fun m => c m ^ 2) 0 := by simp [hc]
    exact one_ne_zero (this.unique h.2.2).symm
  · beta_reduce
    rw [← tsum_mul_left]
    congr 1; funext m
    have e : Complex.exp (I * (ν + 2 * m) * (z + π)) =
        Complex.exp (π * I * ν) * Complex.exp (I * (ν + 2 * m) * z) *
          Complex.exp (m * (2 * π * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I]; ring

/-- The explicit Floquet solution along a real root path `Λ`. -/
private def realW (ν q : ℝ) (Λ : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  mathieuWII (Λ t) ((t * q : ℝ) : ℂ) π * mathieuWI (Λ t) ((t * q : ℝ) : ℂ) z +
    (Complex.exp (π * I * ν) - mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π) *
      mathieuWII (Λ t) ((t * q : ℝ) : ℂ) z

/-- Its Fourier coefficients. -/
private def realCoeff (ν q : ℝ) (Λ : ℝ → ℝ) (t : ℝ) (n : ℤ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π, realW ν q Λ t x * Complex.exp (-(I * (ν + 2 * n) * x))

section RealPath

variable {ν q : ℝ} {Λ : ℝ → ℝ}

/-- The real solution family has the prescribed Mathieu characteristic exponent. -/
private lemma realW_charExp (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν))
    (t : ℝ) : IsMathieuCharExp (Λ t) ((t * q : ℝ) : ℂ) ν := by
  have hr := Complex.conj_eq_iff_re.mp (conj_mathieuWI_ofReal (Λ t) (t * q) π)
  unfold IsMathieuCharExp
  rw [← hr, hΛ t, Complex.ofReal_cos]
  push_cast; ring_nf

/-- The real solution family satisfies the Floquet multiplier relation. -/
private lemma realW_floquet (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν)) (t : ℝ) :
    IsFloquetSolution (Λ t) ((t * q : ℝ) : ℂ) ν (realW ν q Λ t) :=
  isFloquetSolution_mathieuWII_pi_mul_add (exp_pi_mul_I_mul_ne_inv hν) (realW_charExp hΛ t)

/-- The real coefficient is the Fourier coefficient of the solution family. -/
private lemma realCoeff_fourier (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν)) (t : ℝ) :
    Summable (fun n => ‖realCoeff ν q Λ t n‖) ∧
      (∀ z, HasSum (fun n => realCoeff ν q Λ t n * Complex.exp (I * (ν + 2 * n) * z))
        (realW ν q Λ t z)) ∧
      ∀ n : ℤ, ((t * q : ℝ) : ℂ) * realCoeff ν q Λ t (n + 1) -
        ((Λ t : ℂ) - (ν + 2 * n) ^ 2) * realCoeff ν q Λ t n +
          ((t * q : ℝ) : ℂ) * realCoeff ν q Λ t (n - 1) = 0 := by
  obtain ⟨c, hsum, hhas, hrec⟩ := (realW_floquet hν hΛ t).exists_fourier
  have hs0 : Summable (fun n => ‖c n‖) := by simpa using hsum 0
  have hc : c = realCoeff ν q Λ t := by
    funext n
    have h := integral_tsum_exp_series_mul_exp (ν := ν) hs0 n
    simp only [fun x : ℝ => (hhas x).tsum_eq] at h
    unfold realCoeff
    rw [h]
    field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  subst hc
  exact ⟨hs0, hhas, hrec⟩

/-- Reflection of the real solution family has the stated parity relation. -/
private lemma realW_neg (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν))
    (t x : ℝ) : realW ν q Λ t (-(x : ℂ)) = conj (realW ν q Λ t x) := by
  have hc := realW_charExp hΛ t
  unfold IsMathieuCharExp at hc
  unfold realW
  rw [mathieuWI_neg, mathieuWII_neg]
  simp only [map_add, map_mul, map_sub, conj_mathieuWI_ofReal, conj_mathieuWII_ofReal,
    ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, Complex.conj_I]
  have hcos : 2 * mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π =
      Complex.exp (π * I * ν) + Complex.exp (π * -I * ν) := by
    rw [← hc, Complex.cos]
    rw [show (π : ℂ) * ν * I = π * I * ν by ring, show -((π : ℂ) * ν) * I = π * -I * ν by ring]
    ring
  linear_combination (mathieuWII (Λ t) ((t * q : ℝ) : ℂ) x) * hcos

/-- The real-family Fourier coefficients satisfy conjugation symmetry. -/
private lemma conj_realCoeff (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν)) (t : ℝ) (n : ℤ) :
    conj (realCoeff ν q Λ t n) = realCoeff ν q Λ t n := by
  obtain ⟨hs, hhas, -⟩ := realCoeff_fourier hν hΛ t
  have hd : Summable (fun m => ‖conj (realCoeff ν q Λ t m)‖) := by simp [hs]
  have key := eq_of_tsum_exp_series_eq (ν := ν) hd hs fun x => ?_
  · exact congrFun key n
  · have e : ∀ m : ℤ, conj (realCoeff ν q Λ t m) * Complex.exp (I * (ν + 2 * m) * x) =
        conj (realCoeff ν q Λ t m * Complex.exp (I * (ν + 2 * m) * -(x : ℂ))) := by
      intro m
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast,
        map_ofNat]
      ring
    simp only [e]
    rw [← Complex.conj_tsum, (hhas _).tsum_eq, (hhas _).tsum_eq, realW_neg hΛ, Complex.conj_conj]


/-- The sum of squares of the coefficients, as an integral. -/
private def realNorm (ν q : ℝ) (Λ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π, realW ν q Λ t x * realW ν q Λ t (-(x : ℂ))

/-- Absolute summability of a complex sequence implies summability of its squared terms. -/
private lemma summable_sq_of_summable_norm {c : ℤ → ℂ} (hs : Summable (fun n => ‖c n‖)) :
    Summable (fun n => ‖c n‖ ^ 2) := by
  have hB : ∀ m, ‖c m‖ ≤ ∑' m, ‖c m‖ := fun m => hs.le_tsum m (fun j _ => norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun m => by positivity)
    (fun m => by rw [sq]; exact mul_le_mul_of_nonneg_right (hB m) (norm_nonneg _))
    (hs.mul_left _)

/-- The sum of the squared real-family coefficients has its stated normalization. -/
private lemma hasSum_realCoeff_sq (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν)) (t : ℝ) :
    HasSum (fun n => realCoeff ν q Λ t n ^ 2) (realNorm ν q Λ t) := by
  obtain ⟨hs, hhas, -⟩ := realCoeff_fourier hν hΛ t
  have hs2 : Summable (fun n => realCoeff ν q Λ t n ^ 2) :=
    Summable.of_norm (by simpa [norm_pow] using summable_sq_of_summable_norm hs)
  have hW := (realW_floquet hν hΛ t).1
  have hcont : Continuous (fun x : ℝ =>
      ∑' m : ℤ, realCoeff ν q Λ t m * Complex.exp (I * (ν + 2 * m) * x)) := by
    simp only [fun x : ℝ => (hhas x).tsum_eq]
    exact hW.differentiable.continuous.comp Complex.continuous_ofReal
  have h := integral_tsum_exp_series_mul_neg hs hcont hs2.hasSum
  simp only [fun x : ℝ => (hhas x).tsum_eq, fun x : ℝ => (hhas (-(x : ℂ))).tsum_eq] at h
  unfold realNorm
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Real.pi_ne_zero), one_mul]
  exact hs2.hasSum

/-- The real sum of squares. -/
private def realNormRe (ν q : ℝ) (Λ : ℝ → ℝ) (t : ℝ) : ℝ := (realNorm ν q Λ t).re

/-- The norm of the real solution family equals its integral expression. -/
private lemma realNorm_eq (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν)) (t : ℝ) :
    realNorm ν q Λ t = (realNormRe ν q Λ t : ℂ) ∧ 0 < realNormRe ν q Λ t := by
  obtain ⟨hs, hhas, -⟩ := realCoeff_fourier hν hΛ t
  have hre : ∀ n, realCoeff ν q Λ t n = ((realCoeff ν q Λ t n).re : ℂ) := fun n =>
    (Complex.conj_eq_iff_re.mp (conj_realCoeff hν hΛ t n)).symm
  have hs2 : Summable (fun n => (realCoeff ν q Λ t n).re ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (summable_sq_of_summable_norm hs)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hh : HasSum (fun n => realCoeff ν q Λ t n ^ 2)
      ((∑' n, (realCoeff ν q Λ t n).re ^ 2 : ℝ) : ℂ) := by
    have := (Complex.hasSum_ofReal.mpr hs2.hasSum)
    refine this.congr_fun fun n => ?_
    rw [hre n]; push_cast; simp
  have he := (hasSum_realCoeff_sq hν hΛ t).unique hh
  have hval : realNorm ν q Λ t = (realNormRe ν q Λ t : ℂ) := by
    unfold realNormRe; rw [he]; simp
  refine ⟨hval, ?_⟩
  have hne : ∃ n, realCoeff ν q Λ t n ≠ 0 := by
    by_contra h
    push Not at h
    apply (realW_floquet hν hΛ t).2.1
    funext z
    have := (hhas z).tsum_eq
    simp only [h, zero_mul, tsum_zero] at this
    exact this.symm
  obtain ⟨n, hn⟩ := hne
  have hn' : (realCoeff ν q Λ t n).re ≠ 0 := by
    intro h0; apply hn; rw [hre n, h0]; simp
  unfold realNormRe
  rw [he, Complex.ofReal_re]
  exact hs2.tsum_pos (fun _ => sq_nonneg _) n (by positivity)

/-- The real Floquet solution depends continuously on its variables. -/
private lemma continuous_realW (hΛc : Continuous Λ) :
    Continuous (fun p : ℝ × ℂ => realW ν q Λ p.1 p.2) := by
  have h1 := differentiable_mathieuWI_mathieuWII.1.continuous
  have h2 := differentiable_mathieuWI_mathieuWII.2.continuous
  have hp : Continuous (fun p : ℝ × ℂ => (p.2, ((Λ p.1 : ℝ) : ℂ), ((p.1 * q : ℝ) : ℂ))) := by
    fun_prop
  have hπ : Continuous (fun p : ℝ × ℂ => ((π : ℂ), ((Λ p.1 : ℝ) : ℂ), ((p.1 * q : ℝ) : ℂ))) := by
    fun_prop
  unfold realW
  exact ((h2.comp hπ).mul (h1.comp hp)).add
    ((continuous_const.sub (h1.comp hπ)).mul (h2.comp hp))

/-- The real-family Fourier coefficient depends continuously on the parameter. -/
private lemma continuous_realCoeff (hΛc : Continuous Λ) (n : ℤ) :
    Continuous (fun t => realCoeff ν q Λ t n) := by
  unfold realCoeff
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((continuous_realW hΛc).comp (by fun_prop :
    Continuous (fun p : ℝ × ℝ => (p.1, (p.2 : ℂ))))).mul (by fun_prop)

/-- The real part of the normalization integral depends continuously on the parameter. -/
private lemma continuous_realNormRe (hΛc : Continuous Λ) :
    Continuous (realNormRe ν q Λ) := by
  unfold realNormRe realNorm
  refine Complex.continuous_re.comp (continuous_const.mul ?_)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((continuous_realW hΛc).comp (by fun_prop :
    Continuous (fun p : ℝ × ℝ => (p.1, (p.2 : ℂ))))).mul
    ((continuous_realW hΛc).comp (by fun_prop :
    Continuous (fun p : ℝ × ℝ => (p.1, -(p.2 : ℂ)))))

/-- The normalized coefficients. -/
private def realNormCoeff (ν q : ℝ) (Λ : ℝ → ℝ) (t : ℝ) (n : ℤ) : ℂ :=
  realCoeff ν q Λ t n / (Real.sqrt (realNormRe ν q Λ t) : ℂ)

/-- The normalized real-family coefficients satisfy the Mathieu coefficient recurrence. -/
private lemma isMeCoeffSeq_realNormCoeff (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν)) (t : ℝ) :
    IsMeCoeffSeq ν ((t * q : ℝ) : ℂ) (Λ t) (realNormCoeff ν q Λ t) := by
  obtain ⟨hs, -, hrec⟩ := realCoeff_fourier hν hΛ t
  obtain ⟨hN, hpos⟩ := realNorm_eq hν hΛ t
  have hsq : (Real.sqrt (realNormRe ν q Λ t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨fun m => ?_, ?_, ?_⟩
  · unfold realNormCoeff
    field_simp
    linear_combination hrec m
  · unfold realNormCoeff
    simpa [norm_div] using hs.div_const ‖(Real.sqrt (realNormRe ν q Λ t) : ℂ)‖
  · have h := (hasSum_realCoeff_sq hν hΛ t).div_const (realNormRe ν q Λ t : ℂ)
    rw [hN, div_self (by exact_mod_cast hpos.ne')] at h
    refine h.congr_fun fun n => ?_
    unfold realNormCoeff
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hpos.le]

/-- The normalized real-family coefficient depends continuously on the parameter. -/
private lemma continuous_realNormCoeff (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hΛ : ∀ t, (mathieuWI (Λ t) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν))
    (hΛc : Continuous Λ) (n : ℤ) : Continuous (fun t => realNormCoeff ν q Λ t n) := by
  unfold realNormCoeff
  refine (continuous_realCoeff hΛc n).div
    (Complex.continuous_ofReal.comp (continuous_realNormRe hΛc).sqrt) fun t => ?_
  exact_mod_cast (Real.sqrt_pos.mpr (realNorm_eq hν hΛ t).2).ne'

end RealPath

/-- **Real parameters are normal** (DLMF §28.12(i)): for real `ν ∉ ℤ` and real `q` all the
`λ_ν(q)` are real and `q` is normal (along the whole segment `[0, q]`). The root
`λ_ν(tq)` of `cos πν = w_I(π; a, tq)` is continued along `t ∈ [0, 1]`
(`exists_continuous_re_mathieuWI_pi_eq`), the coefficients are the normalized Fourier
coefficients of the explicit Floquet solution `isFloquetSolution_mathieuWII_pi_mul_add`, and
uniqueness follows from the reality of the eigenvalues (`im_eq_zero_of_isMeCoeffSeq`), the
uniqueness of root paths (`eqOn_of_re_mathieuWI_pi_eq`), Ince's theorem
(`IsFloquetSolution.unique`) and the connectedness of `[0, 1]`. -/
@[dlmf 28.12.i]
theorem mathieuNormalSegment_real {ν q : ℝ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    MathieuNormalSegment ν q ∧ (mathieuLambda ν q).im = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [Complex.ofReal_zero]
    refine ⟨mathieuNormalSegment_zero hν, ?_⟩
    rw [mathieuLambda_zero hν, ← Complex.ofReal_pow, Complex.ofReal_im]
  have hc := abs_cos_pi_mul_lt_one hν
  have h0 : (mathieuWI ((ν ^ 2 : ℝ) : ℂ) 0 π).re = Real.cos (π * ν) := by
    have hF := (isFloquetSolution_mathieuMe hν (mathieuNormalSegment_zero hν)).1
    rw [mathieuLambda_zero hν] at hF
    have hch := (exists_isFloquetSolution_iff_charExp _ _ _).mp ⟨_, hF⟩
    unfold IsMathieuCharExp at hch
    rw [Complex.ofReal_pow, ← hch, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
  obtain ⟨Λ, hΛc, hΛ0, hΛ⟩ := exists_continuous_re_mathieuWI_pi_eq (q := q) hc h0
  set nc := realNormCoeff ν q Λ with hncdef
  have hnc := isMeCoeffSeq_realNormCoeff hν hΛ
  have hnc0 : IsMeCoeffSeq ν 0 ((ν : ℂ) ^ 2) (nc 0) := by
    have := hnc 0
    rwa [zero_mul, Complex.ofReal_zero, hΛ0, Complex.ofReal_pow] at this
  obtain ⟨-, hε2⟩ := isMeCoeffSeq_zero_q hν hnc0
  set ε := nc 0 0 with hεdef
  set cp : ℝ → ℤ → ℂ := fun t n => ε * nc t n with hcpdef
  have hcp : ∀ t, IsMeCoeffSeq ν ((t * q : ℝ) : ℂ) (Λ t) (cp t) := by
    intro t
    obtain ⟨hr, hs, hsq⟩ := hnc t
    refine ⟨fun m => by simp only [cp]; linear_combination ε * hr m, ?_, ?_⟩
    · simpa [cp, norm_mul] using hs.mul_left ‖ε‖
    · have := hsq.mul_left (ε ^ 2)
      rw [show ε ^ 2 * 1 = 1 by rw [hε2, one_mul]] at this
      refine this.congr_fun fun n => ?_
      simp only [cp]; ring
  have hcpc : ∀ m, Continuous (fun t => cp t m) := fun m =>
    continuous_const.mul (continuous_realNormCoeff hν hΛ hΛc m)
  have hcp00 : cp 0 0 = 1 := by simp only [cp]; rw [← sq]; exact hε2
  have hpath : IsMathieuLambdaPath ν q (fun t => (Λ t : ℂ)) cp := by
    refine ⟨(Complex.continuous_ofReal.comp hΛc).continuousOn, fun m => (hcpc m).continuousOn,
      ?_, hcp00, fun t _ => ?_⟩
    · simp [hΛ0]
    · have := hcp t; push_cast at this; exact this
  have huniq : ∀ p' : ℂ × (ℤ → ℂ), (∃ Λ' c', IsMathieuLambdaPath ν q Λ' c' ∧ Λ' 1 = p'.1 ∧
      c' 1 = p'.2) → p' = ((Λ 1 : ℂ), cp 1) := by
    rintro ⟨a', c''⟩ ⟨Λ', c', hp, rfl, rfl⟩
    have hseq : ∀ t ∈ Icc (0 : ℝ) 1, IsMeCoeffSeq ν ((t * q : ℝ) : ℂ) (Λ' t) (c' t) := by
      intro t ht; have := hp.isMeCoeffSeq t ht; push_cast; exact this
    have hreal : ∀ t ∈ Icc (0 : ℝ) 1, Λ' t = ((Λ' t).re : ℂ) := fun t ht =>
      Complex.ext (by simp) (by simp [im_eq_zero_of_isMeCoeffSeq (hseq t ht)])
    have hroot : ∀ t ∈ Icc (0 : ℝ) 1,
        (mathieuWI ((Λ' t).re : ℂ) ((t * q : ℝ) : ℂ) π).re = Real.cos (π * ν) := by
      intro t ht
      have hch := (exists_isFloquetSolution_iff_charExp _ _ _).mp
        ⟨_, isFloquetSolution_tsum_of_isMeCoeffSeq (hseq t ht)⟩
      unfold IsMathieuCharExp at hch
      rw [← hreal t ht, ← hch, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
    have heq := eqOn_of_re_mathieuWI_pi_eq hc (Λ₁ := fun t => (Λ' t).re) (Λ₂ := Λ)
      (Complex.continuous_re.comp_continuousOn hp.continuousOn_lambda) hΛc.continuousOn
      (by
        show (Λ' 0).re = Λ 0
        rw [hp.lambda_zero, hΛ0, ← Complex.ofReal_pow, Complex.ofReal_re]) hroot
      (fun t _ => hΛ t)
    have hΛeq : ∀ t ∈ Icc (0 : ℝ) 1, Λ' t = (Λ t : ℂ) := fun t ht => by
      rw [hreal t ht]; exact congrArg _ (heq ht)
    have hzero : c' 0 = cp 0 := by
      have h1 : IsMeCoeffSeq ν 0 ((ν : ℂ) ^ 2) (c' 0) := by
        have := hseq 0 ⟨le_rfl, zero_le_one⟩
        rwa [zero_mul, Complex.ofReal_zero, hp.lambda_zero] at this
      have h2 : IsMeCoeffSeq ν 0 ((ν : ℂ) ^ 2) (cp 0) := by
        have := hcp 0
        rwa [zero_mul, Complex.ofReal_zero, hΛ0, Complex.ofReal_pow] at this
      rw [(isMeCoeffSeq_zero_q hν h1).1, (isMeCoeffSeq_zero_q hν h2).1, hp.coeff_zero, hcp00]
    have hsign : ∀ t ∈ Icc (0 : ℝ) 1, c' t = cp t ∨ c' t = -cp t := by
      intro t ht
      rcases eq_or_ne t 0 with rfl | ht0
      · exact Or.inl hzero
      have hQ : ((t * q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero ht0 hq
      have hw := isFloquetSolution_tsum_of_isMeCoeffSeq (hcp t)
      have hw' := isFloquetSolution_tsum_of_isMeCoeffSeq (hseq t ht)
      rw [hΛeq t ht] at hw'
      obtain ⟨κ, hκ⟩ := IsFloquetSolution.unique hQ hw hw'
      have hcκ : c' t = fun m => κ * cp t m := by
        refine eq_of_tsum_exp_series_eq (ν := ν) (hseq t ht).2.1
          (by simpa [norm_mul] using (hcp t).2.1.mul_left ‖κ‖) fun x => ?_
        have := congrFun hκ x
        rw [this, ← tsum_mul_left]
        congr 1; funext m; ring
      have hκ2 : κ * κ = 1 := by
        have h1 := (hseq t ht).2.2
        have h2 := (hcp t).2.2.mul_left (κ ^ 2)
        rw [mul_one] at h2
        rw [hcκ] at h1
        have := h1.unique (h2.congr_fun fun m => by ring)
        rw [← sq]; exact this.symm
      rcases mul_self_eq_one_iff.mp hκ2 with h | h
      · left; rw [hcκ, h]; funext m; simp
      · right; rw [hcκ, h]; funext m; simp
    -- connectedness of `[0, 1]`
    set u : Set ℝ := ⋂ m : ℤ, Icc 0 1 ∩ (fun t => c' t m - cp t m) ⁻¹' {0} with hu
    set v : Set ℝ := ⋂ m : ℤ, Icc 0 1 ∩ (fun t => c' t m + cp t m) ⁻¹' {0} with hv
    have huc : IsClosed u := isClosed_iInter fun m =>
      ((hp.continuousOn_coeff m).sub (hcpc m).continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hvc : IsClosed v := isClosed_iInter fun m =>
      ((hp.continuousOn_coeff m).add (hcpc m).continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hmem_u : ∀ t, t ∈ u ↔ t ∈ Icc (0 : ℝ) 1 ∧ c' t = cp t := by
      intro t
      simp only [u, mem_iInter, mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero]
      exact ⟨fun h => ⟨(h 0).1, funext fun m => (h m).2⟩,
        fun h m => ⟨h.1, congrFun h.2 m⟩⟩
    have hmem_v : ∀ t, t ∈ v ↔ t ∈ Icc (0 : ℝ) 1 ∧ c' t = -cp t := by
      intro t
      simp only [v, mem_iInter, mem_inter_iff, mem_preimage, mem_singleton_iff,
        add_eq_zero_iff_eq_neg]
      exact ⟨fun h => ⟨(h 0).1, funext fun m => (h m).2⟩,
        fun h m => ⟨h.1, congrFun h.2 m⟩⟩
    have hcover : Icc (0 : ℝ) 1 ⊆ u ∪ v := by
      intro t ht
      rcases hsign t ht with h | h
      · exact Or.inl ((hmem_u t).2 ⟨ht, h⟩)
      · exact Or.inr ((hmem_v t).2 ⟨ht, h⟩)
    have hdisj : Icc (0 : ℝ) 1 ∩ (u ∩ v) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro ht htu htv
      have e1 := ((hmem_u t).1 htu).2
      have e2 := ((hmem_v t).1 htv).2
      have hz : cp t = 0 := by
        funext m
        have := congrFun (e1.symm.trans e2) m
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
        linear_combination this / 2
      have := (hcp t).2.2
      rw [hz] at this
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact one_ne_zero (hasSum_zero.unique this).symm
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc) u v huc hvc
      hcover hdisj with h | h
    · have h1 := ((hmem_u 1).1 (h ⟨zero_le_one, le_rfl⟩)).2
      rw [hΛeq 1 ⟨zero_le_one, le_rfl⟩, h1]
    · exfalso
      have h1 := ((hmem_v 0).1 (h ⟨le_rfl, zero_le_one⟩)).2
      rw [hzero] at h1
      have := congrFun h1 0
      simp only [Pi.neg_apply, hcp00] at this
      norm_num at this
  have hex : ∃ Λ' c', IsMathieuLambdaPath ν q Λ' c' ∧ Λ' 1 = ((Λ 1 : ℂ), cp 1).1 ∧
      c' 1 = ((Λ 1 : ℂ), cp 1).2 := ⟨fun t => (Λ t : ℂ), cp, hpath, rfl, rfl⟩
  refine ⟨⟨_, hex, huniq⟩, ?_⟩
  rw [mathieuLambda_of_not_int hν, mathieuLambdaData_eq_of_unique hex huniq]
  simp

end DLMF.Mathieu
