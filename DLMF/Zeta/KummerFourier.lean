/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.Kummer
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Zeta.DirichletTest
import DLMF.Zeta.Hurwitz.ValuesAndDerivatives
import DLMF.Zeta.Hurwitz.SpecialValues
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Kummer's pointwise Fourier expansion

Kummer's Fourier series for `log Γ x` on `0 < x < 1` (Andrews, Askey and Roy,
*Special Functions*, Theorem 1.7.1). The theorem uses ordered partial sums of
`log(n) / n * sin(2π n x)`. The proof differentiates the odd part of the
Hurwitz Fourier series at parameter `1` using locally uniform convergence.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace DLMF.Zeta.Real

open DLMF.Gamma DLMF.Gamma.Real

/-- The normalization of Hurwitz's cosine series at the parameter `s`. -/
private def hurwitzFourierNormalization (a : ℝ) (s : ℂ) : ℂ :=
  DLMF.Zeta.hurwitzZetaComplex (1 - s) a * (2 * π : ℂ) ^ s / (2 * Complex.Gamma s)

/-- Zeroth-order Hurwitz value and Lerch's formula give the derivative of the
normalized Fourier series at one. -/
private theorem hasDerivAt_hurwitzFourierNormalization {a : ℝ} (ha : 0 < a) :
    HasDerivAt (hurwitzFourierNormalization a)
      (π * (-(Real.log (Real.Gamma a) - Real.log (2 * π) / 2) +
        (1 / 2 - a) * (Real.eulerMascheroniConstant + Real.log (2 * π))) : ℝ) 1 := by
  have hn (m : ℕ) : (a : ℂ) ≠ -(m : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simpa only [ofReal_re] using ha) m
  have hζ₀ := (DLMF.Zeta.differentiableAt_hurwitzZetaComplex
    (s := 0) zero_ne_one hn).hasDerivAt
  rw [DLMF.Zeta.deriv_hurwitzZetaComplex_zero ha] at hζ₀
  have hζ := hζ₀.comp_of_eq 1
    ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))) (by simp)
  have hπ : 0 < 2 * π := by positivity
  have hp : HasDerivAt (fun s : ℂ => (2 * π : ℂ) ^ s)
      ((2 * π : ℂ) * Real.log (2 * π)) 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).const_cpow (c := (2 * π : ℂ)) (Or.inr one_ne_zero)
    have he : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
    simpa only [id, cpow_one, mul_one, he, ← ofReal_log hπ.le] using h
  have hd := (hζ.mul hp).div (Complex.hasDerivAt_Gamma_one.const_mul 2)
    (by norm_num : 2 * Complex.Gamma (1 : ℂ) ≠ 0)
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, id, Complex.Gamma_one, mul_one,
    cpow_one, sub_self,
    DLMF.Zeta.hurwitzZetaComplex_zero (a := (a : ℂ)) (by simpa only [ofReal_re] using ha)]
  push_cast
  ring

/-- The odd part of the exponential Fourier term at frequency `k + 1`. -/
private theorem exp_fourier_sub (x : ℝ) (k : ℕ) :
    cexp (2 * π * I * (k + 1) * x) - cexp (2 * π * I * (k + 1) * (-x : ℝ)) =
      2 * I * sin (2 * (k + 1) * π * x) := by
  let θ : ℂ := 2 * (k + 1) * π * x
  have hpositive : 2 * π * I * (k + 1) * x = θ * I := by dsimp [θ]; ring
  have hnegative : 2 * π * I * (k + 1) * (-x : ℝ) = -θ * I := by
    dsimp [θ]
    push_cast
    ring
  rw [hpositive, hnegative]
  change cexp (θ * I) - cexp (-θ * I) = 2 * I * sin θ
  unfold Complex.sin
  linear_combination (cexp (θ * I) - cexp (-θ * I)) * I_sq

/-- The odd part in the source variable of a Hurwitz cosine term equals the
corresponding difference of exponential terms times a common sine factor. -/
private theorem hurwitzFourier_term_sub (x : ℝ) (s : ℂ) (k : ℕ) :
    cos (π * s / 2 - 2 * (k + 1) * π * x) - cos (π * s / 2 - 2 * (k + 1) * π * (1 - x)) =
      sin (π * s / 2) / I *
        (cexp (2 * π * I * (k + 1) * x) - cexp (2 * π * I * (k + 1) * (-x : ℝ))) := by
  let θ : ℂ := 2 * (k + 1) * π * x
  have hperiod : π * s / 2 - 2 * (k + 1) * π * (1 - x) =
      π * s / 2 + θ - ((k + 1 : ℕ) : ℤ) * (2 * π) := by dsimp [θ]; push_cast; ring
  rw [exp_fourier_sub, hperiod, Complex.cos_sub_int_mul_two_pi]
  change cos (π * s / 2 - θ) - cos (π * s / 2 + θ) =
    sin (π * s / 2) / I * (2 * I * sin θ)
  rw [Complex.cos_sub, Complex.cos_add]
  field_simp [I_ne_zero]
  ring

/-- Frequencies strictly between zero and one are nonintegral. -/
private theorem nonintegral_of_mem_Ioo {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∀ m : ℤ, x ≠ m := by
  intro m he
  rw [he] at hx hx1
  have h : (0 : ℤ) < m := by exact_mod_cast hx
  have h' : m < 1 := by exact_mod_cast hx1
  omega

/-- The antisymmetrized normalized Hurwitz series equals the corresponding
exponential zeta difference times the sine of the common phase. -/
private theorem hurwitzFourierNormalization_sub {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {s : ℂ} (hs : 0 < s.re) :
    hurwitzFourierNormalization x s - hurwitzFourierNormalization (1 - x) s =
      sin (π * s / 2) / I *
        (HurwitzZeta.expZeta (x : UnitAddCircle) s -
          HurwitzZeta.expZeta ((-x : ℝ) : UnitAddCircle) s) := by
  have hsr : s ≠ 0 := by intro he; rw [he, zero_re] at hs; exact lt_irrefl _ hs
  have h1s : 1 - s ≠ 1 := fun h => hsr (by linear_combination -h)
  have hx' : 0 < 1 - x := sub_pos.mpr hx1
  have hx'1 : 1 - x < 1 := by linarith
  have hy := DLMF.Zeta.hurwitzZetaComplex_eq_hurwitzZeta hx hx1.le h1s
  have hy' := DLMF.Zeta.hurwitzZetaComplex_eq_hurwitzZeta hx' hx'1.le h1s
  have hX := DLMF.Zeta.hurwitzZeta_one_sub_fourier (s := s) (a := x) (Or.inl ⟨hx, hx1, hs⟩)
  have hY := DLMF.Zeta.hurwitzZeta_one_sub_fourier (s := s) (a := 1 - x)
    (Or.inl ⟨hx', hx'1, hs⟩)
  rw [← hy] at hX
  rw [← hy'] at hY
  have hE := DLMF.Zeta.tendsto_sum_exp_div_cpow_expZeta
    (x := x) (s := s) (Or.inl ⟨nonintegral_of_mem_Ioo hx hx1, hs⟩)
  have hn (m : ℤ) : -x ≠ m :=
    fun h => nonintegral_of_mem_Ioo hx hx1 (-m) (by push_cast; linarith)
  have hE' := DLMF.Zeta.tendsto_sum_exp_div_cpow_expZeta (s := s) (Or.inl ⟨hn, hs⟩)
  have h := (hE.sub hE').const_mul (sin (π * s / 2) / I)
  refine tendsto_nhds_unique (hX.sub hY) (h.congr fun N => ?_)
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm := hurwitzFourier_term_sub x s k
  push_cast at hterm ⊢
  rw [← mul_sub, hterm]
  ring

/-- Kummer's Fourier expansion of the real logarithmic gamma function.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.7.1, pp. 29–31. -/
theorem tendsto_sum_log_Gamma_sine {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      Real.log (n + 1) / (n + 1) * Real.sin (2 * Real.pi * (n + 1) * x))
      Filter.atTop (nhds (Real.pi * (Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 +
        Real.log (2 * Real.sin (Real.pi * x)) / 2 -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * (1 / 2 - x)))) := by
  have hn := nonintegral_of_mem_Ioo hx hx1
  have hn' (m : ℤ) : -x ≠ m := fun h => hn (-m) (by push_cast; linarith)
  let E (s : ℂ) := HurwitzZeta.expZeta (x : UnitAddCircle) s -
    HurwitzZeta.expZeta ((-x : ℝ) : UnitAddCircle) s
  let θ (k : ℕ) : ℝ := 2 * π * (k + 1) * x
  let S (N : ℕ) (s : ℂ) := ∑ k ∈ Finset.range N,
    (2 * I * (Real.sin (θ k) : ℂ)) * (((k : ℂ) + 1) ^ (-s))
  have hlocal : TendstoLocallyUniformlyOn S E atTop {s | 0 < s.re} := by
    have h := (DLMF.Zeta.tendstoLocallyUniformlyOn_sum_exp_div_cpow_expZeta hn).sub
      (DLMF.Zeta.tendstoLocallyUniformlyOn_sum_exp_div_cpow_expZeta hn')
    refine h.congr ?_
    intro N s _
    dsimp only [Pi.sub_apply, S]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_div, cpow_neg, ← div_eq_mul_inv]
    congr 1
    rw [exp_fourier_sub, ofReal_sin]
    congr 2
    dsimp [θ]
    push_cast
    ring
  have hb (k : ℕ) : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hd (N : ℕ) : Differentiable ℂ (S N) := by
    refine Differentiable.fun_sum fun k _ => ?_
    exact (((differentiable_id.neg).const_cpow (Or.inl (hb k))).const_mul _)
  have hD := (hlocal.deriv (Eventually.of_forall fun n => (hd n).differentiableOn)
    (isOpen_lt continuous_const continuous_re)).tendsto_at (show 0 < (1 : ℂ).re by simp)
  have hterm (N : ℕ) :
      deriv (S N) 1 = (-2 * I) * ((∑ k ∈ Finset.range N,
        Real.log (k + 1) / (k + 1) * Real.sin (θ k) : ℝ) : ℂ) := by
    have hderiv (k : ℕ) : HasDerivAt (fun s : ℂ => (2 * I * (Real.sin (θ k) : ℂ)) *
        (((k : ℂ) + 1) ^ (-s)))
        ((-2 * I) * ((Real.log (k + 1) / (k + 1) * Real.sin (θ k) : ℝ) : ℂ)) 1 := by
      have hd := ((hasDerivAt_id (1 : ℂ)).neg.const_cpow (Or.inl (hb k))).const_mul
        (2 * I * (Real.sin (θ k) : ℂ))
      refine hd.congr_deriv ?_
      have he : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      have hpos : 0 ≤ (k : ℝ) + 1 := by positivity
      simp only [Pi.neg_apply, id, cpow_neg, cpow_one, he, ← ofReal_log hpos]
      push_cast
      ring
    rw [(HasDerivAt.fun_sum fun k _ => hderiv k).deriv, ofReal_sum, Finset.mul_sum]
  have hE : HasDerivAt E (I * (π * ((-(Real.log (Real.Gamma x) - Real.log (2 * π) / 2) +
        (Real.log (Real.Gamma (1 - x)) - Real.log (2 * π) / 2)) +
      (1 - 2 * x) * (Real.eulerMascheroniConstant + Real.log (2 * π))) : ℝ)) 1 := by
    let A (s : ℂ) := sin (π * s / 2)
    let J (s : ℂ) := I * (hurwitzFourierNormalization x s -
      hurwitzFourierNormalization (1 - x) s) / A s
    have hA : HasDerivAt A 0 1 := by
      have hphase := ((hasDerivAt_id (1 : ℂ)).const_mul (π : ℂ)).div_const 2
      have h := (Complex.hasDerivAt_sin _).comp 1 hphase
      change HasDerivAt (fun s : ℂ => sin (π * s / 2))
        (cos (π * 1 / 2) * (π * 1 / 2)) 1 at h
      simpa only [A, mul_one, Complex.cos_pi_div_two, zero_mul] using h
    have hA1 : A 1 = 1 := by simp [A, Complex.sin_pi_div_two]
    have hA_ne : A 1 ≠ 0 := by rw [hA1]; exact one_ne_zero
    have hJ := (((hasDerivAt_hurwitzFourierNormalization hx).sub
      (hasDerivAt_hurwitzFourierNormalization (sub_pos.mpr hx1))).const_mul I).div hA
      hA_ne
    have he : J =ᶠ[𝓝 (1 : ℂ)] E := by
      have hnear : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
        (continuous_re.continuousAt.eventually (Ioi_mem_nhds (by simp)))
      have hne : ∀ᶠ s in 𝓝 (1 : ℂ), A s ≠ 0 := hA.continuousAt.eventually_ne
        hA_ne
      filter_upwards [hnear, hne] with s hs hAs
      dsimp only [J]
      rw [hurwitzFourierNormalization_sub hx hx1 hs]
      change I * (A s / I * E s) / A s = E s
      field_simp [I_ne_zero, hAs]
    refine (hJ.congr_deriv ?_).congr_of_eventuallyEq he.symm
    rw [hA1]
    push_cast
    ring
  rw [hE.deriv] at hD
  have hlim := (continuous_im.tendsto _).comp hD
  have hsum := hlim.const_mul (-1 / 2)
  have hreflection := log_Gamma_add_log_Gamma_one_sub hx hx1
  have hπ := Real.pi_pos
  have hsin : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hlog1 : Real.log (2 * π) = Real.log 2 + Real.log π :=
    Real.log_mul (by norm_num) hπ.ne'
  have hlog2 : Real.log (2 * Real.sin (π * x)) = Real.log 2 + Real.log (Real.sin (π * x)) :=
    Real.log_mul (by norm_num) hsin.ne'
  convert hsum using 1
  · funext N
    simp only [Function.comp_apply, hterm, θ, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat, neg_re, neg_im, mul_zero, zero_add]
    ring
  · congr 1
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
    rw [hlog1, hlog2]
    linear_combination (π / 2) * hreflection

end DLMF.Zeta.Real
