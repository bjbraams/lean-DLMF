/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.Functions
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all DLMF.Mathieu.Modified.Equation
import all DLMF.Mathieu.Modified.AsymptoticLeading
import DLMF.Mathieu.Modified.BesselSeries
import DLMF.Mathieu.Modified.Wronskians
import DLMF.Mathieu.Noninteger.Eigenfunctions
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMFMathlib.Analysis.Calculus.Deriv.Parity
import DLMFMathlib.Analysis.Integral.HyperbolicLaplace
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Laplace representation of the outgoing modified Mathieu function

Integration by parts gives the differential equation for the transformed function.
The decaying and growing solutions on `z = x + πi/2` determine the outgoing normalization.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

namespace LaplaceIntegral

/-- A bounded Mathieu solution has a derivative of at most exponential growth. -/
private theorem norm_wave_deriv_le {w w' : ℝ → ℂ} {a q : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hBW : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ B) (hw : Continuous w)
    (hD : ∀ t : ℝ, HasDerivAt w' ((a - 2 * q * Real.cosh (2 * t)) * w t) t)
    (h₀ : w' 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖w' t‖ ≤ (‖a‖ + 2 * ‖q‖) * B * Real.exp (3 * t) := by
  let G (u : ℝ) := (a - 2 * q * (Real.cosh (2 * u) : ℂ)) * w u
  have hC : Continuous G := by unfold G; fun_prop
  have hInt : ∫ u in (0 : ℝ)..t, G u = w' t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hD x) (hC.intervalIntegrable _ _), h₀, sub_zero]
  have hNorm {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) :
      ‖G u‖ ≤ (‖a‖ + 2 * ‖q‖) * B * Real.exp (2 * t) := by
    have hu₂ : 0 ≤ 2 * u := by linarith [hu.1]
    have hCosh : Real.cosh (2 * u) ≤ Real.exp (2 * t) := by
      exact (Real.cosh_le_exp_abs _).trans
        (Real.exp_le_exp.mpr (by rw [abs_of_nonneg hu₂]; linarith [hu.2]))
    have hE : 1 ≤ Real.exp (2 * t) := Real.one_le_exp_iff.mpr (by linarith)
    have hN : ‖a - 2 * q * (Real.cosh (2 * u) : ℂ)‖ ≤
        ‖a‖ + 2 * ‖q‖ * Real.cosh (2 * u) := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hNorm' : ‖a - 2 * q * (Real.cosh (2 * u) : ℂ)‖ ≤ (‖a‖ + 2 * ‖q‖) *
        Real.exp (2 * t) := by
      refine hN.trans ?_
      rw [add_mul]
      gcongr
      exact le_mul_of_one_le_right (norm_nonneg _) hE
    change ‖(a - 2 * q * (Real.cosh (2 * u) : ℂ)) * w u‖ ≤ _
    rw [norm_mul, mul_right_comm _ B]
    exact mul_le_mul hNorm' (hBW u hu.1) (norm_nonneg _) (by positivity)
  rw [← hInt]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := G) (a := 0) (b := t) fun u hu =>
      hNorm (Ioc_subset_Icc_self (by simpa only [uIoc_of_le ht] using hu))
  rw [sub_zero, abs_of_nonneg ht] at hI
  have htE : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  refine hI.trans ((mul_le_mul_of_nonneg_left htE (by positivity)).trans_eq ?_)
  rw [mul_assoc ((‖a‖ + 2 * ‖q‖) * B), ← Real.exp_add]
  rw [show 2 * t + t = 3 * t by ring1]

/-- The boundary expression in integration by parts for the Laplace kernel. -/
private def laplaceKernelWronskian (s : ℂ) (w w' : ℝ → ℂ) (t : ℝ) : ℂ :=
  exp (-s * Real.cosh t) * w' t - (-s * (Real.sinh t : ℂ) * exp (-s * Real.cosh t)) * w t

/-- The derivative of the kernel Wronskian is a linear combination of moment integrands. -/
private theorem hasDerivAt_laplaceKernelWronskian {w w' : ℝ → ℂ} {a q : ℂ}
    (hW : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hD : ∀ t : ℝ, HasDerivAt w' ((a - 2 * q * Real.cosh (2 * t)) * w t) t)
    (s : ℂ) (t : ℝ) :
    let m (j : ℕ) := (Real.cosh t : ℂ) ^ j * exp (-s * Real.cosh t) * w t
    HasDerivAt (laplaceKernelWronskian s w w')
      ((a + 2 * q + s ^ 2) * m 0 + s * m 1 - (4 * q + s ^ 2) * m 2) t := by
  let k (t : ℝ) := exp (-s * Real.cosh t)
  let k' (t : ℝ) := -s * (Real.sinh t : ℂ) * k t
  let k'' (t : ℝ) := (s ^ 2 * ((Real.cosh t : ℂ) ^ 2 - 1) - s * Real.cosh t) * k t
  let ww := laplaceKernelWronskian s w w'
  let m (j : ℕ) (t : ℝ) := (Real.cosh t : ℂ) ^ j * k t * w t
  let G (t : ℝ) := (a + 2 * q + s ^ 2) * m 0 t + s * m 1 t - (4 * q + s ^ 2) * m 2 t
  have hCosh (t : ℝ) : HasDerivAt (fun u : ℝ => (Real.cosh u : ℂ)) (Real.sinh t : ℂ) t :=
    (Real.hasDerivAt_cosh t).ofReal_comp
  have hSinh (t : ℝ) : HasDerivAt (fun u : ℝ => (Real.sinh u : ℂ)) (Real.cosh t : ℂ) t :=
    (Real.hasDerivAt_sinh t).ofReal_comp
  have hk (t : ℝ) : HasDerivAt k (k' t) t := by
    have H := ((hCosh t).const_mul (-s)).cexp
    convert H using 1
    dsimp only [k', k]
    ring1
  have hk' (t : ℝ) : HasDerivAt k' (k'' t) t := by
    refine (((hSinh t).const_mul (-s)).mul (hk t)).congr_deriv ?_
    have hS : (Real.sinh t : ℂ) ^ 2 = (Real.cosh t : ℂ) ^ 2 - 1 := by
      exact_mod_cast eq_sub_of_add_eq' (Real.cosh_sq' t).symm
    dsimp only [k'', k']
    rw [show -s * (Real.sinh t : ℂ) * (-s * Real.sinh t * k t) =
        s ^ 2 * (Real.sinh t : ℂ) ^ 2 * k t by ring1, hS]
    ring1
  have hG (t : ℝ) : HasDerivAt ww (G t) t := by
    refine (((hk t).mul (hD t)).sub ((hk' t).mul (hW t))).congr_deriv ?_
    have hc : (Real.cosh (2 * t) : ℂ) = 2 * (Real.cosh t : ℂ) ^ 2 - 1 := by
      have H : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
        rw [Real.cosh_two_mul]
        nlinarith [Real.cosh_sq_sub_sinh_sq t]
      exact_mod_cast H
    dsimp only [G, m, k'']
    rw [hc]
    ring1
  exact hG t

/-- Exponential damping makes the kernel Wronskian vanish at infinity. -/
private theorem tendsto_laplaceKernelWronskian_zero {w w' : ℝ → ℂ} {a q : ℂ}
    (hW : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hD : ∀ t : ℝ, HasDerivAt w' ((a - 2 * q * Real.cosh (2 * t)) * w t) t)
    (h₀ : w' 0 = 0) (hdec : w =O[atTop] (fun t : ℝ => Real.exp (-t / 2)))
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (laplaceKernelWronskian s w w') atTop (𝓝 0) := by
  let k (t : ℝ) := exp (-s * Real.cosh t)
  let k' (t : ℝ) := -s * (Real.sinh t : ℂ) * k t
  let ww := laplaceKernelWronskian s w w'
  have hw : Continuous w := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  obtain ⟨B, hB, hBW⟩ := exists_norm_le_nonneg_of_isBigO_exp_neg_half hw hdec
  let D := (‖a‖ + 2 * ‖q‖) * B
  have hN (t : ℝ) (ht : 0 ≤ t) :
      ‖ww t‖ ≤ 8 * D * (Real.cosh t ^ 3 * Real.exp (-s.re * Real.cosh t)) +
        ‖s‖ * B * (Real.cosh t ^ 1 * Real.exp (-s.re * Real.cosh t)) := by
    have hK : ‖k t‖ = Real.exp (-s.re * Real.cosh t) := by
      simp only [k, Complex.norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have hKP : ‖k' t‖ ≤ ‖s‖ * Real.cosh t * ‖k t‖ := by
      simp only [k', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact Real.abs_sinh_le_cosh t
    have hD₁ : ‖w' t‖ ≤ D * Real.exp (3 * t) := norm_wave_deriv_le hB hBW hw hD h₀ ht
    have hExp : Real.exp (3 * t) ≤ 8 * Real.cosh t ^ 3 := by
      have hh : Real.exp t ≤ 2 * Real.cosh t := by
        rw [Real.cosh_eq]
        nlinarith [Real.exp_pos (-t)]
      convert pow_le_pow_left₀ (Real.exp_pos t).le hh 3 using 1
      · rw [← Real.exp_nat_mul]; norm_num
      · ring1
    change ‖k t * w' t - k' t * w t‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine add_le_add ?_ ?_
    · have hDB : ‖w' t‖ ≤ D * (8 * Real.cosh t ^ 3) :=
        hD₁.trans (mul_le_mul_of_nonneg_left hExp (by unfold D; positivity))
      exact (mul_le_mul_of_nonneg_left hDB (norm_nonneg _)).trans_eq (by rw [hK]; ring1)
    · exact (mul_le_mul hKP (hBW t ht) (norm_nonneg _) (by positivity)).trans_eq (by rw [hK]; ring1)
  change Tendsto ww atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hN t ht)
  simpa only [mul_zero, add_zero] using
    (((Real.tendsto_cosh_pow_mul_exp_neg 3 hs).const_mul (8 * D)).add
      ((Real.tendsto_cosh_pow_mul_exp_neg 1 hs).const_mul (‖s‖ * B)))

/-- Integration by parts transfers the Mathieu equation to the Laplace moments. -/
private theorem moment_equation {w w' : ℝ → ℂ} {a q : ℂ}
    (hW : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hD : ∀ t : ℝ, HasDerivAt w' ((a - 2 * q * Real.cosh (2 * t)) * w t) t)
    (h₀ : w' 0 = 0) (hdec : w =O[atTop] (fun t : ℝ => Real.exp (-t / 2)))
    (hwI : IntegrableOn w (Ioi 0)) {s : ℂ} (hs : 0 < s.re) :
    (s ^ 2 + 4 * q) * hyperbolicLaplaceMoment w 2 s - s * hyperbolicLaplaceMoment w 1 s -
      (a + 2 * q + s ^ 2) * hyperbolicLaplaceMoment w 0 s = 0 := by
  let k (t : ℝ) := exp (-s * Real.cosh t)
  let ww := laplaceKernelWronskian s w w'
  let m (j : ℕ) (t : ℝ) := (Real.cosh t : ℂ) ^ j * k t * w t
  let G (t : ℝ) := (a + 2 * q + s ^ 2) * m 0 t + s * m 1 t - (4 * q + s ^ 2) * m 2 t
  have hzero : ww 0 = 0 := by simp [ww, laplaceKernelWronskian, h₀]
  have hw : Continuous w := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  have hI (j : ℕ) : IntegrableOn (m j) (Ioi 0) :=
    integrableOn_hyperbolicLaplaceIntegrand hw hwI j hs
  have hIG : IntegrableOn G (Ioi 0) :=
    (((hI 0).const_mul _).add ((hI 1).const_mul _)).sub ((hI 2).const_mul _)
  have hG (t : ℝ) : HasDerivAt ww (G t) t := hasDerivAt_laplaceKernelWronskian hW hD s t
  have hTail := tendsto_laplaceKernelWronskian_zero hW hD h₀ hdec hs
  have hZ : (∫ t in Ioi (0 : ℝ), G t) = 0 - ww 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hIG hTail
  rw [hzero, sub_zero, show (fun t => G t) = G by rfl] at hZ
  change (∫ t in Ioi (0 : ℝ), (a + 2 * q + s ^ 2) * m 0 t + s * m 1 t -
    (4 * q + s ^ 2) * m 2 t) = 0 at hZ
  have hP := (hI 0).const_mul (a + 2 * q + s ^ 2)
  have hQ := (hI 1).const_mul s
  have hR := (hI 2).const_mul (4 * q + s ^ 2)
  have h₁ := integral_sub (hP.add hQ) hR
  simp only [Pi.add_apply] at h₁
  rw [h₁, integral_add hP hQ] at hZ
  simp only [integral_const_mul] at hZ
  change (a + 2 * q + s ^ 2) * hyperbolicLaplaceMoment w 0 s + s * hyperbolicLaplaceMoment w 1 s -
    (4 * q + s ^ 2) * hyperbolicLaplaceMoment w 2 s = 0 at hZ
  linear_combination -hZ

/-- The open upper right half strip fixes the outgoing Laplace branch. -/
private def strip : Set ℂ := {z | 0 < z.re} ∩ ({z | 0 < z.im} ∩ {z | z.im < π})

/-- The upper right half strip is open. -/
private theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter <|
    (isOpen_lt continuous_const Complex.continuous_im).inter <|
      isOpen_lt Complex.continuous_im continuous_const

/-- The upper right half strip is convex and therefore preconnected. -/
private theorem isPreconnected_strip : IsPreconnected strip :=
  ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
    (convex_halfSpace_im_lt π))).isPreconnected

/-- The exponent has positive Laplace parameter throughout the half strip. -/
private theorem laplace_argument_pos {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ strip) :
    0 < (-(2 * I * h) * Complex.cosh z).re := by
  have hc : (Complex.cosh z).im = Real.sin z.im * Real.sinh z.re := by
    rw [← Complex.cos_mul_I, Complex.cos_eq]
    simp only [mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_sub, add_zero,
      ← Complex.ofReal_sinh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← ofReal_cosh,
      sub_im, ofReal_im, ofReal_re, zero_mul, sub_zero, Real.sin_neg, neg_mul, neg_neg]
  simp only [mul_re, neg_re, mul_im, re_ofNat, im_ofNat, I_re, I_im, ofReal_re, ofReal_im,
    mul_zero, zero_mul, zero_sub, add_zero, zero_add, hc, neg_mul, sub_zero, neg_neg,
    mul_one]
  exact mul_pos (mul_pos two_pos hh)
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2) (Real.sinh_pos_iff.mpr hz.1))

/-- The Laplace transform of a modified Mathieu solution in the upper right half strip. -/
private def laplaceSolution (h : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  hyperbolicLaplaceMoment (fun t : ℝ => u t) 0 (-(2 * I * h) * Complex.cosh z)

/-- The first derivative of the Laplace-transformed solution. -/
private def laplaceSolutionDerivative (h : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(-(2 * I * h) * Complex.sinh z) *
    hyperbolicLaplaceMoment (fun t : ℝ => u t) 1 (-(2 * I * h) * Complex.cosh z)

/-- Differentiation of the Laplace transform in the upper right half strip. -/
private theorem hasDerivAt_laplaceSolution {h : ℝ} (hh : 0 < h) {u : ℂ → ℂ}
    (hc : Continuous (fun t : ℝ => u t)) (huI : IntegrableOn (fun t : ℝ => u t) (Ioi 0))
    {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (laplaceSolution h u) (laplaceSolutionDerivative h u z) z := by
  have hS := (Complex.hasDerivAt_cosh z).const_mul (-(2 * I * h))
  have hd := hasDerivAt_hyperbolicLaplaceMoment hc huI 0 (laplace_argument_pos hh hz)
  refine (hd.comp z hS).congr_deriv ?_
  dsimp only [laplaceSolutionDerivative, Function.comp_apply, zero_add]
  ring1

/-- Integration by parts gives the modified Mathieu equation for the Laplace transform. -/
private theorem hasDerivAt_laplaceSolutionDerivative {ν h : ℝ} (hh : 0 < h) {u : ℂ → ℂ}
    (hu : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) u)
    (hu₀ : deriv u 0 = 0) (huI : IntegrableOn (fun t : ℝ => u t) (Ioi 0))
    {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (laplaceSolutionDerivative h u)
      ((mathieuLambda ν ((h : ℂ) ^ 2) - 2 * (h : ℂ) ^ 2 * Complex.cosh (2 * z)) *
        laplaceSolution h u z) z := by
  let a := mathieuLambda ν ((h : ℂ) ^ 2)
  let q := (h : ℂ) ^ 2
  let w (t : ℝ) := u t
  let w' (t : ℝ) := deriv u t
  let s (z : ℂ) := -(2 * I * h) * Complex.cosh z
  let s' (z : ℂ) := -(2 * I * h) * Complex.sinh z
  let f (z : ℂ) := hyperbolicLaplaceMoment w 0 (s z)
  let V (z : ℂ) := a - 2 * q * Complex.cosh (2 * z)
  have hc : Continuous w := hu.differentiable.continuous.comp continuous_ofReal
  have hw (t : ℝ) : HasDerivAt w (w' t) t := (hu.differentiable t).hasDerivAt.comp_ofReal
  have hw' (t : ℝ) : HasDerivAt w' ((a - 2 * q * Real.cosh (2 * t)) * w t) t := by
    have H := (hu.hasDerivAt_deriv t).comp_ofReal
    simpa only [a, q, w, w', Complex.ofReal_cosh, ofReal_mul, ofReal_ofNat] using H
  have hS (z : ℂ) : HasDerivAt s (s' z) z :=
    (Complex.hasDerivAt_cosh z).const_mul _
  have hS' (z : ℂ) : HasDerivAt s' (s z) z :=
    (Complex.hasDerivAt_sinh z).const_mul _
  have H := ((hS' z).neg.mul
    ((hasDerivAt_hyperbolicLaplaceMoment hc huI 1 (laplace_argument_pos hh hz)).comp z (hS z)))
  refine H.congr_deriv ?_
  have hM := moment_equation hw hw' hu₀ (hu.isBigO_exp_neg_half hh) huI
    (laplace_argument_pos hh hz)
  have hSq : (s' z) ^ 2 = (s z) ^ 2 + 4 * q := by
    have he := Complex.cosh_sq_sub_sinh_sq z
    dsimp only [s, s', q]
    ring_nf
    rw [I_sq]
    linear_combination 4 * (h : ℂ) ^ 2 * he
  have hV : V z = a + 2 * q + (s z) ^ 2 := by
    dsimp only [V, s, q]
    rw [Complex.cosh_two_mul]
    have he := Complex.cosh_sq_sub_sinh_sq z
    ring_nf
    rw [I_sq]
    linear_combination 2 * (h : ℂ) ^ 2 * he
  calc
    _ = (s' z) ^ 2 * hyperbolicLaplaceMoment w 2 (s z) -
        s z * hyperbolicLaplaceMoment w 1 (s z) := by
      dsimp only [Function.comp_apply, Nat.reduceAdd, Pi.neg_apply, s]
      ring1
    _ = _ := by
      change _ = V z * f z
      rw [hSq, hV]
      exact sub_eq_zero.mp hM

/-- The Laplace transform is a linear combination of the radial solutions. -/
private theorem exists_moment_eq_lincomb {ν h : ℝ} (hh : 0 < h) {u : ℂ → ℂ}
    (hu : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) u)
    (hu₀ : deriv u 0 = 0) (huI : IntegrableOn (fun t : ℝ => u t) (Ioi 0)) :
    ∃ A B : ℂ, ∀ z ∈ strip,
      hyperbolicLaplaceMoment (fun t : ℝ => u t) 0 (-(2 * I * h) * Complex.cosh z) =
        A * modMathieuM 3 ν z h + B * modMathieuM 4 ν z h := by
  let a := mathieuLambda ν ((h : ℂ) ^ 2)
  let q := (h : ℂ) ^ 2
  let f := laplaceSolution h u
  let f' := laplaceSolutionDerivative h u
  have hc : Continuous (fun t : ℝ => u t) := hu.differentiable.continuous.comp continuous_ofReal
  have hf {z : ℂ} (hz : z ∈ strip) : HasDerivAt f (f' z) z :=
    hasDerivAt_laplaceSolution hh hc huI hz
  have hf' {z : ℂ} (hz : z ∈ strip) :
      HasDerivAt f' ((a - 2 * q * Complex.cosh (2 * z)) * f z) z :=
    hasDerivAt_laplaceSolutionDerivative hh hu hu₀ huI hz
  let W (j : ℕ) (z : ℂ) := modMathieuM j ν z h * f' z - f z * deriv (fun z => modMathieuM j ν z h) z
  have hW (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
      ∃ c : ℂ, ∀ z ∈ strip, W j z = c := by
    have hsol := isModMathieuSolution_modMathieuM j hj₁ hj₄ (modMathieuAdmissible_ofReal ν h)
      (ofReal_ne_zero.mpr hh.ne')
    have hD (z : ℂ) (hz : z ∈ strip) : HasDerivAt (W j) 0 z := by
      refine (((hsol.differentiable z).hasDerivAt.mul (hf' hz)).sub
        ((hf hz).mul (hsol.hasDerivAt_deriv z))).congr_deriv ?_
      dsimp only [a, q]
      ring1
    exact isOpen_strip.exists_is_const_of_deriv_eq_zero isPreconnected_strip
      (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z hz).deriv)
  obtain ⟨c₃, hc₃⟩ := hW 3 (by decide) (by decide)
  obtain ⟨c₄, hc₄⟩ := hW 4 (by decide) (by decide)
  let d : ℂ := -2 * (2 * I / π)
  have hd : d ≠ 0 := by
    unfold d
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hp)
  refine ⟨-c₄ / d, c₃ / d, fun z hz => ?_⟩
  have hD := (modMathieuM_wronskian_three (ν := ν) hh z).2.2
  change ODE.wronskian (fun z => modMathieuM 3 ν z h) (fun z => modMathieuM 4 ν z h) z = d at hD
  change f z = _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
  rw [← hc₃ z hz, ← hc₄ z hz, ← hD, ODE.wronskian_def]
  dsimp only [W]
  ring1

open HankelExpansion

/-- The horizontal ray on which the Laplace parameter is positive real. -/
private def ray (x : ℝ) : ℂ := (x : ℂ) + π / 2 * I

/-- The real coordinate on the normalization ray. -/
private theorem re_ray (x : ℝ) : (ray x).re = x := by simp [ray, mul_re]

/-- The imaginary coordinate on the normalization ray. -/
private theorem im_ray (x : ℝ) : (ray x).im = π / 2 := by simp [ray, mul_im]

/-- The exponential radial scale on the normalization ray. -/
private def rayScale (h x : ℝ) : ℝ := h * Real.exp x

/-- The factor canceling the exponential and square-root Hankel amplitudes. -/
private def rayWeight (first : Bool) (h x : ℝ) : ℂ :=
  (Real.sqrt (rayScale h x) : ℂ) * Real.exp (sign first * rayScale h x)

/-- The constant leading Hankel amplitude on the normalization ray. -/
private def rayConstant (first : Bool) (ν : ℝ) : ℂ :=
  (Real.sqrt (2 / π) : ℂ) *
    Complex.exp (-I * ((sign first : ℂ) * (ν * π / 2 + π / 4) + π / 4))

/-- The ray approaches infinity in both Hankel sectors. -/
private theorem tendsto_ray_parameterSector {h : ℝ} (hh : 0 < h) (first : Bool) :
    Tendsto ray atTop (parameterSector first h (π / 4)) := by
  rw [parameterSector, modMathieuAsymptoticFilter_def]
  refine tendsto_inf.mpr ⟨?_, ?_⟩
  · rw [tendsto_comap_iff]
    exact (tendsto_id (α := ℝ)).congr' (Eventually.of_forall fun x => (re_ray x).symm)
  · apply tendsto_principal.mpr
    refine Eventually.of_forall fun x => ?_
    have harg : Complex.arg (h : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hh.le
    change _ ≤ Complex.arg (h : ℂ) + (ray x).im ∧ _ ≤ _
    rw [harg, zero_add, im_ray]
    cases first <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith [Real.pi_pos]

/-- The model Hankel profile is exactly constant after normalization on the ray. -/
private theorem rayWeight_mul_profile {h : ℝ} (hh : 0 < h) (first : Bool) (ν x : ℝ) :
    rayWeight first h x * profile first ν (Complex.log (h : ℂ) + ray x) =
      rayConstant first ν := by
  have hR : 0 < rayScale h x := by unfold rayScale; positivity
  have hE : Complex.exp (Complex.log (h : ℂ) + ray x) = (rayScale h x : ℂ) * I := by
    rw [Complex.exp_add, Complex.exp_log (ofReal_ne_zero.mpr hh.ne'), ray,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    unfold rayScale
    rw [ofReal_mul, ofReal_exp, mul_assoc]
  have hS : Real.sqrt (rayScale h x) = Real.exp ((Real.log h + x) / 2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt hR.le, ← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((Real.log h + x) / 2) = Real.log h + x by ring1, Real.exp_add,
      Real.exp_log hh, rayScale]
  have hLog : Complex.log (h : ℂ) + ray x =
      ((Real.log h + x : ℝ) : ℂ) + π / 2 * I := by
    rw [ray, ← Complex.ofReal_log hh.le, ofReal_add]
    ring1
  unfold rayWeight profile rayConstant
  rw [hE, hLog, hS, ofReal_exp, ofReal_exp, ← Complex.exp_add]
  rw [mul_left_comm _ (Real.sqrt (2 / π) : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring1

/-- The normalized radial solution tends to the model amplitude. -/
private theorem tendsto_rayWeight_mul_modMathieuM (ν : ℝ) {h : ℝ} (hh : 0 < h) (first : Bool) :
    Tendsto (fun x : ℝ => rayWeight first h x * modMathieuM (kind first) ν (ray x) h)
      atTop (𝓝 (rayConstant first ν)) := by
  have hRaw := (modMathieuM_sub_profile_isBigO (modMathieuAdmissible_ofReal ν h)
    (ofReal_ne_zero.mpr hh.ne') (by positivity : 0 < π / 4)
    (by linarith [Real.pi_pos] : π / 4 < 3 * π / 2) first).comp_tendsto
      (tendsto_ray_parameterSector hh first)
  have hProd := (isBigO_refl (rayWeight first h) atTop).mul hRaw
  have hD : (fun x : ℝ => rayWeight first h x * modMathieuM (kind first) ν (ray x) h -
      rayConstant first ν) =O[atTop]
      (fun x : ℝ => rayConstant first ν * (Real.exp (-x) : ℂ)) :=
    hProd.congr (fun x => by
        simp only [Function.comp_apply, mul_sub, rayWeight_mul_profile hh])
      (fun x => by
        simp only [Function.comp_apply, ← mul_assoc, rayWeight_mul_profile hh, re_ray])
  have ht := hD.trans_tendsto
    (by simpa only [ofReal_zero, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.ofReal.const_mul (rayConstant first ν)))
  simpa only [sub_add_cancel, zero_add] using ht.add_const (rayConstant first ν)

/-- The limiting Hankel amplitudes are nonzero. -/
private theorem rayConstant_ne_zero (first : Bool) (ν : ℝ) : rayConstant first ν ≠ 0 := by
  unfold rayConstant
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') (exp_ne_zero _)

/-- The positive real Laplace argument on the normalization ray. -/
private def rayArgument (h x : ℝ) : ℝ := 2 * h * Real.sinh x

/-- The hyperbolic cosine is purely imaginary on the normalization ray. -/
private theorem cosh_ray (x : ℝ) : Complex.cosh (ray x) = (Real.sinh x : ℂ) * I := by
  rw [ray, Complex.cosh_add]
  have hC : Complex.cosh ((π : ℂ) / 2 * I) = 0 := by
    rw [Complex.cosh_mul_I, Complex.cos_pi_div_two]
  have hS : Complex.sinh ((π : ℂ) / 2 * I) = I := by
    rw [Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]
  rw [hC, hS, mul_zero, zero_add, Complex.ofReal_sinh]

/-- The Laplace argument differs from the exponential scale by a decaying term. -/
private theorem rayArgument_eq (h x : ℝ) :
    rayArgument h x = rayScale h x - h * Real.exp (-x) := by
  rw [rayArgument, rayScale, Real.sinh_eq]
  ring1

/-- The relative correction from the exponential scale to the Laplace argument. -/
private theorem rayArgument_eq_mul (h x : ℝ) :
    rayArgument h x = rayScale h x * (1 - Real.exp (-2 * x)) := by
  rw [rayArgument_eq, rayScale, mul_sub, mul_one, mul_assoc, ← Real.exp_add]
  rw [show x + -(2 : ℝ) * x = -x by ring1]

/-- The real Laplace argument on the ray tends to infinity. -/
private theorem tendsto_rayArgument {h : ℝ} (hh : 0 < h) : Tendsto (rayArgument h) atTop atTop := by
  have ht : Tendsto Real.sinh atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop (0 : ℝ)).mono fun x hx =>
      Real.self_le_sinh_iff.mpr hx) tendsto_id
  exact (tendsto_const_mul_atTop_of_pos (mul_pos two_pos hh)).2 ht

/-- The exponential radial scale on the ray tends to infinity. -/
private theorem tendsto_rayScale {h : ℝ} (hh : 0 < h) : Tendsto (rayScale h) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos hh).2 Real.tendsto_exp_atTop

/-- The Gaussian Laplace limit in the outgoing Hankel normalization. -/
private theorem rayWeight_outgoing_moment_limit {h : ℝ} (hh : 0 < h) {w : ℝ → ℂ}
    (hw : Continuous w) {B : ℝ} (hBW : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ B) :
    Tendsto (fun x : ℝ => rayWeight true h x * hyperbolicLaplaceMoment w 0 (rayArgument h x)) atTop
      (𝓝 ((Real.sqrt (π * 2) / 2 : ℝ) * w 0)) := by
  have hL := (tendsto_sqrt_mul_exp_mul_integral_exp_neg_cosh hw hBW).comp (tendsto_rayArgument hh)
  have h₁ : Tendsto (fun x : ℝ => Real.exp (rayScale h x - rayArgument h x)) atTop (𝓝 1) := by
    have H := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul h).rexp
    refine (by simpa only [mul_zero, Real.exp_zero] using H :
      Tendsto (fun x : ℝ => Real.exp (h * Real.exp (-x))) atTop (𝓝 1)).congr ?_
    intro x
    rw [rayArgument_eq, sub_sub_cancel]
  have h₂ : Tendsto (fun x : ℝ => Real.sqrt ((1 - Real.exp (-2 * x))⁻¹)) atTop (𝓝 1) := by
    have hExp : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
      exact h.congr (fun t => by simp only [Function.comp_apply, id_eq, neg_mul])
    simpa only [sub_zero, inv_one, Real.sqrt_one] using ((hExp.const_sub 1).inv₀ (by simp)).sqrt
  have hN := ((h₁.mul h₂).ofReal.mul hL)
  rw [one_mul, ofReal_one, one_mul] at hN
  refine hN.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hp : 0 < 1 - Real.exp (-2 * x) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith))
  have hsqrt : Real.sqrt ((1 - Real.exp (-2 * x))⁻¹) * Real.sqrt (rayArgument h x) =
      Real.sqrt (rayScale h x) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hp.le)]
    congr 1
    rw [rayArgument_eq_mul, ← mul_left_comm (rayScale h x), inv_mul_cancel₀ hp.ne',
      mul_one]
  have he : Real.exp (rayScale h x - rayArgument h x) * Real.exp (rayArgument h x) =
      Real.exp (rayScale h x) := by rw [← Real.exp_add, sub_add_cancel]
  simp only [Function.comp_apply, hyperbolicLaplaceMoment, pow_zero, one_mul, ofReal_mul,
    ← ofReal_exp, rayWeight, HankelExpansion.sign, ite_true]
  have hA := congrArg (fun y : ℝ => (y : ℂ)) hsqrt
  have hE := congrArg (fun y : ℝ => (y : ℂ)) he
  simp only [ofReal_mul] at hA hE
  rw [show ((Real.exp (rayScale h x - rayArgument h x) : ℝ) : ℂ) *
      (Real.sqrt ((1 - Real.exp (-2 * x))⁻¹) : ℂ) *
      ((Real.sqrt (rayArgument h x) : ℂ) * (Real.exp (rayArgument h x) : ℂ) *
        ∫ t in Ioi (0 : ℝ), exp (-(rayArgument h x : ℂ) * Real.cosh t) * w t) =
      (((Real.sqrt ((1 - Real.exp (-2 * x))⁻¹) : ℂ) * Real.sqrt (rayArgument h x)) *
        ((Real.exp (rayScale h x - rayArgument h x) : ℂ) * Real.exp (rayArgument h x))) *
        (∫ t in Ioi (0 : ℝ), exp (-(rayArgument h x : ℂ) * Real.cosh t) * w t) by ring1,
    hA, hE]

/-- The positive horizontal ray belongs to the upper right half strip. -/
private theorem ray_mem_strip {x : ℝ} (hx : 0 < x) : ray x ∈ strip := by
  change 0 < (ray x).re ∧ 0 < (ray x).im ∧ (ray x).im < π
  rw [re_ray, im_ray]
  exact ⟨hx, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- The complex Laplace parameter reduces to the real argument on the ray. -/
private theorem laplace_argument_ray (h x : ℝ) :
    -(2 * I * h) * Complex.cosh (ray x) = (rayArgument h x : ℂ) := by
  rw [cosh_ray, rayArgument]
  push_cast
  ring_nf
  rw [I_sq]
  ring1

/-- The incoming weight is smaller than the outgoing weight by an exponential. -/
private theorem rayWeight_incoming_eq (h x : ℝ) :
    rayWeight false h x = (Real.exp (-(2 * rayScale h x)) : ℂ) * rayWeight true h x := by
  simp only [rayWeight, HankelExpansion.sign, ite_true, Bool.false_eq_true, ite_false,
    neg_one_mul, one_mul, ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring1

/-- The outgoing amplitude gives the phase and scale in the Laplace formula. -/
private theorem rayConstant_outgoing_mul {ν : ℝ} (c : ℂ) :
    (π * I / 2 * Complex.exp (I * ν * π / 2) * c) * rayConstant true ν =
      (Real.sqrt (π * 2) / 2 : ℝ) * c := by
  have hSQ : Real.sqrt (π * 2) = π * Real.sqrt (2 / π) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  have hZ : Complex.exp (I * ν * π / 2) *
      Complex.exp (-I * ((ν : ℂ) * π / 2 + π / 4 + π / 4)) = -I := by
    rw [← Complex.exp_add]
    have h : I * ν * π / 2 + -I * ((ν : ℂ) * π / 2 + π / 4 + π / 4) = -(π / 2 * I) := by
      ring1
    rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  simp only [rayConstant, HankelExpansion.sign, ite_true, ofReal_one, one_mul, hSQ]
  push_cast
  rw [show π * I / 2 * exp (I * ν * π / 2) * c *
      (↑√(2 / π) * exp (-I * (↑ν * π / 2 + π / 4 + π / 4))) =
      π / 2 * ↑√(2 / π) * c * I *
        (exp (I * ν * π / 2) * exp (-I * (↑ν * π / 2 + π / 4 + π / 4))) by ring1, hZ]
  ring_nf
  rw [I_sq]
  ring1

/-- A finite outgoing normalized limit has zero incoming normalized limit. -/
private theorem tendsto_rayWeight_incoming_mul_zero {h : ℝ} (hh : 0 < h) {f : ℝ → ℂ} {L : ℂ}
    (hf : Tendsto (fun x => rayWeight true h x * f x) atTop (𝓝 L)) :
    Tendsto (fun x => rayWeight false h x * f x) atTop (𝓝 0) := by
  have hE : Tendsto (fun x : ℝ => (Real.exp (-(2 * rayScale h x)) : ℂ)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos two_pos).2 (tendsto_rayScale hh))
    exact H.ofReal
  refine (show Tendsto _ _ (𝓝 (0 : ℂ)) by simpa only [zero_mul] using hE.mul hf).congr ?_
  intro x
  rw [rayWeight_incoming_eq, mul_assoc]

/-- The normalized Laplace transform selects the outgoing solution. -/
private theorem restricted_laplaceRepresentation {ν h : ℝ} (hh : 0 < h) {u : ℂ → ℂ}
    (hu : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) u)
    (hu₀ : deriv u 0 = 0) (huI : IntegrableOn (fun t : ℝ => u t) (Ioi 0))
    {z : ℂ} (hz : z ∈ strip) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) * u t) =
      π * I / 2 * Complex.exp (I * ν * π / 2) * u 0 * modMathieuM 3 ν z h := by
  obtain ⟨A, B, hM⟩ := exists_moment_eq_lincomb hh hu hu₀ huI
  let w (t : ℝ) := u t
  have hw : Continuous w := hu.differentiable.continuous.comp continuous_ofReal
  obtain ⟨b, _, hBW⟩ := exists_norm_le_nonneg_of_isBigO_exp_neg_half hw (hu.isBigO_exp_neg_half hh)
  have hOut := rayWeight_outgoing_moment_limit hh hw hBW
  have hIn := tendsto_rayWeight_incoming_mul_zero hh hOut
  have h3 : Tendsto (fun x : ℝ => rayWeight true h x * modMathieuM 3 ν (ray x) h)
      atTop (𝓝 (rayConstant true ν)) := by
    simpa only [HankelExpansion.kind, ite_true] using tendsto_rayWeight_mul_modMathieuM ν hh true
  have h4 : Tendsto (fun x : ℝ => rayWeight false h x * modMathieuM 4 ν (ray x) h)
      atTop (𝓝 (rayConstant false ν)) := by
    simpa only [HankelExpansion.kind, Bool.false_eq_true, ite_false] using
      tendsto_rayWeight_mul_modMathieuM ν hh false
  have h3In := tendsto_rayWeight_incoming_mul_zero hh h3
  have hRay (x : ℝ) (hx : 0 < x) :
      hyperbolicLaplaceMoment w 0 (rayArgument h x) =
        A * modMathieuM 3 ν (ray x) h + B * modMathieuM 4 ν (ray x) h := by
    have H := hM (ray x) (ray_mem_strip hx)
    rwa [laplace_argument_ray] at H
  have hSum := (h3In.const_mul A).add (h4.const_mul B)
  rw [mul_zero, zero_add] at hSum
  have hIn' : Tendsto
      (fun x : ℝ => rayWeight false h x * hyperbolicLaplaceMoment w 0 (rayArgument h x))
      atTop (𝓝 (B * rayConstant false ν)) := by
    refine hSum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hRay x hx]
    ring1
  have hB : B = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique hIn' hIn)).resolve_right (rayConstant_ne_zero false ν)
  have hOut' : Tendsto
      (fun x : ℝ => rayWeight true h x * hyperbolicLaplaceMoment w 0 (rayArgument h x)) atTop
      (𝓝 (A * rayConstant true ν)) := by
    refine (h3.const_mul A).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hRay x hx, hB, zero_mul, add_zero, mul_left_comm]
  have hA : A = π * I / 2 * Complex.exp (I * ν * π / 2) * u 0 := by
    apply mul_right_cancel₀ (rayConstant_ne_zero true ν)
    rw [rayConstant_outgoing_mul]
    exact tendsto_nhds_unique hOut' hOut
  have H := hM z hz
  rw [hA, hB, zero_mul, add_zero] at H
  simpa only [hyperbolicLaplaceMoment, pow_zero, one_mul, neg_mul, neg_neg] using H

end LaplaceIntegral

/-- The oscillatory kernel has norm at most one on the real integration axis in
the closed upper half strip. -/
private lemma norm_exp_cosh_le_one {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : 0 ≤ z.re)
    (hz₁ : 0 ≤ z.im) (hz₂ : z.im ≤ π) (t : ℝ) :
    ‖Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have him : 0 ≤ (Complex.cosh z).im := by
    have he : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
      rw [← Complex.cos_mul_I, Complex.cos_eq]
      simp [mul_re, mul_im, ← ofReal_sin, ← ofReal_sinh, mul_comm]
    rw [he]
    exact mul_nonneg (Real.sinh_nonneg_iff.mpr hz) (Real.sin_nonneg_of_nonneg_of_le_pi hz₁ hz₂)
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, I_re, I_im, ofReal_re, ofReal_im,
    mul_zero, zero_sub, zero_add, add_zero, mul_one]
  have hp := mul_nonneg (mul_nonneg hh him) (Real.cosh_pos t).le
  nlinarith

/-- Taking the even part of a noninteger Floquet solution gives a solution of the modified
Mathieu equation after the imaginary change of variable. -/
private lemma isModMathieuSolution_modMathieuCe_of_not_int {ν h : ℝ}
    (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) :
    IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2)
      (fun z => modMathieuCe ν z ((h : ℂ) ^ 2)) := by
  have hcν := intCast_ne_ofReal_of_not_int hν
  have hN : ¬ ∃ n : ℕ, (n : ℂ) = (ν : ℂ) := by
    rintro ⟨n, hn⟩
    exact hcν (n : ℤ) (by exact_mod_cast hn)
  have hF := isFloquetSolution_mathieuMe hcν (mathieuNormalSegment_ofReal hν h)
  let u (z : ℂ) := mathieuMe ν (I * z) ((h : ℂ) ^ 2)
  let v (z : ℂ) := mathieuMe ν (-(I * z)) ((h : ℂ) ^ 2)
  have hU : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) u :=
    hF.1.1.isModMathieuSolution_comp (c := I) I_sq
  have hV : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) v :=
    hF.2.1.isModMathieuSolution_comp (c := I) I_sq
  have heq : (fun z => modMathieuCe ν z ((h : ℂ) ^ 2)) = fun z => (u + v) z / 2 := by
    funext z
    simp only [modMathieuCe, hN, dite_false, mathieuCeNu, Pi.add_apply, u, v]
  rw [heq]
  refine ⟨(hU.differentiable.add hV.differentiable).div_const 2, fun z => ?_⟩
  have hd : deriv (fun z => (u + v) z / 2) = fun z => (deriv u + deriv v) z / 2 := by
    funext z
    exact (((hU.differentiable z).hasDerivAt.add
      (hV.differentiable z).hasDerivAt).div_const 2).deriv
  rw [hd]
  apply (((hU.hasDerivAt_deriv z).add (hV.hasDerivAt_deriv z)).div_const 2).congr_deriv
  simp only [Pi.add_apply]
  ring

/-- For nonnegative integer or noninteger real order, the even modified Mathieu
function solves the equation at its characteristic value. -/
theorem isModMathieuSolution_modMathieuCe_of_real_order {ν h : ℝ}
    (hν : ∀ k : ℕ, ν ≠ -(k + 1 : ℝ)) :
    IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2)
      (fun z => modMathieuCe ν z ((h : ℂ) ^ 2)) := by
  by_cases hInt : ∃ k : ℤ, (k : ℝ) = ν
  · obtain ⟨k, rfl⟩ := hInt
    have hk : 0 ≤ k := by
      by_contra! hneg
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
      exact hν n (by rw [hn]; push_cast; ring1)
    lift k to ℕ using hk
    simp only [Int.cast_natCast]
    have hEq : mathieuLambda ((k : ℝ) : ℂ) (↑(h ^ 2 : ℝ)) =
        (mathieuA k (h ^ 2) : ℂ) := by
      simpa only [Int.cast_natCast, ofReal_natCast,
        ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]
        using mathieuLambda_intCast_eq (k : ℤ) (h ^ 2)
    rw [← ofReal_pow, hEq]
    exact isModMathieuSolution_modMathieuCe k (h ^ 2)
  · exact isModMathieuSolution_modMathieuCe_of_not_int fun k hk => hInt ⟨k, hk⟩

/-- A modified Mathieu solution at a real characteristic order is integrable on
the positive real axis, by its exponential decay. -/
theorem IsModMathieuSolution.integrableOn_Ioi_ofReal {ν h : ℝ} {w : ℂ → ℂ}
    (hw : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) w)
    (hh : 0 < h) : IntegrableOn (fun t : ℝ => w t) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => w t) := hw.differentiable.continuous.comp continuous_ofReal
  refine IntegrableOn.mono_set (t := Ici 0) ?_ Ioi_subset_Ici_self
  refine LocallyIntegrableOn.integrableOn_of_isBigO_atTop
    ((hc.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ici 0))
    (hw.isBigO_exp_neg_half hh) ⟨Ioi 0, Ioi_mem_atTop 0, ?_⟩
  simpa only [show ∀ t : ℝ, (-1 / 2) * t = -t / 2 from fun t => by ring1] using
    integrableOn_exp_mul_Ioi (show (-1 / 2 : ℝ) < 0 by norm_num) 0

/-- The modified Mathieu cosine solution is even in its argument. -/
private theorem modMathieuCe_neg (ν q z : ℂ) :
    modMathieuCe ν (-z) q = modMathieuCe ν z q := by
  have h : I * -z = -(I * z) := by ring1
  by_cases hn : ∃ n : ℕ, (n : ℂ) = ν
  · simp only [modMathieuCe, hn, dite_true, h, mathieuCe_neg]
  · simp only [modMathieuCe, hn, dite_false, h, mathieuCeNu, neg_neg, add_comm]

/-- Laplace integral for the even modified Mathieu function on
`Re z > 0`, `0 < Im z < π` (DLMF 28.28.11 with the outgoing branch fixed). -/
theorem integral_exp_cosh_modMathieuCe_of_im_mem_Ioo {ν : ℝ}
    (hν : ∀ k : ℕ, ν ≠ -(k + 1 : ℝ)) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : 0 < z.re) (him : z.im ∈ Ioo (0 : ℝ) π) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        modMathieuCe ν t ((h : ℂ) ^ 2) =
      π * I / 2 * Complex.exp (I * ν * π / 2) * modMathieuCe ν 0 ((h : ℂ) ^ 2) *
        modMathieuM 3 ν z h := by
  have hM := isModMathieuSolution_modMathieuCe_of_real_order (h := h) hν
  have h₀ : deriv (fun z => modMathieuCe ν z ((h : ℂ) ^ 2)) 0 = 0 :=
    deriv_zero_of_eventually_even (Eventually.of_forall (modMathieuCe_neg _ _))
  exact LaplaceIntegral.restricted_laplaceRepresentation hh hM h₀ (hM.integrableOn_Ioi_ofReal hh)
    ⟨hz, him.1, him.2⟩

end DLMF.Mathieu
