/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.CylinderMagnitude
import DLMF.Bessel.Elementary
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DLMFMathlib.Analysis.SpecialFunctions.ExponentialSeries
import DLMF.OrthogonalPolynomials.LegendreSeries
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Legendre.Integer
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.NormPow
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation

/-!
# Outgoing Dirichlet scattering by a unit sphere

Temme, *Special Functions* (1996), §10.3.2, (10.10)–(10.12), pp. 270–271. The plane wave
`e^{ikz}` scattered by the unit sphere with Dirichlet condition gives the outgoing field
`u_s(r, μ) = -∑ₙ (2n+1) iⁿ (jₙ(k) / hₙ⁽¹⁾(k)) hₙ⁽¹⁾(kr) Pₙ(μ)`, `μ = cos θ`, with the entire
spherical Bessel function `jₙ` and the outgoing spherical Hankel function `hₙ⁽¹⁾` on positive
radii.

## Main definitions

* `sphereScatteringTerm`: the `n`th partial wave.
* `sphereScatteredField`: the scattered field `u_s`.

## Main results

* `sphericalH1_ne_zero`, `summable_sphereScatteringTerm`: the denominators do not vanish and the
  series converges for `r ≥ 1`.
* `sphereScatteredField_boundary`: `u_s(1, μ) = -e^{ikμ}`, cancelling the incident wave.
* `helmholtz_sphereScatteredField`, `tendstoLocallyUniformlyOn_sphereScattering_derivatives`: the
  field solves the Helmholtz equation outside the sphere, with termwise differentiation.
* `sphereScatteredField_radiation`: the outgoing Sommerfeld radiation condition.

-/

public noncomputable section
open Complex Filter Set Laplacian
open DLMF.Bessel DLMF.OrthogonalPolynomials
open scoped Topology Asymptotics Real
namespace DLMF.WaveEquation

/-- The `n`th outgoing spherical partial wave, with cosine of polar angle as argument,
Temme (10.10)–(10.12). -/
@[expose]
def sphereScatteringTerm (k r μ : ℝ) (n : ℕ) : ℂ :=
  -(2 * n + 1 : ℂ) * I ^ n *
    DLMF.Bessel.sphericalJ n k / DLMF.Bessel.sphericalH1 n k *
      DLMF.Bessel.sphericalH1 n (k * r) * DLMF.OrthogonalPolynomials.legendrePolynomialP n μ

/-- The outgoing sphere field as a sum of partial waves,
Temme (10.10)–(10.12). -/
@[expose]
def sphereScatteredField (k r μ : ℝ) : ℂ := ∑' n : ℕ, sphereScatteringTerm k r μ n

/-- The exact partial-wave normalization, Temme (10.10)–(10.12). -/
theorem sphereScatteringTerm_def (k r μ : ℝ) (n : ℕ) :
    sphereScatteringTerm k r μ n = -(2 * n + 1 : ℂ) * I ^ n *
      DLMF.Bessel.sphericalJ n k / DLMF.Bessel.sphericalH1 n k *
        DLMF.Bessel.sphericalH1 n (k * r) *
          DLMF.OrthogonalPolynomials.legendrePolynomialP n μ := rfl

/-- The defining partial-wave series, Temme (10.10)–(10.12). -/
theorem sphereScatteredField_def (k r μ : ℝ) :
    sphereScatteredField k r μ = ∑' n : ℕ, sphereScatteringTerm k r μ n := rfl

/-- The outgoing denominators are nonzero for positive frequency,
Temme §10.3.2. -/
theorem sphericalH1_ne_zero {k : ℝ} (hk : 0 < k) (n : ℕ) :
    DLMF.Bessel.sphericalH1 n k ≠ 0 := by
  let ν : ℝ := n + 1 / 2
  have hν : (ν : ℂ) = n + 1 / 2 := by simp [ν]
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (k : ℂ) ∈ slitPlane := Or.inl hk
  rw [DLMF.Bessel.sphericalH1_def, ← hν]
  apply mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hπ (mul_ne_zero two_ne_zero hkC))))
  rw [DLMF.Bessel.hankelH1_def]
  intro h
  have hJ := DLMF.Bessel.besselJ_ofReal_eq_re ν k hk
  have hY := DLMF.Bessel.besselY_ofReal_eq_re ν k hk
  rw [hJ, hY] at h
  have hJ0 := congrArg Complex.re h
  have hY0 := congrArg Complex.im h
  simp only [add_re, add_im, I_re, I_im, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero, zero_re, zero_im] at hJ0 hY0
  have hw := DLMF.Bessel.wronskian_besselJ_besselY (ν : ℂ) hz
  rw [hJ, hY, hJ0, hY0, ofReal_zero, zero_mul, mul_zero, sub_self] at hw
  exact (div_ne_zero two_ne_zero (mul_ne_zero hπ hkC)) hw.symm

/-- Square-root representation of the norm of the outgoing spherical Hankel function. -/
private theorem norm_sphericalH1_eq_sqrt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖sphericalH1 n (x : ℂ)‖ = Real.sqrt (Real.pi / (2 * x)) *
      Real.sqrt ((besselJ (((n : ℝ) + 1 / 2 : ℝ) : ℂ) x ^ 2 +
        besselY (((n : ℝ) + 1 / 2 : ℝ) : ℂ) x ^ 2).re) := by
  let ν : ℝ := n + 1 / 2
  change ‖sphericalH1 n (x : ℂ)‖ = Real.sqrt (Real.pi / (2 * x)) *
    Real.sqrt ((besselJ ν x ^ 2 + besselY ν x ^ 2).re)
  have hν : (ν : ℂ) = n + 1 / 2 := by simp [ν]
  have hc : (Real.pi : ℂ) / (2 * (x : ℂ)) = ((Real.pi / (2 * x) : ℝ) : ℂ) := by push_cast; rfl
  have hJ := besselJ_ofReal_eq_re ν x hx
  have hY := besselY_ofReal_eq_re ν x hx
  rw [sphericalH1_def, ← hν, hc, norm_mul,
    norm_cpow_eq_rpow_re_of_pos (by positivity), hankelH1_def]
  have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow, Complex.norm_def, hJ, hY]
  congr 2
  simp [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, pow_two]

/-- The outgoing Hankel norm decreases on the positive ray. -/
private theorem antitone_norm_sphericalH1 (n : ℕ) :
    AntitoneOn (fun x : ℝ => ‖sphericalH1 n x‖) (Ioi 0) := by
  let ν : ℝ := n + 1 / 2
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change ‖sphericalH1 n (y : ℂ)‖ ≤ ‖sphericalH1 n (x : ℂ)‖
  rw [norm_sphericalH1_eq_sqrt n hx, norm_sphericalH1_eq_sqrt n hy]
  refine mul_le_mul (_root_.Real.sqrt_le_sqrt ?_) (_root_.Real.sqrt_le_sqrt ?_)
    (_root_.Real.sqrt_nonneg _) (_root_.Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hxy (by norm_num))
  · change (besselJ ν y ^ 2 + besselY ν y ^ 2).re ≤ (besselJ ν x ^ 2 + besselY ν x ^ 2).re
    exact (DLMF.Bessel.Real.strictAntiOn_besselJ_sq_add_besselY_sq ν).antitoneOn hx hy hxy

/-- The outgoing Hankel norm multiplied by the argument decreases on the positive ray. -/
private theorem antitone_scaled_norm_sphericalH1 (n : ℕ) :
    AntitoneOn (fun x : ℝ => x * ‖sphericalH1 n x‖) (Ioi 0) := by
  let ν : ℝ := n + 1 / 2
  have hform (x : ℝ) (hx : 0 < x) :
      (x * ‖sphericalH1 n (x : ℂ)‖) ^ 2 = (Real.pi / 2) *
        (x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re) := by
    have hh := norm_sphericalH1_eq_sqrt n hx
    change ‖sphericalH1 n (x : ℂ)‖ = Real.sqrt (Real.pi / (2 * x)) *
      Real.sqrt ((besselJ ν x ^ 2 + besselY ν x ^ 2).re) at hh
    rw [hh, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ?_]
    · field_simp [hx.ne']
    · rw [besselJ_ofReal_eq_re ν x hx, besselY_ofReal_eq_re ν x hx]
      simp only [← ofReal_pow, ← ofReal_add, ofReal_re]
      positivity
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change y * ‖sphericalH1 n (y : ℂ)‖ ≤ x * ‖sphericalH1 n (x : ℂ)‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [hform x hx, hform y hy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hn : n = 0
  · have hν : |ν| = 1 / 2 := by simp [ν, hn]
    rw [DLMF.Bessel.Real.mul_besselJ_sq_add_besselY_sq_of_abs_eq_half hν hy,
      DLMF.Bessel.Real.mul_besselJ_sq_add_besselY_sq_of_abs_eq_half hν hx]
  · have hν : 1 / 2 < |ν| := by
      rw [abs_of_nonneg (by dsimp only [ν]; positivity)]
      dsimp only [ν]
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      linarith
    exact (DLMF.Bessel.Real.strictAntiOn_mul_besselJ_sq_add_besselY_sq hν).antitoneOn hx hy hxy

/-- The outgoing Hankel norm increases with the order at a fixed positive argument. -/
private theorem norm_sphericalH1_mono_order {x : ℝ} (hx : 0 < x) :
    Monotone (fun n : ℕ => ‖sphericalH1 n x‖) := by
  intro m n hmn
  change ‖sphericalH1 m x‖ ≤ ‖sphericalH1 n x‖
  rw [norm_sphericalH1_eq_sqrt m hx, norm_sphericalH1_eq_sqrt n hx]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral _ hx,
    mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral _ hx]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply MeasureTheory.setIntegral_mono_on
    (integrableOn_and_integral_nicholson_rescaled (m + 1 / 2) hx).1
    (integrableOn_and_integral_nicholson_rescaled (n + 1 / 2) hx).1 measurableSet_Ioi
  intro u hu
  have hu₀ : 0 < u := hu
  obtain ⟨r, hr, hR⟩ := besselK_ofReal_pos 0 (mul_pos two_pos hu₀)
  rw [ofReal_zero] at hR
  rw [hR, ofReal_re]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply div_le_div_of_nonneg_right _ (Real.cosh_pos _).le
  apply Real.cosh_le_cosh.mpr
  have hu' : 0 ≤ Real.arsinh (u / x) := (Real.arsinh_pos_iff.mpr (div_pos hu₀ hx)).le
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  gcongr

/-- Derivative of the outgoing spherical Hankel function in the right half-plane. -/
private theorem hasDerivAt_sphericalH1_pos_re (n : ℕ) {z : ℂ} (hzRe : 0 < z.re) :
    HasDerivAt (sphericalH1 n) (n / z * sphericalH1 n z - sphericalH1 (n + 1) z) z := by
  let ν : ℂ := n + 1 / 2
  let p := fun w : ℂ => (Real.pi : ℂ) / (2 * w)
  let F := fun w : ℂ => p w ^ (1 / 2 : ℂ)
  have hslit : z ∈ slitPlane := Or.inl hzRe
  have hz : z ≠ 0 := slitPlane_ne_zero hslit
  have hp : p z ∈ slitPlane := by
    left
    have he : p z = ((Real.pi / 2 : ℝ) : ℂ) * z⁻¹ := by
      simp only [p, div_eq_mul_inv, mul_inv, ofReal_mul, ofReal_inv, ofReal_ofNat, mul_assoc]
    rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
    exact mul_pos (by positivity) (div_pos hzRe (normSq_pos.mpr hz))
  have hp' : HasDerivAt p (-(p z) / z) z := by
    have h := (((hasDerivAt_id z).const_mul 2).inv (mul_ne_zero two_ne_zero hz)).const_mul
      (Real.pi : ℂ)
    convert h using 1
    · funext w
      simp only [p, id_eq, div_eq_mul_inv, Pi.inv_apply]
    · simp only [p, id_eq]
      field_simp [hz]
  have hF : HasDerivAt F (-(1 / (2 * z)) * F z) z := by
    apply ((hp'.cpow_const (c := (1 / 2 : ℂ)) hp)).congr_deriv
    rw [cpow_sub _ _ (slitPlane_ne_zero hp), cpow_one]
    dsimp only [F]
    field_simp [slitPlane_ne_zero hp, hz]
  have h := hF.mul (hasDerivAt_hankelH1 ν hslit)
  have hs₀ : sphericalH1 n = F * hankelH1 ν := by
    funext w
    simp only [sphericalH1_def, F, p, ν, Pi.mul_apply]
  have hs₁ : sphericalH1 (n + 1) z = F z * hankelH1 (ν + 1) z := by
    rw [sphericalH1_def]
    congr 2
    simp only [ν, Nat.cast_add, Nat.cast_one]
    ring
  rw [hs₀, hs₁]
  convert h using 1
  simp only [Pi.mul_apply]
  dsimp only [ν]
  field_simp [hz]
  ring

/-- The outgoing spherical Hankel function is differentiable in the right half-plane. -/
private theorem differentiableOn_sphericalH1 (n : ℕ) :
    DifferentiableOn ℂ (sphericalH1 n) {z : ℂ | 0 < z.re} := by
  intro z hz
  exact (hasDerivAt_sphericalH1_pos_re n hz).differentiableAt.differentiableWithinAt

/-- Three-term recurrence for outgoing spherical Hankel functions. -/
private theorem sphericalH1_recurrence (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalH1 (n + 2) z = (2 * n + 3 : ℂ) / z * sphericalH1 (n + 1) z -
      sphericalH1 n z := by
  let ν : ℂ := n + 1 + 1 / 2
  let p := ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ)
  have h := hankelH1_add_sub ν hz
  have h₀ : ν - 1 = n + 1 / 2 := by dsimp only [ν]; ring
  have h₁ : ν = ((n + 1 : ℕ) : ℂ) + 1 / 2 := by dsimp only [ν]; push_cast; rfl
  have h₂ : ν + 1 = ((n + 2 : ℕ) : ℂ) + 1 / 2 := by dsimp only [ν]; push_cast; ring
  have h₃ : 2 * ν = 2 * n + 3 := by dsimp only [ν]; ring
  rw [h₃, h₀, h₂] at h
  rw [h₁] at h
  simp only [sphericalH1_def]
  change _ = _ / z * (p * _) - p * _
  linear_combination -p * h

/-- Lower growth estimate comparing consecutive outgoing Hankel norms. -/
private theorem mul_norm_sphericalH1_le {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (2 * (n : ℝ) + 3) * ‖sphericalH1 (n + 1) k‖ ≤ 2 * k * ‖sphericalH1 (n + 2) k‖ := by
  have h := sphericalH1_recurrence n (Or.inl hk : (k : ℂ) ∈ slitPlane)
  have hcast : (2 * n + 3 : ℂ) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
  have he : (2 * n + 3 : ℂ) / (k : ℂ) * sphericalH1 (n + 1) k =
      sphericalH1 (n + 2) k + sphericalH1 n k := by linear_combination -h
  have he' := congrArg (fun z : ℂ => ‖z‖) he
  simp only [hcast, norm_mul, norm_div, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 3), Real.norm_of_nonneg hk.le] at he'
  have hmono : ‖sphericalH1 n k‖ ≤ ‖sphericalH1 (n + 2) k‖ :=
    norm_sphericalH1_mono_order hk (by omega)
  have hb : (2 * (n : ℝ) + 3) / k * ‖sphericalH1 (n + 1) k‖ ≤
      2 * ‖sphericalH1 (n + 2) k‖ := by
    rw [he']
    exact (norm_add_le _ _).trans (by linarith)
  rw [div_mul_eq_mul_div] at hb
  have h' := (div_le_iff₀ hk).mp hb
  linarith

/-- Uniform geometric bound in the order for the normalized Hankel functions on compact subsets of
the right half-plane. -/
private theorem exists_norm_normalized_sphericalH1_le_geometric {k δ : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) {K : Set ℂ} (hK : IsCompact K)
    (hhalf : ∀ z ∈ K, δ ≤ z.re) : ∃ A B : ℝ, 0 ≤ A ∧ 1 ≤ B ∧
      ∀ n : ℕ, ∀ z ∈ K, ‖sphericalH1 n z / sphericalH1 n k‖ ≤ A * B ^ n := by
  let b := fun n : ℕ => ‖sphericalH1 n k‖
  let B := 2 * k / δ + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb (n : ℕ) : 0 < b n := norm_pos_iff.mpr (sphericalH1_ne_zero hk n)
  have hnormC (n : ℕ) : ContinuousOn (fun z => sphericalH1 n z / sphericalH1 n k) K :=
    ((differentiableOn_sphericalH1 n).continuousOn.mono
      (fun z hz => hδ.trans_le (hhalf z hz))).div continuousOn_const
        (fun _ _ => sphericalH1_ne_zero hk n)
  obtain ⟨A₀, h₀⟩ := hK.exists_bound_of_continuousOn (hnormC 0)
  obtain ⟨A₁, h₁⟩ := hK.exists_bound_of_continuousOn (hnormC 1)
  let A := max 0 (max A₀ A₁)
  have hA : 0 ≤ A := le_max_left _ _
  refine ⟨A, B, hA, hB, ?_⟩
  intro n z hz
  have hz' : z ∈ slitPlane := Or.inl (hδ.trans_le (hhalf z hz))
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz')
  have hzδ : δ ≤ ‖z‖ := (hhalf z hz).trans ((le_abs_self z.re).trans (abs_re_le_norm z))
  have h (n : ℕ) : ‖sphericalH1 n z‖ ≤ (A * B ^ n) * b n := by
    induction n using Nat.twoStepInduction with
    | zero =>
      have hh := h₀ z hz
      rw [norm_div, div_le_iff₀ (hb 0)] at hh
      rw [pow_zero, mul_one]
      have hA₀ : A₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
      exact hh.trans (mul_le_mul_of_nonneg_right hA₀ (hb 0).le)
    | one =>
      have hh := h₁ z hz
      rw [norm_div, div_le_iff₀ (hb 1)] at hh
      rw [pow_one]
      have hA₁ : A₁ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
      have hA₁B := hA₁.trans (le_mul_of_one_le_right hA hB)
      exact hh.trans (mul_le_mul_of_nonneg_right hA₁B (hb 1).le)
    | more n hn hn' =>
      have hconv : ‖(2 * n + 3 : ℂ) / z‖ = (2 * (n : ℝ) + 3) / ‖z‖ := by
        have he : (2 * n + 3 : ℂ) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_div, he, norm_real, Real.norm_of_nonneg (by positivity)]
      have hplus : (2 * (n : ℝ) + 3) / ‖z‖ * b (n + 1) ≤ (2 * k / δ) * b (n + 2) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right (mul_norm_sphericalH1_le hk n) hz₀.le).trans
          (div_le_div_of_nonneg_left (by positivity) hδ hzδ)
      have hbmono : b n ≤ b (n + 2) := norm_sphericalH1_mono_order hk (Nat.le_add_right n 2)
      have hpow : A * B ^ n ≤ A * B ^ (n + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hB) _) hB) hA
      rw [sphericalH1_recurrence n hz']
      calc
        _ ≤ ((2 * (n : ℝ) + 3) / ‖z‖) * ‖sphericalH1 (n + 1) z‖ + ‖sphericalH1 n z‖ := by
          simpa only [norm_mul, hconv] using norm_sub_le
            ((2 * n + 3 : ℂ) / z * sphericalH1 (n + 1) z) (sphericalH1 n z)
        _ ≤ ((2 * (n : ℝ) + 3) / ‖z‖) * ((A * B ^ (n + 1)) * b (n + 1)) +
              (A * B ^ (n + 1)) * b (n + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hn' (by positivity))
            (hn.trans (mul_le_mul hpow hbmono (hb n).le (by positivity)))
        _ = (A * B ^ (n + 1)) * (((2 * (n : ℝ) + 3) / ‖z‖) * b (n + 1) + b (n + 2)) := by ring
        _ ≤ (A * B ^ (n + 1)) * ((2 * k / δ) * b (n + 2) + b (n + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hplus le_rfl) (by positivity)
        _ = (A * B ^ (n + 2)) * b (n + 2) := by rw [pow_succ]; dsimp only [B]; ring
  rw [norm_div, div_le_iff₀ (hb n)]
  exact h n

/-- Geometric bound with base five for the Legendre polynomial. -/
private theorem norm_legendrePolynomialP_le_five_pow {z : ℂ} (hz : ‖z‖ ≤ 2) (n : ℕ) :
    ‖legendrePolynomialP n z‖ ≤ (5 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [legendrePolynomialP_zero]
  | one => rw [legendrePolynomialP_one, pow_one]; exact hz.trans (by norm_num)
  | more n h₀ h₁ =>
    have hc₀ : (n + 2 : ℂ) = ((n + 2 : ℝ) : ℂ) := by push_cast; rfl
    have hc₁ : (2 * n + 3 : ℂ) = ((2 * n + 3 : ℝ) : ℂ) := by push_cast; rfl
    have hc₂ : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    have hn' : 0 < (n + 2 : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hn').mp
    have h := legendrePolynomialP_recurrence n z
    calc
      _ = ‖(n + 2 : ℂ) * legendrePolynomialP (n + 2) z‖ := by
        rw [norm_mul, hc₀, norm_real, Real.norm_of_nonneg hn'.le]
      _ ≤ ‖(2 * n + 3 : ℂ) * z * legendrePolynomialP (n + 1) z‖ +
          ‖(n + 1 : ℂ) * legendrePolynomialP n z‖ := by rw [h]; exact norm_sub_le _ _
      _ = (2 * (n : ℝ) + 3) * ‖z‖ * ‖legendrePolynomialP (n + 1) z‖ +
          ((n : ℝ) + 1) * ‖legendrePolynomialP n z‖ := by
        simp only [norm_mul, hc₁, hc₂, norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 3),
          Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      _ ≤ (2 * (n : ℝ) + 3) * 2 * (5 : ℝ) ^ (n + 1) + ((n : ℝ) + 1) * (5 : ℝ) ^ n := by gcongr
      _ ≤ ((n : ℝ) + 2) * (5 : ℝ) ^ (n + 2) := by
        rw [show (5 : ℝ) ^ (n + 2) = 5 ^ n * 25 by rw [pow_add]; norm_num, pow_succ]
        have h₅ : 0 ≤ (5 : ℝ) ^ n := by positivity
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₅]

/-- The normalized radial Hankel function is differentiable in the right half-plane. -/
private theorem differentiableOn_normalizedRadialHankel {k : ℝ} (hk : 0 < k) (n : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => sphericalH1 n (k * z) / sphericalH1 n k)
      {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < ((k : ℂ) * z).re := by
    change 0 < z.re at hz
    simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos hk hz
  have h := (hasDerivAt_sphericalH1_pos_re n hz').differentiableAt
  have hz'' : DifferentiableAt ℂ (fun w : ℂ => k * w) z := by fun_prop
  exact ((h.comp z hz'').div_const _).differentiableWithinAt

/-- The complex right half-plane is open. -/
private theorem isOpen_positiveRealPart : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_Ioi.preimage Complex.continuous_re

/-- The normalized radial Hankel function is smooth for positive radii. -/
private theorem contDiffOn_normalizedRadialHankel {k : ℝ} (hk : 0 < k) (n : ℕ) :
    ContDiffOn ℝ ⊤ (fun r : ℝ => sphericalH1 n (k * r) / sphericalH1 n k) (Ioi 0) := by
  let f := fun z : ℂ => sphericalH1 n (k * z) / sphericalH1 n k
  intro r hr
  have ha := ((differentiableOn_normalizedRadialHankel hk n).analyticOnNhd
    isOpen_positiveRealPart) (r : ℂ) (show (0 : ℝ) < r from hr)
  exact (((ha.contDiffAt (n := ⊤)).restrict_scalars ℝ).comp r
    Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt

/-- Factorial derivative bounds with geometric dependence on the order over bounded exterior radii.
-/
private theorem exists_iteratedDeriv_normalizedRadialHankel_le {k : ℝ} (hk : 0 < k) (R : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 1 ≤ B ∧ ∀ (n j : ℕ) (r : ℝ), 1 ≤ r → r ≤ R →
      ‖iteratedDeriv j (fun s : ℝ => sphericalH1 n (k * s) / sphericalH1 n k) r‖ ≤
        ((j.factorial : ℝ) * 2 ^ j * A) * B ^ n := by
  let K := Metric.closedBall (0 : ℂ) (k * (R + 1 / 2)) ∩
    (Complex.re ⁻¹' Icc (k / 2) (k * (R + 1 / 2)))
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage Complex.continuous_re)
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_norm_normalized_sphericalH1_le_geometric hk (by positivity : 0 < k / 2) hK
      (fun z hz => hz.2.1)
  refine ⟨A, B, hA, hB, ?_⟩
  intro n j r hr hrR
  let f := fun z : ℂ => sphericalH1 n (k * z) / sphericalH1 n k
  have hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} := differentiableOn_normalizedRadialHankel hk n
  have hdisc {z : ℂ} (hz : z ∈ Metric.closedBall (r : ℂ) (1 / 2)) :
      1 / 2 ≤ z.re ∧ ‖z‖ ≤ R + 1 / 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hl : -(z - (r : ℂ)).re ≤ ‖z - r‖ := (le_abs_self _).trans
      (by rw [abs_neg]; exact abs_re_le_norm (z - (r : ℂ)))
    simp only [sub_re, ofReal_re] at hl
    have hr₀ : 0 ≤ r := zero_le_one.trans hr
    constructor
    · linarith
    · calc
        ‖z‖ = ‖(z - (r : ℂ)) + r‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - r‖ + ‖(r : ℂ)‖ := norm_add_le _ _
        _ ≤ R + 1 / 2 := by
          rw [norm_real, Real.norm_of_nonneg hr₀]
          linarith
  have hcl : Metric.closedBall (r : ℂ) (1 / 2) ⊆ {z : ℂ | 0 < z.re} := fun z hz =>
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hdisc hz).1
  have hnorm (z : ℂ) (hz : z ∈ Metric.sphere (r : ℂ) (1 / 2)) : ‖f z‖ ≤ A * B ^ n := by
    obtain ⟨hre, hn⟩ := hdisc (Metric.sphere_subset_closedBall hz)
    have hp : (k : ℂ) * z ∈ K := by
      have hm : ‖(k : ℂ) * z‖ ≤ k * (R + 1 / 2) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hk.le]
        exact mul_le_mul_of_nonneg_left hn hk.le
      have hreal : ((k : ℂ) * z).re = k * z.re := by simp [mul_re]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hm
      · rw [hreal, ← mul_one_div]
        exact mul_le_mul_of_nonneg_left hre hk.le
      · exact ((le_abs_self _).trans (abs_re_le_norm _)).trans hm
    exact hbound n _ hp
  have hr' : (r : ℂ) ∈ {z : ℂ | 0 < z.re} := zero_lt_one.trans_le hr
  rw [Complex.iteratedDeriv_comp_ofReal_of_differentiableOn isOpen_positiveRealPart hd j hr']
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) (hd.diffContOnCl_ball hcl) hnorm).trans_eq
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
  ring

/-- Estimate for the iterated derivatives of the Legendre polynomial. -/
private theorem norm_iteratedDeriv_legendrePolynomialP_le {μ : ℝ} (hμ : |μ| ≤ 1) (n j : ℕ) :
    ‖iteratedDeriv j (fun s : ℝ => legendrePolynomialP n s) μ‖ ≤ j.factorial * (5 : ℝ) ^ n := by
  have h := DLMF.Legendre.differentiable_legendrePolynomialP n
  rw [Complex.iteratedDeriv_comp_ofReal_of_differentiableOn isOpen_univ h.differentiableOn j
    (mem_univ (μ : ℂ))]
  suffices hh : ‖iteratedDeriv j (legendrePolynomialP n) (μ : ℂ)‖ ≤
      j.factorial * (5 : ℝ) ^ n / (1 : ℝ) ^ j by simpa only [one_pow, div_one] using hh
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j zero_lt_one
    (h.differentiableOn.diffContOnCl_ball (subset_univ _))
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  apply norm_legendrePolynomialP_le_five_pow _ n
  calc
    ‖z‖ = ‖(z - (μ : ℂ)) + μ‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - μ‖ + ‖(μ : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [hz, norm_real, Real.norm_eq_abs]; linarith

/-- Upper bound for the norm of the next Hankel order. -/
private theorem norm_sphericalH1_succ_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖sphericalH1 (n + 1) (x : ℂ)‖ ≤ ((2 * n + 1) / x + 1) * ‖sphericalH1 n (x : ℂ)‖ := by
  let z : ℂ := x
  let ν : ℂ := n + 1 / 2
  let F := ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ)
  have hslit : z ∈ slitPlane := Or.inl hx
  have hRec := congrArg (fun w : ℂ => F * w) (hankelH1_add_sub ν hslit)
  have hH₁ : sphericalH1 (n + 1) z = F * hankelH1 (ν + 1) z := by
    rw [sphericalH1_def]
    congr 2
    simp only [ν, Nat.cast_add, Nat.cast_one]
    ring
  have hH : sphericalH1 n z = F * hankelH1 ν z := sphericalH1_def n z
  have hf : F * (2 * ν / z * hankelH1 ν z) = (2 * n + 1 : ℂ) / z * sphericalH1 n z := by
    rw [hH]
    dsimp only [ν]
    ring
  have hdiff : sphericalH1 (n + 1) z = (2 * n + 1 : ℂ) / z * sphericalH1 n z -
      F * hankelH1 (ν - 1) z := by
    rw [hH₁]
    rw [hf, mul_add] at hRec
    linear_combination -hRec
  have hlow : ‖F * hankelH1 (ν - 1) z‖ ≤ ‖sphericalH1 n z‖ := by
    cases n with
    | zero =>
      have hν₁ : ν - 1 = -(1 / 2) := by dsimp only [ν]; norm_num
      have hν₀ : ν = 1 / 2 := by dsimp only [ν]; norm_num
      rw [hν₁, hH, hν₀, hankelH1_neg_half hslit, hankelH1_half hslit]
      simp only [norm_mul, norm_neg, norm_I, one_mul, le_refl]
    | succ m =>
      have hν' : ν - 1 = (m : ℂ) + 1 / 2 := by simp [ν, Nat.cast_succ]; ring
      rw [hν', ← sphericalH1_def m z]
      exact norm_sphericalH1_mono_order hx (Nat.le_succ m)
  have hpos : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  have hcast : ((2 * n + 1 : ℂ) / z) = (((2 * n + 1 : ℝ) / x : ℝ) : ℂ) := by
    simp only [ofReal_div, ofReal_add, ofReal_mul, ofReal_natCast, ofReal_ofNat, ofReal_one, z]
  change ‖sphericalH1 (n + 1) z‖ ≤ _
  rw [hdiff]
  calc
    _ ≤ ‖(2 * n + 1 : ℂ) / z * sphericalH1 n z‖ + ‖F * hankelH1 (ν - 1) z‖ := norm_sub_le _ _
    _ ≤ ((2 * n + 1) / x + 1) * ‖sphericalH1 n z‖ := by
      rw [norm_mul, hcast, norm_real, Real.norm_of_nonneg (div_nonneg hpos hx.le), add_mul, one_mul]
      exact add_le_add le_rfl hlow

/-- Far-field limit of the outgoing spherical Hankel function after removing oscillation and radial
decay. -/
private theorem tendsto_scaled_sphericalH1 (n : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) * exp (-I * x) * sphericalH1 n x) atTop
      (𝓝 (exp (-((n + 1 / 2 : ℂ) * Real.pi / 2 + Real.pi / 4) * I))) := by
  let ν : ℂ := n + 1 / 2
  let P := fun x : ℝ => Real.sqrt (Real.pi / (2 * x))
  let W := fun x : ℝ => (x : ℂ) * (P x : ℂ) * exp (-I * x)
  let G := fun x : ℝ => (x : ℂ) * exp (-I * x) * sphericalH1 n x
  let A := exp (-(ν * Real.pi / 2 + Real.pi / 4) * I)
  have hnorm (x : ℝ) : ‖exp (-I * x)‖ = 1 := by
    rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I (-x)
  have hW : W =O[atTop] (fun x : ℝ => x) := by
    apply Asymptotics.IsBigO.of_bound (Real.sqrt (Real.pi / 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    simp only [W, norm_mul, norm_real, Real.norm_eq_abs, hnorm, mul_one,
      abs_of_nonneg hx₀, abs_of_nonneg (Real.sqrt_nonneg _), P]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hx₀
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity) two_pos).2
    linarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hO : (fun x : ℝ => G x - A) =O[atTop] (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) := by
    apply (hW.mul (hankelH1_sub_exp_isBigO ν)).congr'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hp : (π : ℂ) / (2 * (x : ℂ)) = ((Real.pi / (2 * x) : ℝ) : ℂ) := by
        push_cast
        rfl
      have hf : sphericalH1 n x = (P x : ℂ) * hankelH1 ν x := by
        rw [sphericalH1_def, hp]
        congr 1
        dsimp only [P]
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
        norm_num
      have hscale : x * P x * Real.sqrt (2 / (Real.pi * x)) = 1 := by
        dsimp only [P]
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        have hprod : Real.pi / (2 * x) * (2 / (Real.pi * x)) = (x⁻¹) ^ 2 := by
          field_simp [hx.ne', Real.pi_ne_zero]
        rw [hprod, Real.sqrt_sq (inv_nonneg.mpr hx.le), mul_inv_cancel₀ hx.ne']
      have hscaleC : (x : ℂ) * (P x : ℂ) * (Real.sqrt (2 / (Real.pi * x)) : ℂ) = 1 := by
        exact_mod_cast hscale
      have hphase : exp (-I * x) * exp ((x - ν * Real.pi / 2 - Real.pi / 4) * I) = A := by
        rw [← exp_add]
        dsimp only [A]
        congr 1
        ring
      dsimp only [W, G]
      rw [hf, mul_sub]
      congr 1
      · ring
      · calc
          _ = ((x : ℂ) * (P x : ℂ) * (Real.sqrt (2 / (Real.pi * x)) : ℂ)) *
              (exp (-I * x) * exp ((x - ν * Real.pi / 2 - Real.pi / 4) * I)) := by ring
          _ = A := by rw [hscaleC, hphase, one_mul]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      change x * x ^ (-(3 / 2) : ℝ) = x ^ (-(1 / 2) : ℝ)
      calc
        _ = x ^ (1 : ℝ) * x ^ (-(3 / 2) : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hsmall := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h := (hO.trans_tendsto hsmall).const_add A
  rw [add_zero] at h
  exact h.congr (fun x => by ring)

/-- The outgoing spherical Hankel function satisfies the radial radiation limit. -/
private theorem tendsto_norm_sphericalH1_radiation (n : ℕ) :
    Tendsto (fun x : ℝ => ‖(x : ℂ) * ((n : ℂ) / x * sphericalH1 n x -
      sphericalH1 (n + 1) x - I * sphericalH1 n x)‖) atTop (𝓝 0) := by
  let G := fun m : ℕ => fun x : ℝ => (x : ℂ) * exp (-I * x) * sphericalH1 m x
  let A := fun m : ℕ => exp (-((m + 1 / 2 : ℂ) * Real.pi / 2 + Real.pi / 4) * I)
  have hA : A (n + 1) = -I * A n := by
    dsimp only [A]
    rw [show -((((n + 1 : ℕ) : ℂ) + 1 / 2) * Real.pi / 2 + Real.pi / 4) * I =
        (-(Real.pi : ℂ) / 2 * I) + (-((n + 1 / 2 : ℂ) * Real.pi / 2 + Real.pi / 4) * I) by
      push_cast; ring]
    rw [exp_add, Complex.exp_neg_pi_div_two_mul_I]
  have hn : Tendsto (fun x : ℝ => (n : ℂ) / x) atTop (𝓝 0) := by
    have hi := continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
    simpa only [Function.comp_apply, ofReal_inv, ofReal_zero, mul_zero, div_eq_mul_inv]
      using hi.const_mul (n : ℂ)
  have hG (m : ℕ) : Tendsto (G m) atTop (𝓝 (A m)) := tendsto_scaled_sphericalH1 m
  have h := (((hn.mul (hG n)).sub (hG (n + 1))).sub ((hG n).const_mul I)).norm
  rw [zero_mul, zero_sub, hA, neg_mul, neg_neg, sub_self, norm_zero] at h
  apply h.congr
  intro x
  have hnorm : ‖exp (-I * x)‖ = 1 := by
    rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I (-x)
  rw [← one_mul (‖(x : ℂ) * _‖), ← hnorm, ← norm_mul]
  congr 1
  dsimp only [G]
  ring

/-- Radial derivative expression for the outgoing spherical Hankel mode. -/
private def sphericalH1RadialSlope (k r : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) / r * sphericalH1 n (k * r) - k * sphericalH1 (n + 1) (k * r)

/-- Differentiating an outgoing mode in the radial variable gives its stated slope. -/
private theorem hasDerivAt_sphericalH1_radial {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (n : ℕ) :
    HasDerivAt (fun v : ℝ => sphericalH1 n (k * v)) (sphericalH1RadialSlope k r n) r := by
  have hpos : 0 < (((k * r : ℝ) : ℂ)).re := mul_pos hk hr
  have h := (hasDerivAt_sphericalH1_pos_re n hpos).comp_ofReal.scomp r
      ((hasDerivAt_id r).const_mul k)
  have h₀ : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  convert h using 1
  · funext v
    simp only [Function.comp_apply, ofReal_mul]
  · simp only [ofReal_mul, mul_one, sphericalH1RadialSlope, Complex.real_smul]
    field_simp [h₀, hr₀]

/-- The scaled mode outside the sphere is bounded by the boundary norm. -/
private theorem scaled_norm_sphericalH1_radial_le {k r : ℝ} (hk : 0 < k) (hr : 1 ≤ r)
    (n : ℕ) : r * ‖sphericalH1 n (k * r)‖ ≤ ‖sphericalH1 n k‖ := by
  have hk₁ : k ≤ k * r := le_mul_of_one_le_right hk.le hr
  have h := antitone_scaled_norm_sphericalH1 n hk (hk.trans_le hk₁) hk₁
  apply (mul_le_mul_iff_right₀ hk).mp
  simpa only [mul_assoc, ofReal_mul] using h

/-- Bound on the scaled radial slope in terms of the boundary Hankel norm. -/
private theorem scaled_norm_sphericalH1_radialSlope_le {k r : ℝ} (hk : 0 < k) (hr : 1 ≤ r)
    (n : ℕ) :
    r * ‖sphericalH1RadialSlope k r n‖ ≤ (3 * (n : ℝ) + 1 + k) * ‖sphericalH1 n k‖ := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hkr := mul_pos hk hr₀
  let H := fun m : ℕ => ‖sphericalH1 m (k * r)‖
  have hD : ‖sphericalH1RadialSlope k r n‖ ≤ ((3 * (n : ℝ) + 1) / r + k) * H n := by
    dsimp only [sphericalH1RadialSlope]
    apply (norm_sub_le _ _).trans
    have hcast : ((n : ℂ) / (r : ℂ)) = (((n : ℝ) / r : ℝ) : ℂ) := by simp
    rw [norm_mul, norm_mul, hcast, norm_real, norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) hr₀.le), Real.norm_of_nonneg hk.le]
    change (n : ℝ) / r * H n + k * H (n + 1) ≤ _
    have h := norm_sphericalH1_succ_le hkr n
    rw [ofReal_mul] at h
    have h2 := add_le_add (le_rfl (a := (n : ℝ) / r * H n)) (mul_le_mul_of_nonneg_left h hk.le)
    have h3 : (n : ℝ) / r * H n + k * (((2 * n + 1) / (k * r) + 1) * H n) =
        ((3 * (n : ℝ) + 1) / r + k) * H n := by
      field_simp [hk.ne', hr₀.ne']
      ring
    exact h2.trans_eq h3
  calc
    _ ≤ r * (((3 * (n : ℝ) + 1) / r + k) * H n) := mul_le_mul_of_nonneg_left hD hr₀.le
    _ = ((3 * (n : ℝ) + 1) / r + k) * (r * H n) := by ring
    _ ≤ (3 * (n : ℝ) + 1 + k) * ‖sphericalH1 n k‖ := by
      apply mul_le_mul _ (scaled_norm_sphericalH1_radial_le hk hr n) (by positivity) (by positivity)
      exact add_le_add (div_le_self (by positivity) hr) le_rfl

/-- Uniform estimate on the scaled radiation residual of a single mode. -/
private theorem scaled_norm_sphericalH1_radial_radiation_le {k r : ℝ} (hk : 0 < k)
    (hr : 1 ≤ r) (n : ℕ) :
    ‖(r : ℂ) * (sphericalH1RadialSlope k r n - I * k * sphericalH1 n (k * r))‖ ≤
      (3 * (n : ℝ) + 1 + 2 * k) * ‖sphericalH1 n k‖ := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr₀]
  calc
    _ ≤ r * (‖sphericalH1RadialSlope k r n‖ + ‖I * k * sphericalH1 n (k * r)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr₀
    _ = r * ‖sphericalH1RadialSlope k r n‖ + k * (r * ‖sphericalH1 n (k * r)‖) := by
      simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hk.le]
      ring
    _ ≤ (3 * (n : ℝ) + 1 + k) * ‖sphericalH1 n k‖ + k * ‖sphericalH1 n k‖ :=
      add_le_add (scaled_norm_sphericalH1_radialSlope_le hk hr n)
        (mul_le_mul_of_nonneg_left (scaled_norm_sphericalH1_radial_le hk hr n) hk.le)
    _ = _ := by ring

/-- The plane-wave summand is bounded by the norm of its Legendre coefficient. -/
private theorem norm_planeWaveTerm_le (k : ℝ) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    ‖(2 * n + 1 : ℂ) * I ^ n * sphericalJ n k * legendrePolynomialP n μ‖ ≤
      ‖legendreCoeff (fun x : ℝ => exp (I * k * x)) n‖ := by
  rw [← legendreCoeff_exp_eq_sphericalJ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_legendrePolynomialP_le_one n (abs_le.mpr hμ))

/-- Absolute convergence of the exterior partial waves, including the boundary sphere,
Temme §10.3.2. -/
theorem summable_sphereScatteringTerm {k r μ : ℝ} (hk : 0 < k)
    (hr : 1 ≤ r) (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    Summable (sphereScatteringTerm k r μ) := by
  have hkr : k ≤ k * r := by simpa using mul_le_mul_of_nonneg_left hr hk.le
  refine (summable_norm_legendreCoeff_exp k).of_norm_bounded fun n => ?_
  have hH := antitone_norm_sphericalH1 n hk (lt_of_lt_of_le hk hkr) hkr
  have hHpos : 0 < ‖sphericalH1 n k‖ := norm_pos_iff.mpr (sphericalH1_ne_zero hk n)
  have heq : sphereScatteringTerm k r μ n =
      -((2 * n + 1 : ℂ) * I ^ n * sphericalJ n k * legendrePolynomialP n μ) *
        (sphericalH1 n (k * r) / sphericalH1 n k) := by
    rw [sphereScatteringTerm_def]
    ring
  rw [heq, norm_mul, norm_neg, norm_div, ← ofReal_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hHpos).2 hH)).trans
    (norm_planeWaveTerm_le k hμ n)

/-- Each scattered mode cancels the corresponding incident mode at the boundary. -/
private theorem sphereScatteringTerm_boundary {k : ℝ} (hk : 0 < k) (μ : ℝ) (n : ℕ) :
    sphereScatteringTerm k 1 μ n =
      -((2 * n + 1 : ℂ) * I ^ n * DLMF.Bessel.sphericalJ n k * legendrePolynomialP n μ) := by
  rw [sphereScatteringTerm_def, ofReal_one, mul_one,
    div_mul_cancel₀ _ (sphericalH1_ne_zero hk n)]
  ring

/-- The scattered field cancels the incident plane wave on the sphere,
Temme (10.12). -/
theorem sphereScatteredField_boundary {k μ : ℝ} (hk : 0 < k)
    (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    sphereScatteredField k 1 μ = -exp (I * k * μ) := by
  let c := legendreCoeff (fun x : ℝ => exp (I * k * x))
  have hs : Summable (fun n : ℕ => c n * legendrePolynomialP n μ) :=
    (summable_norm_legendreCoeff_exp k).of_norm_bounded fun n => by
      simpa only [c, legendreCoeff_exp_eq_sphericalJ] using norm_planeWaveTerm_le k hμ n
  have hsum : (∑' n : ℕ, c n * legendrePolynomialP n μ) = exp (I * k * μ) := by
    refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
    simpa only [c, legendreCoeff_exp_eq_sphericalJ] using
      (tendstoUniformlyOn_legendre_plane_wave k).tendsto_at hμ
  rw [sphereScatteredField_def, ← hsum, ← tsum_neg]
  apply tsum_congr
  intro n
  simp only [sphereScatteringTerm_boundary hk, c, legendreCoeff_exp_eq_sphericalJ]

/-- Three-dimensional Euclidean space for the sphere scattering problem. -/
private abbrev SpherePoint := EuclideanSpace ℝ (Fin 3)

/-- Points strictly outside the unit sphere. -/
private def sphereExterior : Set SpherePoint := {p | 1 < ‖p‖}

/-- The sphere exterior is open. -/
private theorem isOpen_sphereExterior : IsOpen sphereExterior :=
  isOpen_Ioi.preimage continuous_norm

/-- Cosine of the polar angle relative to the third axis. -/
private def spherePolarCosine (p : SpherePoint) : ℝ := p 2 / ‖p‖

/-- Away from the origin the polar cosine has absolute value at most one. -/
private theorem abs_spherePolarCosine_le_one (p : SpherePoint) (hp : p ≠ 0) :
    |spherePolarCosine p| ≤ 1 := by
  have hnorm := norm_pos_iff.mpr hp
  rw [spherePolarCosine, abs_div, abs_of_nonneg hnorm.le, div_le_one₀ hnorm]
  rw [← sq_le_sq₀ (abs_nonneg _) hnorm.le, sq_abs, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  linarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The radius is smooth in the sphere exterior. -/
private theorem contDiffOn_sphereRadius :
    ContDiffOn ℝ ⊤ (fun p : SpherePoint => ‖p‖) sphereExterior := by
  intro p hp
  have hp' : p ≠ 0 := norm_ne_zero_iff.mp (by have hp₁ : 1 < ‖p‖ := hp; linarith)
  exact (contDiffAt_norm ℝ hp').contDiffWithinAt

/-- The polar cosine is smooth in the sphere exterior. -/
private theorem contDiffOn_spherePolarCosine : ContDiffOn ℝ ⊤ spherePolarCosine sphereExterior := by
  have h : ContDiff ℝ ⊤ (fun p : SpherePoint => p 2) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff
  exact h.contDiffOn.div contDiffOn_sphereRadius (fun p hp => by have hp₁ : 1 < ‖p‖ := hp; linarith)

/-- Factorization of a scattered mode into its incident coefficient and radial and angular factors.
-/
private theorem sphereScatteringTerm_factorization (k : ℝ) (n : ℕ) (p : SpherePoint) :
    sphereScatteringTerm k ‖p‖ (spherePolarCosine p) n =
      -legendreCoeff (fun x : ℝ => exp (I * k * x)) n *
        ((sphericalH1 n (k * ‖p‖) / sphericalH1 n k) *
          legendrePolynomialP n (spherePolarCosine p)) := by
  rw [legendreCoeff_exp_eq_sphericalJ, sphereScatteringTerm_def]
  ring

/-- Each scattering summand is smooth in the exterior. -/
private theorem contDiffOn_sphereScatteringTerm {k : ℝ} (hk : 0 < k) (n : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : SpherePoint => sphereScatteringTerm k ‖p‖ (spherePolarCosine p) n)
      sphereExterior := by
  simp_rw [sphereScatteringTerm_factorization]
  apply contDiffOn_const.mul
  have hr : MapsTo (fun p : SpherePoint => ‖p‖) sphereExterior (Ioi 0) := fun _ hp =>
    zero_lt_one.trans (show 1 < _ from hp)
  have hrad := (contDiffOn_normalizedRadialHankel hk n).comp contDiffOn_sphereRadius hr
  have han : ContDiff ℝ ⊤ (fun s : ℝ => legendrePolynomialP n s) :=
    ((DLMF.Legendre.differentiable_legendrePolynomialP n).contDiff
    |>.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  exact hrad.mul (han.comp_contDiffOn contDiffOn_spherePolarCosine)

/-- Local summable bounds for the iterated Fréchet derivatives of the scattering terms. -/
private theorem exists_summable_bound_sphereScatteringTerm_iteratedFDeriv {k : ℝ} (hk : 0 < k)
    {K : Set SpherePoint} (hK : IsCompact K) (hKsub : K ⊆ sphereExterior) (j : ℕ) :
    ∃ majorant : ℕ → ℝ, Summable majorant ∧ ∀ n : ℕ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j
        (fun q : SpherePoint => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n) p‖ ≤
          majorant n := by
  let r := fun p : SpherePoint => ‖p‖
  let μ := spherePolarCosine
  let H := fun n : ℕ => fun s : ℝ => sphericalH1 n (k * s) / sphericalH1 n k
  let P := fun n : ℕ => fun s : ℝ => legendrePolynomialP n s
  let C := fun n : ℕ => -legendreCoeff (fun x : ℝ => exp (I * k * x)) n
  have hmap : MapsTo r sphereExterior (Ioi 0) := fun _ hp => zero_lt_one.trans (show 1 < _ from hp)
  have hPc (n : ℕ) : ContDiff ℝ ⊤ (P n) :=
    (((DLMF.Legendre.differentiable_legendrePolynomialP n).contDiff).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨A, B, hA, hB, hrad⟩ := exists_iteratedDeriv_normalizedRadialHankel_le hk R
  have hpolar (p : SpherePoint) (hp : p ∈ K) : |μ p| ≤ 1 := by
    have hp₁ : 1 < ‖p‖ := hKsub hp
    exact abs_spherePolarCosine_le_one p (norm_ne_zero_iff.mp (by linarith))
  have hcomp (u : SpherePoint → ℝ) (hu : ContDiffOn ℝ ⊤ u sphereExterior)
      (G : ℕ → ℝ → ℂ) {T : Set ℝ} (hT : IsOpen T) (huT : MapsTo u sphereExterior T)
      (hG : ∀ n, ContDiffOn ℝ ⊤ (G n) T) (a : ℕ → ℝ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
      (hbound : ∀ n i, i ≤ j → ∀ p ∈ K, ‖iteratedDeriv i (G n) (u p)‖ ≤ a i * b n) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n i, i ≤ j → ∀ p ∈ K,
        ‖iteratedFDeriv ℝ i (G n ∘ u) p‖ ≤ D * b n := by
    have hc (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i u) K :=
      (ContinuousOn.continuousOn_iteratedFDeriv hu isOpen_sphereExterior le_top).mono hKsub
    choose d hd using fun i : ℕ => hK.exists_bound_of_continuousOn (hc i)
    let L := 1 + ∑ i ∈ Finset.range (j + 1), |d i|
    let A' := ∑ i ∈ Finset.range (j + 1), |a i|
    let D := (j.factorial : ℝ) * A' * L ^ j
    have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hA' : 0 ≤ A' := by dsimp only [A']; positivity
    refine ⟨D, by dsimp only [D]; positivity, ?_⟩
    intro n i hi p hp
    have hp' := hKsub hp
    have hbG (m : ℕ) (hm : m ≤ i) :
        ‖iteratedFDerivWithin ℝ m (G n) T (u p)‖ ≤ A' * b n := by
      rw [iteratedFDerivWithin_of_isOpen m hT (huT hp'), norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      apply (hbound n m (hm.trans hi) p hp).trans
      apply mul_le_mul_of_nonneg_right _ (hb n)
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun z => |a z|)
        (fun z _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
    have hbU (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ i) :
        ‖iteratedFDerivWithin ℝ m u sphereExterior p‖ ≤ L ^ m := by
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_sphereExterior hp']
      have h := Finset.single_le_sum (f := fun z => |d z|)
        (fun z _ => abs_nonneg _) (Finset.mem_range.mpr (show m < j + 1 by omega))
      apply (hd m p hp).trans ((le_abs_self _).trans (h.trans _))
      have hpw : L ^ (1 : ℕ) ≤ L ^ m := pow_le_pow_right₀ hL hm₁
      rw [pow_one] at hpw
      exact (le_add_of_nonneg_left zero_le_one).trans hpw
    have he := norm_iteratedFDerivWithin_comp_le (hG n) hu le_top hT.uniqueDiffOn
      isOpen_sphereExterior.uniqueDiffOn huT hp' hbG hbU
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_sphereExterior hp'] at he
    apply he.trans
    rw [show (i.factorial : ℝ) * (A' * b n) * L ^ i =
      ((i.factorial : ℝ) * A' * L ^ i) * b n by ring]
    apply mul_le_mul_of_nonneg_right _ (hb n)
    have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf hA') (pow_le_pow_right₀ hL hi)
      (pow_nonneg (zero_le_one.trans hL) _) (by positivity)
  obtain ⟨D₀, hD₀, hHbound⟩ := hcomp r contDiffOn_sphereRadius H isOpen_Ioi hmap
    (fun n => contDiffOn_normalizedRadialHankel hk n) (fun i => (i.factorial : ℝ) * 2 ^ i * A)
    (fun n => B ^ n) (fun n => pow_nonneg (zero_le_one.trans hB) _) fun n i _ p hp =>
      hrad n i _ (le_of_lt (show 1 < ‖p‖ from hKsub hp)) (hR p hp)
  obtain ⟨D₁, hD₁, hPbound⟩ := hcomp μ contDiffOn_spherePolarCosine P isOpen_univ
    (mapsTo_univ _ _) (fun n => (hPc n).contDiffOn) (fun i => (i.factorial : ℝ))
    (fun n => (5 : ℝ) ^ n) (fun _ => by positivity) fun n i _ p hp =>
      norm_iteratedDeriv_legendrePolynomialP_le (hpolar p hp) n i
  let D := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * D₀ * D₁
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  let majorant := fun n : ℕ => D * (B * 5) ^ n * ‖C n‖
  have hmaj : Summable majorant := by
    let b := k * (B * 5)
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have h₀ := Real.summable_pow_div_factorial b
    have h₁ : Summable (fun n : ℕ => (n : ℝ) * b ^ n / n.factorial) := by
      simpa only [pow_one] using Real.summable_nat_pow_mul_pow_div_factorial 1 hb
    have hs : Summable (fun n : ℕ => D * (2 * (2 * (n : ℝ) + 1) * b ^ n / n.factorial)) := by
      convert ((h₁.mul_left (4 * D)).add (h₀.mul_left (2 * D))) using 1
      funext n
      ring
    refine hs.of_nonneg_of_le (fun n => by dsimp only [majorant]; positivity) fun n => ?_
    have hc := norm_legendreCoeff_exp_le k n
    simp only [abs_of_pos hk] at hc
    dsimp only [majorant]
    rw [show ‖C n‖ = ‖legendreCoeff (fun x : ℝ => exp (I * k * x)) n‖ from norm_neg _]
    apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
    dsimp only [b]
    rw [mul_pow]
    ring
  refine ⟨majorant, hmaj, ?_⟩
  intro n p hp
  have hp' := hKsub hp
  let a := H n ∘ r
  let b := P n ∘ μ
  have ha : ContDiffOn ℝ ⊤ a sphereExterior :=
    (contDiffOn_normalizedRadialHankel hk n).comp contDiffOn_sphereRadius hmap
  have hb : ContDiffOn ℝ ⊤ b sphereExterior := (hPc n).comp_contDiffOn contDiffOn_spherePolarCosine
  have hab : ContDiffAt ℝ (j : WithTop ENat) (fun q => a q * b q) p :=
    ((ha.mul hb).contDiffAt (isOpen_sphereExterior.mem_nhds hp')).of_le le_top
  have he : (fun q : SpherePoint => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n) =
      C n • (fun q => a q * b q) := funext (sphereScatteringTerm_factorization k n)
  rw [he, iteratedFDeriv_const_smul_apply hab, norm_smul]
  have hprod := norm_iteratedFDerivWithin_mul_le ha hb isOpen_sphereExterior.uniqueDiffOn hp'
    (n := j) le_top
  simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_sphereExterior hp'] at hprod
  apply (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i a p‖ *
      ‖iteratedFDeriv ℝ (j - i) b p‖ ≤ D * (B * 5) ^ n := by
    dsimp only [D]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ j := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
    calc
      _ ≤ (j.choose i : ℝ) * (D₀ * B ^ n) * (D₁ * (5 : ℝ) ^ n) := by
        gcongr
        · exact hHbound n i hi' p hp
        · exact hPbound n (j - i) (Nat.sub_le _ _) p hp
      _ = (j.choose i : ℝ) * D₀ * D₁ * (B * 5) ^ n := by rw [mul_pow]; ring
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (by dsimp only [majorant]; ring)

/-- The scattered field can be differentiated termwise in the exterior. -/
private theorem iteratedFDeriv_sphereScatteredField_eq_tsum {k : ℝ} (hk : 0 < k)
    {p : SpherePoint} (hp : p ∈ sphereExterior) (j : ℕ) :
    iteratedFDeriv ℝ j (fun q : SpherePoint => sphereScatteredField k ‖q‖ (spherePolarCosine q)) p =
      ∑' n, iteratedFDeriv ℝ j
        (fun q : SpherePoint => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n) p := by
  let f := fun (n : ℕ) (q : SpherePoint) => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n
  let w := fun q : SpherePoint => ∑' n, f n q
  change iteratedFDeriv ℝ j w p = ∑' n, iteratedFDeriv ℝ j (f n) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_sphereExterior p hp
  let U := Metric.ball p (r / 2)
  let K := Metric.closedBall p (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : U ⊆ K := Metric.ball_subset_closedBall
  have hKe : K ⊆ sphereExterior := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hpU : p ∈ U := Metric.mem_ball_self (half_pos hr)
  have hU : IsOpen U := Metric.isOpen_ball
  have hUpre : IsPreconnected U := Metric.isPreconnected_ball
  choose m hm hbound using fun i : ℕ =>
    exists_summable_bound_sphereScatteringTerm_iteratedFDeriv hk hK hKe i
  have hAlg (n : ℕ) {q : SpherePoint} (hq : q ∈ U) : ContDiffAt ℝ ⊤ (f n) q :=
    (contDiffOn_sphereScatteringTerm hk n).contDiffAt
      (isOpen_sphereExterior.mem_nhds (hKe (hKU hq)))
  have hsum (i : ℕ) {q : SpherePoint} (hq : q ∈ U) :
      Summable (fun n => iteratedFDeriv ℝ i (f n) q) :=
    (hm i).of_norm_bounded (fun n => hbound i n q (hKU hq))
  have hEq (i : ℕ) (q : SpherePoint) (hq : q ∈ U) :
      iteratedFDeriv ℝ i w q = ∑' n, iteratedFDeriv ℝ i (f n) q := by
    induction i generalizing q with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, w]
      exact (continuousMultilinearCurryFin0 ℝ SpherePoint ℂ).symm.toContinuousLinearEquiv.map_tsum
    | succ i ih =>
      have hEv : iteratedFDeriv ℝ i w =ᶠ[𝓝 q] (fun y => ∑' n, iteratedFDeriv ℝ i (f n) y) :=
        Filter.eventually_of_mem (hU.mem_nhds hq) fun y hy => ih y hy
      have hd (n : ℕ) (y : SpherePoint) (hy : y ∈ U) :
          HasFDerivAt (iteratedFDeriv ℝ i (f n)) (fderiv ℝ (iteratedFDeriv ℝ i (f n)) y) y :=
        ((hAlg n hy).differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt
      have hDbound (n : ℕ) (y : SpherePoint) (hy : y ∈ U) :
          ‖fderiv ℝ (iteratedFDeriv ℝ i (f n)) y‖ ≤ m (i + 1) n := by
        simpa only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map,
          Function.comp_apply] using hbound (i + 1) n y (hKU hy)
      have hD := hasFDerivAt_tsum_of_isPreconnected (hm (i + 1)) hU hUpre hd hDbound
        hpU (hsum i hpU) hq
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hEv.fderiv_eq, hD.fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => SpherePoint) ℂ).symm
        |>.toContinuousLinearEquiv.map_tsum
  exact hEq j p hpU

/-- The outgoing radial mode solves the separated radial Helmholtz equation. -/
private theorem sphericalH1_radial_equation {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (n : ℕ) :
    let h := fun s : ℝ => sphericalH1 n (k * s)
    (r : ℂ) ^ 2 * deriv (deriv h) r + 2 * r * deriv h r +
      (((k : ℂ) * r) ^ 2 - (n : ℂ) * (n + 1)) * h r = 0 := by
  let h := fun m : ℕ => fun s : ℝ => sphericalH1 m (k * s)
  let D := fun m : ℕ => fun s : ℝ => sphericalH1RadialSlope k s m
  have hw (m : ℕ) : HasDerivAt (h m) (D m r) r := hasDerivAt_sphericalH1_radial hk hr m
  have hev : deriv (h n) =ᶠ[𝓝 r] D n := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (hasDerivAt_sphericalH1_radial hk hs n).deriv
  have hnr : HasDerivAt (fun s : ℝ => (n : ℂ) / (s : ℂ)) (-(n : ℂ) / (r : ℂ) ^ 2) r := by
    have h := ((((hasDerivAt_id r).ofReal_comp).inv (ofReal_ne_zero.mpr hr.ne')).const_mul (n : ℂ))
    convert h using 1
    · funext s
      simp only [div_eq_mul_inv, id_eq, Pi.inv_apply]
    · simp [id_eq, div_eq_mul_inv]
  have hD : HasDerivAt (D n)
      ((-(n : ℂ) / (r : ℂ) ^ 2) * h n r + (n : ℂ) / r * D n r - (k : ℂ) * D (n + 1) r) r := by
    convert (hnr.mul (hw n)).sub ((hw (n + 1)).const_mul (k : ℂ)) using 1
    · funext s
      rfl
  have hR := sphericalH1_recurrence n (z := (k : ℂ) * r)
    (Or.inl (by simpa only [← ofReal_mul, ofReal_re] using mul_pos hk hr))
  change (r : ℂ) ^ 2 * deriv (deriv (h n)) r + 2 * r * deriv (h n) r +
    (((k : ℂ) * r) ^ 2 - (n : ℂ) * (n + 1)) * h n r = 0
  rw [hev.deriv_eq, hD.deriv, (hw n).deriv]
  simp only [D, h, sphericalH1RadialSlope, Nat.cast_add, Nat.cast_one, hR]
  have hk₀ : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field_simp [hk₀, hr₀]
  ring

open Gradient InnerProductSpace in
/-- Gradient norm, Laplacian and vanishing radial derivative of the polar cosine. -/
private theorem spherePolarCosine_geometry {p : SpherePoint} (hp : p ≠ 0) :
    ‖∇ spherePolarCosine p‖ ^ 2 = (1 - (spherePolarCosine p) ^ 2) / ‖p‖ ^ 2 ∧
      laplacian spherePolarCosine p = -2 * spherePolarCosine p / ‖p‖ ^ 2 ∧
      ⟪p, ∇ spherePolarCosine p⟫_ℝ = 0 := by
  let e : SpherePoint := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let r := ‖p‖
  have hr : 0 < r := norm_pos_iff.mpr hp
  have he (v : SpherePoint) : ⟪e, v⟫_ℝ = v 2 := by
    simp [e, EuclideanSpace.inner_single_left]
  have he' : ‖e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp [e]
  have hpolar : spherePolarCosine = fun v : SpherePoint => ⟪e, v⟫_ℝ * ‖v‖ ^ (-1 : ℝ) := by
    funext v
    rw [he, Real.rpow_neg_one]
    rfl
  have hg : HasGradientAt spherePolarCosine (r⁻¹ • e - (p 2 / r ^ 3) • p) p := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [hpolar]
    have heD : HasFDerivAt (fun v : SpherePoint => ⟪e, v⟫_ℝ) (toDual ℝ _ e) p :=
      (toDual ℝ _ e).hasFDerivAt
    have h := heD.mul (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hp)
    convert h using 1
    ext v
    simp only [map_sub, map_smul, add_apply, smul_apply, sub_apply, innerSL_apply_apply,
      toDual_apply_apply, smul_eq_mul, he, Real.rpow_neg_one]
    have hpow : ‖p‖ ^ ((-1 : ℝ) - 2) = (r ^ 3)⁻¹ := by
      rw [show (-1 : ℝ) - 2 = -(3 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg p)]
      exact congrArg Inv.inv (Real.rpow_natCast ‖p‖ 3)
    rw [hpow]
    change r⁻¹ * v 2 - (p 2 / r ^ 3) * ⟪p, v⟫_ℝ = _
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hg.gradient, norm_sub_sq_real, norm_smul, norm_smul]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, he', real_inner_smul_left,
      real_inner_smul_right, he, spherePolarCosine]
    change (r⁻¹) ^ 2 * 1 - 2 * (p 2 / r ^ 3 * (r⁻¹ * p 2)) +
      (p 2 / r ^ 3) ^ 2 * r ^ 2 = (1 - (p 2 / r) ^ 2) / r ^ 2
    field_simp [hr.ne']
    ring
  · rw [hpolar, TauCeti.laplacian_inner_mul_norm_rpow_of_ne e (-1) hp, he]
    have hd : Module.finrank ℝ SpherePoint = 3 := finrank_euclideanSpace_fin
    rw [hd]
    change (-1 : ℝ) * (-1 + 3) * p 2 * r ^ ((-1 : ℝ) - 2) =
      -2 * (⟪e, p⟫_ℝ * r ^ (-1 : ℝ)) / r ^ 2
    rw [he, Real.rpow_neg_one, show (-1 : ℝ) - 2 = -(3 : ℝ) by norm_num,
      Real.rpow_neg hr.le, show r ^ (3 : ℝ) = r ^ (3 : ℕ) from Real.rpow_natCast r 3]
    field_simp [hr.ne']
    ring
  · have hpe : ⟪p, e⟫_ℝ = p 2 := (real_inner_comm _ _).trans (he p)
    rw [hg.gradient, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hpe, real_inner_self_eq_norm_sq]
    change r⁻¹ * p 2 - (p 2 / r ^ 3) * r ^ 2 = 0
    field_simp [hr.ne']
    ring

open InnerProductSpace in
/-- Three-dimensional Laplacian of a complex-valued radial function off the origin. -/
private theorem laplacian_complex_radial {F : ℝ → ℂ} {p : SpherePoint} (hp : p ≠ 0)
    (hF : ContDiffAt ℝ 2 F ‖p‖) : laplacian (fun q : SpherePoint => F ‖q‖) p =
      deriv (deriv F) ‖p‖ + (2 / (‖p‖ : ℂ)) * deriv F ‖p‖ := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  have hq : ContDiffAt ℝ 2 (fun q : SpherePoint => F ‖q‖) p := hF.comp p (contDiffAt_norm ℝ hp)
  have hL : ContDiffAt ℝ 2 (ℓ ∘ F) ‖p‖ := ℓ.contDiff.contDiffAt.comp _ hF
  change (ℓ ∘ laplacian (fun q : SpherePoint => F ‖q‖)) p = _
  rw [← hq.laplacian_CLM_comp_left (l := ℓ)]
  change laplacian (fun q : SpherePoint => (ℓ ∘ F) ‖q‖) p = _
  rw [hL.laplacian_comp_norm hp]
  have h₁ : deriv (ℓ ∘ F) =ᶠ[𝓝 ‖p‖] (fun x => ℓ (deriv F x)) := by
    filter_upwards [hF.eventually (by norm_num)] with x hx
    exact (ℓ.hasFDerivAt.comp_hasDerivAt x (hx.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hF' : DifferentiableAt ℝ (deriv F) ‖p‖ :=
    (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ : deriv (fun x => ℓ (deriv F x)) ‖p‖ = ℓ (deriv (deriv F) ‖p‖) :=
    (ℓ.hasFDerivAt.comp_hasDerivAt ‖p‖ hF'.hasDerivAt).deriv
  rw [h₁.deriv_eq, h₁.eq_of_nhds, h₂, map_add]
  have hdim : Module.finrank ℝ SpherePoint = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  have hreal : (2 / (‖p‖ : ℂ)) = ((2 / ‖p‖ : ℝ) : ℂ) := by simp
  rw [hreal, ← Complex.real_smul, map_smul]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Legendre differential equation in the real angular variable. -/
private theorem legendre_real_equation (n : ℕ) (x : ℝ) :
    let P := fun s : ℝ => (legendrePolynomialP n s).re
    (1 - x ^ 2) * deriv (deriv P) x - 2 * x * deriv P x + n * (n + 1) * P x = 0 := by
  let P := fun s : ℝ => (legendrePolynomialP n s).re
  let L := legendrePolynomialP n
  have hL := (DLMF.Legendre.differentiable_legendrePolynomialP n).differentiableOn
    (s := (univ : Set ℂ))
  have h₁ : deriv P x = (deriv L (x : ℂ)).re := by
    simpa only [P, L, iteratedDeriv_one] using
      Complex.iteratedDeriv_re_comp_ofReal_of_differentiableOn isOpen_univ hL 1 (mem_univ (x : ℂ))
  have h₂ : deriv (deriv P) x = (deriv (deriv L) (x : ℂ)).re := by
    have h := Complex.iteratedDeriv_re_comp_ofReal_of_differentiableOn isOpen_univ hL (1 + 1)
      (mem_univ (x : ℂ))
    simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using h
  have ha : (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hb : (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) := by push_cast; rfl
  have hc : (n : ℂ) * (n + 1) = (((n : ℝ) * (n + 1) : ℝ) : ℂ) := by push_cast; rfl
  have h := congrArg Complex.re (legendre_differential_equation n (x : ℂ))
  rw [ha, hb, hc] at h
  simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at h
  change (1 - x ^ 2) * deriv (deriv P) x - 2 * x * deriv P x + n * (n + 1) * P x = 0
  rw [h₁, h₂]
  exact h

open Gradient InnerProductSpace in
/-- Each scattering summand solves the Helmholtz equation outside the unit sphere. -/
private theorem helmholtz_sphereScatteringTerm {k : ℝ} (hk : 0 < k) {p : SpherePoint}
    (hp : p ∈ sphereExterior) (n : ℕ) :
    laplacian (fun q : SpherePoint => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n) p +
      k ^ 2 * sphereScatteringTerm k ‖p‖ (spherePolarCosine p) n = 0 := by
  let r := ‖p‖
  have hr : 0 < r := zero_lt_one.trans (show 1 < ‖p‖ from hp)
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp hr.ne'
  have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  let P := fun x : ℝ => (legendrePolynomialP n x).re
  let H := fun s : ℝ => sphericalH1 n (k * s)
  let f := fun q : SpherePoint => P (spherePolarCosine q)
  let g := fun q : SpherePoint => H ‖q‖
  let A := -(legendreCoeff (fun x : ℝ => exp (I * k * x)) n / sphericalH1 n k)
  have hP : ContDiff ℝ 2 P := by
    have h : ContDiff ℝ 2 (fun x : ℝ => legendrePolynomialP n x) :=
      ((DLMF.Legendre.differentiable_legendrePolynomialP n).contDiff
        |>.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
    exact Complex.reCLM.contDiff.comp h
  have hH : ContDiffAt ℝ 2 H r := by
    let F := fun z : ℂ => sphericalH1 n (k * z)
    have hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
      intro z hz
      have hz' : 0 < ((k : ℂ) * z).re := by
        simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using
          mul_pos hk (show 0 < z.re from hz)
      have hc : DifferentiableAt ℂ (fun w : ℂ => k * w) z := by fun_prop
      have h := (hasDerivAt_sphericalH1_pos_re n hz').differentiableAt.comp z hc
      exact h.differentiableWithinAt
    have ha := hd.analyticOnNhd isOpen_positiveRealPart (r : ℂ) hr
    exact ((ha.contDiffAt (n := 2)).restrict_scalars ℝ).comp r Complex.ofRealCLM.contDiff.contDiffAt
  have hPC : ContDiffAt ℝ 2 P (spherePolarCosine p) := hP.contDiffAt
  have hμ : ContDiffAt ℝ 2 spherePolarCosine p :=
    (contDiffOn_spherePolarCosine.contDiffAt (isOpen_sphereExterior.mem_nhds hp)).of_le le_top
  have hf : ContDiffAt ℝ 2 f p := hPC.comp p hμ
  have hg : ContDiffAt ℝ 2 g p := hH.comp p (contDiffAt_norm ℝ hp₀)
  obtain ⟨hgrad, hLap, horth⟩ := spherePolarCosine_geometry hp₀
  have hdf : laplacian f p = -((n : ℝ) * (n + 1)) * f p / r ^ 2 := by
    have h := hPC.laplacian_comp hμ
    change laplacian f p = _ at h
    rw [h, hgrad, hLap]
    have hEq := legendre_real_equation n (spherePolarCosine p)
    change (1 - (spherePolarCosine p) ^ 2) * deriv (deriv P) (spherePolarCosine p) -
      2 * spherePolarCosine p * deriv P (spherePolarCosine p) + (n : ℝ) * (n + 1) * f p = 0 at hEq
    change deriv (deriv P) (spherePolarCosine p) * ((1 - (spherePolarCosine p) ^ 2) / r ^ 2) +
      deriv P (spherePolarCosine p) * (-2 * spherePolarCosine p / r ^ 2) = _
    field_simp [hr.ne']
    linear_combination hEq
  have hdg : laplacian g p = (((n : ℂ) * (n + 1)) / (r : ℂ) ^ 2 - k ^ 2) * g p := by
    rw [show laplacian g p = deriv (deriv H) r + (2 / (r : ℂ)) * deriv H r from
      laplacian_complex_radial hp₀ hH]
    have hEq := sphericalH1_radial_equation hk hr n
    change (r : ℂ) ^ 2 * deriv (deriv H) r + 2 * r * deriv H r +
      (((k : ℂ) * r) ^ 2 - (n : ℂ) * (n + 1)) * g p = 0 at hEq
    field_simp [hr₀]
    linear_combination hEq
  have hmix : fderiv ℝ g p (∇ f p) = 0 := by
    have hH' : HasDerivAt H (deriv H ‖p‖) ‖p‖ := (hH.differentiableAt (by norm_num)).hasDerivAt
    have hg' := hH'.hasFDerivAt.comp p (TauCeti.hasFDerivAt_norm_of_ne hp₀)
    have hgEq : fderiv ℝ g p = ((‖p‖⁻¹ • innerSL ℝ p).smulRight (deriv H r)) := by
      refine hg'.fderiv.trans ?_
      ext v
      rfl
    rw [hgEq, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply]
    have hz : ⟪p, ∇ f p⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_gradient_left]
      have hf' := (hPC.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt p
        (hμ.differentiableAt (by norm_num)).hasFDerivAt
      have hfEq : fderiv ℝ f p = deriv P (spherePolarCosine p) • fderiv ℝ spherePolarCosine p :=
        hf'.fderiv
      rw [hfEq, smul_apply, ← inner_gradient_left, real_inner_comm, horth, smul_zero]
    rw [hz, smul_zero, zero_smul]
  have hterm (q : SpherePoint) : sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n =
      A • (f q • g q) := by
    have hreal (x : ℝ) : (P x : ℂ) = legendrePolynomialP n x := by
      have h := congrArg Complex.im (conj_legendrePolynomialP n x)
      simp only [Complex.conj_im] at h
      apply Complex.ext (by simp [P])
      rw [ofReal_im]
      linarith
    rw [sphereScatteringTerm_factorization]
    simp only [A, f, g, Complex.real_smul, smul_eq_mul, hreal]
    ring
  let U := fun q : SpherePoint => f q • g q
  have hU : ContDiffAt ℝ 2 U p := hf.smul hg
  rw [show (fun q : SpherePoint => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n) =
      A • U from funext hterm, hterm p, InnerProductSpace.laplacian_smul A hU,
    show laplacian U p = f p • laplacian g p + (2 : ℝ) • fderiv ℝ g p (∇ f p) +
      laplacian f p • g p from hf.laplacian_fun_smul hg,
    hmix, hdg, hdf, smul_zero, add_zero]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- The Cartesian exterior field solves Helmholtz's equation,
Temme §10.3.2. -/
theorem helmholtz_sphereScatteredField {k : ℝ} (hk : 0 < k)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 < ‖p‖) :
    laplacian (fun q : EuclideanSpace ℝ (Fin 3) => sphereScatteredField k ‖q‖ (q 2 / ‖q‖)) p +
      k ^ 2 * sphereScatteredField k ‖p‖ (p 2 / ‖p‖) = 0 := by
  let f := fun (n : ℕ) (q : SpherePoint) => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n
  let w := fun q : SpherePoint => sphereScatteredField k ‖q‖ (spherePolarCosine q)
  change laplacian w p + k ^ 2 * w p = 0
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => SpherePoint) ℂ
  let trace : D →L[ℝ] ℂ := ∑ i : Fin 3,
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => SpherePoint) ℂ ![b i, b i]
  have htrace (g : SpherePoint → ℂ) : laplacian g p = trace (iteratedFDeriv ℝ 2 g p) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp only [trace, sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  obtain ⟨m, hm, hbound⟩ := exists_summable_bound_sphereScatteringTerm_iteratedFDeriv hk
    (isCompact_singleton (x := p)) (singleton_subset_iff.mpr hp) 2
  have hd : Summable (fun n => iteratedFDeriv ℝ 2 (f n) p) :=
    hm.of_norm_bounded fun n => hbound n p (mem_singleton p)
  have hLap : laplacian w p = ∑' n, laplacian (f n) p := by
    rw [htrace, iteratedFDeriv_sphereScatteredField_eq_tsum hk hp 2, trace.map_tsum hd]
    simp only [htrace]
  have hmode (n : ℕ) : laplacian (f n) p = -((k : ℂ) ^ 2) * f n p := by
    have h := helmholtz_sphereScatteringTerm hk hp n
    change laplacian (f n) p + (k : ℂ) ^ 2 * f n p = 0 at h
    linear_combination h
  rw [hLap, show w p = ∑' n, f n p by rfl]
  simp_rw [hmode, tsum_mul_left]
  ring

/-- Termwise differentiation of every order is locally uniform in the strict exterior,
Temme §10.3.2. -/
theorem tendstoLocallyUniformlyOn_sphereScattering_derivatives {k : ℝ}
    (hk : 0 < k) (j : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => iteratedFDeriv ℝ j (fun q : EuclideanSpace ℝ (Fin 3) =>
        ∑ n ∈ Finset.range N, sphereScatteringTerm k ‖q‖ (q 2 / ‖q‖) n))
      (iteratedFDeriv ℝ j (fun q : EuclideanSpace ℝ (Fin 3) =>
        sphereScatteredField k ‖q‖ (q 2 / ‖q‖)))
      atTop {q : EuclideanSpace ℝ (Fin 3) | 1 < ‖q‖} := by
  let f := fun (n : ℕ) (q : SpherePoint) => sphereScatteringTerm k ‖q‖ (spherePolarCosine q) n
  let w := fun q : SpherePoint => sphereScatteredField k ‖q‖ (spherePolarCosine q)
  change TendstoLocallyUniformlyOn
    (fun N => iteratedFDeriv ℝ j (fun q => ∑ n ∈ Finset.range N, f n q))
    (iteratedFDeriv ℝ j w) atTop sphereExterior
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_sphereExterior]
  intro K hKe hK
  obtain ⟨m, hm, hbound⟩ := exists_summable_bound_sphereScatteringTerm_iteratedFDeriv hk hK hKe j
  have hC := tendstoUniformlyOn_tsum_nat hm hbound
  refine (hC.congr_right (fun p hp => ?_)).congr (Eventually.of_forall fun N p hp => ?_)
  · exact (iteratedFDeriv_sphereScatteredField_eq_tsum hk (hKe hp) j).symm
  · symm
    apply iteratedFDeriv_fun_sum_apply
    exact fun n _ => ((contDiffOn_sphereScatteringTerm hk n).contDiffAt
      (isOpen_sphereExterior.mem_nhds (hKe hp))).of_le le_top

/-- The outgoing Sommerfeld condition holds uniformly in the polar direction,
Temme §10.3.2. -/
theorem sphereScatteredField_radiation {k : ℝ} (hk : 0 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 < R ∧ ∀ r ≥ R, ∀ μ ∈ Icc (-1 : ℝ) 1,
      ‖r * (deriv (fun s : ℝ => sphereScatteredField k s μ) r -
        I * k * sphereScatteredField k r μ)‖ < ε := by
  let c := legendreCoeff (fun x : ℝ => exp (I * k * x))
  let H := fun n : ℕ => fun r : ℝ => sphericalH1 n (k * r)
  let W := fun n : ℕ => ‖c n / sphericalH1 n k‖
  let B := fun n : ℕ => 3 * (n : ℝ) + 1 + 2 * k
  let M := fun n : ℕ => B n * ‖c n‖
  let R := fun r : ℝ => fun n : ℕ =>
    W n * ‖(r : ℂ) * (sphericalH1RadialSlope k r n - I * k * H n r)‖
  have hB (n : ℕ) : 0 ≤ B n := by dsimp only [B]; positivity
  have hM : Summable M := by
    have h₀ := Real.summable_pow_div_factorial k
    have h₁ : Summable (fun n : ℕ => (n : ℝ) * k ^ n / n.factorial) := by
      simpa only [pow_one] using Real.summable_nat_pow_mul_pow_div_factorial 1 hk.le
    have h₂ := Real.summable_nat_pow_mul_pow_div_factorial 2 hk.le
    have hs : Summable (fun n : ℕ => B n * (2 * (2 * (n : ℝ) + 1) * k ^ n / n.factorial)) := by
      convert ((h₂.mul_left 12).add (h₁.mul_left (10 + 8 * k))).add
        (h₀.mul_left (2 + 4 * k)) using 1
      funext n
      dsimp only [B]
      ring
    have hcoef (n : ℕ) : ‖c n‖ ≤ 2 * (2 * (n : ℝ) + 1) * k ^ n / n.factorial := by
      simpa only [c, abs_of_pos hk] using norm_legendreCoeff_exp_le k n
    exact hs.of_nonneg_of_le (fun n => mul_nonneg (hB n) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (hcoef n) (hB n))
  have hw (n : ℕ) : W n * (B n * ‖sphericalH1 n k‖) = M n := by
    dsimp only [W, M]
    rw [norm_div]
    field_simp [norm_ne_zero_iff.mpr (sphericalH1_ne_zero hk n)]
  have hR {r : ℝ} (hr : 1 ≤ r) (n : ℕ) : R r n ≤ M n := by
    exact (mul_le_mul_of_nonneg_left (scaled_norm_sphericalH1_radial_radiation_le hk hr n)
      (norm_nonneg _)).trans_eq (hw n)
  have hlim (n : ℕ) : Tendsto (fun r : ℝ => R r n) atTop (𝓝 0) := by
    have ht := ((tendsto_norm_sphericalH1_radiation n).comp
      ((tendsto_const_mul_atTop_of_pos hk).2 tendsto_id)).const_mul (W n)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply, id_eq, R, H]
    congr 2
    rw [sphericalH1RadialSlope, ofReal_mul]
    have hk₀ : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    field_simp [hk₀, hr₀]
  have hT : Tendsto (fun r : ℝ => ∑' n, R r n) atTop (𝓝 0) := by
    have hbound : ∀ᶠ r : ℝ in atTop, ∀ n : ℕ, ‖R r n‖ ≤ M n := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr n
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hR hr n
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hM hlim hbound
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hT.eventually_lt_const hε)
  refine ⟨max L 2, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _), ?_⟩
  intro r hr μ hμ
  have hr' : 1 < r := (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_right _ _).trans hr)
  let A := fun n : ℕ => -(c n / sphericalH1 n k) * legendrePolynomialP n μ
  let d := fun (n : ℕ) (s : ℝ) => A n * sphericalH1RadialSlope k s n
  have hA (n : ℕ) : ‖A n‖ ≤ W n := by
    dsimp only [A]
    rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_legendrePolynomialP_le_one n (abs_le.mpr hμ))
  have hf (n : ℕ) (s : ℝ) : sphereScatteringTerm k s μ n = A n * H n s := by
    simp only [A, H, c, legendreCoeff_exp_eq_sphericalJ, sphereScatteringTerm_def]
    ring
  have hd (n : ℕ) (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) :
      HasDerivAt (fun v : ℝ => sphereScatteringTerm k v μ n) (d n s) s := by
    have h := (hasDerivAt_sphericalH1_radial hk (zero_lt_one.trans hs) n).const_mul (A n)
    simpa only [hf] using h
  have hdb (n : ℕ) (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) : ‖d n s‖ ≤ M n := by
    have hs' : 1 ≤ s := le_of_lt hs
    have hDs : ‖sphericalH1RadialSlope k s n‖ ≤ B n * ‖sphericalH1 n k‖ := by
      calc
        _ ≤ s * ‖sphericalH1RadialSlope k s n‖ := le_mul_of_one_le_left (norm_nonneg _) hs'
        _ ≤ (3 * (n : ℝ) + 1 + k) * ‖sphericalH1 n k‖ :=
          scaled_norm_sphericalH1_radialSlope_le hk hs' n
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg _)
    dsimp only [d]
    rw [norm_mul]
    exact (mul_le_mul (hA n) hDs (norm_nonneg _) (norm_nonneg _)).trans_eq (hw n)
  have hDeriv : deriv (fun s : ℝ => sphereScatteredField k s μ) r = ∑' n, d n r := by
    exact (hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioi
      (convex_Ioi (1 : ℝ)).isPreconnected hd hdb (y₀ := (2 : ℝ)) (by norm_num)
      (summable_sphereScatteringTerm hk (by norm_num) hμ) hr').deriv
  have hdsum : Summable (fun n : ℕ => d n r) := hM.of_norm_bounded fun n => hdb n r hr'
  have hfsum := summable_sphereScatteringTerm hk hr'.le hμ
  have hsum : (r : ℂ) * (deriv (fun s : ℝ => sphereScatteredField k s μ) r -
      I * k * sphereScatteredField k r μ) =
        ∑' n, (r : ℂ) * (d n r - I * k * sphereScatteringTerm k r μ n) := by
    rw [hDeriv, sphereScatteredField_def, ← tsum_mul_left, ← hdsum.tsum_sub (hfsum.mul_left _),
      tsum_mul_left]
  let q := fun n : ℕ => (r : ℂ) * (d n r - I * k * sphereScatteringTerm k r μ n)
  have hq (n : ℕ) : ‖q n‖ ≤ R r n := by
    have he : q n = A n * ((r : ℂ) * (sphericalH1RadialSlope k r n - I * k * H n r)) := by
      simp only [q, d, hf]
      ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)
  have hqsum : Summable (fun n : ℕ => ‖q n‖) := hM.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (hq n).trans (hR hr'.le n))
  have hRsum : Summable (R r) := hM.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hR hr'.le)
  rw [hsum]
  exact ((norm_tsum_le_tsum_norm hqsum).trans (hqsum.tsum_le_tsum hq hRsum)).trans_lt
    (hL r ((le_max_left _ _).trans hr))

end DLMF.WaveEquation
