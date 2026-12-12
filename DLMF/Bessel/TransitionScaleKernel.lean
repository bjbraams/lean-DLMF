/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Airy.Scorer.Expansions
import DLMFMathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cubic saddle bounds for the Bessel transition

Near the origin, the phase in Schläfli's integral differs from its cubic
approximation by a fifth-order remainder. The rays with angles `±π/3` make
the cubic negative real. Radial scaling bounds the integrated error
uniformly for the transition parameter in a bounded set.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

namespace DLMF.Bessel.TransitionScale

/-- The exponent in Schläfli's integral at argument `m³ + a*m`. -/
@[expose] def exponent (m : ℝ) (a u : ℂ) : ℂ :=
  (m : ℂ) ^ 3 * (sinh u - u) + a * m * sinh u

/-- The cubic approximation to the exponent at the saddle. -/
@[expose] def cubicExponent (m : ℝ) (a u : ℂ) : ℂ :=
  (m : ℂ) ^ 3 * u ^ 3 / 6 + a * m * u

/-- The odd Taylor expansion of the hyperbolic sine has fifth-order error. -/
private theorem norm_sinh_sub_cubic_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sinh u - u - u ^ 3 / 6‖ ≤ ‖u‖ ^ 5 := by
  let P (v : ℂ) := 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24
  let E (v : ℂ) := exp v - P v
  have hb (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖E v‖ ≤ ‖v‖ ^ 5 / 100 := by
    have h := Complex.exp_bound hv (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    convert h using 1
    ring
  have he : sinh u - u - u ^ 3 / 6 = (E u - E (-u)) / 2 := by
    rw [Complex.sinh]
    dsimp only [E, P]
    ring
  rw [he, norm_div]
  norm_num
  have hh := norm_sub_le (E u) (E (-u))
  have hm := hb (-u) (by simpa using hu)
  rw [norm_neg] at hm
  linarith [hb u hu, pow_nonneg (norm_nonneg u) 5]

/-- Cubic error in the linear approximation to sinh near zero. -/
private theorem norm_sinh_sub_self_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    ‖sinh u - u‖ ≤ ‖u‖ ^ 3 := by
  have h := norm_add_le (sinh u - u - u ^ 3 / 6) (u ^ 3 / 6)
  rw [sub_add_cancel, norm_div, norm_pow] at h
  norm_num at h
  have hb := norm_sinh_sub_cubic_le (by linarith : ‖u‖ ≤ 1)
  have hc : ‖u‖ ^ 2 ≤ 1 / 16 := by
    calc
      _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      _ = _ := by norm_num
  have hp := mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg u) 3)
  nlinarith [pow_nonneg (norm_nonneg u) 3]

/-- Linear bound for sinh on the disk of radius one quarter. -/
private theorem norm_sinh_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : ‖sinh u‖ ≤ 2 * ‖u‖ := by
  have h := norm_add_le (sinh u - u) u
  rw [sub_add_cancel] at h
  have hp := mul_le_mul_of_nonneg_right
    (show ‖u‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg u]) (norm_nonneg u)
  nlinarith [norm_sinh_sub_self_le hu]

/-- The norm on a ray equals its nonnegative radial parameter. -/
private theorem norm_rayPoint (θ r : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- On the saddle rays the real phase has a negative cubic bound. -/
theorem re_sinh_sub_self_ray_le {θ r : ℝ} (hθ : exp (3 * ((θ : ℂ) * I)) = -1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 4) :
    (sinh ((r : ℂ) * exp (θ * I)) - (r : ℂ) * exp (θ * I)).re ≤ -r ^ 3 / 12 := by
  let u := (r : ℂ) * exp (θ * I)
  have hun : ‖u‖ = r := norm_rayPoint θ r hr
  have hU : u ^ 3 = -((r : ℂ) ^ 3) := by
    dsimp only [u]
    rw [mul_pow, ← exp_nat_mul]
    norm_num at hθ ⊢
    rw [hθ, mul_neg_one]
  have hb := norm_sinh_sub_cubic_le (by rw [hun]; linarith : ‖u‖ ≤ 1)
  have hre := (re_le_norm (sinh u - u - u ^ 3 / 6)).trans hb
  rw [sub_re, div_ofNat_re, hU, neg_re, ← ofReal_pow, ofReal_re, hun] at hre
  have hsmall : r ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg r]
  have hp := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr 3)
  change (sinh u - u).re ≤ _
  nlinarith [pow_nonneg hr 3]

/-- Local error of the cubic exponent approximation. -/
private theorem norm_exponent_sub_cubicExponent_le {m A : ℝ} {a u : ℂ} (hm : 0 ≤ m)
    (ha : ‖a‖ ≤ A) (hu : ‖u‖ ≤ 1 / 4) :
    ‖exponent m a u - cubicExponent m a u‖ ≤
      m ^ 3 * ‖u‖ ^ 5 + A * m * ‖u‖ ^ 3 := by
  have he : exponent m a u - cubicExponent m a u =
      (m : ℂ) ^ 3 * (sinh u - u - u ^ 3 / 6) + a * m * (sinh u - u) := by
    unfold exponent cubicExponent
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hm]
  have hA := (norm_nonneg a).trans ha
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_sinh_sub_cubic_le (by linarith))
    (pow_nonneg hm 3)) (mul_le_mul (mul_le_mul_of_nonneg_right ha hm)
      (norm_sinh_sub_self_le hu) (norm_nonneg _) (mul_nonneg hA hm))

/-- Real part estimate on rays where the cubic term is negative. -/
private theorem re_exponent_ray_le {θ r m A : ℝ} {a : ℂ}
    (hθ : exp (3 * ((θ : ℂ) * I)) = -1) (hm : 0 ≤ m) (ha : ‖a‖ ≤ A)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 4) :
    (exponent m a (r * exp (θ * I))).re ≤ -(m * r) ^ 3 / 12 + 2 * A * (m * r) := by
  let u := (r : ℂ) * exp (θ * I)
  have hun : ‖u‖ = r := norm_rayPoint θ r hr
  have hu : ‖u‖ ≤ 1 / 4 := hun.symm ▸ hr₁
  have hb : (a * m * sinh u).re ≤ 2 * A * (m * r) := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hm]
    calc
      _ ≤ A * m * (2 * ‖u‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha hm) (norm_sinh_le hu)
          (norm_nonneg _) (mul_nonneg ((norm_nonneg a).trans ha) hm)
      _ = _ := by rw [hun]; ring
  have h := mul_le_mul_of_nonneg_left (re_sinh_sub_self_ray_le hθ hr hr₁) (pow_nonneg hm 3)
  rw [exponent, add_re, ← ofReal_pow, re_ofReal_mul]
  change m ^ 3 * (sinh u - u).re + (a * m * sinh u).re ≤ _
  calc
    _ ≤ m ^ 3 * (-r ^ 3 / 12) + 2 * A * (m * r) := add_le_add h hb
    _ = _ := by ring

/-- The model cubic has the same negative real direction on the two saddle rays. -/
theorem re_cubicExponent_ray_le {θ r m A : ℝ} {a : ℂ}
    (hθ : exp (3 * ((θ : ℂ) * I)) = -1) (hm : 0 ≤ m) (ha : ‖a‖ ≤ A)
    (hr : 0 ≤ r) :
    (cubicExponent m a (r * exp (θ * I))).re ≤ -(m * r) ^ 3 / 6 + A * (m * r) := by
  let u := (r : ℂ) * exp (θ * I)
  have hun : ‖u‖ = r := norm_rayPoint θ r hr
  have hU : u ^ 3 = -((r : ℂ) ^ 3) := by
    dsimp only [u]
    rw [mul_pow, ← exp_nat_mul]
    norm_num at hθ ⊢
    rw [hθ, mul_neg_one]
  have hb : (a * m * u).re ≤ A * (m * r) := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hm, hun, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hm) hr
  rw [cubicExponent, add_re, show ((r : ℂ) * exp (θ * I)) ^ 3 = _ from hU,
    ← ofReal_pow, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul, div_ofNat_re, ofReal_re]
  calc
    _ ≤ m ^ 3 * -(r ^ 3) / 6 + A * (m * r) := add_le_add le_rfl hb
    _ = _ := by ring

/-- Error of the cubic approximation to the exponential along descent rays. -/
private theorem norm_exp_exponent_sub_exp_cubicExponent_le {θ r m A : ℝ} {a : ℂ}
    (hθ : exp (3 * ((θ : ℂ) * I)) = -1) (hm : 0 < m) (ha : ‖a‖ ≤ A)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 4) :
    let u := (r : ℂ) * exp (θ * I)
    ‖exp (exponent m a u) - exp (cubicExponent m a u)‖ ≤
      ((m * r) ^ 5 + A * (m * r) ^ 3) *
        Real.exp (2 * A * (m * r) - (m * r) ^ 3 / 12) / m ^ 2 := by
  intro u
  have hA := (norm_nonneg a).trans ha
  have hu : ‖u‖ = r := norm_rayPoint θ r hr
  have he := norm_exponent_sub_cubicExponent_le hm.le ha (hu.symm ▸ hr₁)
  rw [hu] at he
  have hre := re_exponent_ray_le hθ hm.le ha hr hr₁
  have hc := re_cubicExponent_ray_le hθ hm.le ha hr
  have hM : max (exponent m a u).re (cubicExponent m a u).re ≤
      2 * A * (m * r) - (m * r) ^ 3 / 12 := by
    have hp := pow_nonneg (mul_nonneg hm.le hr) 3
    have hp' := mul_nonneg hA (mul_nonneg hm.le hr)
    exact max_le (by linarith only [hre]) (hc.trans (by linarith only [hp, hp']))
  calc
    _ ≤ ‖exponent m a u - cubicExponent m a u‖ *
        Real.exp (max (exponent m a u).re (cubicExponent m a u).re) :=
      norm_exp_sub_exp_le _ _
    _ ≤ (m ^ 3 * r ^ 5 + A * m * r ^ 3) *
        Real.exp (2 * A * (m * r) - (m * r) ^ 3 / 12) :=
      mul_le_mul he (Real.exp_le_exp.mpr hM) (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp [hm.ne']

/-- Polynomial moments of the cubic kernel are absolutely integrable on the saddle rays. -/
theorem integrableOn_cubicRay_pow {θ m A : ℝ} (hθ : exp (3 * ((θ : ℂ) * I)) = -1)
    (hm : 0 < m) {a : ℂ} (ha : ‖a‖ ≤ A) (n : ℕ) :
    IntegrableOn (fun r : ℝ => exp (θ * I) * ((r : ℂ) * exp (θ * I)) ^ n *
      exp (cubicExponent m a (r * exp (θ * I)))) (Ioi 0) := by
  let M (s : ℝ) := s ^ n * Real.exp (A * s - s ^ 3 / 6)
  have hM : IntegrableOn M (Ioi 0) := by
    refine (DLMF.Airy.ScorerExpansions.integrableOn_pow_exp n (-A)
      (b := 1 / 6) (by norm_num)).congr_fun ?_ measurableSet_Ioi
    intro s _
    have he : -(-A) * s - 1 / 6 * s ^ 3 = A * s - s ^ 3 / 6 := by ring
    simp only [M, he]
  have hi : IntegrableOn (fun r : ℝ => M (m * r) / m ^ n) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff M 0 hm).mpr (by simpa using hM)).div_const _
  refine hi.mono' (Continuous.aestronglyMeasurable (by unfold cubicExponent; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_rayPoint θ r hr.le,
    norm_exp]
  calc
    _ ≤ r ^ n * Real.exp (A * (m * r) - (m * r) ^ 3 / 6) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
      apply Real.exp_le_exp.mpr
      simpa only [sub_eq_add_neg, add_comm, neg_div] using
        re_cubicExponent_ray_le hθ hm.le ha hr.le
    _ = _ := by dsimp only [M]; field_simp [hm.ne']; rw [mul_pow, mul_comm]

/-- Integrability of the cubic model on a descent ray. -/
private theorem integrableOn_cubicRay {θ m A : ℝ} (hθ : exp (3 * ((θ : ℂ) * I)) = -1)
    (hm : 0 < m) {a : ℂ} (ha : ‖a‖ ≤ A) :
    IntegrableOn (fun r : ℝ => exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I))))
      (Ioi 0) := by
  simpa only [pow_zero, mul_one] using integrableOn_cubicRay_pow hθ hm ha 0

/-- Bound the integral difference using local and tail majorants. -/
private theorem norm_integral_ray_sub_le {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (N : ℕ)
    {B T : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0)) (hT : IntegrableOn T (Ioi 0))
    (hBc : Continuous B) (hBn : ∀ s ≥ 0, 0 ≤ B s) (hTn : ∀ s ≥ 0, 0 ≤ T s)
    {E F : ℝ → ℂ} (hEc : Continuous E) (hFc : Continuous F)
    (hF : IntegrableOn F (Ioi 0))
    (hlocal : ∀ r ∈ Ioc (0 : ℝ) ε, ‖E r - F r‖ ≤ B (m * r) / m ^ N)
    (htail : ∀ r ∈ Ioi ε, ‖F r‖ ≤ T (m * r) / (m * ε) ^ N) :
    ‖(∫ r in (0 : ℝ)..ε, E r) - ∫ r in Ioi (0 : ℝ), F r‖ ≤
      ((∫ s in Ioi (0 : ℝ), B s) + (∫ s in Ioi (0 : ℝ), T s) / ε ^ N) / m ^ (N + 1) := by
  let CB : ℝ := ∫ s in Ioi (0 : ℝ), B s
  let CT : ℝ := ∫ s in Ioi (0 : ℝ), T s
  have hBcm : Continuous (fun r : ℝ => B (m * r) / m ^ N) :=
    (hBc.comp (by fun_prop)).div_const _
  have hloc : ‖(∫ r in (0 : ℝ)..ε, E r) - ∫ r in (0 : ℝ)..ε, F r‖ ≤ CB / m ^ (N + 1) := by
    rw [← intervalIntegral.integral_sub (hEc.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _)]
    calc
      _ ≤ ∫ r in (0 : ℝ)..ε, B (m * r) / m ^ N :=
        intervalIntegral.norm_integral_le_of_norm_le hε.le (ae_of_all _ hlocal)
          (hBcm.intervalIntegrable _ _)
      _ = (∫ s in (0 : ℝ)..m * ε, B s) / m ^ (N + 1) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left B hm.ne',
          mul_zero, smul_eq_mul, pow_succ]
        field_simp [hm.ne']
      _ ≤ CB / m ^ (N + 1) := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hm.le _)
        rw [intervalIntegral.integral_of_le (mul_nonneg hm.le hε.le)]
        exact setIntegral_mono_set hB
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => hBn s hs.le))
          (ae_of_all _ Ioc_subset_Ioi_self)
  have ht : ‖∫ r in Ioi ε, F r‖ ≤ CT / (m ^ (N + 1) * ε ^ N) := by
    have hi0 := hT.mono_set (Ioi_subset_Ioi (mul_nonneg hm.le hε.le))
    have hi : IntegrableOn (fun r : ℝ => T (m * r) / (m * ε) ^ N) (Ioi ε) :=
      ((integrableOn_Ioi_comp_mul_left_iff T ε hm).mpr hi0).div_const _
    calc
      _ ≤ ∫ r in Ioi ε, T (m * r) / (m * ε) ^ N :=
        norm_integral_le_of_norm_le hi
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ htail))
      _ = (∫ s in Ioi (m * ε), T s) / (m ^ (N + 1) * ε ^ N) := by
        rw [integral_div, integral_comp_mul_left_Ioi T ε hm, smul_eq_mul, mul_pow, pow_succ]
        field_simp [hm.ne', hε.ne']
      _ ≤ CT / (m ^ (N + 1) * ε ^ N) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact setIntegral_mono_set hT
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => hTn s hs.le))
          (ae_of_all _ (Ioi_subset_Ioi (by positivity)))
  have hsplit : (∫ r in Ioi (0 : ℝ), F r) =
      (∫ r in (0 : ℝ)..ε, F r) + ∫ r in Ioi ε, F r := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hε.le)),
      ← intervalIntegral.integral_of_le hε.le]
  rw [hsplit, ← sub_sub]
  calc
    _ ≤ ‖(∫ r in (0 : ℝ)..ε, E r) - ∫ r in (0 : ℝ)..ε, F r‖ + ‖∫ r in Ioi ε, F r‖ :=
      norm_sub_le _ _
    _ ≤ CB / m ^ (N + 1) + CT / (m ^ (N + 1) * ε ^ N) := add_le_add hloc ht
    _ = (CB + CT / ε ^ N) / m ^ (N + 1) := by
      field_simp [hm.ne', hε.ne']

/-- A truncated Schläfli saddle ray differs from the full model cubic ray by at most
a constant times `m⁻³`, uniformly for bounded `a`. -/
theorem exists_norm_integral_exponent_ray_sub_cubic_le {A ε : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ), 0 < m → ∀ (a : ℂ), ‖a‖ ≤ A →
      ∀ (θ : ℝ), exp (3 * ((θ : ℂ) * I)) = -1 →
        ‖(∫ r in (0 : ℝ)..ε, exp (θ * I) * exp (exponent m a (r * exp (θ * I)))) -
          ∫ r in Ioi (0 : ℝ), exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I)))‖ ≤
            C / m ^ 3 := by
  let B (s : ℝ) := (s ^ 5 + A * s ^ 3) * Real.exp (2 * A * s - s ^ 3 / 12)
  let T (s : ℝ) := s ^ 2 * Real.exp (A * s - s ^ 3 / 6)
  have hB : IntegrableOn B (Ioi 0) := by
    let h (n : ℕ) := DLMF.Airy.ScorerExpansions.integrableOn_pow_exp n (-(2 * A))
      (b := 1 / 12) (by norm_num)
    refine IntegrableOn.congr_fun ((h 5).add ((h 3).const_mul A)) ?_ measurableSet_Ioi
    intro s _
    have he : -(-(2 * A)) * s - (1 / 12) * s ^ 3 = 2 * A * s - s ^ 3 / 12 := by ring
    simp only [B, Pi.add_apply, he, add_mul, mul_assoc]
  have hT : IntegrableOn T (Ioi 0) := by
    simpa [T, neg_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      DLMF.Airy.ScorerExpansions.integrableOn_pow_exp 2 (-A) (b := 1 / 6) (by norm_num)
  have hBn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ B s := by unfold B; positivity
  have hTn {s : ℝ} (_hs : 0 ≤ s) : 0 ≤ T s := by unfold T; positivity
  let CB : ℝ := ∫ s in Ioi (0 : ℝ), B s
  let CT : ℝ := ∫ s in Ioi (0 : ℝ), T s
  have hCB : 0 ≤ CB := setIntegral_nonneg measurableSet_Ioi fun _ hs => hBn hs.le
  have hCT : 0 ≤ CT := setIntegral_nonneg measurableSet_Ioi fun _ hs => hTn hs.le
  refine ⟨CB + CT / ε ^ 2 + 1, by positivity, ?_⟩
  intro m hm a ha θ hθ
  let E (r : ℝ) := exp (θ * I) * exp (exponent m a (r * exp (θ * I)))
  let F (r : ℝ) := exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I)))
  have hEc : Continuous E := by unfold E exponent; fun_prop
  have hFc : Continuous F := by unfold F cubicExponent; fun_prop
  have hF := integrableOn_cubicRay hθ hm ha
  have hl (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) ε) : ‖E r - F r‖ ≤ B (m * r) / m ^ 2 := by
    dsimp only [E, F]
    rw [← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact norm_exp_exponent_sub_exp_cubicExponent_le hθ hm ha hr.1.le (hr.2.trans hε')
  have ht (r : ℝ) (hr : r ∈ Ioi ε) : ‖F r‖ ≤ T (m * r) / (m * ε) ^ 2 := by
    dsimp only [F]
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp]
    have hr' := hε.trans hr
    have he := re_cubicExponent_ray_le hθ hm.le ha hr'.le
    have hb : (m * ε) ^ 2 ≤ (m * r) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hm.le hε.le) (mul_le_mul_of_nonneg_left hr.le hm.le) 2
    calc
      _ ≤ Real.exp (A * (m * r) - (m * r) ^ 3 / 6) :=
        Real.exp_le_exp.mpr (he.trans_eq (by ring))
      _ ≤ T (m * r) / (m * ε) ^ 2 := by
        dsimp only [T]
        rw [le_div_iff₀ (by positivity), mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have hBc : Continuous B := by unfold B; fun_prop
  refine (norm_integral_ray_sub_le hm hε 2 hB hT hBc
    (fun _ hs => hBn hs) (fun _ hs => hTn hs) hEc hFc hF hl ht).trans ?_
  exact div_le_div_of_nonneg_right (by dsimp only [CB, CT]; linarith) (pow_nonneg hm.le 3)

/-- The first correction to the cubic Schläfli exponent. -/
@[expose] def quinticCorrection (m : ℝ) (a u : ℂ) : ℂ :=
  (m : ℂ) ^ 3 * u ^ 5 / 120 + a * m * u ^ 3 / 6

/-- Seventh-order remainder of the quintic expansion of sinh. -/
private theorem norm_sinh_sub_quintic_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sinh u - u - u ^ 3 / 6 - u ^ 5 / 120‖ ≤ ‖u‖ ^ 7 := by
  let P (v : ℂ) := 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720
  let E (v : ℂ) := exp v - P v
  have hb (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖E v‖ ≤ ‖v‖ ^ 7 / 4410 := by
    have h := Complex.exp_bound hv (n := 7) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    convert h using 1
    ring
  have he : sinh u - u - u ^ 3 / 6 - u ^ 5 / 120 = (E u - E (-u)) / 2 := by
    rw [Complex.sinh]
    dsimp only [E, P]
    ring
  rw [he, norm_div]
  norm_num
  have hh := norm_sub_le (E u) (E (-u))
  have hm := hb (-u) (by simpa using hu)
  rw [norm_neg] at hm
  linarith [hb u hu, pow_nonneg (norm_nonneg u) 7]

/-- Quadratic error bound for linearizing the complex exponential. -/
private theorem norm_exp_sub_exp_sub_linear_le (z w : ℂ) :
    ‖exp z - exp w - exp w * (z - w)‖ ≤ ‖z - w‖ ^ 2 * Real.exp (max z.re w.re) := by
  let M := max z.re w.re
  let S := Metric.closedBall w ‖z - w‖ ∩ {u : ℂ | u.re ≤ M}
  let F (u : ℂ) := exp u - exp w * (u - w)
  have hS : Convex ℝ S := (convex_closedBall w _).inter
    (convex_halfSpace_le (f := re) (by exact reLm.isLinear) M)
  have hw : w ∈ S := ⟨by rw [Metric.mem_closedBall, dist_self]; positivity,
    show w.re ≤ M from le_max_right z.re w.re⟩
  have hz : z ∈ S := ⟨by rw [Metric.mem_closedBall, dist_eq_norm],
    show z.re ≤ M from le_max_left z.re w.re⟩
  have hd (u : ℂ) : HasDerivAt F (exp u - exp w) u := by
    change HasDerivAt (exp - fun y : ℂ => exp w * (y - w)) _ _
    simpa only [id_eq, mul_one] using!
      (hasDerivAt_exp u).sub (((hasDerivAt_id u).sub_const w).const_mul (exp w))
  have hb (u : ℂ) (hu : u ∈ S) : ‖deriv F u‖ ≤ ‖z - w‖ * Real.exp M := by
    rw [(hd u).deriv]
    have hn : ‖u - w‖ ≤ ‖z - w‖ := by
      have hh := hu.1
      rwa [Metric.mem_closedBall, dist_eq_norm] at hh
    exact (norm_exp_sub_exp_le _ _).trans
      (mul_le_mul hn (Real.exp_le_exp.mpr (max_le hu.2 (le_max_right _ _)))
        (by positivity) (norm_nonneg _))
  have h := hS.norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hd u).differentiableAt) hb hw hz
  have hf : F z - F w = exp z - exp w - exp w * (z - w) := by
    simp only [F, sub_self, mul_zero, sub_zero]
    ring
  rw [hf] at h
  exact h.trans_eq (by dsimp only [M]; ring)

/-- Exponent remainder after including the quintic correction. -/
private theorem norm_exponent_sub_model_le {m A : ℝ} {a u : ℂ} (hm : 0 ≤ m)
    (ha : ‖a‖ ≤ A) (hu : ‖u‖ ≤ 1) :
    ‖exponent m a u - cubicExponent m a u - quinticCorrection m a u‖ ≤
      m ^ 3 * ‖u‖ ^ 7 + A * m * ‖u‖ ^ 5 := by
  have he : exponent m a u - cubicExponent m a u - quinticCorrection m a u =
      (m : ℂ) ^ 3 * (sinh u - u - u ^ 3 / 6 - u ^ 5 / 120) +
        a * m * (sinh u - u - u ^ 3 / 6) := by
    unfold exponent cubicExponent quinticCorrection
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hm]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_sinh_sub_quintic_le hu)
    (pow_nonneg hm 3)) (mul_le_mul (mul_le_mul_of_nonneg_right ha hm)
      (norm_sinh_sub_cubic_le hu) (norm_nonneg _) (mul_nonneg ((norm_nonneg a).trans ha) hm))

/-- Polynomial majorant for the quintic correction. -/
private theorem norm_quinticCorrection_le {m A : ℝ} {a u : ℂ} (hm : 0 ≤ m) (ha : ‖a‖ ≤ A) :
    ‖quinticCorrection m a u‖ ≤ m ^ 3 * ‖u‖ ^ 5 + A * m * ‖u‖ ^ 3 := by
  unfold quinticCorrection
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hm, norm_ofNat]
  refine add_le_add (div_le_self (by positivity) (by norm_num)) ?_
  exact (div_le_self (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hm) (by positivity))

/-- Exponential error on a descent ray after the quintic correction. -/
private theorem norm_exp_exponent_sub_quintic_model_le {θ r m A : ℝ} {a : ℂ}
    (hθ : exp (3 * ((θ : ℂ) * I)) = -1) (hm : 0 < m) (ha : ‖a‖ ≤ A)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 4) :
    let u := (r : ℂ) * exp (θ * I)
    let s := m * r
    ‖exp (exponent m a u) - exp (cubicExponent m a u) * (1 + quinticCorrection m a u)‖ ≤
      ((s ^ 5 + A * s ^ 3) ^ 2 + s ^ 7 + A * s ^ 5) *
        Real.exp (2 * A * s - s ^ 3 / 12) / m ^ 4 := by
  intro u s
  let E := exponent m a u
  let C := cubicExponent m a u
  let Q := quinticCorrection m a u
  have hA := (norm_nonneg a).trans ha
  have hu : ‖u‖ = r := norm_rayPoint θ r hr
  have he := norm_exponent_sub_cubicExponent_le hm.le ha (hu.symm ▸ hr₁)
  have hd := norm_exponent_sub_model_le hm.le ha (by rw [hu]; linarith : ‖u‖ ≤ 1)
  rw [hu] at he hd
  have hre := re_exponent_ray_le hθ hm.le ha hr hr₁
  have hc := re_cubicExponent_ray_le hθ hm.le ha hr
  have hM : max E.re C.re ≤ 2 * A * s - s ^ 3 / 12 := by
    have hp := pow_nonneg (mul_nonneg hm.le hr) 3
    have hs := mul_nonneg hA (mul_nonneg hm.le hr)
    exact max_le (by linarith only [hre]) (hc.trans (by linarith only [hp, hs]))
  change ‖exp E - exp C * (1 + Q)‖ ≤ _
  rw [show exp E - exp C * (1 + Q) =
    (exp E - exp C - exp C * (E - C)) + exp C * (E - C - Q) by ring]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖E - C‖ ^ 2 * Real.exp (max E.re C.re) +
        Real.exp C.re * ‖E - C - Q‖ := by
      rw [norm_mul, norm_exp]
      exact add_le_add (norm_exp_sub_exp_sub_linear_le E C) le_rfl
    _ ≤ (m ^ 3 * r ^ 5 + A * m * r ^ 3) ^ 2 * Real.exp (2 * A * s - s ^ 3 / 12) +
        Real.exp (2 * A * s - s ^ 3 / 12) * (m ^ 3 * r ^ 7 + A * m * r ^ 5) :=
      add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he 2)
        (Real.exp_le_exp.mpr hM) (by positivity) (by positivity))
        (mul_le_mul (Real.exp_le_exp.mpr ((le_max_right E.re C.re).trans hM)) hd
          (norm_nonneg _) (by positivity))
    _ = _ := by dsimp only [s]; field_simp [hm.ne']; ring

/-- The two-term saddle kernel approximates the truncated Schläfli integral
with a uniform fifth-order error in the reciprocal cubic root of the order. -/
theorem exists_norm_integral_exponent_ray_sub_quintic_le {A ε : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ), 1 ≤ m → ∀ (a : ℂ), ‖a‖ ≤ A →
      ∀ (θ : ℝ), exp (3 * ((θ : ℂ) * I)) = -1 →
        ‖(∫ r in (0 : ℝ)..ε, exp (θ * I) * exp (exponent m a (r * exp (θ * I)))) -
          ∫ r in Ioi (0 : ℝ), exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I))) *
            (1 + quinticCorrection m a (r * exp (θ * I)))‖ ≤ C / m ^ 5 := by
  let B (s : ℝ) :=
    ((s ^ 5 + A * s ^ 3) ^ 2 + s ^ 7 + A * s ^ 5) * Real.exp (2 * A * s - s ^ 3 / 12)
  let U (s : ℝ) := (1 + s ^ 5 + A * s ^ 3) * Real.exp (A * s - s ^ 3 / 6)
  let T (s : ℝ) := s ^ 4 * U s
  have hi {b : ℝ} (hb : 0 < b) (c : ℝ) (n : ℕ) :
      IntegrableOn (fun s : ℝ => s ^ n * Real.exp (c * s - b * s ^ 3)) (Ioi 0) := by
    simpa only [neg_neg] using DLMF.Airy.ScorerExpansions.integrableOn_pow_exp n (-c) hb
  have hB : IntegrableOn B (Ioi 0) := by
    let h := hi (by norm_num : (0 : ℝ) < 1 / 12) (2 * A)
    refine (((((h 10).add ((h 8).const_mul (2 * A))).add ((h 6).const_mul (A ^ 2))).add
      (h 7)).add ((h 5).const_mul A)).congr_fun ?_ measurableSet_Ioi
    intro s _
    simp only [B, Pi.add_apply]
    have he : 2 * A * s - 1 / 12 * s ^ 3 = 2 * A * s - s ^ 3 / 12 := by ring
    rw [he]
    ring
  have hU : IntegrableOn U (Ioi 0) := by
    let h := hi (by norm_num : (0 : ℝ) < 1 / 6) A
    refine (((h 0).add (h 5)).add ((h 3).const_mul A)).congr_fun ?_ measurableSet_Ioi
    intro s _
    simp only [U, Pi.add_apply, pow_zero, one_mul]
    have he : A * s - 1 / 6 * s ^ 3 = A * s - s ^ 3 / 6 := by ring
    rw [he]
    ring
  have hT : IntegrableOn T (Ioi 0) := by
    let h := hi (by norm_num : (0 : ℝ) < 1 / 6) A
    refine (((h 4).add (h 9)).add ((h 7).const_mul A)).congr_fun ?_ measurableSet_Ioi
    intro s _
    simp only [T, U, Pi.add_apply]
    have he : A * s - 1 / 6 * s ^ 3 = A * s - s ^ 3 / 6 := by ring
    rw [he]
    ring
  have hBn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ B s := by unfold B; positivity
  have hUn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ U s := by unfold U; positivity
  have hTn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ T s := by unfold T U; positivity
  let CB : ℝ := ∫ s in Ioi (0 : ℝ), B s
  let CT : ℝ := ∫ s in Ioi (0 : ℝ), T s
  have hCB : 0 ≤ CB := setIntegral_nonneg measurableSet_Ioi fun s hs => hBn s hs.le
  have hCT : 0 ≤ CT := setIntegral_nonneg measurableSet_Ioi fun s hs => hTn s hs.le
  refine ⟨CB + CT / ε ^ 4 + 1, by positivity, ?_⟩
  intro m hm a ha θ hθ
  have hm0 := zero_lt_one.trans_le hm
  let E (r : ℝ) := exp (θ * I) * exp (exponent m a (r * exp (θ * I)))
  let F (r : ℝ) := exp (θ * I) * exp (cubicExponent m a (r * exp (θ * I))) *
    (1 + quinticCorrection m a (r * exp (θ * I)))
  have hEc : Continuous E := by unfold E exponent; fun_prop
  have hFc : Continuous F := by unfold F cubicExponent quinticCorrection; fun_prop
  have hFU (r : ℝ) (hr : 0 ≤ r) : ‖F r‖ ≤ U (m * r) := by
    let u : ℂ := r * exp (θ * I)
    let s := m * r
    have hs : 0 ≤ s := mul_nonneg hm0.le hr
    have hQ := norm_quinticCorrection_le (u := u) hm0.le ha
    rw [norm_rayPoint θ r hr] at hQ
    have hQ' : ‖quinticCorrection m a u‖ ≤ s ^ 5 + A * s ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm 2
      have hP : 0 ≤ s ^ 5 + A * s ^ 3 := by positivity
      refine hQ.trans ?_
      calc
        _ = (s ^ 5 + A * s ^ 3) / m ^ 2 := by dsimp only [s]; field_simp [hm0.ne']
        _ ≤ _ := div_le_self hP (by simpa only [one_pow] using h)
    have hC : ‖exp (cubicExponent m a u)‖ ≤ Real.exp (A * s - s ^ 3 / 6) := by
      rw [norm_exp]
      apply Real.exp_le_exp.mpr
      simpa only [s, u, neg_div, sub_eq_add_neg, add_comm] using
        re_cubicExponent_ray_le hθ hm0.le ha hr
    change ‖exp (θ * I) * exp (cubicExponent m a u) *
      (1 + quinticCorrection m a u)‖ ≤ _
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    have hQ'' : ‖1 + quinticCorrection m a u‖ ≤ 1 + s ^ 5 + A * s ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith only [hQ']
    calc
      _ ≤ Real.exp (A * s - s ^ 3 / 6) * (1 + s ^ 5 + A * s ^ 3) :=
        mul_le_mul hC hQ'' (norm_nonneg _) (by positivity)
      _ = U s := by dsimp only [U]; ring
  have hF : IntegrableOn F (Ioi 0) := by
    have hmU := (integrableOn_Ioi_comp_mul_left_iff U 0 hm0).mpr (by simpa using hU)
    exact hmU.mono' hFc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => hFU r hr.le))
  have hl (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) ε) : ‖E r - F r‖ ≤ B (m * r) / m ^ 4 := by
    dsimp only [E, F]
    rw [mul_assoc, ← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact norm_exp_exponent_sub_quintic_model_le hθ hm0 ha hr.1.le (hr.2.trans hε')
  have ht (r : ℝ) (hr : r ∈ Ioi ε) : ‖F r‖ ≤ T (m * r) / (m * ε) ^ 4 := by
    have hpos := hε.trans hr
    refine (hFU r hpos.le).trans ?_
    dsimp only [T]
    rw [le_div_iff₀ (by positivity), mul_comm (U (m * r))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hr.le hm0.le) 4)
      (hUn _ (by positivity))
  have hBc : Continuous B := by unfold B; fun_prop
  refine (norm_integral_ray_sub_le hm0 hε 4 hB hT hBc hBn hTn hEc hFc hF hl ht).trans ?_
  exact div_le_div_of_nonneg_right (by dsimp only [CB, CT]; linarith) (pow_nonneg hm0.le 5)

end DLMF.Bessel.TransitionScale
