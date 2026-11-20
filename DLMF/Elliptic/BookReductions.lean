/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elliptic.SpecialValues
public import DLMF.Elliptic.JacobiIdentities
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Incomplete cubic and quartic elliptic reductions

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 5, equations
(5.60)–(5.68), expresses real algebraic integrals using Jacobi's inverse sine.
The functions in this area take the parameter `m=k²`, whereas the source uses the modulus.
TauCeti's algebraic form of the incomplete first-kind integral gives the reductions
for the lemniscate, positive quartic, finite and exterior biquadratic, and cubic by monotone
substitution and scaling.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace DLMF.Elliptic

/-- The inverse elliptic sine is the algebraic first-kind integral at an argument in `[-1, 1]`. -/
lemma Real.jacobiArcsnOfParameter_sq_eq_integral {x : ℝ} (hx : |x| ≤ 1) (k : ℝ) :
    Real.jacobiArcsnOfParameter x (k ^ 2) =
      ∫ t in (0 : ℝ)..x, ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2)) ^ (-(1 / 2) : ℝ) := by
  have h := TauCeti.Real.legendreF_eq_integral_algebraic k (φ := _root_.Real.arcsin x)
    (abs_le.mpr ⟨_root_.Real.neg_pi_div_two_le_arcsin _, _root_.Real.arcsin_le_pi_div_two _⟩)
  rw [_root_.Real.sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2, TauCeti.Real.legendreF_def] at h
  simpa only [Real.jacobiArcsnOfParameter, Real.incompleteEllipticFOfParameter,
    show (-(1 / 2) : ℝ) = -1 / 2 by ring] using h

/-- Incomplete lemniscate reduction with parameter `m=1/2`.
Duverney (5.60)–(5.61), synopsis DU-5.14. -/
theorem integral_recip_sqrt_one_sub_pow_four_to {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, (Real.sqrt (1 - t ^ 4))⁻¹ =
      (Real.completeEllipticKOfParameter (1 / 2) -
        Real.jacobiArcsnOfParameter (Real.sqrt (1 - x ^ 2)) (1 / 2)) / Real.sqrt 2 := by
  let g : ℝ → ℝ := fun t => √(1 - t ^ 2)
  let g' : ℝ → ℝ := fun t => -t / g t
  let k := √(1 / 2 : ℝ)
  let f : ℝ → ℝ := fun u => ((1 - u ^ 2) * (1 - (1 / 2 : ℝ) * u ^ 2)) ^ (-(1 / 2) : ℝ)
  have hk : k ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hg0 : g 0 = 1 := by simp [g]
  have hgxu : g x ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith)⟩
  have hA {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      Real.jacobiArcsnOfParameter u (1 / 2) = ∫ t in (0 : ℝ)..u, f t := by
    have H := Real.jacobiArcsnOfParameter_sq_eq_integral
      (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩) k
    rw [hk] at H
    exact H
  have hK : Real.completeEllipticKOfParameter (1 / 2) = ∫ t in (0 : ℝ)..1, f t := by
    rw [← hA (right_mem_Icc.mpr zero_le_one), Real.jacobiArcsnOfParameter, Real.arcsin_one,
      Real.incompleteEllipticFOfParameter_pi_div_two]
  have hi : IntegrableOn f (Icc (-1 : ℝ) 1) := by
    have H := TauCeti.Real.integrableOn_legendreF_algebraic_integrand (k := k)
      (by rw [hk]; norm_num)
    simpa only [hk, neg_div, f] using H
  have hi₁ : IntervalIntegrable f volume 0 (g x) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hgxu.1]
    exact hi.mono_set (Icc_subset_Icc (by norm_num) hgxu.2)
  have hi₂ : IntervalIntegrable f volume (g x) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hgxu.2]
    exact hi.mono_set (Icc_subset_Icc (by linarith [hgxu.1]) le_rfl)
  have hcut := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hright : (∫ t in (1 : ℝ)..g x, f t) =
      Real.jacobiArcsnOfParameter (g x) (1 / 2) - Real.completeEllipticKOfParameter (1 / 2) := by
    rw [hA hgxu, hK, intervalIntegral.integral_symm (g x) 1]
    linarith
  have hgcont : Continuous g := by dsimp only [g]; fun_prop
  have hgd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : HasDerivAt g (g' t) t := by
    have hpos : 0 < 1 - t ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one t).mpr
      (by rw [abs_of_pos ht.1]; exact ht.2.trans_le hx.2))
    have h := (((hasDerivAt_pow 2 t).const_sub 1).sqrt hpos.ne')
    refine h.congr_deriv ?_
    dsimp only [g', g]
    field_simp [(_root_.Real.sqrt_pos.mpr hpos).ne']
    ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := x) (g := f) (f' := g')
    hgcont.continuousOn
    (fun t ht => hgd t (by simpa only [min_eq_left hx.1, max_eq_right hx.1] using ht))
    (fun t ht => by
      have ht0 : 0 < t := by simpa only [min_eq_left hx.1] using ht.1
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) (Real.sqrt_nonneg _))
  rw [hg0, hright] at hsub
  have heq : (∫ t in (0 : ℝ)..x, (f ∘ g) t * g' t) =
      -√(2 : ℝ) * ∫ t in (0 : ℝ)..x, (√(1 - t ^ 4))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht₁ ht
    rw [uIoc_of_le hx.1] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_of_le_of_ne (ht.2.trans hx.2) ht₁
    have hp : 0 < 1 - t ^ 2 := by nlinarith
    have hg2 : g t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
    have hu : 0 < (1 + t ^ 2) / 2 := by positivity
    have hrad : (1 - g t ^ 2) * (1 - (1 / 2 : ℝ) * g t ^ 2) = t ^ 2 * ((1 + t ^ 2) / 2) := by
      rw [hg2]
      ring
    have hprod : √((1 + t ^ 2) / 2) * g t = √(1 - t ^ 4) / √(2 : ℝ) := by
      unfold g
      rw [← Real.sqrt_mul hu.le, show (1 + t ^ 2) / 2 * (1 - t ^ 2) = (1 - t ^ 4) / 2 by ring,
        Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Function.comp_def, f, g']
    rw [hrad, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le, mul_inv_rev]
    have hcancel : (√((1 + t ^ 2) / 2))⁻¹ * t⁻¹ * (-t / g t) =
        -(√((1 + t ^ 2) / 2) * g t)⁻¹ := by
      have hgP : 0 < g t := Real.sqrt_pos.mpr hp
      field_simp [(Real.sqrt_pos.mpr hu).ne', hgP.ne', ht0.ne']
    rw [hcancel, hprod, inv_div, div_eq_mul_inv, neg_mul]
  rw [heq] at hsub
  have hs : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply (eq_div_iff hs).mpr
  change _ * √(2 : ℝ) = Real.completeEllipticKOfParameter (1 / 2) -
    Real.jacobiArcsnOfParameter (g x) (1 / 2)
  linear_combination -hsub

/-- Incomplete positive quartic reduction with parameter `m=1/2`.
Duverney (5.62), synopsis DU-5.14. -/
theorem integral_recip_sqrt_one_add_pow_four {x : ℝ} (hx : |x| ≤ 1) :
    ∫ t in (0 : ℝ)..x, (Real.sqrt (1 + t ^ 4))⁻¹ =
      Real.jacobiArcsnOfParameter (2 * x / (1 + x ^ 2)) (1 / 2) / 2 := by
  let g := fun t : ℝ => 2 * t / (1 + t ^ 2)
  let A := fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2) ^ 2
  let f := fun u : ℝ => ((1 - u ^ 2) * (1 - (1 / 2 : ℝ) * u ^ 2)) ^ (-(1 / 2) : ℝ)
  have hg (t : ℝ) : HasDerivAt g (2 * A t) t := by
    have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).div
      ((hasDerivAt_pow 2 t).const_add 1) (by positivity)
    convert h using 1
    · funext y
      simp only [g, Pi.div_apply, id_eq, mul_comm (2 : ℝ)]
    · dsimp only [A, id_eq]
      norm_num
      ring
  have hsub : uIcc 0 x ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by constructor <;> norm_num) (abs_le.mp hx)
  have hnonneg (t : ℝ) (ht : t ∈ Ioo (min 0 x) (max 0 x)) : 0 ≤ 2 * A t := by
    have h := hsub ⟨ht.1.le, ht.2.le⟩
    dsimp only [A]
    exact mul_nonneg (by norm_num)
      (div_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr h)))
        (by positivity))
  have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := f) (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t) hnonneg
  have hg0 : g 0 = 0 := by norm_num [g]
  have hgx : |g x| ≤ 1 := by
    dsimp only [g]
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2), abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply (div_le_one (by positivity : 0 < 1 + x ^ 2)).mpr
    nlinarith only [sq_nonneg (|x| - 1), sq_abs x]
  have hK : ((Real.sqrt (1 / 2)) ^ 2) = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [← hK, Real.jacobiArcsnOfParameter_sq_eq_integral hgx, hK]
  rw [hg0] at H
  rw [← H]
  rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-1 : ℝ), volume.ae_ne (1 : ℝ)] with t htL htU ht
  have ht' := hsub (uIoc_subset_uIcc ht)
  have ht2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).mpr
    (abs_lt.mpr ⟨lt_of_le_of_ne ht'.1 htL.symm, lt_of_le_of_ne ht'.2 htU⟩)
  have hA : 0 < A t := div_pos (sub_pos.mpr ht2) (by positivity)
  have hrad : (1 - g t ^ 2) * (1 - (1 / 2 : ℝ) * g t ^ 2) =
      (A t) ^ 2 * (1 + t ^ 4) := by
    dsimp only [g, A]
    field_simp
    ring
  dsimp only [Function.comp_apply, f]
  rw [hrad, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hA.le, mul_inv_rev]
  field_simp [hA.ne']

/-- The finite interval reduction of a biquadratic integral.
Duverney (5.63)–(5.64), synopsis DU-5.14. -/
theorem integral_recip_sqrt_sub_sq_mul_sub_sq {a b x : ℝ}
    (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc (0 : ℝ) a) :
    ∫ t in (0 : ℝ)..x, (Real.sqrt ((a ^ 2 - t ^ 2) * (b ^ 2 - t ^ 2)))⁻¹ =
      Real.jacobiArcsnOfParameter (x / a) ((a / b) ^ 2) / b := by
  have hb := ha.trans hab
  have hx' : x / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 ha.le, (div_le_one ha).mpr hx.2⟩
  rw [Real.jacobiArcsnOfParameter_sq_eq_integral (abs_le.mpr ⟨by linarith [hx'.1], hx'.2⟩)]
  let f := fun t : ℝ => (_root_.Real.sqrt ((a ^ 2 - t ^ 2) * (b ^ 2 - t ^ 2)))⁻¹
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := x / a) f a
  rw [mul_zero, mul_div_cancel₀ _ ha.ne'] at he
  rw [← he, smul_eq_mul, div_eq_mul_inv _ b, mul_comm _ b⁻¹,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx'.1] at ht
  have ht1 : t ≤ 1 := ht.2.trans hx'.2
  have h₁ : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht1)]
  have h₂ : 0 ≤ 1 - (a / b) ^ 2 * t ^ 2 := by
    have hq : 0 ≤ a / b * t := mul_nonneg (div_nonneg ha.le hb.le) ht.1
    have hl : a / b * t ≤ 1 :=
      (mul_le_of_le_one_right (div_nonneg ha.le hb.le) ht1).trans (div_le_one hb |>.mpr hab.le)
    rw [← mul_pow]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hl)]
  have hrad : (a ^ 2 - (a * t) ^ 2) * (b ^ 2 - (a * t) ^ 2) =
      (a * b) ^ 2 * ((1 - t ^ 2) * (1 - (a / b) ^ 2 * t ^ 2)) := by
    field_simp
  dsimp only [f]
  rw [hrad, _root_.Real.sqrt_mul (sq_nonneg _), _root_.Real.sqrt_sq (mul_nonneg ha.le hb.le),
    Real.rpow_neg (mul_nonneg h₁ h₂), ← Real.sqrt_eq_rpow, mul_inv_rev]
  calc
    _ = (a * a⁻¹) * (b⁻¹ * (√((1 - t ^ 2) * (1 - (a / b) ^ 2 * t ^ 2)))⁻¹) := by
      rw [mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ ha.ne', one_mul]

/-- The exterior reduction of a biquadratic integral, with absolute convergence.
Duverney (5.65)–(5.66), synopsis DU-5.14. -/
theorem integral_Ioi_recip_sqrt_sq_sub_mul_sq_sub {a b x : ℝ}
    (ha : 0 < a) (hab : a < b) (hbx : b < x) :
    IntegrableOn (fun t : ℝ => (Real.sqrt ((t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2)))⁻¹)
      (Ioi x) ∧
      (∫ t in Ioi x, (Real.sqrt ((t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2)))⁻¹) =
        Real.jacobiArcsnOfParameter (b / x) ((a / b) ^ 2) / b := by
  let g : ℝ → ℝ := fun u => b / u
  let g' : ℝ → ℝ := fun u => -b / u ^ 2
  let Q : ℝ → ℝ := fun u => ((1 - u ^ 2) * (1 - (a / b) ^ 2 * u ^ 2)) ^ (-(1 / 2) : ℝ)
  let f : ℝ → ℝ := fun t => (√((t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2)))⁻¹
  let U := Ioo 0 (b / x)
  have hb := ha.trans hab
  have hx := hb.trans hbx
  have hfrac : b / x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hb hx, (div_lt_one hx).mpr hbx⟩
  have hab' : a / b ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hb, (div_lt_one hb).mpr hab⟩
  have himage : g '' U = Ioi x := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change x < b / u
      exact (lt_div_iff₀ hu.1).mpr (by
        have H := (lt_div_iff₀ hx).mp hu.2
        rwa [mul_comm] at H)
    · intro ht
      change x < t at ht
      have ht0 := hx.trans ht
      refine ⟨b / t, ⟨div_pos hb ht0, div_lt_div_of_pos_left hb hx ht⟩, ?_⟩
      dsimp only [g]
      field_simp [hb.ne']
  have hgd (u : ℝ) (hu : u ∈ U) : HasDerivWithinAt g (g' u) U u := by
    have H := (hasDerivAt_const u b).div (hasDerivAt_id u) hu.1.ne'
    refine (H.congr_deriv ?_).hasDerivWithinAt
    simp only [g', id_eq, zero_mul, mul_one, zero_sub]
  have hanti : AntitoneOn g U := fun u hu v _ huv =>
    div_le_div_of_nonneg_left hb.le hu.1 huv
  have hkernel (u : ℝ) (hu : u ∈ U) :
      (-g' u) • f (g u) = b⁻¹ * Q u := by
    have hpos : 0 < u := hu.1
    have hu1 : u < 1 := hu.2.trans hfrac.2
    have h₁ : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr (pow_le_one₀ hpos.le hu1.le)
    have hmul : a / b * u ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hab'.2.le hu1.le hpos.le zero_le_one
    have h₂ : 0 ≤ 1 - (a / b) ^ 2 * u ^ 2 := by
      rw [← mul_pow, sub_nonneg]
      exact pow_le_one₀ (by positivity) hmul
    have hrad : ((b / u) ^ 2 - a ^ 2) * ((b / u) ^ 2 - b ^ 2) =
        (b ^ 2 / u ^ 2) ^ 2 * ((1 - u ^ 2) * (1 - (a / b) ^ 2 * u ^ 2)) := by
      field_simp [hb.ne', hpos.ne']
    have hbs : b ^ 2 / u ^ 2 ≠ 0 := by positivity
    simp only [f, g, g', Q, neg_div, neg_neg, smul_eq_mul]
    rw [hrad, Real.rpow_neg (mul_nonneg h₁ h₂), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ b ^ 2 / u ^ 2), mul_inv_rev]
    field_simp [hb.ne', hpos.ne', hbs]
  have hQ : IntegrableOn Q U := by
    have h := TauCeti.Real.integrableOn_legendreF_algebraic_integrand (k := a / b)
      (pow_lt_one₀ hab'.1.le hab'.2 (by decide))
    have h' : IntegrableOn Q (Icc (-1 : ℝ) 1) := by simpa only [Q, neg_div] using h
    exact h'.mono_set (fun u hu => ⟨by linarith [hu.1], hu.2.le.trans hfrac.2.le⟩)
  have hI := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    (s := U) measurableSet_Ioo hgd hanti f
  have hEq := integral_image_eq_integral_deriv_smul_of_antitoneOn
    (s := U) measurableSet_Ioo hgd hanti f
  rw [himage] at hI hEq
  have hi : IntegrableOn (fun u => b⁻¹ * Q u) U := hQ.const_mul _
  refine ⟨hI.mpr (hi.congr_fun (fun u hu => (hkernel u hu).symm) measurableSet_Ioo), ?_⟩
  change (∫ u in Ioi x, f u) = _
  rw [hEq, setIntegral_congr_fun measurableSet_Ioo hkernel, integral_const_mul]
  have hArc := Real.jacobiArcsnOfParameter_sq_eq_integral
    (abs_le.mpr ⟨by linarith [hfrac.1], hfrac.2.le⟩) (a / b)
  rw [intervalIntegral.integral_of_le hfrac.1.le, integral_Ioc_eq_integral_Ioo] at hArc
  change _ = ∫ u in U, Q u at hArc
  rw [hArc]
  exact (div_eq_inv_mul (∫ u in U, Q u) b).symm

/-- A cubic integral with three ordered real roots.
Duverney (5.67)–(5.68), synopsis DU-5.15. -/
theorem integral_recip_sqrt_cubic {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Icc a b) :
    ∫ t in a..x, (Real.sqrt ((t - a) * (t - b) * (t - c)))⁻¹ =
      2 * Real.jacobiArcsnOfParameter (Real.sqrt ((x - a) / (b - a)))
        ((b - a) / (c - a)) / Real.sqrt (c - a) := by
  let d := b - a
  let e := c - a
  let u := √((x - a) / d)
  let m := d / e
  let g := fun t : ℝ => a + d * t ^ 2
  let f := fun v : ℝ => (√((v - a) * (v - b) * (v - c)))⁻¹
  let q := fun t : ℝ => ((1 - t ^ 2) * (1 - m * t ^ 2)) ^ (-(1 / 2) : ℝ)
  have hd : 0 < d := sub_pos.mpr hab
  have he : 0 < e := sub_pos.mpr (hab.trans hbc)
  have hde : d < e := sub_lt_sub_right hbc _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one hd).mpr (sub_le_sub_right hx.2 _))
  have hu : u ^ 2 = (x - a) / d := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx.1) hd.le)
  have hder (t : ℝ) : HasDerivAt g (2 * d * t) t := by
    have H := (((hasDerivAt_pow 2 t).const_mul d).const_add a)
    convert H using 1
    norm_num
    ring
  have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := u) (g := f)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
    (by
      intro t ht
      rw [min_eq_left hu0, max_eq_right hu0] at ht
      exact mul_nonneg (mul_nonneg two_pos.le hd.le) ht.1.le)
  have hg0 : g 0 = a := by simp [g]
  have hgu : g u = x := by
    dsimp only [g]
    rw [hu, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hm : 0 ≤ m := div_nonneg hd.le he.le
  have hK : (√m) ^ 2 = m := Real.sq_sqrt hm
  have ha : Real.jacobiArcsnOfParameter u m = ∫ t in (0 : ℝ)..u, q t := by
    have hU : |u| ≤ 1 := by rwa [abs_of_nonneg hu0]
    rw [← hK, Real.jacobiArcsnOfParameter_sq_eq_integral hU, hK]
  rw [hg0, hgu] at H
  rw [← H, ha, mul_div_assoc, div_eq_mul_inv _ (√e), mul_comm _ (√e)⁻¹,
    ← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with t ht
  rw [uIoc_of_le hu0] at ht
  have ht1 : t ≤ 1 := ht.2.trans hu1
  have h₁ : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr
    ((sq_le_one_iff_abs_le_one t).mpr (by rwa [abs_of_pos ht.1]))
  have h₂ : 0 ≤ 1 - m * t ^ 2 :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hm (sub_nonneg.mp h₁)).trans
      ((div_le_one he).mpr hde.le))
  have hrad : (g t - a) * (g t - b) * (g t - c) =
      (d * t * √e) ^ 2 * ((1 - t ^ 2) * (1 - m * t ^ 2)) := by
    rw [mul_pow, Real.sq_sqrt he.le]
    dsimp only [g, d, e, m]
    field_simp [sub_ne_zero.mpr (hab.trans hbc).ne']
    ring
  dsimp only [Function.comp_apply, f, q]
  rw [hrad, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (mul_nonneg hd.le ht.1.le) (Real.sqrt_nonneg _)),
    Real.rpow_neg (mul_nonneg h₁ h₂), ← Real.sqrt_eq_rpow]
  have hdt : d * t ≠ 0 := (mul_pos hd ht.1).ne'
  simp only [mul_inv_rev]
  field_simp [hdt, hd.ne', ht.1.ne']

end DLMF.Elliptic
