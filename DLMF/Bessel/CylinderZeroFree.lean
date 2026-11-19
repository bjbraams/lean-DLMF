/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Elementary
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.RayIntegrals
import DLMFMathlib.Analysis.ODE.SturmLiouvilleReality
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Macdonald function has no zeros in the closed right half-plane

For real order, `K_ν(z)` is nonzero when `Re z ≥ 0` and `z ≠ 0`. In the interior,
the imaginary Lagrange flux along a ray has zero limits at both endpoints. The reality
criterion for a weighted Sturm–Liouville parameter, combined with the defining equation
and the nonzero `I, K` Wronskian, excludes a zero. On the imaginary boundary rays,
the Hankel connection reduces a putative zero to a common real zero of `J_ν` and `Y_ν`.
-/

public noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate
namespace DLMF.Bessel

/-- The weighted imaginary-Lagrange boundary product of `K_ν(z t)` vanishes at infinity
for every complex order and every right-half-plane ray. The stronger complex-valued limit
follows from exponential bounds for `K_ν` and its derivative. -/
theorem tendsto_mul_besselK_ray_deriv_conj_atTop (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ => (t : ℂ) * (z * deriv (besselK ν) (z * t)) *
      conj (besselK ν (z * t))) atTop (𝓝 0) := by
  let σ : ℝ := |ν.re| + 2
  let A : ℝ := Real.Gamma σ * (z.re / 4) ^ (-σ)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hA : 0 ≤ A := mul_nonneg (Real.Gamma_pos_of_pos hσ).le
    (Real.rpow_nonneg (by positivity) _)
  have hν : |ν.re| ≤ σ := by dsimp only [σ]; linarith
  have hν1 : |(ν + 1).re| ≤ σ := by
    simp only [add_re, one_re]
    calc |ν.re + 1| ≤ |ν.re| + |1| := abs_add_le _ _
      _ ≤ σ := by dsimp only [σ]; norm_num
  have hbig : (fun t : ℝ => (t : ℂ) * (z * deriv (besselK ν) (z * t)) *
      conj (besselK ν (z * t))) =O[atTop] (fun t : ℝ => t * Real.exp (-(z.re * t))) := by
    refine IsBigO.of_bound ((‖ν‖ + ‖z‖) * A ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hz0 : z ≠ 0 := by intro he; simp [he] at hz
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hw : z * (t : ℂ) ∈ slitPlane := Or.inl (by
      simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using mul_pos hz ht0)
    have hu := norm_besselK_mul_ofReal_le_exp (μ := ν) hσ hν hz le_rfl ht
    have hu1 := norm_besselK_mul_ofReal_le_exp (μ := ν + 1) hσ hν1 hz le_rfl ht
    have he : z * deriv (besselK ν) (z * t) =
        (ν / (t : ℂ)) * besselK ν (z * t) - z * besselK (ν + 1) (z * t) := by
      rw [(hasDerivAt_besselK ν hw).deriv]
      field_simp [hz0, htC]
    have hc : ‖ν / (t : ℂ)‖ ≤ ‖ν‖ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht0.le]
      exact div_le_self (norm_nonneg _) ht
    have hv : ‖z * deriv (besselK ν) (z * t)‖ ≤
        (‖ν‖ + ‖z‖) * A * Real.exp (-(z.re * t / 2)) := by
      rw [he]
      calc
        _ ≤ ‖ν / (t : ℂ)‖ * ‖besselK ν (z * t)‖ +
            ‖z‖ * ‖besselK (ν + 1) (z * t)‖ := by
          simpa only [norm_mul] using norm_sub_le
            ((ν / (t : ℂ)) * besselK ν (z * t)) (z * besselK (ν + 1) (z * t))
        _ ≤ ‖ν‖ * (A * Real.exp (-(z.re * t / 2))) +
            ‖z‖ * (A * Real.exp (-(z.re * t / 2))) :=
          add_le_add (mul_le_mul hc hu (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hu1 (norm_nonneg _))
        _ = _ := by ring
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_conj,
      Real.norm_of_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le)]
    calc
      t * ‖z * deriv (besselK ν) (z * t)‖ * ‖besselK ν (z * t)‖ ≤
        t * ((‖ν‖ + ‖z‖) * A * Real.exp (-(z.re * t / 2))) *
          (A * Real.exp (-(z.re * t / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv ht0.le) hu (norm_nonneg _)
          (mul_nonneg ht0.le (mul_nonneg
            (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hA)
            (Real.exp_pos _).le))
      _ = (‖ν‖ + ‖z‖) * A ^ 2 * (t * Real.exp (-(z.re * t))) := by
        have he : Real.exp (-(z.re * t / 2)) * Real.exp (-(z.re * t / 2)) =
            Real.exp (-(z.re * t)) := by rw [← Real.exp_add]; congr 1; ring
        calc _ = (‖ν‖ + ‖z‖) * A ^ 2 * t *
            (Real.exp (-(z.re * t / 2)) * Real.exp (-(z.re * t / 2))) := by ring
          _ = _ := by rw [he]; ring
  apply hbig.trans_tendsto
  simpa only [Real.rpow_one, neg_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) z.re hz

/-- The Macdonald function with real order has no zero in the closed right
half-plane away from the origin. Olver, Chapter 7, Theorem 8.2, p. 252. -/
theorem besselK_ne_zero_of_nonneg_re (ν : ℝ) {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    besselK ν z ≠ 0 := by
  have hinterior {z : ℂ} (hz : 0 < z.re) (hzim : z.im ≠ 0) :
      besselK ν z ≠ 0 := by
    have hray {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun s : ℝ => besselK ν (z * s)) (z * deriv (besselK ν) (z * t)) t ∧
            HasDerivAt (fun s : ℝ => z * deriv (besselK ν) (z * s))
              (((ν ^ 2 / t ^ 2 : ℝ) + z ^ 2) * besselK ν (z * t) -
                ((1 / t : ℝ) : ℂ) * (z * deriv (besselK ν) (z * t))) t := by
      have hw : z * (t : ℂ) ∈ slitPlane := Or.inl (by
        simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using mul_pos hz ht)
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      have h1 := ((hasDerivAt_besselK (ν : ℂ) hw).differentiableAt.hasDerivAt.comp (t : ℂ)
        ((hasDerivAt_id' (t : ℂ)).const_mul z)).comp_ofReal
      have hfirst : HasDerivAt (fun s : ℝ => besselK ν (z * s))
          (z * deriv (besselK ν) (z * t)) t := by
        simpa only [Function.comp_def, mul_comm, mul_one] using h1
      have ha : AnalyticAt ℂ (besselK (ν : ℂ)) (z * t) := by
        have han : AnalyticOnNhd ℂ (besselK (ν : ℂ)) slitPlane :=
          DifferentiableOn.analyticOnNhd
            (fun w hw => (hasDerivAt_besselK (ν : ℂ) hw).differentiableAt.differentiableWithinAt)
            isOpen_slitPlane
        exact han _ hw
      have h2 : HasDerivAt (deriv (besselK (ν : ℂ)))
          (iteratedDeriv 2 (besselK (ν : ℂ)) (z * t)) (z * t) := by
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
          ha.deriv.differentiableAt.hasDerivAt
      have hsecond := ((h2.comp (t : ℂ)
        ((hasDerivAt_id' (t : ℂ)).const_mul z)).const_mul z).comp_ofReal
      simp only [Function.comp_def, mul_one] at hsecond
      have he : z * (iteratedDeriv 2 (besselK (ν : ℂ)) (z * t) * z) =
          (((ν ^ 2 / t ^ 2 : ℝ) + z ^ 2) * besselK ν (z * t) -
            ((1 / t : ℝ) : ℂ) * (z * deriv (besselK ν) (z * t))) := by
        have hode := besselK_ode_all (ν : ℂ) hw
        push_cast
        field_simp [ht0]
        linear_combination hode
      refine ⟨hfirst, ?_⟩
      exact he ▸ hsecond
    intro hzero
    let u : ℝ → ℂ := fun t => besselK ν (z * t)
    let v : ℝ → ℂ := fun t => z * deriv (besselK ν) (z * t)
    have hz0 : z ≠ 0 := by intro he; simp [he] at hz
    have hc : (-(z ^ 2)).im ≠ 0 := by
      have he : (-(z ^ 2)).im = -(2 * z.re * z.im) := by simp only [neg_im, pow_two, mul_im]; ring
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') hzim)
    have hleft : (1 : ℝ) * (v 1 * conj (u 1)).im = 0 := by
      simp only [u, ofReal_one, mul_one, hzero, map_zero, mul_zero, zero_im]
    have hright : Tendsto (fun t : ℝ => t * (v t * conj (u t)).im) atTop (𝓝 0) := by
      have h := (continuous_im.tendsto 0).comp (tendsto_mul_besselK_ray_deriv_conj_atTop (ν : ℂ) hz)
      simpa only [u, v, Function.comp_def, mul_assoc, mul_im, ofReal_re, ofReal_im,
        zero_mul, add_zero, zero_im] using h
    have hall : ∀ t ∈ Ioi (1 : ℝ), u t = 0 := by
      apply ODE.eq_zero_on_Ioi_of_sturmLiouville_nonreal_parameter
        (p := fun t : ℝ => t) (p' := fun _ => (1 : ℝ))
        (q := fun t : ℝ => ν ^ 2 / t ^ 2) (c := -(z ^ 2)) (a := 1)
        (fun t _ => (hasDerivAt_id' t).hasDerivWithinAt)
        (fun t ht => (hray (zero_lt_one.trans_le ht)).1.hasDerivWithinAt)
        (fun t ht => ?_) (fun _ ht => zero_lt_one.trans_le ht) hc hleft hright
      simpa only [u, v, sub_neg_eq_add] using
        (hray (zero_lt_one.trans_le ht)).2.hasDerivWithinAt
    have hueq : u =ᶠ[𝓝 (2 : ℝ)] (fun _ => (0 : ℂ)) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
      exact hall t ht
    have hd : HasDerivAt u (v 2) 2 := (hray (by norm_num)).1
    have hv2 : v 2 = 0 := by rw [← hd.deriv, hueq.deriv_eq, deriv_const]
    have hK : besselK ν (z * 2) = 0 := hall 2 (by norm_num)
    have hK' : deriv (besselK ν) (z * 2) = 0 := (mul_eq_zero.mp hv2).resolve_left hz0
    have hw2 : z * 2 ∈ slitPlane := Or.inl (by
      simpa using (mul_pos hz (by norm_num : (0 : ℝ) < 2)))
    have hW := wronskian_besselK_besselI (ν : ℂ) hw2
    simp only [hK, hK', zero_mul, sub_self] at hW
    exact (one_div_ne_zero (mul_ne_zero hz0 two_ne_zero)) hW.symm
  have himaginary {x : ℝ} (hx : 0 < x) :
      besselK ν (-I * x) ≠ 0 ∧ besselK ν (I * x) ≠ 0 := by
    have hJreal := besselJ_ofReal_eq_re ν x hx
    have hYreal := besselY_ofReal_eq_re ν x hx
    have hH := hankelH1_eq_besselK (ν : ℂ) (z := (x : ℂ)) (Or.inl hx)
      (by rw [arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos])
    have hJ := besselJ_eq_besselK (ν : ℂ) (z := (x : ℂ)) hx
    have hnot : ¬ (besselJ ν x = 0 ∧ besselY ν x = 0) := by
      rintro ⟨hj, hy⟩
      have hW := Real.wronskian_cylinder_combination ν 1 0 0 1 hx
      simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, sub_zero, ODE.wronskian,
        hj, hy, zero_re, zero_mul, sub_self] at hW
      exact (ne_of_gt (by positivity : (0 : ℝ) < 2 / (Real.pi * x))) hW.symm
    have hboth {d : ℝ} (hd : d ≠ 0)
        (he : (d : ℂ) * besselJ ν x + I * besselY ν x = 0) : False := by
      rw [hJreal, hYreal] at he
      have hre := congrArg Complex.re he
      have him := congrArg Complex.im he
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero, zero_re] at hre
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
        add_zero, zero_add, one_mul, zero_im] at him
      apply hnot
      constructor
      · rw [hJreal, (mul_eq_zero.mp hre).resolve_left hd, ofReal_zero]
      · rw [hYreal, him, ofReal_zero]
    constructor
    · intro hzero
      simp only [hankelH1, hzero, mul_zero] at hH
      exact hboth (d := 1) one_ne_zero (by simpa only [ofReal_one, one_mul] using hH)
    · intro hzero
      have he : hankelH1 ν x = 2 * besselJ ν x := by
        rw [hH, hJ, hzero, mul_zero, sub_zero]
        ring
      rw [hankelH1] at he
      apply hboth (d := -1) (by norm_num)
      rw [ofReal_neg, ofReal_one]
      linear_combination he
  by_cases hr0 : z.re = 0
  · have hi0 : z.im ≠ 0 := by
      intro he
      exact hz (Complex.ext hr0 he)
    rcases lt_or_gt_of_ne hi0 with hn | hp
    · have he : z = -I * ((-z.im : ℝ) : ℂ) := by
        apply Complex.ext
        · simpa using hr0
        · simp
      rw [he]
      exact (himaginary (neg_pos.mpr hn)).1
    · have he : z = I * (z.im : ℂ) := by
        apply Complex.ext
        · simpa using hr0
        · simp
      rw [he]
      exact (himaginary hp).2
  · have hpos : 0 < z.re := lt_of_le_of_ne hre (Ne.symm hr0)
    by_cases hi0 : z.im = 0
    · have he : z = (z.re : ℂ) := Complex.ext rfl hi0
      obtain ⟨r, hr, hval⟩ := besselK_ofReal_pos ν hpos
      rw [he, hval]
      exact ofReal_ne_zero.mpr hr.ne'
    · exact hinterior hpos hi0



end DLMF.Bessel
