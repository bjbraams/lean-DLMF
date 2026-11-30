/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Confluent.KummerDecay
import DLMF.Bessel.Lommel
import DLMF.Bessel.Asymptotics
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Regularized
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.Confluent.Integrals.HankelKernelBounds

/-!
# Hankel kernels and the cosine transform of Kummer's function

This file proves the cosine transform of the regularized Kummer function (DLMF 13.10.12) and
the Euler case of DLMF 13.10.14. The bounds, continuity and Laplace transform of the Hankel
kernel `t^{ν/2} J_ν(2√(xt))` live in `DLMF.Confluent.Integrals.HankelKernelBounds`.

## Main results

* `KummerIntegrals.integral_cos_gauss`: `∫₀^∞ cos(2xt) e^{-st²} dt = (√π/2) s^{-1/2} e^{-x²/s}`.
* `KummerIntegrals.differentiable_kummerU_fst`: `U(a,b,z)` is entire in `a` for fixed `b` and
  `z ≠ 0`.
* `KummerIntegrals.bessel_M_euler`: DLMF 13.10.14 in the Euler region.
* `cosine_regularizedHGFun`: a cosine transform of `𝐌` (DLMF 13.10.12).

## Implementation notes

The Hankel-type transforms use the power bound for the kernel, its termwise Laplace transform,
Fubini against Tricomi's Laplace integral or Euler's integral, and the substitutions `s ↦ 1/s`
and `s = 1/(1+v)`. The cosine transform uses the Gaussian Fourier integral in the same way. In
the Euler cases the result is extended to all parameters by the identity theorem: the integrals
are holomorphic in a parameter by the locally uniform decay bound of
`DLMF.Confluent.KummerDecay`, and `U` is entire in its first parameter.

For `a ≤ 1/2` the cosine integral converges only conditionally, which Lean's integral does not
capture, so `1/2 < a` is required.
-/

public section

open Complex Filter MeasureTheory FormalMultilinearSeries

open scoped Real Topology ENNReal

open DLMF.Hypergeometric

open DLMF.Bessel

noncomputable section

namespace DLMF.Confluent

section HankelKernel

/-! ### Hankel-kernel bounds and Laplace transform (used for 13.10.15, 13.23.11) -/

open Set Asymptotics


/-- The substitution `s ↦ 1/s` turning the Hankel–Laplace integral into a Tricomi `U` integral. -/
theorem KummerIntegrals.recip_subst_U {a b ν x : ℂ} (hx : 0 < x.re) (hA : 0 < (ν - b + 2).re) :
    ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (b - a - 1) *
        ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s)) =
      Gamma (ν - b + 2) * kummerU (ν - b + 2) (ν - a + 2) x := by
  have hU := kummerU_laplace (a := ν - b + 2) (b := ν - a + 2) (z := x) hA hx
  have hGA : Gamma (ν - b + 2) ≠ 0 := Gamma_ne_zero_of_re_pos hA
  rw [show ν - a + 2 - (ν - b + 2) - 1 = b - a - 1 by ring,
    show ν - b + 2 - 1 = ν - b + 1 by ring] at hU
  set g : ℝ → ℂ := fun u => exp (-x * u) * (u : ℂ) ^ (ν - b + 1) * (1 + (u : ℂ)) ^ (b - a - 1)
    with hg
  have hsub := integral_comp_rpow_Ioi g (p := -1) (by norm_num)
  rw [hU, ← hsub]
  field_simp
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
  have harg : (s : ℂ).arg ≠ π := by rw [arg_ofReal_of_nonneg hs0.le]; exact Real.pi_ne_zero.symm
  simp only [hg, Real.rpow_neg_one, abs_neg, abs_one, one_mul, real_smul]
  have h2 : ((s ^ (-1 - 1 : ℝ) : ℝ) : ℂ) = (s : ℂ) ^ (-2 : ℂ) := by
    rw [ofReal_cpow hs0.le]; norm_num
  have hinv : ∀ w : ℂ, ((s⁻¹ : ℝ) : ℂ) ^ w = (s : ℂ) ^ (-w) := fun w => by
    rw [ofReal_inv, inv_cpow _ _ harg, cpow_neg]
  have h1s : (1 : ℂ) + ((s⁻¹ : ℝ) : ℂ) = ((1 + s : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [h2, hinv, h1s, mul_cpow_ofReal_nonneg (by linarith) (by positivity), hinv]
  have e1 : (s : ℂ) ^ (-2 : ℂ) * (s : ℂ) ^ (-(ν - b + 1)) * (s : ℂ) ^ (-(b - a - 1)) =
      (s : ℂ) ^ (a - ν - 2) := by
    rw [← cpow_add _ _ hsc, ← cpow_add _ _ hsc]; ring_nf
  have e2 : (s : ℂ) ^ (a - 1) * (s : ℂ) ^ (-(ν + 1)) = (s : ℂ) ^ (a - ν - 2) := by
    rw [← cpow_add _ _ hsc]; ring_nf
  have hex : exp (-x * ((s⁻¹ : ℝ) : ℂ)) = exp (-x / s) := by
    rw [ofReal_inv, div_eq_mul_inv]
  rw [hex]
  push_cast
  simp only [neg_div] at *
  linear_combination (-(exp (-(x / s)) * (1 + (s : ℂ)) ^ (b - a - 1))) * (e1 - e2)

/-- Tricomi's `U(a,b,z)` is entire in its first parameter, for fixed `b` and `z ≠ 0`. -/
theorem KummerIntegrals.differentiable_kummerU_fst (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun a => kummerU a b z) := by
  have hmem : ∀ c ∈ integerComplement, Differentiable ℂ (fun a => kummerU a c z) := by
    intro c hc
    have hfun : (fun a => kummerU a c z) = fun a => π / sin (π * c) * tricomiD a c z := by
      funext a
      rw [kummerU_eq_connection _ _ _ (forall_of_mem_integerComplement hc),
        kummerUConnection_eq_tricomiD hc]
    rw [hfun]
    refine Differentiable.const_mul ?_ _
    unfold tricomiD
    have h1 : Differentiable ℂ (fun a => regularizedHGFun {a} {c} z) :=
      differentiable_regularizedConfluent_comp differentiable_id (differentiable_const c) z
    have h2 : Differentiable ℂ (fun a => regularizedHGFun {a - c + 1} {2 - c} z) :=
      differentiable_regularizedConfluent_comp (by fun_prop) (differentiable_const _) z
    have h3 : Differentiable ℂ (fun a : ℂ => (Gamma (a - c + 1))⁻¹) :=
      differentiable_one_div_Gamma.comp (by fun_prop)
    have h4 : Differentiable ℂ (fun a : ℂ => (Gamma a)⁻¹) := differentiable_one_div_Gamma
    exact (h1.mul h3).sub ((h2.const_mul _).mul h4)
  have hT : TendstoLocallyUniformlyOn (fun c a => kummerU a c z) (fun a => kummerU a b z)
      (𝓝[integerComplement] b) univ := by
    rw [tendstoLocallyUniformlyOn_iff_filter]
    intro a _
    have hc : ContinuousAt (fun p : ℂ × ℂ => kummerU p.2 p.1 z) (b, a) := by
      have h := continuousAt_kummerU_param a b hz
      exact ContinuousAt.comp (g := fun q : ℂ × ℂ => kummerU q.1 q.2 z)
        (f := fun p : ℂ × ℂ => (p.2, p.1)) h (by fun_prop)
    exact (tendstoUniformlyOnFilter_of_continuousAt (F := fun c a => kummerU a c z) hc
      nhdsWithin_le_nhds).mono_right nhdsWithin_le_nhds
  have := integerComplement_nhdsWithin_neBot b
  have hd := hT.differentiableOn
    (eventually_nhdsWithin_of_forall fun c hc => (hmem c hc).differentiableOn) isOpen_univ
  exact differentiableOn_univ.mp hd

/-- The substitution `s = 1/(1+v)` turning an Euler-type integral on `(0,1)` into a
Tricomi `U` integral. -/
theorem KummerIntegrals.euler_subst_U {a c ν x : ℂ} (hx : 0 < x.re) (ha : 0 < a.re) :
    ∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) *
        ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s)) =
      exp (-x) * (Gamma a * kummerU a (ν + 2 - c) x) := by
  have hU := kummerU_laplace (a := a) (b := ν + 2 - c) (z := x) ha hx
  rw [show ν + 2 - c - a - 1 = ν + 1 - c - a by ring] at hU
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  set f : ℝ → ℝ := fun v => (1 + v)⁻¹ with hf
  have himg : f '' Ioi 0 = Ioo 0 1 := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Ioo, hf]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨y⁻¹ - 1, ?_, ?_⟩
      · have : 1 < y⁻¹ := (one_lt_inv₀ h0).mpr h1
        linarith
      · rw [show 1 + (y⁻¹ - 1) = y⁻¹ by ring, inv_inv]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-((1 + v) ^ 2)⁻¹) (Ioi 0) v := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have h : HasDerivAt f (-((1 + v) ^ 2)⁻¹) v := by
      have := (hasDerivAt_inv (show (1 + v) ≠ 0 by linarith)).comp v
        ((hasDerivAt_id v).const_add 1)
      simpa [hf, Function.comp_def] using this
    exact h.hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := fun u _ v _ h => by
    simp only [hf] at h
    have := inv_injective h
    linarith
  set g : ℝ → ℂ := fun s => (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) *
    ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s)) with hg
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hsub
  rw [hsub, hU, show exp (-x) * (Gamma a * (1 / Gamma a * ∫ t : ℝ in Ioi 0,
      exp (-x * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (ν + 1 - c - a))) =
      ∫ t : ℝ in Ioi 0, exp (-x) *
        (exp (-x * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (ν + 1 - c - a)) by
    rw [integral_const_mul]; field_simp]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  have hP0 : (0 : ℝ) < 1 + v := by linarith
  set P : ℂ := ((1 + v : ℝ) : ℂ) with hP
  have hPne : P ≠ 0 := ofReal_ne_zero.mpr hP0.ne'
  have harg : P.arg ≠ π := by rw [hP, arg_ofReal_of_nonneg hP0.le]; exact Real.pi_ne_zero.symm
  have hinv : ∀ w : ℂ, (((1 + v)⁻¹ : ℝ) : ℂ) ^ w = P ^ (-w) := fun w => by
    rw [ofReal_inv, inv_cpow _ _ harg, cpow_neg]
  have h1s : (1 : ℂ) - (((1 + v)⁻¹ : ℝ) : ℂ) = (v : ℂ) * (((1 + v)⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv]
    have : (1 + (v : ℂ)) ≠ 0 := by
      have := hPne; rwa [hP, ofReal_add, ofReal_one] at this
    push_cast; field_simp; ring
  have hex : exp (-x / (((1 + v)⁻¹ : ℝ) : ℂ)) = exp (-x) * exp (-x * v) := by
    rw [ofReal_inv, div_inv_eq_mul, ← Complex.exp_add]; push_cast; ring_nf
  have hab : |(-((1 + v) ^ 2)⁻¹ : ℝ)| = ((1 + v) ^ 2)⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hP2 : ((((1 + v) ^ 2)⁻¹ : ℝ) : ℂ) = (P ^ 2)⁻¹ := by
    rw [hP]; push_cast; ring
  have e : (P ^ 2)⁻¹ * P ^ (-(c - 1)) * P ^ (-(a - 1)) * P ^ (-(-(ν + 1))) =
      P ^ (ν + 1 - c - a) := by
    rw [← cpow_natCast P 2, ← cpow_neg, ← cpow_add _ _ hPne, ← cpow_add _ _ hPne,
      ← cpow_add _ _ hPne]
    push_cast; ring_nf
  have hvP : (1 + (v : ℂ)) = P := by rw [hP]; push_cast; ring
  simp only [hg, hf]
  rw [hab, real_smul, hP2, hinv, h1s, mul_cpow_ofReal_nonneg hv0.le (by positivity), hinv, hinv,
    hex, hvP]
  linear_combination (exp (-x) * exp (-x * v) * (v : ℂ) ^ (a - 1)) * e

/-- 13.10.14 in the Euler region `0 < re a`, in the Kummer-transformed form. -/
theorem KummerIntegrals.bessel_M_euler {a b ν x : ℂ} (hx : 0 < x.re) (hxi : x.im = 0)
    (ha : 0 < a.re)
    (hν0 : -1 < ν.re) (hν1 : ν.re < 2 * (b - a).re - 3 / 2) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) *
        regularizedHGFun {b - a} {b} (-(t : ℂ)) =
      x ^ (ν / 2) * exp (-x) / Gamma (b - a) * kummerU a (a - b + ν + 2) x := by
  set r := x.re with hr
  have hxr : x = (r : ℂ) := Complex.ext (by simp [hr]) (by simp [hxi])
  have hx0 : x ≠ 0 := by rw [hxr]; exact ofReal_ne_zero.mpr hx.ne'
  set c := b - a with hc
  have hbc : b - c = a := by rw [hc]; ring
  set σ := ν.re with hσ
  set p := σ / 2 + 1 / 4 with hp
  have hcre : σ / 2 + 3 / 4 < c.re := by linarith
  have hc0 : 0 < c.re := by linarith
  have hGa := Gamma_ne_zero_of_re_pos ha
  have hGc := Gamma_ne_zero_of_re_pos hc0
  set K : ℝ → ℂ := fun t => (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) with hK
  set E : ℝ → ℝ → ℂ := fun t s => KummerDecayBounds.eulerKernel c b t s with hE
  set G : ℝ → ℝ → ℂ := fun t s => K t * E t s with hG
  have hKc : ContinuousOn K (Ioi 0) := KummerIntegrals.continuousOn_kernel ν hx0
  obtain ⟨CK, hCK⟩ := KummerIntegrals.exists_norm_kernel_le ν hx
  obtain ⟨CL, hCL⟩ := KummerIntegrals.laplace_rpow_le (r := σ) (p := p) hν0 (by rw [hp]; linarith)
  have hKb : ∀ t : ℝ, 0 < t → ‖K t‖ ≤ CK * (t ^ σ * (1 + t) ^ (-p)) := by
    intro t ht
    have := hCK t ht
    simp only [hK]; rw [hxr]; exact this
  have hEm : Measurable (Function.uncurry E) := by
    simp only [hE, KummerDecayBounds.eulerKernel]
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    ((hKc.aestronglyMeasurable measurableSet_Ioi).comp_fst
      (ν := volume.restrict (Ioo (0:ℝ) 1))).mul hEm.aestronglyMeasurable
  set M2 := max 1 ((2:ℝ) ^ (-p)) with hM2
  have h1s : ∀ s ∈ Ioo (0:ℝ) 1, (1 + s) ^ (-p) ≤ M2 := by
    intro s hs
    rcases le_or_gt 0 (-p) with h | h
    · exact (Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) h).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) h.le).trans
        (le_max_left _ _)
  set w : ℝ → ℝ := fun s => s ^ (c.re - 1) * (1 - s) ^ (a.re - 1) with hw
  have hnE : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t, ‖E t s‖ = Real.exp (-(t * s)) * w s := by
    intro s hs t
    simp only [hE, hw]; rw [KummerDecayBounds.norm_eulerKernel c b hs, hbc]; ring
  have hinner : ∀ s ∈ Ioo (0:ℝ) 1, IntegrableOn (fun t => G t s) (Ioi 0) ∧
      ∫ t in Ioi 0, ‖G t s‖ ≤ CK * CL * M2 * (s ^ (p - σ - 1) * w s) := by
    intro s hs
    obtain ⟨hI, hle⟩ := hCL s hs.1
    have hw0 : 0 ≤ w s :=
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by linarith [hs.2]) _)
    have hCL0 : 0 ≤ CL := by
      have h0 : 0 ≤ ∫ t in Ioi 0, t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t)) :=
        setIntegral_nonneg measurableSet_Ioi fun t ht => by
          have : (0:ℝ) < t := ht
          positivity
      have hpos : 0 < s ^ (p - σ - 1) * (1 + s) ^ (-p) := by
        have := hs.1; positivity
      exact (mul_nonneg_iff_of_pos_right hpos).mp (h0.trans hle)
    have hbd : ∀ t ∈ Ioi (0:ℝ), ‖G t s‖ ≤
        CK * w s * (t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t))) := by
      intro t ht
      show ‖K t * E t s‖ ≤ _
      rw [norm_mul (K t), hnE s hs t]
      calc ‖K t‖ * (Real.exp (-(t * s)) * w s)
          ≤ (CK * (t ^ σ * (1 + t) ^ (-p))) * (Real.exp (-(t * s)) * w s) := by
            gcongr; exact hKb t ht
        _ = _ := by rw [mul_comm t s]; ring
    have hInt : IntegrableOn (fun t => G t s) (Ioi 0) := by
      refine (hI.const_mul (CK * w s)).mono' ?_ ?_
      · exact (hKc.aestronglyMeasurable measurableSet_Ioi).mul
          ((hEm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hbd t ht
    refine ⟨hInt, ?_⟩
    have hCK0 : 0 ≤ CK := by
      have h := (norm_nonneg _).trans (hKb 1 one_pos)
      exact (mul_nonneg_iff_of_pos_right (by positivity)).mp h
    calc ∫ t in Ioi 0, ‖G t s‖
        ≤ ∫ t in Ioi 0, CK * w s * (t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t))) :=
          setIntegral_mono_on hInt.norm (hI.const_mul _) measurableSet_Ioi hbd
      _ = CK * w s * ∫ t in Ioi 0, t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t)) :=
          integral_const_mul _ _
      _ ≤ CK * w s * (CL * (s ^ (p - σ - 1) * (1 + s) ^ (-p))) := by gcongr
      _ ≤ CK * w s * (CL * (s ^ (p - σ - 1) * M2)) := by
          have := hs.1
          gcongr; exact h1s s hs
      _ = _ := by ring
  have hmaj : IntegrableOn (fun s : ℝ => s ^ (p - σ - 1) * w s) (Ioo 0 1) := by
    have hB := Complex.betaIntegral_convergent (u := ((c.re + p - σ - 1 : ℝ) : ℂ))
      (v := ((a.re : ℝ) : ℂ)) (by simp; linarith) (by simpa using ha)
    have hB' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hB.norm
    refine hB'.congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only [hw]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs.1,
      show (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by linarith [hs.2])]
    simp only [sub_re, ofReal_re, one_re]
    rw [show c.re + p - σ - 1 - 1 = (p - σ - 1) + (c.re - 1) by ring, Real.rpow_add hs.1]
    ring
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hinner s hs).1
    · refine (hmaj.const_mul (CK * CL * M2)).mono' hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hinner s hs).2
  have hts : ∀ t ∈ Ioi (0:ℝ), ∫ s in Ioo 0 1, G t s =
      K t * (Gamma c * Gamma a * regularizedHGFun {c} {b} (-(t : ℂ))) := by
    intro t ht
    have h := KummerDecayBounds.regularizedHGFun_neg_eq (a := c) (b := b) hc0
        (by rw [hbc]; exact ha) t
    rw [hbc] at h
    simp only [hG]
    rw [integral_const_mul, h, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    field_simp
    rfl
  have hst : ∀ s ∈ Ioo (0:ℝ) 1, ∫ t in Ioi 0, G t s =
      (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) *
        (x ^ (ν / 2) * ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s))) := by
    intro s hs
    have h := KummerIntegrals.laplace_kernel hν0 hx0 hs.1
    rw [← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hG, hE, hK, KummerDecayBounds.eulerKernel]
    rw [hbc, show -(t : ℂ) * s = -(s * t : ℂ) by ring]
    ring
  calc ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) *
        regularizedHGFun {c} {b} (-(t : ℂ))
      = ∫ t : ℝ in Ioi 0, (Gamma c * Gamma a)⁻¹ * ∫ s in Ioo 0 1, G t s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hts t ht]; simp only [hK]; field_simp
    _ = (Gamma c * Gamma a)⁻¹ * ∫ s in Ioo 0 1, ∫ t in Ioi 0, G t s := by
        rw [integral_const_mul, integral_integral_swap hGi]
    _ = (Gamma c * Gamma a)⁻¹ * (x ^ (ν / 2) * ∫ s in Ioo (0:ℝ) 1, (s : ℂ) ^ (c - 1) *
          (1 - (s : ℂ)) ^ (a - 1) * ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s))) := by
        rw [setIntegral_congr_fun measurableSet_Ioo hst, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        ring
    _ = _ := by
        rw [KummerIntegrals.euler_subst_U hx ha, show ν + 2 - c = a - b + ν + 2 by rw [hc]; ring]
        field_simp

/-- The Gaussian cosine integral
`∫₀^∞ cos(2xt) e^{-st²} dt = (√π/2) s^{-1/2} e^{-x²/s}`, for `s > 0`. -/
theorem KummerIntegrals.integral_cos_gauss (x : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, Complex.cos (2 * x * t) * exp (-((t ^ 2 : ℝ) : ℂ) * s) =
      (Real.sqrt π : ℂ) / 2 * ((s : ℂ) ^ (-(1 / 2 : ℂ)) * exp (-(x : ℂ) ^ 2 / s)) := by
  set g : ℝ → ℝ := fun t => Real.cos (2 * x * t) * Real.exp (-(s * t ^ 2)) with hg
  have hfg : ∀ t : ℝ, Complex.cos (2 * x * t) * exp (-((t ^ 2 : ℝ) : ℂ) * s) = (g t : ℂ) := by
    intro t; simp only [hg]; push_cast; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfg t), integral_complex_ofReal]
  have habs : ∫ t, g |t| = 2 * ∫ t in Ioi 0, g t := integral_comp_abs
  have hgabs : (fun t => g |t|) = g := funext fun t => by
    simp only [hg]
    rcases abs_choice t with h | h <;> rw [h]
    simp [mul_neg, Real.cos_neg]
  rw [hgabs] at habs
  have hR : ∫ t in Ioi 0, g t = (∫ t, g t) / 2 := by linarith
  rw [hR]
  have hsplit : ∀ t : ℝ, (g t : ℂ) =
      (cexp (I * ((2 * x : ℝ) : ℂ) * t) * cexp (-(s : ℂ) * (t : ℂ) ^ 2) +
      cexp (I * ((-(2 * x) : ℝ) : ℂ) * t) * cexp (-(s : ℂ) * (t : ℂ) ^ 2)) / 2 := by
    intro t
    simp only [hg]
    push_cast
    rw [Complex.cos, show I * (2 * (x : ℂ)) * t = 2 * x * t * I by ring,
      show I * (-(2 * (x : ℂ))) * t = -(2 * x * t) * I by ring,
      show -((s : ℂ) * (t : ℂ) ^ 2) = -(s : ℂ) * (t : ℂ) ^ 2 by ring]
    ring
  have hI : ∀ T : ℝ, Integrable
      (fun t : ℝ => cexp (I * T * t) * cexp (-(s : ℂ) * (t : ℂ) ^ 2)) := by
    intro T
    refine (integrable_exp_neg_mul_sq hs).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
      show (-(s : ℂ) * (t : ℂ) ^ 2) = ((-s * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re,
      show I * (T : ℂ) * t = ((T * t : ℝ) : ℂ) * I by push_cast; ring]
    simp
  have hsc : 0 < (s : ℂ).re := by simpa using hs
  have h1 := fourierIntegral_gaussian hsc ((2 * x : ℝ) : ℂ)
  have h2 := fourierIntegral_gaussian hsc ((-(2 * x) : ℝ) : ℂ)
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have e1 : -((2 * x : ℝ) : ℂ) ^ 2 / (4 * (s : ℂ)) = -(x : ℂ) ^ 2 / s := by
    push_cast; field_simp; ring
  have e2 : -((-(2 * x) : ℝ) : ℂ) ^ 2 / (4 * (s : ℂ)) = -(x : ℂ) ^ 2 / s := by
    push_cast; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have hr : (π / s) ^ (1 / 2 : ℝ) = Real.sqrt π * s ^ (-(1 / 2) : ℝ) := by
    rw [Real.div_rpow (by positivity) hs.le, ← Real.sqrt_eq_rpow, Real.rpow_neg hs.le]; ring
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  rw [ofReal_cpow (by positivity), ofReal_mul, ofReal_cpow hs.le] at hc
  push_cast at hc
  rw [show (((∫ t, g t) / 2 : ℝ) : ℂ) = ((∫ t, g t : ℝ) : ℂ) / 2 by push_cast; ring,
    integral_complex_ofReal.symm, show (fun t : ℝ => (g t : ℂ)) =
        _ from funext hsplit, integral_div,
    integral_add (hI _) (hI _), h1, h2, hc]
  ring

/-- The cosine transform 13.10.12 in the Euler region `re (B - a) > 0`, before the Kummer
transformation of `U`. -/
theorem KummerIntegrals.cosine_euler {a x : ℝ} {B : ℂ} (hx : 0 < x) (ha : 1 / 2 < a)
    (hB : 0 < (B - a).re) :
    ∫ t : ℝ in Ioi 0, Complex.cos (2 * x * t) * regularizedHGFun {(a : ℂ)} {B} (-(t : ℂ) ^ 2) =
      (Real.sqrt π : ℂ) / (2 * Gamma (a : ℂ)) * exp (-(x : ℂ) ^ 2) *
        kummerU (B - a) (3 / 2 - a) ((x : ℂ) ^ 2) := by
  set A : ℂ := (a : ℂ) with hA
  have hA0 : 0 < A.re := by simp [hA]; linarith
  have hGA := Gamma_ne_zero_of_re_pos hA0
  have hGB := Gamma_ne_zero_of_re_pos hB
  have hBA : B - (B - A) = A := by ring
  set E : ℝ → ℝ → ℂ := fun t s => KummerDecayBounds.eulerKernel A B (t ^ 2) s with hE
  set G : ℝ → ℝ → ℂ := fun t s => Complex.cos (2 * x * t) * E t s with hG
  have hEm : Measurable (Function.uncurry G) := by
    simp only [hG, hE, KummerDecayBounds.eulerKernel]
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    hEm.aestronglyMeasurable
  set w : ℝ → ℝ := fun s => s ^ (a - 1) * (1 - s) ^ ((B - A).re - 1) with hw
  have hcos : ∀ t : ℝ, ‖Complex.cos (2 * x * t)‖ ≤ 1 := fun t => by
    rw [show (2 * (x : ℂ) * t) = ((2 * x * t : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hnG : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, ‖G t s‖ ≤ w s * Real.exp (-s * t ^ 2) := by
    intro s hs t
    simp only [hG, hE]
    rw [norm_mul, KummerDecayBounds.norm_eulerKernel A B hs]
    have hw0 : 0 ≤ Real.exp (-(t ^ 2 * s)) * s ^ (A.re - 1) * (1 - s) ^ ((B - A).re - 1) := by
      have := hs.1; have : 0 < 1 - s := by linarith [hs.2]
      positivity
    calc ‖Complex.cos (2 * x * t)‖ * (Real.exp (-(t ^ 2 * s)) * s ^ (A.re - 1) *
          (1 - s) ^ ((B - A).re - 1))
        ≤ 1 * (Real.exp (-(t ^ 2 * s)) * s ^ (A.re - 1) * (1 - s) ^ ((B - A).re - 1)) := by
          gcongr; exact hcos t
      _ = _ := by simp only [hw, hA, ofReal_re]; ring_nf
  have hinner : ∀ s ∈ Ioo (0:ℝ) 1, IntegrableOn (fun t => G t s) (Ioi 0) ∧
      ∫ t in Ioi 0, ‖G t s‖ ≤ Real.sqrt π / 2 * (s ^ (-(1 / 2) : ℝ) * w s) := by
    intro s hs
    have hI := (integrable_exp_neg_mul_sq hs.1).integrableOn (s := Ioi (0:ℝ))
    have hInt : IntegrableOn (fun t => G t s) (Ioi 0) :=
      (hI.const_mul (w s)).mono'
          ((hEm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun t => hnG s hs t)
    refine ⟨hInt, ?_⟩
    calc ∫ t in Ioi 0, ‖G t s‖ ≤ ∫ t in Ioi 0, w s * Real.exp (-s * t ^ 2) :=
          setIntegral_mono_on hInt.norm (hI.const_mul _) measurableSet_Ioi fun t _ => hnG s hs t
      _ = w s * (Real.sqrt (π / s) / 2) := by rw [integral_const_mul, integral_gaussian_Ioi]
      _ = _ := by
          rw [Real.sqrt_div' _ hs.1.le, Real.sqrt_eq_rpow s, Real.rpow_neg hs.1.le]; ring
  have hmaj : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * w s) (Ioo 0 1) := by
    have hB' := Complex.betaIntegral_convergent (u := ((a - 1 / 2 : ℝ) : ℂ))
      (v := (((B - A).re : ℝ) : ℂ)) (by simp; linarith) (by simpa using hB)
    have hB'' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hB'.norm
    refine hB''.congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only [hw]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs.1,
      show (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by linarith [hs.2])]
    simp only [sub_re, ofReal_re, one_re]
    rw [show a - 1 / 2 - 1 = -(1 / 2) + (a - 1) by ring, Real.rpow_add hs.1]
    ring
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hinner s hs).1
    · refine (hmaj.const_mul (Real.sqrt π / 2)).mono' hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hinner s hs).2
  have hts : ∀ t : ℝ, ∫ s in Ioo 0 1, G t s =
      Complex.cos (2 * x * t) * (Gamma A * Gamma (B - A) *
        regularizedHGFun {A} {B} (-(t : ℂ) ^ 2)) := by
    intro t
    have h := KummerDecayBounds.regularizedHGFun_neg_eq (a := A) (b := B) (t := t ^ 2) hA0 hB
    rw [show (((t ^ 2 : ℝ)) : ℂ) = (t : ℂ) ^ 2 by push_cast; ring] at h
    simp only [hG]
    rw [integral_const_mul, h, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    field_simp
    rfl
  have hst : ∀ s ∈ Ioo (0:ℝ) 1, ∫ t in Ioi 0, G t s =
      (s : ℂ) ^ (A - 1) * (1 - (s : ℂ)) ^ ((B - A) - 1) *
        ((Real.sqrt π : ℂ) / 2 * ((s : ℂ) ^ (-(1 / 2 : ℂ)) * exp (-((x : ℂ) ^ 2) / s))) := by
    intro s hs
    have h := KummerIntegrals.integral_cos_gauss x hs.1
    rw [show -((x : ℂ) ^ 2) = -(x : ℂ) ^ 2 by ring, ← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hG, hE, KummerDecayBounds.eulerKernel]
    ring
  have hX : 0 < ((x : ℂ) ^ 2).re := by
    rw [← ofReal_pow, ofReal_re]; positivity
  have hsub := KummerIntegrals.euler_subst_U (a := B - A) (c := A) (ν := -(1 / 2)) hX hB
  rw [show -(-(1 / 2 : ℂ) + 1) = -(1 / 2) by ring,
    show -(1 / 2 : ℂ) + 2 - A = 3 / 2 - A by ring] at hsub
  calc ∫ t : ℝ in Ioi 0, Complex.cos (2 * x * t) * regularizedHGFun {A} {B} (-(t : ℂ) ^ 2)
      = ∫ t : ℝ in Ioi 0, (Gamma A * Gamma (B - A))⁻¹ * ∫ s in Ioo 0 1, G t s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [hts t]; field_simp
    _ = (Gamma A * Gamma (B - A))⁻¹ * ∫ s in Ioo 0 1, ∫ t in Ioi 0, G t s := by
        rw [integral_const_mul, integral_integral_swap hGi]
    _ = (Gamma A * Gamma (B - A))⁻¹ * ((Real.sqrt π : ℂ) / 2 * ∫ s in Ioo (0:ℝ) 1,
          (s : ℂ) ^ (A - 1) * (1 - (s : ℂ)) ^ ((B - A) - 1) *
            ((s : ℂ) ^ (-(1 / 2 : ℂ)) * exp (-((x : ℂ) ^ 2) / s))) := by
        rw [setIntegral_congr_fun measurableSet_Ioo hst, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        ring
    _ = _ := by
        rw [hsub]
        field_simp

end HankelKernel

open Set in
/-- A cosine transform of `𝐌`. For `a ≤ 1/2` the integral converges only conditionally,
which Lean's integral does not capture, so `1/2 < a` is required. -/
@[dlmf 13.10.E12]
theorem cosine_regularizedHGFun {a b x : ℝ} (hx : 0 < x) (ha : 1 / 2 < a) :
    ∫ t : ℝ in Set.Ioi 0,
        Complex.cos (2 * x * t) * regularizedHGFun {(a : ℂ)} {(b : ℂ)} (-(t : ℂ) ^ 2) =
      (Real.sqrt π : ℂ) / (2 * Gamma (a : ℂ)) * (x : ℂ) ^ (2 * (a : ℂ) - 1) *
        exp (-(x : ℂ) ^ 2) *
        kummerU (b - 1 / 2) (a + 1 / 2) (x ^ 2) := by
  set A : ℂ := (a : ℂ) with hA
  have hAre : A.re = a := by simp [hA]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hX0 : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hx0
  set F : ℂ → ℂ := fun B => ∫ t : ℝ in Ioi 0,
    Complex.cos (2 * x * t) * regularizedHGFun {A} {B} (-(t : ℂ) ^ 2) with hF
  set H : ℂ → ℂ := fun B => (Real.sqrt π : ℂ) / (2 * Gamma A) * exp (-(x : ℂ) ^ 2) *
    kummerU (B - A) (3 / 2 - A) ((x : ℂ) ^ 2) with hH
  have hFH : ∀ B : ℂ, 0 < (B - A).re → F B = H B := fun B hB =>
      KummerIntegrals.cosine_euler hx ha hB
  set ε := (a - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hFd : Differentiable ℂ F := by
    refine differentiableOn_univ.mp (Complex.differentiableOn_integral_Ioi_of_locally_dominated
      (Φ := fun B t => Complex.cos (2 * x * t) * regularizedHGFun {A} {B} (-(t : ℂ) ^ 2))
      isOpen_univ 0 ?_ ?_ ?_)
    · intro B _
      exact ((by fun_prop : Continuous fun t : ℝ => Complex.cos (2 * x * t)).mul
        (continuous_regularizedConfluent.comp (by fun_prop :
          Continuous fun t : ℝ => (A, B, -(t : ℂ) ^ 2)))).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      exact ((differentiable_regularizedConfluent_comp (A := fun _ => A) (B := fun w => w)
        (differentiable_const A) differentiable_id (-(t : ℂ) ^ 2)).const_mul _).differentiableOn
    · intro B₀ _
      obtain ⟨C, hC⟩ := exists_eventually_norm_regularizedHGFun_neg_le A B₀ hε0
      have htend : Tendsto (fun w : ℂ => (A, w)) (𝓝 B₀) (𝓝 (A, B₀)) :=
        ((continuous_const.prodMk continuous_id).tendsto B₀)
      refine ⟨_, htend.eventually hC, fun t => C * (1 + t ^ 2) ^ (-A.re + ε), ?_, ?_⟩
      · have hI := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
          (r := 2 * (a - ε)) (by simp; rw [hε]; linarith)).integrableOn (s := Ioi (0:ℝ))
        refine IntegrableOn.congr_fun (Integrable.const_mul hI C) (fun t _ => ?_)
          measurableSet_Ioi
        simp only [Real.norm_eq_abs, sq_abs, hAre]
        congr 2; ring
      · refine Eventually.of_forall fun t y hy => ?_
        have h := hy (t ^ 2) (sq_nonneg t)
        rw [show (((t ^ 2 : ℝ)) : ℂ) = (t : ℂ) ^ 2 by push_cast; ring] at h
        have hc : ‖Complex.cos (2 * x * t)‖ ≤ 1 := by
          rw [show (2 * (x : ℂ) * t) = ((2 * x * t : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
            norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        rw [norm_mul]
        calc ‖Complex.cos (2 * x * t)‖ * ‖regularizedHGFun {A} {y} (-(t : ℂ) ^ 2)‖
            ≤ 1 * (C * (1 + t ^ 2) ^ (-A.re + ε)) :=
              mul_le_mul hc h (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
  have hHd : Differentiable ℂ H :=
    ((KummerIntegrals.differentiable_kummerU_fst (3 / 2 - A) hX0).comp
      (differentiable_id.sub_const A)).const_mul _
  have heq : F = H := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hFd.analyticAt z)
      (fun z _ => hHd.analyticAt z) (z₀ := A + 1) ?_
    have hopen : IsOpen {w : ℂ | 0 < (w - A).re} :=
      isOpen_lt continuous_const (continuous_re.comp (continuous_id.sub continuous_const))
    filter_upwards [hopen.mem_nhds (by simp : (0:ℝ) < (A + 1 - A).re)] with w hw
    exact hFH w hw
  have h := congrFun heq (b : ℂ)
  simp only [hF, hH] at h
  rw [h, kummerU_kummer_transform_all _ _ hX0,
    show (b : ℂ) - A - (3 / 2 - A) + 1 = b - 1 / 2 by ring,
    show (2 : ℂ) - (3 / 2 - A) = A + 1 / 2 by ring]
  have hp : ((x : ℂ) ^ 2) ^ (1 - (3 / 2 - A)) = (x : ℂ) ^ (2 * A - 1) := by
    rw [sq, mul_cpow_ofReal_nonneg hx.le hx.le, ← cpow_add _ _ hx0]; ring_nf
  rw [hp]
  ring

end DLMF.Confluent
end
end
