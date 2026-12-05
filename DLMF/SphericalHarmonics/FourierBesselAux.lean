/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Analytic helpers for the Fourier–Bessel reduction

Polar coordinates for integrable functions, termwise integration of an exponential series on
the unit sphere, the series of the regularized `₀F₁`, and Gaussian subordination of negative
powers `‖x‖^{-2s}` tested against Schwartz functions. Used in
`DLMF.SphericalHarmonics.FourierBessel` (Andrews–Askey–Roy, §9.10).
-/

public section

open MeasureTheory MvPolynomial Set Metric
open scoped Real SchwartzMap

noncomputable section

namespace DLMF.SphericalHarmonics

/-- Polar coordinates for an integrable function, with unnormalized surface measure. -/
theorem integral_eq_integral_radial_sphere {n : ℕ} (hn : 1 ≤ n)
    (F : EuclideanSpace ℝ (Fin n) → ℂ) (G : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ)
    (hFG : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      F x = G (homeomorphUnitSphereProd _ x).1 ‖(x : EuclideanSpace ℝ (Fin n))‖)
    (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), ((r ^ (n - 1) : ℝ) : ℂ) *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G u r
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by
      intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) h; simp at this⟩⟩
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).measurableEmbedding
  have hcomp : (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) => G p.1 p.2) ∘
      homeomorphUnitSphereProd _ =
        fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) => F x := by
    funext x
    simp [hFG x]
  have hint : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) =>
      G p.1 p.2) (μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin n)) - 1))) := by
    rw [← hmp.integrable_comp_emb hemb, hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hF.integrableOn
  calc ∫ x, F x ∂μ
      = ∫ x : ({(0)}ᶜ : Set (EuclideanSpace ℝ (Fin n))), F x ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F,
          restrict_compl_singleton]
    _ = ∫ p, G p.1 p.2 ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin n)) - 1)) := by
        rw [← hmp.integral_comp hemb (fun p => G p.1 p.2)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simpa using (congrFun hcomp x).symm)
    _ = _ := by
      rw [integral_prod_symm _ hint]
      simp only [Measure.volumeIoiPow, ENNReal.ofReal, finrank_euclideanSpace, Fintype.card_fin]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (n - 1)) •
          ∫ u, G u a ∂μ.toSphere,
        setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
      · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), Complex.real_smul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Termwise integration of the exponential series against a bounded continuous function on
the unit sphere. -/
theorem hasSum_integral_sphere_exp_mul {n : ℕ} (c : ℂ)
    (t g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) (ht : Continuous t)
    (hg : Continuous g) (ht1 : ∀ ξ, ‖t ξ‖ ≤ 1) :
    HasSum (fun m : ℕ => c ^ m / m.factorial *
        ∫ ξ, t ξ ^ m * g ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (∫ ξ, Complex.exp (c * t ξ) * g ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ ξ, ‖g ξ‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨M, fun ξ => hM ξ (Set.mem_univ _)⟩
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun m _ => ‖c‖ ^ m / m.factorial * M)
    (fun m => (continuous_const.mul ((ht.pow m).mul hg)).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun ξ => ?_)
    (Filter.Eventually.of_forall fun _ => (Real.summable_pow_div_factorial ‖c‖).mul_right M)
    (integrable_const _) (Filter.Eventually.of_forall fun ξ => ?_)
  · rw [norm_mul, norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_natCast]
    have h1 : ‖t ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (ht1 ξ)
    calc ‖c‖ ^ m / m.factorial * (‖t ξ‖ ^ m * ‖g ξ‖)
        ≤ ‖c‖ ^ m / m.factorial * (1 * M) := by gcongr; exact hM ξ
      _ = _ := by ring
  · have h := (NormedSpace.expSeries_div_hasSum_exp (c * t ξ)).mul_right (g ξ)
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 2 with m
    rw [mul_pow]
    ring

/-- The defining series of the regularized `₀F₁`. -/
theorem hasSum_regularizedHGFun_empty (b z : ℂ) :
    HasSum (fun j : ℕ => z ^ j / (j.factorial * Complex.Gamma (b + j)))
      (Complex.regularizedHGFun ∅ {b} z) := by
  have h := (Complex.summable_pow_mul_regularizedHGFunCoeff_zero (b := {b}) z).hasSum
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  convert h using 1
  · funext j
    simp [Complex.regularizedHGFunCoeff, div_eq_mul_inv]
  · simp [smul_eq_mul, mul_comm]

/-- `‖x‖^γ ‖ψ x‖` is integrable for a Schwartz function `ψ` when `-n < γ`. -/
theorem integrable_norm_rpow_mul_schwartz {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : -(n : ℝ) < γ)
    (m : ℕ) (hm : γ ≤ m) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ γ * ‖ψ x‖) := by
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ γ * ‖ψ x‖) :=
    ((measurable_norm.pow_const γ).mul ψ.continuous.norm.measurable).aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
    integrableOn_union]
  constructor
  · refine integrableOn_ball_of_norm_le_rpow (by omega) (α := -γ)
      (C := SchwartzMap.seminorm ℂ 0 0 ψ) (by rw [hN]; linarith)
      (Filter.Eventually.of_forall fun x => ?_) hmeas
    rw [neg_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_le_seminorm ℂ x)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · refine ((ψ.integrable_pow_mul volume m).integrableOn).mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).mpr (Filter.Eventually.of_forall
      fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hm

/-- Integrability of the Gamma kernel `t^{a-1} e^{-rt}` on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)).ne'

/-- Subordination of a negative power to Gaussians:
`|x|^{-2s} = π^s / Γ(s) ∫₀^∞ t^{s-1} e^{-πt|x|²} dt` for `x ≠ 0` and `0 < re s`. -/
theorem norm_cpow_eq_integral_gaussian {E : Type*} [NormedAddCommGroup E] {x : E}
    (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (‖x‖ : ℂ) ^ (-(2 * s)) = (Real.pi : ℂ) ^ s / Complex.Gamma s *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-Real.pi * t * ‖x‖ ^ 2) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr : 0 < Real.pi * ‖x‖ ^ 2 := by positivity
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-Real.pi * t * ‖x‖ ^ 2) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
        Complex.exp (-(((Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; ring_nf
  rw [hcongr, h]
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hpi : (Real.pi : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  rw [show ((1 : ℂ) / ((Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ)) = ((Real.pi⁻¹ * (‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) by
      push_cast; field_simp,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    Complex.ofReal_inv, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne),
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne),
    Complex.ofReal_pow, ← Complex.cpow_natCast]
  have h2 : ((‖x‖ : ℂ) ^ ((2 : ℕ) : ℂ)) ^ s = (‖x‖ : ℂ) ^ (2 * s) := by
    rw [← Complex.cpow_mul]
    · norm_num
    all_goals simp [Complex.mul_im, Complex.log_im, Complex.arg_ofReal_of_nonneg hx0.le,
      Real.pi_pos, Real.pi_pos.le]
  have h2s : (‖x‖ : ℂ) ^ (2 * s) ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
  rw [h2, Complex.cpow_neg]
  field_simp

/-- A homogeneous polynomial of degree `k` is bounded by a constant times `‖x‖^k`. -/
theorem exists_norm_eval_le_of_isHomogeneous {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) :
    ∃ M, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ‖eval (fun i => (x i : ℂ)) P‖ ≤ M * ‖x‖ ^ k := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => eval (fun i => (x i : ℂ)) P :=
    (MvPolynomial.continuous_eval P).comp (by fun_prop)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hx : x = ‖x‖ • (‖x‖⁻¹ • x) := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have hmem : ‖x‖⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have he : eval (fun i => (x i : ℂ)) P =
      (‖x‖ : ℂ) ^ k * eval (fun i => ((‖x‖⁻¹ • x) i : ℂ)) P := by
    rw [← hP.eval_smul]
    conv_lhs => rw [hx]
    exact congrArg (fun v => eval v P) (funext fun i => by simp [PiLp.smul_apply])
  rw [he, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM _ hmem).trans (le_max_left _ _)) (by positivity)

/-- Gaussian subordination of `‖x‖^{-2s} P(x)` tested against a Schwartz function:
`∫ ‖x‖^{-2s} P ψ = π^s / Γ(s) ∫₀^∞ t^{s-1} ∫ e^{-πt‖x‖²} P ψ dx dt`. -/
theorem integral_norm_cpow_mul_eq_integral_gaussian {n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous k) {s : ℂ} (hs : 0 < s.re)
    (hsn : 2 * s.re - k < n) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (-(2 * s)) * eval (fun i => (x i : ℂ)) P * ψ x =
      (Real.pi : ℂ) ^ s / Complex.Gamma s * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp (-Real.pi * t * ‖x‖ ^ 2) * eval (fun i => (x i : ℂ)) P * ψ x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by
      intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) h; simp at this⟩⟩
  set K : EuclideanSpace ℝ (Fin n) × ℝ → ℂ := fun p =>
    (p.2 : ℂ) ^ (s - 1) * Complex.exp (-Real.pi * p.2 * ‖p.1‖ ^ 2) *
      (eval (fun i => (p.1 i : ℂ)) P * ψ p.1) with hK
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ≠ 0 := by
    simp only [ae_iff, not_not, ofPred_eq_eq_singleton, measure_singleton]
  set σ := s.re
  obtain ⟨M, -, hM⟩ := exists_norm_eval_le_of_isHomogeneous hP
  have hmeas : AEStronglyMeasurable K (volume.prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hK]
    have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.2 : ℂ) ^ (s - 1) :=
      (Complex.measurable_ofReal.comp measurable_snd).pow_const _
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        Complex.exp (-Real.pi * p.2 * ‖p.1‖ ^ 2) := by
      fun_prop
    have h3 : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => eval (fun i => (p.1 i : ℂ)) P :=
      (MvPolynomial.continuous_eval P).comp (by fun_prop)
    have h4 : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => ψ p.1 :=
      ψ.continuous.comp continuous_fst
    exact (h1.mul h2.measurable).mul (h3.measurable.mul h4.measurable)
  -- the norm of the kernel on `t > 0`
  have hnormK (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t) : ‖K (x, t)‖ =
      ‖eval (fun i => (x i : ℂ)) P * ψ x‖ *
        (t ^ (σ - 1) * Real.exp (-((Real.pi * ‖x‖ ^ 2) * t))) := by
    simp only [hK, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    rw [show (s - 1).re = σ - 1 by simp [σ],
      show (-Real.pi * (t : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-(Real.pi * ‖x‖ ^ 2 * t) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    ring
  have hint : Integrable K (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hmeas]
    constructor
    · refine (hae.and hmeas.prodMk_left).mono fun x ⟨hx, hxm⟩ => ?_
      have hr : 0 < Real.pi * ‖x‖ ^ 2 := by positivity [norm_pos_iff.mpr hx]
      refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi hs hr).const_mul
        ‖eval (fun i => (x i : ℂ)) P * ψ x‖).mono' ?_ ?_
      · exact hxm
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun t ht => (hnormK x t ht).le)
    · refine ((integrable_norm_rpow_mul_schwartz hn (γ := k - 2 * σ) (by linarith) k
        (by linarith [hs]) ψ).const_mul (M * Real.Gamma σ * Real.pi ^ (-σ))).mono'
        hmeas.norm.integral_prod_right' (hae.mono fun x hx => ?_)
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hr : 0 < Real.pi * ‖x‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => hnormK x t ht),
        integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr]
      have h1 : (1 / (Real.pi * ‖x‖ ^ 2)) ^ σ = (Real.pi ^ σ * ‖x‖ ^ (2 * σ))⁻¹ := by
        rw [one_div, Real.inv_rpow hr.le, Real.mul_rpow Real.pi_pos.le (by positivity),
          ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le]
        norm_num
      have h2 : Real.pi ^ (-σ) = (Real.pi ^ σ)⁻¹ := Real.rpow_neg Real.pi_pos.le _
      have h3 : ‖x‖ ^ ((k : ℝ) - 2 * σ) = ‖x‖ ^ k / ‖x‖ ^ (2 * σ) := by
        rw [Real.rpow_sub hx0, Real.rpow_natCast]
      have key : ‖eval (fun i => (x i : ℂ)) P‖ * ‖ψ x‖ ≤ M * ‖x‖ ^ k * ‖ψ x‖ :=
        mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      rw [h1, h2, h3, norm_mul]
      calc ‖eval (fun i => (x i : ℂ)) P‖ * ‖ψ x‖ *
            ((Real.pi ^ σ * ‖x‖ ^ (2 * σ))⁻¹ * Real.Gamma σ)
          = (‖eval (fun i => (x i : ℂ)) P‖ * ‖ψ x‖) *
            (Real.Gamma σ / (Real.pi ^ σ * ‖x‖ ^ (2 * σ))) := by ring
        _ ≤ (M * ‖x‖ ^ k * ‖ψ x‖) * (Real.Gamma σ / (Real.pi ^ σ * ‖x‖ ^ (2 * σ))) := by
            gcongr
        _ = _ := by field_simp
  calc _ = ∫ x : EuclideanSpace ℝ (Fin n), (Real.pi : ℂ) ^ s / Complex.Gamma s *
        ∫ t in Ioi (0 : ℝ), K (x, t) := by
        refine integral_congr_ae (hae.mono fun x hx => ?_)
        simp only [hK]
        rw [norm_cpow_eq_integral_gaussian hx hs, integral_mul_const]
        ring
    _ = _ := by
      rw [integral_const_mul, integral_integral_swap hint]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [hK]
      rw [← integral_const_mul]
      congr 1; funext x; ring

/-- `‖x‖^μ P(x/‖x‖) = ‖x‖^{μ-k} P(x)` for `x ≠ 0` and `P` homogeneous of degree `k`. -/
theorem norm_cpow_mul_eval_div_norm {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (μ : ℂ) :
    (‖x‖ : ℂ) ^ μ * eval (fun i => (x i / ‖x‖ : ℂ)) P =
      (‖x‖ : ℂ) ^ (μ - k) * eval (fun i => (x i : ℂ)) P := by
  have hx0 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have he : eval (fun i => (x i / ‖x‖ : ℂ)) P =
      ((‖x‖ : ℂ)⁻¹) ^ k * eval (fun i => (x i : ℂ)) P := by
    rw [← hP.eval_smul]
    exact congrArg (fun v => eval v P) (funext fun i => by simp [div_eq_inv_mul])
  rw [he, Complex.cpow_sub _ _ hx0, Complex.cpow_natCast, inv_pow]
  ring

end DLMF.SphericalHarmonics
