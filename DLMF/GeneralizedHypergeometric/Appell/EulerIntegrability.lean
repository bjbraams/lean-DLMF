/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.EulerBranches
public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.GeneralizedHypergeometric.Appell.SeriesAndDifferentialEquations
import DLMF.GeneralizedHypergeometric.Appell.Series
import DLMF.GeneralizedHypergeometric.Appell.BurchnallChaundy
import DLMF.GeneralizedHypergeometric.Appell.EulerF4
import DLMFMathlib.Analysis.Integral.WeightedSeries
import DLMF.GeneralizedHypergeometric.Appell.TriangleDirichlet
import DLMF.GeneralizedHypergeometric.Appell.ComposedF4
import DLMF.GeneralizedHypergeometric.GHATools
import DLMF.Hypergeometric.AppellF4
import DLMF.Hypergeometric.Continuation
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.RingTheory.Finiteness.Prod
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Integrability and analyticity of the Appell Euler integrals

Integrability, analyticity and germs of the Euler integrals for `F₁`, `F₂`, `F₃`, and
integrability of the Euler integral for `F₄`.

## Main results

* `integrable_appellF1_euler`, `appellF1_euler_analytic`, `appellF1_euler_germ`: the Euler integral
  of `F₁`, DLMF 16.15.1; likewise for `F₂`, `F₃` (16.15.2–16.15.3).
* `integrable_appellF4_euler`: integrability of the Euler integral of `F₄` (DLMF 16.15.4).

-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat Interval

namespace DLMF.Hypergeometric

/-! ## Euler integral branches with actual integrability -/

/-- The segment from `1` to `1 - w` stays in the slit plane. -/
private lemma one_sub_mul_mem_slitPlane_of_one_sub_mem {w : ℂ} (hw : 1 - w ∈ slitPlane) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    1 - (u:ℂ) * w ∈ slitPlane := by
  have := starConvex_one_slitPlane.add_smul_mem (y := -w) (by simpa [sub_eq_add_neg] using hw)
    hu.1 hu.2
  convert this using 1
  simp [Complex.real_smul]
  ring

/-- A reciprocal principal power of a slit-valued continuous function is bounded on a compact set.
-/
private lemma exists_norm_inv_cpow_le_of_isCompact {α : Type*} [TopologicalSpace α]
    {f : α → ℂ} {s : Set α}
    (hs : IsCompact s) (hf : ContinuousOn f s)
    (hslit : ∀ u ∈ s, f u ∈ slitPlane) (b : ℂ) :
    ∃ M : ℝ, ∀ u ∈ s, ‖(f u ^ b)⁻¹‖ ≤ M := by
  have hc : ContinuousOn (fun u => (f u ^ b)⁻¹) s := by
    refine ContinuousOn.inv₀ (hf.cpow_const hslit) fun u hu => ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => slitPlane_ne_zero (hslit u hu) h.1
  exact hs.exists_bound_of_continuousOn hc

/-- The Euler beta kernel is integrable on `[0,1]`. -/
private lemma integrableOn_betaKernel {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(u-1) * (1 - (t:ℂ))^(v-1)) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Complex.betaIntegral_convergent hu hv

/-- The product of two beta kernels is integrable on the unit square. -/
lemma integrableOn_norm_betaKernel_mul_norm_betaKernel {u v u' v' : ℂ} (hu : 0 < u.re)
    (hv : 0 < v.re)
    (hu' : 0 < u'.re) (hv' : 0 < v'.re) :
    IntegrableOn (fun p : ℝ × ℝ => ‖(p.1:ℂ)^(u-1) * (1 - (p.1:ℂ))^(v-1)‖ *
      ‖(p.2:ℂ)^(u'-1) * (1 - (p.2:ℂ))^(v'-1)‖) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integrableOn_betaKernel hu hv).norm.mul_prod (integrableOn_betaKernel hu' hv').norm

/-- The set where `1 - x` lies in the slit plane is open. -/
private lemma isOpen_one_sub_mem_slitPlane : IsOpen {x : ℂ | 1 - x ∈ slitPlane} :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- A closed ball on which `1 - x` stays in the slit plane. -/
private lemma exists_closedBall_one_sub_mem_slitPlane {x₀ : ℂ} (hx : 1 - x₀ ∈ slitPlane) :
    ∃ r > 0, Metric.closedBall x₀ r ⊆ {x : ℂ | 1 - x ∈ slitPlane} := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_one_sub_mem_slitPlane x₀ hx
  exact ⟨r / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩

/-- Uniform bound for `(1 - u x)^(-b)` over `u ∈ [0,1]` and `x` in a slit-admissible closed ball. -/
private lemma exists_norm_inv_one_sub_mul_cpow_le {x₀ : ℂ} {r : ℝ}
    (hr : Metric.closedBall x₀ r ⊆ {x : ℂ | 1 - x ∈ slitPlane}) (b : ℂ) :
    ∃ M : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ x ∈ Metric.closedBall x₀ r, ‖((1 - (u:ℂ) * x) ^ b)⁻¹‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_inv_cpow_le_of_isCompact (f := fun q : ℝ × ℂ => 1 - (q.1:ℂ) * q.2)
    (isCompact_Icc.prod (isCompact_closedBall x₀ r)) (by fun_prop)
    (fun q hq => one_sub_mul_mem_slitPlane_of_one_sub_mem (hr hq.2) hq.1) b
  exact ⟨M, fun u hu x hx => hM (u, x) ⟨hu, hx⟩⟩

/-- Differentiability of `x ↦ (1 - u x)^(-b)` on the Euler domain. -/
private lemma differentiableAt_inv_one_sub_mul_cpow {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {x : ℂ}
    (hx : 1 - x ∈ slitPlane) (b : ℂ) :
    DifferentiableAt ℂ (fun x : ℂ => ((1 - (u:ℂ) * x) ^ b)⁻¹) x := by
  have hs := one_sub_mul_mem_slitPlane_of_one_sub_mem hx hu
  refine (((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).cpow
    (differentiableAt_const b) hs).inv ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => slitPlane_ne_zero hs h.1

/-- The square-slit condition is open. -/
private lemma eventually_appellSquareSlit {p₀ : ℂ × ℂ} (h : AppellSquareSlit p₀) :
    ∀ᶠ p in 𝓝 p₀, AppellSquareSlit p := by
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p q => 1 - (q.1:ℂ) * p.1 - (q.2:ℂ) * p.2 ∈ slitPlane) (fun q hq => by
      have hc : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.1:ℂ) * z.1.1 -
          (z.2.2:ℂ) * z.1.2 := by
        fun_prop
      exact hc.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (h q.1 hq.1 q.2 hq.2)))
  filter_upwards [this] with p hp u hu v hv
  exact hp (u, v) ⟨hu, hv⟩

/-- The F2/F4 Euler domain is open. -/
lemma isOpen_appellSquareSlit : IsOpen {p : ℂ × ℂ | AppellSquareSlit p} :=
  isOpen_iff_mem_nhds.mpr fun _ hp => eventually_appellSquareSlit hp

/-- A closed ball inside the F2/F4 Euler domain. -/
lemma exists_closedBall_appellSquareSlit {p₀ : ℂ × ℂ} (h : AppellSquareSlit p₀) :
    ∃ r > 0, ∀ p ∈ Metric.closedBall p₀ r, AppellSquareSlit p := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_appellSquareSlit p₀ h
  exact ⟨r / 2, by positivity, fun p hp => hsub (Metric.closedBall_subset_ball (by linarith) hp)⟩

/-- A uniform bound for a reciprocal power along the square, for parameters near a point. -/
lemma exists_norm_inv_cpow_le_square {p₀ : ℂ × ℂ} {r : ℝ}
    {f : (ℂ × ℂ) × (ℝ × ℝ) → ℂ} (hf : Continuous f)
    (hs : ∀ p ∈ Metric.closedBall p₀ r, ∀ q ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, f (p, q) ∈ slitPlane)
    (b : ℂ) :
    ∃ M : ℝ, ∀ p ∈ Metric.closedBall p₀ r, ∀ q ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      ‖(f (p, q) ^ b)⁻¹‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_inv_cpow_le_of_isCompact (f := f)
    ((isCompact_closedBall p₀ r).prod (isCompact_Icc.prod isCompact_Icc)) hf.continuousOn
    (fun z hz => hs z.1 hz.1 z.2 hz.2) b
  exact ⟨M, fun p hp q hq => hM (p, q) ⟨hp, hq⟩⟩

/-- Differentiability of the square-integral denominator power. -/
lemma differentiableAt_inv_one_sub_mul_sub_mul_cpow {p : ℂ × ℂ} {u v : ℝ}
    (hs : 1 - (u:ℂ) * p.1 - (v:ℂ) * p.2 ∈ slitPlane) (b : ℂ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => ((1 - (u:ℂ) * p.1 - (v:ℂ) * p.2) ^ b)⁻¹) p := by
  have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1 - (u:ℂ) * p.1 - (v:ℂ) * p.2) p := by fun_prop
  refine (hf.cpow (differentiableAt_const b) hs).inv ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => slitPlane_ne_zero hs h.1

/-- Absolute convergence of the binomial series `∑ (b)ₘ xᵐ/m!` in the unit disk. -/
private lemma summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one (b : ℂ) {x : ℂ}
    (hx : ‖x‖ < 1) :
    Summable fun m : ℕ => ‖pochhammer b m / m ! * x ^ m‖ := by
  set σ := 2 / (1 + ‖x‖) with hσ
  have hx0 := norm_nonneg x
  have hσ1 : 1 < σ := by rw [hσ, lt_div_iff₀ (by linarith)]; linarith
  have hσx : σ * ‖x‖ < 1 := by
    rw [hσ, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  obtain ⟨C, hC0, hC⟩ := norm_pochhammer_le_mul_factorial b hσ1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) hσx).mul_left C)
  have hf : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, div_mul_eq_mul_div,
    div_le_iff₀ hf, mul_pow]
  calc ‖pochhammer b m‖ * ‖x‖ ^ m ≤ (C * σ ^ m * m !) * ‖x‖ ^ m := by gcongr; exact hC m
    _ = _ := by ring

/-- Binomially weighted bound for the two-variable binomial coefficients. -/
private lemma exists_norm_pochhammer_add_div_factorial_mul_le (a : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, ∀ q : ℕ × ℕ, ‖pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ)‖ ≤
      C * σ ^ (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_pochhammer_le_mul_factorial a hσ
  refine ⟨C, fun ⟨m, n⟩ => ?_⟩
  have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hfac : ((m + n) ! : ℝ) = ((m + n).choose m : ℝ) * m ! * n ! := by
    have := Nat.add_choose_mul_factorial_mul_factorial m n
    rw [← Nat.choose_symm_add] at this
    exact_mod_cast this.symm
  simp only
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc ‖pochhammer a (m + n)‖ ≤ C * σ ^ (m + n) * (m + n) ! := hC _
    _ = _ := by rw [hfac]; ring

/-- The two-variable binomial series `(1-s-t)^(-a) = ∑ (a)ₘ₊ₙ sᵐ tⁿ/(m! n!)`. -/
private lemma hasSum_two_var_binomial (a : ℂ) {s t : ℂ} (hst : ‖s‖ + ‖t‖ < 1) :
    HasSum (fun q : ℕ × ℕ => pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ) * s ^ q.1 * t ^ q.2)
      ((1 - s - t) ^ (-a)) ∧
    Summable (fun q : ℕ × ℕ => ‖pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ) * s ^ q.1 *
        t ^ q.2‖) := by
  set f := fun q : ℕ × ℕ => pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ) * s ^ q.1 *
      t ^ q.2 with hf
  have hnorm : Summable fun q => ‖f q‖ := by
    obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_diamond
      (fun q : ℕ × ℕ => pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ))
      (fun _ hσ => exists_norm_pochhammer_add_div_factorial_mul_le a hσ) hst
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hS
    simp only [hf, norm_mul, norm_pow]
    have := norm_nonneg (pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ))
    have hA0 : 0 ≤ A := (norm_nonneg _).trans hA.le
    gcongr
  refine ⟨?_, hnorm⟩
  have hT := (Summable.of_norm hnorm).hasSum
  have hT' : HasSum (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) (∑' q, f q) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).mpr hT
  have hfib : ∀ N : ℕ, HasSum (fun c : Finset.antidiagonal N =>
      (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨N, c⟩)
          (pochhammer a N / N ! * (s + t) ^ N) := by
    intro N
    convert hasSum_fintype (fun c : Finset.antidiagonal N =>
      (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨N, c⟩) using 1
    rw [(Commute.all s t).add_pow', Finset.mul_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨⟨m, n⟩, hc⟩ := c
    have hmn : m + n = N := Finset.mem_antidiagonal.mp hc
    subst hmn
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply,
        hf, nsmul_eq_mul]
    have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hfac : (((m + n) ! : ℕ) : ℂ) = ((m + n).choose m : ℂ) * m ! * n ! := by
      have := Nat.add_choose_mul_factorial_mul_factorial m n
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this.symm
    have hC : ((m + n).choose m : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [hfac]
    field_simp
  have hG := hT'.sigma hfib
  have hst' : ‖s + t‖ < 1 := (norm_add_le s t).trans_lt hst
  have h1 := hasSum_pochhammer_div_factorial (β := a) hst'
  rw [show 1 - s - t = 1 - (s + t) by ring, h1.unique hG]
  exact hT

/-- Beta-integral moments on `[0,1]`. -/
private lemma setIntegral_betaKernel_mul_pow {b γ : ℂ} (m : ℕ) :
    (∫ u in Icc (0:ℝ) 1, (u:ℂ) ^ (b - 1) * ((1 - u : ℝ) : ℂ) ^ (γ - 1) * (u:ℂ) ^ m) =
      betaIntegral (b + m) γ := by
  rw [integral_Icc_eq_integral_Ioc, betaIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu0 : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
  rw [show b + (m : ℂ) - 1 = (b - 1) + (m : ℂ) by ring, cpow_add _ _ hu0, cpow_natCast]
  push_cast
  ring

/-- The normalized beta moment `Γ(c)B(b+m,c-b)/(Γ(b)Γ(c-b)) = (b)ₘ/(c)ₘ`. -/
private lemma Gamma_div_mul_betaIntegral_eq_pochhammer_div_pochhammer {b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (m : ℕ) :
    Gamma c / (Gamma b * Gamma (c - b)) * betaIntegral (b + m) (c - b) = pochhammer b m /
        pochhammer c m := by
  have hE := euler_term_eq_gaussHypergeometricCoeff (a := 1) (b := b) (c := c) m hb hcb
  have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hc : ∀ k : ℕ, c ≠ -k := Complex.ne_neg_natCast_of_re_pos (re_pos_of_re_pos_of_re_sub_pos hb
      hcb)
  rw [pochhammer_nat_one, div_self hf, one_mul] at hE
  rw [hE, gaussHypergeometricCoeff, pochhammer_nat_one]
  have hpc := pochhammer_ne_zero_of_not_neg_nat hc m
  field_simp

/-- The Euler kernel of `F1` in DLMF 16.15.1 is integrable on its domain of integration for
`0 < re a < re c`, at every `(x, y)` with `1 - x` and `1 - y` off the cut `(-∞, 0]`
(`appellEulerDomain`). -/
@[dlmf 16.15.E1]
theorem integrable_appellF1_euler (a b b' c : ℂ) (ha : 0<a.re) (hca : 0<(c-a).re) {x y : ℂ}
    (hxy : (x, y)∈appellEulerDomain) :
    IntegrableOn (appellF1EulerKernel a b b' c x y) (Icc (0:ℝ) 1) := by
  obtain ⟨M1, hM1⟩ := exists_norm_inv_cpow_le_of_isCompact
      (f := fun u : ℝ => 1 - (u:ℂ) * x) isCompact_Icc
    (by fun_prop) (fun u hu => one_sub_mul_mem_slitPlane_of_one_sub_mem hxy.1 hu) b
  obtain ⟨M2, hM2⟩ := exists_norm_inv_cpow_le_of_isCompact
      (f := fun u : ℝ => 1 - (u:ℂ) * y) isCompact_Icc
    (by fun_prop) (fun u hu => one_sub_mul_mem_slitPlane_of_one_sub_mem hxy.2 hu) b'
  have hβ : IntegrableOn (fun u : ℝ => (u:ℂ)^(a-1) * (1 - (u:ℂ))^(c-a-1)) (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa using Complex.betaIntegral_convergent ha hca
  refine (hβ.norm.mul_const (M1 * M2)).mono' ?_ ?_
  · exact (by unfold appellF1EulerKernel; fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have h1 := hM1 u hu
    have h2 := hM2 u hu
    have hM1' := (norm_nonneg _).trans h1
    simp only [appellF1EulerKernel, div_eq_mul_inv, norm_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
    calc ‖(u:ℂ) ^ (a - 1)‖ * ‖(1 - (u:ℂ)) ^ (c - a - 1)‖ * ‖((1 - (u:ℂ) * x) ^ b)⁻¹‖ *
          ‖((1 - (u:ℂ) * y) ^ b')⁻¹‖
        ≤ ‖(u:ℂ) ^ (a - 1)‖ * ‖(1 - (u:ℂ)) ^ (c - a - 1)‖ * M1 * M2 := by gcongr
      _ = _ := by ring

/-- The Euler integral of `F1`, DLMF 16.15.1, is jointly analytic in `(x, y)` on the domain where
`1 - x` and `1 - y` lie off the cut `(-∞, 0]` (`appellEulerDomain`), for `0 < re a < re c`. -/
@[dlmf 16.15.E1]
theorem appellF1_euler_analytic (a b b' c : ℂ) (ha : 0<a.re) (hca : 0<(c-a).re) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF1Euler a b b' c p.1 p.2) appellEulerDomain := by
  have hU : IsOpen appellEulerDomain :=
    (isOpen_one_sub_mem_slitPlane.preimage continuous_fst).inter
      (isOpen_one_sub_mem_slitPlane.preimage continuous_snd)
  have hβ : IntegrableOn (fun u : ℝ => (u:ℂ)^(a-1) * (1 - (u:ℂ))^(c-a-1)) (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa using Complex.betaIntegral_convergent ha hca
  have hΙ : Ι (0:ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hd : DifferentiableOn ℂ
      (fun p : ℂ × ℂ => ∫ u in (0:ℝ)..1, appellF1EulerKernel a b b' c p.1 p.2 u)
          appellEulerDomain := by
    refine differentiableOn_intervalIntegral_of_locally_dominated hU 0 1
      (fun p _ => (by unfold appellF1EulerKernel; fun_prop : Measurable _).aestronglyMeasurable)
      ?_ ?_
    · rw [hΙ]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hu
      intro p hp
      have h1 := differentiableAt_inv_one_sub_mul_cpow hu' hp.1 b
      have h2 := differentiableAt_inv_one_sub_mul_cpow hu' hp.2 b'
      have e : (fun q : ℂ × ℂ => appellF1EulerKernel a b b' c q.1 q.2 u) = fun q =>
          (u:ℂ) ^ (a - 1) * ((1 - u:ℝ):ℂ) ^ (c - a - 1) * ((1 - (u:ℂ) * q.1) ^ b)⁻¹ *
            ((1 - (u:ℂ) * q.2) ^ b')⁻¹ := by
        funext q; simp only [appellF1EulerKernel, div_eq_mul_inv]
      rw [e]
      exact (((differentiableAt_const _).mul (h1.comp p differentiableAt_fst)).mul
        (h2.comp p differentiableAt_snd)).differentiableWithinAt
    · intro p hp
      obtain ⟨r1, hr1, hs1⟩ := exists_closedBall_one_sub_mem_slitPlane hp.1
      obtain ⟨r2, hr2, hs2⟩ := exists_closedBall_one_sub_mem_slitPlane hp.2
      obtain ⟨M1, hM1⟩ := exists_norm_inv_one_sub_mul_cpow_le hs1 b
      obtain ⟨M2, hM2⟩ := exists_norm_inv_one_sub_mul_cpow_le hs2 b'
      refine ⟨Metric.ball p.1 r1 ×ˢ Metric.ball p.2 r2,
        prod_mem_nhds (Metric.ball_mem_nhds _ hr1) (Metric.ball_mem_nhds _ hr2),
        fun u => ‖(u:ℂ)^(a-1) * (1 - (u:ℂ))^(c-a-1)‖ * (M1 * M2), ?_, ?_⟩
      · rw [hΙ]
        exact (hβ.mono_set Ioc_subset_Icc_self).norm.mul_const _
      · rw [hΙ]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu' : u ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hu
        intro q hq
        have h1 := hM1 u hu' q.1 (Metric.ball_subset_closedBall hq.1)
        have h2 := hM2 u hu' q.2 (Metric.ball_subset_closedBall hq.2)
        have hM1' := (norm_nonneg _).trans h1
        simp only [appellF1EulerKernel, div_eq_mul_inv, norm_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        calc ‖(u:ℂ) ^ (a - 1)‖ * ‖(1 - (u:ℂ)) ^ (c - a - 1)‖ * ‖((1 - (u:ℂ) * q.1) ^ b)⁻¹‖ *
              ‖((1 - (u:ℂ) * q.2) ^ b')⁻¹‖
            ≤ ‖(u:ℂ) ^ (a - 1)‖ * ‖(1 - (u:ℂ)) ^ (c - a - 1)‖ * M1 * M2 := by gcongr
          _ = _ := by ring
  have : DifferentiableOn ℂ (fun p : ℂ × ℂ => appellF1Euler a b b' c p.1 p.2) appellEulerDomain :=
    (differentiableOn_const _).mul hd
  exact this.analyticOnNhd_of_finiteDimensional hU

/-- For `u ∈ (0, 1]` and `‖x‖, ‖y‖ < 1`, the product of the binomial series of
`(1 - u x)^{-b}` and `(1 - u y)^{-b'}`, as a double series in `u^{m+n}`. -/
private lemma appellF1_hasSum_binom_prod (b b' : ℂ) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    HasSum (fun q : ℕ × ℕ => pochhammer b q.1 / q.1 ! * x ^ q.1 *
        (pochhammer b' q.2 / q.2 ! * y ^ q.2) *
      (u:ℂ) ^ (q.1 + q.2)) (((1 - (u:ℂ) * x) ^ b)⁻¹ * ((1 - (u:ℂ) * y) ^ b')⁻¹) := by
  have hu' : u ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hu
  have h1 := hasSum_one_sub_mul_cpow (a := b) hu' hx
  have h2 := hasSum_one_sub_mul_cpow (a := b') hu' hy
  have hs : Summable fun q : ℕ × ℕ => (pochhammer b q.1 / q.1 ! * (x * u) ^ q.1) *
      (pochhammer b' q.2 / q.2 ! * (y * u) ^ q.2) := by
    refine Summable.of_norm ?_
    have hux : ‖x * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      nlinarith [norm_nonneg x, hu.2]
    have huy : ‖y * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      nlinarith [norm_nonneg y, hu.2]
    have := (summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one b hux).mul_of_nonneg
        (summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one b' huy)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact this.congr fun q => by simp only [norm_mul]
  have := h1.mul h2 hs
  rw [cpow_neg, cpow_neg, mul_comm x, mul_comm y] at this
  refine this.congr_fun fun q => ?_
  rw [pow_add, mul_pow, mul_pow]
  ring

/-- Euler's integral for `F1`, DLMF 16.15.1: for `0 < re a < re c`, the Appell series `F1` agrees
with its Euler integral near `(0, 0)`. -/
@[dlmf 16.15.E1]
theorem appellF1_euler_germ (a b b' c : ℂ) (ha : 0<a.re) (hca : 0<(c-a).re) :
    (fun p : ℂ × ℂ => appellF1 a b b' c p.1 p.2)=ᶠ[𝓝 (0, 0)]
        (fun p => appellF1Euler a b b' c p.1 p.2) := by
  have hcre := re_pos_of_re_pos_of_re_sub_pos ha hca
  have hc : AppellRegular c := Complex.ne_neg_natCast_of_re_pos hcre
  have hU : {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} ∈ 𝓝 ((0:ℂ), (0:ℂ)) :=
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds (by simp)
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy⟩ := hp
  simp only at hx hy ⊢
  set w : ℝ → ℂ := fun u => (u:ℂ) ^ (a - 1) * ((1 - u : ℝ) : ℂ) ^ (c - a - 1) with hwdef
  set d : ℕ × ℕ → ℂ := fun q => pochhammer b q.1 / q.1 ! * x ^ q.1 *
      (pochhammer b' q.2 / q.2 ! * y ^ q.2)
    with hddef
  have hw : Integrable w (volume.restrict (Ioc (0:ℝ) 1)) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent ha hca)
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp [hwdef]
  have hd : Summable fun q => ‖d q‖ := by
    have := (summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one b hx).mul_of_nonneg
        (summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one b' hy)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine this.congr fun q => ?_
    simp only [hddef, norm_mul]
  have key := hasSum_integral_mul_of_norm_le_one (μ := volume.restrict (Ioc (0:ℝ) 1)) hw hd
    (e := fun q u => (u:ℂ) ^ (q.1 + q.2)) (fun q => by fun_prop)
    (fun q => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      exact pow_le_one₀ hu.1.le hu.2)
    (g := fun u => ((1 - (u:ℂ) * x) ^ b)⁻¹ * ((1 - (u:ℂ) * y) ^ b')⁻¹)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact appellF1_hasSum_binom_prod b b' hx hy hu)
  have hsum := hasSum_appellF1 a b b' c hc (x := x) (y := y) ⟨hx, hy⟩
  refine hsum.unique ?_
  unfold appellF1Euler
  rw [intervalIntegral.integral_of_le zero_le_one]
  have e1 : (∫ u in Ioc (0:ℝ) 1, appellF1EulerKernel a b b' c x y u) =
      ∫ u in Ioc (0:ℝ) 1, w u * (((1 - (u:ℂ) * x) ^ b)⁻¹ * ((1 - (u:ℂ) * y) ^ b')⁻¹) := by
    congr 1; funext u; simp only [appellF1EulerKernel, hwdef, div_eq_mul_inv]; ring
  rw [e1]
  refine (key.mul_left (Gamma c / (Gamma a * Gamma (c - a)))).congr_fun fun q => ?_
  obtain ⟨m, n⟩ := q
  simp only
  have hbeta : (∫ u in Ioc (0:ℝ) 1, w u * (u:ℂ) ^ (m + n)) =
      betaIntegral (a + (m + n : ℕ)) (c - a) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu0 : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    simp only [hwdef]
    rw [show a + ((m + n : ℕ) : ℂ) - 1 = (a - 1) + ((m + n : ℕ) : ℂ) by ring, cpow_add _ _ hu0,
      cpow_natCast, show c - a - 1 = c - a - 1 by ring]
    push_cast
    ring
  rw [hbeta]
  have hB := Gamma_div_mul_betaIntegral_eq_pochhammer_div_pochhammer ha hca (m + n)
  calc appellF1Coeff a b b' c m n * x ^ m * y ^ n
      = (Gamma c / (Gamma a * Gamma (c - a)) * betaIntegral (a + (m + n : ℕ)) (c - a)) *
          (pochhammer b m / m ! * x ^ m * (pochhammer b' n / n ! * y ^ n)) := by
        rw [hB, appellF1Coeff]
        have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        have hpc := pochhammer_ne_zero_of_not_neg_nat hc (m + n)
        field_simp
    _ = _ := by simp only [hddef]; ring

/-- The Euler kernel of `F2` in DLMF 16.15.2 is integrable on its domain of integration for
`0 < re b < re c` and `0 < re b' < re c'`, at every `(x, y)` with `1 - u x - v y` off the cut
`(-∞, 0]` for all `u, v ∈ [0, 1]` (`AppellSquareSlit`). -/
@[dlmf 16.15.E2]
theorem integrable_appellF2_euler (a b b' c c' : ℂ) (hb : 0<b.re) (hb' : 0<b'.re) (hcb : b.re<c.re)
    (hcb' : b'.re<c'.re) {x y : ℂ} (hxy : (x, y)∈{p | AppellSquareSlit p}) :
    IntegrableOn (appellF2EulerKernel a b b' c c' x y) (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1) := by
  obtain ⟨M, hM⟩ := exists_norm_inv_cpow_le_of_isCompact
      (f := fun p : ℝ × ℝ => 1 - (p.1:ℂ) * x - (p.2:ℂ) * y)
    (isCompact_Icc.prod isCompact_Icc) (by fun_prop) (fun p hp => hxy p.1 hp.1 p.2 hp.2) a
  have hcb1 : 0 < (c - b).re := by simp; linarith
  have hcb2 : 0 < (c' - b').re := by simp; linarith
  refine ((integrableOn_norm_betaKernel_mul_norm_betaKernel hb hcb1 hb'
      hcb2).mul_const M).mono' ?_ ?_
  · exact (by unfold appellF2EulerKernel; fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    have h1 := hM p hp
    have hM0 := (norm_nonneg _).trans h1
    simp only [appellF2EulerKernel, div_eq_mul_inv, norm_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
    calc ‖(p.1:ℂ) ^ (b - 1)‖ * ‖(p.2:ℂ) ^ (b' - 1)‖ * ‖(1 - (p.1:ℂ)) ^ (c - b - 1)‖ *
          ‖(1 - (p.2:ℂ)) ^ (c' - b' - 1)‖ * ‖((1 - (p.1:ℂ) * x - (p.2:ℂ) * y) ^ a)⁻¹‖
        ≤ ‖(p.1:ℂ) ^ (b - 1)‖ * ‖(p.2:ℂ) ^ (b' - 1)‖ * ‖(1 - (p.1:ℂ)) ^ (c - b - 1)‖ *
          ‖(1 - (p.2:ℂ)) ^ (c' - b' - 1)‖ * M := by gcongr
      _ = _ := by ring

/-- The Euler integral of `F2`, DLMF 16.15.2, is jointly analytic in `(x, y)` on the domain where
`1 - u x - v y` lies off the cut `(-∞, 0]` for all `u, v ∈ [0, 1]` (`AppellSquareSlit`), for
`0 < re b < re c` and `0 < re b' < re c'`. -/
@[dlmf 16.15.E2]
theorem appellF2_euler_analytic (a b b' c c' : ℂ) (hb : 0<b.re) (hb' : 0<b'.re) (hcb : b.re<c.re)
    (hcb' : b'.re<c'.re) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF2Euler a b b' c c' p.1 p.2)
        {p | AppellSquareSlit p} := by
  have hU := isOpen_appellSquareSlit
  have hcb1 : 0 < (c - b).re := by simp; linarith
  have hcb2 : 0 < (c' - b').re := by simp; linarith
  have hsq : MeasurableSet (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
  have hd : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
      ∫ q in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, appellF2EulerKernel a b b' c c' p.1 p.2 q)
      {p | AppellSquareSlit p} := by
    refine differentiableOn_integral_of_locally_dominated hU
      (fun p _ => (by unfold appellF2EulerKernel; fun_prop : Measurable _).aestronglyMeasurable)
      ?_ ?_
    · filter_upwards [ae_restrict_mem hsq] with q hq
      intro p hp
      have h1 := differentiableAt_inv_one_sub_mul_sub_mul_cpow (p := p) (hp q.1 hq.1 q.2 hq.2) a
      have e : (fun p : ℂ × ℂ => appellF2EulerKernel a b b' c c' p.1 p.2 q) = fun p =>
          (q.1:ℂ) ^ (b - 1) * (q.2:ℂ) ^ (b' - 1) * ((1 - q.1:ℝ):ℂ) ^ (c - b - 1) *
            ((1 - q.2:ℝ):ℂ) ^ (c' - b' - 1) * ((1 - (q.1:ℂ) * p.1 - (q.2:ℂ) * p.2) ^ a)⁻¹ := by
        funext p; simp only [appellF2EulerKernel, div_eq_mul_inv]
      rw [e]
      exact ((differentiableAt_const _).mul h1).differentiableWithinAt
    · intro p hp
      obtain ⟨r, hr, hs⟩ := exists_closedBall_appellSquareSlit hp
      obtain ⟨M, hM⟩ := exists_norm_inv_cpow_le_square
        (f := fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.1:ℂ) * z.1.1 - (z.2.2:ℂ) * z.1.2)
        (by fun_prop) (fun p hp q hq => hs p hp q.1 hq.1 q.2 hq.2) a
      refine ⟨Metric.ball p r, Metric.ball_mem_nhds _ hr,
        fun q => ‖(q.1:ℂ)^(b-1) * (1 - (q.1:ℂ))^(c-b-1)‖ *
          ‖(q.2:ℂ)^(b'-1) * (1 - (q.2:ℂ))^(c'-b'-1)‖ * M, ?_, ?_⟩
      · exact (integrableOn_norm_betaKernel_mul_norm_betaKernel hb hcb1 hb' hcb2).mul_const M
      · filter_upwards [ae_restrict_mem hsq] with q hq
        intro z hz
        have h1 := hM z (Metric.ball_subset_closedBall hz) q hq
        have hM0 := (norm_nonneg _).trans h1
        simp only [appellF2EulerKernel, div_eq_mul_inv, norm_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        calc ‖(q.1:ℂ) ^ (b - 1)‖ * ‖(q.2:ℂ) ^ (b' - 1)‖ * ‖(1 - (q.1:ℂ)) ^ (c - b - 1)‖ *
              ‖(1 - (q.2:ℂ)) ^ (c' - b' - 1)‖ * ‖((1 - (q.1:ℂ) * z.1 - (q.2:ℂ) * z.2) ^ a)⁻¹‖
            ≤ ‖(q.1:ℂ) ^ (b - 1)‖ * ‖(q.2:ℂ) ^ (b' - 1)‖ * ‖(1 - (q.1:ℂ)) ^ (c - b - 1)‖ *
              ‖(1 - (q.2:ℂ)) ^ (c' - b' - 1)‖ * M := by gcongr
          _ = _ := by ring
  have : DifferentiableOn ℂ (fun p : ℂ × ℂ => appellF2Euler a b b' c c' p.1 p.2)
      {p | AppellSquareSlit p} := (differentiableOn_const _).mul hd
  exact this.analyticOnNhd_of_finiteDimensional hU

/-- For `z ∈ [0, 1]²` and `‖x‖ + ‖y‖ < 1`, the double binomial series of
`(1 - z₁ x - z₂ y)^{-a}` in the monomials `z₁^m z₂^n`. -/
private lemma appellF2_hasSum_binom2_mul (a : ℂ) {x y : ℂ} (hp : ‖x‖ + ‖y‖ < 1) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    HasSum (fun q : ℕ × ℕ => pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ) * x ^ q.1 * y ^ q.2 *
      ((z.1:ℂ) ^ q.1 * (z.2:ℂ) ^ q.2)) (((1 - (z.1:ℂ) * x - (z.2:ℂ) * y) ^ a)⁻¹) := by
  have hz1 : ‖x * z.1‖ ≤ ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.1.1]
    nlinarith [norm_nonneg x, hz.1.2]
  have hz2 : ‖y * z.2‖ ≤ ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.2.1]
    nlinarith [norm_nonneg y, hz.2.2]
  have h := (hasSum_two_var_binomial a (s := x * z.1) (t := y * z.2) (by linarith)).1
  rw [cpow_neg, mul_comm x, mul_comm y] at h
  refine h.congr_fun fun q => ?_
  rw [mul_pow, mul_pow]
  ring

/-- Euler's integral for `F2`, DLMF 16.15.2: for `0 < re b < re c` and `0 < re b' < re c'`, the
Appell series `F2` agrees with its Euler integral near `(0, 0)`. -/
@[dlmf 16.15.E2]
theorem appellF2_euler_germ (a b b' c c' : ℂ) (hb : 0<b.re) (hb' : 0<b'.re) (hcb : b.re<c.re)
    (hcb' : b'.re<c'.re) :
    (fun p : ℂ × ℂ => appellF2 a b b' c c' p.1 p.2)=ᶠ[𝓝 (0, 0)]
        (fun p => appellF2Euler a b b' c c' p.1 p.2) := by
  have hcb1 : 0 < (c - b).re := by simp; linarith
  have hcb2 : 0 < (c' - b').re := by simp; linarith
  have hc : AppellRegular c := Complex.ne_neg_natCast_of_re_pos (re_pos_of_re_pos_of_re_sub_pos hb
      hcb1)
  have hc' : AppellRegular c' := Complex.ne_neg_natCast_of_re_pos (re_pos_of_re_pos_of_re_sub_pos
      hb' hcb2)
  have hU : {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ < 1} ∈ 𝓝 ((0:ℂ), (0:ℂ)) :=
    (isOpen_lt ((continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd))
      continuous_const).mem_nhds (by simp)
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  simp only at hp ⊢
  set f1 : ℕ → ℝ → ℂ := fun m u => (u:ℂ) ^ (b - 1) * ((1 - u : ℝ) : ℂ) ^ (c - b - 1) * (u:ℂ) ^ m
    with hf1
  set f2 : ℕ → ℝ → ℂ := fun n u => (u:ℂ) ^ (b' - 1) * ((1 - u : ℝ) : ℂ) ^ (c' - b' - 1) * (u:ℂ) ^ n
    with hf2
  set w : ℝ × ℝ → ℂ := fun q => f1 0 q.1 * f2 0 q.2 with hwdef
  set d : ℕ × ℕ → ℂ := fun q => pochhammer a (q.1 + q.2) / (q.1 ! * q.2 ! : ℂ) * x ^ q.1 * y ^ q.2
    with hddef
  have hsq : MeasurableSet (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
  have hint0 : ∀ {β γ : ℂ}, 0 < β.re → 0 < γ.re →
      IntegrableOn (fun u : ℝ => (u:ℂ) ^ (β - 1) * ((1 - u : ℝ) : ℂ) ^ (γ - 1)) (Icc 0 1) := by
    intro β γ hβ hγ
    refine (integrableOn_betaKernel hβ hγ).congr_fun (fun u _ => ?_) measurableSet_Icc
    push_cast; ring
  have hw : Integrable w (volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine ((hint0 hb hcb1).mul_prod (hint0 hb' hcb2)).congr (Eventually.of_forall fun q => ?_)
    simp [hwdef, hf1, hf2]
  have hd : Summable fun q => ‖d q‖ := (hasSum_two_var_binomial a hp).2
  have key := hasSum_integral_mul_of_norm_le_one
      (μ := volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) hw hd
    (e := fun q z => (z.1:ℂ) ^ q.1 * (z.2:ℂ) ^ q.2) (fun q => by fun_prop)
    (fun q => by
      filter_upwards [ae_restrict_mem hsq] with z hz
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
      calc z.1 ^ q.1 * z.2 ^ q.2 ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hz.1.1 hz.1.2) (pow_le_one₀ hz.2.1 hz.2.2)
              (pow_nonneg hz.2.1 _) zero_le_one
        _ = 1 := one_mul 1)
    (g := fun z => ((1 - (z.1:ℂ) * x - (z.2:ℂ) * y) ^ a)⁻¹)
    (by
      filter_upwards [ae_restrict_mem hsq] with z hz
      exact appellF2_hasSum_binom2_mul a hp hz)
  have hsum := hasSum_appellF2 a b b' c c' hc hc' (x := x) (y := y) hp
  refine hsum.unique ?_
  unfold appellF2Euler
  have e1 : (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, appellF2EulerKernel a b b' c c' x y z) =
      ∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, w z * ((1 - (z.1:ℂ) * x - (z.2:ℂ) * y) ^ a)⁻¹ := by
    congr 1; funext z; simp only [appellF2EulerKernel, hwdef, hf1, hf2, div_eq_mul_inv]; ring
  rw [e1]
  refine (key.mul_left (Gamma c * Gamma c' / (Gamma b * Gamma b' * Gamma (c - b) *
    Gamma (c' - b')))).congr_fun fun q => ?_
  obtain ⟨m, n⟩ := q
  simp only
  have hI : (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, w z * ((z.1:ℂ) ^ m * (z.2:ℂ) ^ n)) =
      betaIntegral (b + m) (c - b) * betaIntegral (b' + n) (c' - b') := by
    have e2 : (fun z : ℝ × ℝ => w z * ((z.1:ℂ) ^ m * (z.2:ℂ) ^ n)) =
        fun z => f1 m z.1 * f2 n z.2 := by
      funext z; simp only [hwdef, hf1, hf2, pow_zero, mul_one]; ring
    rw [e2, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]
    rw [show c - b - 1 = (c - b) - 1 by ring] at hf1
    simp only [hf1, hf2]
    rw [setIntegral_betaKernel_mul_pow m, setIntegral_betaKernel_mul_pow n]
  rw [hI]
  have hB1 := Gamma_div_mul_betaIntegral_eq_pochhammer_div_pochhammer hb hcb1 m
  have hB2 := Gamma_div_mul_betaIntegral_eq_pochhammer_div_pochhammer hb' hcb2 n
  have hG : Gamma c * Gamma c' / (Gamma b * Gamma b' * Gamma (c - b) * Gamma (c' - b')) *
      (betaIntegral (b + m) (c - b) * betaIntegral (b' + n) (c' - b')) =
      pochhammer b m / pochhammer c m * (pochhammer b' n / pochhammer c' n) := by
    rw [← hB1, ← hB2]; ring
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hpc := pochhammer_ne_zero_of_not_neg_nat hc m
  have hpc' := pochhammer_ne_zero_of_not_neg_nat hc' n
  calc appellF2Coeff a b b' c c' m n * x ^ m * y ^ n
      = (pochhammer b m / pochhammer c m * (pochhammer b' n / pochhammer c' n)) *
          (pochhammer a (m + n) / (m ! * n ! : ℂ) * x ^ m * y ^ n) := by
        rw [appellF2Coeff]; field_simp
    _ = _ := by rw [← hG]; simp only [hddef]; ring

/-- `appellTriangle` is measurable. -/
private lemma measurableSet_appellTriangle : MeasurableSet appellTriangle := by
  refine IsClosed.measurableSet ?_
  simp only [appellTriangle, ofPred_and]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

/-- Both coordinates of a point of the triangle lie in `[0,1]`. -/
private lemma mem_Icc_of_mem_appellTriangle {p : ℝ × ℝ} (hp : p ∈ appellTriangle) :
    p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 :=
  ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩

/-- The Euler kernel of `F3` in DLMF 16.15.3 is integrable on its domain of integration for
`0 < re b`, `0 < re b'` and `0 < re (c - b - b')`, at every `(x, y)` with `1 - x` and `1 - y` off
the cut `(-∞, 0]` (`appellEulerDomain`). -/
@[dlmf 16.15.E3]
theorem integrable_appellF3_euler (a a' b b' c : ℂ) (hb : 0<b.re) (hb' : 0<b'.re)
    (hrest : 0<(c-b-b').re) {x y : ℂ} (hxy : (x, y)∈appellEulerDomain) :
    IntegrableOn (appellF3EulerKernel a a' b b' c x y) appellTriangle := by
  obtain ⟨M1, hM1⟩ := exists_norm_inv_cpow_le_of_isCompact
      (f := fun u : ℝ => 1 - (u:ℂ) * x) isCompact_Icc
    (by fun_prop) (fun u hu => one_sub_mul_mem_slitPlane_of_one_sub_mem hxy.1 hu) a
  obtain ⟨M2, hM2⟩ := exists_norm_inv_cpow_le_of_isCompact
      (f := fun u : ℝ => 1 - (u:ℂ) * y) isCompact_Icc
    (by fun_prop) (fun u hu => one_sub_mul_mem_slitPlane_of_one_sub_mem hxy.2 hu) a'
  refine ((integrableOn_appellTriangleKernel hb hb' hrest).norm.mul_const (M1 * M2)).mono' ?_ ?_
  · exact (by unfold appellF3EulerKernel; fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_appellTriangle] with p hp
    obtain ⟨hu, hv⟩ := mem_Icc_of_mem_appellTriangle hp
    have h1 := hM1 p.1 hu
    have h2 := hM2 p.2 hv
    have h10 := (norm_nonneg _).trans h1
    have e : appellF3EulerKernel a a' b b' c x y p =
        appellTriangleKernel b b' (c - b - b') p * ((1 - (p.1:ℂ) * x) ^ a)⁻¹ *
          ((1 - (p.2:ℂ) * y) ^ a')⁻¹ := by
      simp only [appellF3EulerKernel, appellTriangleKernel, div_eq_mul_inv]
    rw [e, norm_mul, norm_mul, mul_assoc]
    gcongr

/-- The F3 Euler domain is open. -/
private lemma isOpen_appellEulerDomain : IsOpen appellEulerDomain :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter (isOpen_slitPlane.preimage (by fun_prop))

/-- The Euler integral of `F3`, DLMF 16.15.3, is jointly analytic in `(x, y)` on the domain where
`1 - x` and `1 - y` lie off the cut `(-∞, 0]` (`appellEulerDomain`), for `0 < re b`, `0 < re b'` and
`0 < re (c - b - b')`. -/
@[dlmf 16.15.E3]
theorem appellF3_euler_analytic (a a' b b' c : ℂ) (hb : 0<b.re) (hb' : 0<b'.re)
    (hrest : 0<(c-b-b').re) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF3Euler a a' b b' c p.1 p.2) appellEulerDomain := by
  have hU := isOpen_appellEulerDomain
  have hT := measurableSet_appellTriangle
  have hd : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
      ∫ q in appellTriangle, appellF3EulerKernel a a' b b' c p.1 p.2 q) appellEulerDomain := by
    refine differentiableOn_integral_of_locally_dominated hU
      (fun p _ => (by unfold appellF3EulerKernel; fun_prop : Measurable _).aestronglyMeasurable)
      ?_ ?_
    · filter_upwards [ae_restrict_mem hT] with q hq
      intro p hp
      obtain ⟨hu, hv⟩ := mem_Icc_of_mem_appellTriangle hq
      have h1 := (differentiableAt_inv_one_sub_mul_cpow hu hp.1 a).comp p differentiableAt_fst
      have h2 := (differentiableAt_inv_one_sub_mul_cpow hv hp.2 a').comp p differentiableAt_snd
      have e : (fun p : ℂ × ℂ => appellF3EulerKernel a a' b b' c p.1 p.2 q) = fun p =>
          appellTriangleKernel b b' (c - b - b') q * ((1 - (q.1:ℂ) * p.1) ^ a)⁻¹ *
            ((1 - (q.2:ℂ) * p.2) ^ a')⁻¹ := by
        funext p
        simp only [appellF3EulerKernel, appellTriangleKernel, div_eq_mul_inv]
      rw [e]
      exact (((differentiableAt_const _).mul h1).mul h2).differentiableWithinAt
    · intro p hp
      obtain ⟨r1, hr1, hs1⟩ := exists_closedBall_one_sub_mem_slitPlane hp.1
      obtain ⟨r2, hr2, hs2⟩ := exists_closedBall_one_sub_mem_slitPlane hp.2
      obtain ⟨M1, hM1⟩ := exists_norm_inv_one_sub_mul_cpow_le hs1 a
      obtain ⟨M2, hM2⟩ := exists_norm_inv_one_sub_mul_cpow_le hs2 a'
      refine ⟨Metric.ball p.1 r1 ×ˢ Metric.ball p.2 r2,
        prod_mem_nhds (Metric.ball_mem_nhds _ hr1) (Metric.ball_mem_nhds _ hr2),
        fun q => ‖appellTriangleKernel b b' (c - b - b') q‖ * (M1 * M2), ?_, ?_⟩
      · exact (integrableOn_appellTriangleKernel hb hb' hrest).norm.mul_const _
      · filter_upwards [ae_restrict_mem hT] with q hq
        intro z hz
        obtain ⟨hu, hv⟩ := mem_Icc_of_mem_appellTriangle hq
        have h1 := hM1 q.1 hu z.1 (Metric.ball_subset_closedBall hz.1)
        have h2 := hM2 q.2 hv z.2 (Metric.ball_subset_closedBall hz.2)
        have h10 := (norm_nonneg _).trans h1
        have e : appellF3EulerKernel a a' b b' c z.1 z.2 q =
            appellTriangleKernel b b' (c - b - b') q * ((1 - (q.1:ℂ) * z.1) ^ a)⁻¹ *
              ((1 - (q.2:ℂ) * z.2) ^ a')⁻¹ := by
          simp only [appellF3EulerKernel, appellTriangleKernel, div_eq_mul_inv]
        rw [e, norm_mul, norm_mul, mul_assoc]
        gcongr
  have : DifferentiableOn ℂ (fun p : ℂ × ℂ => appellF3Euler a a' b b' c p.1 p.2)
      appellEulerDomain := (differentiableOn_const _).mul hd
  exact this.analyticOnNhd_of_finiteDimensional hU

/-- `u^(β-1) uᵐ = u^(β+m-1)` for `u ≥ 0` and `Re β > 0`. -/
private lemma ofReal_cpow_sub_one_mul_pow {u : ℝ} (hu : 0 ≤ u) {β : ℂ} (hβ : 0 < β.re) (m : ℕ) :
    (u:ℂ) ^ (β - 1) * (u:ℂ) ^ m = (u:ℂ) ^ (β + m - 1) := by
  rcases hu.lt_or_eq with hu | rfl
  · have hu0 : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    rw [show β + (m:ℂ) - 1 = (β - 1) + (m:ℂ) by ring, cpow_add _ _ hu0, cpow_natCast]
  · rcases m with _ | m
    · simp
    · have hne : β + ((m + 1 : ℕ) : ℂ) - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      rw [ofReal_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_cpow hne]

/-- Euler's integral for `F3`, DLMF 16.15.3: for `0 < re b`, `0 < re b'` and `0 < re (c - b - b')`,
the Appell series `F3` agrees with its Euler integral near `(0, 0)`. -/
@[dlmf 16.15.E3]
theorem appellF3_euler_germ (a a' b b' c : ℂ) (hb : 0<b.re) (hb' : 0<b'.re)
    (hrest : 0<(c-b-b').re) :
    (fun p : ℂ × ℂ => appellF3 a a' b b' c p.1 p.2)=ᶠ[𝓝 (0, 0)]
        (fun p => appellF3Euler a a' b b' c p.1 p.2) := by
  set γ := c - b - b' with hγdef
  have hcre : 0 < c.re := by
    have : c = b + b' + γ := by rw [hγdef]; ring
    rw [this]; simp only [add_re]; linarith
  have hc : AppellRegular c := Complex.ne_neg_natCast_of_re_pos hcre
  have hT := measurableSet_appellTriangle
  have hU : {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} ∈ 𝓝 ((0:ℂ), (0:ℂ)) :=
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds (by simp)
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy⟩ := hp
  simp only at hx hy ⊢
  set w : ℝ × ℝ → ℂ := appellTriangleKernel b b' γ with hwdef
  set d : ℕ × ℕ → ℂ := fun q => pochhammer a q.1 / q.1 ! * x ^ q.1 *
      (pochhammer a' q.2 / q.2 ! * y ^ q.2)
    with hddef
  have hw : Integrable w (volume.restrict appellTriangle) :=
    integrableOn_appellTriangleKernel hb hb' hrest
  have hs1 := summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one a hx
  have hs2 := summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one a' hy
  have hd : Summable fun q => ‖d q‖ := by
    refine (hs1.mul_of_nonneg hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun q => ?_
    simp only [hddef, norm_mul]
  have hbd : ∀ q : ℕ × ℕ, ∀ᵐ z ∂(volume.restrict appellTriangle),
      ‖(z.1:ℂ) ^ q.1 * (z.2:ℂ) ^ q.2‖ ≤ 1 := fun q => by
    filter_upwards [ae_restrict_mem hT] with z hz
    obtain ⟨hu, hv⟩ := mem_Icc_of_mem_appellTriangle hz
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hu.1, abs_of_nonneg hv.1]
    calc z.1 ^ q.1 * z.2 ^ q.2 ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hu.1 hu.2) (pow_le_one₀ hv.1 hv.2)
            (pow_nonneg hv.1 _) zero_le_one
      _ = 1 := one_mul 1
  have hg : ∀ᵐ z ∂(volume.restrict appellTriangle), HasSum
      (fun q : ℕ × ℕ => d q * ((z.1:ℂ) ^ q.1 * (z.2:ℂ) ^ q.2))
      (((1 - (z.1:ℂ) * x) ^ a)⁻¹ * ((1 - (z.2:ℂ) * y) ^ a')⁻¹) := by
    filter_upwards [ae_restrict_mem hT] with z hz
    obtain ⟨hu, hv⟩ := mem_Icc_of_mem_appellTriangle hz
    have hn1 : ‖x * z.1‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      nlinarith [norm_nonneg x, hu.2]
    have hn2 : ‖y * z.2‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
      nlinarith [norm_nonneg y, hv.2]
    have h1 := hasSum_pochhammer_div_factorial (β := a) hn1
    have h2 := hasSum_pochhammer_div_factorial (β := a') hn2
    have hm := h1.mul h2 (summable_mul_of_summable_norm
      (summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one a hn1)
      (summable_norm_pochhammer_div_factorial_mul_pow_of_norm_lt_one a' hn2))
    rw [cpow_neg, cpow_neg, mul_comm x, mul_comm y] at hm
    refine hm.congr_fun fun q => ?_
    simp only [hddef, mul_pow]
    ring
  have key := hasSum_integral_mul_of_norm_le_one (μ := volume.restrict appellTriangle) hw hd
    (e := fun q z => (z.1:ℂ) ^ q.1 * (z.2:ℂ) ^ q.2) (fun q => by fun_prop) hbd hg
  have hsum := hasSum_appellF3 a a' b b' c hc (x := x) (y := y) ⟨hx, hy⟩
  refine hsum.unique ?_
  unfold appellF3Euler
  have e1 : (∫ z in appellTriangle, appellF3EulerKernel a a' b b' c x y z) =
      ∫ z in appellTriangle, w z * (((1 - (z.1:ℂ) * x) ^ a)⁻¹ * ((1 - (z.2:ℂ) * y) ^ a')⁻¹) := by
    congr 1; funext z; simp only [appellF3EulerKernel, hwdef, appellTriangleKernel, div_eq_mul_inv]
    ring
  rw [e1]
  refine (key.mul_left (Gamma c / (Gamma b * Gamma b' * Gamma γ))).congr_fun fun q => ?_
  obtain ⟨m, n⟩ := q
  simp only
  have hI : (∫ z in appellTriangle, w z * ((z.1:ℂ) ^ m * (z.2:ℂ) ^ n)) =
      Gamma (b + m) * Gamma (b' + n) * Gamma γ / Gamma (b + m + (b' + n) + γ) := by
    rw [← setIntegral_appellTriangleKernel (by simp; linarith) (by simp; linarith) hrest]
    refine setIntegral_congr_fun hT fun z hz => ?_
    obtain ⟨hu, hv⟩ := mem_Icc_of_mem_appellTriangle hz
    simp only [hwdef, appellTriangleKernel]
    rw [← ofReal_cpow_sub_one_mul_pow hu.1 hb m, ← ofReal_cpow_sub_one_mul_pow hv.1 hb' n]
    ring
  rw [hI, show b + m + (b' + n) + γ = c + ((m + n : ℕ) : ℂ) by rw [hγdef]; push_cast; ring,
    Gamma_add_nat_eq_pochhammer_mul_Gamma hb, Gamma_add_nat_eq_pochhammer_mul_Gamma hb',
    Gamma_add_nat_eq_pochhammer_mul_Gamma hcre]
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hpc := pochhammer_ne_zero_of_not_neg_nat hc (m + n)
  have hGb := Gamma_ne_zero_of_re_pos hb
  have hGb' := Gamma_ne_zero_of_re_pos hb'
  have hGγ := Gamma_ne_zero_of_re_pos hrest
  have hGc := Gamma_ne_zero_of_re_pos hcre
  simp only [appellF3Coeff, hddef]
  field_simp

/-- The Euler kernel of `F4` in DLMF 16.15.4 is integrable on its domain of integration for
`0 < re a < re c` and `0 < re b < re c'`, at every `(x, y)` with `1 - u x - v y` off the cut
`(-∞, 0]` for all `u, v ∈ [0, 1]` (`AppellSquareSlit`). -/
@[dlmf 16.15.E4]
theorem integrable_appellF4_euler (a b c c' : ℂ) (ha : 0<a.re) (hb : 0<b.re) (hca : a.re<c.re)
    (hcb : b.re<c'.re) {x y : ℂ} (hxy : (x, y)∈{p | AppellSquareSlit p}) :
    IntegrableOn (appellF4EulerKernel a b c c' x y) (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1) := by
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨M1, hM1⟩ := exists_norm_inv_cpow_le_of_isCompact (f := fun p : ℝ × ℝ => 1 - (p.1:ℂ) * x)
    hK (by fun_prop) (fun p hp => by simpa using hxy p.1 hp.1 0 h0) (c + c' - a - 1)
  obtain ⟨M2, hM2⟩ := exists_norm_inv_cpow_le_of_isCompact (f := fun p : ℝ × ℝ => 1 - (p.2:ℂ) * y)
    hK (by fun_prop) (fun p hp => by simpa using hxy 0 h0 p.2 hp.2) (c + c' - b - 1)
  obtain ⟨M3, hM3⟩ := exists_norm_inv_cpow_le_of_isCompact
      (f := fun p : ℝ × ℝ => 1 - (p.1:ℂ) * x - (p.2:ℂ) * y)
    hK (by fun_prop) (fun p hp => hxy p.1 hp.1 p.2 hp.2) (a + b - c - c' + 1)
  have hca1 : 0 < (c - a).re := by simp; linarith
  have hcb1 : 0 < (c' - b).re := by simp; linarith
  refine ((integrableOn_norm_betaKernel_mul_norm_betaKernel ha hca1 hb hcb1).mul_const
      (M1 * M2 * M3)).mono' ?_ ?_
  · exact (by unfold appellF4EulerKernel; fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    have h1 := hM1 p hp
    have h2 := hM2 p hp
    have h3 := hM3 p hp
    have hM10 := (norm_nonneg _).trans h1
    have hM20 := (norm_nonneg _).trans h2
    have hM30 := (norm_nonneg _).trans h3
    simp only [appellF4EulerKernel, div_eq_mul_inv, norm_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
    calc ‖(p.1:ℂ) ^ (a - 1)‖ * ‖(p.2:ℂ) ^ (b - 1)‖ * ‖(1 - (p.1:ℂ)) ^ (c - a - 1)‖ *
          ‖(1 - (p.2:ℂ)) ^ (c' - b - 1)‖ * ‖((1 - (p.1:ℂ) * x) ^ (c + c' - a - 1))⁻¹‖ *
          ‖((1 - (p.2:ℂ) * y) ^ (c + c' - b - 1))⁻¹‖ *
          ‖((1 - (p.1:ℂ) * x - (p.2:ℂ) * y) ^ (a + b - c - c' + 1))⁻¹‖
        ≤ ‖(p.1:ℂ) ^ (a - 1)‖ * ‖(p.2:ℂ) ^ (b - 1)‖ * ‖(1 - (p.1:ℂ)) ^ (c - a - 1)‖ *
          ‖(1 - (p.2:ℂ)) ^ (c' - b - 1)‖ * M1 * M2 * M3 := by gcongr
      _ = _ := by ring

end DLMF.Hypergeometric

end
