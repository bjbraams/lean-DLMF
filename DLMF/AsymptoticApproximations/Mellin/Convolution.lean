/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.MellinConvolution
public import DLMFMathlib.Analysis.MellinOscillation
import DLMF.AlgebraicAnalytic.Transforms.Basic
public import DLMF.AsymptoticApproximations.Mellin.Basic
public import DLMF.AlgebraicAnalytic.Complex.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import DLMFMathlib.Analysis.Complex.VerticalLineShift
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Mellin convolution and truncated functions (DLMF §2.5(i)–(ii))

Mellin convolution, the Parseval formula and the convergence of truncated functions.

## Main results

* `mellin_convolution`, `mellin_convolution_eq_mellinInv`: the Mellin convolution
  `I(x) = ∫₀^∞ f(t) h(xt) dt` and the Parseval formula (DLMF 2.5.3–2.5.5).
* `mellinInv_shift`, `mellinInv_isLittleO`: shifting the line of integration past finitely
  many poles, and `E(x) = o(x^{-q})` by the Riemann–Lebesgue lemma (DLMF 2.5.6–2.5.7,
  2.5.34–2.5.36).
* `mellinConvergent_truncLow`, `mellinConvergent_truncHigh`, `mellinConvergent_trunc_h`,
  `mellinConvergent_pairs`: the domains of convergence of Tables 2.5.1–2.5.2.

-/

public noncomputable section

open MeasureTheory Set Filter Finset Asymptotics Complex
open scoped Topology Real

namespace DLMF.AsymptoticApproximations

/-! ## §2.5(i) Convolution and Parseval formula -/

/-- The kernel `f(1/y)/y` has Mellin convergence at `s` when `f` converges at `1-s`. -/
private lemma reciprocal_mellinConvergent {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f (1 - s)) :
    MellinConvergent (fun y => f y⁻¹ / y) s := by
  have hi : MellinConvergent (fun y => f y⁻¹) (s - 1) := by
    have hs : (s - 1) / ((-1 : ℝ) : ℂ) = 1 - s := by push_cast; ring
    have h := (MellinConvergent.comp_rpow (f := f) (s := s - 1) (a := -1)
      (by norm_num)).mpr (by simpa only [hs] using hf)
    simpa only [Real.rpow_neg_one] using h
  have h := (MellinConvergent.cpow_smul (f := fun y => f y⁻¹) (s := s) (a := -1)).mpr
    (by simpa only [sub_eq_add_neg] using hi)
  simpa only [cpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- Inverting the convolution variable relates the two Mellin convolution conventions. -/
private lemma reciprocal_mellinConvolution (f h : ℝ → ℂ) (x : ℝ) :
    DLMF.AlgebraicAnalytic.mellinConvolution (fun y => f y⁻¹ / y) h x =
      ∫ t in Ioi 0, f t * h (x * t) := by
  have he := mellin_comp_inv (fun y => f y * h (x * y)) (-1 : ℂ)
  have hleft : mellin (fun y => f y⁻¹ * h (x * y⁻¹)) (-1) =
      DLMF.AlgebraicAnalytic.mellinConvolution (fun y => f y⁻¹ / y) h x := by
    unfold mellin DLMF.AlgebraicAnalytic.mellinConvolution
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, cpow_neg, cpow_two]
    simp only [smul_eq_mul]
    rw [div_eq_mul_inv x y]
    field_simp
  rw [hleft] at he
  simpa only [neg_neg, mellin, sub_self, cpow_zero, one_smul] using he

/-- DLMF 2.5.3–2.5.4: if `𝓜f(1 - z)` and `𝓜h(z)` converge absolutely, then the Mellin
convolution `I(x) = ∫₀^∞ f(t) h(xt) dt` has Mellin transform `𝓜I(z) = 𝓜f(1 - z) 𝓜h(z)`. -/
@[dlmf 2.5.E3, dlmf 2.5.E4]
theorem mellin_convolution {f h : ℝ → ℂ} {z : ℂ} (hf : MellinConvergent f (1 - z))
    (hh : MellinConvergent h z) :
    MellinConvergent (fun x => ∫ t in Ioi 0, f t * h (x * t)) z ∧
      mellin (fun x => ∫ t in Ioi 0, f t * h (x * t)) z = mellin f (1 - z) * mellin h z := by
  have hfi := reciprocal_mellinConvergent hf
  have he : HasMellin (DLMF.AlgebraicAnalytic.mellinConvolution (fun y => f y⁻¹ / y) h)
      z (mellin (fun y => f y⁻¹ / y) z * mellin h z) := hasMellin_integral_mul_div hfi hh
  change MellinConvergent (DLMF.AlgebraicAnalytic.mellinConvolution (fun y => f y⁻¹ / y) h) z ∧
    mellin (DLMF.AlgebraicAnalytic.mellinConvolution (fun y => f y⁻¹ / y) h) z =
      mellin (fun y => f y⁻¹ / y) z * mellin h z at he
  have hfun := funext (reciprocal_mellinConvolution f h)
  rw [hfun] at he
  have hmel : mellin (fun y => f y⁻¹ / y) z = mellin f (1 - z) := by
    have h := mellin_cpow_smul (fun y => f y⁻¹) z (-1)
    simp only [cpow_neg_one, smul_eq_mul] at h
    rw [mellin_comp_inv] at h
    convert h using 1
    · congr 1; funext y; ring
    · congr 1; ring
  rwa [hmel] at he

/-- DLMF 2.5.5 (Parseval formula; also 2.5.33 and 2.5.40): if `𝓜f(1 - z)` and `𝓜h(z)` converge
absolutely on the line `ℜz = c`, their product is integrable along that line and `I` is
continuous at `x > 0`, then `I(x) = (2πi)⁻¹ ∫_{c-i∞}^{c+i∞} x^{-z} 𝓜f(1 - z) 𝓜h(z) dz`. The case
`x = 1` is a Parseval-type formula (§1.14(iv)). -/
@[dlmf 2.5.E5, dlmf 2.5.E33, dlmf 2.5.i]
theorem mellin_convolution_eq_mellinInv {f h : ℝ → ℂ} {c x : ℝ} (hx : 0 < x)
    (hconv : ∀ z : ℂ, z.re = c → MellinConvergent f (1 - z) ∧ MellinConvergent h z)
    (hint : VerticalIntegrable (fun z => mellin f (1 - z) * mellin h z) c)
    (hcont : ContinuousAt (fun x => ∫ t in Ioi 0, f t * h (x * t)) x) :
    (∫ t in Ioi 0, f t * h (x * t)) =
      mellinInv c (fun z => mellin f (1 - z) * mellin h z) x := by
  set Iv : ℝ → ℂ := fun x => ∫ t in Ioi 0, f t * h (x * t) with hIv
  have hline : ∀ y : ℝ, mellin Iv ((c : ℂ) + y * I) =
      mellin f (1 - ((c : ℂ) + y * I)) * mellin h ((c : ℂ) + y * I) := fun y => by
    have hz := hconv ((c : ℂ) + y * I) (by simp)
    exact (mellin_convolution hz.1 hz.2).2
  have hIc : MellinConvergent Iv (c : ℂ) := by
    have hz := hconv (c : ℂ) (by simp)
    exact (mellin_convolution hz.1 hz.2).1
  have hV : VerticalIntegrable (mellin Iv) c := by
    unfold VerticalIntegrable at hint ⊢
    simp only [hline]
    exact hint
  have h1 := mellinInv_mellin_eq c Iv hx hIc hV hcont
  change Iv x = _
  rw [← h1]
  unfold mellinInv
  simp only [hline]

/-- Near an isolated singularity the Laurent coefficient `a_{-1}` on small circles is the
residue. -/
private lemma eventually_laurentCoeff_eq_residueAt {f : ℂ → ℂ} {p : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ z : ℂ, z ≠ p → ‖z - p‖ < ε → DifferentiableAt ℂ f z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), DLMF.AlgebraicAnalytic.laurentCoeff f p r (-1) =
      DLMF.AlgebraicAnalytic.residueAt f p := by
  have hconst : ∀ r ∈ Ioo 0 ε, DLMF.AlgebraicAnalytic.laurentCoeff f p r (-1) =
      DLMF.AlgebraicAnalytic.laurentCoeff f p (ε / 2) (-1) := by
    have key : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → r₂ < ε →
        DLMF.AlgebraicAnalytic.laurentCoeff f p r₂ (-1) =
          DLMF.AlgebraicAnalytic.laurentCoeff f p r₁ (-1) := by
      intro r₁ r₂ h0 h12 h2
      unfold DLMF.AlgebraicAnalytic.laurentCoeff
      congr 1
      refine circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 h12
        countable_empty (fun z hz => ?_) (fun z hz => ?_)
      · have h1 : ‖z - p‖ ≤ r₂ := by simpa [dist_eq_norm] using hz.1
        have h2' : r₁ ≤ ‖z - p‖ := by simpa [dist_eq_norm] using hz.2
        refine ((hf z (fun h => ?_) (by linarith)).continuousAt.mul
          (continuousAt_const)).continuousWithinAt
        rw [h, sub_self, norm_zero] at h2'; linarith
      · have h1 : ‖z - p‖ < r₂ := by simpa [dist_eq_norm] using hz.1.1
        have h2' : r₁ < ‖z - p‖ := by simpa [dist_eq_norm] using hz.1.2
        refine (hf z (fun h => ?_) (by linarith)).mul (differentiableAt_const _)
        rw [h, sub_self, norm_zero] at h2'; linarith
    intro r hr
    rcases le_total r (ε / 2) with h | h
    · exact (key r (ε / 2) hr.1 h (by linarith)).symm
    · exact key (ε / 2) r (by linarith) h hr.2
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), DLMF.AlgebraicAnalytic.laurentCoeff f p r (-1) =
      DLMF.AlgebraicAnalytic.laurentCoeff f p (ε / 2) (-1) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr using hconst r hr
  have hres : DLMF.AlgebraicAnalytic.residueAt f p =
      DLMF.AlgebraicAnalytic.laurentCoeff f p (ε / 2) (-1) :=
    Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq hev)
  rw [hres]
  exact hev

/-- A function holomorphic on a closed strip minus a finite set `P` of interior points is
holomorphic in a punctured disc around each point of `P`. -/
theorem exists_punctured_differentiableAt {F : ℂ → ℂ} {c d : ℝ} {P : Finset ℂ}
    (hP : ∀ p ∈ P, d < p.re ∧ p.re < c)
    (hF : DifferentiableOn ℂ F (re ⁻¹' Icc d c \ (P : Set ℂ))) {q : ℂ} (hq : q ∈ P) :
    ∃ ε > 0, ∀ z : ℂ, z ≠ q → ‖z - q‖ < ε → DifferentiableAt ℂ F z := by
  classical
  have hU : IsOpen (re ⁻¹' Ioo d c ∩ ((P.erase q : Finset ℂ) : Set ℂ)ᶜ) :=
    ((isOpen_Ioo).preimage continuous_re).inter
      (P.erase q).finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q ⟨hP q hq, by simp⟩
  refine ⟨ε, hε, fun z hzq hz => ?_⟩
  have hzU := hball (by rwa [Metric.mem_ball, dist_eq_norm])
  have hzP : z ∉ P := fun hzP => hzU.2 (by simp [hzq, hzP])
  refine hF.differentiableAt (Filter.mem_of_superset ((((isOpen_Ioo (a := d) (b := c)).preimage
    continuous_re).inter P.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨hzU.1, hzP⟩) ?_)
  rintro v ⟨hv, hvP⟩
  exact ⟨Ioo_subset_Icc_self hv, hvP⟩

/-- At an isolated singularity, `Res_{z=p}[-f(z)] = -Res_{z=p} f(z)`. -/
theorem residueAt_neg_of_differentiableAt {f : ℂ → ℂ} {p : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ z : ℂ, z ≠ p → ‖z - p‖ < ε → DifferentiableAt ℂ f z) :
    DLMF.AlgebraicAnalytic.residueAt (fun z => -f z) p =
      -DLMF.AlgebraicAnalytic.residueAt f p := by
  have hev := eventually_laurentCoeff_eq_residueAt hε hf
  have hneg : ∀ r : ℝ, DLMF.AlgebraicAnalytic.laurentCoeff (fun z => -f z) p r (-1) =
      -DLMF.AlgebraicAnalytic.laurentCoeff f p r (-1) := fun r => by
    unfold DLMF.AlgebraicAnalytic.laurentCoeff circleIntegral
    simp only [neg_mul, smul_neg, intervalIntegral.integral_neg, mul_neg]
  unfold DLMF.AlgebraicAnalytic.residueAt
  simp only [hneg]
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [hev] with r hr
  rw [hr, DLMF.AlgebraicAnalytic.residueAt]

/-- DLMF 2.5.6–2.5.7 and 2.5.34–2.5.35 (shifting the line of integration): let `d < c`, let `G`
be differentiable on the closed strip `d ≤ ℜz ≤ c` except at the points of a finite set `P` of
poles in the open strip `d < ℜz < c`, let `G(σ + iy) → 0` as `y → ±∞` uniformly for
`d ≤ σ ≤ c` (2.5.34), and let `G` be integrable along both lines. Then for `x > 0`,
`(2πi)⁻¹ ∫_{(c)} x^{-z} G(z) dz = ∑_{p ∈ P} Res_{z=p}[x^{-z} G(z)] + E(x)`, with
`E(x) = (2πi)⁻¹ ∫_{(d)} x^{-z} G(z) dz` (2.5.7). Read from left to right this is 2.5.6; read
with `(p_{jk}, q_{jk}) = (d, c)` it is 2.5.35, `I_{jk} = ∑ Res[-x^{-z} G_{jk}] + E_{jk}`. -/
@[dlmf 2.5.E6, dlmf 2.5.E7, dlmf 2.5.E34, dlmf 2.5.E35]
theorem mellinInv_shift {G : ℂ → ℂ} {c d x : ℝ} (hdc : d < c) (hx : 0 < x) (P : Finset ℂ)
    (hP : ∀ p ∈ P, d < p.re ∧ p.re < c)
    (hG : DifferentiableOn ℂ G ({z : ℂ | d ≤ z.re ∧ z.re ≤ c} \ (P : Set ℂ)))
    (hdecay : Tendsto (fun y : ℝ => ⨆ σ : Icc d c, ‖G (σ + y * I)‖) (cocompact ℝ) (𝓝 0))
    (hc : VerticalIntegrable G c) (hd : VerticalIntegrable G d) :
    mellinInv c G x = ∑ p ∈ P, DLMF.AlgebraicAnalytic.residueAt
      (fun z => (x : ℂ) ^ (-z) * G z) p + mellinInv d G x := by
  classical
  set f : ℂ → ℂ := fun z => (x : ℂ) ^ (-z) * G z with hfdef
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (-z)) z := fun z =>
    differentiableAt_id.neg.const_cpow (Or.inl hx0)
  have hnormpow : ∀ z : ℂ, ‖(x : ℂ) ^ (-z)‖ = x ^ (-z.re) := fun z => by
    rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re]
  have hf : DifferentiableOn ℂ f (re ⁻¹' Icc d c \ P) := fun z hz =>
    ((hpow z).differentiableWithinAt).mul (hG z hz)
  have hline : ∀ σ : ℝ, VerticalIntegrable G σ → Integrable fun y : ℝ => f (σ + y * I) := by
    intro σ hσ
    refine (hσ.norm.const_mul (x ^ (-σ))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · have hcp : Continuous fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) :=
        continuous_iff_continuousAt.2 fun y => (hpow _).continuousAt.comp
          (f := fun y : ℝ => (σ : ℂ) + y * I) (by fun_prop)
      exact hcp.aestronglyMeasurable.mul hσ.aestronglyMeasurable
    · rw [norm_mul, hnormpow]; simp
  -- horizontal cross-sections
  set X : ℝ := max (x ^ (-d)) (x ^ (-c)) with hX
  have hXσ : ∀ σ ∈ Icc d c, x ^ (-σ) ≤ X := by
    intro σ hσ
    rcases le_total 1 x with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hσ.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith [hσ.2])).trans
        (le_max_right _ _)
  have hhor : ∀ l : Filter ℝ, l ≤ cocompact ℝ →
      Tendsto (fun T : ℝ => ∫ σ in d..c, f (σ + T * I)) l (𝓝 0) := by
    intro l hl
    have hlim : Tendsto (fun T : ℝ => X * (⨆ σ : Icc d c, ‖G (σ + T * I)‖) * |c - d|) l
        (𝓝 0) := by
      simpa using ((hdecay.mono_left hl).const_mul X).mul_const |c - d|
    refine squeeze_zero_norm' ?_ hlim
    have hev : ∀ᶠ T : ℝ in l, ∀ p ∈ P, T ≠ p.im :=
      hl ((Filter.eventually_all_finset P).mpr fun p _ =>
        (isCompact_singleton : IsCompact ({p.im} : Set ℝ)).compl_mem_cocompact)
    filter_upwards [hev] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    rw [uIoc_of_le hdc.le] at hσ
    have hσ' : σ ∈ Icc d c := Ioc_subset_Icc_self hσ
    have hseg : ∀ τ ∈ Icc d c, ((τ : ℂ) + T * I) ∈ re ⁻¹' Icc d c \ (P : Set ℂ) := by
      intro τ hτ
      refine ⟨by simpa using hτ, fun hP' => hT _ hP' ?_⟩
      simp
    have hcont : ContinuousOn (fun τ : ℝ => ‖G (τ + T * I)‖) (Icc d c) :=
      (hG.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hseg).norm
    have hbdd : BddAbove (Set.range fun τ : Icc d c => ‖G (τ + T * I)‖) := by
      have := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      rwa [Set.image_eq_range] at this
    have hle : ‖G (σ + T * I)‖ ≤ ⨆ τ : Icc d c, ‖G (τ + T * I)‖ :=
      le_ciSup (f := fun τ : Icc d c => ‖G (τ + T * I)‖) hbdd ⟨σ, hσ'⟩
    simp only [hfdef]
    have hre : ((σ : ℂ) + T * I).re = σ := by simp
    rw [norm_mul, hnormpow, hre]
    exact mul_le_mul (hXσ σ hσ') hle (norm_nonneg _) ((Real.rpow_nonneg hx.le _).trans
      (hXσ σ hσ'))
  obtain ⟨ρ, hρ, hmain⟩ := Complex.integral_vertical_sub_eq_sum_circleIntegral hdc P hP hf
    (hline d hd) (hline c hc) (hhor atTop atTop_le_cocompact) (hhor atBot atBot_le_cocompact)
  -- residues as Laurent coefficients on a common small circle
  have hres : ∀ p ∈ P, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      DLMF.AlgebraicAnalytic.laurentCoeff f p r (-1) =
        DLMF.AlgebraicAnalytic.residueAt f p := by
    intro p hp
    obtain ⟨ε, hε, hball⟩ := exists_punctured_differentiableAt hP hf hp
    exact eventually_laurentCoeff_eq_residueAt hε hball
  obtain ⟨r, hr, hr0⟩ := (((Filter.eventually_all_finset P).mpr hres).and
    (Ioo_mem_nhdsGT hρ)).exists
  have hsum := hmain r hr0.1 hr0.2
  have hres' : ∑ p ∈ P, DLMF.AlgebraicAnalytic.residueAt f p =
      (2 * π * I)⁻¹ * ∑ p ∈ P, ∮ z in C(p, r), f z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hr p hp, DLMF.AlgebraicAnalytic.laurentCoeff]
    simp
  change mellinInv c G x = ∑ p ∈ P, DLMF.AlgebraicAnalytic.residueAt f p + mellinInv d G x
  rw [hres', ← hsum]
  unfold mellinInv
  simp only [smul_eq_mul]
  change (1 / (2 * π) : ℝ) • (∫ y : ℝ, f (c + y * I)) = _ +
    (1 / (2 * π) : ℝ) • ∫ y : ℝ, f (d + y * I)
  rw [real_smul, real_smul]
  generalize (∫ y : ℝ, f (c + y * I)) = A
  generalize (∫ y : ℝ, f (d + y * I)) = B
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- Helper for `mellinInv_isLittleO`: the integrand of `mellinInv q G x` as a Fourier
integrand. -/
private lemma mellinInv_integrand_eq_fourier {q x : ℝ} (hx : 0 < x) (G : ℂ → ℂ) (y : ℝ) :
    (x : ℂ) ^ (-((q : ℂ) + y * I)) • G (q + y * I) =
      ((x ^ (-q) : ℝ) : ℂ) * ((Real.fourierChar (-(y * (Real.log x / (2 * π)))) : ℂ) *
        G (q + y * I)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [smul_eq_mul, cpow_def_of_ne_zero hx0, Real.rpow_def_of_pos hx, Real.fourierChar_apply,
    ← ofReal_log hx.le]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- DLMF 2.5.36: the remainder integral `E(x) = (2πi)⁻¹ ∫_{q-i∞}^{q+i∞} x^{-z} G(z) dz` is
`o(x^{-q})` as `x → +∞`, by the Riemann–Lebesgue lemma (§1.8(i)). Stronger than DLMF: no
hypothesis on `G` is needed (for `G` not integrable along `ℜz = q` both sides are `0` in Mathlib's
convention). -/
@[dlmf 2.5.E36]
theorem mellinInv_isLittleO (G : ℂ → ℂ) (q : ℝ) :
    (fun x => mellinInv q G x) =o[atTop] fun x => ((x ^ (-q) : ℝ) : ℂ) := by
  set u : ℝ → ℂ := fun x => (1 / (2 * π) : ℝ) •
    ∫ y : ℝ, Real.fourierChar (-(y * (Real.log x / (2 * π)))) • G (q + y * I)
  have hu : Tendsto u atTop (𝓝 0) := by
    have hRL := Real.tendsto_integral_exp_smul_cocompact (fun y : ℝ => G (q + y * I))
    have hlog : Tendsto (fun x : ℝ => Real.log x / (2 * π)) atTop (cocompact ℝ) :=
      (Real.tendsto_log_atTop.atTop_div_const (by positivity)).mono_right
        atTop_le_cocompact
    have := (hRL.comp hlog).const_smul (1 / (2 * π) : ℝ)
    simpa [u] using this
  have heq : (fun x => mellinInv q G x) =ᶠ[atTop] fun x => ((x ^ (-q) : ℝ) : ℂ) * u x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [mellinInv, u, mellinInv_integrand_eq_fourier hx, Circle.smul_def, smul_eq_mul]
    rw [integral_const_mul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine IsLittleO.congr' ?_ heq.symm EventuallyEq.rfl
  simpa using (isBigO_refl (fun x : ℝ => ((x ^ (-q) : ℝ) : ℂ)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℂ).2 hu)

/-! ## §2.5(ii) Truncated functions and domains of convergence -/

/-- Helper: the restriction of a locally integrable function by an indicator. -/
lemma locallyIntegrableOn_indicator_of_measurableSet {f : ℝ → ℂ} {s t : Set ℝ}
    (hf : LocallyIntegrableOn f s) (ht : MeasurableSet t) :
    LocallyIntegrableOn (t.indicator f) s := by
  intro x hx
  obtain ⟨U, hU, h'U⟩ := hf x hx
  exact ⟨U, hU, h'U.indicator ht⟩

/-- DLMF Table 2.5.1, row 1: if `f` is locally integrable on `(0, ∞)` and `f(t) = O(t^{α})` as
`t → 0⁺` (implied by 2.5.17 with `α = ℜα₀`), then `𝓜f₁(z)` converges absolutely for
`ℜz > -α`. -/
@[dlmf 2.5.T1, dlmf 2.5.ii]
theorem mellinConvergent_truncLow {f : ℝ → ℂ} {α : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf0 : f =O[𝓝[>] 0] fun t => t ^ α) {z : ℂ} (hz : -α < z.re) :
    MellinConvergent (mellinTruncLow f) z := by
  have hc : LocallyIntegrableOn (mellinTruncLow f) (Ioi 0) := by
    unfold mellinTruncLow
    exact locallyIntegrableOn_indicator_of_measurableSet hfc measurableSet_Iic
  refine mellinConvergent_of_isBigO_rpow hc (a := z.re + 1) ?_ (by linarith) ?_ hz
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [mellinTruncLow, indicator_of_notMem (show t ∉ Set.Iic 1 from not_le.2 ht)]
  · simp only [neg_neg]
    refine IsBigO.trans ?_ hf0
    refine (isBigO_refl _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [mellinTruncLow, indicator_of_mem (show t ∈ Set.Iic 1 from ht.2.le)]

/-- DLMF Table 2.5.1, row 2: if `f` is locally integrable on `(0, ∞)` and `f(t) = O(t^{-b})` as
`t → ∞` (2.5.19), then `𝓜f₂(z)` converges absolutely for `ℜz < b`. -/
@[dlmf 2.5.T1, dlmf 2.5.E19]
theorem mellinConvergent_truncHigh {f : ℝ → ℂ} {b : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf : f =O[atTop] fun t => t ^ (-b)) {z : ℂ} (hz : z.re < b) :
    MellinConvergent (mellinTruncHigh f) z := by
  have h2 : mellinTruncHigh f = (Ioi (1 : ℝ)).indicator f := by
    funext t
    by_cases ht : t ≤ 1
    · simp [mellinTruncHigh, mellinTruncLow, ht]
    · simp [mellinTruncHigh, mellinTruncLow, ht, not_le.1 ht]
  have hc : LocallyIntegrableOn (mellinTruncHigh f) (Ioi 0) := by
    rw [h2]
    exact locallyIntegrableOn_indicator_of_measurableSet hfc measurableSet_Ioi
  refine mellinConvergent_of_isBigO_rpow hc ?_ hz (b := z.re - 1) ?_ (by linarith)
  · refine IsBigO.trans ?_ hf
    refine (isBigO_refl _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [h2, indicator_of_mem (show t ∈ Set.Ioi 1 from ht)]
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [h2, indicator_of_notMem (show t ∉ Set.Ioi 1 from not_lt.2 ht.2.le)]

/-- DLMF Table 2.5.1, rows 3–4: if `h` is locally integrable on `(0, ∞)`, `h(t) = O(t^c)` as
`t → 0⁺` (2.5.20) and `h(t) = O(t^{-β})` as `t → ∞` (implied by 2.5.18 with `β = ℜβ₀`, since
`|exp(iκt^p)| = 1` for real `κ`, `p`), then `𝓜h₁(z)` converges absolutely for `ℜz > -c` and
`𝓜h₂(z)` for `ℜz < β`. -/
@[dlmf 2.5.T1, dlmf 2.5.E20]
theorem mellinConvergent_trunc_h {h : ℝ → ℂ} {c β : ℝ} (hhc : LocallyIntegrableOn h (Ioi 0))
    (h0 : h =O[𝓝[>] 0] fun t => t ^ c) (hinf : h =O[atTop] fun t => t ^ (-β)) :
    (∀ z : ℂ, -c < z.re → MellinConvergent (mellinTruncLow h) z) ∧
      ∀ z : ℂ, z.re < β → MellinConvergent (mellinTruncHigh h) z :=
  ⟨fun _ hz => mellinConvergent_truncLow hhc h0 hz,
    fun _ hz => mellinConvergent_truncHigh hhc hinf hz⟩

/-- DLMF Table 2.5.2: under the hypotheses of Table 2.5.1 (`f = O(t^α)` at `0⁺`,
`f = O(t^{-b})` at `∞`, `h = O(t^c)` at `0⁺`, `h = O(t^{-β})` at `∞`), the transform pairs
`𝓜f_j(1 - z)`, `𝓜h_k(z)` converge absolutely in the domains
`D₁₁ : -c < ℜz < 1 + α`, `D₁₂ : ℜz < min(1 + α, β)`, `D₂₁ : max(-c, 1 - b) < ℜz`,
`D₂₂ : 1 - b < ℜz < β`. -/
@[dlmf 2.5.T2]
theorem mellinConvergent_pairs {f h : ℝ → ℂ} {α b c β : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0)) (hf0 : f =O[𝓝[>] 0] fun t => t ^ α)
    (hf : f =O[atTop] fun t => t ^ (-b)) (hhc : LocallyIntegrableOn h (Ioi 0))
    (h0 : h =O[𝓝[>] 0] fun t => t ^ c) (hinf : h =O[atTop] fun t => t ^ (-β)) (z : ℂ) :
    (-c < z.re → z.re < 1 + α →
      MellinConvergent (mellinTruncLow f) (1 - z) ∧ MellinConvergent (mellinTruncLow h) z) ∧
    (z.re < 1 + α → z.re < β →
      MellinConvergent (mellinTruncLow f) (1 - z) ∧ MellinConvergent (mellinTruncHigh h) z) ∧
    (-c < z.re → 1 - b < z.re →
      MellinConvergent (mellinTruncHigh f) (1 - z) ∧ MellinConvergent (mellinTruncLow h) z) ∧
    (1 - b < z.re → z.re < β →
      MellinConvergent (mellinTruncHigh f) (1 - z) ∧ MellinConvergent (mellinTruncHigh h) z) := by
  have hre : (1 - z).re = 1 - z.re := by simp
  have hL : z.re < 1 + α → MellinConvergent (mellinTruncLow f) (1 - z) := fun h1 =>
    mellinConvergent_truncLow hfc hf0 (by rw [hre]; linarith)
  have hH : 1 - b < z.re → MellinConvergent (mellinTruncHigh f) (1 - z) := fun h1 =>
    mellinConvergent_truncHigh hfc hf (by rw [hre]; linarith)
  have hh := mellinConvergent_trunc_h hhc h0 hinf
  exact ⟨fun h1 h2 => ⟨hL h2, hh.1 z h1⟩, fun h1 h2 => ⟨hL h1, hh.2 z h2⟩,
    fun h1 h2 => ⟨hH h2, hh.1 z h1⟩, fun h1 h2 => ⟨hH h1, hh.2 z h2⟩⟩

/-- The truncated remainder `(f - ∑_{s<N} aₛ t^{αₛ})₁` of the expansion 2.5.17. -/
@[expose] noncomputable def truncLowRemainder (f : ℝ → ℂ) (a α : ℕ → ℂ) (N : ℕ) : ℝ → ℂ :=
  mellinTruncLow fun t => f t - ∑ s ∈ range N, (t : ℂ) ^ α s • a s

/-- Peeling off one term of the remainder 2.5.17. -/
lemma truncLowRemainder_succ (f : ℝ → ℂ) (a α : ℕ → ℂ) (N : ℕ) :
    truncLowRemainder f a α N = truncLowRemainder f a α (N + 1) +
      mellinTruncLow (fun t => (t : ℂ) ^ α N • a N) := by
  funext t
  simp only [truncLowRemainder, mellinTruncLow, Pi.add_apply, sum_range_succ]
  by_cases ht : t ∈ Iic (1 : ℝ)
  · simp only [indicator_of_mem ht]; ring
  · simp [indicator_of_notMem ht]

/-- `𝓜[(t^α a)₁](z) = a/(z + α)` for `ℜ(z + α) > 0`. -/
lemma hasMellin_truncLow_cpow_smul (α c : ℂ) {z : ℂ} (hz : 0 < z.re + α.re) :
    HasMellin (mellinTruncLow fun t => (t : ℂ) ^ α • c) z (c / (z + α)) := by
  have h := hasMellin_cpow_Ioc α hz
  have heq : EqOn (mellinTruncLow fun t => (t : ℂ) ^ α • c)
      (fun t => (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ α) t) * c) (Ioi 0) := by
    intro t ht
    by_cases h1 : t ≤ 1
    · simp [mellinTruncLow, indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1),
        indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h1⟩)]
    · simp [mellinTruncLow, indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h1),
        indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h' => h1 h'.2)]
  have hc : MellinConvergent (fun t => (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ α) t) * c)
      z := by
    have := h.1.const_smul c
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; ring
  refine ⟨hc.congr_fun (fun t ht => by simp only [heq ht]) measurableSet_Ioi, ?_⟩
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [heq ht]]
  simp only [smul_eq_mul]
  have h2 := h.2
  unfold mellin at h2
  simp only [smul_eq_mul] at h2
  calc ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (z - 1) * (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ α) t * c)
      = (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ α) t)
        * c := by
        rw [← integral_mul_const]; congr 1; funext t; ring
    _ = c / (z + α) := by rw [h2]; ring

end DLMF.AsymptoticApproximations
