/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp
import DLMFMathlib.Analysis.Asymptotics.WatsonGaussianSector
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Contour.Cauchy.Homotopy
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Curve.Reparam

/-!
# Regular level tangents, contour deformation and Gaussian saddle integrals

Temme, *Special Functions* (1996), Chapter 2, pp. 34–38.
The contour theorem retains an actual analytic homotopy and the two vanishing joining
integrals. The finite deformation uses TauCeti's Cauchy theorem for a contractible contour.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology

namespace Complex

/-- A regular constant-imaginary-part level curve has tangent parallel to the gradient
of the real part, represented by the conjugate complex derivative.
Temme, Chapter 2, pp. 34–38. -/
theorem tangent_level_im_eq_real_mul_conj_deriv {φ : ℂ → ℂ} {γ : ℝ → ℂ}
    {t : ℝ} {v : ℂ} (hφ : DifferentiableAt ℂ φ (γ t))
    (hγ : HasDerivAt γ v t) (hlevel : ∀ᶠ s : ℝ in 𝓝 t, (φ (γ s)).im = (φ (γ t)).im)
    (hregular : deriv φ (γ t) ≠ 0) :
    ∃ c : ℝ, v = c * star (deriv φ (γ t)) := by
  set d := deriv φ (γ t)
  have hcomp : HasDerivAt (fun s => φ (γ s)) (d * v) t := HasDerivAt.comp t hφ.hasDerivAt hγ
  have him : HasDerivAt (fun s => (φ (γ s)).im) (d * v).im t :=
    (HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt hcomp :)
  have hzero : (d * v).im = 0 :=
    him.unique ((hasDerivAt_const t (φ (γ t)).im).congr_of_eventuallyEq hlevel)
  have hd : (Complex.normSq d : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hregular).ne'
  refine ⟨(d * v).re / Complex.normSq d, ?_⟩
  have hdv : d * v = ((d * v).re : ℂ) := Complex.ext (by simp) (by simp [hzero])
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hd, ← hdv, ← Complex.mul_conj,
    Complex.star_def]
  ring

namespace ContourRectangle

open TauCeti TauCeti.Contour
open scoped unitInterval Interval

/-- Rescale a four-edge contour to the unit parameter interval. -/
private theorem isPiecewiseC1On_comp_mul_four {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1On γ 0 4) : IsPiecewiseC1On (fun t => γ (4 * t)) 0 1 := by
  obtain ⟨p, hp, hdiff⟩ := hγ.exists_breakpoints
  have hmap : MapsTo (fun t : ℝ => 4 * t) (Icc 0 1) (Icc 0 4) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4),
    min_eq_left (by norm_num : (0 : ℝ) ≤ 4), max_eq_right (by norm_num : (0 : ℝ) ≤ 4)] at hp hdiff
  have hcont : ContinuousOn γ (Icc 0 4) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] using hγ.continuousOn
  have hscaled : ContinuousOn (γ ∘ (fun t : ℝ => 4 * t)) (Icc 0 1) :=
    hcont.comp (by fun_prop) hmap
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hscaled
  refine IsPiecewiseC1On.of_breakpoints hscaled (p.image (· / 4)) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    have h := hp (Finset.mem_coe.mpr hs)
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at h ⊢
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro a b hab hdisj
    rw [uIcc_of_le zero_le_one] at hab
    have hsub : Icc (4 * a) (4 * b) ⊆ Icc (0 : ℝ) 4 := by
      intro t ht
      have ht' : t / 4 ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have he : 4 * (t / 4) = t := by ring
      simpa only [he] using hmap (hab ht')
    have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (4 * a) (4 * b)) := by
      refine Set.disjoint_left.mpr fun t ht htab => ?_
      have hmem : t / 4 ∈ (↑(p.image (· / 4)) : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ht))
      exact Set.disjoint_left.mp hdisj hmem ⟨by linarith [htab.1], by linarith [htab.2]⟩
    refine (hdiff _ _ hsub hdisj').comp (by fun_prop) fun t ht => ?_
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Contract the image of the rectangle boundary to its starting point
inside the holomorphy domain and apply TauCeti's homotopy Cauchy theorem. -/
private theorem integral_of_rectBoundary_contDiff_eq_zero
    {z w : ℂ} {F f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (hF : ContDiff ℝ 1 F) (hmap : MapsTo F (Rectangle z w) Ω) :
    (∫ t in (0 : ℝ)..4, deriv (F ∘ rectBoundary z w) t • f (F (rectBoundary z w t))) = 0 := by
  let γ : ℝ → ℂ := F ∘ rectBoundary z w
  have hγ : IsPiecewiseC1On γ 0 4 :=
    hF.contDiffOn.comp_isPiecewiseC1On (isPiecewiseC1On_rectBoundary z w)
      (fun t _ => rectBoundary_mem_rectangle t)
  have hγ' := isPiecewiseC1On_comp_mul_four hγ
  have hcb : Continuous (rectBoundary z w) := by
    rw [rectBoundary_def]
    exact (rectPolygon z w).continuous_boundaryParam
  let p : Path (F z) (F z) :=
    { toFun := fun t => γ (4 * (t : ℝ))
      continuous_toFun := by
        exact hF.continuous.comp (hcb.comp (continuous_const.mul continuous_subtype_val))
      source' := by simp [γ]
      target' := by simp [γ] }
  have hpext : EqOn p.extend (fun t => γ (4 * t)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact p.extend_apply ht
  let con : I × I → ℂ := fun st => F ((1 - (st.1 : ℝ)) • rectBoundary z w (4 * (st.2 : ℝ)) +
    (st.1 : ℝ) • z)
  let φ : p.Homotopy (Path.refl (F z)) :=
    { toFun := con
      continuous_toFun := by
        dsimp only [con]
        exact hF.continuous.comp (by fun_prop)
      map_zero_left := by intro t; simp [con, p, γ]
      map_one_left := by intro t; simp [con]
      prop' := by
        intro s t ht
        have he : (1 - (s : ℝ)) • z + (s : ℝ) • z = z := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rcases ht with ht | ht
        · subst t
          simpa [con, p, γ] using congrArg F he
        · have hs : t = (1 : I) := ht
          subst t
          simpa [con, p, γ] using congrArg F he }
  have hφΩ (st : I × I) : φ st ∈ Ω := by
    apply hmap
    have hc : Convex ℝ (Rectangle z w) := convex_rectangle z w
    exact hc (rectBoundary_mem_rectangle _)
      (by simpa only [rectBoundary_zero] using rectBoundary_mem_rectangle (z := z) (w := w) 0)
      (sub_nonneg.mpr st.1.2.2) st.1.2.1 (sub_add_cancel _ _)
  have hz := cauchyTheorem_of_pathHomotopy_refl hΩ p (hγ'.congr hpext) φ hφΩ hf
  have hsub : uIoo (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoo_of_le zero_le_one, uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self
  rw [intervalIntegral_deriv_smul_congr (hpext.mono hsub)] at hz
  simp only [deriv_comp_mul_left, smul_assoc, intervalIntegral.integral_smul] at hz
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun u => deriv γ u • f (γ u)) 4
  rw [mul_zero, mul_one] at hscale
  exact hscale.symm.trans hz

/-- Change the oriented parameter interval of a smooth contour by an affine map. -/
private theorem integral_deriv_smul_comp_affine
    {γ : ℝ → ℂ} {f : ℂ → ℂ} {Ω : Set ℂ} (hf : ContinuousOn f Ω)
    (hγ : ContDiff ℝ 1 γ) {a b c d : ℝ} (hγΩ : MapsTo γ (uIcc (c * a + d) (c * b + d)) Ω) :
    ∫ t in a..b, deriv (fun s => γ (c * s + d)) t • f (γ (c * t + d)) =
      ∫ s in c * a + d..c * b + d, deriv γ s • f (γ s) := by
  have himg : (fun t => c * t + d) '' uIcc a b = uIcc (c * a + d) (c * b + d) := by
    rw [show (fun t : ℝ => c * t + d) = (fun x => x + d) ∘ (c * ·) from rfl,
      Set.image_comp, Set.image_const_mul_uIcc, Set.image_add_const_uIcc]
  have hdiff := contDiff_one_iff_deriv.mp hγ
  refine integral_deriv_smul_comp_reparam (φ' := fun _ => c)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul c).add_const d)
    continuousOn_const (fun t _ => hdiff.1 t) hdiff.2.continuousOn ?_
  rw [himg]
  exact hf.mono (image_subset_iff.mpr hγΩ)

/-- An affine traversal of one edge agrees with its ordinary oriented contour integral. -/
private theorem integral_deriv_smul_eq_of_eqOn_comp_affine
    {η γ : ℝ → ℂ} {f : ℂ → ℂ} {Ω : Set ℂ} (hf : ContinuousOn f Ω)
    (hγ : ContDiff ℝ 1 γ) {a p q : ℝ} (hγΩ : MapsTo γ (uIcc p q) Ω)
    (he : EqOn η (fun t => γ (p + (t - a) * (q - p))) (Ioo a (a + 1))) :
    ∫ t in a..a + 1, deriv η t • f (η t) = ∫ s in p..q, deriv γ s • f (γ s) := by
  have hab : a ≤ a + 1 := by linarith
  have hlin (t : ℝ) : p + (t - a) * (q - p) = (q - p) * t + (p - (q - p) * a) := by ring
  rw [← uIoo_of_le hab] at he
  rw [intervalIntegral_deriv_smul_congr he]
  have h := integral_deriv_smul_comp_affine hf hγ (a := a) (b := a + 1)
    (c := q - p) (d := p - (q - p) * a)
  have ha : (q - p) * a + (p - (q - p) * a) = p := by ring
  have hb : (q - p) * (a + 1) + (p - (q - p) * a) = q := by ring
  rw [ha, hb] at h
  simpa only [hlin] using h hγΩ

/-- Split the contour of a mapped rectangle into its four oriented side integrals. -/
private theorem integral_of_rectBoundary_contDiff_eq_edges {z w : ℂ} {F f : ℂ → ℂ}
    {Ω : Set ℂ} (hf : ContinuousOn f Ω) (hF : ContDiff ℝ 1 F)
    (hmap : MapsTo F (Rectangle z w) Ω) :
    (∫ t in (0 : ℝ)..4, deriv (F ∘ rectBoundary z w) t • f (F (rectBoundary z w t))) =
      (∫ x in z.re..w.re, deriv (fun u : ℝ => F (u + z.im * Complex.I)) x •
        f (F (x + z.im * Complex.I))) +
      (∫ y in z.im..w.im, deriv (fun u : ℝ => F (w.re + u * Complex.I)) y •
        f (F (w.re + y * Complex.I))) +
      (∫ x in w.re..z.re, deriv (fun u : ℝ => F (u + w.im * Complex.I)) x •
        f (F (x + w.im * Complex.I))) +
      (∫ y in w.im..z.im, deriv (fun u : ℝ => F (z.re + u * Complex.I)) y •
        f (F (z.re + y * Complex.I))) := by
  let γ : ℝ → ℂ := F ∘ rectBoundary z w
  have hγ : IsPiecewiseC1On γ 0 4 := hF.contDiffOn.comp_isPiecewiseC1On
    (isPiecewiseC1On_rectBoundary z w) (fun t _ => rectBoundary_mem_rectangle t)
  have hi := hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hf
    (fun t _ => hmap (rectBoundary_mem_rectangle t))
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun n : ℕ => (n : ℝ)) (n := 4) fun n hn => hi.mono_set <| by
      rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by positivity) (by exact_mod_cast Nat.succ_le_iff.mpr hn)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Nat.reduceAdd, zero_add] at hsplit
  -- Fold the composed boundary into γ before splitting at its four vertices.
  change (∫ t in (0 : ℝ)..4, deriv γ t • f (γ t)) = _
  rw [← hsplit]
  have hco : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
  have hline₁ (y : ℝ) : ContDiff ℝ 1 (fun t : ℝ => F (t + y * Complex.I)) :=
    hF.comp (hco.add contDiff_const)
  have hline₂ (x : ℝ) : ContDiff ℝ 1 (fun t : ℝ => F (x + t * Complex.I)) :=
    hF.comp (contDiff_const.add (hco.mul contDiff_const))
  have hhor (y : ℝ) (hy : y ∈ uIcc z.im w.im) :
      MapsTo (fun t : ℝ => F (t + y * Complex.I)) (uIcc z.re w.re) Ω := fun t ht =>
    hmap (by simpa [Rectangle, mem_reProdIm] using And.intro ht hy)
  have hvert (x : ℝ) (hx : x ∈ uIcc z.re w.re) :
      MapsTo (fun t : ℝ => F (x + t * Complex.I)) (uIcc z.im w.im) Ω := fun t ht =>
    hmap (by simpa [Rectangle, mem_reProdIm] using And.intro hx ht)
  have h₁ := integral_deriv_smul_eq_of_eqOn_comp_affine hf (hline₁ z.im)
    (hhor z.im left_mem_uIcc) (η := γ) (a := 0) fun t ht => by
      dsimp only [γ, Function.comp_apply]
      rw [rectBoundary_of_mem_Icc_zero_one ⟨ht.1.le, by linarith [ht.2]⟩, sub_zero]
  have h₂ := integral_deriv_smul_eq_of_eqOn_comp_affine hf (hline₂ w.re)
    (hvert w.re right_mem_uIcc) (η := γ) (a := 1) fun t ht => by
      dsimp only [γ, Function.comp_apply]
      rw [rectBoundary_of_mem_Icc_one_two ⟨ht.1.le, by linarith [ht.2]⟩]
  have h₃ := integral_deriv_smul_eq_of_eqOn_comp_affine hf (hline₁ w.im)
    (uIcc_comm z.re w.re ▸ hhor w.im right_mem_uIcc) (η := γ) (a := 2) fun t ht => by
      dsimp only [γ, Function.comp_apply]
      rw [rectBoundary_of_mem_Icc_two_three ⟨ht.1.le, by linarith [ht.2]⟩]
  have h₄ := integral_deriv_smul_eq_of_eqOn_comp_affine hf (hline₂ z.re)
    (uIcc_comm z.im w.im ▸ hvert z.re left_mem_uIcc) (η := γ) (a := 3) fun t ht => by
      dsimp only [γ, Function.comp_apply]
      rw [rectBoundary_of_mem_Icc_three_four ⟨ht.1.le, by linarith [ht.2]⟩]
  norm_num only at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end ContourRectangle

/-- A holomorphic contour deformation with joining arcs tending to zero preserves
an ordinary improper integral. The homotopy is given concretely by `H(s,t)`, with
`s∈[0,1]` and `t∈ℝ`; both oriented joining integrals are explicitly retained.
Temme, Chapter 2, pp. 34–38. -/
theorem tendsto_integral_homotopy_of_joining_arcs_zero {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ 1 H) (himage : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t) ∈ Ω)
    (hupper : Tendsto (fun R : ℝ => ∫ s : ℝ in (0 : ℝ)..1,
      f (H (s, R)) * deriv (fun u : ℝ => H (u, R)) s) atTop (𝓝 0))
    (hlower : Tendsto (fun R : ℝ => ∫ s : ℝ in (0 : ℝ)..1,
      f (H (s, -R)) * deriv (fun u : ℝ => H (u, -R)) s) atTop (𝓝 0))
    {L : ℂ} (hlimit : Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R,
      f (H (1, t)) * deriv (fun u : ℝ => H (1, u)) t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R,
      f (H (0, t)) * deriv (fun u : ℝ => H (0, u)) t) atTop (𝓝 L) := by
  let F : ℂ → ℂ := fun z => H (z.re, z.im)
  have hF : ContDiff ℝ 1 F := hH.comp (reCLM.contDiff.prodMk imCLM.contDiff)
  have hlimit' := (hlimit.add hlower).sub hupper
  simp only [add_zero, sub_zero] at hlimit'
  refine hlimit'.congr' (Eventually.of_forall fun R => ?_)
  let z : ℂ := ⟨0, -R⟩
  let w : ℂ := ⟨1, R⟩
  have hFΩ : MapsTo F (Rectangle z w) Ω := by
    intro p hp
    have hx : p.re ∈ uIcc z.re w.re := hp.1
    exact himage p.re (by simpa only [z, w, uIcc_of_le zero_le_one] using hx) p.im
  have hz := ContourRectangle.integral_of_rectBoundary_contDiff_eq_zero hΩ
    hf.differentiableOn hF hFΩ
  rw [ContourRectangle.integral_of_rectBoundary_contDiff_eq_edges hf.continuousOn hF hFΩ] at hz
  simp only [F, z, w, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, smul_eq_mul,
    mul_comm (deriv _ _) (f _)] at hz
  rw [intervalIntegral.integral_symm (0 : ℝ) 1, intervalIntegral.integral_symm (-R) R] at hz
  linear_combination hz

end Complex

namespace Asymptotics

/-- The full Gaussian saddle expansion for an analytic amplitude with an integrable
Gaussian-weighted tail. This tail assumption implies exponentially negligible outer
pieces after increasing the Laplace parameter. Temme, Chapter 2, pp. 34–38. -/
theorem hasAsymptoticExpansion_integral_gaussian_of_analyticAt {g : ℝ → ℂ}
    (hg : AnalyticAt ℝ g 0) {c : ℝ}
    (hi : Integrable (fun u : ℝ => (_root_.Real.exp (-c * u ^ 2) : ℂ) * g u)) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (w : ℝ) => (w : ℂ) ^ (-((n : ℂ) + 1 / 2)))
      (fun n => (_root_.Real.sqrt (2 * π) : ℂ) * iteratedDeriv (2 * n) g 0 /
        (2 ^ n * (n.factorial : ℂ)))
      (fun w : ℝ => ∫ u : ℝ, (_root_.Real.exp (-w * u ^ 2 / 2) : ℂ) * g u) := by
  obtain ⟨p, R, hR⟩ := hg
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hcont : ContinuousOn g (Icc (-(r : ℝ)) r) := by
    refine hR.continuousOn.mono fun u hu => ?_
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hrR
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_le.2 hu
  have hmain := hasAsymptoticExpansion_integral_cexp_neg_mul_sq hR.hasFPowerSeriesAt hr
    (show (0 : ℝ) < 1 / 2 by norm_num) hcont
  have htend : Tendsto (fun w : ℝ => ((w / 2 : ℝ) : ℂ)) atTop (sectorAtTop (1 / 2)) := by
    rw [sectorAtTop_def]
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · have : (fun w : ℝ => ‖((w / 2 : ℝ) : ℂ)‖) =ᶠ[atTop] fun w => w / 2 := by
        filter_upwards [eventually_ge_atTop 0] with w hw
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr' this.symm
    · filter_upwards [eventually_ge_atTop 0] with w hw
      simp only [norm_real, ofReal_re, Real.norm_of_nonneg (by linarith : 0 ≤ w / 2)]
      linarith
  have hm := hmain.comp_tendsto htend
  set k : ℝ → ℂ := fun u => (Real.exp (-c * u ^ 2) : ℂ) * g u
  set F : ℝ → ℝ → ℂ := fun w u => (Real.exp (-w * u ^ 2 / 2) : ℂ) * g u
  have hFk : ∀ w u, F w u = (Real.exp (-(w / 2 - c) * u ^ 2) : ℂ) * k u := by
    intro w u
    simp only [F, k, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  have hFint : ∀ w, 2 * c ≤ w → Integrable (F w) := by
    intro w hw
    refine hi.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
    · have : F w = fun u => (Real.exp (-(w / 2 - c) * u ^ 2) : ℂ) * k u :=
        funext (hFk w)
      rw [this]
      exact (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · rw [hFk, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      nlinarith [sq_nonneg u]
  set K := ∫ u, ‖k u‖
  have htail : ∀ s : ℝ, (fun w : ℝ => (∫ u, F w u) -
      ∫ x in -(r : ℝ)..r, cexp (-((w / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) • g x) =O[atTop]
      fun w => w ^ s := by
    intro s
    refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop
      (show 0 < (r : ℝ) ^ 2 / 2 by positivity) s).isBigO
    refine IsBigO.of_bound (K * Real.exp (c * r ^ 2)) ?_
    filter_upwards [eventually_ge_atTop (2 * c)] with w hw
    have hM : (∫ x in -(r : ℝ)..r, cexp (-((w / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) • g x) =
        ∫ x in Ioc (-(r : ℝ)) r, F w x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [F, smul_eq_mul]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hM, ← integral_add_compl measurableSet_Ioc (hFint w hw), add_sub_cancel_left]
    have hb : ∀ u ∈ (Ioc (-(r : ℝ)) r)ᶜ, ‖F w u‖ ≤ Real.exp (-(w / 2 - c) * r ^ 2) * ‖k u‖ := by
      intro u hu
      rw [hFk, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have hu2 : (r : ℝ) ^ 2 ≤ u ^ 2 := by
        simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hu
        rcases hu with hu | hu <;> nlinarith
      nlinarith
    have h1 : ‖∫ u in (Ioc (-(r : ℝ)) r)ᶜ, F w u‖ ≤
        ∫ u in (Ioc (-(r : ℝ)) r)ᶜ, Real.exp (-(w / 2 - c) * r ^ 2) * ‖k u‖ :=
      norm_integral_le_of_norm_le ((hi.norm.const_mul _).integrableOn)
        ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall hb))
    have h2 : ∫ u in (Ioc (-(r : ℝ)) r)ᶜ, Real.exp (-(w / 2 - c) * r ^ 2) * ‖k u‖ ≤
        Real.exp (-(w / 2 - c) * r ^ 2) * K := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi.norm
        (Eventually.of_forall fun u => norm_nonneg _)) (Real.exp_pos _).le
    have h3 : Real.exp (-(w / 2 - c) * r ^ 2) * K =
        K * Real.exp (c * r ^ 2) * ‖Real.exp (-((r : ℝ) ^ 2 / 2) * w)‖ := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, mul_comm]
      congr 2
      ring
    linarith
  have hm2 := hm.smul_scale (ψ := fun (n : ℕ) (w : ℝ) => (w : ℂ) ^ (-((n : ℂ) + 1 / 2)))
    (κ := fun n => ((1 / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2))) (fun n => by
      filter_upwards [eventually_ge_atTop 0] with w hw
      rw [show ((w / 2 : ℝ) : ℂ) = (w : ℂ) * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        mul_cpow_ofReal_nonneg hw (by norm_num)]
      ring)
  have hcoef : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)) •
      (Complex.Gamma ((n : ℂ) + 1 / 2) • p.coeff (2 * n)) =
      (_root_.Real.sqrt (2 * π) : ℂ) * iteratedDeriv (2 * n) g 0 /
        (2 ^ n * (n.factorial : ℂ)) := by
    intro n
    have h2fac : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
    have hcoeff : p.coeff (2 * n) = iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ) := by
      have h := hR.factorial_smul 1 (2 * n)
      rw [iteratedDeriv_eq_iteratedFDeriv, ← h, nsmul_eq_mul, mul_div_cancel_left₀ _ h2fac]
      rfl
    have hΓ := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) + 1 / 2)
    rw [show (n : ℂ) + 1 / 2 + 1 / 2 = (n : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial,
      show 2 * ((n : ℂ) + 1 / 2) = ((2 * n : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial,
      show (1 : ℂ) - (((2 * n : ℕ) : ℂ) + 1) = -((2 * n : ℕ) : ℂ) by ring,
      Complex.cpow_neg, Complex.cpow_natCast] at hΓ
    have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hG : Complex.Gamma ((n : ℂ) + 1 / 2) =
        ((2 * n).factorial : ℂ) * ((2 : ℂ) ^ (2 * n))⁻¹ * (√π : ℂ) / (n.factorial : ℂ) := by
      rw [eq_div_iff hfac, hΓ]
    have hκ : ((1 / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)) = 2 ^ n * (√2 : ℂ) := by
      rw [show ((1 / 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ)⁻¹ by push_cast; ring,
        Complex.inv_cpow _ _ (by
          rw [Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, neg_neg,
        Complex.cpow_add _ _ (by norm_num), Complex.cpow_natCast,
        show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by norm_num), Real.sqrt_eq_rpow]
      push_cast
      ring
    rw [hκ, hG, hcoeff, smul_eq_mul, smul_eq_mul,
      show _root_.Real.sqrt (2 * π) = √2 * √π from Real.sqrt_mul (by norm_num) _]
    push_cast
    field_simp
    ring
  have hm3 := hm2.congr_coeff hcoef
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  have hb : (fun w : ℝ => w ^ (-((N : ℝ) + 1 / 2))) =O[atTop]
      fun w : ℝ => (w : ℂ) ^ (-((N : ℂ) + 1 / 2)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    rw [norm_cpow_eq_rpow_re_of_pos hw, Real.norm_of_nonneg (by positivity)]
    simp
  refine ((hm3.isBigO N).add ((htail _).trans hb)).congr_left fun w => ?_
  simp only [Function.comp_apply]
  abel

end Asymptotics
