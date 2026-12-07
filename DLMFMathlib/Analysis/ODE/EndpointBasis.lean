/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import DLMFMathlib.Analysis.Analytic.EulerPrimitive
import DLMFMathlib.Analysis.Complex.LogLimits
import DLMFMathlib.Analysis.Complex.SlitDisc
import DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Filter-relative recessive solutions and satisfactory endpoint bases

Olver, *Asymptotics and Special Functions*, Chapter 5, §§6–7, pp. 153–155. The solution space is
explicit. Independent dominant denominators
must be eventually nonzero; `IsLittleO` then agrees with the ordinary ratio limit
without introducing artifacts from totalized division at zeros. The local derivative of a
quotient determines its endpoint behavior when it is an analytic numerator times a power.
-/

@[expose] public noncomputable section

open Filter Asymptotics Set Bornology
open scoped Topology Real

namespace ODE

/-- A nonzero solution is recessive along a specified approach if it is negligible
relative to every independent solution; those dominant denominators are eventually
nonzero. Olver, Chapter 5, §§6–7. -/
def IsRecessiveAt {α 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (α → 𝕜))
    (l : Filter α) (f : α → 𝕜) : Prop :=
  f ∈ V ∧ f ≠ 0 ∧ ∀ g ∈ V, LinearIndependent 𝕜 ![f, g] →
    (∀ᶠ x in l, g x ≠ 0) ∧ IsLittleO l f g

/-- The solution-space, nontriviality and dominant-ratio conditions defining recessiveness. -/
theorem isRecessiveAt_iff {α 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (α → 𝕜))
    (l : Filter α) (f : α → 𝕜) : IsRecessiveAt V l f ↔
    f ∈ V ∧ f ≠ 0 ∧ ∀ g ∈ V, LinearIndependent 𝕜 ![f, g] →
      (∀ᶠ x in l, g x ≠ 0) ∧ IsLittleO l f g := Iff.rfl

/-- Recessive solutions for the same approach differ only by a nonzero constant.
Olver, Chapter 5, §7, pp. 154–155. -/
theorem IsRecessiveAt.exists_smul_eq {α 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (α → 𝕜)} {l : Filter α} [l.NeBot] {f g : α → 𝕜}
    (hf : IsRecessiveAt V l f) (hg : IsRecessiveAt V l g) :
    ∃ c : 𝕜, c ≠ 0 ∧ g = c • f := by
  have hdep : ¬ LinearIndependent 𝕜 ![g, f] := by
    intro hi
    have hgf := hg.2.2 f hf.1 hi
    have hfg := hf.2.2 g hg.1 (LinearIndependent.pair_symm_iff.mp hi)
    have hsmall := (hfg.2.trans hgf.2).def (half_pos zero_lt_one)
    obtain ⟨x, hx, hxne⟩ := (hsmall.and hgf.1).exists
    have hn := norm_pos_iff.mpr hxne
    nlinarith
  rw [linearIndependent_fin2] at hdep
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdep
  obtain ⟨c, hc⟩ := not_forall.mp ((not_and.mp hdep) hf.2.1)
  have he : c • f = g := not_ne_iff.mp hc
  refine ⟨c, ?_, he.symm⟩
  intro hc0
  exact hg.2.1 (by rw [← he, hc0, zero_smul])

/-- A fundamental pair includes a recessive member at every specified endpoint where
one exists. The approaches can describe distinct ends or different Stokes sectors.
Olver, Chapter 5, §7. -/
def IsNumericallySatisfactoryPair {α 𝕜 ι : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (α → 𝕜)) (approach : ι → Filter α) (f g : α → 𝕜) : Prop :=
  LinearIndependent 𝕜 ![f, g] ∧ Submodule.span 𝕜 ({f, g} : Set (α → 𝕜)) = V ∧
    ∀ i, (∃ h, IsRecessiveAt V (approach i) h) →
      IsRecessiveAt V (approach i) f ∨ IsRecessiveAt V (approach i) g

/-- The basis and endpoint-recessiveness conditions of numerical satisfactory pairing. -/
theorem isNumericallySatisfactoryPair_iff {α 𝕜 ι : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (α → 𝕜)) (approach : ι → Filter α) (f g : α → 𝕜) :
    IsNumericallySatisfactoryPair V approach f g ↔
      LinearIndependent 𝕜 ![f, g] ∧ Submodule.span 𝕜 ({f, g} : Set (α → 𝕜)) = V ∧
        ∀ i, (∃ h, IsRecessiveAt V (approach i) h) →
          IsRecessiveAt V (approach i) f ∨ IsRecessiveAt V (approach i) g := Iff.rfl

variable {α 𝕜 : Type*} [RCLike 𝕜] {l : Filter α} {f g : α → 𝕜}

/-- Divergence of the quotient of two basis solutions makes the denominator recessive. -/
theorem isRecessiveAt_span_pair_of_tendsto_norm_div_atTop
    (hi : LinearIndependent 𝕜 ![f, g])
    (hR : Tendsto (fun x => ‖g x / f x‖) l atTop) :
    IsRecessiveAt (Submodule.span 𝕜 {f, g}) l f := by
  refine ⟨Submodule.subset_span (by simp), hi.ne_zero 0, ?_⟩
  intro y hy hyi
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  have hb : b ≠ 0 := by
    by_contra hb
    have hh := LinearIndependent.pair_iff.mp hyi (-a) 1
      (by simp [hb, neg_smul])
    exact one_ne_zero hh.2
  have hg : ∀ᶠ x in l, g x ≠ 0 := by
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with x hx h
    simp [h] at hx
  have h₀ : Tendsto (fun x => f x / g x) l (𝓝 0) := by
    have h := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hR)
    simpa only [Function.comp_def, inv_div] using h
  have h₁ : Tendsto (fun x => (a • f + b • g) x / g x) l (𝓝 b) := by
    have h := (h₀.const_mul a).const_add b
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hg] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
      div_self hx, mul_one, add_comm b]
  refine ⟨?_, ?_⟩
  · filter_upwards [h₁.eventually_ne hb] with x hx hy
    simp [hy] at hx
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · have h := h₀.div h₁ hb
      simp only [zero_div] at h
      apply h.congr'
      filter_upwards [hg] with x hx
      exact div_div_div_cancel_right₀ hx _ _
    · filter_upwards [h₁.eventually_ne hb] with x hx hy
      simp [hy] at hx

/-- A bounded quotient with no limit precludes a recessive solution in the span of the pair. -/
theorem not_exists_isRecessiveAt_span_pair_of_bounded_div_of_no_limit [l.NeBot]
    (hi : LinearIndependent 𝕜 ![f, g]) (hf : ∀ᶠ x in l, f x ≠ 0)
    (hR : ∃ B : ℝ, ∀ᶠ x in l, ‖g x / f x‖ ≤ B)
    (hlim : ∀ c : 𝕜, ¬ Tendsto (fun x => g x / f x) l (𝓝 c)) :
    ¬ ∃ y, IsRecessiveAt (Submodule.span 𝕜 {f, g}) l y := by
  rintro ⟨y, hy⟩
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.mp hy.1
  subst y
  have hcoord (d : 𝕜) (hD : Tendsto (fun x => (a • f + b • g) x / f x) l (𝓝 d))
      (hb : b ≠ 0) : Tendsto (fun x => g x / f x) l (𝓝 ((d - a) / b)) := by
    have hT := (hD.sub_const a).div_const b
    apply hT.congr'
    filter_upwards [hf] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
      div_self hx, mul_one, add_sub_cancel_left]
    field_simp [hb]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha
      exact hy.2.1 (by simp [ha, hb])
    have hind : LinearIndependent 𝕜 ![a • f + b • g, g] := by
      have h' : LinearIndependent 𝕜 ![a • f + b • g, (0 : 𝕜) • f + (1 : 𝕜) • g] :=
        by
          rw [LinearIndependent.pair_add_smul_add_smul_iff]
          exact ⟨hi, by simpa using ha⟩
      simpa only [zero_smul, one_smul, zero_add] using h'
    have hsmall := (hy.2.2 g (Submodule.subset_span (by simp)) hind).2
    have hBigO : g =O[l] f := by
      obtain ⟨B, hB⟩ := hR
      refine isBigO_iff.mpr ⟨B, ?_⟩
      filter_upwards [hB, hf] with x hBx hx
      rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hx)] at hBx
    have hO := hsmall.trans_isBigO hBigO
    have hz := (isLittleO_iff_tendsto' (by
      filter_upwards [hf] with x hx hx'
      contradiction)).mp hO
    apply ha
    refine tendsto_nhds_unique ?_ hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf] with x hx
    simp [hb, hx]
  · have hind : LinearIndependent 𝕜 ![a • f + b • g, f] := by
      have h' : LinearIndependent 𝕜 ![(1 : 𝕜) • f + (0 : 𝕜) • g, a • f + b • g] :=
        by
          rw [LinearIndependent.pair_add_smul_add_smul_iff]
          exact ⟨hi, by simpa using hb⟩
      exact LinearIndependent.pair_symm_iff.mp (by simpa only [zero_smul, one_smul,
        add_zero] using h')
    have hsmall := (hy.2.2 f (Submodule.subset_span (by simp)) hind).2
    have hz := (isLittleO_iff_tendsto' (by filter_upwards [hf] with x hx hx'; contradiction))
      |>.mp hsmall
    exact hlim _ (hcoord 0 hz hb)

end ODE

namespace Complex

private theorem eventuallyEq_add_const_of_eventually_hasDerivAt_slitPlane
    {F G D : ℂ → ℂ}
    (hF : ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), HasDerivAt F (D z) z)
    (hG : ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), HasDerivAt G (D z) z) :
    ∃ C : ℂ, F =ᶠ[𝓝[slitPlane] (0 : ℂ)] (fun z => G z + C) := by
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hF.and hG))
  let S := Metric.ball (0 : ℂ) r ∩ slitPlane
  have hd (z : ℂ) (hz : z ∈ S) : HasDerivAt (fun w => F w - G w) 0 z := by
    obtain ⟨hf, hg⟩ := he hz.1 hz.2
    simpa only [sub_self] using hf.fun_sub hg
  obtain ⟨C, hC⟩ := (Metric.isOpen_ball.inter isOpen_slitPlane).exists_is_const_of_deriv_eq_zero
    (isPathConnected_ball_inter_slitPlane hr).isConnected.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 r from
    Metric.ball_mem_nhds 0 hr).filter_mono nhdsWithin_le_nhds] with z hz hball
  exact sub_eq_iff_eq_add'.mp (hC z ⟨hball, hz⟩)

private theorem tendsto_norm_atTop_of_mul_tendsto_nhds_ne_zero
    {α : Type*} {l : Filter α} {F G : α → ℂ} {A : ℂ}
    (hG : Tendsto G l (𝓝 0)) (h : Tendsto (fun x => F x * G x) l (𝓝 A)) (hA : A ≠ 0) :
    Tendsto (fun x => ‖F x‖) l atTop := by
  have hne := h.eventually_ne hA
  have hInv : Tendsto (fun x => (F x)⁻¹) l (𝓝 0) := by
    have hh := hG.div h hA
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hne] with x hx
    exact div_mul_cancel_right₀ (right_ne_zero_of_mul hx) _
  have hInv' : Tendsto (fun x => (F x)⁻¹) l (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hInv, hne.mono fun x hx => inv_ne_zero (left_ne_zero_of_mul hx)⟩
  have hh := tendsto_inv₀_nhdsNE_zero.comp hInv'
  exact tendsto_norm_atTop_iff_cobounded.mpr (by simpa only [Function.comp_def, inv_inv] using hh)

/-- A nonzero leading numerator yields divergence of the primitive when the indicial
gap has positive real part or is zero. -/
theorem tendsto_norm_atTop_of_eventually_hasDerivAt_cpow
    {F k : ℂ → ℂ} {τ : ℂ} (hk : AnalyticAt ℂ k 0) (hk0 : k 0 ≠ 0)
    (hτ : 0 < τ.re ∨ τ = 0)
    (hD : ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), HasDerivAt F (k z * z ^ (-τ - 1)) z) :
    Tendsto (fun z => ‖F z‖) (𝓝[slitPlane] (0 : ℂ)) atTop := by
  let L := 𝓝[slitPlane] (0 : ℂ)
  obtain ⟨H, c, hH, hH0, hc0, hc, hder⟩ := hk.exists_cpow_log_primitive (τ := τ)
  obtain ⟨C, he⟩ := eventuallyEq_add_const_of_eventually_hasDerivAt_slitPlane hD hder
  have hT : Tendsto H L (𝓝 (H 0)) := hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases hτ with hτ | rfl
  · have hτne : τ ≠ 0 := fun h => by simp [h] at hτ
    have hZ : Tendsto (fun z : ℂ => z ^ τ) L (𝓝 0) := by
      have h := (continuousAt_cpow_zero_of_re_pos hτ).comp_of_eq
        (show ContinuousAt (fun z : ℂ => (z, τ)) 0 by fun_prop) rfl
      simpa only [Function.comp_def, zero_cpow hτne] using
        h.tendsto.mono_left (show L ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)
    have hlog : Tendsto (fun z : ℂ => c * (z ^ τ * log z)) L (𝓝 0) := by
      by_cases h : c = 0
      · simpa only [h, zero_mul] using
          (show Tendsto (fun _ : ℂ => (0 : ℂ)) L (𝓝 0) from tendsto_const_nhds)
      · obtain ⟨N, hN⟩ := hc h
        have hn : N ≠ 0 := fun hh => hτne (by simp [hN, hh])
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hh := ((continuousAt_id.pow n : ContinuousAt (fun z : ℂ => z ^ n) 0).tendsto.mul
          continuousAt_mul_log_zero.tendsto).const_mul c
        simpa only [hN, cpow_natCast, pow_succ, mul_assoc, Pi.pow_apply, id_eq, zero_mul,
          mul_zero] using
          hh.mono_left (show L ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)
    apply tendsto_norm_atTop_of_mul_tendsto_nhds_ne_zero hZ ?_
      (show H 0 ≠ 0 by rw [hH0]; exact div_ne_zero hk0 (neg_ne_zero.mpr hτne))
    have ht := (hT.add hlog).add (hZ.const_mul C)
    simp only [add_zero, mul_zero] at ht
    apply ht.congr'
    filter_upwards [he, self_mem_nhdsWithin] with z hz hslit
    have hp : z ^ (-τ) * z ^ τ = 1 := by
      rw [← cpow_add _ _ (slitPlane_ne_zero hslit), neg_add_cancel, cpow_zero]
    rw [hz, add_mul, add_mul]
    rw [show z ^ (-τ) * H z * z ^ τ = H z * (z ^ (-τ) * z ^ τ) by ring, hp, mul_one]
    ring
  · have hZ : Tendsto (fun z : ℂ => (log z)⁻¹) L (𝓝 0) := by
      have hh := continuousAt_inv_log_zero.tendsto.mono_left
        (show L ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)
      simpa only [log_zero, inv_zero] using hh
    apply tendsto_norm_atTop_of_mul_tendsto_nhds_ne_zero hZ ?_ hk0
    have ht := ((hT.add_const C).mul hZ).const_add (k 0)
    simp only [mul_zero, add_zero] at ht
    apply ht.congr'
    have hlog0 : ∀ᶠ z in L, log z ≠ 0 := by
      have hh := tendsto_norm_log_nhdsNE_zero.mono_left
        (nhdsWithin_mono _ (show slitPlane ⊆ ({(0 : ℂ)} : Set ℂ)ᶜ from
          fun z hz => slitPlane_ne_zero hz))
      filter_upwards [hh.eventually (eventually_gt_atTop 0)] with z hz
      exact norm_pos_iff.mp hz
    filter_upwards [he, hlog0] with z hz hlog
    rw [hz, neg_zero, cpow_zero, one_mul, hc0 rfl]
    field_simp [hlog]
    ring

private theorem tendsto_ofReal_nhdsGT_zero_slitPlane :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[slitPlane] (0 : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [ofReal_zero] using
    (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
    (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).mono fun x hx =>
      (show (x : ℂ) ∈ slitPlane from Or.inl (by simpa only [ofReal_re] using
        (show 0 < x from hx)))⟩

private theorem ofReal_cpow_eq_neg_one_of_im_ne_zero {τ : ℂ} (hτ : τ.re = 0) (hIm : τ.im ≠ 0) :
    ((Real.exp (Real.pi / τ.im) : ℝ) : ℂ) ^ (-τ) = -1 := by
  have hEq : τ = (τ.im : ℂ) * I := by
    apply Complex.ext
    · simp [hτ]
    · simp
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    Complex.ofReal_exp, Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  calc
    _ = exp (-(π * I)) := by
      congr 1
      conv_lhs => congr; rfl; rw [hEq]
      rw [Complex.ofReal_div]
      field_simp [show (τ.im : ℂ) ≠ 0 from ofReal_ne_zero.mpr hIm]
    _ = _ := exp_neg_pi_mul_I

/-- For a nonzero purely imaginary indicial gap the primitive is bounded on the slit
disc, and its restriction to the positive ray oscillates without a limit. -/
theorem bounded_and_no_real_limit_of_eventually_hasDerivAt_cpow
    {F k : ℂ → ℂ} {τ : ℂ} (hk : AnalyticAt ℂ k 0) (hk0 : k 0 ≠ 0)
    (hτ : τ.re = 0) (hIm : τ.im ≠ 0)
    (hD : ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), HasDerivAt F (k z * z ^ (-τ - 1)) z) :
    (∃ B : ℝ, ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), ‖F z‖ ≤ B) ∧
      ∀ A : ℂ, ¬ Tendsto (fun x : ℝ => F (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  let L := 𝓝[slitPlane] (0 : ℂ)
  obtain ⟨H, c, hH, hH0, -, hc, hder⟩ := hk.exists_cpow_log_primitive (τ := τ)
  have hc0 : c = 0 := by
    by_contra hn
    obtain ⟨N, hN⟩ := hc hn
    exact hIm (by rw [hN, natCast_im])
  obtain ⟨C, he⟩ := eventuallyEq_add_const_of_eventually_hasDerivAt_slitPlane hD hder
  simp only [hc0, zero_mul, add_zero] at he
  have hT : Tendsto H L (𝓝 (H 0)) := hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hτne : τ ≠ 0 := fun he => hIm (by simp [he])
  have h0 : H 0 ≠ 0 := by rw [hH0]; exact div_ne_zero hk0 (neg_ne_zero.mpr hτne)
  constructor
  · refine ⟨Real.exp (π * |τ.im|) * (‖H 0‖ + 1) + ‖C‖, ?_⟩
    filter_upwards [he, self_mem_nhdsWithin, hT.norm.eventually
      (gt_mem_nhds (lt_add_one ‖H 0‖))] with z hz hzS hB
    rw [hz]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]
    refine mul_le_mul ?_ hB.le (norm_nonneg _) (Real.exp_pos _).le
    simpa only [neg_re, neg_im, hτ, neg_zero, Real.rpow_zero, one_mul, abs_neg] using
      norm_cpow_le_rpow_mul_exp (slitPlane_ne_zero hzS) (-τ)
  · intro A hlim
    let d := Real.exp (π / τ.im)
    have hd : 0 < d := Real.exp_pos _
    have hdcp : (d : ℂ) ^ (-τ) = -1 := ofReal_cpow_eq_neg_one_of_im_ne_zero hτ hIm
    have hscale : Tendsto (fun x : ℝ => d * x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hh := ((continuous_id.const_mul d).tendsto 0).mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
        simpa only [mul_zero, id_eq] using hh
      · have hh : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
        exact hh.mono fun _ hx => mul_pos hd hx
    have hleft := (hlim.comp hscale).sub hlim
    have hright := ((hT.comp (tendsto_ofReal_nhdsGT_zero_slitPlane.comp hscale)).const_mul (-1)).sub
      (hT.comp tendsto_ofReal_nhdsGT_zero_slitPlane)
    have hnorm : (fun x : ℝ => ‖F ((d * x : ℝ) : ℂ) - F (x : ℂ)‖) =ᶠ[𝓝[>] (0 : ℝ)]
        fun x => ‖-1 * H ((d * x : ℝ) : ℂ) - H (x : ℂ)‖ := by
      filter_upwards [tendsto_ofReal_nhdsGT_zero_slitPlane.eventually he,
        (tendsto_ofReal_nhdsGT_zero_slitPlane.comp hscale).eventually he,
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx hx' hx0
      dsimp only [Function.comp_def] at hx hx'
      rw [hx, hx', Complex.ofReal_mul, TauCeti.ofReal_mul_cpow hd.le (x : ℂ) (-τ), hdcp]
      rw [show (-1 * (x : ℂ) ^ (-τ) * H ((d : ℂ) * (x : ℂ)) + C -
          ((x : ℂ) ^ (-τ) * H (x : ℂ) + C)) =
          (x : ℂ) ^ (-τ) * (-1 * H ((d : ℂ) * (x : ℂ)) - H (x : ℂ)) by ring,
        norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, neg_re, hτ, neg_zero, Real.rpow_zero, one_mul]
    have hL : Tendsto (fun x : ℝ => ‖F ((d * x : ℝ) : ℂ) - F (x : ℂ)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self, norm_zero, Function.comp_def] using hleft.norm
    have hR : Tendsto (fun x : ℝ => ‖-1 * H ((d * x : ℝ) : ℂ) - H (x : ℂ)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖-1 * H 0 - H 0‖) := by
      simpa only [Function.comp_def] using hright.norm
    have heq := tendsto_nhds_unique (hL.congr' hnorm) hR
    have hneg : -1 * H 0 - H 0 ≠ 0 := by
      rw [show -1 * H 0 - H 0 = (-2 : ℂ) * H 0 by ring]
      exact mul_ne_zero (by norm_num) h0
    exact hneg (norm_eq_zero.mp heq.symm)

end Complex
