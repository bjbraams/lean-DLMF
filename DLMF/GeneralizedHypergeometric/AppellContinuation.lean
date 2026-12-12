/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
import DLMF.GeneralizedHypergeometric.Appell.RegularizedF4
import DLMF.Gamma.RecipGammaDeriv
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import DLMFMathlib.Analysis.Complex.IntegerLattice
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Coalescing Appell connection parameters (DLMF 16.16.10)

The combined large-variable connection expression for `F₄` is continued before it is evaluated
at integer exponent differences. This retains every upper parameter and avoids evaluating its
singular Gamma factors separately. The Appell double series is never evaluated outside its
convergence region in place of a continued value.

## Main definitions

* `appellF4InfinityExpression`: the two-term connection expression of DLMF 16.16.10.
* `appellF4InfinityBranch`: the connection branch at every upper parameter.
* `appellInfinityDomain`: the domain of convergence of the two large-variable series.

## Main results

* `appellF4_infinity_parameter_limit`: the connection terms have a locally uniform limit in the
  upper parameters.
* `appellF4_infinity_all_parameters`: the limiting expression is a continued `F₄` branch for all
  upper parameters.
-/

public noncomputable section
open Complex Filter Set
open scoped Real Topology Nat unitInterval
namespace DLMF.Hypergeometric

/-- The full two-term F4 connection expression, meaningful before its combined parameter limit. -/
@[expose]
def appellF4InfinityExpression (a b c c' : ℂ) (p : ℂ × ℂ) : ℂ :=
  Gamma c'*Gamma (b-a)/(Gamma (c'-a)*Gamma b)*(-p.2)^(-a)*
    appellF4 a (a-c'+1) c (a-b+1) (p.1/p.2) (1/p.2)+
  Gamma c'*Gamma (a-b)/(Gamma (c'-b)*Gamma a)*(-p.2)^(-b)*
    appellF4 b (b-c'+1) c (b-a+1) (p.1/p.2) (1/p.2)

/-- The connection branch at every upper parameter, including coalescing integer exponents. -/
@[expose]
def appellF4InfinityBranch (a b c c' : ℂ) (p : ℂ × ℂ) : ℂ :=
  limUnder (𝓝[≠] a) (fun a' => appellF4InfinityExpression a' b c c' p)

/-- The two large-variable series converge on this branch domain. -/
@[expose]
def appellInfinityDomain : Set (ℂ × ℂ) :=
  {p | (p.1/p.2,1/p.2)∈appellF4Domain ∧ -p.2∈slitPlane}

/-- The inequalities and branch restrictions defining the infinity domain are open. -/
private theorem isOpen_appellInfinityDomain : IsOpen appellInfinityDomain := by
  let U : Set (ℂ × ℂ) := {p | -p.2 ∈ slitPlane}
  have hU : IsOpen U := isOpen_slitPlane.preimage continuous_snd.neg
  have hy (p : ℂ × ℂ) (hp : p ∈ U) : p.2 ≠ 0 := by
    have h := slitPlane_ne_zero hp
    exact neg_ne_zero.mp h
  have hT : ContinuousOn (fun p : ℂ × ℂ => (p.1 / p.2, 1 / p.2)) U :=
    (continuous_fst.continuousOn.div continuous_snd.continuousOn hy).prodMk
      (continuous_const.continuousOn.div continuous_snd.continuousOn hy)
  have hF : IsOpen appellF4Domain :=
    isOpen_lt ((Real.continuous_sqrt.comp continuous_fst.norm).add
      (Real.continuous_sqrt.comp continuous_snd.norm)) continuous_const
  change IsOpen ((fun p : ℂ × ℂ => (p.1 / p.2, 1 / p.2)) ⁻¹' appellF4Domain ∩ U)
  simpa only [inter_comm] using hT.isOpen_inter_preimage hU hF

/-- The regularized continuation term at infinity attached to one upper parameter. -/
private def infinityRegularizedTerm (a b c d : ℂ) (p : ℂ × ℂ) : ℂ :=
  Gamma d * Gamma c * (Gamma (d - a))⁻¹ * (Gamma b)⁻¹ * (-p.2) ^ (-a) *
    regularizedAppellF4 a (a - d + 1) c (a - b + 1) (p.1 / p.2) (1 / p.2)

/-- Antisymmetric difference of the two regularized continuation terms. -/
private def infinityNumerator (b c d : ℂ) (q : (ℂ × ℂ) × ℂ) : ℂ :=
  infinityRegularizedTerm q.2 b c d q.1 - infinityRegularizedTerm b q.2 c d q.1

/-- The regularized continuation term is analytic on the chosen infinity branch. -/
private theorem analyticAt_infinityRegularizedTerm {f g : (ℂ × ℂ) × ℂ → ℂ}
    {q : (ℂ × ℂ) × ℂ} (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q)
    (c d : ℂ) (hq : q.1 ∈ appellInfinityDomain) :
    AnalyticAt ℂ (fun w => infinityRegularizedTerm (f w) (g w) c d w.1) q := by
  have hs : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.2) q :=
    analyticAt_snd.comp analyticAt_fst
  have hy : q.1.2 ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hq.2)
  have hX : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.1 / w.1.2) q :=
    (analyticAt_fst.comp analyticAt_fst).div hs hy
  have hY : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => 1 / w.1.2) q :=
    analyticAt_const.div hs hy
  have hA := (analyticAt_regularizedAppellF4 (a := f q) (b := f q - d + 1)
    (c := c) (d := f q - g q + 1) hq.1).comp_of_eq
      ((hf.prod ((hf.sub analyticAt_const).add analyticAt_const |>.prod
        (analyticAt_const.prod ((hf.sub hg).add analyticAt_const)))).prod (hX.prod hY)) rfl
  have hB := ((differentiable_one_div_Gamma.analyticAt (d - f q)).comp_of_eq
      (analyticAt_const.sub hf) rfl)
  have hC := (differentiable_one_div_Gamma.analyticAt (g q)).comp_of_eq hg rfl
  have hlog := (analyticAt_clog hq.2).comp_of_eq hs.neg rfl
  have hpow : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => (-w.1.2) ^ (-f w)) q := by
    apply ((hlog.mul hf.neg).cexp).congr
    have hU := (isOpen_appellInfinityDomain.preimage
      (continuous_fst : Continuous (Prod.fst : (ℂ × ℂ) × ℂ → ℂ × ℂ))).mem_nhds hq
    filter_upwards [hU] with w hw
    exact (cpow_def_of_ne_zero (slitPlane_ne_zero hw.2) (-f w)).symm
  exact ((((analyticAt_const.mul hB).mul hC).mul hpow).mul hA)

/-- The difference of regularized terms is analytic throughout the infinity domain. -/
private theorem analyticOnNhd_infinityNumerator (b c d : ℂ) :
    AnalyticOnNhd ℂ (infinityNumerator b c d) (appellInfinityDomain ×ˢ univ) := by
  intro q hq
  exact (analyticAt_infinityRegularizedTerm analyticAt_snd analyticAt_const c d hq.1).sub
    (analyticAt_infinityRegularizedTerm analyticAt_const analyticAt_snd c d hq.1)

/-- Off resonance the infinity expression equals the numerator times π divided by the sine factor.
-/
private theorem infinityExpression_eq_sin_mul_numerator (a b c d : ℂ) (p : ℂ × ℂ)
    (hc : AppellRegular c) (hab : ∀ k : ℤ, a - b ≠ k) :
    appellF4InfinityExpression a b c d p =
      (π / sin (π * (b - a))) * infinityNumerator b c d (p,a) := by
  have hab' (k : ℤ) : b - a ≠ k := by
    intro h
    apply hab (-k)
    push_cast
    linear_combination -h
  have h₁ : AppellRegular (a - b + 1) :=
    ne_neg_natCast_of_ne_intCast (add_one_ne_intCast_of_ne_intCast hab)
  have h₂ : AppellRegular (b - a + 1) :=
    ne_neg_natCast_of_ne_intCast (add_one_ne_intCast_of_ne_intCast hab')
  have hR₁ : Gamma (b - a) * Gamma (a - b + 1) = π / sin (π * (b - a)) := by
    rw [show a - b + 1 = 1 - (b - a) by ring, Gamma_mul_Gamma_one_sub]
  have hR₂ : Gamma (a - b) * Gamma (b - a + 1) = -(π / sin (π * (b - a))) := by
    rw [show b - a + 1 = 1 - (a - b) by ring, Gamma_mul_Gamma_one_sub,
      show (π : ℂ) * (a - b) = -(π * (b - a)) by ring, sin_neg, div_neg]
  unfold appellF4InfinityExpression
  rw [appellF4_eq_mul_regularizedAppellF4 hc h₁, appellF4_eq_mul_regularizedAppellF4 hc h₂]
  calc
    _ = (Gamma (b - a) * Gamma (a - b + 1)) * infinityRegularizedTerm a b c d p +
        (Gamma (a - b) * Gamma (b - a + 1)) * infinityRegularizedTerm b a c d p := by
      simp only [infinityRegularizedTerm, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [hR₁, hR₂]; dsimp [infinityNumerator]; ring

/-- An integral parameter shift relates the regularized infinity terms. -/
private theorem infinityRegularizedTerm_add_nat (b c d : ℂ) (p : ℂ × ℂ) (N : ℕ)
    (hy : -p.2 ≠ 0) :
    infinityRegularizedTerm (b + N) b c d p = infinityRegularizedTerm b (b + N) c d p := by
  have h₁ : b + (N : ℂ) - b + 1 = 1 + N := by ring
  have h₂ : b - (b + (N : ℂ)) + 1 = 1 - N := by ring
  have h₃ : b - d + 1 + (N : ℂ) = b + N - d + 1 := by ring
  have h₄ : 1 - (d - (b + (N : ℂ))) - N = b - d + 1 := by ring
  have h₅ : d - (b + (N : ℂ)) + N = d - b := by ring
  have hpow : (-p.2) ^ (-(b + (N : ℂ))) = (-p.2) ^ (-b) * (-1) ^ N * (1 / p.2) ^ N := by
    rw [neg_add, cpow_add _ _ hy, cpow_neg (-p.2) (N : ℂ), cpow_natCast, ← inv_pow, inv_neg]
    rw [show -(p.2⁻¹) = (-1 : ℂ) * p.2⁻¹ by ring, mul_pow, one_div]
    ring
  have hb := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat b N
  have hd := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat (d - (b + (N : ℂ))) N
  rw [h₅] at hd
  have hP := pochhammer_reflect (d - (b + (N : ℂ))) N
  rw [h₄] at hP
  simp only [infinityRegularizedTerm, h₁, h₂, regularizedAppellF4_one_sub_nat, h₃, hpow, hP]
  calc
    _ = Gamma d * Gamma c * (pochhammer (d - (b + (N : ℂ))) N * (Gamma (d - b))⁻¹) *
        (pochhammer b N * (Gamma (b + N))⁻¹) * (-p.2) ^ (-b) * (-1) ^ N * (1 / p.2) ^ N *
        regularizedAppellF4 (b + N) (b + N - d + 1) c (1 + N) (p.1 / p.2) (1 / p.2) := by
      rw [hd, hb]
      ring
    _ = _ := by ring

/-- At integral upper-parameter differences the two terms cancel. -/
private theorem infinityNumerator_eq_zero_of_sub_eq_int (a b c d : ℂ) (p : ℂ × ℂ)
    (hy : -p.2 ≠ 0) {k : ℤ} (hab : a - b = k) : infinityNumerator b c d (p,a) = 0 := by
  cases k with
  | ofNat N =>
    have he : a = b + (N : ℂ) := by simpa [add_comm] using sub_eq_iff_eq_add.mp hab
    subst a
    exact sub_eq_zero.mpr (infinityRegularizedTerm_add_nat b c d p N hy)
  | negSucc N =>
    have he : b = a + ((N + 1 : ℕ) : ℂ) := by
      rw [Int.cast_negSucc] at hab
      push_cast at hab ⊢
      linear_combination -hab
    subst b
    exact sub_eq_zero.mpr (infinityRegularizedTerm_add_nat a c d p (N + 1) hy).symm

/-- A punctured neighborhood avoids all integral parameter differences. -/
private theorem eventually_sub_ne_intCast (a b : ℂ) : ∀ᶠ u in 𝓝[≠] a, ∀ k : ℤ, u - b ≠ k := by
  have hcont : ContinuousAt (fun u : ℂ => u - b) a := by fun_prop
  have hT : Tendsto (fun u : ℂ => u - b) (𝓝[≠] a) (𝓝[≠] (a - b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u : ℂ => u - b)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact fun he => hu (sub_left_inj.mp he))
  exact (hT.eventually (eventually_mem_integerComplement_nhdsNE (a - b))).mono
    (fun u hu => forall_of_mem_integerComplement hu)

/-- Cancellation at resonance gives an analytic extension of the infinity formula. -/
private theorem exists_analytic_infinityExtension (a b c d : ℂ) (hc : AppellRegular c) :
    ∃ G : ℂ → (ℂ × ℂ) → ℂ,
      (∀ p ∈ appellInfinityDomain, AnalyticAt ℂ (fun q : ℂ × (ℂ × ℂ) => G q.1 q.2) (a,p)) ∧
      ∀ᶠ u in 𝓝[≠] a, ∀ p ∈ appellInfinityDomain,
        appellF4InfinityExpression u b c d p = G u p := by
  let s (u : ℂ) := sin (π * (b - u))
  have hs (u : ℂ) : AnalyticAt ℂ s u := by dsimp [s]; fun_prop
  have hN := analyticOnNhd_infinityNumerator b c d
  by_cases hsa : s a = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsa
    have hab : a - b = (-k : ℤ) := by
      push_cast
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
      change (π : ℂ) * (a - b) = π * (-k)
      linear_combination -hk
    let G (u : ℂ) (p : ℂ × ℂ) := π * dslope (fun v => infinityNumerator b c d (p,v)) a u /
      dslope s a u
    have hD : HasDerivAt s (cos (π * (b - a)) * (-(π : ℂ))) a := by
      have hlin : HasDerivAt (fun u : ℂ => π * (b - u)) (-(π : ℂ)) a := by
        simpa only [mul_neg_one, id_eq] using ((hasDerivAt_id a).const_sub b).const_mul (π : ℂ)
      exact (hasDerivAt_sin _).comp a hlin
    have hC : cos (π * (b - a)) ≠ 0 := by
      intro hzero
      have h := sin_sq_add_cos_sq (π * (b - a))
      change sin (π * (b - a)) = 0 at hsa
      rw [hsa, hzero] at h
      norm_num at h
    have hD₀ : dslope s a a ≠ 0 := by
      rw [dslope_same, hD.deriv]
      exact mul_ne_zero hC (neg_ne_zero.mpr (ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hDiv := analyticOnNhd_dslope_snd_of_isOpen isOpen_appellInfinityDomain hN a
    refine ⟨G, ?_, ?_⟩
    · intro p hp
      have hSwap : AnalyticAt ℂ (fun q : ℂ × (ℂ × ℂ) => (q.2,q.1)) (a,p) :=
        analyticAt_snd.prod analyticAt_fst
      have hFst : AnalyticAt ℂ (Prod.fst : ℂ × (ℂ × ℂ) → ℂ) (a,p) := analyticAt_fst
      have hNum := (hDiv (p,a) ⟨hp, mem_univ _⟩).comp_of_eq hSwap rfl
      exact (analyticAt_const.mul hNum).div (((hs a).dslope a).comp hFst) hD₀
    · filter_upwards [eventually_sub_ne_intCast a b, self_mem_nhdsWithin] with u hu hua p hp
      have hNu := infinityNumerator_eq_zero_of_sub_eq_int a b c d p (slitPlane_ne_zero hp.2) hab
      rw [infinityExpression_eq_sin_mul_numerator u b c d p hc hu]
      simp only [G, dslope_of_ne _ hua, slope_def_module, hNu, hsa, sub_zero, smul_eq_mul]
      rw [show (π : ℂ) * ((u - a)⁻¹ * infinityNumerator b c d (p,u)) =
        (u - a)⁻¹ * (π * infinityNumerator b c d (p,u)) by ring,
        mul_div_mul_left _ _ (inv_ne_zero (sub_ne_zero.mpr hua))]
      unfold s
      ring
  · let G (u : ℂ) (p : ℂ × ℂ) := (π / s u) * infinityNumerator b c d (p,u)
    refine ⟨G, ?_, ?_⟩
    · intro p hp
      have hSwap : AnalyticAt ℂ (fun q : ℂ × (ℂ × ℂ) => (q.2,q.1)) (a,p) :=
        analyticAt_snd.prod analyticAt_fst
      have hSa : AnalyticAt ℂ s a := hs a
      have hFst : AnalyticAt ℂ (Prod.fst : ℂ × (ℂ × ℂ) → ℂ) (a,p) := analyticAt_fst
      have hSn : AnalyticAt ℂ (s ∘ (Prod.fst : ℂ × (ℂ × ℂ) → ℂ)) (a,p) :=
        hSa.comp_of_eq hFst rfl
      exact (analyticAt_const.div hSn hsa).mul
        ((hN (p,a) ⟨hp, mem_univ _⟩).comp_of_eq hSwap rfl)
    · filter_upwards [eventually_sub_ne_intCast a b] with u hu p _
      exact infinityExpression_eq_sin_mul_numerator u b c d p hc hu

/-- Analytic extension yields locally uniform convergence in the remaining arguments. -/
private theorem tendstoLocallyUniformlyOn_of_extension {a : ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {F G : ℂ → (ℂ × ℂ) → ℂ}
    (hG : ∀ p ∈ U, ContinuousAt (fun q : ℂ × (ℂ × ℂ) => G q.1 q.2) (a,p))
    (hEq : ∀ᶠ u in 𝓝[≠] a, ∀ p ∈ U, F u p = G u p) :
    TendstoLocallyUniformlyOn F (fun p => limUnder (𝓝[≠] a) (fun u => F u p)) (𝓝[≠] a) U := by
  have hlim (p : ℂ × ℂ) (hp : p ∈ U) : limUnder (𝓝[≠] a) (fun u => F u p) = G a p := by
    have hcont := (hG p hp).comp (f := fun u : ℂ => (u,p)) (by fun_prop)
    have ht : Tendsto (fun u => G u p) (𝓝[≠] a) (𝓝 (G a p)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht.congr' (hEq.mono fun u hu => (hu p hp).symm)).limUnder_eq
  rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro p hp
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  let l := (𝓝[≠] a) ×ˢ 𝓝 p
  have hsnd : Tendsto (Prod.snd : ℂ × (ℂ × ℂ) → ℂ × ℂ) l (𝓝 p) := tendsto_snd
  have hfst : Tendsto (Prod.fst : ℂ × (ℂ × ℂ) → ℂ) l (𝓝[≠] a) := tendsto_fst
  have h₁ : Tendsto (fun q : ℂ × (ℂ × ℂ) => G q.1 q.2) l (𝓝 (G a p)) := by
    apply (hG p hp).tendsto.mono_left
    rw [nhds_prod_eq]
    exact Filter.prod_mono_left _ nhdsWithin_le_nhds
  have hcont := (hG p hp).comp (f := fun v : ℂ × ℂ => (a,v)) (by fun_prop)
  have h₂ := hcont.tendsto.comp hsnd
  have ht := h₂.dist h₁
  simp only [Function.comp_apply, dist_self] at ht
  refine ht.congr' ?_
  filter_upwards [hsnd.eventually (hU.mem_nhds hp), hfst.eventually hEq] with q hq he
  simp only [hlim q.2 hq, he q.2 hq]

/-- The combined connection terms have a locally uniform upper-parameter limit.
This is stronger than DLMF, which assumes regularity of both lower parameters.
Only the first is needed because the second Gamma prefactor is fixed. -/
@[dlmf 16.16.E10 "stronger than DLMF: regularity only for the first lower parameter"]
theorem appellF4_infinity_parameter_limit' (a b c c' : ℂ)
    (hc : AppellRegular c) :
    TendstoLocallyUniformlyOn (fun a' p => appellF4InfinityExpression a' b c c' p)
      (appellF4InfinityBranch a b c c') (𝓝[≠] a) appellInfinityDomain := by
  -- The regularity of `c'` is part of the connection formula. Its Gamma prefactor is fixed here.
  obtain ⟨G, hG, hEq⟩ := exists_analytic_infinityExtension a b c c' hc
  exact tendstoLocallyUniformlyOn_of_extension isOpen_appellInfinityDomain
    (fun p hp => (hG p hp).continuousAt) hEq

/-- The combined connection terms have an actual locally uniform upper-parameter limit. -/
@[dlmf 16.16.E10]
theorem appellF4_infinity_parameter_limit (a b c c' : ℂ)
    (hc : AppellRegular c) (_hc' : AppellRegular c') :
    TendstoLocallyUniformlyOn (fun a' p => appellF4InfinityExpression a' b c c' p)
      (appellF4InfinityBranch a b c c') (𝓝[≠] a) appellInfinityDomain := by
  exact appellF4_infinity_parameter_limit' a b c c' hc

/-- Inversion preserves the complex slit plane. -/
private theorem inv_mem_slitPlane_local {u : ℂ} (hu : u ∈ slitPlane) : u⁻¹ ∈ slitPlane := by
  have hn := normSq_pos.mpr (slitPlane_ne_zero hu)
  rcases mem_slitPlane_iff.mp hu with hre | him
  · exact mem_slitPlane_iff.mpr (Or.inl (by rw [inv_re]; exact div_pos hre hn))
  · refine mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [inv_im]
    exact div_ne_zero (neg_ne_zero.mpr him) hn.ne'

/-- A common reference point lies in the infinity domain. -/
private theorem mem_appellInfinityDomain_anchor : ((0,-2) : ℂ × ℂ) ∈ appellInfinityDomain := by
  refine ⟨?_, ?_⟩
  · change Real.sqrt ‖(0 : ℂ) / (-2)‖ + Real.sqrt ‖(1 : ℂ) / (-2)‖ < 1
    rw [zero_div, norm_zero, Real.sqrt_zero, zero_add]
    have hn : ‖(1 : ℂ) / (-2)‖ = 1 / 2 := by rw [norm_div]; norm_num
    rw [hn]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_nonneg (1/2 : ℝ)]
  · exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))

set_option maxHeartbeats 600000 in
/-- The infinity domain is path connected. -/
private theorem isPathConnected_appellInfinityDomain : IsPathConnected appellInfinityDomain := by
  let D : Set ℂ := slitPlane ∩ Metric.ball 0 1
  let m (u : ℂ) : ℂ × ℂ := (0,-u⁻¹)
  have hhalf : ((1/2 : ℝ) : ℂ) ∈ D := by
    refine ⟨ofReal_mem_slitPlane.mpr (by norm_num), ?_⟩
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_real, Real.norm_eq_abs]
    norm_num
  have hD : IsPathConnected D := by
    refine ((starConvex_ofReal_slitPlane (by norm_num : (0 : ℝ) < 1/2)).inter
      ((convex_ball (0 : ℂ) 1).starConvex hhalf.2)).isPathConnected hhalf
  have hm : ContinuousOn m D := by
    have H : ContinuousOn (fun u : ℂ => u⁻¹) D :=
      continuousOn_id.inv₀ fun u hu => slitPlane_ne_zero hu.1
    exact continuousOn_const.prodMk H.neg
  have hmD : m '' D ⊆ appellInfinityDomain := by
    rintro _ ⟨u, hu, rfl⟩
    have hN : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hu.2
    refine ⟨?_, ?_⟩
    · change Real.sqrt ‖(0 : ℂ) / (-u⁻¹)‖ + Real.sqrt ‖(1 : ℂ) / (-u⁻¹)‖ < 1
      rw [zero_div, norm_zero, Real.sqrt_zero, zero_add, one_div, inv_neg, inv_inv, norm_neg]
      nlinarith only [Real.sqrt_nonneg ‖u‖, Real.sq_sqrt (norm_nonneg u), hN]
    · change -(-u⁻¹) ∈ slitPlane
      rw [neg_neg]
      exact inv_mem_slitPlane_local hu.1
  have hAnchor : ((0,-2) : ℂ × ℂ) ∈ m '' D := by
    refine ⟨((1/2 : ℝ) : ℂ), hhalf, ?_⟩
    norm_num [m]
  have hP := hD.image' hm
  refine ⟨(0,-2), mem_appellInfinityDomain_anchor, ?_⟩
  intro p hp
  have hY : ((0,p.2) : ℂ × ℂ) ∈ m '' D := by
    refine ⟨(-p.2)⁻¹, ⟨inv_mem_slitPlane_local hp.2, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_zero, inv_neg, norm_neg, ← one_div]
      exact norm_snd_lt_one_of_mem_appellF4Domain hp.1
    · simp [m]
  have hp0 : JoinedIn appellInfinityDomain (0,-2) (0,p.2) :=
    (hP.joinedIn _ hAnchor _ hY).mono hmD
  have hx : JoinedIn appellInfinityDomain (0,p.2) p := by
    let ℓ : Path (0,p.2) p :=
      { toFun := fun t => (((t : ℝ) : ℂ) * p.1, p.2)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨ℓ, fun t => ⟨?_, hp.2⟩⟩
    have ht : 0 ≤ (t : ℝ) := t.2.1
    have H : ‖((t : ℝ) : ℂ) * p.1 / p.2‖ ≤ ‖p.1 / p.2‖ := by
      rw [mul_div_assoc, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    change Real.sqrt ‖((t : ℝ) : ℂ) * p.1 / p.2‖ + Real.sqrt ‖1 / p.2‖ < 1
    exact (add_le_add_left (Real.sqrt_le_sqrt H) _).trans_lt hp.1
  exact hp0.trans hx

/-- Agreement on overlapping domains identifies an Appell branch. -/
private theorem isAppellBranchAt_of_agreement_on_two_domains (seed f g : ℂ × ℂ → ℂ)
    {p : ℂ × ℂ} (hp : p ∈ appellInfinityDomain)
    (hf : AnalyticOnNhd ℂ f appellF4PfaffDomain)
    (hg : AnalyticOnNhd ℂ g appellInfinityDomain)
    (hAgree : ∀ q ∈ appellF4PfaffDomain, q ∈ appellInfinityDomain → f q = g q)
    (hSeed : seed =ᶠ[𝓝 (0,0)] f) : IsAppellBranchAt seed p g := by
  classical
  let G (q : ℂ × ℂ) := if q ∈ appellF4PfaffDomain then f q else g q
  have heF (q : ℂ × ℂ) (hq : q ∈ appellF4PfaffDomain) : G q = f q := ite_eq_left hq
  have heG (q : ℂ × ℂ) (hq : q ∈ appellInfinityDomain) : G q = g q := by
    by_cases h : q ∈ appellF4PfaffDomain
    · exact (heF q h).trans (hAgree q h hq)
    · exact ite_eq_right h
  have hA : AnalyticOnNhd ℂ G (appellF4PfaffDomain ∪ appellInfinityDomain) := by
    intro q hq
    rcases hq with hq | hq
    · apply (hf q hq).congr
      filter_upwards [isOpen_appellF4PfaffDomain.mem_nhds hq] with u hu
      exact (heF u hu).symm
    · apply (hg q hq).congr
      filter_upwards [isOpen_appellInfinityDomain.mem_nhds hq] with u hu
      exact (heG u hu).symm
  let γ₀ : Path ((0,0) : ℂ × ℂ) (0,-2) :=
    { toFun := fun t => (0,-((2*(t : ℝ) : ℝ) : ℂ))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h₀ (t : unitInterval) : γ₀ t ∈ appellF4PfaffDomain :=
    mem_appellF4PfaffDomain_nonpos _ (mul_nonneg (by norm_num) t.2.1)
  obtain ⟨γ₁,h₁⟩ := isPathConnected_appellInfinityDomain.joinedIn _
    mem_appellInfinityDomain_anchor _ hp
  let γ := γ₀.trans γ₁
  refine ⟨γ.extend, fun _ => G, ⟨γ.continuous_extend.continuousOn, ?_, ?_⟩,
    γ.extend_zero, γ.extend_one, ?_, ?_⟩
  · intro t ht
    apply hA
    rw [γ.extend_apply ht]
    change (γ₀.trans γ₁) ⟨t, ht⟩ ∈ _
    rw [Path.trans_apply]
    split_ifs
    · exact Or.inl (h₀ _)
    · exact Or.inr (h₁ _)
  · intro t ht
    exact Eventually.of_forall fun _ => EventuallyEq.rfl
  · have hInit : ((0,0) : ℂ × ℂ) ∈ appellF4PfaffDomain := by
      simpa using mem_appellF4PfaffDomain_nonpos 0 le_rfl
    filter_upwards [isOpen_appellF4PfaffDomain.mem_nhds hInit, hSeed] with q hq hS
    exact (heF q hq).trans hS.symm
  · filter_upwards [isOpen_appellInfinityDomain.mem_nhds hp] with q hq
    exact heG q hq

/-- The nonresonant infinity expression agrees with the Pfaff chart on the overlap. -/
private theorem eq_regularizedF4PfaffChart_infinityExpression_nonresonant
    (a b c d : ℂ) (hc : AppellRegular c) (hab : ∀ k : ℤ, a-b ≠ k)
    {p : ℂ × ℂ} (hφ : p ∈ appellF4PfaffDomain) (hp : p ∈ appellInfinityDomain) :
    Gamma c * Gamma d * regularizedF4PfaffChart a b c d p =
      appellF4InfinityExpression a b c d p := by
  have hba (k : ℤ) : b-a ≠ k := fun he => hab (-k) (by push_cast; linear_combination -he)
  have hR : (p.1 / p.2, p.2⁻¹) ∈ appellF4Domain := by simpa only [one_div] using hp.1
  rw [regularizedF4PfaffChart_eq_reflection a b c d hba hφ hp.2 hR,
    infinityExpression_eq_sin_mul_numerator a b c d p hc hab]
  simp only [infinityNumerator, infinityRegularizedTerm,
    show (1 : ℂ)+a-d=a-d+1 by ring, show (1 : ℂ)+b-d=b-d+1 by ring,
    show (1 : ℂ)+a-b=a-b+1 by ring, show (1 : ℂ)+b-a=b-a+1 by ring,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- The nonresonant infinity formula is analytic on its domain. -/
private theorem analyticOnNhd_appellF4InfinityExpression_nonresonant
    (a b c d : ℂ) (hc : AppellRegular c) (hab : ∀ k : ℤ, a-b ≠ k) :
    AnalyticOnNhd ℂ (appellF4InfinityExpression a b c d) appellInfinityDomain := by
  intro p hp
  have hZ : AnalyticAt ℂ (fun q : ℂ × ℂ => (q,a)) p := analyticAt_id.prod analyticAt_const
  have hG := (analyticOnNhd_infinityNumerator b c d (p,a) ⟨hp, mem_univ _⟩).comp
    (f := fun q : ℂ × ℂ => (q,a)) hZ
  refine ((analyticAt_const (v := ((π : ℂ) / sin (π*(b-a))))).mul hG).congr ?_
  filter_upwards [isOpen_appellInfinityDomain.mem_nhds hp] with u hu
  exact (infinityExpression_eq_sin_mul_numerator a b c d u hc hab).symm

/-- The extended infinity branch is analytic also at resonance. -/
private theorem analyticOnNhd_appellF4InfinityBranch
    (a b c d : ℂ) (hc : AppellRegular c) :
    AnalyticOnNhd ℂ (appellF4InfinityBranch a b c d) appellInfinityDomain := by
  obtain ⟨G, hG, hEq⟩ := exists_analytic_infinityExtension a b c d hc
  have hValue (p : ℂ × ℂ) (hp : p ∈ appellInfinityDomain) :
      appellF4InfinityBranch a b c d p = G a p := by
    have H : ContinuousAt (fun u : ℂ => G u p) a :=
      ((hG p hp).comp (f := fun u : ℂ => (u,p)) (analyticAt_id.prod analyticAt_const)).continuousAt
    have H' := H.tendsto.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)
    exact (H'.congr' (hEq.mono fun u hu => (hu p hp).symm)).limUnder_eq
  intro p hp
  have H : AnalyticAt ℂ (G a) p :=
    (hG p hp).comp (f := fun u : ℂ × ℂ => (a,u)) (analyticAt_const.prod analyticAt_id)
  apply H.congr
  filter_upwards [isOpen_appellInfinityDomain.mem_nhds hp] with u hu
  exact (hValue u hu).symm

/-- The continued infinity branch agrees with the Pfaff chart on the overlap. -/
private theorem eq_regularizedF4PfaffChart_infinityBranch
    (a b c d : ℂ) (hc : AppellRegular c) (hd : AppellRegular d)
    {p : ℂ × ℂ} (hφ : p ∈ appellF4PfaffDomain) (hp : p ∈ appellInfinityDomain) :
    Gamma c * Gamma d * regularizedF4PfaffChart a b c d p =
      appellF4InfinityBranch a b c d p := by
  have hA := ((continuousAt_regularizedF4PfaffChart_param a b c d hφ).const_mul
    (Gamma c * Gamma d)).tendsto.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)
  have hB := (appellF4_infinity_parameter_limit a b c d hc hd).tendsto_at hp
  refine tendsto_nhds_unique_of_eventuallyEq hA hB ?_
  filter_upwards [eventually_sub_ne_intCast a b] with u hu
  exact eq_regularizedF4PfaffChart_infinityExpression_nonresonant u b c d hc hu hφ hp

/-- The limiting connection expression is a genuine continued F4 branch, at all upper parameters. -/
@[dlmf 16.16.E10]
theorem appellF4_infinity_all_parameters (a b c c' : ℂ)
    (hc : AppellRegular c) (hc' : AppellRegular c') {p : ℂ × ℂ}
    (hp : p∈appellInfinityDomain) :
    IsAppellBranchAt (fun q : ℂ × ℂ => appellF4 a b c c' q.1 q.2) p
      (appellF4InfinityBranch a b c c') := by
  exact isAppellBranchAt_of_agreement_on_two_domains _ _ _ hp
    (analyticOnNhd_const.mul (analyticOnNhd_regularizedF4PfaffChart a b c c'))
    (analyticOnNhd_appellF4InfinityBranch a b c c' hc)
    (fun _ hu hx => eq_regularizedF4PfaffChart_infinityBranch a b c c' hc hc' hu hx)
    (eventuallyEq_appellF4_Pfaff_chart a b c c' hc hc')

/-- The nonresonant reciprocal expression is obtained by analytic continuation of the
Appell double series. -/
theorem appellF4_infinity_connection_nonresonant (a b c d : ℂ)
    (hc : AppellRegular c) (hd : AppellRegular d) (hab : ∀ k : ℤ, a-b ≠ k) {p : ℂ × ℂ}
    (hp : p ∈ appellInfinityDomain) :
    IsAppellBranchAt (fun q : ℂ × ℂ => appellF4 a b c d q.1 q.2) p
      (appellF4InfinityExpression a b c d) := by
  exact isAppellBranchAt_of_agreement_on_two_domains _ _ _ hp
    (analyticOnNhd_const.mul (analyticOnNhd_regularizedF4PfaffChart a b c d))
    (analyticOnNhd_appellF4InfinityExpression_nonresonant a b c d hc hab)
    (fun _ hu hx => eq_regularizedF4PfaffChart_infinityExpression_nonresonant
      a b c d hc hab hu hx)
    (eventuallyEq_appellF4_Pfaff_chart a b c d hc hd)

end DLMF.Hypergeometric
