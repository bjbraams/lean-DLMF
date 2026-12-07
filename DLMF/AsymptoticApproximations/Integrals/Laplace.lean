/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Integrals.Basic
import DLMFMathlib.RingTheory.Binomial
import DLMFMathlib.Analysis.Asymptotics.LaplaceReversion
import DLMFMathlib.Analysis.Asymptotics.WatsonKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Laplace's method and saddle points (DLMF §§2.3(iii), 2.4(iii)–(iv))

Laplace's method for real and contour integrals, with the minimum of `p` at the left endpoint,
`p(t) - p(a) ∼ ∑ pₛ (t-a)^{s+μ}`, `q(t) ∼ ∑ qₛ (t-a)^{s+λ-1}`, and the saddle-point method.

## Main results

* `laplace_method`, `laplace_method_Ioi`: Laplace's method for `∫ₐᵇ e^{-xp(t)} q(t) dt`
  (DLMF 2.3.13–2.3.15).
* `laplaceCoeff_hasAsymptoticExpansion`: the coefficients `laplaceCoeff` are those of the
  expansion of `q/p'` in powers of `v = p(t) - p(a)` (DLMF 2.3.16, 2.3.18).
* `laplaceCoeff_zero`, `laplaceCoeff_one`, `laplaceCoeff_two`: `b₀, b₁, b₂` (DLMF 2.3.17).
* `laplace_method_contour`: Laplace's method for contour integrals (DLMF 2.4.10–2.4.13).
* `integral_path_split`: subdivision of the path (DLMF 2.4.14).
* `saddle_point`, `saddle_coeff_zero`, `saddle_coeff_two`: the saddle-point method
  (DLMF 2.4.15–2.4.16).

## Implementation notes

For contour integrals the path `𝒫` from `a` is parametrized as `t = γ(u)`, `u ∈ (0, ∞)` (finite
and infinite `b` alike), and the powers `(t - a)^ν` are `|t - a|^ν e^{iνθ(u)}` for a continuous
branch `θ(u)` of `ph(γ(u) - a)` with `θ(u) → ω`. The variable `z = r e^{iθ}` ranges over the
annular sector `θ₁ ≤ θ ≤ θ₂`, `r → ∞`, written as the filter `atTop ×ˢ 𝓟 [θ₁, θ₂]` on `(r, θ)`
with `z^ν = r^ν e^{iνθ}`, so no branch cut of `ph z` enters.
-/

public noncomputable section

open MeasureTheory Set Filter Finset Asymptotics Complex
open scoped Topology Real Nat

namespace DLMF.AsymptoticApproximations

/-! ### §2.3(iii): Laplace's method -/

/-- DLMF 2.3.16 (with 2.3.18): under hypothesis (b) of Laplace's method, `q(t)/p'(t)` has the
expansion `∑ bₛ v^{(s+λ-μ)/μ}` in powers of `v = p(t) - p(a)` as `t → a⁺` (equivalently
`v → 0⁺`), with `bₛ = laplaceCoeff (ln p₀) p q λ μ s`. -/
@[dlmf 2.3.E16, dlmf 2.3.E18]
theorem laplaceCoeff_hasAsymptoticExpansion {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}
    {a lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hp0 : 0 < pc 0)
    (hpexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu)) pc
      fun t => p t - p a)
    (hp'exp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - 1))
      (fun s => ((s : ℝ) + mu) * pc s) (deriv p))
    (hqexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1))
      qc q) :
    HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (p t - p a) ^ (((s : ℝ) + lam - mu) / mu))
      (fun s => laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s)
      (fun t => q t / Complex.ofReal (deriv p t)) := by
  have _hlam_ne_zero := hlam.ne'
  let P : PowerSeries ℝ := PowerSeries.mk pc
  let Q : PowerSeries ℂ := PowerSeries.mk qc
  let Pc : PowerSeries ℂ := PowerSeries.mk (fun n => (pc n : ℂ))
  let U : PowerSeries ℂ := PowerSeries.mk (fun j => if j = 0 then 0 else (pc j : ℂ) / pc 0)
  have hw : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t - a) := by fun_prop
    simpa only [sub_self] using (hc.tendsto a).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)
  have hwpos : ∀ᶠ t : ℝ in 𝓝[>] a, 0 < t - a := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht
  have hP0 : PowerSeries.constantCoeff P = pc 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  have hPc0 : PowerSeries.constantCoeff Pc = (pc 0 : ℂ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  have hmap : PowerSeries.map Complex.ofRealHom P = Pc := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rfl
  have hU : PowerSeries.C (pc 0 : ℂ)⁻¹ * Pc - 1 = U := by
    ext n
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst n
      simp only [ite_true, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp0.ne'), sub_self]
    · simp only [hn, ite_false, sub_zero, div_eq_mul_inv]
      ring
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp only [ite_true]
  have H := hasAsymptoticExpansion_ramified_quotient (P := P) (Q := Q)
    hw hwpos (by rwa [hP0]) hmu.ne'
    (by simpa only [P, PowerSeries.coeff_mk] using hpexp)
    (by simpa only [P, PowerSeries.coeff_mk] using hp'exp)
    (by simpa only [Q, PowerSeries.coeff_mk] using hqexp)
  rw [hP0, hmap, hPc0, hU] at H
  refine H.congr_coeff (congrFun ?_)
  funext n
  rw [PowerSeries.coeff_mul_binomialSubstitution hU0]
  simp only [Q, PowerSeries.coeff_mk, laplaceCoeff, binomSeriesCoeff, U]

/-- The Mellin transform of `e^{-t}` is `Γ`. -/
private lemma mellin_exp_neg_ofReal {s : ℝ} (hs : 0 < s) :
    mellin (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ)) (s : ℂ) = (Real.Gamma s : ℂ) := by
  rw [← Complex.Gamma_ofReal, Gamma_eq_integral (by simpa using hs), GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]

/-- The inverse of `t ↦ p(t) - p(a)` on `(a, c)`, for `p` strictly increasing on `[a, c]`,
tends to `a` from the right as its argument tends to `0` from the right. -/
private lemma tendsto_invFunOn_sub_nhdsGT {p : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hmono : StrictMonoOn p (Icc a c))
    (himg : (fun t => p t - p a) '' Ioo a c = Ioo 0 (p c - p a)) :
    Tendsto (Function.invFunOn (fun t => p t - p a) (Ioo a c)) (𝓝[>] 0) (𝓝[>] a) := by
  set g : ℝ → ℝ := fun t => p t - p a
  set V := p c - p a
  set ι := Function.invFunOn g (Ioo a c)
  have hV0 : 0 < V := sub_pos.mpr (hmono (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac)
  have hgι : ∀ v ∈ Ioo 0 V, g (ι v) = v := fun v hv =>
    Function.invFunOn_eq (by rw [← himg] at hv; exact hv)
  have hιmem : ∀ v ∈ Ioo 0 V, ι v ∈ Ioo a c := fun v hv =>
    Function.invFunOn_mem (by rw [← himg] at hv; exact hv)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hV0] with v hv
    exact ha'.trans (hιmem v hv).1
  · set a'' := min a' ((a + c) / 2)
    have ha''m : a'' ∈ Ioo a c := ⟨lt_min ha' (by linarith), (min_le_right _ _).trans_lt
      (by linarith)⟩
    have hg0 : 0 < g a'' := sub_pos.mpr
      (hmono (left_mem_Icc.mpr hac.le) (Ioo_subset_Icc_self ha''m) ha''m.1)
    filter_upwards [Ioo_mem_nhdsGT hg0] with v hv
    have hvV : v ∈ Ioo 0 V := ⟨hv.1, hv.2.trans (himg ▸ mem_image_of_mem g ha''m).2⟩
    refine lt_of_lt_of_le ?_ (min_le_left a' ((a + c) / 2))
    by_contra hle
    have := hmono.le_iff_le (Ioo_subset_Icc_self ha''m) (Ioo_subset_Icc_self (hιmem v hvV))
    have h2 : g a'' ≤ g (ι v) := sub_le_sub_right (this.mpr (not_lt.mp hle)) _
    rw [hgι v hvV] at h2
    exact absurd hv.2 (not_lt.mpr h2)
  · filter_upwards [Ioo_mem_nhdsGT hV0] with v hv
    exact (hιmem v hv).1

/-- Laplace's method on a piece `(a, c)` where `p` increases strictly: substituting
`v = p(t) - p(a)` turns the integral into a Watson integral. -/
private lemma laplace_local {p : ℝ → ℝ} {q : ℝ → ℂ} {b : ℕ → ℂ} {a c lam mu : ℝ} (hac : a < c)
    (hlam : 0 < lam) (hmu : 0 < mu) (hpc : ContinuousOn p (Icc a c))
    (hpd : ∀ t ∈ Ioo a c, HasDerivAt p (deriv p t) t) (hpos : ∀ t ∈ Ioo a c, 0 < deriv p t)
    (hqi : IntegrableOn q (Ioo a c))
    (hexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (p t - p a) ^ (((s : ℝ) + lam - mu) / mu)) b
      (fun t => q t / Complex.ofReal (deriv p t))) :
    HasAsymptoticExpansion atTop (fun (s : ℕ) (x : ℝ) => x ^ (-(((s : ℝ) + lam) / mu)))
      (fun s => (Real.Gamma (((s : ℝ) + lam) / mu) : ℂ) * b s)
      (fun x => ∫ t in Ioo a c, Real.exp (-x * (p t - p a)) • q t) := by
  set g : ℝ → ℝ := fun t => p t - p a with hg
  set V := p c - p a with hV
  have hmono : StrictMonoOn p (Icc a c) :=
    strictMonoOn_of_deriv_pos (convex_Icc a c) hpc (by rwa [interior_Icc])
  have hV0 : 0 < V := sub_pos.mpr (hmono (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac)
  have himg : g '' Ioo a c = Ioo 0 V := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨sub_pos.mpr (hmono (left_mem_Icc.mpr hac.le) (Ioo_subset_Icc_self ht) ht.1),
        sub_lt_sub_right (hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hac.le) ht.2) _⟩
    · have := intermediate_value_Ioo hac.le (f := g) (hpc.sub continuousOn_const)
      simpa [hg, hV] using this
  have hinj : InjOn g (Ioo a c) := fun t ht s hs h =>
    hmono.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) (sub_left_injective h)
  have hder : ∀ t ∈ Ioo a c, HasDerivWithinAt g (deriv p t) (Ioo a c) t :=
    fun t ht => ((hpd t ht).sub_const _).hasDerivWithinAt
  set ι := Function.invFunOn g (Ioo a c)
  have hιg : ∀ t ∈ Ioo a c, ι (g t) = t := fun t ht => hinj.leftInvOn_invFunOn ht
  have hgι : ∀ v ∈ Ioo 0 V, g (ι v) = v := fun v hv =>
    Function.invFunOn_eq (by rw [← himg] at hv; exact hv)
  set F : ℝ → ℂ := fun v => q (ι v) / Complex.ofReal (deriv p (ι v)) with hF
  have hFg : ∀ t ∈ Ioo a c, |deriv p t| • F (g t) = q t := by
    intro t ht
    rw [hF]
    dsimp only
    rw [hιg t ht, abs_of_pos (hpos t ht), Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr (hpos t ht).ne']
  have hFi : IntegrableOn F (Ioo 0 V) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact hqi.congr_fun (fun t ht => (hFg t ht).symm) measurableSet_Ioo
  set G := (Ioo 0 V).indicator F with hG
  have hιt : Tendsto ι (𝓝[>] 0) (𝓝[>] a) := tendsto_invFunOn_sub_nhdsGT hac hmono himg
  have hexpo : ∀ n : ℕ, ((n : ℝ) + lam - mu) / mu = ((n : ℝ) + lam) / mu - 1 := fun n => by
    field_simp
  have he : ∀ n : ℕ, 0 < ((n : ℝ) + lam) / mu := fun n => by positivity
  have hGexp : ∀ N : ℕ, (fun t => G t - ∑ n ∈ Finset.range N,
      ((t ^ (((n : ℝ) + lam) / mu - 1) : ℝ) : ℂ) * b n) =O[𝓝[>] 0]
      (fun t => t ^ (((N : ℝ) + lam) / mu - 1)) := by
    intro N
    refine ((hexp.comp_tendsto hιt) N).congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hV0] with v hv
      have hv' : p (ι v) - p a = v := hgι v hv
      simp only [Function.comp_apply, hv', hexpo, hG, indicator_of_mem hv, Complex.real_smul,
        hF]
    · filter_upwards [Ioo_mem_nhdsGT hV0] with v hv
      have hv' : p (ι v) - p a = v := hgι v hv
      simp only [hv', hexpo]
  have hGi : LocallyIntegrableOn G (Ioi 0) :=
    ((hFi.integrable_indicator measurableSet_Ioo).locallyIntegrable).locallyIntegrableOn _
  have hGb : G =O[atTop] (fun t => Real.exp (1 * t ^ (1 : ℝ))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop V] with t ht
    rw [hG, indicator_of_notMem (fun h : t ∈ Ioo 0 V => absurd h.2 (not_lt.mpr ht.le))]
  set f : ℝ → ℂ := fun u => ((Real.exp (-u) : ℝ) : ℂ) with hf
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have hfb : ∀ t, 0 ≤ t → ‖f t‖ ≤ 1 * Real.exp (-1 * t ^ (1 : ℝ)) := by
    intro t _
    rw [hf, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    simp
  have hW := hasAsymptoticExpansion_integral_kernel_mul_rpow_seq (d := b) he zero_le_one
    one_pos one_pos one_pos hfm hfb hGi hGb hGexp
  refine (hW.congr_coeff fun n => by rw [hf, mellin_exp_neg_ofReal (he n)]).congr'
    (Eventually.of_forall fun x => ?_)
  have hind : (fun t => f (x * t) * G t) = (Ioo 0 V).indicator (fun t => f (x * t) * F t) := by
    funext t
    by_cases ht : t ∈ Ioo 0 V <;> simp [hG, ht]
  simp only [hind]
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [← mul_smul_comm, hFg t ht, Complex.real_smul, hf, hg]
  push_cast
  ring_nf

/-- Under the differentiated phase expansion of Laplace's method, `p' > 0` on some `(a, a+ε)`. -/
private lemma exists_deriv_pos_of_expansion {p : ℝ → ℝ} {pc : ℕ → ℝ} {a mu : ℝ} (hmu : 0 < mu)
    (hp0 : 0 < pc 0)
    (hp'exp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - 1))
      (fun s => ((s : ℝ) + mu) * pc s) (deriv p)) :
    ∃ ε > 0, ∀ t ∈ Ioo a (a + ε), 0 < deriv p t := by
  have h1 := hp'exp 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_one, smul_eq_mul,
    add_sub_cancel_left] at h1
  have ht0 : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t - a) := by fun_prop
    simpa only [sub_self] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  have hlo : (fun t : ℝ => (t - a) ^ mu) =o[𝓝[>] a] (fun t => (t - a) ^ (mu - 1)) := by
    refine (((isLittleO_one_iff ℝ).mpr ht0).mul_isBigO
      (isBigO_refl (fun t : ℝ => (t - a) ^ (mu - 1)) _)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.rpow_sub_one (sub_pos.mpr ht).ne']
      field_simp [(sub_pos.mpr ht).ne']
    · exact Eventually.of_forall fun t => one_mul _
  have hc : 0 < mu * pc 0 / 2 := by positivity
  have h2 := (h1.trans_isLittleO hlo).def hc
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h2.and self_mem_nhdsWithin)
  refine ⟨u - a, sub_pos.mpr hu, fun t ht => ?_⟩
  obtain ⟨hb, hta⟩ := hsub (by simpa using ht)
  have hpos : 0 < (t - a) ^ (mu - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hta) _
  rw [Real.norm_of_nonneg hpos.le] at hb
  have := (abs_le.mp ((Real.norm_eq_abs _) ▸ hb)).1
  nlinarith

/-- Under the phase expansion of Laplace's method, `p` is right-continuous at `a`. -/
private lemma tendsto_of_phase_expansion {p : ℝ → ℝ} {pc : ℕ → ℝ} {a mu : ℝ} (hmu : 0 < mu)
    (hpexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu)) pc
      fun t => p t - p a) :
    Tendsto p (𝓝[>] a) (𝓝 (p a)) := by
  have h0 := hpexp 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_add] at h0
  have ht0 : Tendsto (fun t : ℝ => (t - a) ^ mu) (𝓝[>] a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t - a) := by fun_prop
    have h1 : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝 0) := by
      simpa only [sub_self] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    have := ((Real.continuousAt_rpow_const 0 mu (Or.inr hmu.le)).tendsto).comp h1
    simpa only [Function.comp_def, sub_self, Real.zero_rpow hmu.ne'] using this
  have := (h0.trans_tendsto ht0).add_const (p a)
  simpa only [sub_add_cancel, zero_add] using this

/-- A Laplace integral over a set on which `p ≥ p(a) + η` is `O(e^{-x p(a)} x^{-c})` for every
`c`: it decays like `e^{-x(p(a)+η)}`. -/
private lemma isBigO_laplace_tail {p : ℝ → ℝ} {q : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    {a η x₀ : ℝ} (hη : 0 < η) (hpS : ∀ t ∈ S, p a + η ≤ p t)
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S) (c : ℝ) :
    (fun x => ∫ t in S, Real.exp (-x * p t) • q t) =O[atTop]
      fun x => Real.exp (-x * p a) * x ^ c := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ t in S, ‖Real.exp (-x₀ * p t) • q t‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ᶠ x in atTop, ‖∫ t in S, Real.exp (-x * p t) • q t‖ ≤
      C * Real.exp (x₀ * (p a + η)) * (Real.exp (-x * p a) * Real.exp (-η * x)) := by
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hle : ∀ᵐ t ∂(volume.restrict S), ‖Real.exp (-x * p t) • q t‖ ≤
        Real.exp (-(x - x₀) * (p a + η)) * ‖Real.exp (-x₀ * p t) • q t‖ := by
      refine ae_restrict_of_forall_mem hS fun t ht => ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith [hpS t ht]
    calc ‖∫ t in S, Real.exp (-x * p t) • q t‖
        ≤ ∫ t in S, Real.exp (-(x - x₀) * (p a + η)) * ‖Real.exp (-x₀ * p t) • q t‖ :=
          norm_integral_le_of_norm_le (hint.norm.const_mul _) hle
      _ = C * Real.exp (x₀ * (p a + η)) * (Real.exp (-x * p a) * Real.exp (-η * x)) := by
          rw [integral_const_mul, ← hC, show -(x - x₀) * (p a + η) =
            x₀ * (p a + η) + (-x * p a + -η * x) by ring, Real.exp_add, Real.exp_add]
          ring
  refine (IsBigO.of_bound (g := fun x =>
    C * Real.exp (x₀ * (p a + η)) * (Real.exp (-x * p a) * Real.exp (-η * x))) 1
    (hbound.mono fun x hx => ?_)).trans ?_
  · rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact hx
  refine (isBigO_const_mul_self _ _ _).trans ?_
  exact (isBigO_refl _ _).mul (isLittleO_exp_neg_mul_rpow_atTop hη c).isBigO

-- stronger than DLMF: the continuity of `p'` and `q` near `a` is not needed.
/-- DLMF 2.3.13–2.3.15 (**Laplace's method**): let `a < b`, and assume
(a) `p` is differentiable on `(a, a + δ)`, and the minimum of `p` on `[a, b)` is approached only
at `a` (for each `ε > 0`, `p ≥ p(a) + η` on `[a + ε, b)` for some `η > 0`);
(b) as `t → a⁺`, `p(t) ∼ p(a) + ∑ pₛ (t-a)^{s+μ}` with the differentiated expansion for `p'`,
and `q(t) ∼ ∑ qₛ (t-a)^{s+λ-1}` (2.3.14), with `λ, μ, p₀ > 0`;
(c) the integral 2.3.13 converges absolutely for every `x ≥ x₀`.
Then `∫ₐᵇ e^{-xp(t)} q(t) dt ∼ e^{-xp(a)} ∑ Γ((s+λ)/μ) bₛ x^{-(s+λ)/μ}` as `x → +∞` (2.3.15),
with `bₛ = laplaceCoeff (ln p₀) p q λ μ s` (2.3.16–2.3.18). Stronger than DLMF, which assumes
that `p'` and `q` are continuous on `(a, a + δ)`. -/
@[dlmf 2.3.E13, dlmf 2.3.E14, dlmf 2.3.E15, dlmf 2.3.iii]
theorem laplace_method' {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ} {a b δ lam mu x₀ : ℝ}
    (hab : a < b) (hδ : 0 < δ) (hlam : 0 < lam) (hmu : 0 < mu) (hp0 : 0 < pc 0)
    (hpd : ∀ t ∈ Ioo a (a + δ), DifferentiableAt ℝ p t)
    (hmin : ∀ ε > 0, ∃ η > 0, ∀ t ∈ Ico (a + ε) b, p a + η ≤ p t)
    (hpexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu)) pc
      fun t => p t - p a)
    (hp'exp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - 1))
      (fun s => ((s : ℝ) + mu) * pc s) (deriv p))
    (hqexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1)) qc q)
    (hint : ∀ x, x₀ ≤ x →
      IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ioo a b)) :
    HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Real.exp (-x * p a) * x ^ (-(((s : ℝ) + lam) / mu)))
      (fun s => (Real.Gamma (((s : ℝ) + lam) / mu) : ℂ) *
        laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s)
      (fun x => ∫ t in Ioo a b, Real.exp (-x * p t) • q t) := by
  obtain ⟨ε₀, hε₀, hpos⟩ := exists_deriv_pos_of_expansion hmu hp0 hp'exp
  set c := a + min (min ε₀ δ) (b - a) / 2 with hc
  have hm : 0 < min (min ε₀ δ) (b - a) := lt_min (lt_min hε₀ hδ) (sub_pos.mpr hab)
  have hac : a < c := by rw [hc]; linarith
  have hcb : c < b := by
    have := min_le_right (min ε₀ δ) (b - a); rw [hc]; linarith
  have hcδ : c < a + δ := by
    have := (min_le_left (min ε₀ δ) (b - a)).trans (min_le_right ε₀ δ); rw [hc]; linarith
  have hcε : c < a + ε₀ := by
    have := (min_le_left (min ε₀ δ) (b - a)).trans (min_le_left ε₀ δ); rw [hc]; linarith
  have hsub : ∀ t ∈ Ioo a c, t ∈ Ioo a (a + δ) := fun t ht => ⟨ht.1, ht.2.trans hcδ⟩
  have hpcont : ContinuousOn p (Icc a c) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · exact (continuousWithinAt_Ioi_iff_Ici.mp (tendsto_of_phase_expansion hmu hpexp)).mono
        Icc_subset_Ici_self
    · exact (hpd t ⟨hta, ht.2.trans_lt hcδ⟩).continuousAt.continuousWithinAt
  have hqi : IntegrableOn q (Ioo a c) := by
    have h1 : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Icc a c) :=
      (integrableOn_Icc_iff_integrableOn_Ioo).mpr
        ((hint x₀ le_rfl).mono_set (Ioo_subset_Ioo_right hcb.le))
    have h2 := h1.continuousOn_smul (f := fun t => Real.exp (x₀ * p t))
      (Real.continuous_exp.comp_continuousOn (hpcont.const_smul x₀)) isCompact_Icc
    refine (h2.mono_set Ioo_subset_Icc_self).congr_fun (fun t _ => ?_) measurableSet_Ioo
    dsimp only
    rw [smul_smul, ← Real.exp_add, show x₀ * p t + -x₀ * p t = 0 by ring, Real.exp_zero, one_smul]
  have hL := laplace_local hac hlam hmu hpcont
    (fun t ht => (hpd t (hsub t ht)).hasDerivAt) (fun t ht => hpos t ⟨ht.1, ht.2.trans hcε⟩)
    hqi (laplaceCoeff_hasAsymptoticExpansion hlam hmu hp0 hpexp hp'exp hqexp)
  have H1 := hL.smul_left (fun x => Real.exp (-x * p a))
  obtain ⟨η, hη, hpη⟩ := hmin (c - a) (sub_pos.mpr hac)
  have H2 : HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Real.exp (-x * p a) * x ^ (-(((s : ℝ) + lam) / mu))) 0
      (fun x => ∫ t in Ico c b, Real.exp (-x * p t) • q t) :=
    hasAsymptoticExpansion_zero_iff.mpr fun N => isBigO_laplace_tail measurableSet_Ico hη
      (fun t ht => hpη t (by rwa [add_sub_cancel]))
      ((hint x₀ le_rfl).mono_set (Ico_subset_Ioo_left hac)) _
  refine ((H1.add H2).congr_coeff fun s => by simp).congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hdis : Disjoint (Ioo a c) (Ico c b) :=
    Set.disjoint_left.mpr fun t ht ht' => lt_irrefl _ (ht.2.trans_le ht'.1)
  rw [Pi.add_apply, ← Ioo_union_Ico_eq_Ioo hac hcb.le, setIntegral_union hdis
    measurableSet_Ico ((hint x hx).mono_set (Ioo_subset_Ioo_right hcb.le))
    ((hint x hx).mono_set (Ico_subset_Ioo_left hac)), ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [smul_smul, ← Real.exp_add]
  ring_nf

/-- DLMF 2.3.13–2.3.15 (**Laplace's method**): let `a < b`, and assume
(a) `p` is differentiable with continuous `p'` and `q` is continuous on `(a, a + δ)`, and the
minimum of `p` on `[a, b)` is approached only at `a` (for each `ε > 0`, `p ≥ p(a) + η` on
`[a + ε, b)` for some `η > 0`);
(b) as `t → a⁺`, `p(t) ∼ p(a) + ∑ pₛ (t-a)^{s+μ}` with the differentiated expansion for `p'`,
and `q(t) ∼ ∑ qₛ (t-a)^{s+λ-1}` (2.3.14), with `λ, μ, p₀ > 0`;
(c) the integral 2.3.13 converges absolutely for every `x ≥ x₀`.
Then `∫ₐᵇ e^{-xp(t)} q(t) dt ∼ e^{-xp(a)} ∑ Γ((s+λ)/μ) bₛ x^{-(s+λ)/μ}` as `x → +∞` (2.3.15),
with `bₛ = laplaceCoeff (ln p₀) p q λ μ s` (2.3.16–2.3.18). -/
@[dlmf 2.3.E13, dlmf 2.3.E14, dlmf 2.3.E15, dlmf 2.3.iii]
theorem laplace_method {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ} {a b δ lam mu x₀ : ℝ}
    (hab : a < b) (hδ : 0 < δ) (hlam : 0 < lam) (hmu : 0 < mu) (hp0 : 0 < pc 0)
    (hpd : ∀ t ∈ Ioo a (a + δ), DifferentiableAt ℝ p t)
    (_hpc : ContinuousOn (deriv p) (Ioo a (a + δ))) (_hqc : ContinuousOn q (Ioo a (a + δ)))
    (hmin : ∀ ε > 0, ∃ η > 0, ∀ t ∈ Ico (a + ε) b, p a + η ≤ p t)
    (hpexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu)) pc
      fun t => p t - p a)
    (hp'exp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - 1))
      (fun s => ((s : ℝ) + mu) * pc s) (deriv p))
    (hqexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1)) qc q)
    (hint : ∀ x, x₀ ≤ x →
      IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ioo a b)) :
    HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Real.exp (-x * p a) * x ^ (-(((s : ℝ) + lam) / mu)))
      (fun s => (Real.Gamma (((s : ℝ) + lam) / mu) : ℂ) *
        laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s)
      (fun x => ∫ t in Ioo a b, Real.exp (-x * p t) • q t) :=
  laplace_method' hab hδ hlam hmu hp0 hpd hmin hpexp hp'exp hqexp hint

/-- DLMF 2.3.15 with `b = ∞`: Laplace's method on `(a, ∞)`, with the hypotheses of
`laplace_method` for `b = ∞`, including absolute convergence for every `x ≥ x₀`. -/
@[dlmf 2.3.E13, dlmf 2.3.E15, dlmf 2.3.iii]
theorem laplace_method_Ioi {p : ℝ → ℝ} {q : ℝ → ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ} {a δ lam mu x₀ : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hmu : 0 < mu) (hp0 : 0 < pc 0)
    (hpd : ∀ t ∈ Ioo a (a + δ), DifferentiableAt ℝ p t)
    (hpc : ContinuousOn (deriv p) (Ioo a (a + δ))) (hqc : ContinuousOn q (Ioo a (a + δ)))
    (hmin : ∀ ε > 0, ∃ η > 0, ∀ t ∈ Ici (a + ε), p a + η ≤ p t)
    (hpexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu)) pc
      fun t => p t - p a)
    (hp'exp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - 1))
      (fun s => ((s : ℝ) + mu) * pc s) (deriv p))
    (hqexp : HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + lam - 1)) qc q)
    (hint : ∀ x, x₀ ≤ x →
      IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ioi a)) :
    HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Real.exp (-x * p a) * x ^ (-(((s : ℝ) + lam) / mu)))
      (fun s => (Real.Gamma (((s : ℝ) + lam) / mu) : ℂ) *
        laplaceCoeff (Real.log (pc 0)) (fun s => (pc s : ℂ)) qc lam mu s)
      (fun x => ∫ t in Ioi a, Real.exp (-x * p t) • q t) := by
  have hab : a < a + 1 := by linarith
  have H1 := laplace_method hab hδ hlam hmu hp0 hpd hpc hqc
    (fun ε hε => (hmin ε hε).imp fun η ⟨hη, h⟩ => ⟨hη, fun t ht => h t ht.1⟩)
    hpexp hp'exp hqexp (fun x hx => (hint x hx).mono_set Ioo_subset_Ioi_self)
  obtain ⟨η, hη, hpη⟩ := hmin 1 one_pos
  have H2 : HasAsymptoticExpansion atTop
      (fun (s : ℕ) (x : ℝ) => Real.exp (-x * p a) * x ^ (-(((s : ℝ) + lam) / mu))) 0
      (fun x => ∫ t in Ici (a + 1), Real.exp (-x * p t) • q t) :=
    hasAsymptoticExpansion_zero_iff.mpr fun N => isBigO_laplace_tail measurableSet_Ici hη hpη
      ((hint x₀ le_rfl).mono_set (Ici_subset_Ioi.mpr hab)) _
  refine ((H1.add H2).congr_coeff fun s => by simp).congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hdis : Disjoint (Ioo a (a + 1)) (Ici (a + 1)) :=
    Set.disjoint_left.mpr fun t ht ht' => lt_irrefl _ (ht.2.trans_le ht')
  rw [← Ioo_union_Ici_eq_Ioi hab, setIntegral_union hdis
    measurableSet_Ici ((hint x hx).mono_set Ioo_subset_Ioi_self)
    ((hint x hx).mono_set (Ici_subset_Ioi.mpr hab))]
  rfl


section Coefficients

variable {L₀ : ℂ} {p q : ℕ → ℂ} {lam mu : ℂ}

/-- The constant coefficient of `(P(τ)/p₀)^β`, `P(τ) = ∑ pₖ τᵏ`, is `1`. -/
theorem binomSeriesCoeff_zero (β : ℂ) : binomSeriesCoeff p β 0 = 1 := by
  simp [binomSeriesCoeff]

/-- The linear coefficient of `(P(τ)/p₀)^β`, `P(τ) = ∑ pₖ τᵏ`, is `β p₁/p₀`. -/
theorem binomSeriesCoeff_one (β : ℂ) : binomSeriesCoeff p β 1 = β * (p 1 / p 0) := by
  simp [binomSeriesCoeff, sum_range_succ, PowerSeries.coeff_one]

/-- The quadratic coefficient of `(P(τ)/p₀)^β`, `P(τ) = ∑ pₖ τᵏ`, is
`β p₂/p₀ + β(β - 1)/2 · (p₁/p₀)²`. -/
theorem binomSeriesCoeff_two (β : ℂ) :
    binomSeriesCoeff p β 2 = β * (p 2 / p 0) + β * (β - 1) / 2 * (p 1 / p 0) ^ 2 := by
  simp only [binomSeriesCoeff, Ring.choose_eq_descPochhammer_div, sum_range_succ, range_zero,
      sum_empty, pow_zero,
    pow_one, zero_add]
  simp [descPochhammer_succ_right, pow_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    PowerSeries.coeff_one]

/-- DLMF 2.3.17: `b₀ = q₀/(μ p₀^{λ/μ})`, with `p₀^{α} = exp(α L₀)`. -/
@[dlmf 2.3.E17]
theorem laplaceCoeff_zero :
    laplaceCoeff L₀ p q lam mu 0 = q 0 / (mu * Complex.exp (lam / mu * L₀)) := by
  simp only [laplaceCoeff, Nat.cast_zero, add_zero, zero_add, range_one, sum_singleton,
    Nat.sub_self, binomSeriesCoeff_zero, mul_one]
  rw [neg_mul, Complex.exp_neg]
  field_simp

/-- DLMF 2.3.17: `b₁ = (q₁/μ - (λ+1)p₁q₀/(μ²p₀)) / p₀^{(λ+1)/μ}`. -/
@[dlmf 2.3.E17]
theorem laplaceCoeff_one (hp : p 0 ≠ 0) (hmu : mu ≠ 0) :
    laplaceCoeff L₀ p q lam mu 1 = (q 1 / mu - (lam + 1) * p 1 * q 0 / (mu ^ 2 * p 0)) /
      Complex.exp ((lam + 1) / mu * L₀) := by
  simp only [laplaceCoeff, sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_one,
    Nat.sub_zero, Nat.sub_self, binomSeriesCoeff_zero, binomSeriesCoeff_one]
  rw [neg_mul, Complex.exp_neg]
  field_simp
  ring

/-- DLMF 2.3.17: `b₂ = (q₂/μ - (λ+2)(p₁q₁ + p₂q₀)/(μ²p₀) + (λ+2)(λ+μ+2)p₁²q₀/(2μ³p₀²))
/ p₀^{(λ+2)/μ}`. -/
@[dlmf 2.3.E17]
theorem laplaceCoeff_two (hp : p 0 ≠ 0) (hmu : mu ≠ 0) :
    laplaceCoeff L₀ p q lam mu 2 = (q 2 / mu - (lam + 2) * (p 1 * q 1 + p 2 * q 0) / (mu ^ 2 * p 0)
      + (lam + 2) * (lam + mu + 2) * p 1 ^ 2 * q 0 / (2 * mu ^ 3 * p 0 ^ 2)) /
      Complex.exp ((lam + 2) / mu * L₀) := by
  simp only [laplaceCoeff, sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_ofNat,
    Nat.sub_zero, Nat.sub_self, binomSeriesCoeff_zero, binomSeriesCoeff_one,
    show 2 - 1 = 1 from rfl, binomSeriesCoeff_two]
  rw [neg_mul, Complex.exp_neg]
  field_simp
  ring

end Coefficients

/-! ### §2.4(iii): Laplace's method for contour integrals -/

/-- DLMF 2.4.10–2.4.13 (**Laplace's method for contour integrals**): let the path `𝒫` from `a`
be `t = γ(u)`, `u ∈ (0, ∞)`, with `γ(u) → a` as `u → 0⁺`, `γ(u) ≠ a`, `γ` differentiable, and let
`θγ` be a continuous branch of `ph(γ(u) - a)` with limit `ω` (the slope at `a`). Assume
(a) near `a`, `p(t) = p(a) + ∑ pₛ (t-a)^{s+μ}` and `q(t) = ∑ qₛ (t-a)^{s+λ-1}` as convergent
series along `𝒫` (2.4.11), with `ℜλ > 0`, `μ > 0`, `p₀ ≠ 0`, powers by the branch `θγ`;
(b) `z = r e^{iθ}` ranges over `θ₁ ≤ θ ≤ θ₂`, `r ≥ Z`, `θ₂ - θ₁ < π`, and `I(z)` converges at
`b` absolutely and uniformly;
(c) `p` is continuous along the interior of `𝒫`, and `ℜ(e^{iθ}(p(t) - p(a))) > 0` there,
bounded away from `0` uniformly in `θ` as `t → b` along `𝒫`.
Then `I(z) = ∫ₐᵇ e^{-zp(t)} q(t) dt ∼ e^{-zp(a)} ∑ Γ((s+λ)/μ) bₛ z^{-(s+λ)/μ}` as `z → ∞` in the
sector (2.4.12), where `bₛ = laplaceCoeff L₀ p q λ μ s` with `exp L₀ = p₀` and
`ph p₀ = ℑL₀` chosen so that `|θ + μω + ph p₀| ≤ ½π` (2.4.13). -/
@[dlmf 2.4.E10, dlmf 2.4.E11, dlmf 2.4.E12, dlmf 2.4.E13, dlmf 2.4.iii]
theorem laplace_method_contour {p q : ℂ → ℂ} {γ : ℝ → ℂ} {θγ : ℝ → ℝ} {a : ℂ} {pc qc : ℕ → ℂ}
    {lam : ℂ} {mu ω θ₁ θ₂ Z u₀ L₀re L₀im : ℝ}
    (hγ0 : Tendsto γ (𝓝[>] 0) (𝓝 a)) (hγa : ∀ u, 0 < u → γ u ≠ a)
    (hγd : ∀ u, 0 < u → DifferentiableAt ℝ γ u)
    (hpcont : ContinuousOn (p ∘ γ) (Ioi 0))
    (hθγ : ContinuousOn θγ (Ioi 0)) (hθγa : ∀ u, 0 < u → γ u - a = ‖γ u - a‖ * exp (θγ u * I))
    (hω : Tendsto θγ (𝓝[>] 0) (𝓝 ω))
    (hlam : 0 < lam.re) (hmu : 0 < mu) (hp0 : pc 0 ≠ 0) (hu₀ : 0 < u₀)
    (hpser : ∀ u ∈ Ioo 0 u₀,
      HasSum (fun s => pc s * pathPow γ θγ a ((s : ℂ) + mu) u) (p (γ u) - p a))
    (hqser : ∀ u ∈ Ioo 0 u₀,
      HasSum (fun s => qc s * pathPow γ θγ a ((s : ℂ) + lam - 1) u) (q (γ u)))
    (hθ : θ₁ ≤ θ₂) (hθπ : θ₂ - θ₁ < π) (hZ : 0 < Z)
    (hint : ∀ r θ, Z ≤ r → θ ∈ Icc θ₁ θ₂ → Integrable (fun u =>
      Complex.exp (-(r * Complex.exp (θ * I)) * p (γ u)) * q (γ u) * deriv γ u)
      (volume.restrict (Ioi 0)))
    (hunif : ∀ ε > 0, ∃ U, ∀ r θ, Z ≤ r → θ ∈ Icc θ₁ θ₂ → ∫ u in Ioi U,
      ‖Complex.exp (-(r * Complex.exp (θ * I)) * p (γ u)) * q (γ u) * deriv γ u‖ < ε)
    (hpos : ∀ u θ, 0 < u → θ ∈ Icc θ₁ θ₂ → 0 < (Complex.exp (θ * I) * (p (γ u) - p a)).re)
    (hbdd : ∃ η > 0, ∃ U, ∀ u θ, U ≤ u → θ ∈ Icc θ₁ θ₂ →
      η ≤ (Complex.exp (θ * I) * (p (γ u) - p a)).re)
    (hL₀ : Complex.exp (L₀re + L₀im * I) = pc 0)
    (hbranch : ∀ θ ∈ Icc θ₁ θ₂, |θ + mu * ω + L₀im| ≤ π / 2) :
    HasAsymptoticExpansion (atTop ×ˢ 𝓟 (Icc θ₁ θ₂))
      (fun (s : ℕ) => polarScale (p a) (((s : ℂ) + lam) / mu))
      (fun s => Complex.Gamma (((s : ℂ) + lam) / mu) *
        laplaceCoeff (L₀re + L₀im * I) pc qc lam mu s)
      (fun rθ => ∫ u in Ioi (0 : ℝ),
        Complex.exp (-(rθ.1 * Complex.exp (rθ.2 * I)) * p (γ u)) * q (γ u) * deriv γ u) := by
  sorry

/-! ### §2.4(iv): saddle points -/

/-- DLMF 2.4.14: subdivision of the path at an interior point `t₀ = γ(u₀)`:
`∫ₐᵇ = ∫_{t₀}^b - ∫_{t₀}^a`, for a path parametrized by `u ∈ (0, ∞)`. -/
@[dlmf 2.4.E14]
theorem integral_path_split {F : ℝ → ℂ} {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hF : IntegrableOn F (Ioi 0)) :
    ∫ u in Ioi (0 : ℝ), F u = (∫ u in Ioi u₀, F u) - ∫ u in u₀..0, F u := by
  rw [intervalIntegral.integral_symm, sub_neg_eq_add,
    intervalIntegral.integral_of_le hu₀.le, add_comm,
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hu₀.le)),
    Ioc_union_Ioi_eq_Ioi hu₀.le]

/-- DLMF 2.4.15 (**saddle point**): let the path `𝒫` be `t = γ(u)`, `u ∈ ℝ` (from `a` at
`u → -∞` to `b` at `u → +∞`), through a simple saddle point `t₀ = γ(0)`: `p`, `q` analytic on an
open set containing `𝒫`, `p'(t₀) = 0 ≠ p''(t₀)`, `γ` differentiable with `γ'(0) ≠ 0` and
`ph γ'(0) = ω` (the limiting value of `ph(t - t₀)` as `t → t₀` from `b`); for `z = re^{iθ}`,
`θ₁ ≤ θ ≤ θ₂` (`θ₂ - θ₁ < π`), `ℜ(e^{iθ}(p(t) - p(t₀))) > 0` on `𝒫 \ {t₀}`, bounded away from
zero at both ends, and the integral converges absolutely and uniformly. Then
`∫ₐᵇ e^{-zp(t)} q(t) dt ∼ 2 e^{-zp(t₀)} ∑ Γ(s + ½) b₂ₛ z^{-s-1/2}`, with
`b₂ₛ = laplaceCoeff L₀ P Q 1 2 (2s)` for `P k = p^{(k+2)}(t₀)/(k+2)!`, `Q k = q^{(k)}(t₀)/k!`
(2.3.18 with `λ = 1`, `μ = 2`, §2.4(iv)), and `exp L₀ = p''(t₀)/2` with `ω₀ = ph p''(t₀) = ℑL₀`
satisfying `|θ + 2ω + ω₀| ≤ ½π`. -/
@[dlmf 2.4.E15, dlmf 2.4.iv]
theorem saddle_point {p q : ℂ → ℂ} {γ : ℝ → ℂ} {T : Set ℂ} {ω θ₁ θ₂ Z L₀re L₀im : ℝ}
    (hT : IsOpen T) (hγT : ∀ u, γ u ∈ T) (hp : DifferentiableOn ℂ p T)
    (hq : DifferentiableOn ℂ q T) (hγd : Differentiable ℝ γ) (hγinj : Function.Injective γ)
    (hγ' : deriv γ 0 ≠ 0) (hω : deriv γ 0 = ‖deriv γ 0‖ * exp (ω * I))
    (hp1 : deriv p (γ 0) = 0) (hp2 : iteratedDeriv 2 p (γ 0) ≠ 0)
    (hθ : θ₁ ≤ θ₂) (hθπ : θ₂ - θ₁ < π) (hZ : 0 < Z)
    (hint : ∀ r θ, Z ≤ r → θ ∈ Icc θ₁ θ₂ → Integrable (fun u =>
      Complex.exp (-(r * Complex.exp (θ * I)) * p (γ u)) * q (γ u) * deriv γ u))
    (hunif : ∀ ε > 0, ∃ U, ∀ r θ, Z ≤ r → θ ∈ Icc θ₁ θ₂ → ∫ u in {u | U ≤ |u|},
      ‖Complex.exp (-(r * Complex.exp (θ * I)) * p (γ u)) * q (γ u) * deriv γ u‖ < ε)
    (hpos : ∀ u θ, u ≠ 0 → θ ∈ Icc θ₁ θ₂ →
      0 < (Complex.exp (θ * I) * (p (γ u) - p (γ 0))).re)
    (hbdd : ∃ η > 0, ∃ U, ∀ u θ, U ≤ |u| → θ ∈ Icc θ₁ θ₂ →
      η ≤ (Complex.exp (θ * I) * (p (γ u) - p (γ 0))).re)
    (hL₀ : Complex.exp (L₀re + L₀im * I) = iteratedDeriv 2 p (γ 0) / 2)
    (hbranch : ∀ θ ∈ Icc θ₁ θ₂, |θ + 2 * ω + L₀im| ≤ π / 2) :
    HasAsymptoticExpansion (atTop ×ˢ 𝓟 (Icc θ₁ θ₂))
      (fun (s : ℕ) => polarScale (p (γ 0)) ((s : ℂ) + 1 / 2))
      (fun s => 2 * Complex.Gamma ((s : ℂ) + 1 / 2) *
        laplaceCoeff (L₀re + L₀im * I) (fun k => iteratedDeriv (k + 2) p (γ 0) / (k + 2)!)
          (fun k => iteratedDeriv k q (γ 0) / k !) 1 2 (2 * s))
      (fun rθ => ∫ u : ℝ,
        Complex.exp (-(rθ.1 * Complex.exp (rθ.2 * I)) * p (γ u)) * q (γ u) * deriv γ u) := by
  sorry

/-- DLMF 2.4.16: the first two coefficients of the saddle-point expansion 2.4.15:
`b₀ = q/(2p'')^{1/2}`, with `(2p'')^{1/2} = 2 exp(L₀/2)` for `exp L₀ = p''/2`. -/
@[dlmf 2.4.E16]
theorem saddle_coeff_zero {P Q : ℕ → ℂ} {L₀ : ℂ} :
    laplaceCoeff L₀ (fun k => P (k + 2) / (k + 2)!) (fun k => Q k / k !) 1 2 0 =
      Q 0 / (2 * Complex.exp (L₀ / 2)) := by
  rw [laplaceCoeff_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  congr 3
  ring

/-- DLMF 2.4.16: `b₂ = (2q'' - 2p'''q'/p'' + (5p'''²/(6p''²) - p⁗/(2p''))q)/(2p'')^{3/2}`, with
`P k = p^{(k)}(t₀)`, `Q k = q^{(k)}(t₀)`, and `(2p'')^{3/2} = 8 exp(3L₀/2)` for
`exp L₀ = p''/2`. -/
@[dlmf 2.4.E16]
theorem saddle_coeff_two {P Q : ℕ → ℂ} {L₀ : ℂ} (hP : P 2 ≠ 0) :
    laplaceCoeff L₀ (fun k => P (k + 2) / (k + 2)!) (fun k => Q k / k !) 1 2 2 =
      (2 * Q 2 - 2 * P 3 * Q 1 / P 2 + (5 * P 3 ^ 2 / (6 * P 2 ^ 2) - P 4 / (2 * P 2)) * Q 0) /
        (8 * Complex.exp (3 * L₀ / 2)) := by
  rw [laplaceCoeff_two (by simpa using hP) two_ne_zero]
  simp only [Nat.factorial, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul,
    Nat.cast_one, zero_add, Nat.mul_one]
  have h3 : Complex.exp ((1 + 2) / 2 * L₀) = Complex.exp (3 * L₀ / 2) := by ring_nf
  rw [h3]
  have he : Complex.exp (3 * L₀ / 2) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

end DLMF.AsymptoticApproximations
