/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.LaplaceCoefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Asymptotics.LaplaceReversion
import DLMFMathlib.Analysis.Asymptotics.WatsonComplexKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Endpoint Laplace expansions with complex amplitude exponent

Olver, *Asymptotics and Special Functions*, Chapter 3, Theorem 8.1,
pp. 85–87. The coefficients are the finite formal-power
coefficients rather than an unspecified inverse-substitution sequence.

The leading limit (Olver, Theorem 7.1) is proved by the rescaling `t = x^(-1/μ) s` of the
local integral and dominated convergence; the part away from the endpoint is exponentially
small by the phase gap. The differentiated phase equivalent is not needed for it.
-/

public noncomputable section

open Filter Set MeasureTheory Asymptotics Finset PowerSeries Complex
open scoped Topology Real

namespace Asymptotics.EndpointLaplace

/-- The rescaled power `x^((lam - 1)/μ)` turns `t^(lam - 1)` at `t = x^(-1/μ) s` into
`s^(lam - 1)`, and `x t^μ = s^μ`. -/
theorem rescale_pow {μ x s r : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hs : 0 ≤ s) :
    x ^ (r / μ) * (x ^ (-1 / μ) * s) ^ r = s ^ r := by
  rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) hs, ← Real.rpow_mul hx.le, ← mul_assoc,
    ← Real.rpow_add hx]
  have : r / μ + -1 / μ * r = 0 := by field_simp; ring
  rw [this, Real.rpow_zero, one_mul]

/-- Rescaling the local endpoint integral by `t = x^(-1/μ) s`. -/
theorem integral_rescale {h : ℝ → ℂ} {δ μ lam x : ℝ} (hx : 0 < x) :
    ((x ^ (lam / μ) : ℝ) : ℂ) * ∫ t in Ioo 0 δ, h t =
      ∫ s, ((x ^ ((lam - 1) / μ) : ℝ) : ℂ) *
        (Ioo 0 (δ / x ^ (-1 / μ))).indicator (fun s => h (x ^ (-1 / μ) * s)) s := by
  set b := x ^ (-1 / μ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hx _
  rw [integral_const_mul]
  have h1 : (fun s => (Ioo 0 (δ / b)).indicator (fun s => h (b * s)) s) =
      fun s => (Ioo 0 δ).indicator h (b * s) := by
    ext s
    have hmem : b * s ∈ Ioo 0 δ ↔ s ∈ Ioo 0 (δ / b) := by
      rw [Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hb0, mul_comm s b]
      exact and_congr_left' (mul_pos_iff_of_pos_left hb0)
    by_cases hs : s ∈ Ioo 0 (δ / b)
    · rw [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hmem.mp h))]
  rw [h1, Measure.integral_comp_mul_left (fun t => (Ioo 0 δ).indicator h t) b,
    integral_indicator measurableSet_Ioo, abs_of_pos (inv_pos.mpr hb0), Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [hb, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
  congr 1
  ring

/-- The local endpoint Laplace integral, rescaled by `x^(lam/μ)`, tends to its Gamma-function
limit. Only one-sided power bounds and the leading equivalents of phase and amplitude are
used. -/
theorem tendsto_rpow_mul_integral_Ioo {p : ℝ → ℝ} {q : ℝ → ℂ} {μ lam P δ K : ℝ} {Q : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hP : 0 < P) (hδ : 0 < δ)
    (hpc : ContinuousOn p (Ioo 0 δ)) (hqc : ContinuousOn q (Ioo 0 δ))
    (hplow : ∀ t ∈ Ioo 0 δ, P / 2 * t ^ μ ≤ p t)
    (hqup : ∀ t ∈ Ioo 0 δ, ‖q t‖ ≤ K * t ^ (lam - 1))
    (hphase : Tendsto (fun t => p t / t ^ μ) (𝓝[>] 0) (𝓝 P))
    (hamplitude : Tendsto (fun t => q t / (t ^ (lam - 1) : ℝ)) (𝓝[>] 0) (𝓝 Q)) :
    Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) *
      ∫ t in Ioo 0 δ, Real.exp (-x * p t) • q t) atTop
        (𝓝 (Q * Real.Gamma (lam / μ) / ((μ * P ^ (lam / μ) : ℝ) : ℂ))) := by
  set b : ℝ → ℝ := fun x => x ^ (-1 / μ) with hbdef
  set G : ℝ → ℝ → ℂ := fun x s => ((x ^ ((lam - 1) / μ) : ℝ) : ℂ) *
    (Set.Ioo 0 (δ / b x)).indicator
      (fun s => Real.exp (-x * p (b x * s)) • q (b x * s)) s with hG
  set bound : ℝ → ℝ := (Set.Ioi 0).indicator
    fun s => K * (s ^ (lam - 1) * Real.exp (-(P / 2) * s ^ μ)) with hbound
  set L : ℝ → ℂ := (Set.Ioi 0).indicator
    fun s => (s ^ (lam - 1) * Real.exp (-P * s ^ μ)) • Q with hL
  have hK : 0 ≤ K := by
    obtain ⟨t, ht⟩ : (Set.Ioo (0 : ℝ) δ).Nonempty := Set.nonempty_Ioo.mpr hδ
    have h := (norm_nonneg _).trans (hqup t ht)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos ht.1 _)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [hbdef, neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hμ)
  have hbpos (x : ℝ) (hx : 0 < x) : 0 < b x := Real.rpow_pos_of_pos hx _
  have hmem {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Ioo 0 (δ / b x)) : b x * s ∈ Set.Ioo 0 δ :=
    ⟨mul_pos (hbpos x hx) hs.1, by rw [mul_comm, ← lt_div_iff₀ (hbpos x hx)]; exact hs.2⟩
  have hxμ {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) : x * (b x * s) ^ μ = s ^ μ := by
    have h := rescale_pow (r := μ) hμ hx hs
    rwa [div_self hμ.ne', Real.rpow_one] at h
  have hmeas : ∀ᶠ x in atTop, AEStronglyMeasurable (G x) volume := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hmaps : MapsTo (fun s => b x * s) (Set.Ioo 0 (δ / b x)) (Set.Ioo 0 δ) :=
      fun s hs => hmem hx hs
    have hc : ContinuousOn (fun s => Real.exp (-x * p (b x * s)) • q (b x * s))
        (Set.Ioo 0 (δ / b x)) := by
      have hlin : ContinuousOn (fun s : ℝ => b x * s) (Set.Ioo 0 (δ / b x)) :=
        (continuous_const.mul continuous_id).continuousOn
      exact (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hpc.comp hlin hmaps))).smul (hqc.comp hlin hmaps)
    exact aestronglyMeasurable_const.mul
      ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hc.aestronglyMeasurable measurableSet_Ioo))
  have hbd : ∀ᶠ x in atTop, ∀ᵐ s ∂volume, ‖G x s‖ ≤ bound s := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    refine Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Set.Ioo 0 (δ / b x)
    · have ht := hmem hx hs
      simp only [hG, hbound]
      rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Set.Ioi 0 from hs.1),
        norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hpow := rescale_pow (r := lam - 1) hμ hx hs.1.le
      have hexp : Real.exp (-x * p (b x * s)) ≤ Real.exp (-(P / 2) * s ^ μ) := by
        refine Real.exp_le_exp.mpr ?_
        have := hplow _ ht
        rw [← hxμ hx hs.1.le]
        nlinarith
      calc x ^ ((lam - 1) / μ) * (Real.exp (-x * p (b x * s)) * ‖q (b x * s)‖)
          ≤ x ^ ((lam - 1) / μ) * (Real.exp (-(P / 2) * s ^ μ) * (K * (b x * s) ^ (lam - 1))) := by
            gcongr
            exact hqup _ ht
        _ = K * ((x ^ ((lam - 1) / μ) * (b x * s) ^ (lam - 1)) *
            Real.exp (-(P / 2) * s ^ μ)) := by ring
        _ = _ := by rw [hpow]
    · simp only [hG]
      rw [indicator_of_notMem hs, mul_zero, norm_zero]
      exact indicator_nonneg (fun s (hs : s ∈ Set.Ioi 0) => mul_nonneg hK
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)) s
  have hbi : Integrable bound := by
    rw [hbound]
    exact IntegrableOn.integrable_indicator ((integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith : -1 < lam - 1) hμ (half_pos hP)).const_mul K) measurableSet_Ioi
  have hlim : ∀ᵐ s ∂volume, Tendsto (fun x => G x s) atTop (𝓝 (L s)) := by
    refine Eventually.of_forall fun s => ?_
    rcases le_or_gt s 0 with hs | hs
    · have h0 : ∀ x, G x s = 0 := fun x => by
        simp only [hG]
        rw [indicator_of_notMem (fun h : s ∈ Set.Ioo 0 (δ / b x) => absurd h.1
          (not_lt.mpr hs)), mul_zero]
      simp only [h0, hL, indicator_of_notMem (fun h : s ∈ Set.Ioi 0 => absurd h (not_lt.mpr hs))]
      exact tendsto_const_nhds
    have hbs : Tendsto (fun x => b x * s) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using hb0.mul_const s,
        (eventually_gt_atTop 0).mono fun x hx => mul_pos (hbpos x hx) hs⟩
    have h1 := (hphase.comp hbs)
    have h2 := (hamplitude.comp hbs)
    have hF : Tendsto (fun x => ((Real.exp (-(s ^ μ * (p (b x * s) / (b x * s) ^ μ))) : ℝ) : ℂ) *
        (((s ^ (lam - 1) : ℝ) : ℂ) * (q (b x * s) / ((b x * s) ^ (lam - 1) : ℝ)))) atTop
        (𝓝 (((Real.exp (-(s ^ μ * P)) : ℝ) : ℂ) * (((s ^ (lam - 1) : ℝ) : ℂ) * Q))) := by
      refine Tendsto.mul ?_ (h2.const_mul _)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp (h1.const_mul _).neg)
    rw [hL, indicator_of_mem (show s ∈ Set.Ioi 0 from hs), Complex.real_smul]
    refine (hF.congr' ?_).trans_eq (by push_cast; ring_nf)
    have hsmall : ∀ᶠ x in atTop, b x * s < δ :=
      (tendsto_nhdsWithin_iff.mp hbs).1.eventually (gt_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop 0, hsmall] with x hx hxs
    have hsI : s ∈ Set.Ioo 0 (δ / b x) :=
      ⟨hs, by rw [lt_div_iff₀ (hbpos x hx), mul_comm]; exact hxs⟩
    have hbs0 : 0 < b x * s := mul_pos (hbpos x hx) hs
    simp only [hG]
    rw [indicator_of_mem hsI, Complex.real_smul]
    have hpow : x ^ ((lam - 1) / μ) * (b x * s) ^ (lam - 1) = s ^ (lam - 1) :=
      rescale_pow hμ hx hs.le
    have hne1 : ((b x * s) ^ μ) ≠ 0 := (Real.rpow_pos_of_pos hbs0 _).ne'
    have hne2 : (((b x * s) ^ (lam - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hbs0 _).ne'
    have he : -(s ^ μ * (p (b x * s) / (b x * s) ^ μ)) = -x * p (b x * s) := by
      rw [← hxμ hx hs.le]; field_simp
    rw [he, ← hpow]
    push_cast
    field_simp
  have hT := tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hbi hlim
  have hval : ∫ s, L s = Q * Real.Gamma (lam / μ) / ((μ * P ^ (lam / μ) : ℝ) : ℂ) := by
    rw [hL, integral_indicator measurableSet_Ioi, integral_smul_const,
      integral_rpow_mul_exp_neg_mul_rpow hμ (by linarith) hP, sub_add_cancel, neg_div,
      Real.rpow_neg hP.le, Complex.real_smul]
    push_cast
    field_simp
  rw [← hval]
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (integral_rescale (δ := δ) (lam := lam)
    (h := fun t => Real.exp (-x * p t) • q t) hx).symm


/-- The inverse of `t ↦ p(t) - p(a)` on `(a, c)`, for `p` strictly increasing on `[a, c]`,
tends to `a` from the right as its argument tends to `0` from the right. -/
theorem tendsto_invFunOn_sub_nhdsGT {p : ℝ → ℝ} {a c : ℝ} (hac : a < c)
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
private lemma laplace_local_cpow {p : ℝ → ℝ} {q : ℝ → ℂ} {b : ℕ → ℂ} {a c mu : ℝ}
    {lam : ℂ} (hac : a < c)
    (hlam : 0 < lam.re) (hmu : 0 < mu) (hpc : ContinuousOn p (Icc a c))
    (hpd : ∀ t ∈ Ioo a c, HasDerivAt p (deriv p t) t) (hpos : ∀ t ∈ Ioo a c, 0 < deriv p t)
    (hqi : IntegrableOn q (Ioo a c))
    (hexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => ((p t - p a : ℝ) : ℂ) ^ (((s : ℂ) + lam - mu) / mu)) b
      (fun t => q t / Complex.ofReal (deriv p t))) :
    HasAsymptoticExpansion atTop (fun (s : ℕ) (x : ℝ) => (x : ℂ) ^ (-(((s : ℂ) + lam) / mu)))
      (fun s => Complex.Gamma (((s : ℂ) + lam) / mu) * b s)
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
  let α (n : ℕ) : ℂ := ((n : ℂ) + lam) / mu
  have hexpo (n : ℕ) : ((n : ℂ) + lam - mu) / mu = α n - 1 := by
    dsimp [α]
    field_simp [Complex.ofReal_ne_zero.mpr hmu.ne']
  have he (n : ℕ) : 0 < (α n).re := by
    simp only [α, Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]
    positivity
  have hGexp (N : ℕ) : (fun t => G t - ∑ n ∈ Finset.range N,
      (t : ℂ) ^ (α n - 1) * b n) =O[𝓝[>] 0] (fun t => t ^ ((α N).re - 1)) := by
    have H := (hexp.comp_tendsto hιt) N
    have hC : (fun t => G t - ∑ n ∈ Finset.range N, (t : ℂ) ^ (α n - 1) * b n)
        =O[𝓝[>] 0] (fun t : ℝ => (t : ℂ) ^ (α N - 1)) := by
      refine H.congr' ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hV0] with v hv
        have hv' : p (ι v) - p a = v := hgι v hv
        simp only [Function.comp_apply, hv', hexpo, hG, indicator_of_mem hv, smul_eq_mul, hF]
      · filter_upwards [Ioo_mem_nhdsGT hV0] with v hv
        have hv' : p (ι v) - p a = v := hgι v hv
        simp only [hv', hexpo]
    refine hC.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.sub_re, Complex.one_re,
      Real.norm_of_nonneg (Real.rpow_nonneg hv.le _), one_mul]
  have hGi : LocallyIntegrableOn G (Ioi 0) :=
    ((hFi.integrable_indicator measurableSet_Ioo).locallyIntegrable).locallyIntegrableOn _
  have hGb : G =O[atTop] (fun t => Real.exp (1 * t ^ (1 : ℝ))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop V] with t ht
    rw [hG, indicator_of_notMem (fun h : t ∈ Ioo 0 V => absurd h.2 (not_lt.mpr ht.le))]
  set f : ℝ → ℂ := fun u => ((Real.exp (-u) : ℝ) : ℂ) with hf
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have hfb : ∀ t, 0 < t → ‖f t‖ ≤ 1 * Real.exp (-1 * t ^ (1 : ℝ)) := by
    intro t _
    rw [hf, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    simp
  have hW := hasAsymptoticExpansion_integral_kernel_mul_cpow_seq (d := b) he zero_le_one
    one_pos one_pos one_pos hfm hfb hGi hGb hGexp
  have hM (n : ℕ) : mellin f (α n) = Complex.Gamma (α n) := by
    rw [Complex.Gamma_eq_integral (he n), GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hf, smul_eq_mul, mul_comm]
  refine (hW.congr_coeff fun n => by rw [hM]).congr'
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

/-- A phase with asymptotic expansion `p(t) ∼ ∑ Pₙ t ^ (n + μ)`, `μ > 0`, tends to `0` as
`t → 0⁺`. -/
private theorem tendsto_nhdsGT_of_endpoint_phase {p : ℝ → ℝ} {μ : ℝ} {P : ℝ⟦X⟧}
    (hμ : 0 < μ)
    (hphase : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ)) (fun n => coeff n P) p) :
    Tendsto p (𝓝[>] 0) (𝓝 0) := by
  have H := hphase 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_zero, Nat.cast_zero] at H
  refine H.trans_tendsto ?_
  have h := (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa [Real.zero_rpow hμ.ne'] using h

/-- If the derivative of the phase has the expansion `p'(t) ∼ ∑ (n + μ) Pₙ t ^ (n + μ - 1)`
with `μ P₀ > 0`, then `p' > 0` on a right neighbourhood of `0`. -/
private theorem eventually_deriv_pos_of_endpoint_phase {p : ℝ → ℝ} {μ : ℝ} {P : ℝ⟦X⟧}
    (hμ : 0 < μ) (hP : 0 < constantCoeff P)
    (hphase' : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ - 1))
      (fun n => ((n : ℝ) + μ) * coeff n P) (deriv p)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < deriv p t := by
  let D : ℝ⟦X⟧ := PowerSeries.mk (fun n => ((n : ℝ) + μ) * coeff n P)
  have hD₀ : constantCoeff D = μ * constantCoeff P := by
    simp only [D, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, Nat.cast_zero, zero_add]
  have he : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + (μ - 1)))
      (fun n => ((n : ℝ) + μ) * coeff n P) (deriv p) := by
    refine hphase'.congr_scale fun n => Eventually.of_forall fun t => ?_
    rw [show (n : ℝ) + μ - 1 = (n : ℝ) + (μ - 1) by ring]
  have hD : HasAsymptoticPowerSeries (𝓝[>] (0 : ℝ)) id D
      (fun t => t ^ (-(μ - 1)) * deriv p t) := by
    simpa only [HasAsymptoticPowerSeries, D, coeff_mk, id_eq, smul_eq_mul] using
      he.smul_rpow_neg (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
  have H := hD.tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [hD₀] at H
  filter_upwards [H.eventually (eventually_gt_nhds (mul_pos hμ hP)), self_mem_nhdsWithin]
    with t ht ht0
  exact pos_of_mul_pos_right ht (Real.rpow_nonneg (show 0 ≤ t from ht0.le) _)

/-- Integrability of `e^{-x p} q` on `S` for `p ≥ 0` propagates from `x₀` to every `x ≥ x₀`. -/
theorem integrableOn_exp_neg_mul_smul_of_le {S : Set ℝ} {p : ℝ → ℝ} {q : ℝ → ℂ}
    {x₀ x : ℝ} (hS : MeasurableSet S) (hp : AEStronglyMeasurable p (volume.restrict S))
    (hpnn : ∀ t ∈ S, 0 ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S) (hx : x₀ ≤ x) :
    IntegrableOn (fun t => Real.exp (-x * p t) • q t) S := by
  have hfactor (t : ℝ) :
      Real.exp (-(x - x₀) * p t) • (Real.exp (-x₀ * p t) • q t) =
        Real.exp (-x * p t) • q t := by
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (-(x - x₀) * p t) •
      (Real.exp (-x₀ * p t) • q t)) (volume.restrict S) :=
    (Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hp)).smul hi.aestronglyMeasurable
  refine Integrable.mono hi (hmeas.congr (Eventually.of_forall hfactor)) ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [← hfactor, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hpnn t ht]))

/-- On a set `T` where the phase is at least `η > 0`, the Laplace integral `∫_T e^{-x p} q` is
`O(e^{-η x})`, so its asymptotic expansion in any scale of complex powers `x ^ eₙ` vanishes. -/
theorem hasAsymptoticExpansion_zero_integral_exp_of_gap {T : Set ℝ} {p : ℝ → ℝ}
    {q : ℝ → ℂ} {x₀ η : ℝ} (e : ℕ → ℂ) (hT : MeasurableSet T) (hη : 0 < η)
    (hpT : ∀ t ∈ T, η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) T) :
    HasAsymptoticExpansion atTop (fun n (x : ℝ) => (x : ℂ) ^ e n) 0
      (fun x => ∫ t in T, Real.exp (-x * p t) • q t) := by
  refine hasAsymptoticExpansion_zero_iff.mpr fun N => ?_
  let C := (∫ t in T, ‖Real.exp (-x₀ * p t) • q t‖) * Real.exp (x₀ * η)
  have hO : (fun x => ∫ t in T, Real.exp (-x * p t) • q t) =O[atTop]
      (fun x : ℝ => C * Real.exp (-η * x)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hB : ∀ᵐ t ∂(volume.restrict T), ‖Real.exp (-x * p t) • q t‖ ≤
        Real.exp (-(x - x₀) * η) * ‖Real.exp (-x₀ * p t) • q t‖ := by
      filter_upwards [ae_restrict_mem hT] with t ht
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith [hpT t ht]
    calc
      _ ≤ ∫ t in T, Real.exp (-(x - x₀) * η) * ‖Real.exp (-x₀ * p t) • q t‖ :=
        norm_integral_le_of_norm_le (hi.norm.const_mul _) hB
      _ = C * Real.exp (-η * x) := by
        rw [integral_const_mul, show -(x - x₀) * η = x₀ * η + -η * x by ring, Real.exp_add]
        unfold C
        ring
      _ ≤ _ := by rw [one_mul]; exact Real.le_norm_self _
  refine hO.trans ((isBigO_const_mul_self _ _ _).trans
    ((isLittleO_exp_neg_mul_rpow_atTop hη (e N).re).isBigO.trans ?_))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), one_mul]

/-- The local part of the endpoint Laplace expansion: on `(0, c)`, where the phase vanishes at
`0`, increases strictly and has the stated phase and amplitude expansions, the Laplace
integral has the expansion with coefficients `Γ((n + λ)/μ) μ⁻¹ [Q · Pλ]ₙ`, where `Pλ` is the
logarithmic power of `P` of exponent `-(n + λ)/μ`. -/
private theorem hasAsymptoticExpansion_integral_Ioo_of_endpoint_series
    {p : ℝ → ℝ} {q : ℝ → ℂ} {μ δ c x₀ : ℝ} {lam : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam.re) (hc : 0 < c) (hcδ : c < δ)
    (hdiff : DifferentiableOn ℝ p (Ioo 0 δ)) (hpr : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hdpos : ∀ t ∈ Ioo (0 : ℝ) c, 0 < deriv p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ioo 0 c))
    (P : ℝ⟦X⟧) (Q : ℂ⟦X⟧) (hP : 0 < constantCoeff P)
    (hphase : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ)) (fun n => coeff n P) p)
    (hphase' : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ - 1))
      (fun n => ((n : ℝ) + μ) * coeff n P) (deriv p))
    (hamplitude : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => (t : ℂ) ^ ((n : ℂ) + lam - 1)) (fun n => coeff n Q) q) :
    HasAsymptoticExpansion atTop
      (fun n (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + lam) / μ))
      (fun n => Complex.Gamma (((n : ℂ) + lam) / μ) * ((μ : ℂ)⁻¹ *
        coeff n (Q * logarithmicPower (PowerSeries.map Complex.ofRealHom P)
          (Real.log (constantCoeff P)) (-((n : ℂ) + lam) / μ))))
      (fun x => ∫ t in Ioo (0 : ℝ) c, Real.exp (-x * p t) • q t) := by
  -- Redefine the phase to vanish at the endpoint, so that it is continuous on `[0, c]`.
  let p₀ (t : ℝ) := if t = 0 then 0 else p t
  have hp0 : p₀ 0 = 0 := by simp [p₀]
  have hpeq (t : ℝ) (ht : 0 < t) : p₀ t = p t := by simp [p₀, ht.ne']
  have hpEqNhd {t : ℝ} (ht : 0 < t) : p₀ =ᶠ[𝓝 t] p := by
    filter_upwards [eventually_gt_nhds ht] with r hr using hpeq r hr
  have hderd {t : ℝ} (ht : 0 < t) : deriv p₀ t = deriv p t := (hpEqNhd ht).deriv_eq
  have hpc : ContinuousOn p₀ (Icc 0 c) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      simpa only [ContinuousWithinAt, hp0] using hpr.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using (hpeq t ht).symm)
    · have hcont := ((hdiff t ⟨h, ht.2.trans_lt hcδ⟩).differentiableAt
          (Ioo_mem_nhds h (ht.2.trans_lt hcδ))).continuousAt
      exact (hcont.congr_of_eventuallyEq (hpEqNhd h)).continuousWithinAt
  have hpd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) c) : HasDerivAt p₀ (deriv p₀ t) t := by
    rw [hderd ht.1]
    exact ((hdiff t ⟨ht.1, ht.2.trans hcδ⟩).differentiableAt
      (Ioo_mem_nhds ht.1 (ht.2.trans hcδ))).hasDerivAt.congr_of_eventuallyEq (hpEqNhd ht.1)
  have hqi : IntegrableOn q (Ioo (0 : ℝ) c) := by
    have h1 : IntegrableOn (fun t => Real.exp (-x₀ * p₀ t) • q t) (Icc 0 c) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hi.congr_fun (fun t ht => by rw [hpeq t ht.1]) measurableSet_Ioo
    have h2 := h1.continuousOn_smul (f := fun t => Real.exp (x₀ * p₀ t))
      (Real.continuous_exp.comp_continuousOn (hpc.const_smul x₀)) isCompact_Icc
    refine (h2.mono_set Ioo_subset_Icc_self).congr_fun (fun t _ => ?_) measurableSet_Ioo
    dsimp only
    rw [smul_smul, ← Real.exp_add, show x₀ * p₀ t + -x₀ * p₀ t = 0 by ring,
      Real.exp_zero, one_smul]
  let b (n : ℕ) : ℂ := (μ : ℂ)⁻¹ *
    coeff n (Q * logarithmicPower (PowerSeries.map Complex.ofRealHom P)
      (Real.log (constantCoeff P)) (-((n : ℂ) + lam) / μ))
  have hA := hasAsymptoticExpansion_ramified_quotient_cpow
    (w := id) (P := P) (Q := Q) (lam := lam)
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin hP hμ.ne'
    hphase hphase' hamplitude
  have hb (n : ℕ) :
      (μ : ℂ)⁻¹ * Complex.exp (-((lam + n) / μ) * (Real.log (constantCoeff P) : ℂ)) *
        coeff n (Q * binomialSubstitution
          (C (constantCoeff (PowerSeries.map Complex.ofRealHom P))⁻¹ *
            PowerSeries.map Complex.ofRealHom P - 1) (-((lam + n) / μ))) = b n := by
    unfold b logarithmicPower
    have he : -((lam + n) / μ) = -((n : ℂ) + lam) / μ := by
      rw [add_comm, neg_div]
    rw [he, ← mul_assoc Q (C _), mul_comm Q (C _), mul_assoc (C _), coeff_C_mul, mul_assoc]
  have hLocalExp : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n (t : ℝ) => ((p₀ t - p₀ 0 : ℝ) : ℂ) ^ (((n : ℂ) + lam - μ) / μ))
      b (fun t => q t / ((deriv p₀ t : ℝ) : ℂ)) := by
    apply ((hA.congr_coeff hb).congr_scale ?_).congr'
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [hderd ht]
    · intro n
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [hpeq t ht, hp0, sub_zero]
  have hLocal := laplace_local_cpow hc hlam hμ hpc hpd
    (fun t ht => (hderd ht.1).symm ▸ hdpos t ht) hqi hLocalExp
  apply (hLocal.congr_scale fun n => Eventually.of_forall fun x => ?_).congr'
    (Eventually.of_forall fun x => ?_)
  · rw [neg_div]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [hpeq t ht.1, hp0, sub_zero]

end Asymptotics.EndpointLaplace

namespace Asymptotics

open EndpointLaplace in
/-- A separated endpoint minimum with differentiable phase expansion gives the full Laplace
expansion, for arbitrary complex amplitude exponent of positive real part. Olver,
Chapter 3, Theorem 8.1. The real phase is normalized to vanish at the
endpoint; an arbitrary phase value is restored by multiplying by its exponential. -/
theorem hasAsymptoticExpansion_integral_exp_of_endpoint_series
    {S : Set ℝ} (hS : MeasurableSet S) (hpositive : S ⊆ Ioi 0)
    {p : ℝ → ℝ} {q : ℝ → ℂ} {μ δ x₀ : ℝ} {lam : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam.re) (hδ : 0 < δ) (hnear : Ioo 0 δ ⊆ S)
    (hp : AEStronglyMeasurable p (volume.restrict S))
    (hdiff : DifferentiableOn ℝ p (Ioo 0 δ))
    (_hderiv : ContinuousOn (deriv p) (Ioo 0 δ))
    (_hq : ContinuousOn q (Ioo 0 δ)) (P : ℝ⟦X⟧) (Q : ℂ⟦X⟧)
    (hP : 0 < constantCoeff P)
    (hphase : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ)) (fun n => coeff n P) p)
    (hphase' : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => t ^ ((n : ℝ) + μ - 1))
      (fun n => ((n : ℝ) + μ) * coeff n P) (deriv p))
    (hamplitude : HasAsymptoticExpansion (𝓝[>] (0 : ℝ))
      (fun n t => (t : ℂ) ^ ((n : ℂ) + lam - 1)) (fun n => coeff n Q) q)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ S, ε ≤ t → η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S) :
    HasAsymptoticExpansion atTop
      (fun n (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + lam) / μ))
      (fun n => Complex.Gamma (((n : ℂ) + lam) / μ) / μ *
        coeff n (Q * logarithmicPower (PowerSeries.map Complex.ofRealHom P)
          (Real.log (constantCoeff P)) (-((n : ℂ) + lam) / μ)))
      (fun x => ∫ t in S, Real.exp (-x * p t) • q t) := by
  clear _hderiv _hq
  obtain ⟨ε, hε : (0 : ℝ) < ε, hεderiv⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_deriv_pos_of_endpoint_phase hμ hP hphase')
  let c := min δ ε / 2
  have hc : 0 < c := half_pos (lt_min hδ hε)
  have hcδ : c < δ := by dsimp only [c]; linarith [min_le_left δ ε]
  have hcε : c < ε := by dsimp only [c]; linarith [min_le_right δ ε]
  have hNear : Ioo (0 : ℝ) c ⊆ S := (Ioo_subset_Ioo_right hcδ.le).trans hnear
  have hLocal := hasAsymptoticExpansion_integral_Ioo_of_endpoint_series hμ hlam hc hcδ hdiff
    (tendsto_nhdsGT_of_endpoint_phase hμ hphase) (fun t ht => hεderiv ⟨ht.1, ht.2.trans hcε⟩)
    (hi.mono_set hNear) P Q hP hphase hphase' hamplitude
  -- Away from the endpoint the phase gap makes the integral exponentially small.
  let T := S ∩ Ici c
  have hT : MeasurableSet T := hS.inter measurableSet_Ici
  obtain ⟨η, hη, hgap'⟩ := hgap c hc
  have hTail := hasAsymptoticExpansion_zero_integral_exp_of_gap
    (fun n => -((n : ℂ) + lam) / μ) hT hη (fun t ht => hgap' t ht.1 ht.2)
    (hi.mono_set inter_subset_left)
  have hpnn (t : ℝ) (ht : t ∈ S) : 0 ≤ p t := by
    obtain ⟨u, hu, hg⟩ := hgap t (hpositive ht)
    exact hu.le.trans (hg t ht le_rfl)
  have hSUnion : Ioo (0 : ℝ) c ∪ T = S := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact hNear ht
      · exact ht.1
    · intro ht
      rcases lt_or_ge t c with h | h
      · exact Or.inl ⟨hpositive ht, h⟩
      · exact Or.inr ⟨ht, h⟩
  have hdis : Disjoint (Ioo (0 : ℝ) c) T :=
    disjoint_left.mpr fun t ht ht' => not_le.mpr ht.2 ht'.2
  refine ((hLocal.add hTail).congr_coeff fun n => ?_).congr' ?_
  · simp only [Pi.add_apply, Pi.zero_apply, add_zero, div_eq_mul_inv]
    ring
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    have hTailInt := integrableOn_exp_neg_mul_smul_of_le hS hp hpnn hi hx
    rw [Pi.add_apply, ← setIntegral_union hdis hT (hTailInt.mono_set hNear)
      (hTailInt.mono_set inter_subset_left), hSUnion]

open EndpointLaplace in
/-- The leading endpoint Laplace limit needs only differentiable equivalents, not a complete
asymptotic series. Olver, Chapter 3, Theorem 7.1, pp. 80–83. -/
theorem tendsto_rpow_mul_integral_exp_of_endpoint_equivalents
    {S : Set ℝ} (hS : MeasurableSet S) (hpositive : S ⊆ Ioi 0)
    {p : ℝ → ℝ} {q : ℝ → ℂ} {μ lam P δ x₀ : ℝ} {Q : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hP : 0 < P) (hδ : 0 < δ)
    (hnear : Ioo 0 δ ⊆ S) (hp : AEStronglyMeasurable p (volume.restrict S))
    (hdiff : DifferentiableOn ℝ p (Ioo 0 δ))
    (_hderiv : ContinuousOn (deriv p) (Ioo 0 δ)) (hq : ContinuousOn q (Ioo 0 δ))
    (hphase : Tendsto (fun t => p t / t ^ μ) (𝓝[>] 0) (𝓝 P))
    (_hphase' : Tendsto (fun t => deriv p t / t ^ (μ - 1)) (𝓝[>] 0) (𝓝 (μ * P)))
    (hamplitude : Tendsto (fun t => q t / (t ^ (lam - 1) : ℝ)) (𝓝[>] 0) (𝓝 Q))
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ S, ε ≤ t → η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S) :
    Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) *
      ∫ t in S, Real.exp (-x * p t) • q t) atTop
        (𝓝 (Q * Real.Gamma (lam / μ) / ((μ * P ^ (lam / μ) : ℝ) : ℂ))) := by
  clear _hderiv _hphase'
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), P / 2 < p t / t ^ μ :=
    hphase.eventually (lt_mem_nhds (half_lt_self hP))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖q t / (t ^ (lam - 1) : ℝ)‖ < ‖Q‖ + 1 :=
    hamplitude.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev1.and hev2)
  set δ' := min δ₂ δ
  have hδ'0 : 0 < δ' := lt_min hδ₂ hδ
  have hA : Ioo 0 δ' ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (min_le_right _ _)
  have hA₂ (t : ℝ) (ht : t ∈ Ioo 0 δ') : t ∈ Ioo 0 δ₂ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hplow : ∀ t ∈ Ioo 0 δ', P / 2 * t ^ μ ≤ p t := fun t ht =>
    ((lt_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mp (hsub (hA₂ t ht)).1).le
  have hqup : ∀ t ∈ Ioo 0 δ', ‖q t‖ ≤ (‖Q‖ + 1) * t ^ (lam - 1) := by
    intro t ht
    have h := (hsub (hA₂ t ht)).2
    have hpos := Real.rpow_pos_of_pos ht.1 (lam - 1)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_iff₀ hpos] at h
    exact h.le
  have hnearlim := tendsto_rpow_mul_integral_Ioo hμ hlam hP hδ'0
    (hdiff.continuousOn.mono hA) (hq.mono hA) hplow hqup hphase hamplitude
  obtain ⟨η, hη, hηp⟩ := hgap δ' hδ'0
  have hfar_mem (t : ℝ) (ht : t ∈ S \ Ioo 0 δ') : η ≤ p t :=
    hηp t ht.1 (not_lt.mp fun h => ht.2 ⟨hpositive ht.1, h⟩)
  have hpnn (t : ℝ) (ht : t ∈ S) : 0 ≤ p t := by
    by_cases htA : t ∈ Ioo 0 δ'
    · exact le_trans (by have := Real.rpow_pos_of_pos htA.1 μ; positivity) (hplow t htA)
    · exact hη.le.trans (hfar_mem t ⟨ht, htA⟩)
  have hqm : AEStronglyMeasurable q (volume.restrict S) := by
    refine ((Real.continuous_exp.comp_aestronglyMeasurable (hp.const_mul x₀)).smul
      hi.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
    simp
  have hmeas (x : ℝ) : AEStronglyMeasurable (fun t => Real.exp (-x * p t) • q t)
      (volume.restrict S) :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hp.const_mul (-x))).smul hqm
  set M := ∫ t in S, ‖Real.exp (-x₀ * p t) • q t‖
  have hfar : Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) *
      ∫ t in S \ Ioo 0 δ', Real.exp (-x * p t) • q t) atTop (𝓝 0) := by
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (lam / μ) η hη).const_mul
      (M * Real.exp (x₀ * η)))
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (max x₀ 0)] with x hx
    have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
    have hbd : ‖∫ t in S \ Ioo 0 δ', Real.exp (-x * p t) • q t‖ ≤
        Real.exp (-(x - x₀) * η) * M := by
      calc _ ≤ ∫ t in S \ Ioo 0 δ', Real.exp (-(x - x₀) * η) * ‖Real.exp (-x₀ * p t) • q t‖ := by
            refine norm_integral_le_of_norm_le
              ((IntegrableOn.mono_set hi.norm sdiff_subset).const_mul _) ?_
            filter_upwards [ae_restrict_mem (hS.diff measurableSet_Ioo)] with t ht
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
            gcongr
            nlinarith [hfar_mem t ht]
        _ ≤ Real.exp (-(x - x₀) * η) * M := by
            rw [integral_const_mul]
            gcongr
            exact setIntegral_mono_set hi.norm (Eventually.of_forall fun t => norm_nonneg _)
              (Eventually.of_forall fun t (ht : t ∈ S \ Ioo 0 δ') => ht.1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
    calc _ ≤ x ^ (lam / μ) * (Real.exp (-(x - x₀) * η) * M) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hx0 _)
      _ = M * Real.exp (x₀ * η) * (x ^ (lam / μ) * Real.exp (-η * x)) := by
          rw [show -(x - x₀) * η = x₀ * η + -η * x by ring, Real.exp_add]; ring
  have hsum := hnearlim.add hfar
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max x₀ 0)] with x hx
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hint : IntegrableOn (fun t => Real.exp (-x * p t) • q t) S := by
    refine Integrable.mono' hi.norm (hmeas x) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    nlinarith [hpnn t ht]
  rw [← mul_add, ← integral_inter_add_sdiff measurableSet_Ioo hint,
    inter_eq_right.mpr (hA.trans hnear)]


end Asymptotics
