/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Normalized analytic coordinates at a nondegenerate saddle

Analytic phases with nonzero second derivative admit quadratic coordinates. Specifying
the first derivative fixes the inverse germ. Temme, *Special Functions* (1996),
Chapter 11, equations (11.45)–(11.58) and (11.81)–(11.83), uses these germs to define
the coefficients of uniform beta and Marcum expansions.

Mathlib's analytic Taylor factorization supplies the nonvanishing quadratic factor.
A normalized complex square root and Mathlib's analytic inverse function theorem give
existence; the analytic identity principle and the prescribed derivative fix the germ.
The quadratic-factor and square-root uniqueness lemmas hold over any complete
nontrivially normed field of characteristic zero. The normalized inverse also inherits
conjugate reflection when the phase is real on the real axis.
-/

public noncomputable section

open Filter
open scoped Topology

/-- At a critical point, an analytic scalar function has an analytic quadratic factor. -/
theorem AnalyticAt.exists_quadratic_factor_of_deriv_eq_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hd : deriv f 0 = 0) :
    ∃ H : 𝕜 → 𝕜, AnalyticAt 𝕜 H 0 ∧ H 0 = iteratedDeriv 2 f 0 / 2 ∧
      ∀ᶠ z in 𝓝 0, f z - f 0 = z ^ 2 * H z := by
  obtain ⟨R, hR, he⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 3
  refine ⟨fun z => iteratedDeriv 2 f 0 / 2 + z * R z, by fun_prop, by simp, ?_⟩
  filter_upwards [he] with z hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
    one_mul, pow_one, Nat.factorial_one, iteratedDeriv_one, hd, smul_eq_mul,
    mul_zero, add_zero, Nat.factorial_two, Nat.cast_ofNat] at hz
  linear_combination hz

/-- Two analytic square roots with the same nonzero derivative have the same germ. -/
theorem AnalyticAt.eventuallyEq_of_sq_eventuallyEq_sq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (hd : deriv f x = deriv g x) (hne : deriv f x ≠ 0)
    (he : (fun z => f z ^ 2) =ᶠ[𝓝 x] (fun z => g z ^ 2)) :
    f =ᶠ[𝓝 x] g := by
  have hfr : ∃ᶠ z in 𝓝[≠] x, f z = g z ∨ f z = -g z :=
    ((he.filter_mono nhdsWithin_le_nhds).mono fun z hz =>
      eq_or_eq_neg_of_sq_eq_sq (f z) (g z) hz).frequently
  rcases frequently_or_distrib.mp hfr with h | h
  · exact (hf.frequently_eq_iff_eventually_eq hg).mp h
  · have hh : f =ᶠ[𝓝 x] (fun z => -g z) :=
      (hf.frequently_eq_iff_eventually_eq hg.neg).mp h
    have hder := hh.deriv_eq
    simp only [← Pi.neg_def, deriv.neg, ← hd] at hder
    exact (hne (by linear_combination (1 / 2 : 𝕜) * hder)).elim

namespace Complex

/-- A nondegenerate critical point admits an analytic quadratic coordinate with derivative one. -/
theorem exists_normalized_quadratic_coordinate {F : ℂ → ℂ} {t : ℂ}
    (hF : AnalyticAt ℂ F t) (hF' : deriv F t = 0)
    (hF'' : iteratedDeriv 2 F t ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u t ∧ u t = 0 ∧ HasDerivAt u 1 t ∧
      ∀ᶠ z in 𝓝 t, F z - F t = (iteratedDeriv 2 F t / 2) * (u z) ^ 2 := by
  have hf : AnalyticAt ℂ (fun z => F (z + t)) 0 := by
    have hi : AnalyticAt ℂ (fun z : ℂ => z + t) 0 := by fun_prop
    exact hF.comp_of_eq hi (zero_add t)
  have hd : deriv (fun z => F (z + t)) 0 = 0 := by
    rw [deriv_comp_add_const, zero_add, hF']
  obtain ⟨H, hH, hH0, he⟩ := hf.exists_quadratic_factor_of_deriv_eq_zero hd
  simp only [iteratedDeriv_comp_add_const, zero_add] at hH0 he
  let c := iteratedDeriv 2 F t / 2
  have hc : c ≠ 0 := div_ne_zero hF'' (by norm_num)
  let v : ℂ → ℂ := fun z => (H (z - t) / c) ^ (1 / 2 : ℂ)
  have harg : H (t - t) / c = 1 := by rw [sub_self, hH0]; exact div_self hc
  have hv : AnalyticAt ℂ v t := by
    apply AnalyticAt.cpow
    · have hs : AnalyticAt ℂ (fun z : ℂ => z - t) t := by fun_prop
      exact (hH.comp_of_eq hs (sub_self t)).div_const
    · exact analyticAt_const
    · rw [harg]
      exact one_mem_slitPlane
  have hv0 : v t = 1 := by dsimp only [v]; rw [harg, one_cpow]
  refine ⟨fun z => (z - t) * v z,
    (analyticAt_id.sub analyticAt_const).mul hv, by simp, ?_, ?_⟩
  · simpa only [Pi.mul_def, id_eq, sub_self, zero_mul, hv0, one_mul, mul_zero, add_zero] using
      (((hasDerivAt_id t).sub_const t).mul hv.differentiableAt.hasDerivAt)
  · have ht : Tendsto (fun z : ℂ => z - t) (𝓝 t) (𝓝 0) := by
      simpa only [Pi.sub_def, id_eq, sub_self] using
        ((continuous_id.sub continuous_const : Continuous fun z : ℂ => z - t).tendsto t)
    filter_upwards [ht.eventually he] with z hz
    have hv2 : v z ^ 2 = H (z - t) / c := by
      dsimp only [v]
      simpa only [one_div, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow (H (z - t) / c)
        (n := 2) (by norm_num)
    rw [sub_add_cancel] at hz
    rw [mul_pow, hv2]
    dsimp only [c] at hc ⊢
    field_simp [hc] at *
    linear_combination hz
/-- An analytic saddle-coordinate map with a specified value and first derivative.
The phase equality is an equality of germs at the source saddle. -/
structure IsAnalyticSaddleMap (F G : ℂ → ℂ) (s₀ t₀ d : ℂ) (g : ℂ → ℂ) : Prop where
  analyticAt : AnalyticAt ℂ g s₀
  value : g s₀ = t₀
  derivative : deriv g s₀ = d
  phase : ∀ᶠ s in 𝓝 s₀, F (g s) - F t₀ = G s - G s₀

/-- The defining conditions on a normalized analytic saddle map. -/
theorem isAnalyticSaddleMap_iff (F G : ℂ → ℂ) (s₀ t₀ d : ℂ) (g : ℂ → ℂ) :
    IsAnalyticSaddleMap F G s₀ t₀ d g ↔
      AnalyticAt ℂ g s₀ ∧ g s₀ = t₀ ∧ deriv g s₀ = d ∧
        ∀ᶠ s in 𝓝 s₀, F (g s) - F t₀ = G s - G s₀ := by
  constructor
  · intro h
    exact ⟨h.analyticAt, h.value, h.derivative, h.phase⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, h₄⟩

/-- The analytic Morse coordinate with its prescribed branch exists.
Temme Chapter 11, (11.45)–(11.58). -/
theorem exists_isAnalyticSaddleMap {F G : ℂ → ℂ} {s₀ t₀ d : ℂ}
    (hF : AnalyticAt ℂ F t₀) (hG : AnalyticAt ℂ G s₀)
    (hF' : deriv F t₀ = 0) (hG' : deriv G s₀ = 0)
    (hF'' : iteratedDeriv 2 F t₀ ≠ 0) (hd : d ≠ 0)
    (hsecond : iteratedDeriv 2 F t₀ * d ^ 2 = iteratedDeriv 2 G s₀) :
    ∃ g : ℂ → ℂ, IsAnalyticSaddleMap F G s₀ t₀ d g := by
  have hG'' : iteratedDeriv 2 G s₀ ≠ 0 := by
    rw [← hsecond]
    exact mul_ne_zero hF'' (pow_ne_zero _ hd)
  obtain ⟨u, hu, hu0, hud, hue⟩ := exists_normalized_quadratic_coordinate hF hF' hF''
  obtain ⟨v, hv, hv0, hvd, hve⟩ := exists_normalized_quadratic_coordinate hG hG' hG''
  have hdu : deriv u t₀ ≠ 0 := by rw [hud.deriv]; exact one_ne_zero
  let r := hu.hasStrictDerivAt.localInverse u (deriv u t₀) t₀ hdu
  have hr : AnalyticAt ℂ r 0 := by
    simpa only [hu0] using hu.analyticAt_localInverse hdu
  have hrd : HasDerivAt r 1 0 := by
    simpa only [hud.deriv, hu0, inv_one] using
      (hu.hasStrictDerivAt.to_localInverse hdu).hasDerivAt
  have hr0 : r 0 = t₀ := by
    have he := hu.hasStrictDerivAt.eventually_left_inverse hdu
    simpa only [hu0] using he.self_of_nhds
  have hright : ∀ᶠ w in 𝓝 (0 : ℂ), u (r w) = w := by
    simpa only [hu0] using hu.hasStrictDerivAt.eventually_right_inverse hdu
  let g : ℂ → ℂ := fun z => r (d * v z)
  have harg : d * v s₀ = 0 := by rw [hv0, mul_zero]
  have hg : AnalyticAt ℂ g s₀ := hr.comp_of_eq (analyticAt_const.mul hv) harg
  have hg0 : g s₀ = t₀ := by dsimp only [g]; rw [harg, hr0]
  have hgd : HasDerivAt g d s₀ := by
    have he := hrd.comp_of_eq s₀ (hvd.const_mul d) harg.symm
    simpa only [g, Function.comp_def, mul_one, one_mul] using he
  refine ⟨g, hg, hg0, hgd.deriv, ?_⟩
  have hgt : Tendsto g (𝓝 s₀) (𝓝 t₀) := hg0 ▸ hg.continuousAt.tendsto
  have hdt : Tendsto (fun z => d * v z) (𝓝 s₀) (𝓝 (0 : ℂ)) :=
    harg ▸ (continuousAt_const.mul hv.continuousAt).tendsto
  filter_upwards [hgt.eventually hue, hdt.eventually hright, hve] with z hz hur hvz
  rw [hz, hur, hvz, mul_pow]
  linear_combination (v z ^ 2 / 2) * hsecond

/-- A canonical representative of the analytic saddle-map germ. Values outside its
neighborhood of analyticity are unspecified; all uses are through its defining germ. -/
@[expose] def analyticSaddleMap (F G : ℂ → ℂ) (s₀ t₀ d : ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsAnalyticSaddleMap F G s₀ t₀ d)

/-- The defining choice of the normalized analytic saddle-map representative. -/
theorem analyticSaddleMap_def (F G : ℂ → ℂ) (s₀ t₀ d : ℂ) :
    analyticSaddleMap F G s₀ t₀ d =
      Classical.epsilon (IsAnalyticSaddleMap F G s₀ t₀ d) := rfl

/-- The canonical saddle germ has the stated phase and branch normalization.
Temme (11.45)–(11.58). -/
theorem analyticSaddleMap_spec {F G : ℂ → ℂ} {s₀ t₀ d : ℂ}
    (hF : AnalyticAt ℂ F t₀) (hG : AnalyticAt ℂ G s₀)
    (hF' : deriv F t₀ = 0) (hG' : deriv G s₀ = 0)
    (hF'' : iteratedDeriv 2 F t₀ ≠ 0) (hd : d ≠ 0)
    (hsecond : iteratedDeriv 2 F t₀ * d ^ 2 = iteratedDeriv 2 G s₀) :
    IsAnalyticSaddleMap F G s₀ t₀ d (analyticSaddleMap F G s₀ t₀ d) := by
  exact Classical.epsilon_spec (exists_isAnalyticSaddleMap hF hG hF' hG' hF'' hd hsecond)

/-- A prescribed first derivative fixes the analytic saddle-map germ uniquely.
Temme Chapter 11 saddle substitutions. -/
theorem IsAnalyticSaddleMap.eventuallyEq {F G : ℂ → ℂ} {s₀ t₀ d : ℂ}
    {g h : ℂ → ℂ} (hg : IsAnalyticSaddleMap F G s₀ t₀ d g)
    (hh : IsAnalyticSaddleMap F G s₀ t₀ d h)
    (hF : AnalyticAt ℂ F t₀) (hF' : deriv F t₀ = 0)
    (hF'' : iteratedDeriv 2 F t₀ ≠ 0) (hd : d ≠ 0) : g =ᶠ[𝓝 s₀] h := by
  obtain ⟨u, hu, _, hud, hue⟩ := exists_normalized_quadratic_coordinate hF hF' hF''
  have hgt : Tendsto g (𝓝 s₀) (𝓝 t₀) := hg.value ▸ hg.analyticAt.continuousAt.tendsto
  have hht : Tendsto h (𝓝 s₀) (𝓝 t₀) := hh.value ▸ hh.analyticAt.continuousAt.tendsto
  have ha : AnalyticAt ℂ (fun z => u (g z)) s₀ := hu.comp_of_eq hg.analyticAt hg.value
  have hb : AnalyticAt ℂ (fun z => u (h z)) s₀ := hu.comp_of_eq hh.analyticAt hh.value
  have hda : HasDerivAt (fun z => u (g z)) d s₀ := by
    simpa only [Function.comp_def, hg.derivative, one_mul] using
      hud.comp_of_eq s₀ hg.analyticAt.differentiableAt.hasDerivAt hg.value.symm
  have hdb : HasDerivAt (fun z => u (h z)) d s₀ := by
    simpa only [Function.comp_def, hh.derivative, one_mul] using
      hud.comp_of_eq s₀ hh.analyticAt.differentiableAt.hasDerivAt hh.value.symm
  have hc : iteratedDeriv 2 F t₀ / 2 ≠ 0 := div_ne_zero hF'' (by norm_num)
  have hsq : (fun z => u (g z) ^ 2) =ᶠ[𝓝 s₀] (fun z => u (h z) ^ 2) := by
    filter_upwards [hgt.eventually hue, hht.eventually hue, hg.phase, hh.phase]
      with z he₁ he₂ h₁ h₂
    apply mul_left_cancel₀ hc
    rw [← he₁, ← he₂, h₁, h₂]
  have he := ha.eventuallyEq_of_sq_eventuallyEq_sq hb
    (hda.deriv.trans hdb.deriv.symm) (hda.deriv.trans_ne hd) hsq
  have hdu : deriv u t₀ ≠ 0 := by rw [hud.deriv]; exact one_ne_zero
  have hleft := hu.hasStrictDerivAt.eventually_left_inverse hdu
  filter_upwards [he, hgt.eventually hleft, hht.eventually hleft] with z hz hgz hhz
  rw [← hgz, hz, hhz]

open scoped ComplexConjugate

/-- An analytic complex function and its conjugate reflection have conjugate analytic germs. -/
theorem analyticAt_conj_comp_conj {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (conj ∘ g ∘ conj) (conj z) := by
  obtain ⟨R, hR, hA⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have H : DifferentiableOn ℂ (conj ∘ g ∘ conj) (Metric.ball (conj z) R) := by
    intro w hw
    have hwc : conj w ∈ Metric.ball z R := by
      rw [Metric.mem_ball, dist_eq_norm, ← conj_conj z, ← map_sub, norm_conj]
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have H' := (hA _ hwc).differentiableAt.conj_conj
    rw [conj_conj] at H'
    exact H'.differentiableWithinAt
  exact H.analyticOnNhd Metric.isOpen_ball (conj z) (Metric.mem_ball_self hR)

/-- A normalized quadratic inverse with imaginary derivative inherits reflection of the phase
around the real saddle. -/
theorem IsAnalyticSaddleMap.eventuallyEq_conj_neg {F g : ℂ → ℂ} {x α : ℝ}
    (hg : IsAnalyticSaddleMap F (fun u => -u ^ 2 / 2) 0 (x : ℂ) (I * (α : ℂ)) g)
    (hF : AnalyticAt ℂ F (x : ℂ)) (hF' : deriv F (x : ℂ) = 0)
    (hF'' : iteratedDeriv 2 F (x : ℂ) ≠ 0) (hα : α ≠ 0)
    (hconj : ∀ᶠ z in 𝓝 (x : ℂ), F (conj z) = conj (F z)) :
    g =ᶠ[𝓝 (0 : ℂ)] fun u => conj (g (conj (-u))) := by
  let g' (u : ℂ) := conj (g (conj (-u)))
  have hAn : AnalyticAt ℂ (conj ∘ g ∘ conj) 0 := by
    simpa only [map_zero] using analyticAt_conj_comp_conj hg.analyticAt
  have hAn' : AnalyticAt ℂ g' 0 :=
    hAn.comp_of_eq analyticAt_id.neg (neg_zero : -(0 : ℂ) = 0)
  have hc : Tendsto (fun u : ℂ => conj (-u)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, neg_zero] using
      (continuous_conj.comp continuous_neg).continuousAt (x := (0 : ℂ)).tendsto
  have hz : Tendsto (fun u : ℂ => g (conj (-u))) (𝓝 0) (𝓝 (x : ℂ)) := by
    simpa only [Function.comp_def, hg.value] using hg.analyticAt.continuousAt.tendsto.comp hc
  have hx : conj (F (x : ℂ)) = F (x : ℂ) := by
    simpa only [conj_ofReal] using hconj.self_of_nhds.symm
  have H' : IsAnalyticSaddleMap F (fun u => -u ^ 2 / 2) 0 (x : ℂ) (I * (α : ℂ)) g' := by
    refine ⟨hAn', ?_, ?_, ?_⟩
    · simp only [g', neg_zero, map_zero, hg.value, conj_ofReal]
    · have hD (u : ℂ) : HasDerivAt (fun z : ℂ => -z) (-1) u := (hasDerivAt_id u).neg
      have H := hAn.differentiableAt.hasDerivAt.comp_of_eq 0 (hD 0) (neg_zero : -(0 : ℂ) = 0).symm
      change deriv ((conj ∘ g ∘ conj) ∘ fun u : ℂ => -u) 0 = _
      rw [H.deriv, deriv_conj_conj]
      simp only [Function.comp_def, map_zero, hg.derivative, map_mul, conj_I, conj_ofReal]
      ring
    · filter_upwards [hc.eventually hg.phase, hz.eventually hconj] with u hu hur
      dsimp only [g']
      rw [hur, ← hx, ← map_sub, hu]
      have hzero : -(0 : ℂ) ^ 2 / 2 = 0 := by norm_num
      rw [hzero, sub_zero, sub_zero]
      have htwo : conj (2 : ℂ) = 2 := by
        simpa only [ofReal_ofNat] using conj_ofReal (2 : ℝ)
      simp [htwo]
  exact hg.eventuallyEq H' hF hF' hF'' (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hα))

/-- The normalized inverse quadratic germ `F(t(u))=F(t₀)-u²/2`.
The specified nonzero derivative selects one of the two branches. -/
@[expose] def quadraticInverse (F : ℂ → ℂ) (t₀ d : ℂ) : ℂ → ℂ :=
  analyticSaddleMap F (fun u => -u ^ 2 / 2) 0 t₀ d

/-- The quadratic inverse is the corresponding analytic saddle map. -/
theorem quadraticInverse_def (F : ℂ → ℂ) (t₀ d : ℂ) :
    quadraticInverse F t₀ d = analyticSaddleMap F (fun u => -u ^ 2 / 2) 0 t₀ d := rfl

end Complex
