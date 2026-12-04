/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Rodrigues' criterion on finite or infinite intervals

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 9, Theorem 9.6,
equations (9.19)–(9.21). Extended-real endpoints permit finite intervals, half-lines
and the whole real line. Endpoint hypotheses are genuine limits of all polynomially
weighted derivatives, through order `n-1`, of the Rodrigues numerator.
The proof integrates by parts repeatedly; rapid decay of the lower derivatives at both ends
gives the integrability of every intermediate integrand.
-/

public noncomputable section

open Filter MeasureTheory Set Polynomial
open scoped Topology ContDiff

namespace DLMF.OrthogonalPolynomials

/-- The left half of the fundamental theorem of calculus on an interval with an
extended-real left endpoint. -/
theorem integral_left_of_hasDerivAt_of_tendsto_ereal {a : EReal} {c : ℝ} (hac : a < c)
    {f f' : ℝ → ℝ} (hderiv : ∀ x : ℝ, a < x → x ≤ c → HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' {x : ℝ | a < (x : EReal) ∧ x ≤ c})
    (hL : Tendsto f (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a)) (𝓝 0)) :
    ∫ x in {x : ℝ | a < (x : EReal) ∧ x ≤ c}, f' x = f c := by
  have hcont : Tendsto f (𝓝[≤] c) (𝓝 (f c)) :=
    (hderiv c hac le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  induction a using EReal.rec with
  | bot =>
    have hS : {x : ℝ | (⊥ : EReal) < x ∧ x ≤ c} = Iic c := by
      ext x; simp [EReal.bot_lt_coe]
    rw [hS] at hint ⊢
    have hL' : Tendsto f atBot (𝓝 0) := hL.comp (tendsto_comap_iff.mpr
      (tendsto_nhdsWithin_iff.mpr ⟨EReal.tendsto_coe_atBot,
        Eventually.of_forall fun x => EReal.bot_lt_coe x⟩))
    have := integral_Iic_of_hasDerivAt_of_tendsto hcont
      (fun x hx => hderiv x (EReal.bot_lt_coe x) (le_of_lt hx)) hint hL'
    rw [this, sub_zero]
  | coe a =>
    have hac' : a < c := EReal.coe_lt_coe_iff.mp hac
    have hS : {x : ℝ | (a : EReal) < x ∧ x ≤ c} = Ioc a c := by
      ext x; simp [EReal.coe_lt_coe_iff]
    rw [hS] at hint ⊢
    have hL' : Tendsto f (𝓝[>] a) (𝓝 0) := hL.comp (tendsto_comap_iff.mpr
      (tendsto_nhdsWithin_iff.mpr ⟨(continuous_coe_real_ereal.tendsto a).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx =>
          EReal.coe_lt_coe_iff.mpr hx⟩))
    rw [← intervalIntegral.integral_of_le hac'.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hac'
        (fun x hx => hderiv x (EReal.coe_lt_coe_iff.mpr hx.1) hx.2.le)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac'.le).mpr hint) hL'
        (hcont.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)), sub_zero]
  | top => exact absurd hac (not_lt.mpr le_top)

/-- The right half of the fundamental theorem of calculus on an interval with an
extended-real right endpoint. -/
theorem integral_right_of_hasDerivAt_of_tendsto_ereal {b : EReal} {c : ℝ} (hcb : (c : EReal) < b)
    {f f' : ℝ → ℝ} (hderiv : ∀ x : ℝ, c ≤ x → (x : EReal) < b → HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' {x : ℝ | c < x ∧ (x : EReal) < b})
    (hR : Tendsto f (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b)) (𝓝 0)) :
    ∫ x in {x : ℝ | c < x ∧ (x : EReal) < b}, f' x = -f c := by
  have hcont : Tendsto f (𝓝[≥] c) (𝓝 (f c)) :=
    (hderiv c le_rfl hcb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  induction b using EReal.rec with
  | top =>
    have hS : {x : ℝ | c < x ∧ (x : EReal) < ⊤} = Ioi c := by
      ext x; simp [EReal.coe_lt_top]
    rw [hS] at hint ⊢
    have hR' : Tendsto f atTop (𝓝 0) := hR.comp (tendsto_comap_iff.mpr
      (tendsto_nhdsWithin_iff.mpr ⟨EReal.tendsto_coe_atTop,
        Eventually.of_forall fun x => EReal.coe_lt_top x⟩))
    have := integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun x hx => hderiv x (le_of_lt hx) (EReal.coe_lt_top x)) hint hR'
    rw [this, zero_sub]
  | coe b =>
    have hcb' : c < b := EReal.coe_lt_coe_iff.mp hcb
    have hS : {x : ℝ | c < x ∧ (x : EReal) < b} = Ioo c b := by
      ext x; simp [EReal.coe_lt_coe_iff]
    rw [hS] at hint ⊢
    have hR' : Tendsto f (𝓝[<] b) (𝓝 0) := hR.comp (tendsto_comap_iff.mpr
      (tendsto_nhdsWithin_iff.mpr ⟨(continuous_coe_real_ereal.tendsto b).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx =>
          EReal.coe_lt_coe_iff.mpr hx⟩))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcb'.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hcb'
        (fun x hx => hderiv x hx.1.le (EReal.coe_lt_coe_iff.mpr hx.2))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcb'.le).mpr hint)
        (hcont.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) hR', zero_sub]
  | bot => exact absurd hcb (not_lt.mpr bot_le)

/-- The fundamental theorem of calculus on an interval with extended-real endpoints, for a
function tending to zero at both ends. -/
theorem integral_eq_zero_of_hasDerivAt_of_tendsto_ereal {a b : EReal} (hab : a < b)
    {f f' : ℝ → ℝ} (hderiv : ∀ x : ℝ, a < x → (x : EReal) < b → HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hL : Tendsto f (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a)) (𝓝 0))
    (hR : Tendsto f (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b)) (𝓝 0)) :
    ∫ x in {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}, f' x = 0 := by
  obtain ⟨c, hac, hcb⟩ := EReal.lt_iff_exists_real_btwn.mp hab
  have hU : {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} =
      {x : ℝ | a < (x : EReal) ∧ x ≤ c} ∪ {x : ℝ | c < x ∧ (x : EReal) < b} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x c with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, (EReal.coe_le_coe_iff.mpr h2).trans_lt hcb⟩
      · exact ⟨hac.trans (EReal.coe_lt_coe_iff.mpr h1), h2⟩
  have hmeas : MeasurableSet {x : ℝ | c < x ∧ (x : EReal) < b} :=
    measurableSet_Ioi.inter (measurableSet_Iio.preimage continuous_coe_real_ereal.measurable)
  have hdisj : Disjoint {x : ℝ | a < (x : EReal) ∧ x ≤ c} {x : ℝ | c < x ∧ (x : EReal) < b} :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2.1
  rw [hU] at hint
  rw [hU, setIntegral_union hdisj hmeas (hint.mono_set subset_union_left)
      (hint.mono_set subset_union_right),
    integral_left_of_hasDerivAt_of_tendsto_ereal hac (fun x h1 h2 => hderiv x h1
      ((EReal.coe_le_coe_iff.mpr h2).trans_lt hcb)) (hint.mono_set subset_union_left) hL,
    integral_right_of_hasDerivAt_of_tendsto_ereal hcb (fun x h1 h2 => hderiv x
      (hac.trans_le (EReal.coe_le_coe_iff.mpr h1)) h2) (hint.mono_set subset_union_right) hR,
    add_neg_cancel]

/-- A function continuous on an interval with extended-real endpoints and tending to zero at
both ends is bounded there. -/
theorem exists_bound_of_tendsto_ereal {a b : EReal} (hab : a < b) {G : ℝ → ℝ}
    (hcont : ContinuousOn G {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hL : Tendsto G (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a)) (𝓝 0))
    (hR : Tendsto G (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b)) (𝓝 0)) :
    ∃ M : ℝ, ∀ x : ℝ, a < (x : EReal) → (x : EReal) < b → ‖G x‖ ≤ M := by
  have hL1 := (eventually_comap.mp (hL.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))))
  have hR1 := (eventually_comap.mp (hR.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))))
  obtain ⟨u, hu, hus⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hL1
  obtain ⟨v, hv, hvs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hR1
  obtain ⟨c₁, hac₁, hc₁⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min (mem_Ioi.mp hu) hab)
  obtain ⟨c₂, hc₂, hc₂b⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hab (mem_Iio.mp hv))
  have hsub : Icc c₁ c₂ ⊆ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := fun x hx =>
    ⟨hac₁.trans_le (EReal.coe_le_coe_iff.mpr hx.1),
      (EReal.coe_le_coe_iff.mpr hx.2).trans_lt hc₂b⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨max 1 M₀, fun x hax hxb => ?_⟩
  rcases lt_or_ge x c₁ with h | h
  · have hx : (x : EReal) ∈ Ioo a u :=
      ⟨hax, (EReal.coe_lt_coe_iff.mpr h).trans_le ((lt_min_iff.mp hc₁).1.le)⟩
    exact (le_of_lt (hus hx x rfl)).trans (le_max_left _ _)
  rcases le_or_gt x c₂ with h' | h'
  · exact (hM₀ x ⟨h, h'⟩).trans (le_max_right _ _)
  · have hx : (x : EReal) ∈ Ioo v b :=
      ⟨((max_lt_iff.mp hc₂).2.trans (EReal.coe_lt_coe_iff.mpr h')), hxb⟩
    exact (le_of_lt (hvs hx x rfl)).trans (le_max_left _ _)

/-- Rapid decay at both ends of an interval with extended-real endpoints gives
integrability of every monomial multiple. -/
theorem integrableOn_pow_mul_of_tendsto_ereal {a b : EReal} (hab : a < b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hL : ∀ j : ℕ, Tendsto (fun x : ℝ => x ^ j * h x)
      (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a)) (𝓝 0))
    (hR : ∀ j : ℕ, Tendsto (fun x : ℝ => x ^ j * h x)
      (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b)) (𝓝 0)) (j : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ j * h x) {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := by
  have hG : (fun x : ℝ => (1 + x ^ 2) * (x ^ j * h x)) =
      fun x => x ^ j * h x + x ^ (j + 2) * h x := by
    funext x; ring
  obtain ⟨M, hM⟩ := exists_bound_of_tendsto_ereal hab (G := fun x => (1 + x ^ 2) * (x ^ j * h x))
    (((continuousOn_const.add (continuousOn_pow 2)).mul ((continuousOn_pow j).mul hcont)))
    (by rw [hG]; simpa using (hL j).add (hL (j + 2)))
    (by rw [hG]; simpa using (hR j).add (hR (j + 2)))
  have hS : MeasurableSet {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} :=
    measurableSet_Ioo.preimage continuous_coe_real_ereal.measurable
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul M).integrableOn)
    (((continuousOn_pow j).mul hcont).aestronglyMeasurable hS) ?_
  refine (ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hx => ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have := hM x hx.1 hx.2
  rw [norm_mul, Real.norm_of_nonneg hpos.le] at this
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact this

/-- Limits of monomial multiples give limits of polynomial multiples. -/
theorem tendsto_eval_mul_of_tendsto_pow_mul {l : Filter ℝ} {h : ℝ → ℝ}
    (H : ∀ j : ℕ, Tendsto (fun x : ℝ => x ^ j * h x) l (𝓝 0)) (q : ℝ[X]) :
    Tendsto (fun x : ℝ => q.eval x * h x) l (𝓝 0) := by
  have he : (fun x : ℝ => q.eval x * h x) =
      fun x => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (x ^ i * h x) := by
    funext x
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  simpa using tendsto_finsetSum _ fun i _ => (H i).const_mul (q.coeff i)

/-- Integrability of monomial multiples gives integrability of polynomial multiples. -/
theorem integrableOn_eval_mul_of_pow_mul {s : Set ℝ} {h : ℝ → ℝ}
    (H : ∀ j : ℕ, IntegrableOn (fun x : ℝ => x ^ j * h x) s) (q : ℝ[X]) :
    IntegrableOn (fun x : ℝ => q.eval x * h x) s := by
  have he : (fun x : ℝ => q.eval x * h x) =
      fun x => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (x ^ i * h x) := by
    funext x
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact integrable_finsetSum _ fun i _ => (H i).const_mul (q.coeff i)

/-- On an open set, iterated derivatives of a smooth function are differentiable, with the
next iterated derivative as derivative. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffOn {s : Set ℝ} (hs : IsOpen s) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F s) (h : ℕ) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (iteratedDeriv h F) (iteratedDeriv (h + 1) F x) x := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin h F s) s :=
    hF.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top h)
      hs.uniqueDiffOn
  have heq : iteratedDerivWithin h F s =ᶠ[𝓝 x] iteratedDeriv h F :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hx) (iteratedDerivWithin_of_isOpen hs)
  rw [iteratedDeriv_succ]
  exact (((hd x hx).differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq heq.symm).hasDerivAt

/-- Repeated integration by parts against the `n`-th derivative of a function whose lower
derivatives decay rapidly at both ends of an interval with extended-real endpoints. -/
theorem integral_eval_mul_iteratedDeriv_eq {a b : EReal} (hab : a < b) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}) {n : ℕ}
    (hleft : ∀ m h : ℕ, h < n → Tendsto (fun x : ℝ => x ^ m * iteratedDeriv h F x)
      (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a)) (𝓝 0))
    (hright : ∀ m h : ℕ, h < n → Tendsto (fun x : ℝ => x ^ m * iteratedDeriv h F x)
      (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b)) (𝓝 0))
    (htop : 0 < n → ∀ q : ℝ[X], IntegrableOn (fun x : ℝ => q.eval x * iteratedDeriv n F x)
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (q : ℝ[X]) {k : ℕ} (hk : k ≤ n) :
    ∫ x in {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}, q.eval x * iteratedDeriv n F x =
      (-1) ^ k * ∫ x in {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b},
        (derivative^[k] q).eval x * iteratedDeriv (n - k) F x := by
  have hS : IsOpen {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} :=
    isOpen_Ioo.preimage continuous_coe_real_ereal
  have hD (h : ℕ) {x : ℝ} (hx : a < (x : EReal) ∧ (x : EReal) < b) :=
    hasDerivAt_iteratedDeriv_of_contDiffOn hS hF h hx
  have hint (r : ℝ[X]) (h : ℕ) (hh : h ≤ n) (hn : 0 < n) : IntegrableOn
      (fun x => r.eval x * iteratedDeriv h F x) {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := by
    rcases hh.lt_or_eq with hlt | rfl
    · exact integrableOn_eval_mul_of_pow_mul (integrableOn_pow_mul_of_tendsto_ereal hab
        (fun x hx => (hD h hx).continuousAt.continuousWithinAt) (fun j => hleft j h hlt)
        (fun j => hright j h hlt)) r
    · exact htop hn r
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega)]
    obtain ⟨h, hh⟩ : ∃ h, n - k = h + 1 := ⟨n - k - 1, by omega⟩
    rw [hh, show n - (k + 1) = h by omega, Function.iterate_succ_apply']
    have h0 := integral_eq_zero_of_hasDerivAt_of_tendsto_ereal hab
      (f := fun x => (derivative^[k] q).eval x * iteratedDeriv h F x)
      (fun x h1 h2 => ((derivative^[k] q).hasDerivAt x).mul (hD h ⟨h1, h2⟩))
      ((hint _ h (by omega) (by omega)).add (hint _ (h + 1) (by omega) (by omega)))
      (tendsto_eval_mul_of_tendsto_pow_mul (fun j => hleft j h (by omega)) _)
      (tendsto_eval_mul_of_tendsto_pow_mul (fun j => hright j h (by omega)) _)
    rw [integral_add (hint _ h (by omega) (by omega)) (hint _ (h + 1) (by omega) (by omega))]
      at h0
    rw [pow_succ]
    linear_combination (-1) ^ k * h0

/-- The Rodrigues orthogonality criterion with the norm formula and explicit endpoint
limits. Duverney Theorem 9.6, equations (9.19)–(9.21). -/
theorem orthogonal_and_norm_of_rodrigues {a b : EReal} (hab : a < b)
    {w : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {p : ℕ → ℝ[X]}
    (hw : ContDiffOn ℝ ∞ w {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hwpos : ∀ x : ℝ, a < (x : EReal) → (x : EReal) < b → 0 < w x)
    (hmom : ∀ m : ℕ, IntegrableOn (fun x : ℝ => x ^ m * w x)
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n)
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hdegree : ∀ n, (p n).natDegree = n)
    (hp : ∀ (n : ℕ) (x : ℝ), a < (x : EReal) → (x : EReal) < b →
      (p n).eval x = c n * iteratedDeriv n (fun t => w t * g n t) x / w x)
    (hleft : ∀ n m h : ℕ, h < n →
      Tendsto (fun x : ℝ => x ^ m * iteratedDeriv h (fun t => w t * g n t) x)
        (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a)) (𝓝 0))
    (hright : ∀ n m h : ℕ, h < n →
      Tendsto (fun x : ℝ => x ^ m * iteratedDeriv h (fun t => w t * g n t) x)
        (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b)) (𝓝 0)) :
    (∀ m n : ℕ, m ≠ n →
      (∫ x in {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b},
        (p m).eval x * (p n).eval x * w x) = 0) ∧
      ∀ n : ℕ, (∫ x in {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b},
        (p n).eval x ^ 2 * w x) = (-1 : ℝ) ^ n * n.factorial * c n *
          (p n).leadingCoeff *
            ∫ x in {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}, w x * g n x := by
  set S := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage continuous_coe_real_ereal.measurable
  obtain ⟨c₁, hac₁, hc₁b⟩ := EReal.lt_iff_exists_real_btwn.mp hab
  obtain ⟨c₂, hc₁₂, hc₂b⟩ := EReal.lt_iff_exists_real_btwn.mp hc₁b
  have hSinf : S.Infinite := Set.Infinite.mono
    (fun x (hx : x ∈ Ioo c₁ c₂) => show x ∈ S from ⟨hac₁.trans (EReal.coe_lt_coe_iff.mpr hx.1),
      (EReal.coe_lt_coe_iff.mpr hx.2).trans hc₂b⟩) (Set.Ioo_infinite (EReal.coe_lt_coe_iff.mp hc₁₂))
  have hc (n : ℕ) (hn : 0 < n) : c n ≠ 0 := by
    intro h0
    have hz : p n = 0 := (p n).eq_zero_of_infinite_isRoot (Set.Infinite.mono
      (fun x (hx : x ∈ S) => by simp [IsRoot, hp n x hx.1 hx.2, h0]) hSinf)
    have := hdegree n
    rw [hz, natDegree_zero] at this
    omega
  -- the Rodrigues form of `p n * w`
  have hD (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ S) :
      iteratedDeriv n (fun t => w t * g n t) x = (p n).eval x * w x / c n := by
    rw [hp n x hx.1 hx.2]
    field_simp [hc n hn, (hwpos x hx.1 hx.2).ne']
  have htop (n : ℕ) (hn : 0 < n) (q : ℝ[X]) :
      IntegrableOn (fun x => q.eval x * iteratedDeriv n (fun t => w t * g n t) x) S := by
    refine (integrableOn_eval_mul_of_pow_mul hmom (q * p n * C (c n)⁻¹)).congr_fun
      (fun x hx => ?_) hSm
    simp only [hD n hn x hx, eval_mul, eval_C]
    ring
  have hkey (n : ℕ) (q : ℝ[X]) (hq : ∀ x ∈ S, q.eval x * (p n).eval x * w x =
      c n * (q.eval x * iteratedDeriv n (fun t => w t * g n t) x)) {k : ℕ} (hk : k ≤ n) :
      ∫ x in S, q.eval x * (p n).eval x * w x = c n * ((-1) ^ k * ∫ x in S,
        (derivative^[k] q).eval x * iteratedDeriv (n - k) (fun t => w t * g n t) x) := by
    rw [setIntegral_congr_fun hSm hq, integral_const_mul,
      integral_eval_mul_iteratedDeriv_eq hab ((hw.mul (hg n))) (hleft n) (hright n)
        (fun hn q => htop n hn q) q hk]
  have hq (n : ℕ) (q : ℝ[X]) (x : ℝ) (hx : x ∈ S) : q.eval x * (p n).eval x * w x =
      c n * (q.eval x * iteratedDeriv n (fun t => w t * g n t) x) := by
    rw [hp n x hx.1 hx.2]
    field_simp [(hwpos x hx.1 hx.2).ne']
  have hlt (m n : ℕ) (hmn : m < n) : ∫ x in S, (p m).eval x * (p n).eval x * w x = 0 := by
    rw [hkey n (p m) (hq n (p m)) (k := m + 1) (by omega),
      iterate_derivative_eq_zero (by rw [hdegree]; omega)]
    simp
  refine ⟨fun m n hmn => ?_, fun n => ?_⟩
  · rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt m n h
    · rw [← hlt n m h]
      exact setIntegral_congr_fun hSm fun x _ => by ring
  · have hconst (x : ℝ) : (derivative^[n] (p n)).eval x = n.factorial * (p n).leadingCoeff := by
      rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans
        (by rw [hdegree, Nat.sub_self])), eval_C, coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, leadingCoeff, hdegree, nsmul_eq_mul]
    rw [show (fun x => (p n).eval x ^ 2 * w x) = fun x => (p n).eval x * (p n).eval x * w x by
      funext x; ring, hkey n (p n) (hq n (p n)) le_rfl, Nat.sub_self]
    simp only [hconst, iteratedDeriv_zero, integral_const_mul]
    ring

end DLMF.OrthogonalPolynomials
