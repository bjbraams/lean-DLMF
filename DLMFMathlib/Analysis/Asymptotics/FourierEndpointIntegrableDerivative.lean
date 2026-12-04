/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fourier endpoint expansions with an integrable highest derivative

Olver, *Asymptotics and Special Functions*, Chapter 3, §5,
pp. 74–76. Lower derivatives have finite endpoint limits,
while the highest derivative is only integrable and piecewise continuous.
-/

public noncomputable section

open Filter Set MeasureTheory Complex Asymptotics
open scoped Topology Real

namespace Asymptotics

/-- A function continuous on `(a, b)` with one-sided limits at the ends becomes continuous on
`[a, b]` after redefinition at the endpoints. -/
theorem continuousOn_update_update_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} {fa fb : ℂ}
    (hf : ContinuousOn f (Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 fa))
    (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) :
    ContinuousOn (Function.update (Function.update f a fa) b fb) (Icc a b) := by
  rw [continuousOn_update_iff, continuousOn_update_iff, Icc_sdiff_right, Ico_sdiff_left]
  refine ⟨⟨fun z hz => (hf.continuousAt (Ioo_mem_nhds hz.1 hz.2)).continuousWithinAt, ?_⟩, ?_⟩
  · exact fun _ => ha.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · rintro -
    refine (hb.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
    filter_upwards [Ioo_mem_nhdsLT hab] with _ hz using
      (Function.update_of_ne hz.1.ne' _ _).symm

/-- A function continuous on `(a, b)` with finite one-sided endpoint limits is integrable. -/
theorem intervalIntegrable_of_tendsto {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} {fa fb : ℂ}
    (hf : ContinuousOn f (Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 fa))
    (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  refine (((continuousOn_update_update_Icc hab hf ha hb).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self).congr_fun (fun t ht => ?_) measurableSet_Ioo
  rw [Function.update_of_ne ht.2.ne, Function.update_of_ne ht.1.ne']

/-- Fundamental theorem of calculus with endpoint limits and finitely many exceptional points. -/
theorem integral_eq_sub_of_hasDerivAt_off_finset {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    {fa fb : ℂ} (s : Finset ℝ) (hf : ContinuousOn f (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ (s : Set ℝ), HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) (ha : Tendsto f (𝓝[>] a) (𝓝 fa))
    (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) :
    ∫ t in a..b, f' t = fb - fa := by
  set F := Function.update (Function.update f a fa) b fb
  have hd' : ∀ t ∈ Ioo a b \ (s : Set ℝ), HasDerivAt F (f' t) t := fun t ht => by
    refine (hd t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with y hy
    simp only [F]
    rw [Function.update_of_ne hy.2.ne, Function.update_of_ne hy.1.ne']
  simpa [F, hab.ne, hab.ne'] using integral_eq_of_hasDerivAt_off_countable_of_le F f' hab.le
    s.countable_toSet (continuousOn_update_update_Icc hab hf ha hb) hd' hint

/-- One integration by parts against `exp (i x t)`, with endpoint limits `A`, `B` and finitely
many exceptional points. -/
theorem integral_exp_mul_eq_sub_of_hasDerivAt_off_finset {a b x : ℝ} (hab : a < b) (hx : x ≠ 0)
    {f g : ℝ → ℂ} {A B : ℂ} (s : Finset ℝ) (hf : ContinuousOn f (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ (s : Set ℝ), HasDerivAt f (g t) t)
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b)
    (ha : Tendsto f (𝓝[>] a) (𝓝 A)) (hb : Tendsto f (𝓝[<] b) (𝓝 B)) :
    ∫ t in a..b, exp (I * x * t) * f t =
      (exp (I * x * b) * B - exp (I * x * a) * A) / (I * x) -
        1 / (I * x) * ∫ t in a..b, exp (I * x * t) * g t := by
  have hc : Continuous fun t : ℝ => exp (I * x * t) := by fun_prop
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (I * x * t)) (exp (I * x * t) * (I * x)) t :=
    fun t => by
      have := (((hasDerivAt_id (t : ℂ)).const_mul (I * x)).cexp).comp_ofReal
      simpa using this
  have i1 : IntervalIntegrable (fun t => exp (I * x * t) * f t) volume a b :=
    hfi.continuousOn_mul hc.continuousOn
  have i2 : IntervalIntegrable (fun t => exp (I * x * t) * g t) volume a b :=
    hgi.continuousOn_mul hc.continuousOn
  have h := integral_eq_sub_of_hasDerivAt_off_finset (f := fun t => exp (I * x * t) * f t)
    (f' := fun t => I * x * (exp (I * x * t) * f t) + exp (I * x * t) * g t) hab s
    (hc.continuousOn.mul hf) (fun t ht => by
      convert (he t).mul (hd t ht) using 1; ring)
    ((i1.const_mul (I * x)).add i2)
    (((hc.tendsto a).mono_left nhdsWithin_le_nhds).mul ha)
    (((hc.tendsto b).mono_left nhdsWithin_le_nhds).mul hb)
  rw [intervalIntegral.integral_add (i1.const_mul _) i2, intervalIntegral.integral_const_mul] at h
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  rw [← h]
  field_simp
  ring

/-- Riemann–Lebesgue lemma on a bounded interval (the integral is zero when not integrable). -/
theorem tendsto_integral_exp_mul_Ioc {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ => ∫ t in a..b, exp (I * x * t) * f t) atTop (𝓝 0) := by
  have hmap : Tendsto (fun x : ℝ => -x / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact ((Ioc a b).indicator f)).comp
    hmap).congr fun x => ?_
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ Ioc a b
  · simp only [indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  · simp [indicator_of_notMem hv]

/-- Riemann–Lebesgue lemma on a half-line (the integral is zero when not integrable). -/
theorem tendsto_integral_exp_mul_Ioi (a : ℝ) (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ => ∫ t in Ioi a, exp (I * x * t) * f t) atTop (𝓝 0) := by
  have hmap : Tendsto (fun x : ℝ => -x / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact ((Ioi a).indicator f)).comp
    hmap).congr fun x => ?_
  simp only [Function.comp_apply]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ Ioi a
  · simp only [indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  · simp [indicator_of_notMem hv]

/-- Exact finite-endpoint expansion and little-oh remainder under an integrable highest
piecewise continuous derivative. Olver, Chapter 3, §5. -/
theorem fourier_endpoint_expansion_of_integrable_highestDerivative
    {a b : ℝ} (hab : a < b) (D : ℕ → ℝ → ℂ) (N : ℕ)
    (singular : Finset ℝ)
    (hc : ∀ k < N, ContinuousOn (D k) (Ioo a b))
    (hcN : ContinuousOn (D N) (Ioo a b \ (singular : Set ℝ)))
    (hd : ∀ k < N, ∀ t ∈ Ioo a b \ (singular : Set ℝ),
      HasDerivAt (D k) (D (k + 1) t) t)
    (hi : IntegrableOn (D N) (Ioo a b)) (A B : ℕ → ℂ)
    (hA : ∀ k < N, Tendsto (D k) (𝓝[>] a) (𝓝 (A k)))
    (hB : ∀ k < N, Tendsto (D k) (𝓝[<] b) (𝓝 (B k))) :
    (∀ x : ℝ, x ≠ 0 → (∫ t in a..b, exp (I * x * t) * D 0 t) =
      (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
        (exp (I * x * b) * B k - exp (I * x * a) * A k)) +
      (-1 : ℂ) ^ N / (I * x) ^ N * ∫ t in a..b, exp (I * x * t) * D N t) ∧
    (fun x : ℝ => (∫ t in a..b, exp (I * x * t) * D 0 t) -
      ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
        (exp (I * x * b) * B k - exp (I * x * a) * A k))
      =o[atTop] (fun x : ℝ => x⁻¹ ^ N) := by
  have hint : ∀ j ≤ N, IntervalIntegrable (D j) volume a b := fun j hj => by
    rcases hj.lt_or_eq with h | rfl
    · exact intervalIntegrable_of_tendsto hab (hc j h) (hA j h) (hB j h)
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]; exact hi
  have hstep : ∀ n ≤ N, ∀ x : ℝ, x ≠ 0 → (∫ t in a..b, exp (I * x * t) * D 0 t) =
      (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
        (exp (I * x * b) * B k - exp (I * x * a) * A k)) +
      (-1 : ℂ) ^ n / (I * x) ^ n * ∫ t in a..b, exp (I * x * t) * D n t := by
    intro n
    induction n with
    | zero => intro _ x _; simp
    | succ n ih =>
      intro hn x hx
      rw [ih (by omega) x hx, Finset.sum_range_succ,
        integral_exp_mul_eq_sub_of_hasDerivAt_off_finset hab hx singular (hc n (by omega))
          (hd n (by omega)) (hint n (by omega)) (hint (n + 1) hn) (hA n (by omega))
          (hB n (by omega))]
      ring
  refine ⟨fun x hx => hstep N le_rfl x hx, ?_⟩
  have hJ : (fun x : ℝ => ∫ t in a..b, exp (I * x * t) * D N t) =o[atTop]
      (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_integral_exp_mul_Ioc hab.le _)
  have hc' : (fun x : ℝ => (-1 : ℂ) ^ N / (I * x) ^ N) =O[atTop] (fun x : ℝ => x⁻¹ ^ N) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp [norm_pow, norm_inv]
  refine (hc'.mul_isLittleO hJ).congr' ?_ (by simp)
  filter_upwards [eventually_ne_atTop 0] with x hx
  rw [hstep N le_rfl x hx]
  ring

/-- The half-line endpoint expansion preserves an ordinary conditional cutoff integral.
Olver, Chapter 3, §5. No absolute integrability of lower derivatives is
assumed. Their endpoint contributions at infinity vanish by explicit hypotheses. -/
theorem exists_fourier_halfLine_expansion_of_integrable_highestDerivative
    (a : ℝ) (D : ℕ → ℝ → ℂ) (N : ℕ) (singular : Finset ℝ)
    (hc : ∀ k < N, ContinuousOn (D k) (Ioi a))
    (hcN : ContinuousOn (D N) (Ioi a \ (singular : Set ℝ)))
    (hd : ∀ k < N, ∀ t ∈ Ioi a \ (singular : Set ℝ),
      HasDerivAt (D k) (D (k + 1) t) t)
    (hi : IntegrableOn (D N) (Ioi a)) (A : ℕ → ℂ)
    (hA : ∀ k < N, Tendsto (D k) (𝓝[>] a) (𝓝 (A k)))
    (hinfty : ∀ k < N, Tendsto (D k) atTop (𝓝 0)) :
    ∃ F : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → Tendsto (fun T : ℝ =>
        ∫ t in a..T, exp (I * x * t) * D 0 t) atTop (𝓝 (F x))) ∧
      (fun x : ℝ => F x + ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k / (I * x) ^ (k + 1) * exp (I * x * a) * A k)
        =o[atTop] (fun x : ℝ => x⁻¹ ^ N) := by
  refine ⟨fun x => -(∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k / (I * x) ^ (k + 1) * exp (I * x * a) * A k) +
      (-1 : ℂ) ^ N / (I * x) ^ N * ∫ t in Ioi a, exp (I * x * t) * D N t, fun x hx => ?_, ?_⟩
  · have hfin : ∀ T, a < T → (∫ t in a..T, exp (I * x * t) * D 0 t) =
        (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
          (exp (I * x * T) * D k T - exp (I * x * a) * A k)) +
        (-1 : ℂ) ^ N / (I * x) ^ N * ∫ t in a..T, exp (I * x * t) * D N t := fun T hT =>
      (fourier_endpoint_expansion_of_integrable_highestDerivative hT D N singular
        (fun k hk => (hc k hk).mono Ioo_subset_Ioi_self)
        ((hcN.mono (sdiff_subset_sdiff_left Ioo_subset_Ioi_self)))
        (fun k hk t ht => hd k hk t ⟨ht.1.1, ht.2⟩) (hi.mono_set Ioo_subset_Ioi_self) A
        (fun k => D k T) hA (fun k hk => ((hc k hk).continuousAt
          (Ioi_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds)).1 x hx.ne'
    have hc0 : Continuous fun t : ℝ => exp (I * x * t) := by fun_prop
    have hbd : ∀ k < N, Tendsto (fun T : ℝ => exp (I * x * T) * D k T) atTop (𝓝 0) :=
      fun k hk => by
        refine squeeze_zero_norm (fun T => (?_ : _ ≤ ‖D k T‖)) (by simpa using (hinfty k hk).norm)
        rw [norm_mul, norm_exp]
        simp
    have hlim : Tendsto (fun T : ℝ => (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
        (exp (I * x * T) * D k T - exp (I * x * a) * A k)) +
        (-1 : ℂ) ^ N / (I * x) ^ N * ∫ t in a..T, exp (I * x * t) * D N t) atTop
        (𝓝 ((∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
          (0 - exp (I * x * a) * A k)) +
          (-1 : ℂ) ^ N / (I * x) ^ N * ∫ t in Ioi a, exp (I * x * t) * D N t)) := by
      refine (tendsto_finsetSum _ fun k hk => ?_).add (tendsto_const_nhds.mul ?_)
      · exact tendsto_const_nhds.mul ((hbd k (Finset.mem_range.mp hk)).sub tendsto_const_nhds)
      · refine intervalIntegral_tendsto_integral_Ioi a (Integrable.mono' hi.norm
          (hc0.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_) tendsto_id
        refine Eventually.of_forall fun t => le_of_eq ?_
        rw [norm_mul, norm_exp]
        simp
    have hval : (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) *
          (0 - exp (I * x * a) * A k)) =
        -(∑ k ∈ Finset.range N, (-1 : ℂ) ^ k / (I * x) ^ (k + 1) * exp (I * x * a) * A k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop a] with T hT using (hfin T hT).symm
  · have hJ : (fun x : ℝ => ∫ t in Ioi a, exp (I * x * t) * D N t) =o[atTop]
        (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr (tendsto_integral_exp_mul_Ioi a _)
    have hc' : (fun x : ℝ => (-1 : ℂ) ^ N / (I * x) ^ N) =O[atTop]
        (fun x : ℝ => x⁻¹ ^ N) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      simp [norm_pow, norm_inv]
    refine (hc'.mul_isLittleO hJ).congr (fun x => ?_) (fun x => by simp)
    ring

end Asymptotics
