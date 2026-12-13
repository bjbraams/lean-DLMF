/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic
public import DLMF.AsymptoticApproximations.Distributional.MellinExpansion
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Regularization of Mellin convolution integrals (DLMF §2.6(iv))

Expansions of Mellin convolution integrals `I(x) = ∫₀^∞ f(t) h(xt) dt` by regularization: the
product expansion of `f(t) h(xt)`, the regularized value of `∫₀^∞ t^λ dt`, and the
identification of the continued Mellin transform with the Mellin transform of the remainder.

## Main results

* `mul_comp_mul_eq_expansion`: the product expansion 2.6.57.
* `regularized_integral_rpow_eq_zero`: the regularization 2.6.59 of `∫₀^∞ t^λ dt`.
* `mellin_continuation_eq_mellin_remainder` (with the companion
  `mellin_continuation_eq_mellin_remainder'`), `mellinConvolutionIntegral_eq`: DLMF 2.6.60,
  2.6.62.
-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-! ### §2.6(iv) Regularization -/

/-- DLMF 2.6.59: the regularized value `∫₀^∞ t^λ dt = 0`. The integral splits as
`∫₀^1 t^λ dt = 1/(λ+1)` (convergent for `ℜλ > -1`) and `∫₁^∞ t^λ dt = -1/(λ+1)` (convergent
for `ℜλ < -1`); the analytic continuations of the two halves to `λ ≠ -1` cancel. -/
@[dlmf 2.6.E59]
theorem regularized_integral_rpow_eq_zero :
    (∀ lam : ℂ, -1 < lam.re → ∫ t in (0 : ℝ)..1, (t : ℂ) ^ lam = 1 / (lam + 1)) ∧
      (∀ lam : ℂ, lam.re < -1 → ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ lam = -1 / (lam + 1)) ∧
      ∀ lam : ℂ, 1 / (lam + 1) + -1 / (lam + 1) = 0 := by
  refine ⟨fun lam hlam => ?_, fun lam hlam => ?_, fun lam => by ring⟩
  · have hne : lam + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [integral_cpow (Or.inl hlam)]
    have h0 : (0 : ℂ) ^ (lam + 1) = 0 := by
      rw [Complex.zero_cpow hne]
    simp [h0]
  · rw [integral_Ioi_cpow_of_lt hlam one_pos]
    simp

/-! ### Proof of DLMF 2.6.60 -/
/-- Restricting a convergent Mellin integral to a measurable set. -/
private lemma mellinConvergent_indicator {g : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) {s : ℂ}
    (hg : MellinConvergent g s) : MellinConvergent (S.indicator g) s := by
  have h : (fun t : ℝ => (t : ℂ) ^ (s - 1) • S.indicator g t) =
      S.indicator (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t) := by
    funext t
    by_cases ht : t ∈ S <;> simp [ht]
  unfold MellinConvergent
  rw [h]
  exact hg.indicator hS

/-- Comparison of Mellin integrals of a function supported in `S`: if `|t^{s'-s}| ≤ 1` on `S`,
convergence at `s` implies convergence at `s'`. -/
private lemma mellinConvergent_indicator_mono {g : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    {s s' : ℂ} (hg : MellinConvergent (S.indicator g) s)
    (hb : ∀ t ∈ S, 0 < t → ‖(t : ℂ) ^ (s' - s)‖ ≤ 1) :
    MellinConvergent (S.indicator g) s' := by
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (s' - 1) • S.indicator g t)
      (fun t : ℝ => S.indicator (fun t : ℝ => (t : ℂ) ^ (s' - s)) t *
        ((t : ℂ) ^ (s - 1) • S.indicator g t)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    by_cases htS : t ∈ S
    · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      simp only [indicator_of_mem htS, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ ht0]
      ring_nf
    · simp [htS]
  unfold MellinConvergent at hg ⊢
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  refine Integrable.bdd_mul (c := 1) hg ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).indicator hS
    · exact fun t ht => (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (ne_of_gt ht))).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS]; exact hb t htS ht
    · simp [htS]

/-- The Mellin transform of `t^c` on `(1, ∞)` is `-1/(s+c)` for `ℜ(s+c) < 0`. -/
lemma hasMellin_cpow_Ioi_one (c : ℂ) {s : ℂ} (hs : (s + c).re < 0) :
    HasMellin ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ c) s (-1 / (s + c)) := by
  have hre : (s - 1 + c).re < -1 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hs ⊢; linarith
  have hint := integrableOn_Ioi_cpow_of_lt hre one_pos
  have heq : EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ c) t)
      ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ (s - 1 + c)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    by_cases h1 : t ∈ Set.Ioi 1
    · simp only [indicator_of_mem h1, smul_eq_mul, Complex.cpow_add _ _ ht0]
    · simp [h1]
  have hconv : MellinConvergent ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ c) s :=
    IntegrableOn.congr_fun ((integrable_indicator_iff measurableSet_Ioi).2 hint).integrableOn
      heq.symm measurableSet_Ioi
  refine ⟨hconv, ?_⟩
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi zero_le_one), integral_Ioi_cpow_of_lt hre one_pos]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  ring_nf

/-- Mellin transforms of finite sums. -/
private lemma hasMellin_finsetSum {ι : Type*} (u : Finset ι) {F : ι → ℝ → ℂ} {m : ι → ℂ} {s : ℂ}
    (h : ∀ j ∈ u, HasMellin (F j) s (m j)) :
    HasMellin (fun t => ∑ j ∈ u, F j t) s (∑ j ∈ u, m j) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨by simp [MellinConvergent], by simp [mellin]⟩
  | insert i u hi ih =>
    have hi' := h i (mem_insert_self i u)
    have hu := ih fun j hj => h j (mem_insert_of_mem hj)
    have hadd := hasMellin_add hi'.1 hu.1
    simp only [sum_insert hi]
    rw [hi'.2, hu.2] at hadd
    exact hadd

/-- A constant multiple of a Mellin transform; nothing is needed when the constant is zero. -/
lemma hasMellin_const_mul {g : ℝ → ℂ} {a m s : ℂ} (h : a ≠ 0 → HasMellin g s m) :
    HasMellin (fun t => a * g t) s (a * m) := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨by simp [MellinConvergent], by simp [mellin]⟩
  · simpa only [smul_eq_mul, (h ha).2] using hasMellin_const_smul (h ha).1 a

/-- `t^p = O(t^q)` as `t → 0+` for `q ≤ p`. -/
private lemma rpow_isBigO_rpow_nhdsGT {p q : ℝ} (hqp : q ≤ p) :
    (fun t : ℝ => ((t ^ p : ℝ) : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ q := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hqp

/-- On a set of positive reals, the remainder `f - ∑ aⱼ t^{j+α-1}` restricted to `S` is the
restriction of `f` minus the restricted complex powers. -/
private lemma indicator_remainder_eq {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ} {S : Set ℝ}
    (hS : S ⊆ Set.Ioi 0) :
    S.indicator (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) =
      fun t => S.indicator f t - ∑ j ∈ range n,
        a j * S.indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t := by
  funext t
  by_cases ht : t ∈ S
  · have ht0 : (0 : ℝ) ≤ t := (hS ht).le
    simp only [indicator_of_mem ht]
    refine congrArg (f t - ·) (sum_congr rfl fun j _ => ?_)
    rw [Complex.ofReal_cpow ht0]
    congr 2
    push_cast
    ring
  · simp [ht]

/-- If the Mellin integral of `f` converges at `w` and `f(t) = ∑_{j<n} aⱼ t^{j+α-1} + O(t^{n+α-1})`
as `t → 0+`, then `ℜw > 1 - j - α` for every `j < n` with `aⱼ ≠ 0`: the leading nonzero power
must be integrable against `t^{w-1}` at `0`. -/
private lemma re_gt_of_mellinConvergent {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ}
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {w : ℂ} (hw : MellinConvergent f w) {j : ℕ} (hj : j < n) (ha : a j ≠ 0) :
    1 - j - α < w.re := by
  classical
  have hex : ∃ k, k < n ∧ a k ≠ 0 := ⟨j, hj, ha⟩
  set k := Nat.find hex
  have hk : k < n ∧ a k ≠ 0 := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex ⟨hj, ha⟩
  have hlt : ∀ i < k, a i = 0 := fun i hi => by
    have := Nat.find_min hex hi
    by_contra h
    exact this ⟨hi.trans hk.1, h⟩
  suffices h : 1 - k - α < w.re by
    have : (k : ℝ) ≤ j := by exact_mod_cast hkj
    linarith
  set e : ℝ := (k : ℝ) + α - 1 with he
  set A := a k
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hk.2
  -- the remainder after the leading term is `O(t^{e+1})`
  have hR : (fun t : ℝ => f t - A * ((t ^ e : ℝ) : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ (e + 1) := by
    have hsplit : (fun t : ℝ => f t - A * ((t ^ e : ℝ) : ℂ)) = fun t =>
        (f t - ∑ i ∈ range n, a i * ((t ^ ((i : ℝ) + α - 1) : ℝ) : ℂ)) +
          ∑ i ∈ (range n).erase k, a i * ((t ^ ((i : ℝ) + α - 1) : ℝ) : ℂ) := by
      funext t
      rw [← add_sum_erase _ _ (mem_range.2 hk.1)]
      ring
    rw [hsplit]
    refine IsBigO.add (hfn.trans ?_) (IsBigO.fun_sum fun i hi => ?_)
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), one_mul]
      refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ?_
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.1
      linarith
    · obtain ⟨hik, -⟩ := mem_erase.1 hi
      rcases lt_or_gt_of_ne hik with hlt' | hgt
      · simp only [hlt i hlt', zero_mul]; exact isBigO_zero _ _
      · refine (rpow_isBigO_rpow_nhdsGT ?_).const_mul_left (a i)
        have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        linarith
  obtain ⟨C, hC, hCb⟩ := hR.exists_pos
  have hev := hCb.bound
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set δ := min u (min 1 (‖A‖ / (2 * C)))
  have hδ0 : 0 < δ := lt_min hu (lt_min one_pos (by positivity))
  -- lower bound `‖f t‖ ≥ ‖A‖ t^e / 2` on `(0, δ)`
  have hlow : ∀ t ∈ Ioo 0 δ, ‖A‖ / 2 * t ^ e ≤ ‖f t‖ := by
    intro t ht
    have htu : t ∈ Ioo 0 u := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have h1 := hus htu
    simp only [Set.mem_ofPred_eq] at h1
    have ht1 : t ≤ ‖A‖ / (2 * C) := ht.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hte : 0 ≤ t ^ e := Real.rpow_nonneg ht.1.le _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_add ht.1, Real.rpow_one]
      at h1
    have hnA : ‖A * ((t ^ e : ℝ) : ℂ)‖ = ‖A‖ * t ^ e := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hte]
    have htri := norm_sub_norm_le (A * ((t ^ e : ℝ) : ℂ)) (A * ((t ^ e : ℝ) : ℂ) - f t)
    rw [sub_sub_cancel, hnA, norm_sub_rev] at htri
    have hCt : C * (t ^ e * t) ≤ ‖A‖ / 2 * t ^ e := by
      have : C * t ≤ ‖A‖ / 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)] at ht1
        linarith
      nlinarith
    linarith
  -- integrability of `t^{e + ℜw - 1}` on `(0, δ)`
  have hint : IntegrableOn (fun t : ℝ => t ^ (e + w.re - 1)) (Ioo 0 δ) := by
    have hw' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • f t) (Ioo 0 δ) :=
      hw.mono_set Ioo_subset_Ioi_self
    refine Integrable.mono' (hw'.norm.const_mul (2 / ‖A‖)) ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne')).continuousWithinAt)
        measurableSet_Ioo)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      have h1 := hlow t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp only [Complex.sub_re, Complex.one_re]
      have hpow : t ^ (e + w.re - 1) = t ^ (w.re - 1) * t ^ e := by
        rw [← Real.rpow_add ht.1]; ring_nf
      rw [hpow]
      have hp : 0 ≤ t ^ (w.re - 1) := Real.rpow_nonneg ht.1.le _
      have := mul_le_mul_of_nonneg_left h1 hp
      calc t ^ (w.re - 1) * t ^ e = 2 / ‖A‖ * (t ^ (w.re - 1) * (‖A‖ / 2 * t ^ e)) := by
            field_simp
        _ ≤ 2 / ‖A‖ * (t ^ (w.re - 1) * ‖f t‖) := by gcongr
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ0).1 hint
  rw [he] at this
  linarith

/-- Splitting a convergent Mellin integral at `t = 1`. -/
private lemma mellin_eq_indicator_Ioc_add_indicator_Ioi {g : ℝ → ℂ} {s : ℂ}
    (hg : MellinConvergent g s) :
    mellin g s = mellin ((Set.Ioc 0 1).indicator g) s + mellin ((Set.Ioi 1).indicator g) s := by
  unfold mellin
  rw [← integral_add (mellinConvergent_indicator measurableSet_Ioc hg)
    (mellinConvergent_indicator measurableSet_Ioi hg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Set.Ioc 0 1 := ⟨ht, h1⟩
    have hn : t ∉ Set.Ioi 1 := fun h => (not_lt.2 h1) h
    simp [indicator_of_mem hm, indicator_of_notMem hn]
  · have hm : t ∉ Set.Ioc 0 1 := fun h => h1 h.2
    have hn : t ∈ Set.Ioi 1 := lt_of_not_ge h1
    simp [indicator_of_mem hn, indicator_of_notMem hm]

/-- Clearing the denominators of `∑ aₖ/(w + cₖ)` by the product of the `w + cⱼ`. -/
private lemma prod_mul_sum_div_eq {n : ℕ} {a c : ℕ → ℂ} {w : ℂ} (hw : ∀ j ∈ range n, w + c j ≠ 0) :
    (∏ j ∈ range n, (w + c j)) * ∑ k ∈ range n, a k * (1 / (w + c k)) =
      ∑ k ∈ range n, a k * ∏ j ∈ (range n).erase k, (w + c j) := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_prod_erase _ _ hk]
  field_simp [hw k hk]

/-- The restriction to `(0, 1]` of the remainder `f - ∑ aⱼ t^{j+α-1}` has a convergent Mellin
integral wherever `f` has, with the principal parts `aⱼ/(w + j + α - 1)` split off. -/
private lemma hasMellin_indicator_Ioc_remainder {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ}
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {w : ℂ} (hw : MellinConvergent f w) :
    HasMellin ((Set.Ioc 0 1).indicator
        (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))) w
      (mellin ((Set.Ioc 0 1).indicator f) w -
        ∑ j ∈ range n, a j * (1 / (w + ((j : ℂ) + α - 1)))) := by
  rw [indicator_remainder_eq Set.Ioc_subset_Ioi_self]
  have h2 : HasMellin (fun t => ∑ j ∈ range n,
      a j * (Set.Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t) w
      (∑ j ∈ range n, a j * (1 / (w + ((j : ℂ) + α - 1)))) := by
    refine hasMellin_finsetSum _ fun j hj => hasMellin_const_mul fun ha => ?_
    refine hasMellin_cpow_Ioc _ ?_
    have := re_gt_of_mellinConvergent hfn hw (mem_range.1 hj) ha
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re]
    linarith
  have h := hasMellin_sub (mellinConvergent_indicator (S := Set.Ioc 0 1) measurableSet_Ioc hw) h2.1
  rw [h2.2] at h
  exact h

/-- At a point `z` with `ℜz < 2 - n - α` where the Mellin integral of the remainder converges,
the restriction of `f` to `(1, ∞)` has a convergent Mellin integral, and the powers contribute
`-aⱼ/(z + j + α - 1)`. -/
private lemma hasMellin_indicator_Ioi_of_remainder {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ} {z : ℂ}
    (hz2 : z.re < 2 - n - α)
    (hconv : MellinConvergent
      (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z) :
    HasMellin ((Set.Ioi 1).indicator f) z
      (mellin ((Set.Ioi 1).indicator
          (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))) z +
        ∑ j ∈ range n, a j * (-1 / (z + ((j : ℂ) + α - 1)))) := by
  have heq := indicator_remainder_eq (f := f) (a := a) (α := α) (n := n)
    (Set.Ioi_subset_Ioi zero_le_one)
  have hf : (Set.Ioi 1).indicator f = fun t =>
      (Set.Ioi 1).indicator
        (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) t +
      ∑ j ∈ range n, a j * (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t := by
    rw [heq]; funext t; ring
  have h2 : HasMellin (fun t => ∑ j ∈ range n,
      a j * (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t) z
      (∑ j ∈ range n, a j * (-1 / (z + ((j : ℂ) + α - 1)))) := by
    refine hasMellin_finsetSum _ fun j hj => hasMellin_const_mul fun _ => ?_
    refine hasMellin_cpow_Ioi_one _ ?_
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re]
    linarith
  have h := hasMellin_add (mellinConvergent_indicator (S := Set.Ioi 1) measurableSet_Ioi hconv) h2.1
  rw [h2.2] at h
  rw [hf]
  exact h

/-- Mellin convergence of a function supported in `(0, 1]` propagates to the right: convergence
at `s₀` implies convergence at every `s` with `ℜs₀ ≤ ℜs`. -/
private lemma mellinConvergent_indicator_Ioc_of_re_le {g : ℝ → ℂ} {s₀ s : ℂ}
    (hg : MellinConvergent ((Set.Ioc 0 1).indicator g) s₀) (hs : s₀.re ≤ s.re) :
    MellinConvergent ((Set.Ioc 0 1).indicator g) s := by
  refine mellinConvergent_indicator_mono measurableSet_Ioc hg fun t ht ht0 => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  refine Real.rpow_le_one ht0.le ht.2 ?_
  simp only [Complex.sub_re]
  linarith

/-- Mellin convergence of a function supported in `(1, ∞)` propagates to the left: convergence
at `s₀` implies convergence at every `s` with `ℜs ≤ ℜs₀`. -/
private lemma mellinConvergent_indicator_Ioi_one_of_re_le {g : ℝ → ℂ} {s₀ s : ℂ}
    (hg : MellinConvergent ((Set.Ioi 1).indicator g) s₀) (hs : s.re ≤ s₀.re) :
    MellinConvergent ((Set.Ioi 1).indicator g) s := by
  refine mellinConvergent_indicator_mono measurableSet_Ioi hg fun t ht ht0 => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  refine Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) ?_
  simp only [Complex.sub_re]
  linarith

/-- If `g` is integrable on `(0, 1]` and `g(t) = O(t^e)` as `t → 0+`, then the restriction of
`g` to `(0, 1]` has a convergent Mellin integral at every `s` with `ℜs > -e`. -/
private lemma mellinConvergent_indicator_Ioc_of_isBigO {g : ℝ → ℂ} {e : ℝ} {s : ℂ}
    (hint : IntegrableOn g (Ioc 0 1)) (hg : g =O[𝓝[>] 0] fun t : ℝ => t ^ e)
    (hs : -e < s.re) : MellinConvergent ((Set.Ioc 0 1).indicator g) s := by
  have hI := ((integrable_indicator_iff measurableSet_Ioc).2 hint).locallyIntegrable
  refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := -e)
    (hI.locallyIntegrableOn _) ?_ (by linarith) ?_ hs
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_notMem (s := Set.Ioc 0 1)
      (fun h : t ∈ Set.Ioc (0 : ℝ) 1 => (not_le.2 ht) h.2) g).symm
  · refine hg.congr' ?_ (Eventually.of_forall fun t => by simp only [neg_neg])
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact (indicator_of_mem (s := Set.Ioc 0 1)
      (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩) g).symm

/-- The Mellin transform of a function supported in `(1, ∞)` is continuous on the half-plane
`ℜs ≤ σ` when the Mellin integral converges there. -/
private lemma continuousOn_mellin_indicator_Ioi_one {g : ℝ → ℂ} {σ : ℝ}
    (hconv : ∀ s : ℂ, s.re ≤ σ → MellinConvergent ((Set.Ioi 1).indicator g) s) :
    ContinuousOn (mellin ((Set.Ioi 1).indicator g)) {s : ℂ | s.re ≤ σ} := by
  refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi 0))
    (F := fun s (t : ℝ) => (t : ℂ) ^ (s - 1) • (Set.Ioi 1).indicator g t)
    (bound := fun t : ℝ => ‖(t : ℂ) ^ ((σ : ℂ) - 1) • (Set.Ioi 1).indicator g t‖)
    (fun s hs => (hconv s hs).aestronglyMeasurable) (fun s hs => ?_)
    (hconv σ (by simp)).norm ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    by_cases h1 : t ∈ Set.Ioi 1
    · have ht' : (0 : ℝ) < t := ht
      rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht',
        Complex.norm_cpow_eq_rpow_re_of_pos ht']
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) ?_)
        (norm_nonneg _)
      have hs2 : s.re ≤ σ := hs
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith
    · simp [indicator_of_notMem h1]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    exact (((continuous_id.sub continuous_const).const_cpow (Or.inl ht0)).smul
      continuous_const).continuousOn

/-- Identity principle on a convex domain with a boundary limit: let `U` be open and convex, `F`
holomorphic on `U`, `G₁` holomorphic on `ρ < ℜs < σ + 1`, and `G₂` holomorphic on
`ρ - 1 < ℜs < σ` and continuous on `ℜs ≤ σ`. If `F = G₁ + G₂` frequently near a point `v ∈ U`
with `ρ < ℜv < σ`, then `F z = G₁ z + G₂ z` at every `z ∈ U` with `ρ < ℜz ≤ σ`. -/
private lemma eq_add_of_frequently_eq_of_convex {F G₁ G₂ : ℂ → ℂ} {U : Set ℂ} {ρ σ : ℝ}
    {v z : ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U) (hF : DifferentiableOn ℂ F U)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | ρ < s.re ∧ s.re < σ + 1})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | ρ - 1 < s.re ∧ s.re < σ})
    (hG₂c : ContinuousOn G₂ {s : ℂ | s.re ≤ σ})
    (hv : v ∈ U) (hvρ : ρ < v.re) (hvσ : v.re < σ)
    (hfreq : ∃ᶠ w in 𝓝[≠] v, F w = G₁ w + G₂ w)
    (hz : z ∈ U) (hzρ : ρ < z.re) (hzσ : z.re ≤ σ) :
    F z = G₁ z + G₂ z := by
  set D : Set ℂ := U ∩ {w : ℂ | ρ < w.re ∧ w.re < σ}
  have hDo : IsOpen D := hUo.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const))
  have hEq : EqOn F (fun w => G₁ w + G₂ w) D := by
    have hA1 : AnalyticOnNhd ℂ F D := (hF.mono inter_subset_left).analyticOnNhd hDo
    have hA2 : AnalyticOnNhd ℂ (fun w => G₁ w + G₂ w) D := by
      refine DifferentiableOn.analyticOnNhd ((hG₁.mono ?_).add (hG₂.mono ?_)) hDo
      · intro w hw; exact ⟨hw.2.1, by linarith [hw.2.2]⟩
      · intro w hw; exact ⟨by linarith [hw.2.1], hw.2.2⟩
    have hconvD : Convex ℝ D :=
      hUc.inter ((convex_halfSpace_re_gt ρ).inter (convex_halfSpace_re_lt σ))
    exact hA1.eqOn_of_preconnected_of_frequently_eq hA2 hconvD.isPreconnected ⟨hv, hvρ, hvσ⟩
      hfreq
  set g : ℝ → ℂ := fun ε => z + ε • (v - z) with hg
  have hgt : Tendsto g (𝓝[>] 0) (𝓝 z) := by
    have : Continuous g := by fun_prop
    simpa [hg] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hgD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ D := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    refine ⟨hUc.add_smul_sub_mem hz hv ⟨hε.1.le, hε.2.le⟩, ?_⟩
    have hre : (g ε).re = z.re + ε * (v.re - z.re) := by simp [hg]
    simp only [Set.mem_ofPred_eq, hre]
    constructor <;> nlinarith [hε.1, hε.2]
  have hF' : Tendsto (fun ε => F (g ε)) (𝓝[>] 0) (𝓝 (F z)) :=
    (hF.differentiableAt (hUo.mem_nhds hz)).continuousAt.tendsto.comp hgt
  have hzG : z ∈ {s : ℂ | ρ < s.re ∧ s.re < σ + 1} := ⟨hzρ, by linarith⟩
  have hG₁z : ContinuousAt G₁ z :=
    (hG₁.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const) |>.mem_nhds hzG)).continuousAt
  have hgH : Tendsto g (𝓝[>] 0) (𝓝[{s : ℂ | s.re ≤ σ}] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hgt, hgD.mono fun ε hε => hε.2.2.le⟩
  have hΦ : Tendsto (fun ε => G₁ (g ε) + G₂ (g ε)) (𝓝[>] 0) (𝓝 (G₁ z + G₂ z)) :=
    (hG₁z.tendsto.comp hgt).add ((hG₂c z hzσ).tendsto.comp hgH)
  refine tendsto_nhds_unique hF' (hΦ.congr' ?_)
  filter_upwards [hgD] with ε hε
  exact (hEq hε).symm

-- stronger than DLMF: `α ≤ 1` and `n ≥ 1` are not needed.
/-- DLMF 2.6.60: with the hypotheses of 2.6.55 (`f_n(t) = O(t^{n+α-1})` as `t → 0+`), the
continued Mellin transform of `f` equals the Mellin transform of `f_n` in the strip
`1 - n - α < ℜz < 2 - n - α` where the latter converges: `𝓜f(z) = 𝓜f_n(z)`. The domain `U`
of the continuation is assumed convex: DLMF means the continuation through the strip of
convergence, and on a domain that winds around a branch point (for example the slit plane) a
holomorphic continuation can take another branch at `z`.
Stronger than DLMF, which assumes `α ≤ 1` and `n ≥ 1`. -/
@[dlmf 2.6.E60, dlmf 2.6.E55]
theorem mellin_continuation_eq_mellin_remainder' {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ}
    (hα0 : 0 < α) {n : ℕ}
    (hloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {M : ℂ → ℂ} {U : Set ℂ} (hM : IsMellinContinuationOn f M U) (hUc : Convex ℝ U)
    {z : ℂ} (hz : z ∈ U)
    (hz1 : 1 - n - α < z.re) (hz2 : z.re < 2 - n - α)
    (hconv : MellinConvergent
      (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z) :
    M z = mellin (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z := by
  classical
  set fn : ℝ → ℂ := fun t => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
  set c : ℕ → ℂ := fun j => (j : ℂ) + α - 1 with hcdef
  set fl : ℝ → ℂ := (Set.Ioc 0 1).indicator fn with hfl
  set fh : ℝ → ℂ := (Set.Ioi 1).indicator f
  obtain ⟨hUo, -, hMd, V, hVU, hVo, ⟨v, hv⟩, hMV⟩ := hM
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVo v hv
  have hv₀ : v - ((r / 2 : ℝ) : ℂ) ∈ V := hball (by simp [abs_of_pos hr]; linarith)
  have hv₁ : v + ((r / 2 : ℝ) : ℂ) ∈ V := hball (by simp [abs_of_pos hr]; linarith)
  set ρ : ℝ := min (1 - n - α) (v.re - r / 2)
  set σ : ℝ := max (v.re + r / 2) z.re
  have hvρ : ρ < v.re := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hzρ : ρ < z.re := lt_of_le_of_lt (min_le_left _ _) hz1
  have hvσ : v.re < σ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hzσ : z.re ≤ σ := le_max_right _ _
  -- the decomposition on `V`
  have hlowV : ∀ w ∈ V, MellinConvergent fl w ∧
      M w = mellin fl w + mellin fh w + ∑ j ∈ range n, a j * (1 / (w + c j)) := by
    intro w hw
    obtain ⟨hwc, hwM⟩ := hMV w hw
    have h := hasMellin_indicator_Ioc_remainder hfn hwc
    refine ⟨h.1, ?_⟩
    rw [hwM, mellin_eq_indicator_Ioc_add_indicator_Ioi hwc, hfl, h.2]
    ring
  have hhigh := hasMellin_indicator_Ioi_of_remainder hz2 hconv
  -- convergence of the two halves
  have hflint : IntegrableOn fn (Ioc 0 1) := by
    refine (hloc 1 one_pos).sub (integrable_finsetSum _ fun j _ => (Integrable.const_mul ?_ _))
    have hj : -1 < (j : ℝ) + α - 1 := by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hj (a := 0) (b := 1)).1.ofReal
  have hGconv : ∀ s : ℂ, ρ < s.re → MellinConvergent fl s := by
    intro s hs
    by_cases h : v.re - r / 2 ≤ s.re
    · exact mellinConvergent_indicator_Ioc_of_re_le (hlowV _ hv₀).1 (by simpa using h)
    · refine mellinConvergent_indicator_Ioc_of_isBigO hflint hfn ?_
      linarith [(min_lt_iff.1 hs).resolve_right fun h' => h h'.le]
  have hHconv : ∀ s : ℂ, s.re ≤ σ → MellinConvergent fh s := by
    intro s hs
    by_cases h : s.re ≤ v.re + r / 2
    · exact mellinConvergent_indicator_Ioi_one_of_re_le
        (mellinConvergent_indicator measurableSet_Ioi (hMV _ hv₁).1) (by simpa using h)
    · exact mellinConvergent_indicator_Ioi_one_of_re_le hhigh.1
        ((le_max_iff.1 hs).resolve_left h)
  have hGd : DifferentiableOn ℂ (mellin fl) {s : ℂ | ρ < s.re ∧ s.re < σ + 1} :=
    DLMF.AlgebraicAnalytic.differentiableOn_mellin fun s h1 _ => hGconv s (by simpa using h1)
  have hHd : DifferentiableOn ℂ (mellin fh) {s : ℂ | ρ - 1 < s.re ∧ s.re < σ} :=
    DLMF.AlgebraicAnalytic.differentiableOn_mellin fun s _ h2 => hHconv s (by simpa using h2.le)
  -- clearing the poles
  set P : ℂ → ℂ := fun w => ∏ j ∈ range n, (w + c j)
  set Q : ℂ → ℂ := fun w => ∑ k ∈ range n, a k * ∏ j ∈ (range n).erase k, (w + c j)
  have hPd : Differentiable ℂ P := by fun_prop
  have hQd : Differentiable ℂ Q := by fun_prop
  have hfreq : ∃ᶠ w in 𝓝[≠] v,
      P w * M w = (P w * mellin fl w + Q w) + P w * mellin fh w := by
    refine Eventually.frequently ?_
    have h1 : ∀ᶠ w in 𝓝[≠] v, w ∈ V := nhdsWithin_le_nhds (hVo.mem_nhds hv)
    have h2 : ∀ᶠ w in 𝓝[≠] v, ∀ j ∈ range n, w + c j ≠ 0 := by
      refine (eventually_all_finset _).2 fun j _ => ?_
      by_cases hvj : v + c j = 0
      · filter_upwards [self_mem_nhdsWithin] with w hw hwj
        exact hw (show w = v by linear_combination hwj - hvj)
      · exact nhdsWithin_le_nhds
          ((continuous_id.add continuous_const).continuousAt.eventually_ne hvj)
    filter_upwards [h1, h2] with w hwV hwP
    rw [(hlowV w hwV).2, mul_add, mul_add, prod_mul_sum_div_eq hwP]
    ring
  -- passing to the limit at `z`
  have hlim := eq_add_of_frequently_eq_of_convex (F := fun w => P w * M w)
    (G₁ := fun w => P w * mellin fl w + Q w) (G₂ := fun w => P w * mellin fh w) hUo hUc
    (hPd.differentiableOn.mul hMd) ((hPd.differentiableOn.mul hGd).add hQd.differentiableOn)
    (hPd.differentiableOn.mul hHd)
    (hPd.continuous.continuousOn.mul (continuousOn_mellin_indicator_Ioi_one hHconv))
    (hVU hv) hvρ hvσ hfreq hz hzρ hzσ
  have hPz : P z ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j hj h => ?_
    have := congrArg Complex.re h
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    simp only [hcdef, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re, Complex.zero_re] at this
    linarith
  have hzP : ∀ j ∈ range n, z + c j ≠ 0 := fun j hj h => hPz (prod_eq_zero hj h)
  -- identification of the limit
  have hsplit := mellin_eq_indicator_Ioc_add_indicator_Ioi hconv
  have hQz : P z * ∑ k ∈ range n, a k * (1 / (z + c k)) = Q z := prod_mul_sum_div_eq hzP
  refine mul_left_cancel₀ hPz ?_
  rw [hlim, hsplit, ← hQz, hhigh.2]
  simp only [neg_div, mul_neg, sum_neg_distrib]
  ring

/-- DLMF 2.6.60: with the hypotheses of 2.6.55 (`f_n(t) = O(t^{n+α-1})` as `t → 0+`), the
continued Mellin transform of `f` equals the Mellin transform of `f_n` in the strip
`1 - n - α < ℜz < 2 - n - α` where the latter converges: `𝓜f(z) = 𝓜f_n(z)`. The domain `U`
of the continuation is assumed convex: DLMF means the continuation through the strip of
convergence, and on a domain that winds around a branch point (for example the slit plane) a
holomorphic continuation can take another branch at `z`. -/
@[dlmf 2.6.E60, dlmf 2.6.E55]
theorem mellin_continuation_eq_mellin_remainder {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ}
    (hα0 : 0 < α) (_hα1 : α ≤ 1) {n : ℕ} (_hn : 1 ≤ n)
    (hloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {M : ℂ → ℂ} {U : Set ℂ} (hM : IsMellinContinuationOn f M U) (hUc : Convex ℝ U)
    {z : ℂ} (hz : z ∈ U)
    (hz1 : 1 - n - α < z.re) (hz2 : z.re < 2 - n - α)
    (hconv : MellinConvergent
      (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z) :
    M z = mellin (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z :=
  mellin_continuation_eq_mellin_remainder' hα0 hloc hfn hM hUc hz hz1 hz2 hconv

open Complex

/-- Mellin convergence is preserved by inversion with the exponent reflected. -/
lemma mellinConvergent_comp_inv_iff {f : ℝ → ℂ} {z : ℂ} :
    MellinConvergent (fun t => f t⁻¹) z ↔ MellinConvergent f (-z) := by
  simpa only [Real.rpow_neg_one, ofReal_neg, ofReal_one, div_neg, div_one] using
    MellinConvergent.comp_rpow (f := f) (s := z) (a := -1) (by norm_num)

/-- Agreement on the positive axis preserves the Mellin transform. -/
lemma hasMellin_congr_positive {f g : ℝ → ℂ} {s m : ℂ}
    (h : HasMellin f s m) (heq : EqOn f g (Ioi 0)) : HasMellin g s m := by
  have h' : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t) (Ioi 0) :=
    fun t ht => by simp only [heq ht]
  exact ⟨h.1.congr_fun h' measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi h'.symm).trans h.2⟩

/-- Any initial segment of the expansion gives a corresponding remainder bound at zero. -/
private lemma sub_sum_range_rpow_isBigO_of_le {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ}
    {m n : ℕ} (hm : m ≤ n)
    (hf : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + α - 1))) :
    (fun t : ℝ => f t - ∑ j ∈ range m, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t => t ^ ((m : ℝ) + α - 1)) := by
  let p (j : ℕ) (t : ℝ) := a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
  have he (t : ℝ) : ∑ j ∈ range n, p j t =
      (∑ j ∈ range m, p j t) + ∑ j ∈ (range n).filter (fun j => m ≤ j), p j t := by
    have hh : (range n).filter (fun j => ¬m ≤ j) = range m := by
      ext k
      simp only [mem_filter, Finset.mem_range, not_le]
      omega
    rw [← hh, add_comm, sum_filter_add_sum_filter_not]
  have hsum : (fun t : ℝ => ∑ j ∈ (range n).filter (fun j => m ≤ j), p j t)
      =O[𝓝[>] 0] (fun t => t ^ ((m : ℝ) + α - 1)) := by
    apply IsBigO.fun_sum
    intro j hj
    have hjm : (m : ℝ) ≤ j := by exact_mod_cast (mem_filter.mp hj).2
    exact (rpow_isBigO_rpow_nhdsGT (by linarith :
      (m : ℝ) + α - 1 ≤ (j : ℝ) + α - 1)).const_mul_left (a j)
  have hmn : (m : ℝ) + α - 1 ≤ (n : ℝ) + α - 1 := by
    gcongr
  refine ((hf.trans (Complex.isBigO_ofReal_left.mp (rpow_isBigO_rpow_nhdsGT hmn))).add hsum).congr'
    (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  -- restate the goal through the local abbreviation `p`, so that `he` applies
  change f t - ∑ j ∈ range n, p j t + ∑ j ∈ (range n).filter (fun j => m ≤ j), p j t =
    f t - ∑ j ∈ range m, p j t
  rw [he]
  ring

/-- Smaller real powers are dominated at infinity. -/
private lemma isBigO_rpow_atTop_of_le {p q : ℝ} (h : p ≤ q) :
    (fun t : ℝ => t ^ p) =O[atTop] (fun t => t ^ q) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _)]
  exact Real.rpow_le_rpow_of_exponent_le ht h

/-- Integrability up to each positive endpoint implies local integrability. -/
lemma locallyIntegrableOn_positive_of_integrableOn_Ioc {f : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) : LocallyIntegrableOn f (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hc
  obtain ⟨R, hR⟩ := hc.bddAbove
  exact (hf (max R 1) (zero_lt_one.trans_le (le_max_right _ _))).mono_set
    fun x hx => ⟨hK hx, (hR hx).trans (le_max_left _ _)⟩

/-- A remainder after subtraction of powers at zero has a Mellin transform between two
consecutive powers, provided the original function also satisfies the upper-end bound. -/
private lemma hasMellin_lowerRemainder_of_between {f : ℝ → ℂ} {a : ℕ → ℂ} {α ρ : ℝ}
    (hα : 0 < α) {m : ℕ}
    (hfloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hfzero : (fun t : ℝ => f t - ∑ j ∈ range m, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t => t ^ ((m : ℝ) + α - 1)))
    (hftop : f =O[atTop] fun t => t ^ (-ρ)) {M : ℂ → ℂ} {U : Set ℂ}
    (hM : IsMellinContinuationOn f M U) (hUc : Convex ℝ U) {z : ℂ}
    (hz : z ∈ U) (hlo : 1 - (m : ℝ) - α < z.re) (hhi : z.re < 2 - (m : ℝ) - α)
    (hρ : z.re < ρ) :
    HasMellin (fun t : ℝ => f t -
      ∑ j ∈ range m, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z (M z) := by
  let p (j : ℕ) (t : ℝ) := a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
  let r (t : ℝ) := f t - ∑ j ∈ range m, p j t
  let aTop := min ρ (2 - (m : ℝ) - α)
  have hrloc : LocallyIntegrableOn r (Ioi 0) := by
    have hcont : ContinuousOn (fun t => ∑ j ∈ range m, p j t) (Ioi 0) := by
      refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
      exact continuous_ofReal.continuousOn.comp
        (continuousOn_id.rpow_const (fun t ht =>
          Or.inl (show t ≠ 0 from (show 0 < t from ht).ne'))) (fun _ _ => mem_univ _)
    exact (locallyIntegrableOn_positive_of_integrableOn_Ioc hfloc).sub
      (hcont.locallyIntegrableOn measurableSet_Ioi)
  have hsum : (fun t : ℝ => ∑ j ∈ range m, p j t) =O[atTop] (fun t => t ^ (-aTop)) := by
    apply IsBigO.fun_sum
    intro j hj
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast (mem_range.mp hj)
    exact (Complex.isBigO_ofReal_left.mpr (isBigO_rpow_atTop_of_le (by
      linarith [min_le_right ρ (2 - (m : ℝ) - α)]))).const_mul_left _
  have htop : r =O[atTop] (fun t => t ^ (-aTop)) :=
    (hftop.trans (isBigO_rpow_atTop_of_le (by linarith [min_le_left ρ (2 - (m : ℝ) - α)]))).sub
      hsum
  have he : -(1 - (m : ℝ) - α) = (m : ℝ) + α - 1 := by ring
  have hc : MellinConvergent r z := mellinConvergent_of_isBigO_rpow hrloc htop
    (lt_min hρ hhi) (by rwa [he]) hlo
  exact ⟨hc, (mellin_continuation_eq_mellin_remainder' hα hfloc hfzero hM hUc hz hlo hhi hc).symm⟩

/-- Inverting the variable reflects the domain and the exponent of a Mellin continuation. -/
private lemma isMellinContinuationOn_comp_inv {h : ℝ → ℂ} {M : ℂ → ℂ} {U : Set ℂ}
    (hM : IsMellinContinuationOn h M U) :
    IsMellinContinuationOn (fun t => h t⁻¹) (fun w => M (-w)) ((fun w : ℂ => -w) ⁻¹' U) := by
  obtain ⟨hU, hc, hD, V, hVU, hV, ⟨v, hv⟩, hI⟩ := hM
  have hv' : -v ∈ (fun w : ℂ => -w) ⁻¹' V := by simpa only [Set.mem_preimage, neg_neg] using hv
  refine ⟨hU.preimage continuous_neg, ?_, hD.comp differentiable_neg.differentiableOn
    (fun _ h => h), (fun w : ℂ => -w) ⁻¹' V, preimage_mono hVU, hV.preimage continuous_neg,
    ⟨-v, hv'⟩, ?_⟩
  · have heq : (fun w : ℂ => -w) ⁻¹' U = (fun w : ℂ => -w) '' U := by
      ext w
      exact ⟨fun hw => ⟨-w, hw, neg_neg w⟩, fun ⟨v, hv, he⟩ => by simpa [← he] using hv⟩
    rw [heq]
    exact hc.image _ continuous_neg.continuousOn
  · intro w hw
    obtain ⟨hconv, hM⟩ := hI (-w) hw
    exact ⟨mellinConvergent_comp_inv_iff.2 hconv, by rwa [mellin_comp_inv]⟩

/-- Inversion preserves continuity on the positive axis. -/
private lemma continuousOn_inv_comp {h : ℝ → ℂ} (hh : ContinuousOn h (Ioi 0)) :
    ContinuousOn (fun t => h t⁻¹) (Ioi 0) := by
  exact hh.comp (continuousOn_id.inv₀ (fun t ht => (show 0 < t from ht).ne'))
    (fun t ht => inv_pos.mpr ht)

/-- Inverting a continuous function that decays at infinity gives local integrability at zero. -/
private lemma integrableOn_Ioc_inv_comp_of_isBigO_atTop {h : ℝ → ℂ} {β : ℝ}
    (hh : ContinuousOn h (Ioi 0)) (hβ : -1 < β)
    (hdecay : h =O[atTop] fun t => t ^ (-β)) (R : ℝ) :
    IntegrableOn (fun t => h t⁻¹) (Ioc 0 R) := by
  let g : ℝ → ℂ := fun t => h t⁻¹
  have hcont : ContinuousOn g (Ioi 0) := continuousOn_inv_comp hh
  have hmeas := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hg : g =O[𝓝[>] 0] (fun t => t ^ (-(-β))) :=
    (hdecay.comp_tendsto tendsto_inv_nhdsGT_zero).congr' EventuallyEq.rfl (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [Function.comp_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le])
  obtain ⟨r, hr, hInt⟩ := mellin_convergent_zero_of_isBigO
    hmeas.norm hg.norm_left (by linarith : -β < (1 : ℝ))
  have hgInt : IntegrableOn g (Ioc 0 r) := (integrable_norm_iff
    (hmeas.mono_set Set.Ioc_subset_Ioi_self)).mp (by
      simpa only [sub_self, Real.rpow_zero, one_mul, IntegrableOn] using hInt)
  by_cases hRr : R ≤ r
  · exact hgInt.mono_set (Ioc_subset_Ioc_right hRr)
  · have hrc : ContinuousOn g (Icc r R) :=
      hcont.mono fun t ht => hr.trans_le ht.1
    rw [← Ioc_union_Ioc_eq_Ioc hr.le (le_of_not_ge hRr)]
    exact hgInt.union (hrc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- Transfer a power bound under positive dilation. -/
private lemma isBigO_rpow_comp_mul_left {h : ℝ → ℂ} {l k : Filter ℝ} {a x : ℝ}
    (hh : h =O[k] fun t => t ^ a) (hx : 0 < x)
    (ht : Tendsto (fun t => x * t) l k) (hpos : ∀ᶠ t : ℝ in l, 0 ≤ t) :
    (fun t => h (x * t)) =O[l] fun t => t ^ a := by
  have hb : (fun t => x ^ a * (t ^ a : ℝ)) =O[l] fun t => t ^ a :=
    (isBigO_refl (fun t : ℝ => t ^ a) l).const_mul_left _
  apply (hh.comp_tendsto ht).trans
  refine hb.congr' ?_ EventuallyEq.rfl
  filter_upwards [hpos] with t ht
  rw [Function.comp_apply, Real.mul_rpow hx.le ht]

/-- If `h(t) - ∑_{k<n} b_k t^{-k-β} = O(t^{-n-β})` as `t → ∞`, then `h(t) = O(t^{-β})`. -/
private lemma isBigO_rpow_atTop_of_sub_sum {h : ℝ → ℂ} {b : ℕ → ℂ} {β : ℝ} {n : ℕ}
    (hhn : (fun t : ℝ => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ => t ^ (-(n : ℝ) - β))) :
    h =O[atTop] fun t => t ^ (-β) := by
  have hsum : (fun t : ℝ => ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      =O[atTop] fun t => t ^ (-β) :=
    IsBigO.fun_sum fun k _ => (Complex.isBigO_ofReal_left.mpr (isBigO_rpow_atTop_of_le
      (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]))).const_mul_left _
  refine ((hhn.trans (isBigO_rpow_atTop_of_le
    (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]))).add hsum).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun t => by simp only [sub_add_cancel]

/-- `(t⁻¹)^{-j-β} = t^{j+(β+1)-1}` for `t > 0`. -/
private lemma inv_rpow_neg_sub_eq {t : ℝ} (ht : 0 < t) (j : ℕ) (β : ℝ) :
    (t⁻¹) ^ (-(j : ℝ) - β) = t ^ ((j : ℝ) + (β + 1) - 1) := by
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  congr 1
  ring

/-- Inversion turns an expansion at infinity into an expansion at zero: if
`h(t) - ∑_{k<n} b_k t^{-k-β} = O(t^{-n-β})` as `t → ∞`, then for `m ≤ n`,
`h(1/t) - ∑_{k<m} b_k t^{k+β} = O(t^{m+β})` as `t → 0+`. -/
private lemma inv_comp_sub_sum_isBigO {h : ℝ → ℂ} {b : ℕ → ℂ} {β : ℝ} {n m : ℕ} (hm : m ≤ n)
    (hhn : (fun t : ℝ => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ => t ^ (-(n : ℝ) - β))) :
    (fun t : ℝ => h t⁻¹ - ∑ j ∈ range m, b j * ((t ^ ((j : ℝ) + (β + 1) - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] fun t => t ^ ((m : ℝ) + (β + 1) - 1) := by
  apply sub_sum_range_rpow_isBigO_of_le hm
  refine (hhn.comp_tendsto tendsto_inv_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply]
    congr 1
    exact sum_congr rfl fun j _ => by rw [inv_rpow_neg_sub_eq ht j β]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact inv_rpow_neg_sub_eq ht n β

/-- A remainder after subtraction of powers at infinity has a Mellin transform between two
consecutive powers: let `h` be continuous on `(0, ∞)` with `h(t) = O(t^{-c})` as `t → 0+` and
`h(t) - ∑_{k<n} b_k t^{-k-β} = O(t^{-n-β})` as `t → ∞` (`β > 0`). For `m ≤ n` and `s` in a convex
continuation domain of the Mellin transform of `h` with `m + β - 1 < ℜs < m + β` and `c < ℜs`,
the Mellin transform of `h - ∑_{k<m} b_k t^{-k-β}` at `s` is the continued value. -/
private lemma hasMellin_upperRemainder_of_between {h : ℝ → ℂ} {b : ℕ → ℂ} {β c : ℝ}
    (hβ0 : 0 < β) {n m : ℕ} (hm : m ≤ n)
    (hhn : (fun t : ℝ => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ => t ^ (-(n : ℝ) - β)))
    (hhcont : ContinuousOn h (Ioi 0)) (hh0 : h =O[𝓝[>] 0] fun t : ℝ => t ^ (-c))
    {M : ℂ → ℂ} {U : Set ℂ} (hM : IsMellinContinuationOn h M U) (hUc : Convex ℝ U) {s : ℂ}
    (hs : s ∈ U) (hlo : (m : ℝ) + β - 1 < s.re) (hhi : s.re < m + β) (hc : c < s.re) :
    HasMellin (fun t : ℝ => h t - ∑ k ∈ range m, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      s (M s) := by
  have hGtop : (fun t : ℝ => h t⁻¹) =O[atTop] fun t => t ^ (-(-c)) := by
    refine (hh0.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Function.comp_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv, neg_neg]
  have hGLoc (R : ℝ) (_hR : 0 < R) : IntegrableOn (fun t : ℝ => h t⁻¹) (Ioc 0 R) :=
    integrableOn_Ioc_inv_comp_of_isBigO_atTop hhcont (by linarith)
      (isBigO_rpow_atTop_of_sub_sum hhn) R
  let N : ℂ →ₗ[ℝ] ℂ := -LinearMap.id
  have hU' : Convex ℝ ((fun w : ℂ => -w) ⁻¹' U) := hUc.linear_preimage N
  have hs' : -s ∈ (fun w : ℂ => -w) ⁻¹' U := by
    simpa only [Set.mem_preimage, neg_neg] using hs
  have hlow := hasMellin_lowerRemainder_of_between (by linarith : 0 < β + 1)
    hGLoc (inv_comp_sub_sum_isBigO hm hhn) hGtop (isMellinContinuationOn_comp_inv hM) hU'
    hs' (by simp; linarith) (by simp; linarith) (by simp; linarith)
  let Q (t : ℝ) := h t⁻¹ - ∑ j ∈ range m, b j * ((t ^ ((j : ℝ) + (β + 1) - 1) : ℝ) : ℂ)
  have h' : HasMellin (fun t => Q t⁻¹) s (M s) :=
    ⟨mellinConvergent_comp_inv_iff.mpr hlow.1,
      by simpa only [mellin_comp_inv, neg_neg] using hlow.2⟩
  refine hasMellin_congr_positive h' fun t (ht : 0 < t) => ?_
  simp only [Q, inv_inv]
  congr 1
  exact sum_congr rfl fun k _ => by rw [← inv_rpow_neg_sub_eq (inv_pos.mpr ht) k β, inv_inv]

/-- If `f` is integrable on each `(0, R]` with `f(t) = O(t^{α-1})` as `t → 0+` and
`f(t) = O(t^{-ρ})` as `t → ∞`, and `h` is continuous on `(0, ∞)` with `h(t) = O(t^{-c})` as
`t → 0+` and `h(t) = O(t^{-β})` as `t → ∞`, where `c < α` and `1 - β < ρ`, then
`t ↦ f(t) h(xt)` is integrable on `(0, ∞)` for every `x > 0`. -/
private lemma integrableOn_mul_comp_mul_left_of_isBigO {f h : ℝ → ℂ} {α β c ρ x : ℝ}
    (hfloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hfNear : f =O[𝓝[>] 0] fun t => t ^ (α - 1)) (hftop : f =O[atTop] fun t : ℝ => t ^ (-ρ))
    (hhcont : ContinuousOn h (Ioi 0)) (hh0 : h =O[𝓝[>] 0] fun t : ℝ => t ^ (-c))
    (hhTop : h =O[atTop] fun t => t ^ (-β)) (hc : c < α) (hρ : 1 - β < ρ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => f t * h (x * t)) (Ioi 0) := by
  have hx₀ : Tendsto (fun t : ℝ => x * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hh : Continuous (fun t : ℝ => x * t) := by fun_prop
      simpa using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hx ht
  have hnear := isBigO_rpow_comp_mul_left hh0 hx hx₀
    ((show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono
      fun t ht => le_of_lt ht)
  have hfar := isBigO_rpow_comp_mul_left hhTop hx
    ((tendsto_const_mul_atTop_of_pos hx).2 tendsto_id) (eventually_ge_atTop (0 : ℝ))
  have hcont : ContinuousOn (fun t : ℝ => h (x * t)) (Ioi 0) :=
    hhcont.comp (by fun_prop) fun t (ht : 0 < t) => mul_pos hx ht
  have hLocal := (locallyIntegrableOn_positive_of_integrableOn_Ioc hfloc).mul_continuousOn
    hcont isOpen_Ioi.isLocallyClosed
  have hprod0 : (fun t : ℝ => f t * h (x * t)) =O[𝓝[>] 0] fun t => t ^ (-(1 - α + c)) := by
    refine (hfNear.mul hnear).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hprodTop : (fun t : ℝ => f t * h (x * t)) =O[atTop] fun t => t ^ (-(ρ + β)) := by
    refine (hftop.mul hfar).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1
    ring
  simpa [MellinConvergent] using mellinConvergent_of_isBigO_rpow (s := (1 : ℂ))
    hLocal hprodTop (by simp; linarith) hprod0 (by simp; linarith)

/-- If `H` has Mellin transform `m` at `j + α`, then `t ↦ a t^{j+α-1} H(xt)` is integrable on
`(0, ∞)` with integral `a m x^{-j-α}`, for `x > 0`. -/
private lemma integral_mul_rpow_mul_comp_mul_left {H : ℝ → ℂ} {a m : ℂ} {α x : ℝ} {j : ℕ}
    (hx : 0 < x) (hH : HasMellin H ((j : ℂ) + α) m) :
    IntegrableOn (fun t : ℝ => a * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) * H (x * t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), a * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) * H (x * t)) =
        a * m * ((x ^ (-(j : ℝ) - α) : ℝ) : ℂ) := by
  let s : ℂ := (j : ℂ) + α
  let Y (t : ℝ) := (t : ℂ) ^ (s - 1) • H (x * t)
  have hY : IntegrableOn Y (Ioi 0) := (MellinConvergent.comp_mul_left hx).mpr hH.1
  have hEq : EqOn (fun t => a * Y t)
      (fun t : ℝ => a * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) * H (x * t)) (Ioi 0) :=
    fun t (ht : 0 < t) => by
      simp only [Y, s, smul_eq_mul, ofReal_cpow ht.le, ofReal_sub, ofReal_add,
        ofReal_natCast, ofReal_one, mul_assoc]
  refine ⟨IntegrableOn.congr_fun (hY.const_mul a) hEq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq.symm, integral_const_mul]
  -- fold the integral of `Y` into the Mellin transform of `t ↦ H (x t)`
  change a * mellin (fun t => H (x * t)) s = _
  rw [mellin_comp_mul_left _ s hx, hH.2, smul_eq_mul, ofReal_cpow hx.le,
    ofReal_sub, ofReal_neg, ofReal_natCast, show -s = -(j : ℂ) - α by dsimp [s]; ring]
  ac_rfl

/-- If `F` has Mellin transform `m` at `1 - k - β`, then `t ↦ b (xt)^{-k-β} F(t)` is integrable
on `(0, ∞)` with integral `b m x^{-k-β}`, for `x > 0`. -/
private lemma integral_mul_rpow_comp_mul_left_mul {F : ℝ → ℂ} {b m : ℂ} {β x : ℝ} {k : ℕ}
    (hx : 0 < x) (hF : HasMellin F (1 - (k : ℂ) - β) m) :
    IntegrableOn (fun t : ℝ => b * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) * F t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), b * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) * F t) =
        b * m * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ) := by
  let s : ℂ := 1 - (k : ℂ) - β
  let Y (t : ℝ) := (t : ℂ) ^ (s - 1) • F t
  let C : ℂ := b * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ)
  have hY : IntegrableOn Y (Ioi 0) := hF.1
  have hEq : EqOn (fun t => C * Y t)
      (fun t : ℝ => b * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) * F t) (Ioi 0) :=
    fun t (ht : 0 < t) => by
      have hs : s - 1 = -(k : ℂ) - β := by dsimp [s]; ring
      simp only [C, Y, hs, smul_eq_mul, Real.mul_rpow hx.le ht.le, ofReal_mul,
        ofReal_cpow ht.le, ofReal_sub, ofReal_neg, ofReal_natCast, mul_assoc]
  refine ⟨IntegrableOn.congr_fun (hY.const_mul C) hEq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq.symm, integral_const_mul]
  -- fold the integral of `Y` into the Mellin transform of `F`
  change C * mellin F s = _
  rw [hF.2]
  dsimp [C]
  ring

/-- DLMF 2.6.62: for `α ≠ β`, under 2.6.55–2.6.56 with continued Mellin transforms `Mh` of
`h` and `Mf` of `f`, the identity uses the values at `j + α` and `1 - k - β`, respectively.
Each evaluation point lies in its own convex continuation domain, so poles between evaluation
points are allowed.
`I(x) = ∑_{j<n} a_j 𝓜h(j+α) x^{-j-α} + ∑_{k<n} b_k 𝓜f(1-k-β) x^{-k-β} + δ_n(x)`
for `x > 0`, with `δ_n(x) = ∫₀^∞ f_n(t) h_n(xt) dt`. Here `f` is locally integrable and `h`
continuous on `(0, ∞)`, with `h(t) = O(t^{-c})` as `t → 0+` for some `c < α` and
`f(t) = O(t^{-ρ})` as `t → ∞` for some `ρ > 1 - β`; local integrability of both `f` and `h`
does not make `t ↦ f(t) h(xt)` locally integrable. -/
-- DLMF assumes `1 ≤ n`; the proof does not use it.
@[dlmf 2.6.E62]
theorem mellinConvolutionIntegral_eq {f h : ℝ → ℂ} {a b : ℕ → ℂ} {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α ≠ β) {n : ℕ} (_hn : 1 ≤ n)
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    (hhn : (fun t : ℝ => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ => t ^ (-(n : ℝ) - β)))
    (hfloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) (hhcont : ContinuousOn h (Ioi 0))
    (hh0 : ∃ c < α, h =O[𝓝[>] 0] fun t : ℝ => t ^ (-c))
    (hftop : ∃ ρ > 1 - β, f =O[atTop] fun t : ℝ => t ^ (-ρ))
    {Mf Mh : ℂ → ℂ}
    (hMf : ∀ k < n, ∃ U : Set ℂ, Convex ℝ U ∧ (1 - k - β : ℂ) ∈ U ∧
      IsMellinContinuationOn f Mf U)
    (hMh : ∀ j < n, ∃ U : Set ℂ, Convex ℝ U ∧ ((j : ℂ) + α) ∈ U ∧
      IsMellinContinuationOn h Mh U) {x : ℝ} (hx : 0 < x) :
    mellinConvolutionIntegral f h x =
      ∑ j ∈ range n, a j * Mh ((j : ℂ) + α) * ((x ^ (-(j : ℝ) - α) : ℝ) : ℂ) +
        ∑ k ∈ range n, b k * Mf (1 - k - β) * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ) +
        ∫ t in Ioi (0 : ℝ),
          (f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) *
            (h (x * t) - ∑ k ∈ range n, b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ)) := by
  obtain ⟨c, hc, hh0⟩ := hh0
  obtain ⟨ρ, hρ, hftop⟩ := hftop
  let e : ℕ := if α < β then 1 else 0
  have he : e ≤ 1 := by dsimp [e]; split <;> omega
  let F (m : ℕ) (t : ℝ) := f t - ∑ j ∈ range m, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
  let H (m : ℕ) (t : ℝ) := h t - ∑ k ∈ range m, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ)
  have hF (k : ℕ) (hk : k ∈ range n) :
      HasMellin (F (k + e)) (1 - (k : ℂ) - β) (Mf (1 - (k : ℂ) - β)) := by
    have hk' := Finset.mem_range.mp hk
    obtain ⟨U, hUc, hz, hM⟩ := hMf k hk'
    have hstrip : 1 - ((k + e : ℕ) : ℝ) - α < (1 - (k : ℂ) - β).re ∧
        (1 - (k : ℂ) - β).re < 2 - ((k + e : ℕ) : ℝ) - α := by
      rcases lt_or_gt_of_ne hαβ with h | h
      · simp [e, h]; constructor <;> linarith
      · simp [e, not_lt_of_gt h]; constructor <;> linarith
    have hm : k + e ≤ n := by omega
    exact hasMellin_lowerRemainder_of_between hα0 hfloc
      (sub_sum_range_rpow_isBigO_of_le hm hfn) hftop hM hUc hz hstrip.1 hstrip.2
      (by simp; linarith [show 0 ≤ (k : ℝ) by positivity])
  have hH (j : ℕ) (hj : j ∈ range n) :
      HasMellin (H (j + (1 - e))) ((j : ℂ) + α) (Mh ((j : ℂ) + α)) := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨U, hUc, hz, hM⟩ := hMh j hj'
    have hstrip : ((j + (1 - e) : ℕ) : ℝ) + β - 1 < ((j : ℂ) + α).re ∧
        ((j : ℂ) + α).re < ((j + (1 - e) : ℕ) : ℝ) + β := by
      rcases lt_or_gt_of_ne hαβ with h | h
      · exact ⟨by simp [e, h]; linarith, by simp [e, h]⟩
      · refine ⟨?_, ?_⟩ <;> simp [e, not_lt_of_gt h] <;> linarith
    exact hasMellin_upperRemainder_of_between hβ0 (by omega) hhn hhcont hh0 hM hUc hz
      hstrip.1 hstrip.2 (by simp; linarith [show 0 ≤ (j : ℝ) by positivity])
  have hIntegrable : IntegrableOn (fun t : ℝ => f t * h (x * t)) (Ioi 0) :=
    integrableOn_mul_comp_mul_left_of_isBigO hfloc
      (by simpa using sub_sum_range_rpow_isBigO_of_le (Nat.zero_le n) hfn) hftop hhcont hh0
      (isBigO_rpow_atTop_of_sub_sum hhn) hc (by linarith) hx
  let P (j : ℕ) (t : ℝ) := a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) *
    H (j + (1 - e)) (x * t)
  let B (k : ℕ) (t : ℝ) := b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) * F (k + e) t
  have hPi (j : ℕ) (hj : j ∈ range n) : IntegrableOn (P j) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), P j t) =
        a j * Mh ((j : ℂ) + α) * ((x ^ (-(j : ℝ) - α) : ℝ) : ℂ) :=
    integral_mul_rpow_mul_comp_mul_left hx (hH j hj)
  have hBi (k : ℕ) (hk : k ∈ range n) : IntegrableOn (B k) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), B k t) =
        b k * Mf (1 - (k : ℂ) - β) * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ) :=
    integral_mul_rpow_comp_mul_left_mul hx (hF k hk)
  have hsumP := integrable_finsetSum (range n) (fun j hj => (hPi j hj).1)
  have hsumB := integrable_finsetSum (range n) (fun k hk => (hBi k hk).1)
  have hEq : EqOn (fun t => f t * h (x * t))
      (fun t => (∑ j ∈ range n, P j t) + (∑ k ∈ range n, B k t) + F n t * H n (x * t))
      (Ioi 0) := by
    intro t _
    exact mul_eq_mellinConvolution_truncated_sum _ _ _ _ n e he
  have hRem : IntegrableOn (fun t => F n t * H n (x * t)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((hIntegrable.sub hsumP).sub hsumB) (fun t ht => ?_)
      measurableSet_Ioi
    simp only [Pi.sub_apply]
    have h := hEq ht
    dsimp only at h
    rw [h]
    ring
  have hsum : (∫ t in Ioi (0 : ℝ),
      (∑ j ∈ range n, P j t) + (∑ k ∈ range n, B k t) + F n t * H n (x * t)) =
      (∫ t in Ioi (0 : ℝ), ∑ j ∈ range n, P j t) +
      (∫ t in Ioi (0 : ℝ), ∑ k ∈ range n, B k t) +
      ∫ t in Ioi (0 : ℝ), F n t * H n (x * t) :=
    (integral_add (hsumP.add hsumB) hRem).trans
      (congrArg (fun y => y + ∫ t in Ioi (0 : ℝ), F n t * H n (x * t))
        (integral_add hsumP hsumB))
  rw [mellinConvolutionIntegral_def, setIntegral_congr_fun measurableSet_Ioi hEq, hsum,
    integral_finsetSum _ (fun j hj => (hPi j hj).1),
    integral_finsetSum _ (fun k hk => (hBi k hk).1)]
  congr 1
  congr 1
  · exact sum_congr rfl fun j hj => (hPi j hj).2
  · exact sum_congr rfl fun k hk => (hBi k hk).2

end DLMF.AsymptoticApproximations
